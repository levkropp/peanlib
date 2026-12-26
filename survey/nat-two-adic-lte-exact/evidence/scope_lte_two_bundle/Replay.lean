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
v n8
+ 49 25
= 108 109
= 25 0
imp 111 9
* 2 3
= 113 49
imp 114 9
all 115
imp 116 9
v n9
= 113 118
imp 119 9
all 120
imp 121 9
imp 122 9
v n5
= 124 0
imp 125 9
+ 3 3
= 25 127
imp 128 9
all 129
imp 130 9
v n10
= 24 132
imp 133 9
all 134
imp 135 9
v n13
* 5 137
s 138
+ 139 3
= 140 55
imp 141 9
all 142
imp 143 9
+ 60 138
= 39 145
imp 146 9
all 147
imp 148 9
imp 149 9
imp 144 150
imp 151 9
imp 48 152
imp 136 153
all 154
all 155
s 49
+ 157 3
s 108
* 159 5
s 160
= 158 161
imp 162 9
all 163
imp 164 9
* 3 161
+ 166 49
= 13 167
imp 168 9
all 169
imp 170 9
imp 171 9
imp 165 172
imp 173 9
imp 174 9
imp 156 175
imp 176 9
imp 177 9
imp 22 178
imp 179 9
imp 180 9
all 181
imp 182 9
imp 183 9
all 184
imp 185 9
v n12
* 5 187
s 188
+ 189 3
= 190 55
imp 191 9
all 192
imp 193 9
+ 60 188
= 39 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 194 200
imp 201 9
imp 48 202
imp 136 203
all 204
all 205
s 25
+ 207 3
= 208 161
imp 209 9
all 210
imp 211 9
+ 166 25
= 13 213
imp 214 9
all 215
imp 216 9
imp 217 9
imp 212 218
imp 219 9
imp 220 9
imp 206 221
imp 222 9
imp 223 9
imp 22 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
= 4 1
imp 233 9
all 234
imp 235 9
= 32 0
imp 236 237
= 49 0
imp 239 237
= 24 118
imp 241 9
all 242
imp 243 9
* 5 2
s 245
+ 246 3
= 247 55
imp 248 9
all 249
imp 250 9
+ 60 245
= 39 252
imp 253 9
all 254
imp 255 9
imp 256 9
imp 251 257
imp 258 9
imp 48 259
imp 244 260
all 261
all 262
* 157 5
s 264
= 74 265
imp 266 9
all 267
imp 268 9
* 3 265
+ 270 32
= 13 271
imp 272 9
all 273
imp 274 9
imp 275 9
imp 269 276
imp 277 9
imp 278 9
imp 263 279
imp 280 9
imp 281 9
imp 22 282
imp 283 9
imp 284 9
all 285
imp 286 9
imp 287 9
all 288
imp 289 9
* 3 5
= 291 108
imp 292 9
imp 290 293
imp 294 9
imp 295 9
all 296
imp 297 9
= 4 2
imp 299 9
all 300
imp 301 9
imp 239 9
= 113 5
imp 304 9
all 305
imp 306 9
imp 307 9
imp 303 308
imp 302 309
imp 310 9
imp 298 311
imp 312 9
imp 313 9
imp 240 314
imp 315 9
imp 316 9
imp 238 317
imp 318 9
imp 319 9
all 320
imp 321 9
= 13 0
imp 236 323
+ 118 108
= 325 0
imp 326 323
= 24 108
imp 328 9
all 329
imp 330 9
imp 331 260
all 332
all 333
* 207 5
s 335
= 74 336
imp 337 9
all 338
imp 339 9
* 3 336
+ 341 32
= 13 342
imp 343 9
all 344
imp 345 9
imp 346 9
imp 340 347
imp 348 9
imp 349 9
imp 334 350
imp 351 9
imp 352 9
imp 22 353
imp 354 9
imp 355 9
all 356
imp 357 9
imp 358 9
all 359
imp 360 9
+ 132 118
= 291 362
imp 363 9
imp 361 364
imp 365 9
imp 366 9
all 367
imp 368 9
imp 326 9
imp 370 308
imp 302 371
imp 372 9
imp 369 373
imp 374 9
imp 375 9
imp 327 376
imp 377 9
imp 378 9
imp 324 379
imp 380 9
imp 381 9
all 382
imp 383 9
= 5 0
imp 236 385
imp 111 385
= 24 49
imp 388 9
all 389
imp 390 9
imp 391 260
all 392
all 393
s 124
* 395 5
s 396
= 74 397
imp 398 9
all 399
imp 400 9
* 3 397
+ 402 32
= 13 403
imp 404 9
all 405
imp 406 9
imp 407 9
imp 401 408
imp 409 9
imp 410 9
imp 394 411
imp 412 9
imp 413 9
imp 22 414
imp 415 9
imp 416 9
all 417
imp 418 9
imp 419 9
all 420
imp 421 9
= 291 49
imp 423 9
imp 422 424
imp 425 9
imp 426 9
all 427
imp 428 9
imp 112 308
imp 302 430
imp 431 9
imp 429 432
imp 433 9
imp 434 9
imp 387 435
imp 436 9
imp 437 9
imp 386 438
imp 439 9
imp 440 9
all 441
imp 442 9
+ 124 5
= 25 444
imp 323 385
= 291 32
imp 447 9
imp 422 448
imp 449 9
imp 450 9
all 451
imp 452 9
imp 323 9
imp 454 308
imp 302 455
imp 456 9
imp 453 457
imp 458 9
imp 459 9
imp 446 460
imp 461 9
imp 462 9
imp 386 463
imp 464 9
imp 465 9
all 466
imp 467 9
s 3
+ 32 39
+ 470 13
= 469 471
imp 472 9
imp 468 473
imp 474 9
imp 475 9
imp 445 476
imp 477 9
imp 478 9
all 479
imp 480 9
imp 481 9
all 482
imp 483 9
imp 443 484
imp 384 485
imp 322 486
imp 232 487
imp 186 488
imp 131 489
imp 126 490
imp 123 491
imp 117 492
imp 112 493
imp 110 494
all 495
all 496
all 497
all 498
all 499
all 500
all 501
all 502
all 503
+ 1 124
= 25 505
imp 117 9
= 39 0
imp 508 9
= 124 127
imp 510 9
all 511
imp 512 9
v n11
* 5 514
s 515
+ 516 3
= 517 55
imp 518 9
all 519
imp 520 9
+ 60 515
= 39 522
imp 523 9
all 524
imp 525 9
imp 526 9
imp 521 527
imp 528 9
imp 48 529
imp 244 530
all 531
all 532
= 208 265
imp 534 9
all 535
imp 536 9
+ 270 25
= 13 538
imp 539 9
all 540
imp 541 9
imp 542 9
imp 537 543
imp 544 9
imp 545 9
imp 533 546
imp 547 9
imp 548 9
imp 22 549
imp 550 9
imp 551 9
all 552
imp 553 9
imp 554 9
all 555
imp 556 9
imp 111 237
imp 290 424
imp 559 9
imp 560 9
all 561
imp 562 9
imp 563 432
imp 564 9
imp 565 9
imp 558 566
imp 567 9
imp 568 9
imp 238 569
imp 570 9
imp 571 9
all 572
imp 573 9
+ 49 1
= 575 0
imp 576 323
+ 108 1
= 291 578
imp 579 9
imp 361 580
imp 581 9
imp 582 9
all 583
imp 584 9
imp 576 9
imp 586 308
imp 302 587
imp 588 9
imp 585 589
imp 590 9
imp 591 9
imp 577 592
imp 593 9
imp 594 9
imp 324 595
imp 596 9
imp 597 9
all 598
imp 599 9
imp 125 385
= 291 25
imp 602 9
imp 422 603
imp 604 9
imp 605 9
all 606
imp 607 9
imp 126 308
imp 302 609
imp 610 9
imp 608 611
imp 612 9
imp 613 9
imp 601 614
imp 615 9
imp 616 9
imp 386 617
imp 618 9
imp 619 9
all 620
imp 621 9
+ 1 5
= 124 623
imp 624 476
imp 625 9
imp 626 9
all 627
imp 628 9
imp 629 9
all 630
imp 631 9
imp 622 632
imp 600 633
imp 574 634
imp 557 635
imp 513 636
imp 509 637
imp 507 638
imp 126 639
imp 506 640
all 641
all 642
all 643
all 644
all 645
all 646
all 647
+ 32 2
+ 649 3
= 650 5
imp 651 9
all 652
imp 653 9
imp 654 9
imp 468 655
imp 656 9
imp 657 9
imp 624 658
imp 659 9
imp 660 9
all 661
imp 662 9
imp 663 9
all 664
imp 665 9
imp 622 666
imp 600 667
imp 574 668
imp 557 669
imp 513 670
imp 509 671
imp 507 672
imp 126 673
imp 506 674
all 675
all 676
all 677
all 678
all 679
all 680
all 681
imp 682 9
imp 648 683
imp 684 9
imp 685 9
imp 504 686
imp 687 9
imp 688 9
imp 107 689
imp 690 9"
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
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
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
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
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
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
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
imp 786 281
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
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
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
imp 262 906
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
= 341 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 345 932
all 933
all 934
all 935
* 5 599
s 937
+ 938 1
= 939 288
imp 940 89
all 941
imp 942 89
+ 293 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 281 951
imp 266 952
all 953
all 954
= 752 249
imp 956 89
all 957
imp 958 89
+ 254 127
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
imp 262 971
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
imp 262 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 606
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 288
imp 1015 89
all 1016
imp 1017 89
+ 293 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 281 1026
imp 1011 1027
all 1028
all 1029
* 650 5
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
imp 262 1049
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
= 649 1032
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
imp 262 1085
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
= 1102 288
imp 1103 89
all 1104
imp 1105 89
+ 293 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 281 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 262 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 599
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 282 127
s 1138
+ 1139 1
+ 599 142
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
imp 262 1161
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
= 649 1185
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
imp 262 1202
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
imp 262 1216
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
* 436 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 247 282
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 288
imp 1253 89
all 1254
imp 1255 89
+ 293 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 281 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 262 1271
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
* 282 1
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
s 606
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
imp 262 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 584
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
+ 282 1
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
imp 262 1370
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
= 247 142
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
= 649 127
imp 1456 89
all 1457
imp 1458 89
s 161
+ 1460 1
= 1461 163
imp 1462 89
all 1463
imp 1464 89
imp 123 1465
imp 328 1466
imp 1459 1467
all 1468
all 1469
all 1470
all 1471
imp 1444 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
all 1478
all 1479
= 247 127
imp 1481 89
all 1482
imp 1483 89
imp 1057 371
all 1485
imp 1348 1415
imp 1279 1418
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1234 1288
imp 1248 1493
imp 1494 89
imp 1492 1495
imp 1496 89
imp 1497 89
imp 1417 1498
imp 1499 89
imp 1500 89
imp 1487 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 136
all 1507
imp 1486 1508
imp 1508 1486
imp 1510 89
imp 1509 1511
imp 1512 89
imp 207 1513
imp 1484 1514
all 1515
all 1516
all 1517
imp 980 89
= 1 127
imp 1519 1520
imp 584 1521
all 1522
imp 1523 89
imp 1484 1524
imp 1525 89
imp 1415 89
imp 770 1027
all 1528
all 1529
imp 1530 864
imp 1531 89
imp 1532 89
imp 262 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 503
all 1542
imp 1350 1415
= 64 142
imp 1545 89
imp 1279 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1387 1288
imp 1248 1552
imp 1553 89
imp 1551 1554
imp 1555 89
imp 1556 89
imp 1544 1557
imp 1558 89
imp 1559 89
imp 1487 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 123
all 1566
imp 1543 1567
imp 1567 1543
imp 1569 89
imp 1568 1570
imp 1571 89
imp 1527 1572
imp 1526 1573
all 1574
all 1575
all 1576
* 0 0
+ 1578 1
= 1579 0
imp 1580 89
all 1581
imp 1582 89
* 51 51
= 319 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
imp 201 89
imp 1592 219
all 1593
all 1594
s 427
+ 1596 1
* 6 6
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
all 1602
+ 427 1
= 1604 427
imp 1605 89
all 1606
imp 1607 89
imp 1602 89
imp 1608 1609
imp 1610 89
all 1611
= 1604 17
imp 1613 89
all 1614
imp 1615 89
= 184 1598
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1616 1621
imp 1622 89
= 1604 386
imp 1624 89
all 1625
imp 1626 89
s 386
+ 1628 1
= 1629 1598
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1623 1639
all 1640
all 1641
imp 1623 89
all 1643
imp 1644 89
all 1645
= 5 51
imp 1647 89
= 247 5
imp 1649 89
all 1650
imp 1651 89
= 1 5
imp 1519 1653
imp 371 1654
all 1655
imp 1656 89
imp 1652 1657
imp 1658 89
imp 1659 89
imp 202 1660
imp 1648 1661
imp 927 1662
all 1663
all 1664
= 247 17
imp 1666 89
all 1667
imp 1668 89
imp 201 1660
imp 1669 1670
imp 927 1671
all 1672
all 1673
= 7 427
imp 1675 89
all 1676
imp 1677 89
imp 1652 1678
all 1679
imp 1623 466
imp 1669 1681
all 1682
all 1683
all 1681
imp 1652 1685
all 1686
imp 1653 89
imp 1688 89
imp 1519 1689
imp 1690 89
imp 1691 89
imp 371 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1660 1697
imp 1652 1698
all 1699
= 48 5
imp 1701 89
all 1702
imp 1703 89
imp 1704 206
all 1705
imp 207 1527
imp 927 1707
all 1708
all 1709
imp 207 123
imp 927 1711
all 1712
all 1713
imp 466 89
imp 1652 1715
imp 1716 89
imp 1717 89
imp 371 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1660 1723
imp 1652 1724
all 1725
* 17 17
+ 1727 1
= 1728 127
imp 1729 89
all 1730
imp 1731 89
= 1604 127
imp 1733 89
all 1734
imp 1735 89
= 752 1598
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1736 1741
imp 1742 89
imp 1743 123
imp 1732 1744
all 1745
all 1746
all 1747
all 1744
imp 371 89
imp 1749 1750
imp 1652 1751
all 1752
imp 1753 89
imp 1652 1754
imp 1755 89
imp 1659 1756
imp 1756 1659
imp 1758 89
imp 1757 1759
imp 1760 89
all 1761
imp 503 89
imp 219 1763
imp 1652 1764
all 1765
= 1 17
imp 1519 1767
imp 503 1768
all 1769
imp 1770 89
imp 1669 1771
imp 1772 89
imp 1766 1773
imp 1620 1774
imp 1669 1775
all 1776
all 1777
= 247 246
imp 1779 89
all 1780
imp 1781 89
= 59 246
imp 1783 89
all 1784
imp 1785 89
= 1 246
imp 1519 1787
imp 1786 1788
all 1789
imp 1790 89
imp 1782 1791
imp 1792 89
= 184 51
imp 1794 89
all 1795
imp 1796 89
imp 1797 302
all 1798
all 1799
* 246 5
s 1801
= 752 1802
imp 1803 89
all 1804
imp 1805 89
* 1 1802
+ 1807 127
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
imp 1815 89
imp 1800 1816
imp 1817 89
imp 1818 89
imp 262 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
all 1827
imp 231 89
all 1829
imp 1830 89
imp 1831 206
all 1832
imp 371 371
imp 102 1834
all 1835
imp 1836 89
imp 92 1837
imp 1838 89
imp 1839 89
imp 102 1840
imp 1841 89
all 1842
+ 69 1
= 1844 127
imp 1845 89
imp 510 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 332 1854
all 1855
all 1856
imp 1233 1520
+ 341 5
= 1859 142
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 510 1864
imp 1865 89
imp 580 1866
imp 1867 89
imp 1858 1868
imp 1869 89
imp 1848 1870
all 1871
all 1872
all 1873
all 1874
imp 1415 1767
+ 70 5
= 1877 127
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 466 1882
imp 1883 89
imp 328 1884
imp 1885 89
imp 1876 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
all 1891
all 1892
imp 503 371
imp 584 1894
all 1895
imp 1896 89
imp 371 1897
imp 1898 89
imp 1899 89
imp 503 1900
imp 1901 89
imp 584 371
imp 503 1903
all 1904
imp 1905 89
imp 503 1906
imp 1907 89
imp 1908 89
imp 371 1909
imp 1910 89
imp 1902 1911
all 1912
all 1913
all 1914
= 341 18
imp 1916 89
all 1917
imp 1918 89
imp 1919 931
imp 345 1920
all 1921
all 1922
all 1923
imp 1919 345
imp 931 1925
all 1926
all 1927
all 1928
+ 17 163
+ 0 341
= 1930 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 927
all 1939
all 1940
* 282 5
+ 142 1942
+ 127 1283
= 1943 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
+ 127 1942
+ 17 1283
= 1952 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
= 1943 1953
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1960 1967
imp 1951 1968
all 1969
all 1970
all 1971
all 1972
* 142 5
+ 127 1974
+ 17 1428
= 1975 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
+ 17 1974
+ 127 1428
= 1984 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1983 1992
all 1993
all 1994
all 1995
= 1428 127
imp 1997 89
all 1998
imp 1999 89
imp 1983 1960
imp 2000 2001
all 2002
all 2003
all 2004
all 2005
imp 927 1938
all 2007
all 2008
imp 455 371
imp 584 2010
all 2011
imp 2012 89
imp 584 2013
imp 2014 89
imp 2015 89
imp 503 2016
imp 2017 89
imp 503 2010
all 2019
imp 2020 89
imp 584 2021
imp 2022 89
imp 2023 89
imp 371 2024
imp 2025 89
imp 2018 2026
imp 1951 2027
all 2028
all 2029
all 2030
all 2031
= 7 142
imp 2033 89
all 2034
imp 2035 89
+ 436 1
= 2037 142
imp 2038 89
imp 2036 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 580 2044
imp 2045 89
imp 1417 2046
imp 2047 89
imp 1848 2048
all 2049
all 2050
all 2051
all 2052
imp 1415 206
imp 328 1851
imp 2055 89
imp 2054 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
all 2061
all 2062
= 752 282
imp 2064 89
all 2065
imp 2066 89
* 142 127
+ 2068 17
= 2069 282
imp 2070 89
imp 2067 2071
imp 2072 89
= 7 282
imp 2074 89
all 2075
imp 2076 89
+ 1974 1
= 2078 282
imp 2079 89
imp 2077 2080
imp 2081 89
= 127 5
= 17 1
imp 2084 89
imp 2083 2085
imp 2086 89
imp 2082 2087
imp 2073 2088
all 2089
all 2090
all 2091
all 2092
all 2093
all 2094
imp 1870 1848
imp 2048 2096
imp 580 2097
all 2098
all 2099
all 2100
all 2101
imp 1870 1845
imp 2048 2103
all 2104
all 2105
all 2106
all 2107
+ 142 341
= 1930 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 1888 2116
all 2117
all 2118
all 2119
= 5 17
imp 1350 2121
= 184 142
imp 2123 89
all 2124
imp 2125 89
+ 1428 17
= 2127 127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 447 2134
imp 2135 89
imp 2122 2136
imp 2137 89
imp 455 1903
all 2139
imp 2140 89
imp 503 2141
imp 2142 89
imp 2143 89
imp 584 2144
imp 2145 89
imp 2026 2146
imp 2138 2147
all 2148
all 2149
all 2150
all 2151
imp 1902 89
all 2153
imp 2154 89
imp 462 2155
all 2156
all 2157
all 2158
all 2155
all 2160
imp 927 1239
all 2162
all 2163
all 2164
= 341 282
imp 2166 89
all 2167
imp 2168 89
= 341 142
imp 2170 89
all 2171
imp 2172 89
= 59 599
imp 2174 89
all 2175
imp 2176 89
imp 455 584
imp 2177 2178
all 2179
imp 2180 89
imp 2173 2181
imp 2182 89
imp 2183 89
imp 2169 2184
imp 2185 89
* 17 282
= 59 2187
imp 2188 89
all 2189
imp 2190 89
* 17 142
= 59 2192
imp 2193 89
all 2194
imp 2195 89
* 17 127
= 59 2197
imp 2198 89
all 2199
imp 2200 89
imp 2196 2201
imp 2191 2202
imp 2186 2203
all 2204
all 2205
all 2206
all 2207
all 2208
imp 119 927
all 2210
all 2211
imp 371 980
imp 503 2213
all 2214
= 55 17
imp 2216 89
all 2217
imp 2218 89
= 59 51
imp 2220 89
all 2221
imp 2222 89
imp 371 2223
imp 503 2224
all 2225
imp 2226 89
imp 97 2227
imp 2228 89
imp 2229 89
imp 2219 2230
imp 2231 89
imp 2215 2232
all 2233
all 2234
imp 503 980
imp 371 2236
all 2237
= 59 436
imp 2239 89
all 2240
imp 2241 89
imp 2242 503
imp 503 2242
imp 2244 89
imp 2243 2245
imp 2246 89
imp 2238 2247
all 2248
all 2249
all 2250
imp 584 980
imp 371 2252
all 2253
imp 2242 371
imp 371 2242
imp 2256 89
imp 2255 2257
imp 2258 89
imp 2254 2259
all 2260
all 2261
all 2262
imp 345 89
imp 931 89
imp 349 89
imp 2265 2266
imp 2264 2267
imp 1526 2268
all 2269
all 2270
all 2271
= 247 606
imp 2273 89
all 2274
imp 2275 89
= 59 777
imp 2277 89
all 2278
imp 2279 89
= 1 606
imp 1519 2281
imp 2280 2282
all 2283
imp 2284 89
imp 2276 2285
imp 2286 89
= 282 0
imp 2288 89
= 142 0
imp 2290 89
+ 606 1
= 2292 51
imp 2293 89
all 2294
imp 2295 89
imp 2296 1350
imp 2288 1350
v n12
* 5 2299
s 2300
+ 2301 1
= 2302 288
imp 2303 89
all 2304
imp 2305 89
+ 293 2300
= 142 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 281 2314
imp 1292 2315
all 2316
all 2317
imp 2318 1312
imp 2319 89
imp 2320 89
imp 262 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
= 1379 599
imp 2330 89
imp 2329 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
* 606 1
= 2337 17
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2289 2342
imp 2276 2343
imp 2344 89
imp 2336 2345
imp 2346 89
imp 2347 89
imp 2298 2348
imp 2349 89
imp 2350 89
imp 2297 2351
imp 2352 89
imp 2296 1233
imp 2290 1233
imp 1180 2315
all 2356
all 2357
imp 2358 1367
imp 2359 89
imp 2360 89
imp 262 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
= 64 282
imp 2370 89
imp 2369 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
= 2337 5
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2291 2381
imp 2276 2382
imp 2383 89
imp 2376 2384
imp 2385 89
imp 2386 89
imp 2355 2387
imp 2388 89
imp 2389 89
imp 2354 2390
imp 2391 89
+ 127 17
= 2393 0
imp 2296 2394
* 282 142
= 2396 0
imp 2397 2394
+ 810 777
= 184 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 2315
all 2404
all 2405
+ 606 599
s 2407
* 2408 5
s 2409
= 752 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 127
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
imp 2423 89
imp 2406 2424
imp 2425 89
imp 2426 89
imp 262 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
* 1 69
* 599 282
= 2436 2437
imp 2438 89
imp 2435 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2397 89
= 2337 69
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2445 2450
imp 2276 2451
imp 2452 89
imp 2444 2453
imp 2454 89
imp 2455 89
imp 2398 2456
imp 2457 89
imp 2458 89
imp 2395 2459
imp 2460 89
imp 2392 2461
imp 2353 2462
imp 2291 2463
imp 2289 2464
imp 2287 2465
all 2466
all 2467
all 2468
all 2469
all 2470
all 2471
all 2472
imp 931 1919
imp 345 2474
all 2475
all 2476
all 2477
* 777 599
= 184 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 1115
all 2484
all 2485
* 599 142
s 2487
* 2488 5
s 2489
= 752 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 127
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
imp 2503 89
imp 2486 2504
imp 2505 89
imp 2506 89
imp 262 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 875 2515
all 2516
all 2517
imp 875 2518
all 2519
all 2520
all 2521
+ 650 1
= 2523 1185
imp 2524 89
all 2525
imp 2526 89
+ 1190 282
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2535 89
imp 1183 2536
imp 2537 89
imp 2538 89
imp 262 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2515 875
imp 2547 2548
all 2549
all 2550
all 2551
all 2552
all 2553
= 17 8
s 246
s 2556
* 2557 1
= 2558 5
imp 2559 89
all 2560
imp 2561 89
* 246 1
= 2563 17
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
= 247 51
imp 2569 89
all 2570
imp 2571 89
= 51 0
imp 2572 2573
imp 2394 2573
* 5 246
s 2576
+ 2577 1
= 2578 288
imp 2579 89
all 2580
imp 2581 89
+ 293 2576
= 142 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 281 2590
imp 1797 2591
all 2592
all 2593
imp 2594 1816
imp 2595 89
imp 2596 89
imp 262 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
+ 142 127
= 64 2606
imp 2607 89
imp 2605 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2394 89
= 2563 5
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2614 2619
imp 1782 2620
imp 2621 89
imp 2613 2622
imp 2623 89
imp 2624 89
imp 2575 2625
imp 2626 89
imp 2627 89
imp 2574 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2568 2633
imp 2562 2634
imp 2555 2635
all 2636
all 2637
all 2638
= 142 2393
= 2563 127
imp 2641 89
all 2642
imp 2643 89
= 2563 282
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2572 1233
imp 1180 2591
all 2651
all 2652
imp 2653 1367
imp 2654 89
imp 2655 89
imp 262 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 1546
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 1387 2619
imp 1782 2670
imp 2671 89
imp 2669 2672
imp 2673 89
imp 2674 89
imp 1351 2675
imp 2676 89
imp 2677 89
imp 2650 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2572 1415
+ 282 142
= 2685 0
imp 2686 1415
imp 1011 2591
all 2688
all 2689
imp 2690 1046
imp 2691 89
imp 2692 89
imp 262 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
+ 599 282
= 64 2702
imp 2703 89
imp 2701 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2686 89
imp 2710 2619
imp 1782 2711
imp 2712 89
imp 2709 2713
imp 2714 89
imp 2715 89
imp 2687 2716
imp 2717 89
imp 2718 89
imp 2684 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
s 777
= 184 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 2591
all 2730
all 2731
s 876
* 2733 5
s 2734
= 2523 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 282
= 17 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 2748 89
imp 2732 2749
imp 2750 89
imp 2751 89
imp 262 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
v n13
* 5 2761
s 2762
+ 2763 1
= 2764 288
imp 2765 89
all 2766
imp 2767 89
+ 293 2762
= 142 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 281 2776
imp 1011 2777
all 2778
all 2779
imp 2780 1082
imp 2781 89
imp 2782 89
imp 262 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 1011 2315
all 2792
all 2793
imp 2794 1046
imp 2795 89
imp 2796 89
imp 262 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
+ 2407 282
= 2806 0
imp 2572 2807
imp 1415 2807
+ 2761 2299
v n11
+ 2810 2811
= 184 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 2591
all 2817
all 2818
+ 2811 1249
+ 2820 810
s 2821
* 2822 5
s 2823
= 752 2824
imp 2825 89
all 2826
imp 2827 89
* 1 2824
+ 2829 127
= 17 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2828 2835
imp 2836 89
imp 2837 89
imp 2819 2838
imp 2839 89
imp 2840 89
imp 262 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
= 64 17
imp 2850 89
imp 2849 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 1527 2619
imp 1782 2857
imp 2858 89
imp 2856 2859
imp 2860 89
imp 2861 89
imp 2809 2862
imp 2863 89
imp 2864 89
imp 2808 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2568 89
imp 207 2871
imp 2872 89
imp 2873 89
imp 2562 2874
imp 2875 89
imp 2876 89
imp 2870 2877
imp 2878 89
imp 2879 89
imp 2555 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2805 2885
imp 2791 2886
imp 2760 2887
all 2888
all 2889
all 2890
all 2891
imp 2724 2892
imp 2683 2893
imp 2649 2894
imp 2644 2895
imp 1234 2896
imp 2640 2897
all 2898
all 2899
all 2900
all 2901
all 2902
* 5 2811
s 2904
+ 2905 1
= 2906 288
imp 2907 89
all 2908
imp 2909 89
+ 293 2904
= 142 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
imp 281 2918
imp 2729 2919
all 2920
all 2921
imp 2922 2749
imp 2923 89
imp 2924 89
imp 262 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2729 1265
all 2934
all 2935
= 649 2735
imp 2937 89
all 2938
imp 2939 89
+ 2740 142
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2940 2946
imp 2947 89
imp 2948 89
imp 2936 2949
imp 2950 89
imp 2951 89
imp 262 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
* 599 5
+ 127 2961
= 142 2962
* 650 17
* 599 1
+ 2964 2965
= 5 2966
imp 2967 89
imp 2963 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 1378 2976
imp 2960 2977
imp 2933 2978
all 2979
all 2980
all 2981
all 2982
imp 2555 2983
all 2984
all 2985
all 2986
imp 371 119
imp 927 2988
all 2989
all 2990
imp 2223 980
all 2992
imp 927 89
imp 875 1433
all 2995
all 2996
imp 2994 2997
imp 1773 2998
all 2999
all 3000
imp 2264 2996
imp 1526 3002
all 3003
all 3004
all 3005
= 282 2606
= 2337 142
imp 3008 89
all 3009
imp 3010 89
= 2337 282
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
= 2337 386
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
= 184 1296
imp 3022 89
all 3023
imp 3024 89
imp 3025 1265
all 3026
all 3027
s 650
* 3029 5
s 3030
= 649 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 142
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3028 3045
imp 3046 89
imp 3047 89
imp 262 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3025 1115
all 3057
all 3058
= 752 3031
imp 3060 89
all 3061
imp 3062 89
+ 3036 127
= 17 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3063 3069
imp 3070 89
imp 3071 89
imp 3059 3072
imp 3073 89
imp 3074 89
imp 262 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
+ 5 1428
= 17 3084
* 777 1
= 3086 5
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3083 3097
imp 3056 3098
imp 3021 3099
imp 3016 3100
imp 3011 3101
imp 3007 3102
imp 2287 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
all 3110
= 247 777
imp 3112 89
all 3113
imp 3114 89
= 59 810
imp 3116 89
all 3117
imp 3118 89
= 1 777
imp 1519 3120
imp 3119 3121
all 3122
imp 3123 89
imp 3115 3124
imp 3125 89
= 599 2685
= 3086 282
imp 3128 89
all 3129
imp 3130 89
= 3086 599
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
= 3086 648
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
+ 810 1
= 3142 51
imp 3143 89
all 3144
imp 3145 89
imp 3146 1415
imp 2288 1415
v n14
* 5 3149
s 3150
+ 3151 1
= 3152 288
imp 3153 89
all 3154
imp 3155 89
+ 293 3150
= 142 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 281 3164
imp 1011 3165
all 3166
all 3167
imp 3168 1046
imp 3169 89
imp 3170 89
imp 262 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 64 599
imp 3180 89
imp 3179 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
= 247 810
imp 3187 89
all 3188
imp 3189 89
* 810 1
= 3191 5
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 2289 3196
imp 3190 3197
imp 3198 89
imp 3186 3199
imp 3200 89
imp 3201 89
imp 3148 3202
imp 3203 89
imp 3204 89
imp 3147 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
= 127 25
+ 1249 1
= 3212 51
imp 3213 89
all 3214
imp 3215 89
imp 3216 1233
imp 1415 1233
v n15
* 5 3219
s 3220
+ 3221 1
= 3222 288
imp 3223 89
all 3224
imp 3225 89
+ 293 3220
= 142 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
imp 281 3234
imp 1180 3235
all 3236
all 3237
imp 3238 1367
imp 3239 89
imp 3240 89
imp 262 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 2851
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
= 247 1249
imp 3255 89
all 3256
imp 3257 89
* 1249 1
= 3259 5
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 1527 3264
imp 3258 3265
imp 3266 89
imp 3254 3267
imp 3268 89
imp 3269 89
imp 3218 3270
imp 3271 89
imp 3272 89
imp 3217 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3211 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3210 3284
imp 2960 3285
imp 2933 3286
imp 3141 3287
imp 3136 3288
imp 2291 3289
imp 3131 3290
imp 3127 3291
imp 3126 3292
all 3293
all 3294
all 3295
all 3296
all 3297
all 3298
all 3299
all 3300
= 777 2407
= 599 0
imp 3303 89
= 2563 606
imp 3305 89
all 3306
imp 3307 89
= 2563 810
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
+ 1 1
= 599 3314
imp 3315 89
all 3316
imp 3317 89
= 184 1249
imp 3319 89
all 3320
imp 3321 89
imp 3322 2777
all 3323
all 3324
+ 1296 1
* 2725 5
s 3327
= 3326 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 606
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 3341 89
imp 3325 3342
imp 3343 89
imp 3344 89
imp 262 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3322 2315
all 3354
all 3355
+ 876 1
= 3357 3328
imp 3358 89
all 3359
imp 3360 89
+ 3333 599
= 17 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3361 3367
imp 3368 89
imp 3369 89
imp 3356 3370
imp 3371 89
imp 3372 89
imp 262 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 2572 1350
= 606 0
imp 3383 1350
imp 1292 2591
all 3385
all 3386
imp 3387 1312
imp 3388 89
imp 3389 89
imp 262 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
= 64 777
imp 3399 89
imp 3398 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3383 89
imp 3406 2619
imp 1782 3407
imp 3408 89
imp 3405 3409
imp 3410 89
imp 3411 89
imp 3384 3412
imp 3413 89
imp 3414 89
imp 3382 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
= 2399 0
imp 3421 1233
+ 1249 810
= 64 3423
imp 3424 89
imp 2664 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3421 89
imp 3431 2619
imp 1782 3432
imp 3433 89
imp 3430 3434
imp 3435 89
imp 3436 89
imp 3422 3437
imp 3438 89
imp 3439 89
imp 2650 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3303 1415
= 64 606
imp 3447 89
imp 2701 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3304 2619
imp 1782 3454
imp 3455 89
imp 3453 3456
imp 3457 89
imp 3458 89
imp 3446 3459
imp 3460 89
imp 3461 89
imp 2684 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
= 599 562
imp 2701 1418
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 1234 2619
imp 1782 3474
imp 3475 89
imp 3473 3476
imp 3477 89
imp 3478 89
imp 1417 3479
imp 3480 89
imp 3481 89
imp 2684 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
+ 127 142
+ 3488 17
= 208 3489
imp 3490 89
imp 3487 3491
imp 3492 89
imp 3493 89
imp 3468 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3467 3502
imp 3445 3503
imp 3420 3504
imp 3381 3505
imp 3353 3506
imp 3318 3507
imp 2289 3508
imp 3313 3509
imp 3308 3510
imp 3304 3511
imp 3302 3512
all 3513
all 3514
all 3515
all 3516
all 3517
all 3518
all 3519
all 3520
all 3521
= 246 0
imp 3523 1653
= 319 246
imp 3525 89
all 3526
imp 3527 89
= 7 246
imp 3529 89
all 3530
imp 3531 89
+ 2563 5
= 3533 17
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 3528 3540
imp 3541 89
imp 3524 3542
imp 3543 89
imp 207 980
imp 3544 3545
all 3546
all 3547
= 5 3314
imp 3549 89
all 3550
imp 3551 89
imp 3552 2618
imp 2618 3552
imp 3554 89
imp 3553 3555
imp 3556 89
all 3557
+ 17 142
+ 3559 1942
+ 17 127
+ 3561 1283
= 3560 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 1951
all 3570
all 3571
all 3572
all 3573
imp 1951 3569
all 3575
all 3576
all 3577
all 3578
+ 2393 1428
= 1975 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 931
imp 931 3587
imp 3589 89
imp 3588 3590
imp 3591 89
all 3592
all 3593
all 3594
+ 3561 1
= 3596 5
imp 3597 89
all 3598
imp 3599 89
imp 201 3600
imp 1983 3601
all 3602
all 3603
all 3604
+ 5 127
= 184 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 123
imp 1983 3611
all 3612
all 3613
all 3614
imp 510 119
imp 827 3616
imp 1983 3617
all 3618
all 3619
all 3620
+ 17 341
= 1930 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
all 3629
all 3630
* 0 5
+ 127 3632
+ 17 48
= 3633 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 119
imp 119 3641
imp 3643 89
imp 3642 3644
imp 3645 89
all 3646
all 3647
= 5 127
imp 2290 3649
= 319 282
imp 3651 89
all 3652
imp 3653 89
+ 1283 17
= 3655 142
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 598 3660
imp 3661 89
imp 3654 3662
imp 3663 89
imp 3650 3664
imp 3665 89
imp 2290 1767
+ 1283 5
= 3668 127
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 2077 3673
imp 3674 89
imp 3654 3675
imp 3676 89
imp 3667 3677
imp 3678 89
+ 282 2961
+ 142 2965
= 3680 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 119
imp 119 3688
imp 3690 89
imp 3689 3691
imp 3692 89
imp 3679 3693
imp 3666 3694
all 3695
all 3696
all 3697
all 3698
all 3699
imp 1233 3649
+ 341 17
= 3702 142
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 827 3707
imp 3708 89
imp 580 3709
imp 3710 89
imp 3701 3711
imp 3712 89
imp 1870 119
imp 3713 3714
all 3715
all 3716
all 3717
all 3718
= 1877 0
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 466 3724
imp 3725 89
imp 328 3726
imp 3727 89
imp 2054 3728
imp 3729 89
imp 3730 206
all 3731
all 3732
= 70 127
imp 3734 89
all 3735
imp 3736 89
imp 206 3737
imp 3737 206
imp 3739 89
imp 3738 3740
imp 3741 89
imp 1888 3742
all 3743
all 3744
all 3745
+ 142 69
+ 127 70
= 3747 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 1415 1520
= 1877 142
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 466 3761
imp 3762 89
imp 328 3763
imp 3764 89
imp 3756 3765
imp 3766 89
imp 3767 1767
all 3768
imp 201 3769
imp 3755 3770
all 3771
all 3772
all 3773
imp 3544 206
all 3775
imp 3552 3776
imp 3776 3552
imp 3778 89
imp 3777 3779
imp 3780 89
all 3781
imp 3552 89
imp 3544 980
all 3784
imp 3783 3785
imp 3785 3783
imp 3787 89
imp 3786 3788
imp 3789 89
all 3790
+ 1801 51
= 2563 3792
imp 3793 89
all 3794
all 3795
imp 3795 89
imp 3797 89
all 3798
= 3792 3314
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
+ 2563 51
= 5 3806
imp 3807 89
all 3808
imp 3809 89
imp 3783 3810
imp 3810 3783
imp 3812 89
imp 3811 3813
imp 3814 89
all 3815
* 5 51
s 3817
+ 3818 1
= 3819 288
imp 3820 89
all 3821
imp 3822 89
+ 293 3817
= 142 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3823 3829
imp 3830 89
imp 281 3831
imp 598 3832
all 3833
all 3834
* 386 5
s 3836
= 247 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 51
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
imp 3850 89
imp 3835 3851
imp 3852 89
imp 3853 89
imp 262 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
all 3862
+ 51 282
= 599 3864
imp 3308 89
= 282 3314
imp 3867 89
all 3868
imp 3869 89
imp 1292 2919
all 3871
all 3872
= 3357 1298
imp 3874 89
all 3875
imp 3876 89
+ 1303 599
= 17 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3877 3883
imp 3884 89
imp 3885 89
imp 3873 3886
imp 3887 89
imp 3888 89
imp 262 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3303 1350
imp 3398 3448
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 3456
imp 3904 89
imp 3905 89
imp 3898 3906
imp 3907 89
imp 3908 89
imp 3382 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
+ 606 51
= 3915 0
imp 3916 1233
+ 777 51
= 64 3918
imp 3919 89
imp 2664 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3916 89
imp 3926 2619
imp 1782 3927
imp 3928 89
imp 3925 3929
imp 3930 89
imp 3931 89
imp 3917 3932
imp 3933 89
imp 3934 89
imp 2650 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 2701 3181
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 2289 2619
imp 1782 3946
imp 3947 89
imp 3945 3948
imp 3949 89
imp 3950 89
imp 3148 3951
imp 3952 89
imp 3953 89
imp 2684 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
+ 51 5
= 282 3960
imp 3961 3494
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3959 3969
imp 3940 3970
imp 3914 3971
imp 3897 3972
imp 3870 3973
imp 2291 3974
imp 3866 3975
imp 2289 3976
imp 3865 3977
all 3978
all 3979
all 3980
all 3981
all 3982
all 3983
all 3984
+ 161 1942
+ 436 1283
= 3986 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 1951 3994
all 3995
all 3996
all 3997
all 3998
+ 2192 1942
+ 2197 1283
= 4000 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 1951 4008
all 4009
all 4010
all 4011
all 4012
+ 17 2965
= 2962 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
+ 1138 2961
+ 161 2965
= 4022 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4021 4030
imp 3688 4031
all 4032
all 4033
all 4034
all 4035
all 4036
imp 3523 1767
= 3533 127
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 3532 4043
imp 4044 89
imp 3528 4045
imp 4046 89
imp 4038 4047
imp 4048 89
imp 4049 980
all 4050
= 1 69
imp 3523 4052
= 3533 436
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 3532 4058
imp 4059 89
imp 3528 4060
imp 4061 89
imp 4053 4062
imp 4063 89
imp 4064 980
all 4065
imp 3785 4066
imp 4051 4067
all 4068
all 4069
= 69 3314
imp 4071 89
all 4072
imp 4073 89
= 17 3314
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4079 3552
imp 4074 4080
imp 4080 4074
imp 4082 89
imp 4081 4083
imp 4084 89
all 4085
all 4086
= 51 3314
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
+ 127 1801
+ 17 2563
= 4093 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4078 3552
imp 3552 4078
imp 4103 89
imp 4102 4104
imp 4105 89
imp 4101 4106
imp 4106 4101
imp 4108 89
imp 4107 4109
imp 4110 89
all 4111
all 4112
+ 148 1942
+ 2393 1283
= 4114 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 1951
all 4123
all 4124
all 4125
all 4126
imp 1951 4122
all 4128
all 4129
all 4130
all 4131
= 18 3314
imp 4133 89
all 4134
imp 4135 89
imp 4136 4106
imp 4106 4136
imp 4138 89
imp 4137 4139
imp 4140 89
all 4141
all 4142
+ 5 51
= 4144 3314
imp 4145 89
all 4146
imp 4147 89
imp 4148 3783
imp 3783 4148
imp 4150 89
imp 4149 4151
imp 4152 89
all 4153
* 5 4144
= 4155 3314
imp 4156 89
all 4157
imp 4158 89
all 4159
+ 127 246
+ 4161 1
= 4162 5
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 3487 4167
imp 4168 89
imp 4169 89
imp 3961 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 3959 4178
imp 3940 4179
imp 3914 4180
imp 3897 4181
imp 3870 4182
imp 2291 4183
imp 3866 4184
imp 2289 4185
imp 3865 4186
all 4187
all 4188
all 4189
all 4190
all 4191
all 4192
all 4193
imp 4194 89
imp 3985 4195
imp 4196 89
imp 4197 89
imp 3522 4198
imp 4199 89
hyp
mp 923 4201 4201
mp 3522 4201 4201
mp 3985 4201 4201
mp 4194 4204 4201
intro 4205
mp 4197 4203 4206
intro 4207
mp 4200 4202 4208
intro 4209
intro 4210
+ 51 599
= 606 4212
= 2563 777
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 3356 3342
imp 4219 89
imp 4220 89
imp 262 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 2572 2290
imp 3383 2290
imp 3322 2591
all 4232
all 4233
= 752 3328
imp 4235 89
all 4236
imp 4237 89
+ 3333 127
= 17 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 89
imp 4234 4247
imp 4248 89
imp 4249 89
imp 262 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 3400
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 3409
imp 4264 89
imp 4265 89
imp 4231 4266
imp 4267 89
imp 4268 89
imp 4230 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
= 3918 0
imp 4275 1350
+ 810 51
= 64 4277
imp 4278 89
imp 3398 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4275 89
imp 4285 2619
imp 1782 4286
imp 4287 89
imp 4284 4288
imp 4289 89
imp 4290 89
imp 4276 4291
imp 4292 89
imp 4293 89
imp 3382 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
= 599 3960
+ 142 282
+ 4301 17
= 208 4302
imp 4303 89
imp 3487 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 3467 4315
imp 4299 4316
imp 4274 4317
imp 4229 4318
imp 3318 4319
imp 2289 4320
imp 4218 4321
imp 3304 4322
imp 4213 4323
+ 51 606
= 777 4325
= 606 3314
imp 4327 89
all 4328
imp 4329 89
= 184 2811
imp 4331 89
all 4332
imp 4333 89
imp 4334 2777
all 4335
all 4336
+ 2725 1
s 810
* 4339 5
s 4340
= 4338 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 777
= 17 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
imp 4354 89
imp 4337 4355
imp 4356 89
imp 4357 89
imp 262 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 2572 2288
= 777 0
imp 4368 2288
imp 4334 2591
all 4370
all 4371
= 752 4341
imp 4373 89
all 4374
imp 4375 89
+ 4346 127
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 4384 89
imp 4372 4385
imp 4386 89
imp 4387 89
imp 262 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
= 64 810
imp 4397 89
imp 4396 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4368 89
imp 4404 2619
imp 1782 4405
imp 4406 89
imp 4403 4407
imp 4408 89
imp 4409 89
imp 4369 4410
imp 4411 89
imp 4412 89
imp 4367 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
= 4277 0
imp 4419 1233
+ 1249 51
= 64 4421
imp 4422 89
imp 2664 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4419 89
imp 4429 2619
imp 1782 4430
imp 4431 89
imp 4428 4432
imp 4433 89
imp 4434 89
imp 4420 4435
imp 4436 89
imp 4437 89
imp 2650 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 3383 1415
imp 2701 3400
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 3409
imp 4450 89
imp 4451 89
imp 4444 4452
imp 4453 89
imp 4454 89
imp 2684 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
= 606 3960
+ 127 599
+ 4462 17
= 208 4463
imp 4464 89
imp 3487 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4460 4476
imp 4443 4477
imp 4418 4478
imp 4366 4479
imp 4330 4480
imp 3304 4481
imp 3313 4482
imp 3406 4483
imp 4326 4484
all 4485
+ 51 777
= 810 4487
= 2563 1249
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
= 777 3314
imp 4494 89
all 4495
imp 4496 89
= 184 2299
imp 4498 89
all 4499
imp 4500 89
imp 4501 3165
all 4502
all 4503
+ 4339 1
s 1249
* 4506 5
s 4507
= 4505 4508
imp 4509 89
all 4510
imp 4511 89
* 1 4508
+ 4513 810
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4512 4519
imp 4520 89
imp 4521 89
imp 4504 4522
imp 4523 89
imp 4524 89
imp 262 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
= 810 0
imp 4534 1350
= 64 1249
imp 4536 89
imp 3398 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4534 89
imp 4543 2619
imp 1782 4544
imp 4545 89
imp 4542 4546
imp 4547 89
imp 4548 89
imp 4535 4549
imp 4550 89
imp 4551 89
imp 3382 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
= 4421 0
imp 4558 1233
+ 2811 51
= 64 4560
imp 4561 89
imp 2664 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4558 89
imp 4568 2619
imp 1782 4569
imp 4570 89
imp 4567 4571
imp 4572 89
imp 4573 89
imp 4559 4574
imp 4575 89
imp 4576 89
imp 2650 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4368 1415
imp 2701 4398
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 4407
imp 4589 89
imp 4590 89
imp 4583 4591
imp 4592 89
imp 4593 89
imp 2684 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
= 777 3960
imp 4600 3494
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4599 4608
imp 4582 4609
imp 4557 4610
imp 4533 4611
imp 4497 4612
imp 3406 4613
imp 4493 4614
imp 4404 4615
imp 4488 4616
all 4617
all 4618
+ 51 810
= 1249 4620
= 2563 2811
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
= 810 3314
imp 4627 89
all 4628
imp 4629 89
= 184 2761
imp 4631 89
all 4632
imp 4633 89
imp 4634 3235
all 4635
all 4636
s 2811
* 4638 5
s 4639
= 3357 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 599
= 17 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
imp 4653 89
imp 4637 4654
imp 4655 89
imp 4656 89
imp 262 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
= 1249 0
imp 4666 1350
= 64 2811
imp 4668 89
imp 3398 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4666 89
imp 4675 2619
imp 1782 4676
imp 4677 89
imp 4674 4678
imp 4679 89
imp 4680 89
imp 4667 4681
imp 4682 89
imp 4683 89
imp 3382 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
= 4560 0
imp 4690 1233
+ 2299 51
= 64 4692
imp 4693 89
imp 2664 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4690 89
imp 4700 2619
imp 1782 4701
imp 4702 89
imp 4699 4703
imp 4704 89
imp 4705 89
imp 4691 4706
imp 4707 89
imp 4708 89
imp 2650 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4534 1415
imp 2701 4537
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 4546
imp 4721 89
imp 4722 89
imp 4715 4723
imp 4724 89
imp 4725 89
imp 2684 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 3969
imp 4714 4732
imp 4689 4733
imp 4665 4734
imp 4630 4735
imp 4404 4736
imp 4626 4737
imp 4543 4738
imp 4621 4739
all 4740
all 4741
all 4742
+ 51 1249
= 2811 4744
= 2563 2299
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
v n16
* 5 4751
s 4752
+ 4753 1
= 4754 288
imp 4755 89
all 4756
imp 4757 89
+ 293 4752
= 142 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
imp 281 4766
imp 1292 4767
all 4768
all 4769
imp 4770 3886
imp 4771 89
imp 4772 89
imp 262 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
= 2811 0
imp 4782 1350
= 64 2299
imp 4784 89
imp 3398 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4782 89
imp 4791 2619
imp 1782 4792
imp 4793 89
imp 4790 4794
imp 4795 89
imp 4796 89
imp 4783 4797
imp 4798 89
imp 4799 89
imp 3382 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
= 4692 0
imp 4806 1233
+ 2761 51
= 64 4808
imp 4809 89
imp 2664 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4806 89
imp 4816 2619
imp 1782 4817
imp 4818 89
imp 4815 4819
imp 4820 89
imp 4821 89
imp 4807 4822
imp 4823 89
imp 4824 89
imp 2650 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 3970
imp 4805 4831
imp 4781 4832
imp 3870 4833
imp 2291 4834
imp 4750 4835
imp 4675 4836
imp 4745 4837
all 4838
all 4839
all 4840
all 4841
= 2299 3864
= 2563 2761
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
v n17
* 5 4849
s 4850
+ 4851 1
= 4852 288
imp 4853 89
all 4854
imp 4855 89
+ 293 4850
= 142 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4856 4862
imp 4863 89
imp 281 4864
imp 1292 4865
all 4866
all 4867
imp 4868 3886
imp 4869 89
imp 4870 89
imp 262 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
= 4808 0
imp 4880 1233
+ 3149 51
= 64 4882
imp 4883 89
imp 2664 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4880 89
imp 4890 2619
imp 1782 4891
imp 4892 89
imp 4889 4893
imp 4894 89
imp 4895 89
imp 4881 4896
imp 4897 89
imp 4898 89
imp 2650 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 3970
imp 3914 4905
imp 4879 4906
imp 3870 4907
imp 2291 4908
imp 4848 4909
imp 2289 4910
imp 4843 4911
all 4912
all 4913
all 4914
all 4915
all 4916
spec 3984 599 4201
spec 4917 282 4918
spec 4842 142 4919
spec 4743 127 4920
spec 4619 17 4921
spec 4486 5 4922
spec 4324 1 4923
mp 3865 4924 4201
mp 2289 4925 4201
mp 3866 4926 4201
mp 2291 4927 4201
mp 3870 4928 4201
mp 3897 4929 4201
mp 3914 4930 4201
mp 3940 4931 4201
mp 3959 4932 4201
+ 142 246
+ 4934 1
= 4935 5
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 3487 4940
imp 4941 89
imp 4942 89
imp 4300 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
+ 282 246
+ 4952 1
= 4953 5
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 3487 4958
imp 4959 89
imp 4960 89
imp 4461 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
+ 51 17
= 599 4970
imp 2701 1546
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 2672
imp 4977 89
imp 4978 89
imp 1544 4979
imp 4980 89
imp 4981 89
imp 2684 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 4940
imp 4988 89
imp 4989 89
imp 4971 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
spec 4967 5 4201
spec 4993 1 4201
mp 3961 4201 4201
mp 3487 4201 4201
s 4161
+ 5000 1
= 5001 6
imp 5002 89
all 5003
imp 5004 89
s 4934
+ 5006 1
= 5007 6
imp 5008 89
all 5009
imp 5010 89
imp 5011 4939
+ 17 246
spec 355 5013 4201
spec 5012 1 5014
+ 2556 127
+ 5016 1
= 5017 6
imp 5018 89
all 5019
imp 5020 89
= 5001 5016
imp 5022 89
all 5023
imp 5024 89
+ 2556 142
= 5007 5026
imp 5027 89
all 5028
imp 5029 89
+ 5026 1
= 5031 5
imp 5032 89
all 5033
imp 5034 89
= 5007 5
imp 5036 89
all 5037
imp 5038 89
imp 5035 5039
imp 5030 5040
s 4952
+ 5042 1
= 5043 17
imp 5044 89
all 5045
imp 5046 89
= 5043 5
imp 5048 89
all 5049
imp 5050 89
imp 123 5051
imp 5047 5052
all 5053
+ 2556 17
s 5013
spec 140 5056 4201
spec 5054 5055 5057
spec 5041 208 5058
= 5056 5055
= 5000 1
imp 5061 5039
spec 125 5056 4201
spec 5062 5055 5063
+ 51 4970
+ 51 5065
= 1 5016
= 5016 1
+ 51 51
+ 51 5069
+ 5070 17
+ 5070 127
= 5072 1
+ 5069 17
+ 51 5074
+ 5069 127
+ 51 5076
= 5077 319
+ 5069 1
+ 51 319
= 5079 5080
+ 3960 1
+ 51 8
= 5082 5083
all 5084
spec 23 51 4201
spec 5085 51 5086
spec 5081 17 5087
refl 5075
law 5089
subst 5078 5074 5065 5088 5090
+ 5070 1
+ 51 5079
= 5092 5093
spec 5085 5069 5086
spec 5094 17 5095
subst 5073 5075 5066 5091 5096
+ 1 127
= 5016 5098
= 2556 1
+ 5069 51
spec 5081 51 5087
s 5069
= 1 5101
= 5101 1
+ 5069 0
s 5106
= 5107 208
add0 5069
law 5109
refl 5107
law 5111
subst 5108 5106 5069 5110 5112
addS 5069 0
law 5114
subst 5105 5107 5103 5113 5115
refl 5101
law 5117
subst 5104 5101 5103 5116 5118
= 2556 208
= 1 5069
= 5069 1
+ 51 0
s 5123
= 5124 208
add0 51
law 5126
refl 5124
law 5128
subst 5125 5123 51 5127 5129
addS 51 0
law 5131
subst 5122 5124 246 5130 5132
refl 5069
law 5134
subst 5121 5069 246 5133 5135
refl 2556
law 5137
subst 5120 246 5069 5136 5138
subst 5100 5103 5101 5119 5139
subst 5100 5101 5070 5102 5140
refl 5055
law 5142
subst 5099 2556 5070 5141 5143
subst 5068 5071 5066 5097 5144
subst 5067 5055 5066 5145 5143
+ 5065 51
+ 51 127
+ 51 5148
+ 5149 51
= 5150 1
+ 4970 51
+ 51 5152
+ 5148 51
+ 51 5154
= 5155 319
= 5154 1
+ 17 51
+ 51 5158
+ 127 51
+ 51 5160
= 5161 319
= 128 5098
spec 15 17 4201
spec 5163 51 5164
refl 5159
law 5166
subst 5162 5158 4970 5165 5167
+ 5148 1
+ 51 128
= 5169 5170
spec 5085 17 5086
spec 5171 51 5172
subst 5157 5159 5065 5168 5173
refl 5153
law 5175
subst 5156 5152 5065 5174 5176
+ 5149 1
+ 51 5169
= 5178 5179
spec 5085 4970 5086
spec 5180 51 5181
subst 5151 5153 5066 5177 5182
s 5065
= 1 5150
+ 5065 0
s 5186
+ 5149 0
s 5188
= 5189 208
add0 5065
law 5191
refl 5187
law 5193
subst 5190 5186 5065 5192 5194
addS 5065 0
law 5196
subst 5151 5187 5184 5195 5197
refl 5147
law 5199
subst 5185 5147 5184 5198 5200
= 5000 208
= 4161 1
+ 17 5069
+ 127 5069
= 5205 1
+ 127 319
= 5207 5170
+ 142 8
+ 5 143
= 5209 5210
all 5211
spec 34 17 4201
spec 5212 51 5213
spec 5208 51 5214
subst 5206 5159 5065 5168 5215
= 4161 128
refl 5013
law 5218
subst 5217 246 5069 5136 5219
subst 5203 5204 5065 5216 5220
refl 5056
law 5222
subst 5202 5013 5065 5221 5223
subst 5061 5184 5147 5201 5224
subst 5061 5147 5066 5183 5225
subst 5061 5066 5055 5146 5226
mp 5060 5064 5227
mp 5025 5059 5228
+ 2685 127
+ 5230 1
= 5231 6
imp 5232 89
all 5233
imp 5234 89
= 5017 5230
imp 5236 89
all 5237
imp 5238 89
+ 2702 142
= 5031 5240
imp 5241 89
all 5242
imp 5243 89
+ 5240 1
= 5245 5
imp 5246 89
all 5247
imp 5248 89
imp 5249 5035
imp 5244 5250
+ 2556 282
+ 5252 1
= 5253 17
imp 5254 89
all 5255
imp 5256 89
= 5253 5
imp 5258 89
all 5259
imp 5260 89
imp 123 5261
imp 5257 5262
all 5263
+ 2606 17
spec 140 5055 4201
spec 5264 5265 5266
spec 5251 208 5267
= 128 127
imp 5269 89
all 5270
imp 5271 89
+ 2556 1
= 5273 2685
imp 5274 89
all 5275
imp 5276 89
= 5273 2702
imp 5278 89
all 5279
imp 5280 89
+ 2702 5
= 5031 5282
imp 5283 89
all 5284
imp 5285 89
imp 722 5286
imp 5281 5287
= 5273 2407
imp 5289 89
all 5290
imp 5291 89
+ 5055 1
+ 2407 5
= 5293 5294
imp 5295 89
all 5296
imp 5297 89
imp 123 5298
imp 5292 5299
all 5300
= 5273 127
imp 5302 89
all 5303
imp 5304 89
= 5293 150
imp 5306 89
all 5307
imp 5308 89
imp 123 5309
imp 5305 5310
all 5311
all 5312
spec 159 2556 4201
spec 5313 2606 5314
spec 5301 17 5315
spec 5288 17 5316
imp 2572 2686
* 777 4277
= 5319 0
imp 5320 2686
= 184 2820
imp 5322 89
all 5323
imp 5324 89
imp 5325 2591
all 5326
all 5327
s 2399
* 5329 5
s 5330
= 752 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 127
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
imp 5344 89
imp 5328 5345
imp 5346 89
imp 5347 89
imp 262 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
* 810 4421
= 64 5357
imp 5358 89
imp 5356 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5320 89
imp 5365 2619
imp 1782 5366
imp 5367 89
imp 5364 5368
imp 5369 89
imp 5370 89
imp 5321 5371
imp 5372 89
imp 5373 89
imp 5318 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
= 5357 0
imp 5380 1415
* 1249 4560
= 64 5382
imp 5383 89
imp 2701 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5380 89
imp 5390 2619
imp 1782 5391
imp 5392 89
imp 5389 5393
imp 5394 89
imp 5395 89
imp 5381 5396
imp 5397 89
imp 5398 89
imp 2684 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
= 5273 5
imp 5405 89
all 5406
imp 5407 89
imp 5404 5408
= 184 2556
imp 5410 89
all 5411
imp 5412 89
imp 5413 2591
all 5414
all 5415
* 2557 5
s 5417
= 752 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 127
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
imp 5431 89
imp 5416 5432
imp 5433 89
imp 5434 89
imp 262 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
= 59 5357
imp 5444 89
all 5445
imp 5446 89
imp 5443 5447
all 5448
all 5409
imp 5449 5450
imp 5450 5449
imp 5452 89
imp 5451 5453
* 606 3918
= 5455 0
imp 5456 89
imp 770 2591
all 5458
all 5459
imp 5460 864
imp 5461 89
imp 5462 89
imp 262 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
= 59 5382
imp 5472 89
all 5473
imp 5474 89
imp 5471 5475
all 5476
= 5382 0
imp 5478 1415
* 2811 4692
= 64 5480
imp 5481 89
imp 2701 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5478 89
imp 5488 2619
imp 1782 5489
imp 5490 89
imp 5487 5491
imp 5492 89
imp 5493 89
imp 5479 5494
imp 5495 89
imp 5496 89
imp 2684 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 123
all 5503
imp 5477 5504
imp 5504 5477
imp 5506 89
imp 5505 5507
imp 5508 89
imp 5365 5509
imp 1793 5510
imp 5471 503
all 5512
imp 4987 123
all 5514
imp 5513 5515
imp 5515 5513
imp 5517 89
imp 5516 5518
imp 5519 89
imp 1527 5520
imp 1793 5521
all 5522
spec 1576 246 4201
spec 5523 5455 5524
spec 5511 2556 5525
mp 1793 5526 4201
= 0 5455
= 319 5319
imp 5529 89
all 5530
imp 5531 89
= 0 1
imp 5533 89
imp 332 5534
spec 204 0 4201
spec 5535 5455 5536
= 319 4277
imp 5538 89
all 5539
imp 5540 89
= 319 777
imp 5542 89
all 5543
imp 5544 89
= 319 810
imp 5546 89
all 5547
imp 5548 89
* 810 5
= 319 5550
imp 5551 89
all 5552
imp 5553 89
imp 332 5554
imp 5549 5555
spec 339 606 4201
spec 5556 3918 5557
= 0 606
imp 5559 89
= 2 777
imp 5561 89
all 5562
imp 5563 89
imp 5534 332
imp 112 5565
spec 225 0 4201
spec 5566 606 5567
spec 112 606 4201
mp 5564 5568 5569
refl 0
law 5571
subst 206 0 606 4201 5572
mp 3383 4201 5573
intro 5574
mp 5560 5570 5575
mp 5545 5558 5576
= 0 3918
imp 5578 89
= 2 4277
imp 5580 89
all 5581
imp 5582 89
spec 5566 3918 5567
spec 112 3918 4201
mp 5583 5584 5585
spec 5535 3918 5536
= 4339 1
= 1 4277
+ 1 810
= 3142 5590
spec 15 777 4201
spec 5591 51 5592
refl 3918
law 5594
subst 5589 3918 4487 5593 5595
= 4277 1
+ 777 0
s 5598
+ 810 0
s 5600
= 5601 208
add0 777
law 5603
refl 5599
law 5605
subst 5602 5598 777 5604 5606
addS 777 0
law 5608
subst 5597 5599 2725 5607 5609
subst 5589 3918 2725 5610 5595
subst 5588 3918 4487 5593 5611
subst 5588 4487 3918 5596 5612
spec 323 777 4201
subst 332 2725 3918 5613 5614
mp 5541 5587 5615
subst 5589 3918 0 4201 5595
mp 5578 5616 5617
intro 5618
subst 206 0 3918 4201 5572
mp 4275 5619 5620
intro 5621
mp 5579 5586 5622
mp 5541 5577 5623
mp 5532 5537 5624
= 1 5319
refl 5455
law 5627
subst 5626 5455 0 4201 5628
mp 5528 5625 5629
intro 5630
mp 5457 5527 5631
mp 5451 4201 4201
intro 5633
intro 5634
mp 5454 5632 5635
intro 5636
dne 5637
s 2557
s 5639
s 5640
s 5641
s 5642
+ 5643 1
= 5644 5418
imp 5645 89
all 5646
imp 5647 89
+ 5423 5642
= 17 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5648 5654
imp 5655 89
imp 5656 89
imp 5416 5657
imp 5658 89
imp 5659 89
imp 262 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
= 649 5418
imp 5669 89
all 5670
imp 5671 89
+ 5423 142
= 17 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5672 5678
imp 5679 89
imp 5680 89
imp 5416 5681
imp 5682 89
imp 5683 89
imp 262 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5443 119
imp 5692 5693
all 5694
imp 2690 1082
imp 5696 89
imp 5697 89
imp 262 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 2701 119
imp 5706 5707
all 5708
all 5709
spec 1098 246 4201
spec 5710 2556 5711
spec 5695 1 5712
spec 5694 5642 5713
mp 5443 5714 4201
* 2557 246
= 5716 1
+ 51 5070
+ 51 5718
+ 51 5719
+ 51 5720
+ 51 5721
= 1 5642
= 5642 1
+ 5721 51
= 5725 1
+ 5720 51
+ 51 5727
= 5728 319
= 5727 1
+ 5719 51
+ 51 5731
= 5732 319
= 5731 1
+ 5718 51
+ 51 5735
= 5736 319
= 5735 1
+ 5070 51
+ 51 5739
= 5740 319
= 5739 1
+ 51 5101
= 5743 319
refl 5743
law 5745
subst 5744 5101 5070 5102 5746
spec 5094 51 5095
subst 5742 5743 5718 5747 5748
refl 5740
law 5750
subst 5741 5739 5718 5749 5751
+ 5718 1
+ 51 5092
= 5753 5754
spec 5085 5070 5086
spec 5755 51 5756
subst 5738 5740 5719 5752 5757
refl 5736
law 5759
subst 5737 5735 5719 5758 5760
+ 5719 1
+ 51 5753
= 5762 5763
spec 5085 5718 5086
spec 5764 51 5765
subst 5734 5736 5720 5761 5766
refl 5732
law 5768
subst 5733 5731 5720 5767 5769
+ 5720 1
+ 51 5762
= 5771 5772
spec 5085 5719 5086
spec 5773 51 5774
subst 5730 5732 5721 5770 5775
refl 5728
law 5777
subst 5729 5727 5721 5776 5778
+ 5721 1
+ 51 5771
= 5780 5781
spec 5085 5720 5086
spec 5782 51 5783
subst 5726 5728 5722 5779 5784
s 5721
= 1 5725
+ 5721 0
s 5788
= 5789 208
add0 5721
law 5791
refl 5789
law 5793
subst 5790 5788 5721 5792 5794
addS 5721 0
law 5796
subst 5726 5789 5786 5795 5797
refl 5725
law 5799
subst 5787 5725 5786 5798 5800
= 5642 208
= 5641 1
s 5720
= 1 5727
+ 5720 0
s 5806
= 5807 208
add0 5720
law 5809
refl 5807
law 5811
subst 5808 5806 5720 5810 5812
addS 5720 0
law 5814
subst 5730 5807 5804 5813 5815
refl 5727
law 5817
subst 5805 5727 5804 5816 5818
= 5641 208
= 5640 1
s 5719
= 1 5731
+ 5719 0
s 5824
= 5825 208
add0 5719
law 5827
refl 5825
law 5829
subst 5826 5824 5719 5828 5830
addS 5719 0
law 5832
subst 5734 5825 5822 5831 5833
refl 5731
law 5835
subst 5823 5731 5822 5834 5836
= 5640 208
= 5639 1
s 5718
= 1 5735
+ 5718 0
s 5842
= 5843 208
add0 5718
law 5845
refl 5843
law 5847
subst 5844 5842 5718 5846 5848
addS 5718 0
law 5850
subst 5738 5843 5840 5849 5851
refl 5735
law 5853
subst 5841 5735 5840 5852 5854
= 5639 208
= 2557 1
s 5070
= 1 5739
+ 5070 0
s 5860
= 5861 208
add0 5070
law 5863
refl 5861
law 5865
subst 5862 5860 5070 5864 5866
addS 5070 0
law 5868
subst 5742 5861 5858 5867 5869
refl 5739
law 5871
subst 5859 5739 5858 5870 5872
= 2557 208
refl 2557
law 5875
subst 5874 2556 5070 5141 5876
subst 5857 5858 5739 5873 5877
subst 5857 5739 5718 5749 5878
refl 5639
law 5880
subst 5856 2557 5718 5879 5881
subst 5839 5840 5735 5855 5882
subst 5839 5735 5719 5758 5883
refl 5640
law 5885
subst 5838 5639 5719 5884 5886
subst 5821 5822 5731 5837 5887
subst 5821 5731 5720 5767 5888
refl 5641
law 5890
subst 5820 5640 5720 5889 5891
subst 5803 5804 5727 5819 5892
subst 5803 5727 5721 5776 5893
refl 5642
law 5895
subst 5802 5641 5721 5894 5896
subst 5724 5786 5725 5801 5897
subst 5724 5725 5722 5785 5898
subst 5723 5642 5722 5899 5896
* 5718 5069
= 5901 1
+ 5069 5720
spec 5081 5720 5087
* 51 5069
* 5070 5069
+ 5905 5906
= 5907 1
+ 5069 5906
= 5909 5079
= 5906 1
+ 5069 5718
spec 5081 5718 5087
* 5069 5069
+ 5905 5914
= 5915 1
+ 5069 5914
= 5917 5079
= 5914 1
+ 5069 5069
spec 5081 5069 5087
+ 5905 5905
= 5922 1
+ 5069 5905
= 5924 5079
= 5905 1
+ 1584 1584
= 5927 1
+ 51 1584
= 5929 319
spec 56 51 4201
refl 5929
law 5932
subst 5930 1584 51 5931 5933
+ 1 1584
= 5927 5935
refl 5927
law 5937
subst 5936 1584 51 5931 5938
subst 5928 5929 5069 5934 5939
* 51 319
+ 1584 55
= 5941 5942
* 51 8
+ 248 55
= 5944 5945
all 5946
spec 74 51 4201
spec 5947 51 5948
spec 5943 51 5949
subst 5926 5927 5069 5940 5950
refl 5924
law 5952
subst 5925 5905 5069 5951 5953
+ 1 5905
= 5922 5955
refl 5922
law 5957
subst 5956 5905 5069 5951 5958
subst 5923 5924 5920 5954 5959
* 5069 1
+ 55 55
= 5961 5962
* 3960 1
+ 55 59
= 5964 5965
all 5966
spec 80 51 4201
spec 5967 51 5968
spec 5963 5069 5969
subst 5919 5922 5920 5960 5970
subst 5919 5920 5718 5921 5971
refl 5917
law 5973
subst 5918 5914 5718 5972 5974
+ 1 5914
= 5915 5976
refl 5915
law 5978
subst 5977 5905 5069 5951 5979
subst 5916 5917 5912 5975 5980
* 5070 1
+ 55 5961
= 5982 5983
spec 5967 5069 5968
spec 5984 5069 5985
subst 5911 5915 5912 5981 5986
subst 5911 5912 5720 5913 5987
refl 5909
law 5989
subst 5910 5906 5720 5988 5990
+ 1 5906
= 5907 5992
refl 5907
law 5994
subst 5993 5905 5069 5951 5995
subst 5908 5909 5903 5991 5996
* 5718 1
+ 55 5982
= 5998 5999
spec 5967 5070 5968
spec 6000 5069 6001
subst 5902 5907 5903 5997 6002
subst 5902 5903 5722 5904 6003
* 5718 246
= 6005 5998
refl 6005
law 6007
subst 6006 246 5069 5136 6008
* 1 246
= 5716 6010
refl 5716
law 6012
subst 6011 2557 5718 5879 6013
subst 5717 6005 5901 6009 6014
subst 5717 5901 5722 6004 6015
subst 5717 5722 5642 5900 6016
= 184 246
imp 6018 89
all 6019
imp 6020 89
imp 6021 2591
all 6022
all 6023
+ 5639 1
* 2556 5
s 6026
= 6025 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 2557
= 17 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
imp 6040 89
imp 6024 6041
imp 6042 89
imp 6043 89
imp 262 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
= 752 6027
imp 6053 89
all 6054
imp 6055 89
+ 6032 127
= 17 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6056 6062
imp 6063 89
imp 6064 89
imp 6024 6065
imp 6066 89
imp 6067 89
imp 262 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
* 127 246
s 6077
+ 6078 1
= 6079 5418
imp 6080 89
all 6081
imp 6082 89
+ 5423 6077
= 17 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6083 6089
imp 6090 89
imp 6091 89
imp 5416 6092
imp 6093 89
imp 6094 89
imp 262 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6076 6103
imp 880 2591
all 6105
all 6106
= 6079 889
imp 6108 89
all 6109
imp 6110 89
+ 894 6077
= 17 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6111 6117
imp 6118 89
imp 6119 89
imp 6107 6120
imp 6121 89
imp 6122 89
imp 262 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 5471 6131
all 6132
spec 917 246 4201
spec 6133 246 6134
spec 6104 2557 6135
* 246 246
= 6137 1
= 1 2557
subst 6139 2557 5718 5879 5876
* 5069 246
= 6141 5961
refl 6141
law 6143
subst 6142 246 5069 5136 6144
= 6137 6010
refl 6137
law 6147
subst 6146 246 5069 5136 6148
subst 6138 6141 5914 6145 6149
subst 6138 5914 5718 5972 6150
subst 6138 5718 2557 6140 6151
= 5273 1802
imp 6153 89
all 6154
imp 6155 89
+ 1807 246
= 17 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6156 6162
imp 6163 89
imp 6164 89
imp 2594 6165
imp 6166 89
imp 6167 89
imp 262 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
= 6079 6027
imp 6177 89
all 6178
imp 6179 89
+ 6032 6077
= 17 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6180 6186
imp 6187 89
imp 6188 89
imp 6024 6189
imp 6190 89
imp 6191 89
imp 262 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 2605 6200
spec 6133 51 6134
spec 6201 246 6202
spec 1827 246 4201
mp 6176 6203 6204
subst 6076 6137 2557 6152 6205
mp 6052 6136 6206
subst 5443 5716 5642 6017 6207
mp 5668 5715 6208
refl 1
law 6210
subst 1653 1 5642 6209 6211
= 1249 3806
imp 6213 89
all 6214
= 1249 3314
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 6215 89
imp 6220 6221
imp 6221 6220
imp 6223 89
imp 6222 6224
spec 3815 810 4201
mp 6222 4201 4201
intro 6227
intro 6228
mp 6225 6226 6229
intro 6230
dne 6231
imp 6219 4492
imp 4492 6219
imp 6234 89
imp 6233 6235
spec 3557 810 4201
mp 6233 4201 4201
intro 6238
intro 6239
mp 6236 6237 6240
intro 6241
dne 6242
mp 6219 6243 4201
mp 4492 4201 6244
intro 6245
mp 6220 6232 6246
* 5642 1
= 6248 5382
imp 6249 89
all 6250
imp 6251 89
* 5 6
= 2563 6253
imp 6254 89
all 6255
= 6253 3314
imp 6257 89
all 6258
imp 6259 89
imp 6256 89
imp 6260 6261
imp 6261 6260
imp 6263 89
imp 6262 6264
* 1 208
spec 3557 6266 4201
mp 6262 4201 4201
intro 6268
intro 6269
mp 6265 6267 6270
intro 6271
dne 6272
+ 1 51
* 1 6274
= 4155 1
* 1 1
+ 1 6277
= 1 6253
= 6253 1
* 1 319
* 5 3960
= 6282 1
+ 52 6277
+ 3817 427
+ 1 427
= 6285 6286
spec 53 1 4201
refl 6284
law 6289
subst 6287 52 1 6288 6290
* 5 319
+ 3817 59
= 6292 6293
spec 74 1 4201
spec 73 51 6295
spec 6294 1 6296
subst 6283 6284 6278 6291 6297
= 6253 59
= 6 1
spec 15 1 4201
spec 14 51 6301
= 1 4144
= 4144 1
+ 1 0
s 6305
+ 5 0
s 6307
= 6308 208
add0 1
law 6310
refl 6306
law 6312
subst 6309 6305 1 6311 6313
addS 1 0
law 6315
subst 6304 6306 208 6314 6316
refl 6274
law 6318
subst 6303 6274 208 6317 6319
subst 6300 6274 319 6302 6320
refl 6266
law 6322
subst 6299 208 319 6321 6323
subst 6280 6281 6278 6298 6324
subst 6279 6266 6278 6325 6323
= 4155 59
refl 6275
law 6328
subst 6327 6274 319 6302 6329
subst 6276 6281 6278 6298 6330
subst 6276 6278 6266 6326 6331
spec 4159 1 4201
subst 3552 6275 6266 6332 6333
mp 6260 6273 6334
= 6248 5480
imp 6336 89
all 6337
imp 6338 89
spec 6337 1 4201
* 5642 5
= 6341 1
* 2557 2563
* 2557 1801
= 6344 1
* 2557 6253
* 17 183
* 2557 6347
* 1 4692
= 6348 6349
= 1 2811
* 246 17
= 1 6352
+ 51 1801
= 6354 4744
+ 1 6352
+ 1 2811
= 6356 6357
= 6352 2811
imp 6358 6359
* 246 127
+ 1 6361
= 6362 13
= 6361 5
imp 6363 6364
all 6365
spec 46 1801 4201
spec 6366 1249 6367
spec 6360 51 6368
+ 51 6352
= 6370 1
= 1 2299
refl 2811
law 6373
subst 6372 2811 3792 4201 6374
+ 5 5
+ 51 6376
+ 6352 51
= 1 6378
= 6378 1
+ 6376 51
+ 17 17
+ 6382 51
= 6383 1
+ 5 3960
+ 17 319
+ 51 25
= 6386 6387
+ 127 8
+ 5 128
= 6389 6390
all 6391
spec 34 5 4201
spec 6392 51 6393
spec 6388 5 6394
+ 5 4144
+ 17 5158
= 6397 25
= 25 42
spec 15 5 4201
spec 6399 51 6400
refl 6396
law 6402
subst 6398 4144 3960 6401 6403
+ 6382 1
+ 17 25
= 6405 6406
= 174 6389
all 6408
spec 23 5 4201
spec 6409 5 6410
spec 6407 51 6411
subst 6384 6396 6385 6404 6412
subst 6384 6385 6377 6395 6413
= 6378 6274
= 6352 1
* 5069 5
* 5069 17
= 6418 1
+ 248 248
* 51 17
+ 6421 6421
= 6422 1
+ 5 248
+ 17 6421
= 6425 25
spec 56 5 4201
refl 6424
law 6428
subst 6426 248 5 6427 6429
+ 1 6421
= 6422 6431
refl 6420
law 6433
subst 6432 248 5 6427 6434
subst 6423 6424 6376 6430 6435
spec 5963 5 5969
subst 6419 6420 6376 6436 6437
= 6352 1379
refl 1801
law 6440
subst 6439 246 5069 5136 6441
subst 6416 6417 6376 6438 6442
refl 3792
law 6444
subst 6415 1801 6376 6443 6445
subst 6380 6381 6377 6414 6446
subst 6379 3792 6377 6447 6445
= 6370 319
refl 6354
law 6450
subst 6449 1801 6376 6443 6451
subst 6371 6377 3792 6448 6452
subst 6371 3792 2811 6375 6453
subst 6371 2811 4744 4201 6454
mp 6355 6369 6455
subst 6353 1801 1249 6456 6441
refl 1249
law 6458
subst 6351 1249 1801 6457 6459
* 6352 6274
= 6348 6461
= 6348 1
+ 427 427
+ 427 6464
+ 427 6465
+ 5 6466
+ 5 6467
+ 5 6468
+ 5 6469
+ 3792 51
* 1801 6471
+ 6378 51
* 6352 6473
= 1 6474
= 6474 1
+ 51 6377
* 6376 6477
+ 51 6382
+ 51 6479
* 6382 6480
= 6481 1
+ 5 6464
+ 5 6483
+ 6484 6484
+ 1727 1727
+ 17 6486
+ 17 6487
+ 6488 6488
= 6489 1
+ 6483 6484
+ 5 6491
+ 6487 6488
+ 17 6493
= 6494 25
= 6493 1
+ 6464 6484
+ 5 6497
+ 6486 6488
+ 17 6499
= 6500 25
= 6499 1
+ 5 6465
+ 5 6503
+ 427 6504
+ 1727 6486
+ 17 6506
+ 17 6507
+ 1727 6508
= 6509 1
+ 427 6503
+ 5 6511
+ 1727 6507
+ 17 6513
= 6514 25
+ 1727 25
+ 17 1728
= 6516 6517
* 127 127
+ 6519 8
+ 6519 1
+ 5 6521
= 6520 6522
all 6523
spec 34 427 4201
spec 6524 5 6525
spec 6518 6465 6526
refl 6512
law 6528
subst 6515 6511 6467 6527 6529
spec 6518 6503 6526
subst 6510 6512 6468 6530 6531
+ 427 6484
+ 427 6533
+ 1727 6488
+ 1727 6535
= 6536 1728
= 6535 1
+ 427 6483
+ 5 6539
+ 1727 6487
+ 17 6541
= 6542 25
spec 6518 6464 6526
refl 6540
law 6545
subst 6543 6539 6503 6544 6546
spec 6518 6483 6526
subst 6538 6540 6504 6547 6548
refl 6534
law 6550
subst 6537 6533 6504 6549 6551
+ 6486 1
+ 1727 1728
= 6553 6554
+ 6519 5
+ 6556 1
= 6557 6520
all 6558
spec 23 427 4201
spec 6559 427 6560
spec 6555 6484 6561
subst 6502 6534 6505 6552 6562
subst 6502 6505 6468 6532 6563
refl 6498
law 6565
subst 6501 6497 6468 6564 6566
+ 6487 1
+ 17 6553
= 6568 6569
spec 6409 6464 6410
spec 6570 6484 6571
subst 6496 6498 6469 6567 6572
refl 6492
law 6574
subst 6495 6491 6469 6573 6575
+ 6488 1
+ 17 6568
= 6577 6578
spec 6409 6483 6410
spec 6579 6484 6580
subst 6490 6492 6470 6576 6581
* 5 6477
+ 6583 6583
* 17 6480
+ 6585 6585
= 6586 1
+ 6484 6583
+ 6488 6585
= 6589 6577
= 6585 1
* 5 6377
+ 3817 6592
* 17 51
* 17 6479
+ 6594 6595
= 6596 1
+ 5 6592
+ 17 6595
= 6599 25
= 6595 1
* 5 6376
+ 3817 6602
* 17 6382
+ 6594 6604
= 6605 1
+ 5 6602
+ 17 6604
= 6608 25
* 17 25
+ 1727 70
= 6610 6611
* 127 8
+ 163 341
= 6613 6614
all 6615
spec 74 5 4201
spec 6616 5 6617
spec 6612 5 6618
refl 6607
law 6620
subst 6609 6602 6464 6619 6621
+ 1 6604
= 6605 6623
spec 53 5 4201
refl 6603
law 6626
subst 6624 3817 5 6625 6627
subst 6606 6607 6483 6622 6628
* 17 319
+ 6594 70
= 6630 6631
spec 6616 51 6617
spec 6632 6376 6633
subst 6601 6603 6483 6629 6634
refl 6598
law 6636
subst 6600 6592 6483 6635 6637
+ 1 6595
= 6596 6639
refl 6593
law 6641
subst 6640 3817 5 6625 6642
subst 6597 6598 6484 6638 6643
spec 6632 6377 6633
subst 6591 6593 6484 6644 6645
refl 6588
law 6647
subst 6590 6583 6484 6646 6648
+ 1 6585
= 6586 6650
refl 6584
law 6652
subst 6651 6583 6484 6646 6653
subst 6587 6588 6485 6649 6654
* 6382 1
+ 70 70
= 6656 6657
* 150 1
+ 341 59
= 6659 6660
all 6661
spec 80 5 4201
spec 6662 5 6663
spec 6658 6477 6664
subst 6482 6584 6485 6655 6665
subst 6482 6485 6470 6582 6666
* 6376 6471
* 6382 6473
= 6669 6656
= 6473 1
+ 6377 51
+ 6479 51
= 6673 1
+ 51 6381
+ 51 6383
= 6676 319
refl 6675
law 6678
subst 6677 6381 6377 6414 6679
+ 6479 1
+ 51 6405
= 6681 6682
spec 5085 6376 5086
spec 6683 51 6684
subst 6674 6675 6477 6680 6685
= 6473 6274
refl 6471
law 6688
subst 6687 3792 6377 6447 6689
subst 6671 6672 6477 6686 6690
refl 6668
law 6692
subst 6670 6471 6477 6691 6693
* 1 6473
= 6474 6695
refl 6472
law 6697
subst 6696 1801 6376 6443 6698
subst 6476 6668 6478 6694 6699
subst 6476 6478 6470 6667 6700
subst 6475 6472 6470 6701 6698
+ 5 427
* 5718 6703
+ 17 1727
* 5718 6705
= 6706 1
+ 5 6504
+ 6703 6708
+ 17 6508
+ 6705 6710
= 6711 1
+ 427 6708
+ 5 6713
+ 1727 6710
+ 17 6715
= 6716 25
= 6715 1
+ 5 6505
+ 17 6509
= 6720 25
refl 6719
law 6722
subst 6721 6505 6468 6532 6723
spec 6518 6504 6526
subst 6718 6719 6469 6724 6725
refl 6714
law 6727
subst 6717 6713 6469 6726 6728
+ 6705 1
= 6730 6517
spec 6409 427 6410
spec 6731 6708 6732
subst 6712 6714 6470 6729 6733
* 51 6703
* 5070 6703
+ 6735 6736
* 51 6705
* 5070 6705
+ 6738 6739
= 6740 1
+ 6703 6736
+ 6705 6739
= 6743 6730
= 6739 1
+ 6703 6484
+ 6705 6488
= 6747 1
+ 5 6533
+ 17 6535
= 6750 25
refl 6749
law 6752
subst 6751 6533 6504 6549 6753
spec 6731 6484 6732
subst 6748 6749 6708 6754 6755
* 5069 6703
+ 6735 6757
* 5069 6705
+ 6738 6759
= 6760 1
+ 6703 6757
+ 6705 6759
= 6763 6730
= 6759 1
+ 6703 6703
+ 6705 6705
= 6767 1
+ 427 6703
+ 5 6769
+ 1727 6705
+ 17 6771
= 6772 25
spec 6518 427 6526
refl 6770
law 6775
subst 6773 6769 6483 6774 6776
spec 6731 6703 6732
subst 6768 6770 6484 6777 6778
+ 6735 6735
+ 6738 6738
= 6781 1
+ 6703 6735
+ 6705 6738
= 6784 6730
= 6738 1
* 51 427
+ 248 6787
* 51 1727
+ 6421 6789
= 6790 1
+ 5 6787
+ 17 6789
= 6793 25
spec 56 427 4201
refl 6792
law 6796
subst 6794 6787 427 6795 6797
+ 1 6789
= 6790 6799
refl 6788
law 6801
subst 6800 248 5 6427 6802
subst 6791 6792 6703 6798 6803
* 51 25
+ 6421 55
= 6805 6806
spec 5947 5 5948
spec 6807 427 6808
subst 6786 6788 6703 6804 6809
refl 6783
law 6811
subst 6785 6735 6703 6810 6812
+ 1 6738
= 6781 6814
refl 6780
law 6816
subst 6815 6735 6703 6810 6817
subst 6782 6783 6766 6813 6818
spec 5963 6703 5969
subst 6765 6780 6766 6819 6820
subst 6765 6766 6484 6779 6821
refl 6762
law 6823
subst 6764 6757 6484 6822 6824
+ 1 6759
= 6760 6826
refl 6758
law 6828
subst 6827 6735 6703 6810 6829
subst 6761 6762 6746 6825 6830
spec 5984 6703 5985
subst 6745 6758 6746 6831 6832
subst 6745 6746 6708 6756 6833
refl 6742
law 6835
subst 6744 6736 6708 6834 6836
+ 1 6739
= 6740 6838
refl 6737
law 6840
subst 6839 6735 6703 6810 6841
subst 6741 6742 6709 6837 6842
spec 6000 6703 6001
subst 6707 6737 6709 6843 6844
subst 6707 6709 6470 6734 6845
* 5718 6253
* 5718 6347
= 6848 5998
= 6347 1
* 17 4970
= 6851 1
+ 6594 1727
+ 1 1727
= 6853 6854
refl 6285
law 6856
subst 6855 3817 5 6625 6857
spec 6632 5 6633
subst 6852 6285 6703 6858 6859
= 6347 70
= 183 1
= 1 5158
= 5158 1
+ 17 0
s 6865
= 6866 208
add0 5
law 6868
refl 6308
law 6870
subst 6867 6307 5 6869 6871
addS 5 0
law 6873
subst 6864 6308 6 6872 6874
refl 4144
law 6876
subst 6863 4144 6 6875 6877
subst 6862 4144 3960 6401 6878
refl 6253
law 6880
subst 6861 6 3960 6879 6881
subst 6850 6282 6703 6860 6882
refl 6847
law 6884
subst 6849 6253 6703 6883 6885
* 1 6347
= 6348 6887
refl 6346
law 6889
subst 6888 2557 5718 5879 6890
subst 6463 6847 6704 6886 6891
subst 6463 6704 6470 6846 6892
subst 6463 6470 6472 6702 6893
subst 6462 3792 2811 6375 6894
subst 6350 1801 1249 6460 6895
= 6344 2558
refl 6343
law 6898
subst 6897 2563 6253 4201 6899
subst 6345 6346 5382 6896 6900
+ 1 3314
+ 1 6902
+ 1 6903
+ 1 6904
+ 1 6905
+ 1 6906
= 1 6344
* 5718 3314
* 5718 6376
= 6910 1
+ 3314 6905
+ 6376 1
+ 5 8
= 6913 6914
spec 23 1 4201
spec 22 1 6916
spec 6915 6905 6917
* 51 3314
* 5070 3314
+ 6919 6920
* 51 6376
* 5070 6376
+ 6922 6923
= 6924 1
+ 3314 6920
+ 6376 6923
= 6927 6913
= 6923 1
+ 3314 6903
spec 6915 6903 6917
* 5069 3314
+ 6919 6932
* 5069 6376
+ 6922 6934
= 6935 1
+ 3314 6932
+ 6376 6934
= 6938 6913
= 6934 1
+ 3314 3314
spec 6915 3314 6917
+ 6919 6919
+ 6922 6922
= 6944 1
+ 3314 6919
+ 6376 6922
= 6947 6913
= 6922 1
= 6420 1
+ 1 55
= 6424 8
spec 56 1 4201
refl 6951
law 6954
subst 6952 55 1 6953 6955
+ 1 248
= 6420 6957
refl 5962
law 6959
subst 6958 55 1 6953 6960
subst 6950 6951 3314 6956 6961
spec 5947 1 5948
spec 5946 1 6963
subst 6949 5962 3314 6962 6964
refl 6946
law 6966
subst 6948 6919 3314 6965 6967
+ 1 6922
= 6944 6969
refl 6943
law 6971
subst 6970 6919 3314 6965 6972
subst 6945 6946 6941 6968 6973
spec 5963 3314 5969
subst 6940 6943 6941 6974 6975
subst 6940 6941 6903 6942 6976
refl 6937
law 6978
subst 6939 6932 6903 6977 6979
+ 1 6934
= 6935 6981
refl 6933
law 6983
subst 6982 6919 3314 6965 6984
subst 6936 6937 6930 6980 6985
spec 5984 3314 5985
subst 6929 6933 6930 6986 6987
subst 6929 6930 6905 6931 6988
refl 6926
law 6990
subst 6928 6920 6905 6989 6991
+ 1 6923
= 6924 6993
refl 6921
law 6995
subst 6994 6919 3314 6965 6996
subst 6925 6926 6912 6992 6997
spec 6000 3314 6001
subst 6911 6921 6912 6998 6999
subst 6911 6912 6907 6918 7000
* 5718 2563
* 5718 1801
= 7003 5998
= 1801 1
= 6417 1
spec 5963 1 5969
subst 7006 5962 3314 6962 7007
= 1801 64
refl 2563
law 7010
subst 7009 246 5069 5136 7011
subst 7005 5961 3314 7008 7012
refl 7002
law 7014
subst 7004 2563 3314 7013 7015
* 1 1801
= 6344 7017
subst 7018 2557 5718 5879 6899
subst 6345 7002 6909 7016 7019
subst 6345 6909 6907 7001 7020
subst 6908 6343 6907 7021 6899
* 5722 1
* 5722 5
= 7024 1
* 5721 1
+ 55 7026
* 5721 5
+ 248 7028
= 7029 1
+ 1 7026
+ 5 7028
= 7032 8
= 7028 1
* 5720 1
+ 55 7035
* 5720 5
+ 248 7037
= 7038 1
+ 1 7035
+ 5 7037
= 7041 8
= 7037 1
* 5719 1
+ 55 7044
* 5719 5
+ 248 7046
= 7047 1
+ 1 7044
+ 5 7046
= 7050 8
= 7046 1
+ 55 5998
* 5718 5
+ 248 7054
= 7055 1
+ 1 5998
+ 5 7054
= 7058 8
= 7054 1
* 5070 5
+ 248 7061
= 7062 1
+ 1 5982
+ 5 7061
= 7065 8
= 7061 1
+ 248 6417
= 7068 1
+ 1 5961
+ 5 6417
= 7071 8
refl 7070
law 7073
subst 7072 5961 3314 7008 7074
+ 1 6417
= 7068 7076
refl 5983
law 7078
subst 7077 55 1 6953 7079
subst 7069 7070 6902 7075 7080
spec 5984 1 5985
subst 7067 5983 6902 7081 7082
refl 7064
law 7084
subst 7066 5982 6902 7083 7085
+ 1 7061
= 7062 7087
refl 5999
law 7089
subst 7088 55 1 6953 7090
subst 7063 7064 6903 7086 7091
spec 6000 1 6001
subst 7060 5999 6903 7092 7093
refl 7057
law 7095
subst 7059 5998 6903 7094 7096
+ 1 7054
= 7055 7098
refl 7053
law 7100
subst 7099 55 1 6953 7101
subst 7056 7057 6904 7097 7102
= 7044 7053
spec 5967 5718 5968
spec 7104 1 7105
subst 7052 7053 6904 7103 7106
refl 7049
law 7108
subst 7051 7044 6904 7107 7109
+ 1 7046
= 7047 7111
refl 7045
law 7113
subst 7112 55 1 6953 7114
subst 7048 7049 6905 7110 7115
= 7035 7045
spec 5967 5719 5968
spec 7117 1 7118
subst 7043 7045 6905 7116 7119
refl 7040
law 7121
subst 7042 7035 6905 7120 7122
+ 1 7037
= 7038 7124
refl 7036
law 7126
subst 7125 55 1 6953 7127
subst 7039 7040 6906 7123 7128
= 7026 7036
spec 5967 5720 5968
spec 7130 1 7131
subst 7034 7036 6906 7129 7132
refl 7031
law 7134
subst 7033 7026 6906 7133 7135
+ 1 7028
= 7029 7137
refl 7027
law 7139
subst 7138 55 1 6953 7140
subst 7030 7031 6907 7136 7141
= 7023 7027
spec 5967 5721 5968
spec 7143 1 7144
subst 7025 7027 6907 7142 7145
= 6341 64
refl 6248
law 7148
subst 7147 5642 5722 5899 7149
subst 6342 7023 6907 7146 7150
subst 6342 6907 6343 7022 7151
subst 6342 6343 5382 6901 7152
mp 6249 6340 7153
intro 7154
mp 6339 4201 7155
intro 7156
gen 7157
mp 6256 6335 7158
intro 7159
dne 7160
mp 6252 4201 7161
intro 7162
gen 7163
mp 6215 6247 7164
intro 7165
dne 7166
subst 5475 5642 1 6212 7167
intro 7168
gen 7169
mp 5449 5638 7170
spec 5409 2606 7171
= 2702 0
imp 2572 7173
imp 5380 7173
+ 2299 2811
= 184 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 2591
all 7181
all 7182
s 3423
* 7184 5
s 7185
= 752 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 127
= 17 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 7199 89
imp 7183 7200
imp 7201 89
imp 7202 89
imp 262 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 5384
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 5393
imp 7217 89
imp 7218 89
imp 7175 7219
imp 7220 89
imp 7221 89
imp 7174 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 4558 2288
imp 4396 4562
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 4571
imp 7234 89
imp 7235 89
imp 7228 7236
imp 7237 89
imp 7238 89
imp 4367 7239
imp 7240 89
imp 7241 89
all 7242
= 2407 0
imp 2572 7244
imp 5478 7244
= 184 2810
imp 7247 89
all 7248
imp 7249 89
imp 7250 2591
all 7251
all 7252
s 2820
* 7254 5
s 7255
= 752 7256
imp 7257 89
all 7258
imp 7259 89
* 1 7256
+ 7261 127
= 17 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7260 7267
imp 7268 89
imp 7269 89
imp 7253 7270
imp 7271 89
imp 7272 89
imp 262 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 5482
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 5491
imp 7287 89
imp 7288 89
imp 7246 7289
imp 7290 89
imp 7291 89
imp 7245 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
= 2436 5382
imp 7298 89
imp 7211 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
= 2563 69
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 5390 7309
imp 1782 7310
imp 7311 89
imp 7304 7312
imp 7313 89
imp 7314 89
imp 7175 7315
imp 7316 89
imp 7317 89
imp 7174 7318
imp 7319 89
spec 7295 59 4201
imp 2572 3303
imp 4534 3303
imp 4501 2591
all 7324
all 7325
= 752 4508
imp 7327 89
all 7328
imp 7329 89
+ 4513 127
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7330 7336
imp 7337 89
imp 7338 89
imp 7326 7339
imp 7340 89
imp 7341 89
imp 262 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
= 1379 1249
imp 7351 89
imp 7350 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 4543 2568
imp 1782 7358
imp 7359 89
imp 7357 7360
imp 7361 89
imp 7362 89
imp 7323 7363
imp 7364 89
imp 7365 89
imp 7322 7366
imp 7367 89
imp 2572 3383
imp 4666 3383
imp 4634 2591
all 7371
all 7372
= 752 4640
imp 7374 89
all 7375
imp 7376 89
+ 4645 127
= 17 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7377 7383
imp 7384 89
imp 7385 89
imp 7373 7386
imp 7387 89
imp 7388 89
imp 262 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
= 1058 2811
imp 7398 89
imp 7397 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 2644 89
imp 4675 7405
imp 1782 7406
imp 7407 89
imp 7404 7408
imp 7409 89
imp 7410 89
imp 7370 7411
imp 7412 89
imp 7413 89
imp 7369 7414
imp 7415 89
imp 4690 3303
imp 7350 4694
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 4703
imp 7423 89
imp 7424 89
imp 7417 7425
imp 7426 89
imp 7427 89
imp 7322 7428
imp 7429 89
* 1 163
= 7431 5480
imp 7432 89
imp 7281 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
= 2563 163
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 5488 7443
imp 1782 7444
imp 7445 89
imp 7438 7446
imp 7447 89
imp 7448 89
imp 7246 7449
imp 7450 89
imp 7451 89
imp 7245 7452
imp 7453 89
imp 7430 7454
imp 7416 7455
imp 4700 7456
imp 4675 7457
imp 1793 7458
imp 2572 4368
imp 4782 4368
= 184 3149
imp 7462 89
all 7463
imp 7464 89
imp 7465 2591
all 7466
all 7467
s 2299
* 7469 5
s 7470
= 752 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 127
= 17 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
imp 7484 89
imp 7468 7485
imp 7486 89
imp 7487 89
imp 262 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
= 1379 2299
imp 7497 89
imp 7496 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 4791 2568
imp 1782 7504
imp 7505 89
imp 7503 7506
imp 7507 89
imp 7508 89
imp 7461 7509
imp 7510 89
imp 7511 89
imp 7460 7512
imp 7513 89
imp 4806 3383
imp 7397 4810
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 4819
imp 7521 89
imp 7522 89
imp 7515 7523
imp 7524 89
imp 7525 89
imp 7369 7526
imp 7527 89
+ 777 606
= 7529 0
imp 2572 7530
= 5480 0
imp 7532 7530
+ 3149 2761
= 184 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 2591
all 7539
all 7540
s 7176
* 7542 5
s 7543
= 752 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 127
= 17 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
imp 7557 89
imp 7541 7558
imp 7559 89
imp 7560 89
imp 262 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
* 2299 4808
= 2436 7570
imp 7571 89
imp 7569 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7532 89
imp 7578 7309
imp 1782 7579
imp 7580 89
imp 7577 7581
imp 7582 89
imp 7583 89
imp 7533 7584
imp 7585 89
imp 7586 89
imp 7531 7587
imp 7588 89
imp 7528 7589
imp 7514 7590
imp 4816 7591
imp 4791 7592
imp 1793 7593
all 7594
= 2299 0
imp 7596 89
imp 2572 4534
imp 7596 4534
= 184 3219
imp 7600 89
all 7601
imp 7602 89
imp 7603 2591
all 7604
all 7605
s 2761
* 7607 5
s 7608
= 752 7609
imp 7610 89
all 7611
imp 7612 89
* 1 7609
+ 7614 127
= 17 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
imp 7622 89
imp 7606 7623
imp 7624 89
imp 7625 89
imp 262 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
= 1379 2761
imp 7635 89
imp 7634 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7597 2568
imp 1782 7642
imp 7643 89
imp 7641 7644
imp 7645 89
imp 7646 89
imp 7599 7647
imp 7648 89
imp 7649 89
imp 7598 7650
imp 7651 89
+ 810 17
= 7653 0
imp 2572 7654
= 7570 0
imp 7656 7654
+ 3219 777
= 184 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 2591
all 7663
all 7664
+ 2761 599
s 7666
* 7667 5
s 7668
= 752 7669
imp 7670 89
all 7671
imp 7672 89
* 1 7669
+ 7674 127
= 17 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7673 7680
imp 7681 89
imp 7682 89
imp 7665 7683
imp 7684 89
imp 7685 89
imp 262 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
* 2761 4882
= 2436 7695
imp 7696 89
imp 7694 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7656 89
imp 7703 7309
imp 1782 7704
imp 7705 89
imp 7702 7706
imp 7707 89
imp 7708 89
imp 7657 7709
imp 7710 89
imp 7711 89
imp 7655 7712
imp 7713 89
imp 4901 7714
imp 7652 7715
imp 4890 7716
imp 7597 7717
imp 1793 7718
all 7719
all 7720
= 2761 0
imp 7722 89
= 4882 0
imp 7724 89
imp 7722 1350
= 1379 3149
imp 7727 89
imp 3398 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7723 2568
imp 1782 7734
imp 7735 89
imp 7733 7736
imp 7737 89
imp 7738 89
imp 7726 7739
imp 7740 89
imp 7741 89
imp 3382 7742
imp 7743 89
imp 7724 1233
+ 3219 51
= 64 7746
imp 7747 89
imp 2664 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7725 2619
imp 1782 7754
imp 7755 89
imp 7753 7756
imp 7757 89
imp 7758 89
imp 7745 7759
imp 7760 89
imp 7761 89
imp 2650 7762
imp 7763 89
imp 2572 2394
= 7695 0
imp 7766 2394
imp 2403 2591
all 7768
all 7769
imp 7770 2424
imp 7771 89
imp 7772 89
imp 262 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
* 3149 7746
= 2436 7782
imp 7783 89
imp 7781 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7766 89
imp 7790 7309
imp 1782 7791
imp 7792 89
imp 7789 7793
imp 7794 89
imp 7795 89
imp 7767 7796
imp 7797 89
imp 7798 89
imp 7765 7799
imp 7800 89
imp 7764 7801
imp 7744 7802
imp 7725 7803
imp 7723 7804
imp 1793 7805
all 7806
all 7807
all 7808
= 3149 0
imp 7810 89
imp 7810 1350
= 1379 3219
imp 7813 89
imp 3398 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7811 2568
imp 1782 7820
imp 7821 89
imp 7819 7822
imp 7823 89
imp 7824 89
imp 7812 7825
imp 7826 89
imp 7827 89
imp 3382 7828
imp 7829 89
imp 2664 2371
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 2291 2619
imp 1782 7836
imp 7837 89
imp 7835 7838
imp 7839 89
imp 7840 89
imp 2355 7841
imp 7842 89
imp 7843 89
imp 2650 7844
imp 7845 89
* 3149 142
= 7847 0
imp 7848 2394
* 3219 282
= 2436 7850
imp 7851 89
imp 7781 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7848 89
imp 7858 7309
imp 1782 7859
imp 7860 89
imp 7857 7861
imp 7862 89
imp 7863 89
imp 7849 7864
imp 7865 89
imp 7866 89
imp 7765 7867
imp 7868 89
imp 7846 7869
imp 7830 7870
imp 2291 7871
imp 7811 7872
imp 1793 7873
all 7874
all 7875
all 7876
all 7877
imp 3398 2331
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 2289 2568
imp 1782 7884
imp 7885 89
imp 7883 7886
imp 7887 89
imp 7888 89
imp 2298 7889
imp 7890 89
imp 7891 89
imp 3382 7892
imp 7893 89
imp 7781 2439
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 2445 7309
imp 1782 7900
imp 7901 89
imp 7899 7902
imp 7903 89
imp 7904 89
imp 2398 7905
imp 7906 89
imp 7907 89
imp 7765 7908
imp 7909 89
imp 7846 7910
imp 7894 7911
imp 2291 7912
imp 2289 7913
imp 1793 7914
all 7915
all 7916
all 7917
all 7918
all 7919
spec 2472 246 4201
spec 7920 810 7921
spec 7878 4421 7922
spec 7809 599 7923
spec 7721 282 7924
spec 7595 5 7925
spec 7459 1 7926
mp 1793 7927 4201
mp 4543 7928 4201
= 0 4421
= 319 4560
imp 7931 89
all 7932
imp 7933 89
spec 5535 4421 5536
= 4638 1
= 1 4560
+ 2811 1
= 7938 6357
spec 15 1249 4201
spec 7939 51 7940
refl 4421
law 7942
subst 7937 4421 4744 7941 7943
= 4560 1
+ 1249 0
s 7946
+ 2811 0
s 7948
= 7949 208
add0 1249
law 7951
refl 7947
law 7953
subst 7950 7946 1249 7952 7954
addS 1249 0
law 7956
subst 7945 7947 4506 7955 7957
subst 7937 4421 4506 7958 7943
subst 7936 4421 4744 7941 7959
subst 7936 4744 4421 7944 7960
spec 323 1249 4201
subst 332 4506 4421 7961 7962
mp 7934 7935 7963
subst 7937 4421 0 4201 7943
mp 7930 7964 7965
intro 7966
mp 4568 7929 7967
mp 7368 7968 4201
mp 7241 7969 4201
mp 7320 7321 7970
intro 7971
mp 7297 4201 7972
intro 7973
gen 7974
mp 7243 4201 7975
intro 7976
dne 7977
mp 7227 4201 7978
intro 7979
gen 7980
mp 4417 4201 7981
intro 7982
dne 7983
mp 5379 7172 7984
mp 5277 5317 7985
spec 107 17 4201
mp 5272 7986 7987
mp 5239 5268 7988
= 5265 208
= 5230 1
imp 7991 5249
spec 125 5265 4201
spec 7992 208 7993
= 1 6
refl 208
law 7996
subst 7995 208 3489 4201 7997
+ 17 3488
+ 4301 127
= 1 8000
= 8000 1
+ 127 3559
+ 142 128
+ 127 143
= 8004 8005
+ 282 8
+ 5 1344
= 8007 8008
all 8009
spec 34 127 4201
spec 8010 17 8011
spec 8006 142 8012
+ 127 148
+ 282 127
+ 142 8015
= 8016 143
+ 1 282
= 1344 8018
spec 15 142 4201
spec 8019 17 8020
refl 8014
law 8022
subst 8017 148 3559 8021 8023
+ 4301 1
+ 142 1344
= 8025 8026
+ 562 1
= 8028 8007
all 8029
spec 23 127 4201
spec 8030 142 8031
spec 8027 17 8032
subst 8002 8014 8003 8024 8033
subst 8002 8003 7999 8013 8034
refl 3489
law 8036
subst 8001 3489 7999 8035 8037
= 5230 5098
spec 8019 127 8020
refl 5265
law 8041
subst 8039 2606 3488 8040 8042
subst 7991 3489 7999 8035 8043
subst 7991 7999 3489 8038 8044
subst 7991 3489 208 7998 8045
mp 7990 7994 8046
mp 5235 7989 8047
mp 5021 5229 8048
mp 5005 5015 8049
mp 4166 4999 8050
intro 8051
mp 4169 4998 8052
intro 8053
mp 4172 4997 8054
intro 8055
mp 4995 4996 8056
intro 8057
intro 8058
mp 3490 4201 4201
intro 8060
intro 8061
mp 3492 4201 8062
intro 8063
dne 8064
mp 3490 8059 8065
intro 8066
intro 4999
intro 8068
mp 3492 4201 8069
intro 8070
dne 8071
mp 3487 8067 8072
intro 8073
mp 3493 4201 4201
intro 8075
intro 8076
mp 3962 4201 8077
intro 8078
dne 8079
mp 3493 8074 8080
intro 8081
intro 4998
intro 8083
mp 3962 4201 8084
intro 8085
dne 8086
mp 3961 8082 8087
intro 8088
mp 3963 8089 4201
mp 4969 4201 8090
intro 8091
gen 8092
mp 3965 4201 8093
intro 8094
dne 8095
mp 4951 4201 8096
intro 8097
gen 8098
mp 3968 4933 8099
intro 8100
dne 8101
intro 8102
intro 8103
intro 8104
intro 8105
intro 8106
intro 8107
intro 8108
intro 8109
intro 8110
gen 8111
gen 8112
gen 8113
gen 8114
gen 8115
gen 8116
gen 8117
mp 4194 4211 8118
intro 8119
imp 4159 4150
imp 4150 4159
imp 8122 89
imp 8121 8123
spec 4086 1 4201
spec 4085 6274 8125
mp 8122 4201 4201
intro 8127
intro 8128
mp 8124 8126 8129
intro 8130
dne 8131
spec 4153 1 4201
mp 4150 4201 4201
intro 8134
intro 8135
mp 4152 8133 8136
intro 8137
dne 8138
mp 3783 8139 4201
intro 8140
mp 4150 8132 8141
gen 8142
mp 4160 8120 8143
intro 8144
imp 3552 4091
imp 4091 3552
imp 8147 89
imp 8146 8148
imp 8149 89
imp 4148 8150
imp 8150 4148
imp 8152 89
imp 8151 8153
spec 4142 1 4201
spec 4141 51 8155
mp 8151 4201 4201
intro 8157
intro 8158
mp 8154 8156 8159
intro 8160
dne 8161
mp 4148 8162 4201
mp 8146 4201 4201
intro 8164
intro 8165
mp 8149 8163 8166
intro 8167
dne 8168
mp 3552 8169 4201
mp 4091 4201 8170
intro 8171
intro 8172
mp 4149 4201 8173
mp 8152 4201 4201
intro 8175
intro 8176
mp 8154 8156 8177
intro 8178
dne 8179
mp 3552 4201 4201
intro 8181
dne 8182
intro 8183
mp 8146 4201 8184
mp 4091 4201 4201
intro 8186
dne 8187
intro 8188
mp 8147 8185 8189
intro 8190
mp 8150 8180 8191
intro 8192
mp 4150 8174 8193
intro 8194
gen 8195
mp 4154 8145 8196
intro 8197
+ 142 1801
= 8199 4094
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
= 127 3314
imp 8207 89
all 8208
imp 8209 89
imp 8210 3552
imp 3552 8210
imp 8212 89
imp 8211 8213
imp 8214 89
imp 8206 8215
imp 8215 8206
imp 8217 89
imp 8216 8218
imp 8219 89
spec 4112 5 4201
spec 8220 1 8221
mp 4107 4201 4201
intro 8223
intro 8224
mp 4110 8222 8225
intro 8226
dne 8227
+ 2393 1801
+ 6382 2563
= 8229 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
+ 148 1801
+ 2393 2563
= 8238 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
+ 127 2563
= 8199 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8246 8254
+ 282 17
+ 8256 1801
= 8257 8239
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
+ 282 1801
= 8265 8247
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8264 8272
all 8273
all 8255
all 8275
spec 4126 246 4201
spec 8276 5 8277
spec 8274 1 8278
spec 8255 1 8279
+ 0 1801
= 8281 8230
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
+ 0 2563
= 8229 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
+ 2606 1801
= 8297 8289
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
= 8281 4094
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
= 8297 4094
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8311 8318
imp 8304 8319
+ 2685 1801
= 8321 8247
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
= 8321 4094
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 4101 8335
imp 8328 8336
all 8337
imp 4101 8206
imp 8254 8339
all 8340
all 8341
spec 1972 246 4201
spec 8342 8 8343
spec 8338 0 8344
spec 8320 3314 8345
= 2563 18
imp 8347 89
all 8348
imp 8349 89
+ 17 1801
= 8351 8289
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 2618 8358
spec 2008 246 4201
spec 8359 8 8360
imp 4136 8350
imp 8350 4136
imp 8363 89
imp 8362 8364
spec 3557 8 4201
mp 8362 4201 4201
intro 8367
intro 8368
mp 8365 8366 8369
intro 8370
dne 8371
mp 4136 8372 4201
mp 8350 8361 8373
mp 8296 8346 8374
+ 6382 1801
= 8376 8289
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
+ 127 127
+ 8384 1801
= 8385 4094
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
+ 8384 2563
= 8351 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8392 8400
= 8351 8247
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 4101 8408
all 8409
spec 1995 246 4201
spec 8410 3314 8411
spec 8401 0 8412
= 2563 6376
imp 8414 89
all 8415
imp 8416 89
spec 8359 3314 8360
= 6376 3314
imp 8419 89
all 8420
imp 8421 89
imp 8422 8417
imp 8417 8422
imp 8424 89
imp 8423 8425
spec 3557 3314 4201
mp 8423 4201 4201
intro 8428
intro 8429
mp 8426 8427 8430
intro 8431
dne 8432
= 3314 3314
spec 8420 1 4201
refl 3314
law 8436
mp 8434 8435 8437
intro 8438
mp 8422 8433 8439
mp 8417 8418 8440
mp 8383 8413 8441
mp 8288 8375 8442
mp 8237 8280 8443
mp 4101 8228 8444
intro 8445
mp 4137 4201 8446
mp 8363 4201 4201
intro 8448
intro 8449
mp 8365 8366 8450
intro 8451
dne 8452
imp 8358 2618
spec 1940 246 4201
spec 8454 8 8455
= 8297 8393
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8392 8318
imp 8463 8464
spec 8338 3314 8344
spec 8465 0 8466
imp 8254 8246
imp 8272 8264
all 8469
all 8468
all 8471
spec 4131 246 4201
spec 8472 5 8473
spec 8470 1 8474
spec 8468 1 8475
mp 4108 4201 4201
intro 8477
intro 8478
mp 4110 8222 8479
intro 8480
dne 8481
mp 4106 8482 4201
mp 4101 8476 8483
mp 8237 8467 8484
mp 8383 8485 8441
mp 8296 8456 8486
mp 8350 8453 8487
intro 8488
mp 4138 8447 8489
intro 8490
gen 8491
gen 8492
mp 4143 8198 8493
intro 8494
+ 8015 2961
+ 2606 2965
= 8496 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
* 606 5
+ 1141 8505
+ 2685 2337
= 8506 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
* 599 17
+ 8015 8515
= 8516 8497
imp 8517 89
all 8518
imp 8519 89
spec 8512 5 4201
spec 8518 1 4201
= 8516 1
+ 1943 17
+ 282 8515
+ 8525 127
= 8526 1
+ 1944 17
+ 142 2961
+ 8529 127
= 8530 1
* 1 282
+ 8532 3561
+ 2606 2961
= 1 8534
= 8534 1
+ 3561 8532
+ 3488 937
= 8538 1
+ 8532 127
+ 17 8540
+ 937 1
+ 127 8542
+ 937 128
= 8543 8544
spec 5212 8532 5213
spec 8545 127 8546
+ 127 8532
+ 17 8548
+ 142 937
+ 127 8550
= 8551 128
+ 1 142
= 143 8553
spec 15 127 4201
spec 8554 8532 8555
refl 8549
law 8557
subst 8552 8548 8540 8556 8558
+ 3488 1
= 8560 8005
+ 142 5
+ 8562 1
= 8563 5209
all 8564
spec 23 17 4201
spec 8565 127 8566
spec 8561 8532 8567
subst 8539 8549 8541 8559 8568
subst 8539 8541 8533 8547 8569
+ 3488 2961
= 8571 8560
* 1 599
= 2965 8573
spec 66 282 4201
spec 8574 1 8575
refl 3562
law 8577
subst 8572 1283 8532 8576 8578
+ 1 2961
= 8534 8580
spec 8554 17 8555
refl 4115
law 8583
subst 8581 2393 3561 8582 8584
subst 8536 3562 8537 8579 8585
subst 8536 8537 8533 8570 8586
subst 8535 4115 8533 8587 8584
+ 8540 17
+ 937 142
+ 8590 127
= 8591 1
+ 8532 2393
+ 937 2606
= 8594 8542
refl 8593
law 8596
subst 8595 2393 3561 8582 8597
+ 8590 1
+ 937 143
= 8599 8600
* 17 606
+ 8602 5
+ 8603 1
+ 8602 8
= 8604 8605
all 8606
spec 23 8532 4201
spec 8607 127 8608
spec 8601 17 8609
subst 8592 8593 8533 8598 8610
= 8530 5098
= 8529 1
= 8529 143
refl 1944
law 8615
subst 8614 1283 8532 8576 8616
subst 8613 8548 8540 8556 8617
refl 8528
law 8619
subst 8612 1944 8540 8618 8620
subst 8531 8589 8533 8611 8621
subst 8531 8533 4115 8588 8622
= 8526 5098
refl 8524
law 8625
subst 8624 1943 1944 4201 8626
subst 8527 8528 4115 8623 8627
+ 283 3559
= 1 8526
+ 283 142
+ 8631 17
* 17 599
+ 8633 282
+ 8634 127
= 8635 1
+ 283 148
+ 8633 8015
+ 8633 1
= 8638 8639
refl 8637
law 8641
subst 8640 148 3559 8021 8642
+ 8634 1
+ 8633 1344
= 8644 8645
* 127 606
+ 8647 5
+ 8648 1
+ 8647 8
= 8649 8650
all 8651
spec 23 283 4201
spec 8652 142 8653
spec 8646 17 8654
subst 8636 8637 8629 8643 8655
= 8525 1
+ 142 283
spec 8019 283 8020
= 8525 1344
spec 8574 5 8575
refl 1943
law 8662
subst 8660 1942 283 8661 8663
subst 8657 8658 8631 8659 8664
subst 8624 1943 8631 8665 8626
subst 8527 8632 8629 8656 8666
subst 8630 8524 8629 8667 8626
+ 3559 283
+ 127 282
+ 8670 8633
= 8671 1
+ 17 8631
+ 127 8639
+ 8633 128
= 8674 8675
spec 5212 283 5213
spec 8676 142 8677
+ 17 8658
+ 282 8633
+ 127 8680
= 8681 128
refl 8679
law 8683
subst 8682 8658 8631 8659 8684
+ 8670 1
+ 127 1344
= 8686 8687
spec 8565 142 8566
spec 8688 283 8689
subst 8672 8679 8673 8685 8690
subst 8672 8673 8629 8678 8691
+ 8670 8515
= 8693 8686
refl 3560
law 8695
subst 8694 1942 283 8661 8696
+ 1 8515
= 8516 8698
refl 4114
law 8700
subst 8699 148 3559 8021 8701
subst 8523 3560 8669 8697 8702
subst 8523 8669 8629 8692 8703
subst 8523 8629 8524 8668 8704
subst 8523 8524 4115 8628 8705
mp 4116 8522 8706
intro 8707
mp 8520 8521 8708
intro 8709
mp 8514 4201 8710
intro 8711
gen 8712
mp 1947 4201 8713
intro 8714
dne 8715
mp 8504 4201 8716
intro 8717
gen 8718
mp 1950 4201 8719
intro 8720
dne 8721
intro 8722
gen 8723
gen 8724
gen 8725
gen 8726
mp 4132 8495 8727
intro 8728
+ 599 8505
+ 282 2337
= 8730 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
= 8525 3681
imp 8739 89
all 8740
imp 8741 89
spec 8736 5 4201
spec 8740 1 4201
+ 17 1943
+ 17 1944
= 8745 8746
+ 1 8525
+ 1 8529
= 8748 8749
= 8525 8529
imp 8750 8751
* 606 127
+ 599 8753
+ 1 8754
= 8755 13
= 8754 5
imp 8756 8757
all 8758
spec 46 1943 4201
spec 8759 1944 8760
spec 8752 17 8761
+ 127 8525
= 8763 1
+ 127 8529
= 1 8765
= 8765 1
= 8765 128
refl 8746
law 8769
subst 8768 1944 8540 8618 8770
subst 8767 8541 8533 8547 8771
subst 8766 8746 8533 8772 8770
subst 8536 8533 8746 8773 8587
subst 8523 4115 8746 8774 4201
= 1 8516
subst 8776 4114 8629 8704 8701
= 8763 128
refl 8745
law 8779
subst 8778 1943 8631 8665 8780
subst 8764 8673 8629 8678 8781
subst 8764 8629 4114 8777 8782
subst 8764 4114 8746 8775 8783
mp 8747 8762 8784
mp 1945 8744 8785
intro 8786
mp 8742 8743 8787
intro 8788
mp 8738 4201 8789
intro 8790
gen 8791
mp 4118 4201 8792
intro 8793
dne 8794
mp 3688 4201 8795
intro 8796
gen 8797
mp 4121 4201 8798
intro 8799
dne 8800
intro 8801
gen 8802
gen 8803
gen 8804
gen 8805
mp 4127 8729 8806
intro 8807
spec 3557 1 4201
mp 3554 4201 4201
intro 8810
intro 8811
mp 3556 8809 8812
intro 8813
dne 8814
spec 8454 1 8455
= 4093 8289
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
+ 142 2563
= 4093 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8206 4101
imp 8831 8832
spec 8342 1 8343
spec 8341 5 8834
spec 8833 0 8835
= 8351 8824
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8206 8843
spec 8410 5 8411
spec 8844 1 8845
mp 4101 8846 4201
mp 8408 8836 8847
spec 8359 5 8360
imp 4078 2567
imp 2567 4078
imp 8851 89
imp 8850 8852
spec 3557 5 4201
mp 8850 4201 4201
intro 8855
intro 8856
mp 8853 8854 8857
intro 8858
dne 8859
mp 4078 8860 4201
mp 2567 8849 8861
mp 8823 8848 8862
mp 8358 8816 8863
mp 2618 8815 8864
intro 8865
mp 4102 4201 8866
mp 8851 4201 4201
intro 8868
intro 8869
mp 8853 8854 8870
intro 8871
dne 8872
spec 8454 5 8455
= 8265 4094
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 4101 8881
imp 8272 8882
all 8883
spec 8342 5 8343
spec 8884 1 8885
spec 8340 0 8886
spec 8410 1 8411
spec 8409 5 8888
mp 8408 8889 8847
mp 4101 8887 8890
spec 8359 1 8360
mp 3553 4201 4201
intro 8893
intro 8894
mp 3556 8809 8895
intro 8896
dne 8897
mp 3552 8898 4201
mp 2618 8892 8899
mp 8358 8891 8900
mp 8823 8874 8901
mp 2567 8873 8902
intro 8903
mp 4103 8867 8904
intro 8905
intro 8906
mp 4107 4201 8907
= 6354 4094
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
+ 51 2563
= 4093 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
= 8199 8916
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8915 8206
imp 8930 8931
spec 8884 51 8885
spec 8932 1 8933
imp 4049 89
all 8935
imp 3767 89
all 8937
imp 8938 89
spec 1892 5 4201
spec 8939 246 8940
imp 3523 1520
= 3533 142
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 3532 8947
imp 8948 89
imp 3528 8949
imp 8950 89
imp 8942 8951
imp 8952 89
imp 8953 980
imp 8210 89
all 8954
imp 8955 8956
imp 8956 8955
imp 8958 89
imp 8957 8959
spec 3790 17 4201
mp 8957 4201 4201
intro 8962
intro 8963
mp 8960 8961 8964
intro 8965
dne 8966
mp 8955 8967 4201
spec 8954 1 8968
mp 4049 8969 4201
spec 8409 17 8888
+ 282 2563
= 8351 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8953 8979
= 1 142
imp 1415 8981
= 1877 282
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 466 8987
imp 8988 89
imp 328 8989
imp 8990 89
imp 8982 8991
imp 8992 89
+ 599 341
= 1930 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 8993 9001
all 9002
spec 2119 17 4201
spec 9003 246 9004
spec 8980 1 9005
mp 4049 9006 4201
mp 8843 8971 9007
subst 8881 1 51 8970 9008
mp 8930 4201 9009
intro 9010
gen 9011
mp 8936 8941 9012
intro 9013
dne 9014
mp 8923 8934 9015
= 8351 8916
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
spec 8409 51 8888
imp 3544 89
all 9025
spec 1892 1 4201
spec 1891 246 9027
imp 4079 4051
imp 4051 4079
imp 9030 89
imp 9029 9031
spec 3790 5 4201
mp 9029 4201 4201
intro 9034
intro 9035
mp 9032 9033 9036
intro 9037
dne 9038
imp 8210 4078
imp 4078 8210
imp 9041 89
imp 9040 9042
mp 9041 4201 4201
intro 9044
intro 9045
mp 9043 4201 9046
intro 9047
dne 9048
mp 4078 9049 4201
mp 8210 4201 9050
intro 9051
mp 4079 9039 9052
spec 4050 1 9053
mp 3544 9054 4201
imp 4049 8843
+ 282 341
= 1930 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 3767 9064
all 9065
spec 2119 5 4201
spec 9066 246 9067
spec 9056 1 9068
mp 3544 9069 4201
mp 8408 8889 9070
subst 8206 1 51 9055 9071
mp 8923 4201 9072
intro 9073
gen 9074
mp 9026 9028 9075
intro 9076
dne 9077
mp 9023 9024 9078
mp 8915 9016 9079
mp 4101 4201 9080
intro 9081
= 8199 8289
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 8311 8206
imp 9089 9090
spec 8884 0 8885
spec 9091 1 9092
mp 8823 9093 8862
spec 8409 0 8888
mp 4102 4201 4201
intro 9096
intro 9097
mp 4105 4201 9098
intro 9099
dne 9100
mp 4078 9101 4201
mp 3552 8898 9102
mp 2618 8892 9103
mp 8358 9095 9104
mp 8311 9094 9105
mp 4101 4201 9106
intro 9107
mp 4079 9082 9108
intro 9109
dne 9110
intro 9111
mp 4108 8908 9112
intro 9113
gen 9114
gen 9115
mp 4113 8808 9116
intro 9117
imp 3523 980
= 3533 51
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 3532 9124
imp 9125 89
imp 3528 9126
imp 9127 89
imp 9119 9128
imp 9129 89
imp 9130 980
all 9131
imp 4092 9132
imp 9132 4092
imp 9134 89
imp 9133 9135
spec 3790 51 4201
mp 9134 4201 4201
intro 9138
intro 9139
mp 9136 9137 9140
intro 9141
dne 9142
= 6354 8916
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
+ 51 69
+ 51 70
= 9151 9152
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 1415 980
= 1877 51
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 466 9165
imp 9166 89
imp 328 9167
imp 9168 89
imp 9160 9169
imp 9170 89
imp 9171 980
all 9172
imp 1652 9173
imp 9159 9174
= 9151 3748
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9171 1767
all 9183
imp 201 9184
imp 9182 9185
all 9186
spec 3773 51 4201
spec 9187 51 9188
spec 9175 246 9189
= 8351 4094
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
spec 3630 246 4201
spec 9197 51 9198
mp 9150 9190 9199
+ 246 0
= 9201 246
spec 1780 0 4201
= 9201 1
refl 246
law 9205
subst 1787 246 5069 5136 9206
= 9201 6305
refl 9201
law 9209
subst 9208 246 5069 5136 9210
subst 9204 5106 5069 5110 9211
subst 9204 5069 246 9207 9212
mp 9202 9203 9213
intro 9214
mp 1782 9200 9215
mp 9132 9143 9216
mp 4092 9118 9217
intro 9218
imp 4074 89
imp 9220 4066
imp 4066 9220
imp 9222 89
imp 9221 9223
spec 3790 59 4201
mp 9222 4201 4201
intro 9226
intro 9227
mp 9224 9225 9228
intro 9229
dne 9230
= 1 163
imp 3523 9232
= 3533 161
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 3532 9238
imp 9239 89
imp 3528 9240
imp 9241 89
imp 9233 9242
imp 9243 89
imp 9244 980
all 9245
imp 3785 9246
imp 8956 9247
spec 4069 5 4201
spec 9248 1 9249
mp 4079 9039 4201
mp 4051 9250 9251
spec 3790 1 4201
mp 3786 4201 4201
intro 9254
intro 9255
mp 3789 9253 9256
intro 9257
dne 9258
mp 3783 9259 4201
mp 3785 9252 9260
mp 4066 9231 9261
mp 4074 9262 4201
intro 9263
dne 9264
intro 9265
intro 9266
mp 4081 4201 9267
= 436 3314
imp 9269 89
all 9270
imp 9271 89
= 2563 436
imp 9273 89
all 9274
imp 9275 89
imp 9272 9276
imp 9276 9272
imp 9278 89
imp 9277 9279
spec 3557 69 4201
mp 9278 4201 4201
intro 9282
intro 9283
mp 9280 9281 9284
intro 9285
dne 9286
* 246 1379
= 9288 69
spec 9274 1379 4201
* 5 127
* 246 9291
= 9292 1
* 17 2563
* 127 1801
= 9295 341
refl 9294
law 9297
subst 9296 2563 5 4201 9298
+ 1379 1379
= 1 9295
= 9295 1
* 17 3314
* 127 6376
= 9304 1
+ 163 163
= 9306 1
+ 1379 70
+ 9291 163
+ 9291 1
= 9309 9310
= 341 1058
spec 66 17 4201
spec 9312 1 9313
refl 9308
law 9315
subst 9311 70 1379 9314 9316
+ 1 163
= 9306 9318
refl 6657
law 9320
subst 9319 70 1379 9314 9321
subst 9307 9308 9300 9317 9322
* 142 8
+ 1974 1428
= 9324 9325
all 9326
spec 74 17 4201
spec 9327 1 9328
spec 6615 1 9329
subst 9305 6657 9300 9323 9330
subst 9296 2563 3314 7013 9298
subst 9302 9303 9300 9331 9332
subst 9301 9294 9300 9333 9298
* 5069 1379
* 5069 9291
= 9336 1
* 51 1379
+ 9338 9338
* 51 9291
+ 9340 9340
= 9341 1
+ 1379 9338
+ 9291 9340
= 9344 9310
spec 56 1379 4201
refl 9343
law 9347
subst 9345 9338 1379 9346 9348
+ 1 9340
= 9341 9350
refl 9339
law 9352
subst 9351 9338 1379 9346 9353
subst 9342 9343 9300 9349 9354
spec 5963 1379 5969
subst 9337 9339 9300 9355 9356
* 1 9291
= 9292 9358
refl 9288
law 9360
subst 9359 246 5069 5136 9361
subst 9293 9335 9300 9357 9362
subst 9293 9300 9294 9334 9363
subst 9293 9294 69 9299 9364
mp 9289 9290 9365
intro 9366
mp 9276 9287 9367
mp 9272 4201 9368
intro 9369
gen 9370
mp 2617 8899 9371
intro 9372
dne 9373
intro 9374
mp 4079 4201 4201
mp 3552 9375 9376
mp 4074 4201 9377
intro 9378
* 246 64
= 9380 69
spec 9274 64 4201
* 5 17
* 246 9383
= 9384 1
* 2563 5
* 1801 17
= 9387 1379
refl 9386
law 9389
subst 9388 2563 17 4201 9390
+ 64 64
= 1 9387
= 9387 1
* 3314 5
* 6376 1
+ 59 59
= 9396 9397
spec 80 1 4201
spec 79 1 9399
spec 9398 5 9400
subst 9388 2563 3314 7013 9390
subst 9394 9395 9392 9401 9402
subst 9393 9386 9392 9403 9390
* 5069 64
* 5069 9383
= 9406 1
* 51 64
+ 9408 9408
* 51 9383
+ 9410 9410
= 9411 1
+ 64 9408
+ 9383 9410
+ 9383 1
= 9414 9415
spec 56 64 4201
refl 9413
law 9418
subst 9416 9408 64 9417 9419
+ 1 9410
= 9411 9421
refl 9409
law 9423
subst 9422 9408 64 9417 9424
subst 9412 9413 9392 9420 9425
spec 5963 64 5969
subst 9407 9409 9392 9426 9427
* 1 9383
= 9384 9429
refl 9380
law 9431
subst 9430 246 5069 5136 9432
subst 9385 9405 9392 9428 9433
subst 9385 9392 9386 9404 9434
subst 9385 9386 69 9391 9435
mp 9381 9382 9436
intro 9437
mp 9276 9287 9438
mp 9272 4201 9439
intro 9440
gen 9441
mp 2566 8861 9442
intro 9443
dne 9444
mp 4074 4201 9445
intro 9446
mp 4079 9379 9447
intro 9448
dne 9449
intro 9450
mp 4082 9268 9451
intro 9452
gen 9453
gen 9454
mp 4087 9219 9455
intro 9456
+ 436 1801
= 9458 8916
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
+ 2068 69
= 9466 9152
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
= 1 436
imp 1415 9474
= 1877 2068
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 466 9480
imp 9481 89
imp 328 9482
imp 9483 89
imp 9475 9484
imp 9485 89
imp 9486 980
all 9487
imp 1652 9488
imp 9473 9489
+ 2396 69
= 9491 3748
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
= 1 2068
imp 1415 9499
= 1877 2396
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 466 9505
imp 9506 89
imp 328 9507
imp 9508 89
imp 9500 9509
imp 9510 89
imp 9511 1767
all 9512
imp 201 9513
imp 9498 9514
all 9515
spec 3773 59 4201
spec 9516 51 9517
spec 9490 246 9518
+ 2068 1801
= 9520 4094
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
+ 1584 2563
= 8351 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
refl 59
law 9536
+ 6421 2563
= 9520 9538
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 4101 9545
imp 8930 9546
= 8265 8916
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
+ 1138 1801
= 9555 9538
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 4101 9562
imp 9554 9563
all 9564
+ 599 1801
= 9566 8824
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
* 599 127
+ 9574 1801
+ 161 2563
= 9575 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 4101 9583
imp 9573 9584
all 9585
all 9586
= 8265 8824
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
= 9555 9576
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 4101 9601
imp 9594 9602
all 9603
all 9604
all 9605
spec 4036 246 4201
spec 9606 5 9607
spec 9587 51 9608
spec 9565 1 9609
spec 9547 51 9610
spec 8954 1 4201
mp 4049 9612 4201
subst 8881 1 51 9613 9008
mp 8930 4201 9614
intro 9615
gen 9616
mp 8936 8941 9617
intro 9618
dne 9619
mp 8923 9611 9620
spec 4050 1 4201
mp 3544 9622 4201
subst 8206 1 51 9623 9071
mp 8923 4201 9624
intro 9625
gen 9626
mp 9026 9028 9627
intro 9628
dne 9629
mp 9023 9621 9630
subst 9535 59 59 9537 9631
subst 9527 1584 51 5931 9632
mp 9465 9519 9633
mp 1782 9634 9215
intro 9635
intro 9636
gen 9637
gen 9638
mp 4070 9457 9639
intro 9640
+ 2068 2961
= 9642 4023
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
+ 2068 2965
= 4022 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
+ 2487 8505
+ 2396 2337
= 9658 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
+ 2396 8505
+ 17 2337
= 9667 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
= 9658 9668
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9675 9682
imp 9666 9683
* 606 282
* 777 5
+ 9685 9686
+ 127 3086
= 9687 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
+ 127 9686
+ 17 3086
= 9696 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
= 9687 9697
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9704 9711
imp 9695 9712
all 9713
+ 142 5550
+ 127 3191
= 9715 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
+ 127 5550
+ 17 3191
= 9724 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
= 9715 9725
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9732 9739
imp 9723 9740
all 9741
all 9742
spec 1972 142 4201
spec 9743 163 9744
spec 9714 69 9745
spec 9684 70 9746
+ 8515 8505
* 282 17
+ 9749 2337
= 9748 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 8738 9757
+ 606 9686
= 9759 9688
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
* 606 17
+ 9767 9686
+ 436 3086
= 9768 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9766 9776
all 9777
+ 161 5550
+ 436 3191
= 9779 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9723 9787
all 9788
all 9789
spec 3998 142 4201
spec 9790 127 9791
spec 9778 17 9792
spec 9758 5 9793
mp 3688 9794 4201
mp 9657 9747 9795
+ 142 8505
+ 127 2337
= 9797 9798
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
+ 2192 8505
+ 2197 2337
= 9806 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9805 9814
+ 282 9686
= 9816 9688
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
+ 2187 9686
+ 2197 3086
= 9824 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9823 9832
all 9833
+ 2192 5550
+ 2197 3191
= 9835 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9723 9843
all 9844
all 9845
spec 4012 142 4201
spec 9846 5 9847
spec 9834 1 9848
spec 9815 17 9849
mp 4021 9850 4201
mp 9649 9796 9851
intro 9852
intro 9853
gen 9854
gen 9855
gen 9856
gen 9857
gen 9858
mp 4037 9641 9859
intro 9860
+ 884 2961
* 127 142
+ 9863 2965
= 9862 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
* 142 599
+ 9872 8505
* 142 282
+ 9874 2337
= 9873 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
* 599 436
+ 884 9883
= 9884 9864
imp 9885 89
all 9886
imp 9887 89
spec 9880 69 4201
* 282 69
+ 2192 9890
* 282 70
+ 2197 9892
= 9891 9893
spec 9886 70 4201
= 9884 1
* 17 1943
* 127 8525
= 9898 1
* 17 1944
* 127 8529
= 9901 1
* 1 2187
+ 9903 2197
* 599 163
+ 9863 9905
= 1 9906
= 9906 1
+ 2197 9903
+ 9863 1
+ 1 9863
= 9910 9911
spec 15 2197 4201
spec 9912 9903 9913
= 9906 9910
= 9905 1
* 282 1379
* 599 9291
= 9918 1
* 1 9749
* 5 9574
= 9921 59
spec 8574 17 8575
refl 9920
law 9924
subst 9922 9749 2187 9923 9925
* 8532 17
* 937 1
* 5 2965
= 9928 9929
spec 86 1 4201
spec 85 282 9931
spec 9930 17 9932
* 1283 17
* 2961 127
= 9935 1058
refl 9934
law 9937
subst 9936 1283 8532 8576 9938
= 1 9935
* 2961 1
* 599 59
= 9941 9942
* 8505 1
* 606 59
= 9944 9945
all 9946
spec 86 282 4201
spec 9947 1 9948
spec 9943 17 9949
subst 9940 9934 9917 9950 9938
subst 9919 9934 9927 9939 9951
subst 9919 9927 9920 9933 9952
subst 9919 9920 9903 9926 9953
= 9905 2965
refl 9892
law 9956
subst 9955 70 1379 9314 9957
subst 9916 9917 9903 9954 9958
refl 9893
law 9960
subst 9915 9892 9903 9959 9961
subst 9908 9909 9904 9914 9962
subst 9907 9893 9904 9963 9961
* 17 8540
* 127 8590
= 9966 1
* 17 8532
+ 9968 2197
* 127 937
+ 9970 9863
= 9971 9911
= 9970 1
* 1379 282
* 9291 1
* 5 341
= 9975 9976
spec 85 17 9931
spec 9977 282 9978
* 70 282
* 163 599
= 9981 8573
refl 9980
law 9983
subst 9982 70 1379 9314 9984
= 1 9981
* 163 1
* 127 59
= 9987 9988
* 1974 1
* 142 59
= 9990 9991
all 9992
spec 86 17 4201
spec 9993 1 9994
spec 9989 282 9995
subst 9986 9980 9968 9996 9984
subst 9973 9980 9974 9985 9997
subst 9973 9974 9903 9979 9998
refl 9969
law 10000
subst 9972 9968 9903 9999 10001
* 127 8542
+ 9970 341
= 10003 10004
spec 9327 8532 9328
spec 10005 127 10006
subst 9967 9969 9904 10002 10007
= 9901 341
refl 9900
law 10010
subst 10009 1944 8540 8618 10011
subst 9902 9965 9904 10008 10012
subst 9902 9904 9893 9964 10013
= 9898 341
refl 9897
law 10016
subst 10015 1943 1944 4201 10017
subst 9899 9900 9893 10014 10018
* 5 2187
+ 10020 2192
= 1 9898
* 17 8631
* 127 8634
= 10024 1
* 17 283
+ 10026 2192
* 127 8633
+ 10028 884
+ 1 884
= 10029 10030
= 10028 1
* 9383 282
* 2197 1
* 17 341
= 10034 10035
all 9989
spec 86 5 4201
spec 10037 17 10038
spec 10036 282 10039
* 69 282
* 436 599
= 10042 8573
spec 9312 5 9313
refl 10041
law 10045
subst 10043 69 9383 10044 10046
= 1 10042
* 127 70
= 1235 10049
spec 9993 5 9994
spec 10050 282 10051
subst 10048 10041 10026 10052 10046
subst 10032 10041 10033 10047 10053
subst 10032 10033 10020 10040 10054
refl 10027
law 10056
subst 10031 10026 10020 10055 10057
* 127 8639
+ 10028 341
= 10059 10060
spec 9327 283 9328
spec 10061 142 10062
subst 10025 10027 10021 10058 10063
subst 10015 1943 8631 8665 10017
subst 9899 10023 10021 10064 10065
subst 10022 9897 10021 10066 10017
+ 2192 10020
+ 884 1
= 10069 10030
spec 15 2192 4201
spec 10070 10020 10071
= 9884 10069
= 9883 1
* 282 9383
* 599 2197
= 10076 1
* 5 9749
* 17 9574
= 10079 70
refl 10078
law 10081
subst 10080 9749 2187 9923 10082
* 283 17
* 8633 1
* 17 2965
= 10085 10086
spec 10037 282 10038
spec 10087 17 10088
* 1942 17
* 8515 127
= 10091 1058
refl 10090
law 10093
subst 10092 1942 283 8661 10094
= 1 10091
* 8515 1
* 599 70
= 10097 10098
spec 9947 5 9948
spec 10099 17 10100
subst 10096 10090 10075 10101 10094
subst 10077 10090 10084 10095 10102
subst 10077 10084 10078 10089 10103
subst 10077 10078 10020 10083 10104
= 9883 2965
refl 9890
law 10107
subst 10106 69 9383 10044 10108
subst 10074 10075 10020 10105 10109
refl 9891
law 10111
subst 10073 9890 10020 10110 10112
subst 9896 10068 10021 10072 10113
subst 9896 10021 9897 10067 10114
subst 9896 9897 9893 10019 10115
mp 9894 9895 10116
intro 10117
mp 9888 9889 10118
intro 10119
mp 9882 4201 10120
intro 10121
gen 10122
mp 1947 4201 10123
intro 10124
dne 10125
mp 9871 4201 10126
intro 10127
gen 10128
mp 1950 4201 10129
intro 10130
dne 10131
intro 10132
gen 10133
gen 10134
gen 10135
gen 10136
mp 4013 9861 10137
intro 10138
+ 1138 9883
= 10140 9650
imp 10141 89
all 10142
imp 10143 89
spec 9664 69 4201
+ 161 9890
+ 436 9892
= 10146 10147
spec 10142 70 4201
= 10140 1
* 1943 17
* 8525 127
= 10152 1
* 1944 17
* 8529 127
= 10155 1
+ 2068 9905
= 1 10157
= 10157 1
+ 1 9905
= 10157 10160
* 1 142
= 1428 10162
spec 66 127 4201
spec 10163 17 10164
refl 10147
law 10166
subst 10161 436 2197 10165 10167
subst 10159 9893 9909 9962 10168
subst 10159 9909 9904 9914 10169
subst 10158 10147 9904 10170 10167
* 8540 17
* 8590 127
= 10173 1
+ 9927 436
* 937 127
+ 10176 2068
= 10177 1
+ 9903 436
* 127 599
* 5 10180
+ 10181 2068
+ 10181 1
= 10182 10183
refl 10179
law 10185
subst 10184 436 2197 10165 10186
+ 1 2068
= 10177 10188
= 10176 1
subst 10190 9920 9903 9926 9933
refl 10175
law 10192
subst 10189 9927 9903 10191 10193
subst 10178 10179 9904 10187 10194
* 8590 1
+ 9928 1428
= 10196 10197
* 8603 1
* 8602 1
+ 10200 59
= 10199 10201
all 10202
spec 80 8532 4201
spec 10203 127 10204
spec 10198 17 10205
subst 10174 10175 9904 10195 10206
= 10155 1058
refl 10154
law 10209
subst 10208 1944 8540 8618 10210
subst 10156 10172 9904 10207 10211
subst 10156 9904 10147 10171 10212
= 10152 1058
refl 10151
law 10215
subst 10214 1943 1944 4201 10216
subst 10153 10154 10147 10213 10217
= 1 10152
* 8631 17
* 8634 127
= 10221 1
+ 10084 161
* 8633 127
+ 10224 1138
= 10225 1
+ 10020 161
* 17 10180
+ 10228 1138
+ 10228 1
= 10229 10230
= 1283 8532
spec 66 142 4201
spec 10232 17 10233
refl 10227
law 10235
subst 10231 161 2192 10234 10236
+ 1 1138
= 10225 10238
= 10224 1
subst 10240 10078 10020 10083 10089
refl 10223
law 10242
subst 10239 10084 10020 10241 10243
subst 10226 10227 10021 10237 10244
* 8634 1
+ 10085 1283
= 10246 10247
* 8648 1
* 8647 1
+ 10250 59
= 10249 10251
all 10252
spec 80 283 4201
spec 10253 142 10254
spec 10248 17 10255
subst 10222 10223 10021 10245 10256
subst 10214 1943 8631 8665 10216
subst 10153 10220 10021 10257 10258
subst 10219 10151 10021 10259 10216
+ 1 9883
= 10140 10261
refl 10146
law 10263
subst 10262 161 2192 10234 10264
subst 10150 9891 10068 10113 10265
subst 10150 10068 10021 10072 10266
subst 10150 10021 10151 10260 10267
subst 10150 10151 10147 10218 10268
mp 10148 10149 10269
intro 10270
mp 10144 10145 10271
intro 10272
mp 9666 4201 10273
intro 10274
gen 10275
mp 1947 4201 10276
intro 10277
dne 10278
mp 9657 4201 10279
intro 10280
gen 10281
mp 1950 4201 10282
intro 10283
dne 10284
intro 10285
gen 10286
gen 10287
gen 10288
gen 10289
mp 3999 10139 10290
intro 10291
imp 1292 3832
all 10293
all 10294
= 247 1298
imp 10296 89
all 10297
imp 10298 89
+ 1303 51
= 17 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10299 10305
imp 10306 89
imp 10307 89
imp 10295 10308
imp 10309 89
imp 10310 89
imp 262 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
= 2563 599
imp 10320 89
all 10321
imp 10322 89
imp 3322 3832
all 10324
all 10325
= 247 3328
imp 10327 89
all 10328
imp 10329 89
+ 3333 51
= 17 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10330 10336
imp 10337 89
imp 10338 89
imp 10326 10339
imp 10340 89
imp 10341 89
imp 262 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 4318
imp 4229 10351
imp 3318 10352
imp 2289 10353
imp 4218 10354
imp 3308 10355
imp 3304 10356
imp 4213 10357
imp 4334 3832
all 10359
all 10360
= 247 4341
imp 10362 89
all 10363
imp 10364 89
+ 4346 51
= 17 10366
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 10365 10371
imp 10372 89
imp 10373 89
imp 10361 10374
imp 10375 89
imp 10376 89
imp 262 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 4479
imp 4366 10386
imp 4330 10387
imp 3304 10388
imp 3313 10389
imp 4217 10390
imp 3406 10391
imp 4326 10392
all 10393
imp 4501 3832
all 10395
all 10396
= 247 4508
imp 10398 89
all 10399
imp 10400 89
+ 4513 51
= 17 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10401 10407
imp 10408 89
imp 10409 89
imp 10397 10410
imp 10411 89
imp 10412 89
imp 262 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 4611
imp 4533 10422
imp 4497 10423
imp 3406 10424
imp 4493 10425
imp 3312 10426
imp 4404 10427
imp 4488 10428
all 10429
all 10430
+ 4506 1
= 10432 4640
imp 10433 89
all 10434
imp 10435 89
+ 4645 1249
= 17 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
imp 10444 89
imp 4637 10445
imp 10446 89
imp 10447 89
imp 262 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 4634 3832
all 10457
all 10458
imp 10459 4654
imp 10460 89
imp 10461 89
imp 262 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
= 810 562
imp 10471 3494
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 4731 10479
imp 4714 10480
imp 4689 10481
imp 10470 10482
imp 10456 10483
imp 4630 10484
imp 4404 10485
imp 4626 10486
imp 4492 10487
imp 4543 10488
imp 4621 10489
all 10490
all 10491
all 10492
imp 7465 4767
all 10494
all 10495
= 3326 7471
imp 10497 89
all 10498
imp 10499 89
+ 7476 606
= 17 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 10500 10506
imp 10507 89
imp 10508 89
imp 10496 10509
imp 10510 89
imp 10511 89
imp 262 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 7465 3832
all 10521
all 10522
= 3357 7471
imp 10524 89
all 10525
imp 10526 89
+ 7476 599
= 17 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10527 10533
imp 10534 89
imp 10535 89
imp 10523 10536
imp 10537 89
imp 10538 89
imp 262 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 4666 1415
imp 2701 4669
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 4678
imp 10554 89
imp 10555 89
imp 10548 10556
imp 10557 89
imp 10558 89
imp 2684 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 3502
imp 4830 10565
imp 4805 10566
imp 10547 10567
imp 10520 10568
imp 6219 10569
imp 4543 10570
imp 4750 10571
imp 4625 10572
imp 4675 10573
imp 4745 10574
all 10575
all 10576
all 10577
all 10578
+ 51 2811
= 2299 10580
imp 3322 4865
all 10582
all 10583
imp 10584 3342
imp 10585 89
imp 10586 89
imp 262 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10326 3370
imp 10596 89
imp 10597 89
imp 262 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 7596 1350
= 64 2761
imp 10608 89
imp 3398 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 7597 2619
imp 1782 10615
imp 10616 89
imp 10614 10617
imp 10618 89
imp 10619 89
imp 10607 10620
imp 10621 89
imp 10622 89
imp 3382 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 4904 3503
imp 10628 10629
imp 10606 10630
imp 10595 10631
imp 3318 10632
imp 2289 10633
imp 4848 10634
imp 4749 10635
imp 4791 10636
imp 10581 10637
all 10638
all 10639
all 10640
all 10641
all 10642
= 2761 4212
= 2563 3149
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
v n18
* 5 10650
s 10651
+ 10652 1
= 10653 288
imp 10654 89
all 10655
imp 10656 89
+ 293 10651
= 142 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 10657 10663
imp 10664 89
imp 281 10665
imp 3322 10666
all 10667
all 10668
imp 10669 3342
imp 10670 89
imp 10671 89
imp 262 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 7764 89
all 10681
imp 10682 89
imp 10683 3503
imp 3420 10684
imp 10606 10685
imp 10680 10686
imp 3318 10687
imp 2289 10688
imp 10649 10689
imp 3308 10690
imp 3304 10691
imp 10644 10692
all 10693
all 10694
all 10695
all 10696
all 10697
all 10698
= 3149 2407
= 2563 3219
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
v n19
* 5 10706
s 10707
+ 10708 1
= 10709 288
imp 10710 89
all 10711
imp 10712 89
+ 293 10707
= 142 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10713 10719
imp 10720 89
imp 281 10721
imp 3322 10722
all 10723
all 10724
imp 10725 3342
imp 10726 89
imp 10727 89
imp 262 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
= 7658 0
imp 10737 1233
+ 4751 810
= 64 10739
imp 10740 89
imp 2664 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10737 89
imp 10747 2619
imp 1782 10748
imp 10749 89
imp 10746 10750
imp 10751 89
imp 10752 89
imp 10738 10753
imp 10754 89
imp 10755 89
imp 2650 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 3503
imp 3420 10762
imp 3381 10763
imp 10736 10764
imp 3318 10765
imp 2289 10766
imp 10705 10767
imp 3308 10768
imp 3304 10769
imp 10700 10770
all 10771
all 10772
all 10773
all 10774
all 10775
all 10776
all 10777
spec 3521 599 4201
spec 10778 51 10779
spec 10699 282 10780
spec 10643 142 10781
spec 10579 127 10782
spec 10493 51 10783
spec 10431 17 10784
spec 10394 5 10785
spec 10358 1 10786
mp 3865 10787 4201
mp 2289 10788 4201
= 606 3806
imp 10790 89
all 10791
imp 4330 89
imp 10792 89
imp 10793 10794
imp 10794 10793
imp 10796 89
imp 10795 10797
spec 3815 599 4201
mp 10795 4201 4201
intro 10800
intro 10801
mp 10798 10799 10802
intro 10803
dne 10804
imp 4330 3308
imp 3308 4330
imp 10807 89
imp 10806 10808
spec 3557 599 4201
mp 10806 4201 4201
intro 10811
intro 10812
mp 10809 10810 10813
intro 10814
dne 10815
mp 4330 10816 4201
mp 3308 4201 10817
intro 10818
mp 10793 10805 10819
spec 3306 1 4201
= 8916 4212
+ 1 1801
+ 1 606
= 10823 10824
= 1801 606
imp 10825 10826
= 6356 13
= 6352 5
imp 10828 10829
all 10830
spec 46 2563 4201
spec 10831 599 10832
spec 10827 51 10833
= 6354 1
refl 606
law 10836
subst 3120 606 3806 4201 10837
+ 51 3314
= 1 3792
= 3792 1
+ 3314 51
= 6381 1
+ 1 319
+ 5 319
= 10845 5083
spec 34 1 4201
spec 33 51 10847
spec 10846 1 10848
+ 1 6274
= 6396 8
refl 10850
law 10852
subst 10851 6274 319 6302 10853
spec 6915 51 6917
subst 10843 10850 10844 10854 10855
subst 10843 10844 10839 10849 10856
= 3792 6274
refl 3806
law 10859
subst 10858 2563 3314 7013 10860
subst 10841 10842 10839 10857 10861
subst 10840 3806 10839 10862 10860
= 6354 319
refl 8916
law 10865
subst 10864 2563 3314 7013 10866
subst 10835 10839 3806 10863 10867
subst 10835 3806 606 10838 10868
subst 10835 606 4212 4201 10869
mp 10822 10834 10870
mp 10320 10821 10871
intro 10872
mp 3308 4201 10873
intro 10874
gen 10875
mp 10792 10820 10876
intro 10877
dne 10878
mp 10323 10789 10879
mp 3866 10880 4201
mp 2291 10881 4201
mp 3870 10882 4201
mp 3897 10883 4201
spec 3862 142 4201
mp 10319 10884 10885
mp 3914 10886 4201
mp 3940 10887 4201
mp 3959 10888 4201
intro 10889
intro 10890
intro 10891
intro 10892
intro 10893
intro 10894
intro 10895
intro 10896
intro 10897
gen 10898
gen 10899
gen 10900
gen 10901
gen 10902
gen 10903
gen 10904
mp 3985 10292 10905
intro 10906
= 184 650
imp 10908 89
all 10909
imp 10910 89
imp 10911 3832
all 10912
all 10913
* 1628 5
s 10915
= 247 10916
imp 10917 89
all 10918
imp 10919 89
* 1 10916
+ 10921 51
= 17 10922
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 10920 10927
imp 10928 89
imp 10929 89
imp 10914 10930
imp 10931 89
imp 10932 89
imp 262 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 3862 10941
all 10942
imp 266 3832
all 10944
all 10945
imp 10946 306
imp 10947 89
imp 10948 89
imp 262 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
ind 3862
spec 317 51 4201
mp 10957 10958 10959
imp 880 3832
all 10961
all 10962
imp 10963 996
imp 10964 89
imp 10965 89
imp 262 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 770 3832
all 10975
all 10976
imp 10977 864
imp 10978 89
imp 10979 89
imp 262 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
* 127 51
s 10989
+ 10990 1
= 10991 889
imp 10992 89
all 10993
imp 10994 89
+ 894 10989
= 17 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10995 11001
imp 11002 89
imp 11003 89
imp 10963 11004
imp 11005 89
imp 11006 89
imp 262 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 10988 11015
all 11016
spec 917 51 4201
spec 11017 1 11018
spec 11016 51 11019
mp 3862 11020 4201
subst 10974 1584 51 5931 11021
intro 11022
gen 11023
mp 10943 10960 11024
mp 3863 10907 11025
intro 11026
imp 3523 206
+ 1801 1
= 11029 17
imp 11030 89
imp 3532 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 3528 11036
imp 11037 89
imp 11028 11038
imp 11039 89
imp 11040 89
all 11041
spec 2062 1 4201
spec 2061 246 11043
= 17 3806
imp 11045 89
all 11046
imp 11047 89
= 127 3806
imp 11049 89
all 11050
imp 11051 89
= 17 3792
spec 11050 5 4201
imp 3523 1415
+ 6352 1
= 11056 127
imp 11057 89
imp 3532 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 3528 11063
imp 11064 89
imp 11055 11065
imp 11066 89
imp 3523 1233
+ 6361 1
= 11069 142
imp 11070 89
imp 3532 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 3528 11076
imp 11077 89
imp 11068 11078
imp 11079 89
imp 8953 11057
imp 11080 11081
= 11056 282
imp 11083 89
imp 3532 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 3528 11089
imp 11090 89
imp 11055 11091
imp 11092 89
imp 3523 8981
= 3533 282
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 3532 11099
imp 11100 89
imp 3528 11101
imp 11102 89
imp 11094 11103
imp 11104 89
= 11029 142
imp 11105 11106
imp 11093 11107
all 11108
= 2037 599
imp 11110 89
imp 2036 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 580 11116
imp 11117 89
imp 1417 11118
imp 11119 89
= 1 282
imp 1233 11121
= 1859 599
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 510 11127
imp 11128 89
imp 580 11129
imp 11130 89
imp 11122 11131
imp 11132 89
= 1844 282
imp 11133 11134
imp 11120 11135
all 11136
all 11137
spec 2107 17 4201
spec 11138 246 11139
spec 11109 5 11140
spec 11082 1 11141
mp 11067 11142 4201
mp 4049 11143 4201
= 6378 11056
subst 1653 1 51 8970 6211
subst 11145 51 1 11146 6445
subst 6380 11029 17 11144 11147
subst 6379 3792 17 11148 6445
mp 11053 11054 11149
intro 11150
mp 11052 4201 11151
intro 11152
gen 11153
mp 8936 8941 11154
intro 11155
dne 11156
mp 11048 4201 11157
intro 11158
gen 11159
mp 11042 11044 11160
intro 11161
dne 11162
intro 11163
mp 3811 4201 11164
refl 5
law 11166
subst 1767 5 3806 4201 11167
spec 3804 1 4201
subst 3783 3806 5 11168 11169
mp 4079 4201 11170
intro 11171
gen 11172
mp 3809 4201 11173
intro 11174
dne 11175
intro 11176
mp 3812 11165 11177
intro 11178
gen 11179
mp 3816 11027 11180
intro 11181
spec 3798 1 4201
imp 3803 3797
imp 3797 3803
imp 11185 89
imp 11184 11186
spec 3557 3806 4201
mp 11184 4201 4201
intro 11189
intro 11190
mp 11187 11188 11191
intro 11192
dne 11193
mp 3803 11194 4201
mp 3797 11183 11195
intro 11196
gen 11197
mp 3805 11182 11198
intro 11199
= 2563 6378
imp 11201 89
spec 3795 5 4201
spec 11202 1 11203
mp 3793 11204 4201
mp 89 4201 11205
intro 11206
gen 11207
mp 3795 4201 11208
intro 11209
dne 11210
intro 11211
gen 11212
mp 3799 11200 11213
intro 11214
imp 219 89
s 6378
+ 11217 1
= 11218 6378
imp 11219 89
all 11220
imp 11221 89
spec 196 3792 4201
+ 6378 1
= 11224 6378
imp 11225 89
all 11226
imp 11227 89
+ 6361 51
s 11229
+ 11230 1
= 11231 11229
imp 11232 89
all 11233
imp 11234 89
+ 11229 1
= 11236 5
imp 11237 89
all 11238
imp 11239 89
= 11231 5
imp 11241 89
all 11242
imp 11243 89
imp 11240 11244
imp 11235 11245
* 246 142
+ 11247 51
s 11248
+ 11249 1
= 11250 17
imp 11251 89
all 11252
imp 11253 89
= 11250 5
imp 11255 89
all 11256
imp 11257 89
imp 123 11258
imp 11254 11259
all 11260
s 3792
spec 140 11262 4201
spec 11261 3792 11263
spec 11246 3792 11264
* 246 183
+ 11266 1
= 11267 6378
imp 11268 89
all 11269
imp 11270 89
= 11218 11266
imp 11272 89
all 11273
imp 11274 89
* 246 386
= 11231 11276
imp 11277 89
all 11278
imp 11279 89
+ 11276 1
= 11281 5
imp 11282 89
all 11283
imp 11284 89
imp 11285 11244
imp 11280 11286
* 246 6
spec 11261 11288 11263
spec 11287 3792 11289
= 11262 11288
= 11217 1
imp 11292 11244
spec 125 11262 4201
spec 11293 11288 11294
= 1 11266
= 11266 1
* 5069 3960
* 5069 4970
= 11299 1
+ 3960 3960
+ 4970 4970
= 11302 1
+ 51 6385
+ 17 4970
+ 51 11305
= 11306 319
refl 11304
law 11308
subst 11307 6385 6377 6395 11309
+ 4970 1
= 11311 6387
spec 5085 5 5086
spec 11312 3960 11313
subst 11303 11304 6477 11310 11314
* 51 3960
+ 11316 11316
* 51 4970
+ 11318 11318
= 11319 1
+ 3960 11316
+ 4970 11318
= 11322 11311
= 11318 1
+ 1584 248
+ 1584 6421
= 11326 1
+ 51 248
+ 51 6421
= 11329 319
refl 11328
law 11331
subst 11330 248 5 6427 11332
= 11326 6431
refl 11325
law 11335
subst 11334 1584 51 5931 11336
subst 11327 11328 3960 11333 11337
spec 5943 5 5949
subst 11324 11325 3960 11338 11339
refl 11321
law 11341
subst 11323 11316 3960 11340 11342
+ 1 11318
= 11319 11344
refl 11317
law 11346
subst 11345 11316 3960 11340 11347
subst 11320 11321 11301 11343 11348
spec 5963 3960 5969
subst 11300 11317 11301 11349 11350
subst 11300 11301 6477 11315 11351
* 5069 6
* 5069 183
= 11354 5961
refl 11353
law 11356
subst 11355 6 3960 6879 11357
* 1 183
= 11266 11359
refl 11288
law 11361
subst 11360 246 5069 5136 11362
subst 11297 11353 11298 11358 11363
subst 11297 11298 6477 11352 11364
subst 11296 11288 6477 11365 11362
s 6377
= 1 6673
+ 6377 0
s 11369
+ 6479 0
s 11371
= 11372 208
add0 6377
law 11374
refl 11370
law 11376
subst 11373 11369 6377 11375 11377
addS 6377 0
law 11379
subst 6674 11370 11367 11378 11380
refl 6672
law 11382
subst 11368 6672 11367 11381 11383
= 11217 208
refl 11262
law 11386
subst 11385 3792 6377 6447 11387
subst 11292 11367 6672 11384 11388
subst 11292 6672 6477 6686 11389
subst 11292 6477 11288 11366 11390
mp 11291 11295 11391
mp 11275 11290 11392
= 11029 6378
imp 11394 89
all 11395
imp 11396 89
= 11267 1801
imp 11398 89
all 11399
imp 11400 89
= 11281 6352
imp 11402 89
all 11403
imp 11404 89
= 11056 5
imp 11406 89
all 11407
imp 11408 89
imp 11409 11285
imp 11405 11410
* 246 648
+ 11412 1
= 11413 17
imp 11414 89
all 11415
imp 11416 89
= 11413 5
imp 11418 89
all 11419
imp 11420 89
imp 123 11421
imp 11417 11422
all 11423
spec 140 11288 4201
spec 11424 2563 11425
spec 11411 3792 11426
= 752 5
imp 11428 89
all 11429
imp 11430 89
= 11281 1801
imp 11432 89
all 11433
imp 11434 89
imp 11431 11435
imp 1782 11436
= 11056 1801
imp 11438 89
all 11439
imp 11440 89
imp 123 11441
imp 1782 11442
all 11443
= 11056 163
imp 11445 89
all 11446
imp 11447 89
imp 123 11448
imp 1484 11449
all 11450
all 11451
spec 172 246 4201
spec 11452 246 11453
spec 11444 6 11454
spec 11437 1 11455
spec 107 246 4201
mp 1782 11456 11457
spec 646 1 4201
spec 645 5 11459
mp 11216 11460 4201
mp 201 11458 11461
mp 11401 11427 11462
imp 7005 11409
spec 125 2563 4201
spec 11464 3792 11465
mp 3793 11466 4201
mp 11397 11463 11467
mp 11271 11393 11468
mp 11222 11265 11469
spec 107 3792 4201
mp 11228 11470 11471
mp 11222 11223 11472
mp 89 4201 11473
intro 11474
s 6352
+ 11476 1
= 11477 6352
imp 11478 89
all 11479
imp 11480 89
spec 196 1801 4201
= 11056 6352
imp 11483 89
all 11484
imp 11485 89
s 6361
+ 11487 1
= 11488 6361
imp 11489 89
all 11490
imp 11491 89
= 11069 5
imp 11493 89
all 11494
imp 11495 89
= 11488 5
imp 11497 89
all 11498
imp 11499 89
imp 11496 11500
imp 11492 11501
s 11247
+ 11503 1
= 11504 17
imp 11505 89
all 11506
imp 11507 89
= 11504 5
imp 11509 89
all 11510
imp 11511 89
imp 123 11512
imp 11508 11513
all 11514
spec 140 1802 4201
spec 11515 1801 11516
spec 11502 1801 11517
= 11029 6352
imp 11519 89
all 11520
imp 11521 89
= 11477 1801
imp 11523 89
all 11524
imp 11525 89
= 11488 6352
imp 11527 89
all 11528
imp 11529 89
imp 11409 11500
imp 11530 11531
spec 11515 2563 11516
spec 11532 1801 11533
= 1802 2563
= 11476 1
imp 11536 11500
spec 125 1802 4201
spec 11537 2563 11538
= 1 1801
subst 11540 2563 3792 4201 7011
s 6376
= 1 6383
+ 6376 0
s 11544
+ 6382 0
s 11546
= 11547 208
add0 6376
law 11549
refl 11545
law 11551
subst 11548 11544 6376 11550 11552
addS 6376 0
law 11554
subst 6384 11545 11542 11553 11555
refl 6381
law 11557
subst 11543 6381 11542 11556 11558
= 11476 208
refl 1802
law 11561
subst 11560 1801 6376 6443 11562
subst 11536 11542 6381 11559 11563
subst 11536 6381 6377 6414 11564
subst 11536 6377 3792 6448 11565
subst 11536 3792 2563 11541 11566
mp 11535 11539 11567
mp 11526 11534 11568
spec 11444 1 11454
spec 11443 5 11570
mp 1782 11571 11457
mp 219 11572 4201
mp 11522 11569 11573
mp 11481 11518 11574
spec 107 1801 4201
mp 11486 11575 11576
mp 11481 11482 11577
mp 89 4201 11578
intro 11579
mp 11216 11475 11580
intro 11581
dne 11582
intro 11583
gen 11584
gen 11585
mp 3796 11215 11586
intro 11587
imp 4049 3545
spec 3547 5 4201
spec 11589 1 11590
mp 3544 11591 4201
imp 206 2567
imp 2567 206
imp 11594 89
imp 11593 11595
imp 206 2644
imp 2644 206
imp 11598 89
imp 11597 11599
imp 11600 89
imp 4049 11601
= 70 142
imp 11603 89
all 11604
imp 11605 89
imp 206 11606
imp 11606 206
imp 11608 89
imp 11607 11609
imp 11610 89
imp 3767 11611
all 11612
spec 3745 5 4201
spec 11613 246 11614
spec 11602 1 11615
mp 3544 11616 4201
mp 11593 4201 4201
intro 11618
intro 11619
mp 11596 11617 11620
intro 11621
dne 11622
mp 206 11623 4201
mp 2567 8873 11624
mp 4078 4201 11625
intro 11626
mp 207 11592 11627
intro 11628
gen 11629
intro 11630
mp 3786 4201 11631
= 0 51
= 319 51
imp 11634 89
all 11635
imp 11636 89
spec 5535 51 5536
spec 323 0 4201
mp 11637 11638 11639
imp 4049 206
all 11641
imp 4078 11642
imp 11642 4078
imp 11644 89
imp 11643 11645
spec 3781 5 4201
mp 11643 4201 4201
intro 11648
intro 11649
mp 11646 11647 11650
intro 11651
dne 11652
mp 4078 11653 4201
spec 11641 1 11654
mp 3544 11655 4201
subst 1653 1 0 11656 6211
subst 5533 1 51 9623 11657
mp 11633 11640 11658
mp 89 4201 11659
intro 11660
gen 11661
mp 9026 9028 11662
intro 11663
dne 11664
intro 11665
intro 11666
mp 3787 11632 11667
intro 11668
gen 11669
mp 3791 11588 11670
intro 11671
+ 127 69
+ 0 70
= 11673 11674
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 1888 206
all 11682
imp 332 11683
imp 11681 11684
spec 3773 1 4201
spec 3772 0 11686
spec 11685 246 11687
mp 8358 11688 8900
= 5069 246
spec 3526 51 4201
mp 11690 11691 9207
intro 11692
mp 3528 11689 11693
intro 11694
mp 3777 4201 11695
spec 11641 1 4201
mp 3544 11697 4201
subst 8206 1 0 11698 9071
mp 8823 4201 11699
intro 11700
gen 11701
mp 9026 9028 11702
intro 11703
dne 11704
mp 8358 8816 11705
mp 2618 8815 11706
intro 11707
mp 3778 11696 11708
intro 11709
gen 11710
mp 3782 11672 11711
intro 11712
= 752 17
imp 11714 89
all 11715
imp 11716 89
imp 2036 119
imp 2126 11718
imp 1960 11719
all 11720
spec 3620 5 4201
spec 11721 1 11722
spec 3618 17 11723
+ 282 163
= 11725 2109
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
+ 599 1428
= 1975 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
+ 599 1974
= 11741 1976
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 11748 1983
imp 11740 11749
+ 127 2965
= 8529 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
= 8529 4014
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 4021 11765
imp 11758 11766
all 11767
all 11768
spec 1972 5 4201
spec 11769 1 11770
spec 1970 127 11771
spec 11750 17 11772
imp 1233 8981
= 1859 282
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 510 11779
imp 11780 89
imp 580 11781
imp 11782 89
imp 11774 11783
imp 11784 89
= 1984 11733
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11785 11792
imp 1415 11121
= 1877 599
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 466 11799
imp 11800 89
imp 328 11801
imp 11802 89
imp 11794 11803
imp 11804 89
+ 606 341
= 1930 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11805 11813
all 11814
spec 2119 127 4201
spec 11815 5 11816
spec 11793 1 11817
mp 3767 11818 4201
mp 9064 11773 11819
mp 11732 11820 4201
mp 2116 11724 11821
mp 3764 4201 4201
intro 11823
intro 11824
mp 3766 4201 11825
intro 11826
dne 11827
= 319 386
imp 11829 89
all 11830
imp 11831 89
= 319 648
imp 11833 89
all 11834
imp 11835 89
= 649 5
imp 11837 89
all 11838
imp 11839 89
imp 11840 332
imp 11836 11841
imp 123 332
imp 328 11843
all 11844
spec 140 51 4201
spec 11845 183 11846
spec 11842 5 11847
= 2 127
imp 11849 89
all 11850
imp 11851 89
imp 112 323
spec 190 0 4201
spec 11853 17 11854
spec 112 17 4201
mp 11852 11855 11856
mp 11832 11848 11857
mp 11717 11858 4201
mp 328 11828 11859
mp 466 4201 4201
intro 11861
intro 11862
mp 3762 11860 11863
intro 11864
dne 11865
mp 466 11822 11866
mp 11717 11867 4201
intro 11868
gen 11869
intro 11870
intro 11871
gen 11872
gen 11873
gen 11874
mp 3774 11713 11875
intro 11876
+ 142 163
= 11878 1931
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
+ 0 1428
= 1984 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 931
spec 1940 5 4201
spec 11894 17 11895
+ 282 1974
= 11897 1976
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
+ 17 1942
= 11905 1944
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 1960 11912
all 11913
spec 1995 5 4201
spec 11914 1 11915
spec 1993 17 11916
+ 282 1428
= 1984 11918
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 1870 11925
spec 9003 5 9004
spec 11926 1 11927
mp 1888 11928 4201
mp 2116 11917 11929
subst 11904 1 0 4201 11930
mp 11885 11896 11931
intro 11932
mp 3738 4201 11933
imp 1233 206
= 1859 0
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 510 11940
imp 11941 89
imp 580 11942
imp 11943 89
imp 11935 11944
imp 11945 89
imp 11946 89
all 11947
imp 3730 89
all 11949
imp 11950 89
spec 1892 0 4201
spec 11951 5 11952
imp 1350 206
+ 1428 5
= 11955 0
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 2036 11960
imp 11961 89
imp 447 11962
imp 11963 89
imp 11954 11964
imp 11965 89
imp 11966 206
spec 3732 17 4201
spec 11967 1 11968
mp 11946 11969 4201
= 11897 11886
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 119
imp 119 11977
imp 11979 89
imp 11978 11980
= 17 142
imp 1350 11982
= 752 142
imp 11984 89
all 11985
imp 11986 89
+ 1428 127
= 11988 282
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11987 11993
imp 11994 89
imp 447 11995
imp 11996 89
imp 11983 11997
imp 11998 89
+ 599 1942
+ 0 1283
= 12000 12001
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 2084
imp 2084 12008
imp 12010 89
imp 12009 12011
imp 12012 89
imp 11966 12013
imp 11999 12014
= 5 282
imp 2290 12016
= 3655 599
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 598 12022
imp 12023 89
imp 3654 12024
imp 12025 89
imp 12017 12026
imp 12027 89
imp 2290 206
= 3668 0
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 2077 12034
imp 12035 89
imp 3654 12036
imp 12037 89
imp 12029 12038
imp 12039 89
+ 606 2961
+ 0 2965
= 12041 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 119
imp 119 12049
imp 12051 89
imp 12050 12052
imp 12053 89
imp 12040 12054
imp 12028 12055
all 12056
= 5 599
imp 2288 12058
= 319 599
imp 12060 89
all 12061
imp 12062 89
+ 2965 17
= 12064 606
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 770 12069
imp 12070 89
imp 12063 12071
imp 12072 89
imp 12059 12073
imp 12074 89
imp 2288 1767
= 7 599
imp 12077 89
all 12078
imp 12079 89
+ 2965 5
= 12081 127
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 12080 12086
imp 12087 89
imp 12063 12088
imp 12089 89
imp 12076 12090
imp 12091 89
+ 777 8505
+ 142 2337
= 12093 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 12101 119
imp 119 12101
imp 12103 89
imp 12102 12104
imp 12105 89
imp 12092 12106
imp 12075 12107
all 12108
all 12109
imp 3303 3649
= 319 606
imp 12112 89
all 12113
imp 12114 89
+ 2337 17
= 12116 142
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 1011 12121
imp 12122 89
imp 12115 12123
imp 12124 89
imp 12111 12125
imp 12126 89
imp 3303 1767
= 7 606
imp 12129 89
all 12130
imp 12131 89
+ 2337 5
= 12133 127
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12132 12138
imp 12139 89
imp 12115 12140
imp 12141 89
imp 12128 12142
imp 12143 89
+ 142 3086
= 9816 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 119
imp 119 12152
imp 12154 89
imp 12153 12155
imp 12156 89
imp 12144 12157
imp 12127 12158
all 12159
all 12160
all 12161
spec 3699 17 4201
spec 12162 127 12163
spec 12110 0 12164
spec 12057 5 12165
spec 12015 1 12166
mp 3713 12167 4201
mp 11946 12168 4201
mp 11978 4201 4201
intro 12170
intro 12171
mp 11981 12169 12172
intro 12173
dne 12174
= 11905 12001
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 1432 12182
spec 2008 17 4201
spec 12183 127 12184
mp 2173 12185 4201
mp 11977 12175 12186
subst 2084 1 0 11970 12187
mp 1415 4201 12188
intro 12189
gen 12190
mp 11948 11953 12191
intro 12192
dne 12193
intro 12194
mp 3739 11934 12195
intro 12196
intro 12197
gen 12198
gen 12199
gen 12200
mp 3746 11877 12201
intro 12202
= 0 0
imp 1415 12204
+ 70 0
= 12206 0
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 328 12211
imp 12212 89
imp 328 12213
imp 12214 89
imp 12205 12215
imp 12216 89
= 3702 0
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 827 12222
imp 12223 89
imp 580 12224
imp 12225 89
imp 1417 12226
imp 12227 89
imp 11946 119
imp 12228 12229
= 2127 0
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 2126 12235
imp 12236 89
imp 447 12237
imp 12238 89
imp 1544 12239
imp 12240 89
imp 11966 119
imp 12241 12242
all 12243
all 12230
all 12245
spec 3718 0 4201
spec 12246 5 12247
spec 12244 1 12248
spec 12230 0 12249
mp 3730 12250 4201
intro 5572
mp 12205 4201 12252
mp 328 4201 4201
* 5 0
+ 12255 0
= 12256 0
spec 12208 0 4201
* 17 0
+ 12259 0
= 12260 1
+ 0 0
add0 0
law 12263
= 12260 6305
mul0 5
law 12266
refl 12256
law 12268
subst 12265 12255 0 12267 12269
subst 12261 12262 0 12264 12270
mp 12257 12258 12271
intro 12272
mp 12210 12254 12273
intro 12274
intro 12275
mp 12214 12253 12276
intro 12277
mp 12217 12251 12278
intro 12279
gen 12280
gen 12281
mp 3733 12203 12282
intro 12283
imp 11987 3704
imp 12285 89
= 2127 282
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 2126 12291
imp 12292 89
= 127 17
imp 2067 12288
imp 12295 89
imp 12294 89
imp 119 12297
= 649 282
imp 12299 89
all 12300
imp 12301 89
+ 1974 127
= 12303 282
imp 12304 89
imp 12302 12305
imp 12306 89
= 2523 599
imp 12308 89
all 12309
imp 12310 89
+ 9749 142
= 12312 599
imp 12313 89
imp 12311 12314
imp 12315 89
+ 1942 1
= 12317 599
imp 12318 89
imp 12080 12319
imp 12320 89
= 142 1
imp 12322 89
imp 37 12323
imp 12324 89
imp 12321 12325
imp 12316 12326
= 3357 606
imp 12328 89
all 12329
imp 12330 89
+ 9574 282
= 12332 606
imp 12333 89
imp 12331 12334
imp 12335 89
+ 2961 1
= 12337 606
imp 12338 89
imp 12132 12339
imp 12340 89
= 282 1
imp 12342 89
imp 2083 12343
imp 12344 89
imp 12341 12345
imp 12336 12346
all 12347
= 752 777
imp 12349 89
all 12350
imp 12351 89
* 606 142
+ 12353 17
= 12354 777
imp 12355 89
imp 12352 12356
imp 12357 89
= 7 777
imp 12359 89
all 12360
imp 12361 89
+ 8505 1
= 12363 777
imp 12364 89
imp 12362 12365
imp 12366 89
= 142 5
imp 12368 2085
imp 12369 89
imp 12367 12370
imp 12358 12371
all 12372
all 12373
= 752 810
imp 12375 89
all 12376
imp 12377 89
* 777 127
+ 12379 17
= 12380 810
imp 12381 89
imp 12378 12382
imp 12383 89
= 7 810
imp 12385 89
all 12386
imp 12387 89
+ 9686 1
= 12389 810
imp 12390 89
imp 12388 12391
imp 12392 89
imp 12393 2087
imp 12384 12394
all 12395
all 12396
all 12397
= 2069 1249
imp 12399 89
imp 2067 12400
imp 12401 89
= 2078 1249
imp 12403 89
imp 2077 12404
imp 12405 89
imp 12406 2087
imp 12402 12407
all 12408
all 12409
all 12410
all 12411
spec 2094 282 4201
spec 12412 142 12413
spec 12398 5 12414
spec 12374 127 12415
spec 12348 1 12416
spec 12327 17 12417
mp 12307 12418 4201
mp 12296 12419 4201
mp 12294 4201 4201
intro 12421
intro 12422
mp 12298 12420 12423
intro 12424
dne 12425
intro 12426
mp 2067 4201 4201
mp 12287 12428 4201
intro 12429
mp 12296 12427 12430
mp 12294 4201 12431
intro 12432
gen 12433
mp 12289 4201 12434
intro 12435
dne 12436
intro 12437
mp 12290 4201 4201
intro 12439
intro 12440
mp 12292 4201 12441
intro 12442
dne 12443
mp 12290 12438 12444
intro 12445
mp 2126 4201 4201
intro 12447
intro 12448
mp 12292 4201 12449
intro 12450
dne 12451
mp 2126 12446 12452
intro 12453
= 5 142
imp 1350 12455
imp 447 12293
imp 12457 89
imp 12456 12458
mp 12457 4201 4201
intro 12460
intro 12461
mp 12459 4201 12462
intro 12463
dne 12464
= 0 127
imp 12466 89
= 2 142
imp 12468 89
all 12469
imp 12470 89
spec 5566 127 5567
spec 112 127 4201
mp 12471 12472 12473
subst 206 0 127 4201 5572
mp 1350 4201 12475
intro 12476
mp 12467 12474 12477
mp 447 12465 12478
mp 12293 12454 12479
intro 12480
mp 11987 4201 4201
mp 3703 12482 4201
intro 12483
mp 12286 12481 12484
mp 37 4201 12485
intro 12486
gen 12487
mp 3705 4201 12488
intro 12489
dne 12490
intro 12491
mp 3706 4201 4201
intro 12493
intro 12494
mp 3708 4201 12495
intro 12496
dne 12497
mp 3706 12492 12498
intro 12499
mp 827 4201 4201
intro 12501
intro 12502
mp 3708 4201 12503
intro 12504
dne 12505
mp 827 12500 12506
intro 12507
mp 3710 4201 4201
intro 12509
intro 12510
mp 3712 4201 12511
intro 12512
dne 12513
= 0 17
imp 12515 89
spec 5566 17 5567
mp 11852 12517 11856
subst 206 0 17 4201 5572
mp 1233 4201 12519
intro 12520
mp 12516 12518 12521
mp 580 12514 12522
mp 3709 12508 12523
mp 119 4201 12524
intro 12525
mp 1858 4201 4201
intro 12527
intro 12528
mp 1869 4201 12529
intro 12530
dne 12531
mp 1233 12532 4201
subst 1653 1 127 12533 6211
mp 3701 4201 4201
intro 12535
intro 12536
mp 3712 4201 12537
intro 12538
dne 12539
mp 1233 12540 4201
subst 2084 127 1 12534 12541
mp 119 4201 12542
intro 12543
mp 1234 12526 12544
intro 12545
dne 12546
intro 12547
intro 12548
gen 12549
gen 12550
gen 12551
gen 12552
mp 3719 12284 12553
intro 12554
= 9797 9668
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
= 752 599
imp 12563 89
all 12564
imp 12565 89
imp 12080 2084
imp 12566 12567
imp 12562 12568
imp 12132 119
imp 1011 12570
imp 9704 12571
all 12572
spec 3620 142 4201
spec 12573 5 12574
spec 12569 1 12575
= 3680 4014
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
+ 282 2965
= 2962 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
+ 599 2337
= 9797 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
= 8730 9668
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12606 12562
imp 12599 12607
= 9816 9697
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 9704 12615
imp 9823 12616
all 12617
spec 9743 5 9744
spec 12618 127 12619
spec 12608 1 12620
imp 2288 8981
= 12081 282
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12080 12627
imp 12628 89
imp 12063 12629
imp 12630 89
imp 12622 12631
imp 12632 89
+ 17 8505
= 12634 12592
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12633 12641
spec 11815 142 11816
spec 12642 5 12643
mp 3666 12644 4201
mp 12591 12621 12645
+ 282 8505
= 12647 9668
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 12606
imp 8738 12655
= 9759 9697
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 9704 12663
imp 9766 12664
all 12665
spec 9743 127 9744
spec 12666 17 12667
spec 12656 1 12668
mp 3688 12669 4201
+ 17 2961
= 12671 3681
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
+ 127 8505
= 12679 9668
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
= 12634 9798
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12686 12693
+ 17 9686
= 12695 9688
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 9704 12702
all 12703
spec 1995 142 4201
spec 12704 1 12705
spec 12694 17 12706
imp 2288 1520
= 12081 142
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
imp 12080 12713
imp 12714 89
imp 12063 12715
imp 12716 89
imp 12708 12717
imp 12718 89
= 12634 8731
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12719 12726
spec 9003 142 9004
spec 12727 1 12728
mp 3679 12729 4201
mp 12678 12707 12730
mp 11765 12670 12731
mp 12583 12646 12732
mp 4021 12576 12733
mp 3663 4201 4201
intro 12735
intro 12736
mp 3665 4201 12737
intro 12738
dne 12739
= 0 142
imp 12741 89
= 2 282
imp 12743 89
all 12744
imp 12745 89
spec 5566 142 5567
spec 112 142 4201
mp 12746 12747 12748
subst 206 0 142 4201 5572
mp 2290 4201 12750
intro 12751
mp 12742 12749 12752
mp 3654 12740 12753
mp 598 4201 4201
intro 12755
intro 12756
mp 3661 12754 12757
intro 12758
dne 12759
mp 598 12734 12760
mp 3676 4201 4201
intro 12762
intro 12763
mp 3678 4201 12764
intro 12765
dne 12766
mp 3654 12767 12753
mp 2077 4201 4201
intro 12769
intro 12770
mp 3674 12768 12771
intro 12772
dne 12773
mp 2077 12761 12774
mp 119 4201 12775
intro 12776
mp 3667 4201 4201
intro 12778
intro 12779
mp 3678 4201 12780
intro 12781
dne 12782
mp 2290 12783 4201
subst 1653 1 17 12784 6211
+ 282 3632
+ 142 48
= 12786 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 12294
imp 12294 12794
imp 12796 89
imp 12795 12797
+ 599 3632
= 12799 3634
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
imp 12806 12322
imp 12322 12806
imp 12808 89
imp 12807 12809
imp 12810 89
spec 3647 127 4201
spec 12811 17 12812
mp 12795 4201 4201
intro 12814
intro 12815
mp 12798 12813 12816
intro 12817
dne 12818
+ 599 69
+ 282 70
= 12820 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
subst 12828 142 0 4201 4201
mp 12794 12819 12829
subst 12322 17 1 12785 12830
mp 3650 4201 4201
intro 12832
intro 12833
mp 3665 4201 12834
intro 12835
dne 12836
mp 2290 12837 4201
subst 2084 127 1 12831 12838
mp 119 4201 12839
intro 12840
mp 2291 12777 12841
intro 12842
dne 12843
intro 12844
mp 3689 4201 12845
= 2962 3681
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
= 3680 11751
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
= 8730 12094
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12562 12606
imp 12867 12868
spec 12666 5 12667
spec 12869 17 12870
= 12634 12094
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12562 12878
spec 12704 5 12705
spec 12879 127 12880
mp 12591 12881 12645
mp 12860 12871 12882
subst 1767 5 1 4201 11167
subst 12726 1 5 12884 12730
mp 12853 12883 12885
intro 12886
mp 3690 12846 12887
intro 12888
intro 12889
intro 12890
gen 12891
gen 12892
gen 12893
gen 12894
gen 12895
mp 3700 12555 12896
intro 12897
* 0 17
+ 142 12899
= 12900 1
= 3633 1
add0 17
law 12903
= 3633 128
spec 49 1 4201
refl 3634
law 12907
subst 12905 48 0 12906 12908
subst 12902 6865 17 12904 12909
subst 12901 3634 17 12910 4201
= 1 12900
+ 127 0
add0 127
law 12914
= 12900 143
spec 49 5 4201
refl 3633
law 12918
subst 12916 3632 0 12917 12919
subst 12901 12913 127 12915 12920
subst 12912 3633 127 12921 12919
subst 12322 3633 17 12911 12922
mp 12294 4201 12923
intro 12924
gen 12925
mp 3637 4201 12926
intro 12927
dne 12928
mp 37 4201 12929
intro 12930
gen 12931
mp 3640 4201 12932
intro 12933
dne 12934
intro 12935
mp 3642 4201 12936
+ 142 3632
= 12938 3634
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
+ 17 3632
= 12946 3634
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
spec 3630 0 4201
spec 12953 5 12954
subst 12945 5 1 4201 12955
intro 12956
mp 3643 12937 12957
intro 12958
gen 12959
gen 12960
mp 3648 12898 12961
intro 12962
+ 5 12259
+ 5 70
= 12964 12965
imp 12966 89
all 12967
imp 12968 89
spec 3627 0 4201
+ 1 12255
= 12971 12971
spec 12967 0 4201
refl 12971
law 12974
mp 12972 12973 12975
intro 12976
mp 12969 12970 12977
intro 12978
gen 12979
gen 12980
mp 3631 12963 12981
intro 12982
imp 367 2084
imp 136 12984
spec 229 5 4201
spec 12985 1 12986
+ 5 142
= 752 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 136
imp 1967 12993
+ 5 282
= 184 12995
imp 12996 89
all 12997
imp 12998 89
imp 12999 123
imp 4021 13000
all 13001
spec 3614 17 4201
spec 13002 5 13003
spec 12994 1 13004
mp 1983 13005 4201
= 128 3606
imp 13007 89
all 13008
imp 13009 89
imp 722 11431
imp 11987 13011
= 649 17
imp 13013 89
all 13014
imp 13015 89
imp 123 11840
imp 13016 13017
all 13018
spec 140 6 4201
spec 13019 17 13020
spec 13012 42 13021
mp 827 13022 4201
spec 13008 1 4201
spec 5163 1 5164
mp 6399 13024 13025
intro 13026
mp 13010 13023 13027
mp 3610 13006 13028
mp 123 12987 13029
= 7 3561
imp 13031 89
all 13032
imp 13033 89
= 184 12988
imp 13035 89
all 13036
imp 13037 89
imp 13038 123
imp 1960 13039
spec 13002 1 13003
spec 13040 5 13041
+ 142 1283
= 11905 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 1967 13050
= 12671 11751
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 4021 13058
all 13059
spec 1995 17 4201
spec 13060 5 13061
spec 13051 1 13062
mp 1983 13063 4201
mp 1992 13042 13064
= 128 3561
imp 13066 89
all 13067
imp 13068 89
imp 722 201
imp 2126 13070
+ 5 17
imp 123 11431
imp 11717 13073
all 13074
spec 140 208 4201
spec 13075 17 13076
spec 13071 13072 13077
mp 510 13078 4201
= 18 13072
spec 13067 5 4201
spec 5163 5 5164
mp 13080 13081 13082
intro 13083
mp 13069 13079 13084
mp 13034 13065 13085
mp 219 13030 13086
intro 13087
intro 13088
intro 13089
gen 13090
gen 13091
gen 13092
mp 3621 12983 13093
intro 13094
= 184 17
imp 13096 89
all 13097
imp 13098 89
spec 196 5 4201
+ 3606 1
= 13101 17
imp 13102 89
all 13103
imp 13104 89
= 752 3559
imp 13106 89
all 13107
imp 13108 89
+ 3559 1
= 13110 5
imp 13111 89
all 13112
imp 13113 89
imp 13114 11431
imp 13109 13115
spec 13019 42 13020
spec 13116 5 13117
mp 3610 13118 4201
imp 201 13114
imp 1960 13120
+ 17 282
+ 13122 1
= 13123 5
imp 13124 89
all 13125
imp 13126 89
imp 201 13127
imp 4021 13128
all 13129
spec 3604 17 4201
spec 13130 1 13131
spec 13121 5 13132
mp 1992 13133 13064
imp 375 510
spec 646 5 4201
spec 13135 1 13136
mp 215 13137 4201
mp 466 13134 13138
mp 13105 13119 13139
mp 13099 13100 13140
intro 13141
dne 13142
intro 13143
intro 13144
gen 13145
gen 13146
gen 13147
mp 3615 13095 13148
intro 13149
= 25 183
imp 13151 89
all 13152
imp 13153 89
= 128 386
imp 13155 89
all 13156
imp 13157 89
imp 11431 136
imp 13158 13159
imp 123 722
imp 1329 13161
all 13162
spec 140 5 4201
spec 13163 6 13164
spec 13160 1 13165
spec 117 5 4201
mp 13154 13166 13167
mp 201 13168 4201
= 8560 17
imp 13170 89
all 13171
imp 13172 89
= 174 17
imp 13174 89
all 13175
imp 13176 89
= 8560 150
imp 13178 89
all 13179
imp 13180 89
= 8025 148
imp 13182 89
all 13183
imp 13184 89
= 149 5
imp 13186 89
all 13187
imp 13188 89
= 8025 5
imp 13190 89
all 13191
imp 13192 89
imp 13189 13193
imp 13185 13194
+ 282 599
+ 13196 1
= 13197 17
imp 13198 89
all 13199
imp 13200 89
= 13197 5
imp 13202 89
all 13203
imp 13204 89
imp 123 13205
imp 13201 13206
all 13207
spec 140 3561 4201
spec 13208 25 13209
spec 13195 5 13210
= 143 142
imp 13212 89
all 13213
imp 13214 89
= 1344 5
imp 13216 89
all 13217
imp 13218 89
= 8025 8562
imp 13220 89
all 13221
imp 13222 89
imp 13219 13223
imp 13215 13224
= 1344 282
imp 13226 89
all 13227
imp 13228 89
+ 8256 1
= 13230 562
imp 13231 89
all 13232
imp 13233 89
imp 123 13234
imp 13229 13235
all 13236
+ 599 1
= 13238 127
imp 13239 89
all 13240
imp 13241 89
+ 599 17
+ 13243 1
= 13244 150
imp 13245 89
all 13246
imp 13247 89
imp 123 13248
imp 13242 13249
all 13250
all 13251
spec 159 17 4201
spec 13252 17 13253
spec 13237 127 13254
spec 13225 1 13255
mp 5272 13256 7987
imp 207 13219
imp 1287 13258
spec 1713 127 4201
spec 13259 1 13260
+ 148 1283
= 1943 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13269 1432
imp 1432 13269
imp 13271 89
imp 13270 13272
+ 8256 2965
= 3680 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 13281 1287
imp 1287 13281
imp 13283 89
imp 13282 13284
imp 13285 89
+ 2393 2337
= 12679 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
= 2965 5
imp 13295 89
all 13296
imp 13297 89
imp 13294 13298
imp 13298 13294
imp 13300 89
imp 13299 13301
imp 13302 89
all 13303
spec 3594 127 4201
spec 13304 17 13305
spec 13286 1 13306
mp 13270 4201 4201
intro 13308
intro 13309
mp 13273 13307 13310
intro 13311
dne 13312
= 1 150
refl 25
law 13315
subst 13314 25 5 4201 13316
subst 12583 5 25 13317 4201
mp 13269 13313 13318
mp 1432 13261 13319
mp 207 13320 4201
mp 722 13257 13321
mp 13181 13211 13322
= 150 1
imp 13324 13189
spec 125 25 4201
spec 13325 5 13326
mp 120 13327 4201
mp 13177 13323 13328
intro 13329
= 127 1
imp 13331 89
imp 11840 13332
spec 204 17 4201
spec 13333 5 13334
mp 11717 13335 4201
= 12913 1
= 12913 128
subst 1653 1 0 4201 6211
refl 6865
law 13340
subst 13338 0 1 13339 13341
subst 13337 25 5 4201 13342
= 1 12913
subst 13344 6865 17 12904 13341
subst 13331 6865 5 13343 13345
mp 37 13336 13346
intro 13347
mp 207 13330 13348
mp 13173 4201 13349
intro 13350
gen 13351
mp 122 13169 13352
intro 13353
dne 13354
intro 13355
intro 13356
gen 13357
gen 13358
gen 13359
mp 3605 13150 13360
intro 13361
imp 12182 1432
spec 1940 17 4201
spec 13363 1 13364
+ 2393 1974
+ 12913 1428
= 13366 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
+ 3561 1942
+ 6865 1283
= 13375 13376
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
= 1952 12001
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13383 13390
+ 3559 2961
+ 3561 2965
= 13392 13393
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 11758
all 13401
+ 3559 8505
+ 3561 2337
= 13403 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 9805
all 13412
all 13413
spec 3573 17 4201
spec 13414 1 13415
spec 13402 0 13416
spec 13391 5 13417
+ 2606 1942
= 13419 1953
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
= 1 6865
refl 6307
law 13428
subst 13427 6307 5 6869 13429
refl 8
law 13431
spec 13051 8 13062
mp 3587 13433 4201
subst 13050 8 8 13432 13434
subst 13426 5 6307 13430 13435
mp 13374 13418 13436
mp 11893 13365 13437
intro 13438
mp 3588 4201 13439
= 13366 1985
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
+ 2606 1283
= 11905 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13426 13455
spec 13060 8 13061
spec 13456 5 13457
+ 142 0
+ 13459 1283
= 11905 13460
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 13390 13383
imp 11758 13400
all 13469
imp 9805 13411
all 13471
all 13472
spec 3578 17 4201
spec 13473 1 13474
spec 13470 0 13475
spec 13468 5 13476
spec 12183 1 12184
mp 931 13478 4201
mp 11893 13477 13479
subst 13467 8 8 13432 13480
subst 13426 6307 5 6869 13481
mp 13447 13458 13482
intro 13483
mp 3589 13440 13484
intro 13485
gen 13486
gen 13487
gen 13488
mp 3595 13362 13489
intro 13490
+ 8670 2961
+ 3488 2965
= 13492 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
+ 142 599
+ 13501 8505
+ 4301 2337
= 13502 13503
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
= 8693 13493
imp 13511 89
all 13512
imp 13513 89
spec 13508 5 4201
spec 13512 1 4201
= 8693 1
= 1 8571
= 8571 1
subst 13519 8537 8533 8570 8579
subst 13518 3562 8533 13520 8578
subst 8767 8533 3562 13521 8772
subst 8778 1943 1944 4201 8780
subst 8764 8746 3562 13522 13523
= 1 8763
subst 13525 8745 8629 8782 8780
subst 13517 8669 8629 8692 8697
subst 13517 8629 8745 13526 13527
subst 13517 8745 3562 13524 13528
mp 3563 13516 13529
intro 13530
mp 13514 13515 13531
intro 13532
mp 13510 4201 13533
intro 13534
gen 13535
mp 1947 4201 13536
intro 13537
dne 13538
mp 13500 4201 13539
intro 13540
gen 13541
mp 1950 4201 13542
intro 13543
dne 13544
intro 13545
gen 13546
gen 13547
gen 13548
gen 13549
mp 3579 13491 13550
intro 13551
subst 13519 8533 8746 8773 13520
subst 13517 3562 8746 13553 4201
= 1 8693
subst 13555 3560 8629 13527 8696
subst 8764 8629 3560 13556 8782
subst 8764 3560 8746 13554 13557
mp 8747 8762 13558
mp 1945 8744 13559
intro 13560
mp 8742 8743 13561
intro 13562
mp 8738 4201 13563
intro 13564
gen 13565
mp 3565 4201 13566
intro 13567
dne 13568
mp 3688 4201 13569
intro 13570
gen 13571
mp 3568 4201 13572
intro 13573
dne 13574
intro 13575
gen 13576
gen 13577
gen 13578
gen 13579
mp 3574 13552 13580
intro 13581
spec 2565 1 4201
subst 1767 5 3314 4201 11167
subst 7005 3314 5 13584 7013
mp 2615 13583 13585
intro 13586
mp 2567 4201 13587
intro 13588
gen 13589
mp 3551 4201 13590
intro 13591
dne 13592
intro 13593
mp 3553 4201 13594
spec 4076 1 4201
subst 11540 2563 5 4201 7011
subst 2084 2563 3314 7013 13597
mp 3549 13596 13598
intro 13599
mp 4078 4201 13600
intro 13601
gen 13602
mp 2617 4201 13603
intro 13604
dne 13605
intro 13606
mp 3554 13595 13607
intro 13608
gen 13609
mp 3558 13582 13610
intro 13611
= 8 51
imp 13613 89
all 13614
imp 13615 89
spec 229 1 4201
spec 228 51 13617
spec 355 1 4201
spec 354 51 13619
mp 3541 4201 4201
intro 13621
intro 13622
mp 3543 4201 13623
intro 13624
dne 13625
spec 323 51 4201
mp 3528 13626 13627
mp 3532 4201 4201
intro 13629
intro 13630
mp 3539 13628 13631
intro 13632
dne 13633
mp 3532 13620 13634
mp 13616 13618 13635
spec 5566 1 5567
spec 112 1 4201
mp 112 13637 13638
subst 206 0 1 4201 5572
mp 206 4201 13640
intro 13641
mp 5534 13639 13642
mp 332 13636 13643
intro 13644
intro 13645
gen 13646
gen 13647
mp 3548 13612 13648
intro 13649
spec 425 1 4201
imp 4460 332
= 59 606
imp 13653 89
all 13654
imp 13655 89
imp 2605 13656
all 13657
all 13652
imp 13658 13659
imp 13659 13658
imp 13661 89
imp 13660 13662
imp 5471 2280
all 13664
imp 4599 123
all 13666
imp 13665 13667
imp 13667 13665
imp 13669 89
imp 13668 13670
imp 13671 89
imp 3304 13672
imp 1793 13673
spec 5523 282 5524
spec 13674 51 13675
mp 1793 13676 4201
mp 2289 13677 4201
mp 13660 4201 4201
intro 13679
intro 13680
mp 13663 13678 13681
intro 13682
dne 13683
= 649 1802
imp 13685 89
all 13686
imp 13687 89
+ 1807 142
= 17 13689
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 13688 13694
imp 13695 89
imp 13696 89
imp 2594 13697
imp 13698 89
imp 13699 89
imp 262 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 2605 119
imp 13708 13709
all 13710
spec 5710 51 5711
spec 13711 1 13712
spec 13710 246 13713
mp 2605 13714 4201
mp 6176 13715 6204
subst 1653 1 246 13716 6211
spec 4215 1 4201
subst 3120 606 3314 4201 10837
subst 7005 3314 606 13719 7013
mp 3305 13718 13720
intro 13721
mp 4217 4201 13722
intro 13723
gen 13724
mp 4329 4201 13725
intro 13726
dne 13727
subst 2280 246 1 13717 13728
intro 13729
gen 13730
mp 13658 13684 13731
spec 13652 1 13732
mp 3467 13733 4201
mp 332 13651 13734
+ 599 5
= 606 13736
= 208 8000
imp 13738 89
imp 3487 13739
imp 13740 89
imp 13741 89
imp 13737 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 3383 1233
imp 2664 3400
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 3409
imp 13757 89
imp 13758 89
imp 13751 13759
imp 13760 89
imp 13761 89
imp 2650 13762
imp 13763 89
imp 13764 89
all 13765
+ 606 5
= 777 13767
+ 13196 142
= 208 13769
imp 13770 89
imp 3487 13771
imp 13772 89
imp 13773 89
imp 13768 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
+ 777 5
= 810 13783
+ 599 606
+ 13785 282
= 208 13786
imp 13787 89
imp 3487 13788
imp 13789 89
imp 13790 89
imp 13784 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 770 4865
all 13800
all 13801
imp 13802 864
imp 13803 89
imp 13804 89
imp 262 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 770 10666
all 13816
all 13817
imp 13818 864
imp 13819 89
imp 13820 89
imp 262 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
spec 922 2811 4201
spec 13832 1 13833
+ 810 5
= 1249 13835
+ 606 777
+ 13837 599
= 208 13838
imp 13839 89
imp 3487 13840
imp 13841 89
imp 13842 89
imp 13836 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 1011 4865
all 13852
all 13853
imp 13854 1046
imp 13855 89
imp 13856 89
imp 262 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
spec 13832 5 13833
+ 1249 5
= 2811 13869
+ 777 810
+ 13871 606
= 208 13872
imp 13873 89
imp 3487 13874
imp 13875 89
imp 13876 89
imp 13870 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
+ 2399 599
= 13886 0
imp 2572 13887
imp 1415 13887
+ 3219 3149
+ 13890 2299
= 184 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 2591
all 13896
all 13897
+ 2810 1249
s 13899
* 13900 5
s 13901
= 752 13902
imp 13903 89
all 13904
imp 13905 89
* 1 13902
+ 13907 127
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
imp 262 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 2851
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13932 2859
imp 13933 89
imp 13934 89
imp 13889 13935
imp 13936 89
imp 13937 89
imp 13888 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 2877
imp 13944 89
imp 13945 89
imp 2555 13946
imp 13947 89
imp 13948 89
all 13949
imp 1011 10666
all 13951
all 13952
imp 13953 1082
imp 13954 89
imp 13955 89
imp 262 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
= 184 4339
imp 13965 89
all 13966
imp 13967 89
imp 13968 2591
all 13969
all 13970
s 1296
* 13972 5
s 13973
= 2523 13974
imp 13975 89
all 13976
imp 13977 89
* 1 13974
+ 13979 282
= 17 13980
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13978 13985
imp 13986 89
imp 13987 89
imp 13971 13988
imp 13989 89
imp 13990 89
imp 262 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
= 184 4506
imp 14000 89
all 14001
imp 14002 89
imp 14003 2591
all 14004
all 14005
s 2725
* 14007 5
s 14008
= 3357 14009
imp 14010 89
all 14011
imp 14012 89
* 1 14009
+ 14014 599
= 17 14015
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 14013 14020
imp 14021 89
imp 14022 89
imp 14006 14023
imp 14024 89
imp 14025 89
imp 262 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 1180 10722
all 14035
all 14036
imp 14037 2536
imp 14038 89
imp 14039 89
imp 262 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
imp 1180 10666
all 14049
all 14050
imp 14051 1367
imp 14052 89
imp 14053 89
imp 262 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
= 127 8
+ 3423 606
= 14064 0
imp 2572 14065
imp 1415 14065
+ 4751 3219
+ 14068 2761
= 184 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 2591
all 14074
all 14075
+ 7534 2811
s 14077
* 14078 5
s 14079
= 752 14080
imp 14081 89
all 14082
imp 14083 89
* 1 14080
+ 14085 127
= 17 14086
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
imp 14084 14091
imp 14092 89
imp 14093 89
imp 14076 14094
imp 14095 89
imp 14096 89
imp 262 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14105 2851
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 2859
imp 14111 89
imp 14112 89
imp 14067 14113
imp 14114 89
imp 14115 89
imp 14066 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 2877
imp 14122 89
imp 14123 89
imp 14063 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14062 14129
imp 14048 14130
imp 14034 14131
= 184 4638
imp 14133 89
all 14134
imp 14135 89
imp 14136 2591
all 14137
all 14138
s 4339
* 14140 5
s 14141
= 3326 14142
imp 14143 89
all 14144
imp 14145 89
* 1 14142
+ 14147 606
= 17 14148
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
imp 14146 14153
imp 14154 89
imp 14155 89
imp 14139 14156
imp 14157 89
imp 14158 89
imp 262 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
v n20
* 5 14168
s 14169
+ 14170 1
= 14171 288
imp 14172 89
all 14173
imp 14174 89
+ 293 14169
= 142 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14175 14181
imp 14182 89
imp 281 14183
imp 1292 14184
all 14185
all 14186
= 649 1298
imp 14188 89
all 14189
imp 14190 89
+ 1303 142
= 17 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14191 14197
imp 14198 89
imp 14199 89
imp 14187 14200
imp 14201 89
imp 14202 89
imp 262 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 1292 10722
all 14212
all 14213
imp 14214 1312
imp 14215 89
imp 14216 89
imp 262 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
+ 2820 777
= 14226 0
imp 2572 14227
imp 1415 14227
+ 4849 4751
+ 14230 3149
= 184 14231
imp 14232 89
all 14233
imp 14234 89
imp 14235 2591
all 14236
all 14237
s 13891
* 14239 5
s 14240
= 752 14241
imp 14242 89
all 14243
imp 14244 89
* 1 14241
+ 14246 127
= 17 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14245 14252
imp 14253 89
imp 14254 89
imp 14238 14255
imp 14256 89
imp 14257 89
imp 262 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 14266 2851
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 2859
imp 14272 89
imp 14273 89
imp 14229 14274
imp 14275 89
imp 14276 89
imp 14228 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 2877
imp 14283 89
imp 14284 89
imp 2555 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 14225 14290
imp 14211 14291
imp 14167 14292
all 14293
= 184 7469
imp 14295 89
all 14296
imp 14297 89
imp 14298 2591
all 14299
all 14300
s 4506
* 14302 5
s 14303
= 2523 14304
imp 14305 89
all 14306
imp 14307 89
* 1 14304
+ 14309 282
= 17 14310
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
imp 14308 14315
imp 14316 89
imp 14317 89
imp 14301 14318
imp 14319 89
imp 14320 89
imp 262 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
v n21
* 5 14330
s 14331
+ 14332 1
= 14333 288
imp 14334 89
all 14335
imp 14336 89
+ 293 14331
= 142 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 14337 14343
imp 14344 89
imp 281 14345
imp 1011 14346
all 14347
all 14348
imp 14349 1082
imp 14350 89
imp 14351 89
imp 262 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 1011 14184
all 14361
all 14362
imp 14363 1046
imp 14364 89
imp 14365 89
imp 262 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
+ 7176 810
= 14375 0
imp 2572 14376
imp 1415 14376
+ 10650 4849
+ 14379 3219
= 184 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 2591
all 14385
all 14386
s 14069
* 14388 5
s 14389
= 752 14390
imp 14391 89
all 14392
imp 14393 89
* 1 14390
+ 14395 127
= 17 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14394 14401
imp 14402 89
imp 14403 89
imp 14387 14404
imp 14405 89
imp 14406 89
imp 262 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 2851
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 2859
imp 14421 89
imp 14422 89
imp 14378 14423
imp 14424 89
imp 14425 89
imp 14377 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 2877
imp 14432 89
imp 14433 89
imp 2555 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14374 14439
imp 14360 14440
imp 14329 14441
all 14442
all 14443
v n22
* 5 14445
s 14446
+ 14447 1
= 14448 288
imp 14449 89
all 14450
imp 14451 89
+ 293 14446
= 142 14453
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 14452 14458
imp 14459 89
imp 281 14460
imp 1011 14461
all 14462
all 14463
imp 14464 1082
imp 14465 89
imp 14466 89
imp 262 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14349 1046
imp 14476 89
imp 14477 89
imp 262 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
+ 2810 282
= 14487 0
imp 2572 14488
imp 1415 14488
+ 10706 10650
+ 14491 2811
= 184 14492
imp 14493 89
all 14494
imp 14495 89
imp 14496 2591
all 14497
all 14498
+ 14230 810
s 14500
* 14501 5
s 14502
= 752 14503
imp 14504 89
all 14505
imp 14506 89
* 1 14503
+ 14508 127
= 17 14509
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 14507 14514
imp 14515 89
imp 14516 89
imp 14499 14517
imp 14518 89
imp 14519 89
imp 262 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 2851
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 2859
imp 14534 89
imp 14535 89
imp 14490 14536
imp 14537 89
imp 14538 89
imp 14489 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14544 2877
imp 14545 89
imp 14546 89
imp 2555 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14486 14552
imp 14475 14553
imp 2760 14554
all 14555
all 14556
all 14557
= 7534 0
imp 14559 3383
= 64 13890
imp 14561 89
imp 7397 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14559 89
imp 14568 2619
imp 1782 14569
imp 14570 89
imp 14567 14571
imp 14572 89
imp 14573 89
imp 14560 14574
imp 14575 89
imp 14576 89
imp 7369 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 7596 4368
imp 7496 10609
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 14588 10617
imp 14589 89
imp 14590 89
imp 14583 14591
imp 14592 89
imp 14593 89
imp 7460 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
= 2761 7176
= 3149 2810
imp 7722 4534
= 64 3149
imp 14603 89
imp 7634 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 7723 2619
imp 1782 14610
imp 14611 89
imp 14609 14612
imp 14613 89
imp 14614 89
imp 14602 14615
imp 14616 89
imp 14617 89
imp 7598 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
= 13890 0
imp 14624 1415
= 64 14068
imp 14626 89
imp 2701 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14624 89
imp 14633 2619
imp 1782 14634
imp 14635 89
imp 14632 14636
imp 14637 89
imp 14638 89
imp 14625 14639
imp 14640 89
imp 14641 89
imp 2684 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
v n23
* 5 14648
s 14649
+ 14650 1
= 14651 288
imp 14652 89
all 14653
imp 14654 89
+ 293 14649
= 142 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14655 14661
imp 14662 89
imp 281 14663
imp 1011 14664
all 14665
all 14666
imp 14667 1082
imp 14668 89
imp 14669 89
imp 262 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14464 1046
imp 14679 89
imp 14680 89
imp 262 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
+ 3149 599
+ 14690 282
= 14691 0
imp 2572 14692
imp 1415 14692
+ 14168 2299
+ 14695 2811
= 184 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 2591
all 14701
all 14702
+ 10650 1249
+ 14704 810
s 14705
* 14706 5
s 14707
= 752 14708
imp 14709 89
all 14710
imp 14711 89
* 1 14708
+ 14713 127
= 17 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14712 14719
imp 14720 89
imp 14721 89
imp 14703 14722
imp 14723 89
imp 14724 89
imp 262 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 14733 2851
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14738 2859
imp 14739 89
imp 14740 89
imp 14694 14741
imp 14742 89
imp 14743 89
imp 14693 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 2877
imp 14750 89
imp 14751 89
imp 2555 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14689 14757
imp 14678 14758
imp 2760 14759
all 14760
all 14761
all 14762
all 14763
imp 14647 14764
imp 14623 14765
imp 10705 14766
imp 4847 14767
imp 7597 14768
imp 14601 14769
= 3219 7534
= 2563 4751
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 7810 1233
= 64 3219
imp 14778 89
imp 2664 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 7811 2619
imp 1782 14785
imp 14786 89
imp 14784 14787
imp 14788 89
imp 14789 89
imp 14777 14790
imp 14791 89
imp 14792 89
imp 2650 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
= 14068 0
imp 14799 1415
= 64 14230
imp 14801 89
imp 2701 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14799 89
imp 14808 2619
imp 1782 14809
imp 14810 89
imp 14807 14811
imp 14812 89
imp 14813 89
imp 14800 14814
imp 14815 89
imp 14816 89
imp 2684 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
v n24
* 5 14823
s 14824
+ 14825 1
= 14826 288
imp 14827 89
all 14828
imp 14829 89
+ 293 14824
= 142 14831
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
imp 14830 14836
imp 14837 89
imp 281 14838
imp 1011 14839
all 14840
all 14841
imp 14842 1082
imp 14843 89
imp 14844 89
imp 262 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
imp 14667 1046
imp 14854 89
imp 14855 89
imp 262 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 2885
imp 14853 14865
imp 2760 14866
all 14867
all 14868
all 14869
all 14870
imp 14822 14871
imp 14798 14872
imp 14776 14873
imp 10648 14874
imp 7723 14875
imp 14771 14876
all 14877
+ 3219 17
= 4751 14879
= 2563 4849
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
= 14230 0
imp 14886 1415
= 64 14379
imp 14888 89
imp 2701 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 14886 89
imp 14895 2619
imp 1782 14896
imp 14897 89
imp 14894 14898
imp 14899 89
imp 14900 89
imp 14887 14901
imp 14902 89
imp 14903 89
imp 2684 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
v n25
* 5 14910
s 14911
+ 14912 1
= 14913 288
imp 14914 89
all 14915
imp 14916 89
+ 293 14911
= 142 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14917 14923
imp 14924 89
imp 281 14925
imp 1011 14926
all 14927
all 14928
imp 14929 1082
imp 14930 89
imp 14931 89
imp 262 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14842 1046
imp 14941 89
imp 14942 89
imp 262 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 2885
imp 14940 14952
imp 2760 14953
all 14954
all 14955
all 14956
all 14957
imp 14909 14958
imp 2683 14959
imp 14885 14960
imp 2644 14961
imp 1234 14962
imp 14880 14963
all 14964
all 14965
= 4849 2393
= 2563 10650
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
+ 10650 142
= 14973 0
imp 14974 1415
+ 10706 282
= 64 14976
imp 14977 89
imp 2701 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14974 89
imp 14984 2619
imp 1782 14985
imp 14986 89
imp 14983 14987
imp 14988 89
imp 14989 89
imp 14975 14990
imp 14991 89
imp 14992 89
imp 2684 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
v n26
* 5 14999
s 15000
+ 15001 1
= 15002 288
imp 15003 89
all 15004
imp 15005 89
+ 293 15000
= 142 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 15006 15012
imp 15013 89
imp 281 15014
imp 1011 15015
all 15016
all 15017
imp 15018 1082
imp 15019 89
imp 15020 89
imp 262 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 2886
imp 2760 15030
all 15031
all 15032
all 15033
all 15034
imp 14998 15035
imp 2683 15036
imp 14972 15037
imp 2644 15038
imp 1234 15039
imp 14967 15040
all 15041
all 15042
all 15043
spec 2902 2761 4201
spec 15044 2299 15045
spec 14966 2811 15046
spec 14878 606 15047
spec 14770 599 15048
mp 14600 15049 4201
mp 4791 15050 4201
mp 4749 15051 4201
mp 10649 15052 4201
mp 14599 15053 4201
mp 14582 15054 4201
spec 14558 142 15055
spec 14444 17 15056
spec 14294 5 15057
spec 14132 1 15058
imp 598 2591
all 15060
all 15061
= 3357 3837
imp 15063 89
all 15064
imp 15065 89
+ 3842 599
= 17 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 15066 15072
imp 15073 89
imp 15074 89
imp 15062 15075
imp 15076 89
imp 15077 89
imp 262 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
subst 15086 282 648 4201 4201
mp 13999 15059 15087
mp 13964 15088 4201
mp 13865 15089 4201
+ 2811 5
= 2299 15091
+ 810 1249
+ 15093 777
= 208 15094
imp 15095 89
imp 3487 15096
imp 15097 89
imp 15098 89
imp 15092 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
= 282 208
imp 15108 89
all 15109
spec 425 142 4201
imp 4782 3303
= 8532 2299
imp 15113 89
imp 7350 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 4791 2649
imp 1782 15120
imp 15121 89
imp 15119 15122
imp 15123 89
imp 15124 89
imp 15112 15125
imp 15126 89
imp 15127 89
imp 7322 15128
imp 15129 89
imp 7596 3383
imp 7397 10609
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 10617
imp 15137 89
imp 15138 89
imp 15131 15139
imp 15140 89
imp 15141 89
imp 7369 15142
imp 15143 89
imp 15144 10616
imp 7722 1415
imp 2701 14604
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 14612
imp 15152 89
imp 15153 89
imp 15146 15154
imp 15155 89
imp 15156 89
imp 2684 15157
imp 15158 89
imp 15159 14611
all 15160
imp 3484 3475
all 15162
all 15163
spec 1454 246 4201
spec 15164 2811 15165
spec 15161 599 15166
spec 15145 142 15167
mp 15130 15168 4201
mp 1782 15169 11457
mp 4791 15170 4201
refl 142
law 15172
subst 11121 142 0 4201 15173
spec 102 246 4201
subst 2618 0 142 15174 15175
mp 2648 15171 15176
intro 15177
mp 2290 15178 12750
intro 15179
mp 12742 12749 15180
mp 3654 15111 15181
+ 2299 5
= 2761 15183
+ 1249 2811
+ 15185 810
= 208 15186
imp 15187 89
imp 3487 15188
imp 15189 89
imp 15190 89
imp 15184 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
= 2299 7938
imp 14282 89
imp 15200 15201
imp 15202 89
imp 15203 89
all 15204
imp 1233 14065
imp 14105 1418
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 3476
imp 15212 89
imp 15213 89
imp 15206 15214
imp 15215 89
imp 15216 89
imp 14066 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 10911 860
all 15223
all 15224
+ 7607 1
= 15226 10916
imp 15227 89
all 15228
imp 15229 89
+ 10921 2761
= 17 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15230 15236
imp 15237 89
imp 15238 89
imp 15225 15239
imp 15240 89
imp 15241 89
imp 262 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 10911 1027
all 15251
all 15252
s 3149
+ 15254 1
= 15255 10916
imp 15256 89
all 15257
imp 15258 89
+ 10921 3149
= 17 15260
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
imp 15259 15265
imp 15266 89
imp 15267 89
imp 15253 15268
imp 15269 89
imp 15270 89
imp 262 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
= 2563 6
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
= 127 18
= 2563 142
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
= 2563 183
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
imp 880 1115
all 15296
all 15297
s 3219
+ 15299 1
= 15300 889
imp 15301 89
all 15302
imp 15303 89
+ 894 3219
= 17 15305
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 15304 15310
imp 15311 89
imp 15312 89
imp 15298 15313
imp 15314 89
imp 15315 89
imp 262 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 880 1027
all 15325
all 15326
= 15255 889
imp 15328 89
all 15329
imp 15330 89
+ 894 3149
= 17 15332
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
imp 15331 15337
imp 15338 89
imp 15339 89
imp 15327 15340
imp 15341 89
imp 15342 89
imp 262 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
+ 2299 1
= 2761 15352
imp 2664 2851
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 2859
imp 15359 89
imp 15360 89
imp 3218 15361
imp 15362 89
imp 15363 89
imp 2650 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
imp 15353 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 4987 15375
imp 15351 15376
imp 15324 15377
imp 15295 15378
imp 15290 15379
imp 1234 15380
imp 2644 15381
imp 2640 15382
imp 1793 15383
= 2563 386
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
s 4751
+ 15390 1
= 15391 3031
imp 15392 89
all 15393
imp 15394 89
+ 3036 4751
= 17 15396
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
imp 15395 15401
imp 15402 89
imp 15403 89
imp 3028 15404
imp 15405 89
imp 15406 89
imp 262 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 3059 3045
imp 15416 89
imp 15417 89
imp 262 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 2290 1415
imp 2701 2371
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 7838
imp 15433 89
imp 15434 89
imp 15427 15435
imp 15436 89
imp 15437 89
imp 2684 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
= 3149 25
imp 15444 15370
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15443 15449
imp 15426 15450
imp 15415 15451
imp 15389 15452
imp 2649 15453
imp 1387 15454
imp 15289 15455
imp 3007 15456
imp 1793 15457
all 15458
imp 10323 89
= 2563 648
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 3211 15370
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 3959 15470
imp 2960 15471
imp 2933 15472
imp 15465 15473
imp 15460 15474
imp 2291 15475
imp 2648 15476
imp 3127 15477
imp 1793 15478
all 15479
all 15480
= 606 2702
imp 2729 2315
all 15483
all 15484
imp 15485 2749
imp 15486 89
imp 15487 89
imp 262 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 2922 2949
imp 15497 89
imp 15498 89
imp 262 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 3467 15470
imp 15507 15508
imp 15496 15509
imp 15465 15510
imp 3866 15511
imp 2289 15512
imp 10323 15513
imp 15482 15514
imp 1793 15515
all 15516
all 15517
all 15518
+ 606 142
= 777 15520
imp 2729 2777
all 15522
all 15523
imp 15524 2749
imp 15525 89
imp 15526 89
imp 262 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15485 2949
imp 15536 89
imp 15537 89
imp 262 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 15471
imp 15535 15547
imp 15465 15548
imp 4218 15549
imp 2291 15550
imp 2648 15551
imp 15521 15552
imp 1793 15553
all 15554
all 15555
all 15556
all 15557
= 810 2685
imp 2729 3165
all 15560
all 15561
imp 15562 2749
imp 15563 89
imp 15564 89
imp 262 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 15472
imp 15465 15574
imp 15460 15575
imp 2291 15576
imp 2648 15577
imp 15559 15578
imp 1793 15579
all 15580
all 15581
all 15582
all 15583
all 15584
all 15481
all 15586
all 15587
all 15588
spec 3300 246 4201
spec 15589 127 15590
spec 15585 17 15591
spec 15558 5 15592
spec 15519 1 15593
spec 15481 2811 15594
spec 15459 1249 15595
spec 15384 13886 15596
mp 1793 15597 4201
mp 15285 15598 4201
= 2558 17
imp 15600 89
all 15601
imp 15602 89
= 2563 2557
imp 15604 89
all 15605
imp 15606 89
imp 2562 2618
imp 15607 15608
imp 927 2618
imp 2567 15610
all 15611
spec 935 246 4201
spec 15612 2557 15613
spec 15609 5 15614
= 6137 2557
spec 15605 246 4201
mp 15616 15617 6152
intro 15618
mp 15607 15615 15619
mp 15603 15620 4201
mp 2567 15599 15621
mp 1527 15622 4201
mp 7405 15623 4201
= 8573 2761
imp 15625 89
imp 7397 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 7597 15460
imp 1782 15632
imp 15633 89
imp 15631 15634
imp 15635 89
imp 15636 89
imp 15131 15637
imp 15638 89
imp 15639 89
imp 7369 15640
imp 15641 89
imp 7722 4368
imp 7496 14604
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15648 14612
imp 15649 89
imp 15650 89
imp 15643 15651
imp 15652 89
imp 15653 89
imp 7460 15654
imp 15655 89
imp 15656 14611
imp 7810 1415
imp 2701 14779
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15663 14787
imp 15664 89
imp 15665 89
imp 15658 15666
imp 15667 89
imp 15668 89
imp 2684 15669
imp 15670 89
imp 15671 14786
all 15672
spec 15164 2299 15165
spec 15673 606 15674
spec 15657 282 15675
mp 15642 15676 4201
mp 1782 15677 11457
mp 7597 15678 4201
subst 2619 282 208 4201 15679
mp 15284 15624 15680
imp 598 1115
all 15682
all 15683
= 15300 3837
imp 15685 89
all 15686
imp 15687 89
+ 3842 3219
= 17 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15688 15694
imp 15695 89
imp 15696 89
imp 15684 15697
imp 15698 89
imp 15699 89
imp 262 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
* 810 1249
= 184 15709
imp 15710 89
all 15711
imp 15712 89
imp 15713 14184
all 15714
all 15715
* 606 777
s 15717
* 15718 5
s 15719
= 15255 15720
imp 15721 89
all 15722
imp 15723 89
* 1 15720
+ 15725 3149
= 17 15726
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 15724 15731
imp 15732 89
imp 15733 89
imp 15716 15734
imp 15735 89
imp 15736 89
imp 262 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 14187 3886
imp 15746 89
imp 15747 89
imp 262 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 3322 14346
all 15757
all 15758
imp 15759 3342
imp 15760 89
imp 15761 89
imp 262 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
* 1249 2811
= 184 15771
imp 15772 89
all 15773
imp 15774 89
imp 15775 14346
all 15776
all 15777
* 777 810
s 15779
* 15780 5
s 15781
= 752 15782
imp 15783 89
all 15784
imp 15785 89
* 1 15782
+ 15787 127
= 17 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15786 15793
imp 15794 89
imp 15795 89
imp 15778 15796
imp 15797 89
imp 15798 89
imp 262 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 4334 1115
all 15808
all 15809
imp 15810 4385
imp 15811 89
imp 15812 89
imp 262 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15807 15821
imp 15770 15822
imp 4334 14461
all 15824
all 15825
imp 15826 4355
imp 15827 89
imp 15828 89
imp 262 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
* 2811 599
= 184 15838
imp 15839 89
all 15840
imp 15841 89
imp 15842 14461
all 15843
all 15844
* 810 142
s 15846
* 15847 5
s 15848
= 752 15849
imp 15850 89
all 15851
imp 15852 89
* 1 15849
+ 15854 127
= 17 15855
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 15853 15860
imp 15861 89
imp 15862 89
imp 15845 15863
imp 15864 89
imp 15865 89
imp 262 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 770 1265
all 15875
all 15876
imp 15877 864
imp 15878 89
imp 15879 89
imp 262 15880
imp 15881 89
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
imp 15874 15888
imp 15837 15889
all 15890
imp 4501 14664
all 15892
all 15893
= 2523 4508
imp 15895 89
all 15896
imp 15897 89
+ 4513 282
= 17 15899
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
imp 15898 15904
imp 15905 89
imp 15906 89
imp 15894 15907
imp 15908 89
imp 15909 89
imp 262 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
* 2299 599
= 184 15919
imp 15920 89
all 15921
imp 15922 89
imp 15923 14664
all 15924
all 15925
* 1249 142
s 15927
* 15928 5
s 15929
= 752 15930
imp 15931 89
all 15932
imp 15933 89
* 1 15930
+ 15935 127
= 17 15936
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 15934 15941
imp 15942 89
imp 15943 89
imp 15926 15944
imp 15945 89
imp 15946 89
imp 262 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 875
imp 15918 15956
all 15957
all 15958
imp 1180 14839
all 15960
all 15961
imp 15962 2536
imp 15963 89
imp 15964 89
imp 262 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 2483 14839
all 15974
all 15975
imp 15976 2504
imp 15977 89
imp 15978 89
imp 262 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 15987 875
imp 15973 15988
all 15989
all 15990
all 15991
spec 2553 3219 4201
spec 15992 142 15993
spec 15959 127 15994
spec 15891 282 15995
spec 15823 2811 15996
mp 15756 15997 4201
imp 598 14346
all 15999
all 16000
imp 16001 15697
imp 16002 89
imp 16003 89
imp 262 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
* 282 599
= 1 16013
refl 9874
law 16015
subst 16014 9874 2299 4201 16016
subst 16012 2299 9874 16017 4201
mp 15745 15998 16018
subst 15708 282 208 4201 16019
mp 15279 15681 16020
imp 598 1027
all 16022
all 16023
= 15255 3837
imp 16025 89
all 16026
imp 16027 89
+ 3842 3149
= 17 16029
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 16028 16034
imp 16035 89
imp 16036 89
imp 16024 16037
imp 16038 89
imp 16039 89
imp 262 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
all 16046
imp 16047 89
imp 15713 10722
all 16049
all 16050
= 15226 15720
imp 16052 89
all 16053
imp 16054 89
+ 15725 2761
= 17 16056
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
imp 16055 16061
imp 16062 89
imp 16063 89
imp 16051 16064
imp 16065 89
imp 16066 89
imp 262 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
= 2523 1298
imp 16076 89
all 16077
imp 16078 89
+ 1303 282
= 17 16080
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16079 16085
imp 16086 89
imp 16087 89
imp 14214 16088
imp 16089 89
imp 16090 89
imp 262 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 3322 14184
all 16100
all 16101
imp 16102 3370
imp 16103 89
imp 16104 89
imp 262 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 15775 14184
all 16114
all 16115
imp 16116 15796
imp 16117 89
imp 16118 89
imp 262 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 4334 1027
all 16128
all 16129
imp 16130 4385
imp 16131 89
imp 16132 89
imp 262 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
imp 16127 16141
imp 16113 16142
imp 4334 14346
all 16144
all 16145
= 3326 4341
imp 16147 89
all 16148
imp 16149 89
+ 4346 606
= 17 16151
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 16150 16156
imp 16157 89
imp 16158 89
imp 16146 16159
imp 16160 89
imp 16161 89
imp 262 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 15842 14346
all 16171
all 16172
imp 16173 15863
imp 16174 89
imp 16175 89
imp 262 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 1129
imp 16170 16185
all 16186
imp 4501 14461
all 16188
all 16189
imp 16190 15907
imp 16191 89
imp 16192 89
imp 262 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 15923 14461
all 16202
all 16203
imp 16204 15944
imp 16205 89
imp 16206 89
imp 262 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 16215 875
imp 16201 16216
all 16217
all 16218
imp 1180 14664
all 16220
all 16221
imp 16222 2536
imp 16223 89
imp 16224 89
imp 262 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 2483 14664
all 16234
all 16235
imp 16236 2504
imp 16237 89
imp 16238 89
imp 262 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16247 875
imp 16233 16248
all 16249
all 16250
all 16251
spec 2553 3149 4201
spec 16252 142 16253
spec 16219 17 16254
spec 16187 282 16255
spec 16143 1249 16256
mp 16099 16257 4201
imp 598 14184
all 16259
all 16260
imp 16261 16037
imp 16262 89
imp 16263 89
imp 262 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
subst 16272 2299 9874 16017 4201
mp 16075 16258 16273
subst 16048 282 208 4201 16274
mp 15250 16021 16275
mp 15222 16276 4201
+ 2761 5
= 3149 16278
+ 2811 2299
+ 16280 1249
= 208 16281
imp 16282 89
imp 3487 16283
imp 16284 89
imp 16285 89
imp 16279 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
spec 16292 1 4201
s 14064
= 16296 15094
imp 16297 89
imp 14282 16298
imp 16299 89
imp 16300 89
imp 15200 16301
imp 16302 89
spec 15194 14064 4201
mp 15200 4201 4201
mp 14282 4201 4201
s 14226
+ 15185 1
= 16307 16308
= 1 810
refl 777
law 16311
subst 16310 777 1296 4201 16312
= 16307 1
+ 606 15093
+ 51 16315
+ 15093 1296
+ 15185 2725
= 1 16318
= 16318 1
+ 15093 4325
+ 15185 4487
= 16322 1
+ 606 1249
+ 51 16324
+ 810 16325
+ 777 2811
+ 51 16327
+ 1249 16328
= 16329 1
+ 810 16324
+ 51 16331
+ 1249 16327
+ 51 16333
= 16334 319
+ 777 1
+ 1249 16336
+ 777 3212
= 16337 16338
+ 2811 8
+ 5 7938
= 16340 16341
all 16342
spec 34 810 4201
spec 16343 606 16344
spec 16339 1249 16345
refl 16332
law 16347
subst 16335 16331 16315 16346 16348
+ 1249 319
+ 51 3212
= 16350 16351
spec 16343 51 16344
spec 16352 16324 16353
subst 16330 16332 16316 16349 16354
+ 1249 4325
+ 810 16356
+ 2811 4487
+ 1249 16358
= 16359 3212
= 16358 1
+ 1249 606
+ 51 16362
+ 2811 777
+ 51 16364
= 16365 319
spec 7939 606 7940
refl 16363
law 16368
subst 16366 16362 16324 16367 16369
+ 2811 319
+ 51 7938
= 16371 16372
+ 2299 8
+ 5 15352
= 16374 16375
all 16376
spec 34 1249 4201
spec 16377 51 16378
spec 16373 606 16379
subst 16361 16363 16325 16370 16380
refl 16357
law 16382
subst 16360 16356 16325 16381 16383
+ 1249 7938
= 16308 16385
+ 15091 1
= 16387 16340
all 16388
spec 23 810 4201
spec 16389 1249 16390
spec 16386 4325 16391
subst 16323 16357 16326 16384 16392
subst 16323 16326 16316 16355 16393
= 16318 16308
= 2725 1
+ 1 777
= 16336 16397
spec 15 606 4201
spec 16398 51 16399
= 1 3918
= 3918 1
+ 606 0
s 16403
= 5599 208
add0 606
law 16406
refl 16404
law 16408
subst 16405 16403 606 16407 16409
addS 606 0
law 16411
subst 16402 16404 1296 16410 16412
refl 3915
law 16414
subst 16401 3915 1296 16413 16415
subst 16396 3915 4325 16400 16416
refl 16317
law 16418
subst 16395 1296 4325 16417 16419
subst 16320 16321 16316 16394 16420
subst 16319 16317 16316 16421 16419
+ 16315 51
+ 777 15185
+ 16424 51
= 16425 1
+ 51 15093
+ 606 16427
+ 777 319
+ 51 16336
= 16429 16430
+ 810 8
+ 5 3142
= 16432 16433
all 16434
spec 34 606 4201
spec 16435 51 16436
spec 16431 15093 16437
+ 15093 51
+ 606 16439
+ 15185 51
+ 777 16441
= 16442 16336
= 16441 1
+ 810 4744
spec 16352 1249 16353
+ 810 4421
+ 1249 4560
= 16448 3212
refl 16447
law 16450
subst 16449 4421 4744 7941 16451
spec 16386 51 16391
subst 16444 16447 16445 16452 16453
subst 16444 16445 16427 16446 16454
refl 16440
law 16456
subst 16443 16439 16427 16455 16457
+ 16424 1
+ 777 16308
= 16459 16460
+ 13835 1
= 16462 16432
all 16463
spec 23 606 4201
spec 16464 15093 16465
spec 16461 51 16466
subst 16426 16440 16428 16458 16467
subst 16426 16428 16316 16438 16468
s 16315
= 1 16425
+ 16315 0
s 16472
+ 16424 0
s 16474
= 16475 208
add0 16315
law 16477
refl 16473
law 16479
subst 16476 16472 16315 16478 16480
addS 16315 0
law 16482
subst 16426 16473 16470 16481 16483
refl 16423
law 16485
subst 16471 16423 16470 16484 16486
= 16307 208
= 14226 1
+ 15093 606
+ 15185 777
= 16491 1
+ 810 16362
+ 1249 16364
= 16494 3212
refl 16493
law 16496
subst 16495 16362 16324 16367 16497
spec 16386 606 16391
subst 16492 16493 16331 16498 16499
subst 16492 16331 16315 16346 16500
= 14226 16397
spec 7939 810 7940
refl 14064
law 16504
subst 16502 3423 15093 16503 16505
subst 16489 16490 16315 16501 16506
refl 16296
law 16508
subst 16488 14064 16315 16507 16509
subst 16314 16470 16423 16487 16510
subst 16314 16423 16316 16469 16511
subst 16314 16316 16317 16422 16512
subst 16309 1296 777 16313 16513
mp 16297 16306 16514
intro 16515
mp 16300 16305 16516
intro 16517
mp 16303 16304 16518
intro 16519
mp 15196 16295 16520
intro 16521
intro 16522
intro 16306
intro 16524
mp 15202 4201 16525
intro 16526
dne 16527
mp 14282 16523 16528
intro 16529
intro 16305
intro 16531
mp 15202 4201 16532
intro 16533
dne 16534
mp 15200 16530 16535
intro 16536
mp 15203 16537 4201
mp 16294 4201 16538
intro 16539
gen 16540
mp 15205 16277 16541
intro 16542
dne 16543
mp 15199 4201 16544
intro 16545
gen 16546
mp 15110 15182 16547
intro 16548
dne 16549
intro 16550
mp 2568 4201 4201
intro 16552
intro 16553
mp 2872 4201 16554
intro 16555
dne 16556
mp 2568 16551 16557
intro 16558
mp 207 4201 4201
intro 16560
intro 16561
mp 2872 4201 16562
intro 16563
dne 16564
mp 207 16559 16565
intro 16566
mp 2873 4201 4201
intro 16568
intro 16569
mp 2875 4201 16570
intro 16571
dne 16572
mp 2873 16567 16573
intro 16574
mp 2562 4201 4201
intro 16576
intro 16577
mp 2875 4201 16578
intro 16579
dne 16580
mp 2562 16575 16581
intro 16582
mp 2876 4201 4201
intro 16584
intro 16585
mp 13944 4201 16586
intro 16587
dne 16588
mp 2876 16583 16589
intro 16590
mp 13943 4201 4201
intro 16592
intro 16593
mp 13944 4201 16594
intro 16595
dne 16596
mp 13943 16591 16597
intro 16598
mp 13945 4201 4201
intro 16600
intro 16601
mp 13947 4201 16602
intro 16603
dne 16604
mp 13945 16599 16605
intro 16606
mp 2555 4201 4201
intro 16608
intro 16609
mp 13947 4201 16610
intro 16611
dne 16612
mp 2555 16607 16613
intro 16614
mp 13948 16615 4201
mp 15107 4201 16616
intro 16617
gen 16618
mp 13950 15090 16619
intro 16620
dne 16621
mp 13885 4201 16622
intro 16623
gen 16624
mp 13867 13868 16625
intro 16626
dne 16627
mp 13851 4201 16628
intro 16629
gen 16630
mp 13815 13834 16631
intro 16632
dne 16633
intro 16634
mp 3399 4201 4201
intro 16636
intro 16637
mp 13752 4201 16638
intro 16639
dne 16640
mp 3399 16635 16641
intro 16642
mp 2664 4201 4201
intro 16644
intro 16645
mp 13752 4201 16646
intro 16647
dne 16648
mp 2664 16643 16649
intro 16650
mp 13753 16651 4201
mp 13799 4201 16652
intro 16653
gen 16654
mp 13755 4201 16655
intro 16656
dne 16657
intro 16658
mp 3408 4201 4201
intro 16660
intro 16661
mp 13757 4201 16662
intro 16663
dne 16664
mp 3408 16659 16665
intro 16666
mp 13756 4201 4201
intro 16668
intro 16669
mp 13757 4201 16670
intro 16671
dne 16672
mp 13756 16667 16673
intro 16674
mp 13758 4201 4201
intro 16676
intro 16677
mp 13760 4201 16678
intro 16679
dne 16680
mp 13758 16675 16681
intro 16682
mp 13751 4201 4201
intro 16684
intro 16685
mp 13760 4201 16686
intro 16687
dne 16688
mp 13751 16683 16689
intro 16690
mp 13761 4201 4201
intro 16692
intro 16693
mp 13763 4201 16694
intro 16695
dne 16696
mp 13761 16691 16697
intro 16698
mp 2650 4201 4201
intro 16700
intro 16701
mp 13763 4201 16702
intro 16703
dne 16704
mp 2650 16699 16705
intro 16706
mp 13764 16707 4201
mp 13782 4201 16708
intro 16709
gen 16710
mp 13766 4201 16711
intro 16712
dne 16713
mp 13750 4201 16714
intro 16715
gen 16716
mp 211 13735 16717
intro 16718
dne 16719
intro 16720
intro 16721
intro 16722
intro 16723
intro 16724
intro 16725
intro 16726
intro 16727
intro 16728
intro 16729
intro 16730
gen 16731
gen 16732
gen 16733
gen 16734
gen 16735
gen 16736
gen 16737
gen 16738
gen 16739
mp 3522 13650 16740
intro 16741
= 127 1953
imp 3196 89
imp 16743 16744
imp 16745 89
imp 16746 89
all 16747
= 59 1249
imp 16749 89
all 16750
imp 16751 89
imp 1519 16310
imp 16752 16753
all 16754
imp 16755 89
imp 3190 16756
imp 16757 89
= 3191 599
imp 16759 89
all 16760
imp 16761 89
= 3191 606
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
= 3191 650
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
imp 13968 2315
all 16773
all 16774
= 3357 13974
imp 16776 89
all 16777
imp 16778 89
+ 13979 599
= 17 16780
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 16779 16785
imp 16786 89
imp 16787 89
imp 16775 16788
imp 16789 89
imp 16790 89
imp 262 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 13968 2919
all 16800
all 16801
= 752 13974
imp 16803 89
all 16804
imp 16805 89
+ 13979 127
= 17 16807
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 16806 16812
imp 16813 89
imp 16814 89
imp 16802 16815
imp 16816 89
imp 16817 89
imp 262 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
+ 5 2965
= 142 16827
imp 3264 89
imp 16828 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 16826 16834
imp 16799 16835
imp 16772 16836
imp 16767 16837
imp 16762 16838
imp 15482 16839
imp 16758 16840
= 59 2811
imp 16842 89
all 16843
imp 16844 89
= 1 1249
imp 1519 16846
imp 16845 16847
all 16848
imp 16849 89
imp 3258 16850
imp 16851 89
= 3259 606
imp 16853 89
all 16854
imp 16855 89
= 3259 777
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
= 3259 876
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 14003 2777
all 16867
all 16868
= 649 14009
imp 16870 89
all 16871
imp 16872 89
+ 14014 142
= 17 16874
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
imp 16873 16879
imp 16880 89
imp 16881 89
imp 16869 16882
imp 16883 89
imp 16884 89
imp 262 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 14003 2315
all 16894
all 16895
= 752 14009
imp 16897 89
all 16898
imp 16899 89
+ 14014 127
= 17 16901
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
imp 16900 16906
imp 16907 89
imp 16908 89
imp 16896 16909
imp 16910 89
imp 16911 89
imp 262 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
+ 5 2337
= 17 16921
* 2811 1
= 16923 5
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 16928 89
imp 16922 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 16920 16934
imp 16893 16935
imp 16866 16936
imp 16861 16937
imp 16856 16938
imp 3302 16939
imp 16852 16940
all 16941
= 247 2811
imp 16943 89
all 16944
imp 16945 89
= 59 2299
imp 16947 89
all 16948
imp 16949 89
imp 1519 6351
imp 16950 16951
all 16952
imp 16953 89
imp 16946 16954
imp 16955 89
= 810 7529
= 16923 777
imp 16958 89
all 16959
imp 16960 89
= 16923 810
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
= 16923 386
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
imp 3025 3165
all 16972
all 16973
imp 16974 3045
imp 16975 89
imp 16976 89
imp 262 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 3025 2777
all 16986
all 16987
imp 16988 3072
imp 16989 89
imp 16990 89
imp 262 16991
imp 16992 89
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
+ 5 3086
= 17 17000
* 2299 1
= 17002 5
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 17007 89
imp 17001 17008
imp 17009 89
imp 17010 89
all 17011
imp 17012 89
imp 16999 17013
imp 16985 17014
imp 16971 17015
imp 16966 17016
imp 16961 17017
imp 16957 17018
imp 16956 17019
all 17020
all 17021
= 247 2299
imp 17023 89
all 17024
imp 17025 89
= 59 2761
imp 17027 89
all 17028
imp 17029 89
imp 1519 6372
imp 17030 17031
all 17032
imp 17033 89
imp 17026 17034
imp 17035 89
+ 810 127
= 1249 17037
= 17002 142
imp 17039 89
all 17040
imp 17041 89
= 17002 1249
imp 17043 89
all 17044
imp 17045 89
imp 17046 89
= 17002 386
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
imp 3025 3235
all 17053
all 17054
imp 17055 3045
imp 17056 89
imp 17057 89
imp 262 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 16974 3072
imp 17067 89
imp 17068 89
imp 262 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
* 2761 1
= 17078 5
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 17083 89
imp 3085 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17077 17089
imp 17066 17090
imp 17052 17091
imp 17047 17092
imp 17042 17093
imp 17038 17094
imp 17036 17095
all 17096
all 17097
all 17098
= 247 2761
imp 17100 89
all 17101
imp 17102 89
= 59 3149
imp 17104 89
all 17105
imp 17106 89
= 1 2761
imp 1519 17108
imp 17107 17109
all 17110
imp 17111 89
imp 17103 17112
imp 17113 89
= 2811 2606
= 17078 142
imp 17116 89
all 17117
imp 17118 89
= 17078 282
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
= 17078 386
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
imp 3025 4767
all 17130
all 17131
imp 17132 3045
imp 17133 89
imp 17134 89
imp 262 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
* 3149 1
= 17144 5
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 17149 89
imp 3085 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 3083 17155
imp 17143 17156
imp 17129 17157
imp 17124 17158
imp 17119 17159
imp 17115 17160
imp 17114 17161
all 17162
all 17163
all 17164
all 17165
= 247 3149
imp 17167 89
all 17168
imp 17169 89
= 59 3219
imp 17171 89
all 17172
imp 17173 89
= 1 3149
imp 1519 17175
imp 17174 17176
all 17177
imp 17178 89
imp 17170 17179
imp 17180 89
= 17144 142
imp 17182 89
all 17183
imp 17184 89
= 17144 282
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
= 17144 386
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
* 3219 1
= 17196 5
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
imp 17201 89
imp 3085 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 3083 17207
imp 3056 17208
imp 17195 17209
imp 17190 17210
imp 17185 17211
imp 3007 17212
imp 17181 17213
all 17214
all 17215
all 17216
all 17217
all 17218
spec 3110 606 4201
spec 17219 599 17220
spec 17166 282 17221
spec 17099 142 17222
spec 17022 127 17223
spec 16942 17 17224
spec 16841 5 17225
mp 3126 17226 4201
mp 3127 17227 4201
mp 3131 17228 4201
mp 3136 17229 4201
mp 3141 17230 4201
mp 2933 17231 4201
mp 2960 17232 4201
= 142 128
= 7938 51
imp 17235 89
all 17236
imp 17237 89
imp 17238 1350
imp 1415 1350
imp 4770 1312
imp 17241 89
imp 17242 89
imp 262 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 17251 2851
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 1527 16928
imp 16946 17257
imp 17258 89
imp 17256 17259
imp 17260 89
imp 17261 89
imp 17240 17262
imp 17263 89
imp 17264 89
imp 17239 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 17234 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
= 2961 0
imp 17277 1233
= 64 9767
imp 17279 89
imp 3249 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17277 89
imp 17286 3264
imp 3258 17287
imp 17288 89
imp 17285 17289
imp 17290 89
imp 17291 89
imp 17278 17292
imp 17293 89
imp 17294 89
imp 3217 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 16743 17301
imp 17302 89
spec 17274 1283 4201
mp 16743 4201 4201
imp 17238 1415
= 9767 0
imp 17307 1415
imp 1011 4767
all 17309
all 17310
imp 17311 1046
imp 17312 89
imp 17313 89
imp 262 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
= 64 12379
imp 17323 89
imp 17322 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17307 89
imp 17330 16928
imp 16946 17331
imp 17332 89
imp 17329 17333
imp 17334 89
imp 17335 89
imp 17308 17336
imp 17337 89
imp 17338 89
imp 17306 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 3303 1233
imp 3249 3448
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 3304 3264
imp 3258 17351
imp 17352 89
imp 17350 17353
imp 17354 89
imp 17355 89
imp 17345 17356
imp 17357 89
imp 17358 89
imp 3217 17359
imp 17360 89
imp 17361 89
all 17362
= 12913 0
imp 17238 17364
imp 17307 17364
= 184 5600
imp 17367 89
all 17368
imp 17369 89
imp 17370 4767
all 17371
all 17372
* 16404 5
s 17374
= 752 17375
imp 17376 89
all 17377
imp 17378 89
* 1 17375
+ 17380 127
= 17 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17379 17386
imp 17387 89
imp 17388 89
imp 17373 17389
imp 17390 89
imp 17391 89
imp 262 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 17324
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 17405 17333
imp 17406 89
imp 17407 89
imp 17366 17408
imp 17409 89
imp 17410 89
imp 17365 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 17238 12204
imp 1233 12204
imp 266 4767
all 17419
all 17420
imp 17421 968
imp 17422 89
imp 17423 89
imp 262 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 1418
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 1234 16928
imp 16946 17438
imp 17439 89
imp 17437 17440
imp 17441 89
imp 17442 89
imp 17418 17443
imp 17444 89
imp 17445 89
imp 17417 17446
imp 17447 89
imp 17448 89
all 17449
imp 3216 12204
imp 266 3235
all 17452
all 17453
imp 17454 968
imp 17455 89
imp 17456 89
imp 262 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
= 1379 17
imp 17466 89
imp 17465 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
= 3259 17
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
imp 1527 17477
imp 3258 17478
imp 17479 89
imp 17472 17480
imp 17481 89
imp 17482 89
imp 12205 17483
imp 17484 89
imp 17485 89
imp 17451 17486
imp 17487 89
spec 17449 5 4201
mp 17451 4201 12252
imp 266 3165
all 17491
all 17492
imp 17493 306
imp 17494 89
imp 17495 89
imp 262 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
= 248 5
imp 17505 89
imp 17504 17506
imp 17507 89
spec 17470 51 4201
spec 317 810 4201
mp 17504 4201 17510
mp 17505 17511 6427
intro 17512
mp 17508 17509 17513
intro 17514
mp 17472 4201 17515
intro 4201
intro 17517
mp 17479 17516 17518
intro 17519
mp 17482 12253 17520
intro 17521
mp 17485 17490 17522
intro 17523
mp 17488 17489 17524
intro 17525
= 15352 51
imp 17527 89
all 17528
imp 17529 89
= 13459 0
imp 17530 17531
= 12379 0
imp 17533 17531
= 184 7946
imp 17535 89
all 17536
imp 17537 89
imp 17538 4865
all 17539
all 17540
* 5599 5
s 17542
= 752 17543
imp 17544 89
all 17545
imp 17546 89
* 1 17543
+ 17548 127
= 17 17549
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 17547 17554
imp 17555 89
imp 17556 89
imp 17541 17557
imp 17558 89
imp 17559 89
imp 262 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
= 64 15846
imp 17569 89
imp 17568 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 17533 89
imp 17576 17007
imp 17026 17577
imp 17578 89
imp 17575 17579
imp 17580 89
imp 17581 89
imp 17534 17582
imp 17583 89
imp 17584 89
imp 17532 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
= 2436 12379
imp 17591 89
imp 17400 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
= 16923 69
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 17330 17602
imp 16946 17603
imp 17604 89
imp 17597 17605
imp 17606 89
imp 17607 89
imp 17366 17608
imp 17609 89
imp 17610 89
imp 17365 17611
imp 17612 89
spec 17588 59 4201
= 1379 777
imp 17615 89
imp 17251 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
= 16923 17
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
imp 3406 17626
imp 16946 17627
imp 17628 89
imp 17621 17629
imp 17630 89
imp 17631 89
imp 3384 17632
imp 17633 89
imp 17634 89
imp 17239 17635
imp 17636 89
imp 17530 2290
imp 4368 2290
imp 10584 4247
imp 17640 89
imp 17641 89
imp 262 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
= 1058 810
imp 17651 89
imp 17650 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
= 17002 127
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
imp 4404 17662
imp 17026 17663
imp 17664 89
imp 17657 17665
imp 17666 89
imp 17667 89
imp 17639 17668
imp 17669 89
imp 17670 89
imp 17638 17671
imp 17672 89
imp 17530 12204
imp 1350 12204
imp 266 4865
all 17676
all 17677
imp 17678 968
imp 17679 89
imp 17680 89
imp 262 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 1546
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 1387 17007
imp 17026 17695
imp 17696 89
imp 17694 17697
imp 17698 89
imp 17699 89
imp 17675 17700
imp 17701 89
imp 17702 89
imp 17674 17703
imp 17704 89
= 7431 15846
imp 17706 89
imp 17568 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
= 17002 163
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
imp 17576 17717
imp 17026 17718
imp 17719 89
imp 17712 17720
imp 17721 89
imp 17722 89
imp 17534 17723
imp 17724 89
imp 17725 89
imp 17532 17726
imp 17727 89
imp 17705 17728
imp 17673 17729
imp 1387 17730
imp 4404 17731
imp 17036 17732
+ 2761 1
= 17734 51
imp 17735 89
all 17736
imp 17737 89
imp 17738 2288
imp 4534 2288
imp 4334 10666
all 17741
all 17742
imp 17743 4385
imp 17744 89
imp 17745 89
imp 262 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 17754 7352
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
= 17078 17
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
imp 4543 17764
imp 17103 17765
imp 17766 89
imp 17759 17767
imp 17768 89
imp 17769 89
imp 17740 17770
imp 17771 89
imp 17772 89
imp 17739 17773
imp 17774 89
imp 17738 12204
imp 2290 12204
imp 266 10666
all 17778
all 17779
imp 17780 968
imp 17781 89
imp 17782 89
imp 262 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 17791 2371
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
imp 2291 17083
imp 17103 17797
imp 17798 89
imp 17796 17799
imp 17800 89
imp 17801 89
imp 17777 17802
imp 17803 89
imp 17804 89
imp 17776 17805
imp 17806 89
+ 282 0
= 17808 0
imp 17738 17809
= 15846 0
imp 17811 17809
= 184 7948
imp 17813 89
all 17814
imp 17815 89
imp 17816 10666
all 17817
all 17818
* 5601 5
s 17820
= 752 17821
imp 17822 89
all 17823
imp 17824 89
* 1 17821
+ 17826 127
= 17 17827
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
imp 17825 17832
imp 17833 89
imp 17834 89
imp 17819 17835
imp 17836 89
imp 17837 89
imp 262 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
* 1249 282
= 2436 17847
imp 17848 89
imp 17846 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 17811 89
= 17078 69
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 17855 17860
imp 17103 17861
imp 17862 89
imp 17854 17863
imp 17864 89
imp 17865 89
imp 17812 17866
imp 17867 89
imp 17868 89
imp 17810 17869
imp 17870 89
imp 17807 17871
imp 17775 17872
imp 2291 17873
imp 4543 17874
imp 17114 17875
all 17876
+ 3149 1
= 17878 51
imp 17879 89
all 17880
imp 17881 89
imp 17882 3303
imp 4666 3303
imp 4501 10722
all 17885
all 17886
imp 17887 7339
imp 17888 89
imp 17889 89
imp 262 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
= 1379 2811
imp 17899 89
imp 17898 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
= 17144 17
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 4675 17910
imp 17170 17911
imp 17912 89
imp 17905 17913
imp 17914 89
imp 17915 89
imp 17884 17916
imp 17917 89
imp 17918 89
imp 17883 17919
imp 17920 89
imp 17882 1233
imp 2288 1233
imp 14037 1367
imp 17924 89
imp 17925 89
imp 262 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 3181
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 2289 17149
imp 17170 17940
imp 17941 89
imp 17939 17942
imp 17943 89
imp 17944 89
imp 17923 17945
imp 17946 89
imp 17947 89
imp 17922 17948
imp 17949 89
= 13243 0
imp 17882 17951
= 17847 0
imp 17953 17951
+ 2299 777
= 184 17955
imp 17956 89
all 17957
imp 17958 89
imp 17959 10722
all 17960
all 17961
+ 1249 599
s 17963
* 17964 5
s 17965
= 752 17966
imp 17967 89
all 17968
imp 17969 89
* 1 17966
+ 17971 127
= 17 17972
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 17970 17977
imp 17978 89
imp 17979 89
imp 17962 17980
imp 17981 89
imp 17982 89
imp 262 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
all 17989
imp 17990 89
= 2436 15838
imp 17992 89
imp 17991 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 17953 89
= 17144 69
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
imp 17999 18004
imp 17170 18005
imp 18006 89
imp 17998 18007
imp 18008 89
imp 18009 89
imp 17954 18010
imp 18011 89
imp 18012 89
imp 17952 18013
imp 18014 89
imp 17950 18015
imp 17921 18016
imp 2289 18017
imp 4675 18018
imp 17181 18019
all 18020
all 18021
= 247 3219
imp 18023 89
all 18024
imp 18025 89
= 59 4751
imp 18027 89
all 18028
imp 18029 89
= 1 3219
imp 1519 18031
imp 18030 18032
all 18033
imp 18034 89
imp 18026 18035
imp 18036 89
+ 3219 1
= 18038 51
imp 18039 89
all 18040
imp 18041 89
imp 18042 1350
imp 14187 1312
imp 18044 89
imp 18045 89
imp 262 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 18054 7498
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
= 17196 17
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 4791 18064
imp 18026 18065
imp 18066 89
imp 18059 18067
imp 18068 89
imp 18069 89
imp 4783 18070
imp 18071 89
imp 18072 89
imp 18043 18073
imp 18074 89
imp 18042 1233
imp 1180 14184
all 18077
all 18078
imp 18079 1367
imp 18080 89
imp 18081 89
imp 262 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 3448
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 3304 17201
imp 18026 18096
imp 18097 89
imp 18095 18098
imp 18099 89
imp 18100 89
imp 17345 18101
imp 18102 89
imp 18103 89
imp 18076 18104
imp 18105 89
imp 18042 2394
= 15838 0
imp 18108 2394
imp 2403 14184
all 18110
all 18111
imp 18112 2424
imp 18113 89
imp 18114 89
imp 262 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
* 2299 606
= 2436 18124
imp 18125 89
imp 18123 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 18108 89
= 17196 69
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
imp 18132 18137
imp 18026 18138
imp 18139 89
imp 18131 18140
imp 18141 89
imp 18142 89
imp 18109 18143
imp 18144 89
imp 18145 89
imp 18107 18146
imp 18147 89
imp 18106 18148
imp 18075 18149
imp 3304 18150
imp 4791 18151
imp 18037 18152
all 18153
all 18154
all 18155
= 247 4751
imp 18157 89
all 18158
imp 18159 89
= 59 4849
imp 18161 89
all 18162
imp 18163 89
= 1 4751
imp 1519 18165
imp 18164 18166
all 18167
imp 18168 89
imp 18160 18169
imp 18170 89
+ 4751 1
= 18172 51
imp 18173 89
all 18174
imp 18175 89
imp 18176 1350
imp 1292 14346
all 18178
all 18179
imp 18180 1312
imp 18181 89
imp 18182 89
imp 262 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 7636
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
* 4751 1
= 18197 17
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
imp 7597 18202
imp 18160 18203
imp 18204 89
imp 18196 18205
imp 18206 89
imp 18207 89
imp 10607 18208
imp 18209 89
imp 18210 89
imp 18177 18211
imp 18212 89
imp 18176 1233
imp 1180 14346
all 18215
all 18216
imp 18217 1367
imp 18218 89
imp 18219 89
imp 262 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 2371
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
= 18197 5
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
imp 2291 18238
imp 18160 18239
imp 18240 89
imp 18233 18241
imp 18242 89
imp 18243 89
imp 2355 18244
imp 18245 89
imp 18246 89
imp 18214 18247
imp 18248 89
imp 18176 2394
* 2299 142
= 18251 0
imp 18252 2394
imp 2403 14346
all 18254
all 18255
imp 18256 2424
imp 18257 89
imp 18258 89
imp 262 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
* 2761 282
= 2436 18268
imp 18269 89
imp 18267 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 18252 89
= 18197 69
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 18276 18281
imp 18160 18282
imp 18283 89
imp 18275 18284
imp 18285 89
imp 18286 89
imp 18253 18287
imp 18288 89
imp 18289 89
imp 18250 18290
imp 18291 89
imp 18249 18292
imp 18213 18293
imp 2291 18294
imp 7597 18295
imp 18171 18296
all 18297
all 18298
all 18299
all 18300
= 247 4849
imp 18302 89
all 18303
imp 18304 89
= 59 10650
imp 18306 89
all 18307
imp 18308 89
= 1 4849
imp 1519 18310
imp 18309 18311
all 18312
imp 18313 89
imp 18305 18314
imp 18315 89
+ 4849 1
= 18317 51
imp 18318 89
all 18319
imp 18320 89
imp 18321 1350
imp 1292 14461
all 18323
all 18324
imp 18325 1312
imp 18326 89
imp 18327 89
imp 262 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
imp 18336 2331
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
* 4849 1
= 18342 17
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 2289 18347
imp 18305 18348
imp 18349 89
imp 18341 18350
imp 18351 89
imp 18352 89
imp 2298 18353
imp 18354 89
imp 18355 89
imp 18322 18356
imp 18357 89
imp 18321 1233
imp 1180 14461
all 18360
all 18361
imp 18362 1367
imp 18363 89
imp 18364 89
imp 262 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 18373 2371
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
= 18342 5
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 2291 18383
imp 18305 18384
imp 18385 89
imp 18378 18386
imp 18387 89
imp 18388 89
imp 2355 18389
imp 18390 89
imp 18391 89
imp 18359 18392
imp 18393 89
imp 18321 2394
imp 2403 14461
all 18396
all 18397
imp 18398 2424
imp 18399 89
imp 18400 89
imp 262 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 2439
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
= 18342 69
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 2445 18419
imp 18305 18420
imp 18421 89
imp 18414 18422
imp 18423 89
imp 18424 89
imp 2398 18425
imp 18426 89
imp 18427 89
imp 18395 18428
imp 18429 89
imp 18394 18430
imp 18358 18431
imp 2291 18432
imp 2289 18433
imp 18316 18434
all 18435
all 18436
all 18437
all 18438
all 18439
spec 2472 1249 4201
spec 18440 606 18441
spec 18301 17 18442
spec 18156 127 18443
spec 18022 0 18444
spec 17877 5 18445
spec 17733 1 18446
mp 16956 18447 4201
mp 3406 18448 4201
= 16923 127
imp 18450 89
all 18451
imp 18452 89
refl 17
law 18454
subst 1520 17 0 4201 18455
spec 102 1249 4201
subst 17006 0 17 18456 18457
mp 18453 4201 18458
intro 18459
mp 1234 18449 18460
mp 17637 18461 4201
mp 17448 18462 4201
mp 17613 17614 18463
intro 18464
mp 17590 4201 18465
intro 18466
gen 18467
mp 17450 17526 18468
intro 18469
dne 18470
mp 17416 4201 18471
intro 18472
gen 18473
mp 17363 4201 18474
intro 18475
dne 18476
subst 17344 6307 5 6869 18477
mp 17300 17305 18478
intro 18479
mp 17303 17304 18480
intro 18481
intro 18482
mp 3196 4201 4201
intro 18484
intro 18485
mp 16745 4201 18486
intro 18487
dne 18488
mp 3196 18483 18489
intro 18490
intro 17305
intro 18492
mp 16745 4201 18493
intro 18494
dne 18495
mp 16743 18491 18496
intro 18497
mp 16746 18498 4201
mp 17276 4201 18499
intro 18500
gen 18501
mp 16748 17233 18502
intro 18503
dne 18504
intro 18505
intro 18506
intro 18507
intro 18508
intro 18509
intro 18510
intro 18511
intro 18512
intro 18513
gen 18514
gen 18515
gen 18516
gen 18517
gen 18518
gen 18519
gen 18520
gen 18521
mp 3301 16742 18522
intro 18523
imp 1378 89
all 18525
imp 770 2919
all 18527
all 18528
imp 18529 864
imp 18530 89
imp 18531 89
imp 262 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
spec 922 142 4201
spec 18543 17 18544
imp 16748 89
imp 16802 13988
imp 18547 89
imp 18548 89
imp 262 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 3873 1312
imp 18558 89
imp 18559 89
imp 262 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
= 282 9797
* 876 17
+ 18570 2337
= 5 18571
imp 18572 89
imp 18569 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18568 18581
imp 18557 18582
imp 16799 18583
= 3326 14009
imp 18585 89
all 18586
imp 18587 89
+ 14014 606
= 17 18589
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 18588 18594
imp 18595 89
imp 18596 89
imp 16869 18597
imp 18598 89
imp 18599 89
imp 262 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 16896 16882
imp 18609 89
imp 18610 89
imp 262 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 3356 4247
imp 18620 89
imp 18621 89
imp 262 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
= 599 9696
* 1296 17
+ 18632 3086
= 5 18633
imp 18634 89
imp 18631 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 18630 18643
imp 18619 18644
imp 18608 18645
all 18646
imp 14136 3165
all 18648
all 18649
= 2523 14142
imp 18651 89
all 18652
imp 18653 89
+ 14147 282
= 17 18655
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 18654 18660
imp 18661 89
imp 18662 89
imp 18650 18663
imp 18664 89
imp 18665 89
imp 262 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 14136 2777
all 18675
all 18676
= 649 14142
imp 18678 89
all 18679
imp 18680 89
+ 14147 142
= 17 18682
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
imp 18681 18687
imp 18688 89
imp 18689 89
imp 18677 18690
imp 18691 89
imp 18692 89
imp 262 18693
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
imp 4337 4385
imp 18702 89
imp 18703 89
imp 262 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
= 142 9724
* 2725 17
+ 18714 3191
= 5 18715
imp 18716 89
imp 18713 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 18712 18725
imp 18701 18726
imp 18674 18727
all 18728
all 18729
imp 2729 3235
all 18731
all 18732
imp 18733 2749
imp 18734 89
imp 18735 89
imp 262 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
imp 15562 2949
imp 18745 89
imp 18746 89
imp 262 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 1180 3165
all 18756
all 18757
imp 18758 1367
imp 18759 89
imp 18760 89
imp 262 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 18766 89
all 18767
imp 18768 89
* 1249 5
+ 127 18770
= 142 18771
+ 2964 3259
= 5 18773
imp 18774 89
imp 18772 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 18769 18783
imp 18755 18784
imp 18744 18785
all 18786
all 18787
all 18788
= 606 13238
imp 2729 4767
all 18791
all 18792
imp 18793 2749
imp 18794 89
imp 18795 89
imp 262 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18733 2949
imp 18805 89
imp 18806 89
imp 262 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 3249 2976
imp 18815 18816
imp 18804 18817
all 18818
all 18819
all 18820
all 18821
imp 18790 18822
= 777 8
imp 2729 4865
all 18825
all 18826
imp 18827 2749
imp 18828 89
imp 18829 89
imp 262 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 2978
all 18839
all 18840
all 18841
all 18842
imp 18824 18843
all 18844
spec 2986 599 4201
spec 18845 282 18846
spec 18823 142 18847
mp 3127 18848 4201
spec 18789 127 18849
spec 18730 17 18850
spec 18647 5 18851
spec 18584 1 18852
mp 2933 18853 4201
mp 2960 18854 4201
mp 1378 18855 4201
= 142 11751
imp 18857 16829
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
= 282 12094
imp 18863 16929
imp 18864 89
imp 18865 89
all 18866
imp 18867 89
imp 17477 89
imp 2963 18869
imp 18870 89
spec 18866 5 4201
mp 2963 4201 4201
* 876 127
= 3259 18874
imp 18875 89
all 18876
imp 18877 89
= 3259 127
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
= 16923 1296
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
= 16923 1297
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
imp 16928 18893
imp 18888 18894
imp 16956 18895
= 17002 17
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
= 17002 69
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
imp 17007 18906
imp 18901 18907
imp 17036 18908
all 18909
spec 2271 810 4201
spec 18910 650 18911
spec 18896 17 18912
mp 16852 18913 4201
mp 16866 18914 4201
= 2523 3328
imp 18916 89
all 18917
imp 18918 89
+ 3333 282
= 17 18920
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
imp 18919 18925
imp 18926 89
imp 18927 89
imp 3356 18928
imp 18929 89
imp 18930 89
imp 262 18931
imp 18932 89
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
all 18937
imp 18938 89
imp 18712 16928
imp 770 3165
all 18941
all 18942
imp 18943 864
imp 18944 89
imp 18945 89
imp 262 18946
imp 18947 89
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
imp 18954 17007
all 18955
imp 16966 18956
imp 16956 18957
imp 875 17083
all 18959
imp 18901 18960
imp 17036 18961
all 18962
spec 3005 810 4201
spec 18963 606 18964
spec 18958 282 18965
mp 16852 18966 4201
mp 16861 18967 4201
spec 18940 17 18968
mp 18939 18969 4201
mp 18883 18915 18970
+ 8505 18874
= 3259 18972
imp 18973 89
all 18974
imp 18975 89
= 3259 8505
imp 18977 89
all 18978
imp 18979 89
* 777 17
= 16923 18981
imp 18982 89
all 18983
imp 18984 89
+ 18981 5
= 16923 18986
imp 18987 89
all 18988
imp 18989 89
imp 18990 16927
imp 18985 18991
= 17002 18
imp 18993 89
all 18994
imp 18995 89
imp 18996 17006
imp 18900 18997
all 18998
spec 1923 810 4201
spec 18999 2965 19000
spec 18992 2964 19001
= 16923 9686
imp 19003 89
all 19004
imp 19005 89
imp 16961 19006
imp 18900 18905
all 19008
spec 352 810 4201
spec 19009 599 19010
spec 19007 1 19011
mp 16856 19012 4201
mp 18980 19002 19013
+ 2965 2964
+ 18874 8505
= 19016 1
+ 17 2187
+ 8573 19018
= 1 18972
= 18972 1
+ 8573 2964
+ 845 18874
+ 845 1
= 19023 19024
= 18874 1
* 3864 17
* 4212 127
= 19028 1
+ 6421 9749
* 51 127
+ 19031 9574
= 19032 1
+ 17 9749
+ 127 9574
= 19035 128
refl 19034
law 19037
subst 19036 9749 2187 9923 19038
+ 1 9574
= 19032 19040
spec 56 17 4201
refl 19030
law 19043
subst 19041 6421 17 19042 19044
subst 19033 19034 19018 19039 19045
* 4212 1
+ 55 2965
= 19047 19048
spec 5967 282 5968
spec 19049 17 19050
subst 19029 19030 19018 19046 19051
= 18874 1058
= 876 1
+ 282 51
+ 1 599
= 13238 19056
spec 15 282 4201
spec 19057 51 19058
+ 599 51
= 1 19060
= 19060 1
s 17808
+ 599 0
s 19064
= 19065 208
add0 282
law 19067
refl 19063
law 19069
subst 19066 17808 282 19068 19070
addS 282 0
law 19072
subst 19062 19063 650 19071 19073
refl 19055
law 19075
subst 19061 19055 650 19074 19076
subst 19054 19055 3864 19059 19077
refl 2964
law 19079
subst 19053 650 3864 19078 19080
subst 19026 19027 19018 19052 19081
refl 19022
law 19083
subst 19025 2964 19018 19082 19084
+ 1 18874
= 18972 19086
* 1 606
= 2337 19088
spec 66 599 4201
spec 19089 1 19090
refl 19015
law 19092
subst 19087 2965 8573 19091 19093
subst 19021 19022 19019 19085 19094
subst 19020 19015 19019 19095 19093
+ 19018 8573
+ 127 10180
+ 19098 845
= 19099 1
+ 8573 2187
+ 17 19101
+ 127 19024
+ 845 128
= 19103 19104
spec 5212 8573 5213
spec 19105 2187 19106
+ 2187 8573
+ 17 19108
+ 10180 845
+ 127 19110
= 19111 128
+ 10180 1
+ 1 10180
= 19113 19114
spec 15 2187 4201
spec 19115 8573 19116
refl 19109
law 19118
subst 19112 19108 19101 19117 19119
+ 19098 1
+ 127 19113
= 19121 19122
spec 8565 2187 8566
spec 19123 8573 19124
subst 19100 19109 19102 19120 19125
subst 19100 19102 19019 19107 19126
+ 19018 2965
+ 19098 8505
= 19129 19121
refl 19128
law 19131
subst 19130 2965 8573 19091 19132
+ 1 8505
= 19016 19134
refl 2966
law 19136
subst 19135 2964 19018 19082 19137
subst 19017 19128 19097 19133 19138
subst 19017 19097 19019 19127 19139
subst 19017 19019 19015 19096 19140
subst 2084 2966 19015 19141 4201
subst 16927 5 19015 19142 4201
mp 18976 19014 19143
mp 18878 18971 19144
intro 19145
mp 17477 18873 19146
intro 19147
mp 18871 18872 19148
intro 19149
intro 19150
mp 2967 4201 4201
intro 19152
intro 19153
mp 2969 4201 19154
intro 19155
dne 19156
mp 2967 19151 19157
intro 19158
intro 18873
intro 19160
mp 2969 4201 19161
intro 19162
dne 19163
mp 2963 19159 19164
intro 19165
mp 2970 19166 4201
mp 18868 4201 19167
intro 19168
gen 19169
mp 2972 4201 19170
intro 19171
dne 19172
mp 18862 4201 19173
intro 19174
gen 19175
mp 2975 18856 19176
intro 19177
dne 19178
mp 18546 4201 19179
intro 19180
gen 19181
mp 18526 18545 19182
intro 19183
dne 19184
intro 19185
intro 19186
intro 19187
intro 19188
intro 19189
intro 19190
intro 19191
gen 19192
gen 19193
gen 19194
gen 19195
gen 19196
gen 19197
gen 19198
mp 3111 18524 19199
intro 19200
imp 1541 1288
all 19202
imp 1519 8981
imp 455 19204
all 19205
imp 19206 89
imp 1427 19207
imp 19208 89
imp 13298 89
imp 875 19210
all 19211
all 19212
imp 1433 19213
imp 19209 19214
spec 3000 17 4201
spec 19215 5 19216
mp 1526 19217 4201
mp 2264 19218 4201
spec 19203 1 19219
intro 19220
intro 19221
gen 19222
gen 19223
gen 19224
mp 3006 19201 19225
intro 19226
imp 1007 1433
all 19228
imp 2996 19229
all 19230
imp 979 2265
all 19232
ind 2996
imp 266 860
all 19235
all 19236
imp 19237 968
imp 19238 89
imp 19239 89
imp 262 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
all 19246
imp 19247 89
imp 19248 980
spec 982 5 4201
spec 19249 1 19250
mp 979 19251 4201
subst 1653 1 51 19252 6211
= 17 51
= 51 17
= 51 1
imp 19256 89
imp 1652 19257
spec 204 51 4201
spec 19258 17 19259
mp 1484 4201 4201
intro 19261
intro 19262
mp 1525 4201 19263
intro 19264
dne 19265
mp 1484 19260 19266
subst 1520 17 51 4201 18455
mp 19255 19267 19268
intro 19269
= 341 51
imp 19271 89
all 19272
imp 19273 89
spec 2992 17 4201
mp 19274 19275 4201
mp 19254 19270 19276
intro 19277
subst 1433 51 1 19253 19278
intro 19279
gen 19280
mp 19233 19234 19281
imp 3025 1027
all 19283
all 19284
imp 19285 3072
imp 19286 89
imp 19287 89
imp 262 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 1183 1367
imp 19297 89
imp 19298 89
imp 262 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
= 5 10162
imp 19308 89
imp 19307 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
imp 19296 19314
imp 15298 996
imp 19316 89
imp 19317 89
imp 262 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
= 5 8532
imp 19327 89
imp 1279 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19326 19333
all 19334
spec 1068 17 4201
spec 19335 5 19336
spec 19315 1 19337
mp 1007 19338 4201
subst 1767 5 1058 4201 11167
= 1283 142
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
imp 1519 11121
imp 2177 19346
all 19347
imp 19348 89
imp 1248 19349
imp 19350 89
= 247 599
imp 19352 89
all 19353
imp 19354 89
= 1 599
imp 1519 19356
imp 13656 19357
all 19358
imp 19359 89
imp 19355 19360
imp 19361 89
= 2965 17
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
= 2965 69
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 19210 19372
imp 19367 19373
imp 19362 19374
imp 2381 2450
imp 2342 19376
imp 2287 19377
all 19378
spec 2271 142 4201
spec 19379 1 19380
spec 19375 127 19381
mp 19351 19382 4201
imp 19307 19210
spec 19384 1 4201
mp 1057 19385 4201
mp 1288 19383 19386
mp 19345 19387 4201
subst 19210 1058 5 19340 19388
intro 19389
mp 1059 4201 4201
intro 19391
intro 19392
mp 1061 4201 19393
intro 19394
dne 19395
mp 1059 19390 19396
intro 19397
mp 1057 4201 4201
intro 19399
intro 19400
mp 1061 4201 19401
intro 19402
dne 19403
mp 1057 19398 19404
intro 19405
mp 1062 19406 4201
mp 1392 4201 19407
intro 19408
gen 19409
mp 1064 19339 19410
intro 19411
dne 19412
intro 19413
gen 19414
intro 19415
gen 19416
mp 19231 19282 19417
intro 19418
intro 19419
gen 19420
gen 19421
mp 3001 19227 19422
intro 19423
spec 2990 1 4201
spec 2989 51 19425
mp 2223 19426 4201
spec 97 1 4201
mp 97 19427 19428
intro 19429
gen 19430
mp 2993 19424 19431
intro 19432
imp 207 136
imp 931 19434
spec 1713 5 4201
spec 19435 1 19436
mp 927 19437 4201
mp 207 19438 4201
mp 123 12987 19439
spec 1713 1 4201
spec 1712 5 19441
mp 371 19442 4201
mp 1527 19443 4201
mp 219 19440 19444
mp 119 4201 19445
intro 19446
subst 1767 5 0 4201 11167
subst 119 0 5 19448 4201
intro 19449
= 48 17
imp 19451 89
all 19452
imp 19453 89
spec 1705 5 4201
subst 503 1 0 4201 4201
mp 19454 19455 19456
mp 1415 19450 19457
subst 1653 1 5 19458 6211
mp 119 4201 19459
intro 19460
mp 207 19447 19461
intro 19462
dne 19463
mp 119 4201 19464
intro 19465
subst 2084 0 1 13339 4201
intro 19467
spec 1705 1 4201
subst 371 5 0 4201 4201
mp 1704 19469 19470
mp 206 19468 19471
mp 119 4201 19472
intro 19473
mp 1527 19466 19474
intro 19475
dne 19476
intro 19477
intro 19478
gen 19479
gen 19480
mp 2991 19433 19481
intro 19482
= 184 14007
imp 19484 89
all 19485
imp 19486 89
imp 19487 2919
all 19488
all 19489
s 2733
* 19491 5
s 19492
= 2523 19493
imp 19494 89
all 19495
imp 19496 89
* 1 19493
+ 19498 282
= 17 19499
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
imp 19497 19504
imp 19505 89
imp 19506 89
imp 19490 19507
imp 19508 89
imp 19509 89
imp 262 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 19487 1265
all 19519
all 19520
= 649 19493
imp 19522 89
all 19523
imp 19524 89
+ 19498 142
= 17 19526
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
imp 19525 19531
imp 19532 89
imp 19533 89
imp 19521 19534
imp 19535 89
imp 19536 89
imp 262 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
= 752 2735
imp 19546 89
all 19547
imp 19548 89
+ 2740 127
= 17 19550
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
imp 19549 19555
imp 19556 89
imp 19557 89
imp 2936 19558
imp 19559 89
imp 19560 89
imp 262 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
all 19567
imp 19568 89
* 3029 17
+ 19570 2965
= 5 19571
imp 19572 89
imp 2963 19573
imp 19574 89
imp 19575 89
all 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19569 19581
imp 19545 19582
imp 19518 19583
all 19584
all 19585
all 19586
imp 2982 19587
all 19588
imp 1797 1265
all 19590
all 19591
= 2523 1802
imp 19593 89
all 19594
imp 19595 89
+ 1807 282
= 17 19597
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
imp 19596 19602
imp 19603 89
imp 19604 89
imp 19592 19605
imp 19606 89
imp 19607 89
imp 262 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
imp 1797 1115
all 19617
all 19618
imp 19619 13697
imp 19620 89
imp 19621 89
imp 262 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 266 1115
all 19631
all 19632
imp 19633 968
imp 19634 89
imp 19635 89
imp 262 19636
imp 19637 89
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
= 142 1952
+ 6421 1283
= 5 19646
imp 19647 89
imp 19645 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19644 19656
imp 19630 19657
imp 19616 19658
all 19659
all 19660
all 19661
ind 2982
* 142 51
+ 17 19664
= 127 19665
+ 248 1428
= 51 19667
imp 19668 89
imp 19666 19669
imp 19670 89
imp 19671 89
all 19672
imp 19673 89
spec 19654 51 4201
+ 5 10989
= 17 19676
* 127 0
+ 55 19678
= 51 19679
imp 19680 89
imp 19677 19681
imp 19682 89
spec 19672 0 4201
= 1 19665
= 4338 1802
imp 19686 89
all 19687
imp 19688 89
+ 1807 777
= 17 19690
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 19689 19695
imp 19696 89
imp 19697 89
imp 19592 19698
imp 19699 89
imp 19700 89
imp 262 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 1797 2919
all 19710
all 19711
= 3357 1802
imp 19713 89
all 19714
imp 19715 89
+ 1807 599
= 17 19717
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 19716 19722
imp 19723 89
imp 19724 89
imp 19712 19725
imp 19726 89
imp 19727 89
imp 262 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
all 19734
imp 19735 89
imp 19712 1816
imp 19737 89
imp 19738 89
imp 262 19739
imp 19740 89
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
imp 19747 13331
imp 19736 19748
imp 1797 2315
all 19750
all 19751
imp 19752 13697
imp 19753 89
imp 19754 89
imp 262 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 19752 1816
imp 19764 89
imp 19765 89
imp 262 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 19774 119
imp 19763 19775
all 19776
imp 2780 1046
imp 19778 89
imp 19779 89
imp 262 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19788 119
imp 2791 19789
all 19790
all 19791
spec 1098 282 4201
spec 19792 51 19793
spec 19777 17 19794
spec 19749 282 19795
mp 19616 19796 4201
spec 1827 282 4201
mp 19709 19797 19798
subst 1520 17 282 19799 18455
+ 1 19664
= 599 19801
= 3326 1802
imp 19803 89
all 19804
imp 19805 89
+ 1807 606
= 17 19807
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
imp 19806 19812
imp 19813 89
imp 19814 89
imp 19619 19815
imp 19816 89
imp 19817 89
imp 262 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19592 1816
imp 19827 89
imp 19828 89
imp 262 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
imp 19837 2084
imp 19616 19838
imp 19712 13697
imp 19840 89
imp 19841 89
imp 262 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 19747 119
imp 19850 19851
all 19852
imp 2794 1082
imp 19854 89
imp 19855 89
imp 262 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
imp 2805 119
imp 19864 19865
all 19866
all 19867
spec 1098 142 4201
spec 19868 51 19869
spec 19853 5 19870
spec 19839 142 19871
mp 19630 19872 4201
spec 1827 142 4201
mp 19826 19873 19874
subst 1767 5 142 19875 11167
+ 282 19664
= 1 19877
refl 282
law 19879
subst 19356 282 2606 4201 19880
= 2685 1
+ 142 10989
= 19877 1
= 19877 1344
spec 53 127 4201
refl 19883
law 19887
subst 19885 10989 127 19886 19888
subst 19884 2606 3488 8040 19889
subst 19878 19883 3488 19890 19888
subst 19882 3488 19883 19891 8040
subst 19878 2606 282 19881 19892
subst 19802 142 5 19876 19893
subst 19685 282 17 19800 19894
mp 19677 4201 19895
* 142 0
+ 55 19897
= 51 19898
imp 266 1265
all 19900
all 19901
imp 19902 968
imp 19903 89
imp 19904 89
imp 262 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 19913 980
spec 982 142 4201
spec 19914 1 19915
mp 19644 19916 4201
subst 1653 1 51 19917 6211
+ 1584 19897
= 1 19919
+ 1584 19678
= 19919 1
+ 51 19678
+ 51 19897
= 19924 319
mul0 127
law 19926
refl 19923
law 19928
subst 19925 19678 0 19927 19929
+ 1 19897
= 19919 19931
refl 19921
law 19933
subst 19932 1584 51 5931 19934
subst 19922 19923 5123 19930 19935
subst 19922 5123 51 5127 19936
subst 19920 19921 51 19937 19934
subst 19899 51 1 19918 19938
mp 19680 19896 19939
intro 19940
mp 19683 19684 19941
intro 19942
mp 19674 19675 19943
intro 19944
intro 19945
intro 19946
intro 19947
gen 19948
gen 19949
gen 19950
mp 19662 19663 19951
imp 16775 16815
imp 19953 89
imp 19954 89
imp 262 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
all 19961
imp 19962 89
= 127 19088
imp 19964 89
imp 19963 19965
imp 19966 89
imp 19967 89
all 19968
= 184 14140
imp 19970 89
all 19971
imp 19972 89
imp 19973 2315
all 19974
all 19975
s 13972
* 19977 5
s 19978
= 752 19979
imp 19980 89
all 19981
imp 19982 89
* 1 19979
+ 19984 127
= 17 19985
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
imp 19983 19990
imp 19991 89
imp 19992 89
imp 19976 19993
imp 19994 89
imp 19995 89
imp 262 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
imp 16869 16909
imp 20005 89
imp 20006 89
imp 262 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
* 1 777
= 5 20016
imp 20017 89
imp 20015 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 20004 20023
imp 880 2777
all 20025
all 20026
imp 20027 996
imp 20028 89
imp 20029 89
imp 262 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
* 1 810
= 5 20039
imp 20040 89
imp 3179 20041
imp 20042 89
imp 20043 89
all 20044
imp 20045 89
imp 20038 20046
all 20047
spec 1068 599 4201
spec 20048 386 20049
spec 20024 17 20050
mp 19518 20051 4201
* 2733 127
+ 20053 2337
= 5 20054
imp 20055 89
imp 18569 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 16920 19965
imp 20065 89
imp 20066 89
all 20067
imp 19973 2919
all 20069
all 20070
= 2523 19979
imp 20072 89
all 20073
imp 20074 89
+ 19984 282
= 17 20076
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
imp 20075 20081
imp 20082 89
imp 20083 89
imp 20071 20084
imp 20085 89
imp 20086 89
imp 262 20087
imp 20088 89
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
all 20093
imp 20094 89
= 184 14302
imp 20096 89
all 20097
imp 20098 89
imp 20099 2315
all 20100
all 20101
s 14007
* 20103 5
s 20104
= 752 20105
imp 20106 89
all 20107
imp 20108 89
* 1 20105
+ 20110 127
= 17 20111
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
imp 20109 20116
imp 20117 89
imp 20118 89
imp 20102 20119
imp 20120 89
imp 20121 89
imp 262 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
= 752 14142
imp 20131 89
all 20132
imp 20133 89
+ 14147 127
= 17 20135
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 20134 20140
imp 20141 89
imp 20142 89
imp 18677 20143
imp 20144 89
imp 20145 89
imp 262 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
imp 20154 20018
imp 20155 89
imp 20156 89
all 20157
imp 20158 89
imp 20130 20159
spec 20048 648 20049
spec 20160 17 20161
mp 20095 20162 4201
= 599 9816
* 13972 142
+ 20165 3086
= 5 20166
imp 20167 89
imp 20164 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
= 127 20016
imp 20177 89
imp 18712 20178
imp 20179 89
imp 20180 89
all 20181
= 2523 14009
imp 20183 89
all 20184
imp 20185 89
+ 14014 282
= 17 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 20186 20192
imp 20193 89
imp 20194 89
imp 16896 20195
imp 20196 89
imp 20197 89
imp 262 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 4504 7339
imp 20207 89
imp 20208 89
imp 262 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 20041
imp 20218 89
imp 20219 89
all 20220
imp 20221 89
imp 20154 20222
imp 880 3165
all 20224
all 20225
imp 20226 996
imp 20227 89
imp 20228 89
imp 262 20229
imp 20230 89
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
all 20235
imp 20236 89
imp 1011 3235
all 20238
all 20239
imp 20240 1046
imp 20241 89
imp 20242 89
imp 262 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
* 1 1249
= 5 20252
imp 20253 89
imp 20251 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 20237 20259
all 20260
spec 1068 606 4201
spec 20261 282 20262
spec 20223 17 20263
mp 20206 20264 4201
+ 599 5550
= 606 20266
* 14007 282
+ 20268 3191
= 5 20269
imp 20270 89
imp 20267 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 14298 3235
all 20280
all 20281
= 3357 14304
imp 20283 89
all 20284
imp 20285 89
+ 14309 599
= 17 20287
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 20286 20292
imp 20293 89
imp 20294 89
imp 20282 20295
imp 20296 89
imp 20297 89
imp 262 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
imp 14298 3165
all 20307
all 20308
imp 20309 14318
imp 20310 89
imp 20311 89
imp 262 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
+ 142 18770
= 282 20321
* 4339 17
+ 20323 3259
= 5 20324
imp 20325 89
imp 20322 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 20331 89
all 20332
imp 20333 89
imp 20217 20334
imp 20320 20335
imp 20306 20336
= 184 7607
imp 20338 89
all 20339
imp 20340 89
imp 20341 4767
all 20342
all 20343
s 4638
* 20345 5
s 20346
= 3326 20347
imp 20348 89
all 20349
imp 20350 89
* 1 20347
+ 20352 606
= 17 20353
imp 20354 89
all 20355
imp 20356 89
imp 20357 89
imp 20351 20358
imp 20359 89
imp 20360 89
imp 20344 20361
imp 20362 89
imp 20363 89
imp 262 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
imp 20341 3235
all 20373
all 20374
= 649 20347
imp 20376 89
all 20377
imp 20378 89
+ 20352 142
= 17 20380
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
imp 20379 20385
imp 20386 89
imp 20387 89
imp 20375 20388
imp 20389 89
imp 20390 89
imp 262 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 4637 7386
imp 20400 89
imp 20401 89
imp 262 20402
imp 20403 89
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
all 20408
imp 20409 89
* 2811 5
+ 127 20411
= 599 20412
* 4506 17
+ 20414 16923
= 5 20415
imp 20416 89
imp 20413 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 20410 20425
imp 20399 20426
imp 20372 20427
all 20428
= 184 15254
imp 20430 89
all 20431
imp 20432 89
imp 20433 4865
all 20434
all 20435
s 7469
* 20437 5
s 20438
= 2523 20439
imp 20440 89
all 20441
imp 20442 89
* 1 20439
+ 20444 282
= 17 20445
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
imp 20443 20450
imp 20451 89
imp 20452 89
imp 20436 20453
imp 20454 89
imp 20455 89
imp 262 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20433 4767
all 20465
all 20466
= 649 20439
imp 20468 89
all 20469
imp 20470 89
+ 20444 142
= 17 20472
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
imp 20471 20477
imp 20478 89
imp 20479 89
imp 20467 20480
imp 20481 89
imp 20482 89
imp 262 20483
imp 20484 89
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 10496 7485
imp 20492 89
imp 20493 89
imp 262 20494
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
all 20500
imp 20501 89
* 2299 5
+ 127 20503
= 142 20504
* 4638 17
+ 20506 17002
= 5 20507
imp 20508 89
imp 20505 20509
imp 20510 89
imp 20511 89
all 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
imp 20502 20517
imp 20491 20518
imp 20464 20519
all 20520
all 20521
spec 20522 17 4201
spec 20429 5 20523
spec 20337 1 20524
mp 18674 20525 4201
mp 18701 20526 4201
mp 18712 20527 4201
+ 606 18770
= 777 20529
* 14140 599
+ 20531 3259
= 5 20532
imp 20533 89
imp 20530 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
+ 777 20411
= 810 20543
* 14302 606
+ 20545 16923
= 5 20546
imp 20547 89
imp 20544 20548
imp 20549 89
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
* 2299 17
+ 20557 142
* 1249 20558
+ 606 20559
= 777 20560
= 20558 20532
imp 20562 89
imp 20561 20563
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
+ 20411 127
spec 20554 20569 4201
* 810 20569
+ 599 20571
= 606 20572
+ 16923 18714
* 810 20574
+ 20268 20575
= 20569 20576
imp 20577 89
imp 20573 20578
imp 20579 89
spec 20566 20574 4201
= 1 20560
* 142 2811
subst 3120 606 20583 4201 10837
* 282 2299
+ 1 20559
= 20585 20586
* 127 1249
refl 599
law 20589
subst 2281 599 20588 4201 20590
* 1 2299
+ 20583 20559
= 20592 20593
subst 11121 142 9724 4201 15173
* 1249 17
+ 142 20596
* 20597 1
+ 1379 142
* 1249 20599
+ 20583 20600
= 20598 20601
subst 6372 2811 3423 4201 6374
* 20597 2820
= 20604 1
* 810 810
* 5 20606
* 5 15709
* 127 810
+ 20609 20588
+ 20608 20610
+ 20607 20611
* 3423 5
+ 20613 127
* 810 20614
+ 20588 20615
* 2820 17
+ 20617 142
* 1249 20618
+ 20583 20619
= 1 20620
= 20620 1
+ 20608 20609
+ 20607 20623
+ 20588 20624
* 1249 1249
* 17 20626
* 17 15771
* 142 1249
+ 20628 20629
+ 20627 20630
+ 20583 20631
= 20632 1
+ 20588 20623
+ 20607 20634
+ 20583 20630
+ 20627 20636
+ 20627 1
= 20637 20638
= 20636 1
+ 20588 20609
+ 20608 20641
+ 20583 20629
+ 20628 20643
+ 20628 1
= 20644 20645
+ 20583 1
+ 1 20583
= 20647 20648
spec 15 20588 4201
spec 20649 20609 20650
refl 20642
law 20652
subst 20646 20641 20610 20651 20653
+ 20583 20645
+ 20628 20647
= 20655 20656
+ 20585 8
+ 20585 1
+ 5 20659
= 20658 20660
all 20661
spec 34 20588 4201
spec 20662 20608 20663
spec 20657 20609 20664
subst 20640 20642 20611 20654 20665
refl 20635
law 20667
subst 20639 20634 20611 20666 20668
+ 20583 20638
+ 20627 20647
= 20670 20671
spec 20662 20607 20663
spec 20672 20623 20673
subst 20633 20635 20612 20669 20674
= 20620 20647
= 20619 1
+ 1250 127
+ 1100 20678
* 810 20679
* 17 1249
* 17 2811
+ 20682 142
+ 20681 20683
* 1249 20684
= 20685 1
* 810 1100
* 810 20678
+ 20687 20688
* 1249 20681
* 1249 20683
+ 20690 20691
= 20692 1
+ 20607 20688
+ 20627 20691
= 20695 20638
= 20691 1
* 810 1250
* 810 127
+ 20698 20699
* 1249 20682
+ 20701 15927
= 20702 1
+ 20608 20699
+ 20628 15927
= 20705 20645
= 3259 20252
spec 66 810 4201
spec 20707 127 20708
refl 20704
law 20710
subst 20706 20699 20609 20709 20711
+ 1 15927
= 20702 20713
= 20701 1
* 1100 1249
* 20681 1
* 17 3259
= 20717 20718
spec 10037 810 10038
spec 20719 1249 20720
* 5550 1249
* 20596 2811
* 1 2811
= 20723 20724
spec 20707 5 20708
refl 20722
law 20727
subst 20725 5550 1100 20726 20728
= 1 20723
* 20596 1
* 1249 70
= 20731 20732
* 20411 1
* 2811 59
= 20734 20735
all 20736
spec 86 810 4201
spec 20737 5 20738
spec 20733 1249 20739
subst 20730 20722 20698 20740 20728
subst 20715 20722 20716 20729 20741
subst 20715 20716 20608 20721 20742
refl 20700
law 20744
subst 20714 20698 20608 20743 20745
subst 20703 20704 20623 20712 20746
+ 20682 1
* 1249 20748
+ 20701 3259
= 20749 20750
* 2811 8
+ 20411 16923
= 20752 20753
all 20754
spec 74 810 4201
spec 20755 1250 20756
spec 20751 127 20757
subst 20697 20700 20623 20747 20758
refl 20694
law 20760
subst 20696 20688 20623 20759 20761
+ 1 20691
= 20692 20763
= 20690 1
* 1100 810
spec 20719 810 20720
* 5550 810
* 20596 1249
= 20769 20252
refl 20768
law 20771
subst 20770 5550 1100 20726 20772
= 1 20769
spec 20733 810 20739
subst 20774 20768 20687 20775 20772
subst 20765 20768 20766 20773 20776
subst 20765 20766 20607 20767 20777
refl 20689
law 20779
subst 20764 20687 20607 20778 20780
subst 20693 20694 20624 20762 20781
+ 20681 1
* 1249 20783
+ 20690 3259
= 20784 20785
spec 20755 1100 20756
spec 20786 20678 20787
subst 20686 20689 20624 20782 20788
= 20619 3259
= 20618 1
+ 1100 1250
+ 20792 127
+ 20681 20682
+ 20794 1
+ 20681 20748
= 20795 20796
* 127 2811
+ 20798 5
+ 20799 1
+ 20798 8
= 20800 20801
all 20802
spec 23 1100 4201
spec 20803 1250 20804
spec 20797 127 20805
= 20618 8553
= 20617 1
* 15093 5
* 15185 17
= 20810 1
+ 5550 18770
* 2811 17
+ 20596 20813
= 20814 1
+ 1100 18770
+ 20681 20813
= 20817 20783
= 16923 20724
spec 66 1249 4201
spec 20819 5 20820
refl 20816
law 20822
subst 20818 18770 1250 20821 20823
+ 1 20813
= 20814 20825
refl 20812
law 20827
subst 20826 5550 1100 20726 20828
subst 20815 20816 20792 20824 20829
* 15185 1
+ 3259 16923
= 20831 20832
* 15091 1
+ 16923 59
= 20834 20835
all 20836
spec 80 810 4201
spec 20837 1249 20838
spec 20833 5 20839
subst 20811 20812 20792 20830 20840
= 20617 1379
refl 20613
law 20843
subst 20842 3423 15093 16503 20844
subst 20808 20809 20792 20841 20845
refl 20614
law 20847
subst 20807 20613 20792 20846 20848
subst 20791 20793 20679 20806 20849
refl 20615
law 20851
subst 20790 20614 20679 20850 20852
subst 20677 20680 20624 20789 20853
refl 20616
law 20855
subst 20676 20615 20624 20854 20856
subst 20622 20625 20612 20675 20857
subst 20621 20616 20612 20858 20856
+ 1100 127
* 20860 15093
+ 20681 142
* 20862 15185
= 20863 1
+ 20607 20608
+ 20865 20610
+ 20627 20628
+ 20867 1
+ 20627 20645
= 20868 20869
* 2811 2811
* 127 20871
+ 20872 5
+ 20873 1
+ 20872 8
= 20874 20875
all 20876
spec 23 20607 4201
spec 20877 20608 20878
spec 20870 20610 20879
* 1100 15093
* 127 15093
+ 20881 20882
* 20681 15185
* 142 15185
+ 20884 20885
= 20886 1
+ 20865 20882
+ 20867 20885
= 20889 20868
* 142 3212
+ 20629 1428
= 20891 20892
* 282 8
+ 1942 1283
= 20894 20895
all 20896
spec 74 127 4201
spec 20897 810 20898
spec 20893 1249 20899
refl 20888
law 20901
subst 20890 20882 20610 20900 20902
+ 1 20885
= 20886 20904
= 20884 1
+ 20766 20716
* 20681 1249
* 20681 2811
+ 20908 20909
= 20910 1
+ 20607 20716
+ 20627 20909
= 20913 20638
refl 20912
law 20915
subst 20914 20716 20608 20721 20916
+ 1 20909
= 20910 20918
refl 20907
law 20920
subst 20919 20766 20607 20767 20921
subst 20911 20912 20865 20917 20922
* 20681 3212
+ 20908 20717
= 20924 20925
* 20798 8
* 20798 5
* 20798 1
+ 20928 20929
= 20927 20930
all 20931
spec 74 1100 4201
spec 20932 810 20933
spec 20926 1249 20934
subst 20906 20907 20865 20923 20935
refl 20883
law 20937
subst 20905 20881 20865 20936 20938
subst 20887 20888 20866 20903 20939
* 20862 1
+ 20717 1428
= 20941 20942
* 20799 1
+ 20929 59
= 20944 20945
all 20946
spec 80 1100 4201
spec 20947 127 20948
spec 20943 15093 20949
subst 20864 20883 20866 20940 20950
subst 20864 20866 20612 20880 20951
* 20860 3423
* 20862 2820
= 20954 20941
refl 20953
law 20956
subst 20955 3423 15093 16503 20957
* 1 2820
= 20604 20959
= 20597 1
+ 127 1100
spec 8554 1100 8555
= 20597 143
refl 9724
law 20965
subst 20964 5550 1100 20726 20966
subst 20961 20962 20860 20963 20967
* 9724 3423
refl 20969
law 20970
subst 20960 9724 20860 20968 20971
subst 20605 20953 20861 20958 20972
subst 20605 20861 20612 20952 20973
subst 20605 20612 20616 20859 20974
subst 20602 3423 2811 20603 20975
subst 20594 9724 142 20595 20976
subst 20587 20588 599 20591 20977
subst 20582 20583 606 20584 20978
mp 20573 4201 20979
+ 17002 142
* 4339 127
+ 20503 20982
* 1249 20983
+ 20531 20984
= 20981 20985
subst 1767 5 18715 4201 11167
+ 20982 18770
* 2299 20988
+ 20989 142
* 14140 1
+ 20991 20984
= 20990 20992
= 4338 20347
imp 20994 89
all 20995
imp 20996 89
+ 20352 777
= 17 20998
imp 20999 89
all 21000
imp 21001 89
imp 21002 89
imp 20997 21003
imp 21004 89
imp 21005 89
imp 20375 21006
imp 21007 89
imp 21008 89
imp 262 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
= 3357 20347
imp 21018 89
all 21019
imp 21020 89
+ 20352 599
= 17 21022
imp 21023 89
all 21024
imp 21025 89
imp 21026 89
imp 21021 21027
imp 21028 89
imp 21029 89
imp 20375 21030
imp 21031 89
imp 21032 89
imp 262 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
all 21039
imp 21040 89
= 3326 20439
imp 21042 89
all 21043
imp 21044 89
+ 20444 606
= 17 21046
imp 21047 89
all 21048
imp 21049 89
imp 21050 89
imp 21045 21051
imp 21052 89
imp 21053 89
imp 20467 21054
imp 21055 89
imp 21056 89
imp 262 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
all 21063
imp 21064 89
= 752 20439
imp 21066 89
all 21067
imp 21068 89
+ 20444 127
= 17 21070
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
imp 21069 21075
imp 21076 89
imp 21077 89
imp 20467 21078
imp 21079 89
imp 21080 89
imp 262 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
all 21087
imp 21088 89
imp 21089 12322
imp 21065 21090
= 184 15299
imp 21092 89
all 21093
imp 21094 89
imp 21095 4865
all 21096
all 21097
s 7607
* 21099 5
s 21100
= 649 21101
imp 21102 89
all 21103
imp 21104 89
* 1 21101
+ 21106 142
= 17 21107
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
imp 21105 21112
imp 21113 89
imp 21114 89
imp 21098 21115
imp 21116 89
imp 21117 89
imp 262 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
= 752 21101
imp 21127 89
all 21128
imp 21129 89
+ 21106 127
= 17 21131
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 21130 21136
imp 21137 89
imp 21138 89
imp 21098 21139
imp 21140 89
imp 21141 89
imp 262 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 21150 119
imp 21126 21151
all 21152
imp 13953 1046
imp 21154 89
imp 21155 89
imp 262 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 21164 119
imp 13964 21165
all 21166
all 21167
spec 1098 1249 4201
spec 21168 2725 21169
spec 21153 127 21170
spec 21091 282 21171
mp 21041 21172 4201
mp 21017 21173 4201
refl 127
law 21175
subst 8981 127 282 21174 21176
subst 19356 282 127 21177 19880
+ 20989 1
= 21179 20992
subst 12322 282 20681 4201 21174
subst 8981 127 20681 21181 21176
* 1 20988
+ 21183 20798
* 14140 20798
+ 64 20982
* 1249 21186
+ 21185 21187
= 21184 21188
* 2820 20988
+ 21190 20798
= 21191 1
* 1 20606
* 1 15709
* 17 15779
* 777 1249
* 17 21196
* 17 810
+ 20681 20681
+ 21198 21199
+ 21197 21200
+ 21195 21201
+ 21194 21202
+ 21193 21203
* 14007 20681
* 3423 1
+ 21206 18714
* 810 21207
+ 21205 21208
* 2820 5
+ 21210 20982
* 1249 21211
+ 21185 21212
= 1 21213
= 21213 1
+ 21197 21199
+ 21195 21198
+ 21194 21217
+ 21193 21218
+ 21216 21219
* 810 2811
* 127 21221
+ 20798 20798
+ 21222 21223
* 5 20626
* 5 15771
* 127 15709
+ 21227 20588
+ 21226 21228
+ 21225 21229
+ 21224 21230
= 21231 1
+ 21195 21200
+ 21194 21233
+ 21193 21234
+ 21197 21235
+ 20588 21223
+ 21227 21237
+ 21226 21238
+ 21225 21239
+ 21222 21240
= 21241 1
+ 21197 21234
+ 21193 21243
+ 21222 21239
+ 21225 21245
+ 21225 1
= 21246 21247
= 21245 1
+ 21197 21233
+ 21194 21250
+ 21222 21238
+ 21226 21252
+ 21226 1
= 21253 21254
+ 21227 1
+ 21222 21256
+ 21222 1
+ 21227 21258
= 21257 21259
* 1249 2299
* 142 21261
+ 21262 8
+ 21262 1
+ 5 21264
= 21263 21265
all 21266
spec 34 21197 4201
spec 21267 21195 21268
spec 21260 21200 21269
refl 21251
law 21271
subst 21255 21250 21202 21270 21272
+ 21222 21254
+ 21226 21258
= 21274 21275
spec 21267 21194 21268
spec 21276 21233 21277
subst 21249 21251 21203 21273 21278
refl 21244
law 21280
subst 21248 21243 21203 21279 21281
+ 21222 21247
+ 21225 21258
= 21283 21284
spec 21267 21193 21268
spec 21285 21234 21286
subst 21242 21244 21204 21282 21287
+ 21199 21219
+ 21197 21289
+ 21223 21230
+ 21222 21291
= 21292 21258
= 21291 1
+ 21198 20681
+ 21195 21295
+ 21194 21296
+ 21193 21297
+ 20681 21298
+ 20588 20798
+ 21227 21300
+ 21226 21301
+ 21225 21302
+ 20798 21303
= 21304 1
+ 20681 21297
+ 21193 21306
+ 20798 21302
+ 21225 21308
= 21309 21247
= 21308 1
+ 20681 21296
+ 21194 21312
+ 20798 21301
+ 21226 21314
= 21315 21254
= 21314 1
+ 20681 21295
+ 21195 21318
+ 20798 21300
+ 21227 21320
= 21321 21256
+ 20588 1
+ 20798 21323
+ 20798 1
+ 20588 21325
= 21324 21326
* 142 2299
+ 21328 8
+ 21328 1
+ 5 21330
= 21329 21331
all 21332
spec 34 20681 4201
spec 21333 21198 21334
spec 21327 20681 21335
refl 21319
law 21337
subst 21322 21318 21200 21336 21338
+ 20798 21256
+ 21227 21325
= 21340 21341
spec 21333 21195 21334
spec 21342 21295 21343
subst 21317 21319 21233 21339 21344
refl 21313
law 21346
subst 21316 21312 21233 21345 21347
+ 20798 21254
+ 21226 21325
= 21349 21350
spec 21333 21194 21334
spec 21351 21296 21352
subst 21311 21313 21234 21348 21353
refl 21307
law 21355
subst 21310 21306 21234 21354 21356
+ 20798 21247
+ 21225 21325
= 21358 21359
spec 21333 21193 21334
spec 21360 21297 21361
subst 21305 21307 21235 21357 21362
+ 20681 21219
+ 20681 21364
+ 20798 21230
+ 20798 21366
= 21367 21325
= 21366 1
+ 20681 21218
+ 21193 21370
+ 20798 21229
+ 21225 21372
= 21373 21247
= 21372 1
+ 20681 21217
+ 21194 21376
+ 20798 21228
+ 21226 21378
= 21379 21254
= 21378 1
+ 20681 21198
+ 21195 21382
+ 20798 20588
+ 21227 21384
= 21385 21256
+ 1 20798
= 21325 21387
spec 15 20681 4201
spec 21388 21198 21389
refl 21383
law 21391
subst 21386 21382 21295 21390 21392
spec 21342 21198 21343
subst 21381 21383 21296 21393 21394
refl 21377
law 21396
subst 21380 21376 21296 21395 21397
spec 21351 21217 21352
subst 21375 21377 21297 21398 21399
refl 21371
law 21401
subst 21374 21370 21297 21400 21402
spec 21360 21218 21361
subst 21369 21371 21298 21403 21404
refl 21365
law 21406
subst 21368 21364 21298 21405 21407
+ 21223 1
+ 20798 21325
= 21409 21410
+ 21328 5
+ 21412 1
= 21413 21329
all 21414
spec 23 20681 4201
spec 21415 20681 21416
spec 21411 21219 21417
subst 21294 21365 21299 21408 21418
subst 21294 21299 21235 21363 21419
refl 21290
law 21421
subst 21293 21289 21235 21420 21422
+ 21224 1
+ 21222 21409
= 21424 21425
+ 21262 5
+ 21427 1
= 21428 21263
all 21429
spec 23 21197 4201
spec 21430 21199 21431
spec 21426 21219 21432
subst 21232 21290 21236 21423 21433
subst 21232 21236 21204 21288 21434
+ 21216 21208
+ 21224 21212
= 21437 21424
= 21212 1
* 17 777
+ 17 21440
+ 20252 21441
+ 20039 21442
* 810 21443
+ 127 20609
+ 2904 21445
+ 1250 21446
* 1249 21447
= 21448 1
* 810 20039
* 810 21442
+ 21450 21451
* 1249 1250
* 1249 21446
+ 21453 21454
= 21455 1
+ 21193 21451
+ 21225 21454
= 21458 21247
= 21454 1
* 810 20252
* 810 21441
+ 21461 21462
* 1249 2904
* 1249 21445
+ 21464 21465
= 21466 1
+ 21194 21462
+ 21226 21465
= 21469 21254
= 21465 1
+ 21198 21195
+ 1 20588
= 21323 21473
spec 15 21198 4201
spec 21474 21195 21475
* 810 17
* 810 21440
+ 21477 21478
* 1249 127
* 1249 20609
+ 21480 21481
= 21482 1
+ 21198 21478
+ 20588 21481
= 21485 21323
= 21481 1
* 810 777
* 17 21488
* 1249 810
* 127 21490
= 21491 341
spec 20707 777 20708
refl 21489
law 21494
subst 21492 21488 15779 21493 21495
* 21198 777
* 20588 1
* 127 3259
= 21498 21499
spec 9993 810 9994
spec 21500 777 21501
* 21477 777
* 21480 810
= 21504 20039
spec 20707 17 20708
refl 21503
law 21507
subst 21505 21477 21198 21506 21508
= 1 21504
* 21480 1
* 1249 341
= 21511 21512
spec 20737 17 20738
spec 21513 777 21514
subst 21510 21503 21478 21515 21508
subst 21487 21503 21497 21509 21516
subst 21487 21497 21489 21502 21517
subst 21487 21489 21195 21496 21518
refl 21484
law 21520
subst 21486 21478 21195 21519 21521
+ 1 21481
= 21482 21523
refl 21479
law 21525
subst 21524 21477 21198 21506 21526
subst 21483 21484 21472 21522 21527
* 1249 128
+ 21480 3259
= 21529 21530
spec 20755 17 20756
spec 21531 21440 21532
subst 21471 21479 21472 21528 21533
subst 21471 21472 21217 21476 21534
refl 21468
law 21536
subst 21470 21462 21217 21535 21537
+ 1 21465
= 21466 21539
= 21464 1
* 20039 1249
* 1250 1
* 5 3259
= 21543 21544
spec 85 810 9931
spec 21545 1249 21546
* 3191 1249
* 18770 2811
= 21549 20724
spec 20707 1 20708
refl 21548
law 21552
subst 21550 3191 20039 21551 21553
= 1 21549
* 18770 1
* 1249 59
= 21556 21557
spec 20737 1 20738
spec 21558 1249 21559
subst 21555 21548 21461 21560 21553
subst 21541 21548 21542 21554 21561
subst 21541 21542 21194 21547 21562
refl 21463
law 21564
subst 21540 21461 21194 21563 21565
subst 21467 21468 21218 21538 21566
+ 2904 1
* 1249 21568
+ 21464 3259
= 21569 21570
spec 20755 20252 20756
spec 21571 21441 21572
subst 21460 21463 21218 21567 21573
refl 21457
law 21575
subst 21459 21451 21218 21574 21576
+ 1 21454
= 21455 21578
= 21453 1
* 20039 810
spec 21545 810 21546
* 3191 810
* 18770 1249
= 21584 20252
refl 21583
law 21586
subst 21585 3191 20039 21551 21587
= 1 21584
spec 21558 810 21559
subst 21589 21583 21450 21590 21587
subst 21580 21583 21581 21588 21591
subst 21580 21581 21193 21582 21592
refl 21452
law 21594
subst 21579 21450 21193 21593 21595
subst 21456 21457 21219 21577 21596
+ 1250 1
* 1249 21598
+ 21453 3259
= 21599 21600
spec 20755 20039 20756
spec 21601 21442 21602
subst 21449 21452 21219 21597 21603
= 21212 3259
= 21211 1
+ 20039 20252
+ 21607 21441
+ 1250 2904
+ 21609 1
+ 1250 21568
= 21610 21611
+ 20682 5
+ 21613 1
+ 20682 8
= 21614 21615
all 21616
spec 23 20039 4201
spec 21617 20252 21618
spec 21612 21441 21619
+ 21607 18714
+ 21609 20982
= 21622 21610
= 20982 1
* 4487 17
* 4620 127
= 21626 1
+ 6421 18981
+ 19031 20699
= 21629 1
+ 17 18981
+ 127 20699
= 21632 128
= 3191 20039
spec 66 777 4201
spec 21634 17 21635
refl 21631
law 21637
subst 21633 18981 21440 21636 21638
+ 1 20699
= 21629 21640
refl 21628
law 21642
subst 21641 6421 17 19042 21643
subst 21630 21631 21441 21639 21644
* 4620 1
+ 55 3191
= 21646 21647
spec 5967 777 5968
spec 21648 17 21649
subst 21627 21628 21441 21645 21650
= 20982 1058
refl 18714
law 21653
subst 21652 2725 4487 5612 21654
subst 21624 21625 21441 21651 21655
refl 21621
law 21657
subst 21623 18714 21441 21656 21658
+ 1 20982
= 21211 21660
= 21210 1
* 15093 1
* 15185 5
= 21664 1
+ 3191 3259
+ 18770 20411
= 21667 1
+ 20039 3259
+ 1250 20411
= 21670 21598
spec 20819 1 20820
refl 21669
law 21673
subst 21671 3259 20252 21672 21674
+ 1 20411
= 21667 21676
refl 21666
law 21678
subst 21677 3191 20039 21551 21679
subst 21668 21669 21607 21675 21680
spec 20833 1 20839
subst 21665 21666 21607 21681 21682
= 21210 64
refl 21206
law 21685
subst 21684 3423 15093 16503 21686
subst 21662 21663 21607 21683 21687
refl 21207
law 21689
subst 21661 21206 21607 21688 21690
subst 21606 21621 21608 21659 21691
subst 21606 21608 21443 21620 21692
refl 21208
law 21694
subst 21605 21207 21443 21693 21695
subst 21439 21444 21219 21604 21696
refl 21436
law 21698
subst 21438 21208 21219 21697 21699
+ 1 21212
= 21213 21701
= 21185 1
+ 51 4487
* 21704 20681
+ 51 4620
* 21706 20798
= 21707 1
+ 21197 20681
+ 20681 21709
+ 20798 21258
+ 21222 21325
= 21711 21712
spec 21333 21197 21334
spec 21713 20681 21714
* 51 20681
* 4487 20681
+ 21716 21717
* 51 20798
* 4620 20798
+ 21719 21720
= 21721 1
+ 20681 21717
+ 20798 21720
= 21724 21325
= 21720 1
+ 20681 21197
spec 21388 21197 21389
* 777 20681
+ 21716 21729
* 810 20798
+ 21719 21731
= 21732 1
+ 20681 21729
+ 20798 21731
= 21735 21325
= 21731 1
* 21440 1249
* 20609 1
* 127 3191
= 21739 21740
spec 9993 777 9994
spec 21741 1249 21742
* 18981 1249
* 20699 2811
= 21745 20724
refl 21744
law 21747
subst 21746 18981 21440 21636 21748
= 1 21745
* 20699 1
* 810 341
= 21751 21752
all 21558
spec 86 777 4201
spec 21754 17 21755
spec 21753 1249 21756
subst 21750 21744 21729 21757 21748
subst 21737 21744 21738 21749 21758
subst 21737 21738 21197 21743 21759
refl 21734
law 21761
subst 21736 21729 21197 21760 21762
+ 1 21731
= 21732 21764
spec 56 20681 4201
refl 21730
law 21767
subst 21765 21716 20681 21766 21768
subst 21733 21734 21727 21763 21769
spec 21648 20681 21649
subst 21726 21730 21727 21770 21771
subst 21726 21727 21709 21728 21772
refl 21723
law 21774
subst 21725 21717 21709 21773 21775
+ 1 21720
= 21721 21777
refl 21718
law 21779
subst 21778 21716 20681 21766 21780
subst 21722 21723 21710 21776 21781
* 21706 1
+ 55 21646
= 21783 21784
spec 5967 4487 5968
spec 21785 20681 21786
subst 21708 21718 21710 21782 21787
subst 21708 21710 21216 21715 21788
* 1 20798
= 21185 21790
= 14140 1
+ 4487 51
+ 4620 51
= 21794 1
+ 51 3918
+ 51 4277
= 21797 319
refl 21796
law 21799
subst 21798 3918 4487 5593 21800
+ 4620 1
+ 51 3142
= 21802 21803
spec 5085 777 5086
spec 21804 51 21805
subst 21795 21796 21704 21801 21806
s 4487
= 1 21794
+ 4487 0
s 21810
+ 4620 0
s 21812
= 21813 208
add0 4487
law 21815
refl 21811
law 21817
subst 21814 21810 4487 21816 21818
addS 4487 0
law 21820
subst 21795 21811 21808 21819 21821
refl 21793
law 21823
subst 21809 21793 21808 21822 21824
= 14140 208
refl 14007
law 21827
subst 21826 2725 4487 5612 21828
subst 21792 21808 21793 21825 21829
subst 21792 21793 21704 21807 21830
refl 21205
law 21832
subst 21791 14007 21704 21831 21833
subst 21703 21705 21216 21789 21834
refl 21209
law 21836
subst 21702 21205 21216 21835 21837
subst 21215 21436 21220 21700 21838
subst 21215 21220 21204 21435 21839
subst 21214 21209 21204 21840 21837
+ 21197 21295
+ 21195 21842
+ 21194 21843
+ 21193 21844
+ 21845 20681
+ 21222 21300
+ 21227 21847
+ 21226 21848
+ 21225 21849
+ 21850 20798
= 21851 1
+ 21844 20681
+ 21193 21853
+ 21849 20798
+ 21225 21855
= 21856 21247
= 21855 1
+ 21843 20681
+ 21194 21859
+ 21848 20798
+ 21226 21861
= 21862 21254
= 21861 1
+ 21842 20681
+ 21195 21865
+ 21847 20798
+ 21227 21867
= 21868 21256
= 21867 1
+ 21295 20681
+ 21197 21871
+ 21300 20798
+ 21222 21873
= 21874 21258
+ 21300 1
= 21876 21326
+ 20583 5
+ 21878 1
+ 20583 8
= 21879 21880
all 21881
spec 23 21198 4201
spec 21882 20681 21883
spec 21877 20681 21884
refl 21872
law 21886
subst 21875 21871 21200 21885 21887
+ 21847 1
+ 21222 21876
= 21889 21890
spec 21430 21295 21431
spec 21891 20681 21892
subst 21870 21872 21201 21888 21893
refl 21866
law 21895
subst 21869 21865 21201 21894 21896
+ 21848 1
+ 21227 21889
= 21898 21899
* 142 15771
+ 21901 5
+ 21902 1
+ 21901 8
= 21903 21904
all 21905
spec 23 21195 4201
spec 21906 21842 21907
spec 21900 20681 21908
subst 21864 21866 21202 21897 21909
refl 21860
law 21911
subst 21863 21859 21202 21910 21912
+ 21849 1
+ 21226 21898
= 21914 21915
* 2811 2299
* 17 21917
+ 21918 5
+ 21919 1
+ 21918 8
= 21920 21921
all 21922
spec 23 21194 4201
spec 21923 21843 21924
spec 21916 20681 21925
subst 21858 21860 21203 21913 21926
refl 21854
law 21928
subst 21857 21853 21203 21927 21929
+ 21850 1
+ 21225 21914
= 21931 21932
* 17 20871
+ 21934 5
+ 21935 1
+ 21934 8
= 21936 21937
all 21938
spec 23 21193 4201
spec 21939 21844 21940
spec 21933 20681 21941
subst 21852 21854 21204 21930 21942
= 21191 21387
* 3423 18715
= 21190 1
+ 20039 21441
* 15093 21947
+ 1250 21445
* 15185 21949
= 21950 1
+ 21193 21217
+ 21194 21709
+ 21952 21953
+ 21225 21228
+ 21222 20798
+ 21226 21956
+ 21955 21957
= 21958 1
+ 21217 21953
+ 21193 21960
+ 21228 21957
+ 21225 21962
= 21963 21247
= 21962 1
+ 21194 21842
+ 21195 21966
+ 21227 21254
+ 21226 21256
= 21968 21969
+ 21901 1
+ 5 21971
= 21904 21972
all 21973
spec 34 21195 4201
spec 21974 21194 21975
spec 21970 21842 21976
+ 21198 21953
+ 21195 21978
+ 20588 21957
+ 21227 21980
= 21981 21256
= 21980 1
+ 21198 21709
+ 21194 21984
+ 20588 21956
+ 21226 21986
= 21987 21254
+ 20588 21258
+ 21222 21323
= 21989 21990
+ 5 20647
= 21880 21992
all 21993
spec 34 21198 4201
spec 21994 21197 21995
spec 21991 20681 21996
refl 21985
law 21998
subst 21988 21984 21842 21997 21999
+ 20588 21254
+ 21226 21323
= 22001 22002
spec 21994 21194 21995
spec 22003 21709 22004
subst 21983 21985 21966 22000 22005
refl 21979
law 22007
subst 21982 21978 21966 22006 22008
+ 21228 1
+ 21227 21323
= 22010 22011
spec 21906 21198 21907
spec 22012 21953 22013
subst 21965 21979 21967 22009 22014
subst 21965 21967 21844 21977 22015
refl 21961
law 22017
subst 21964 21960 21844 22016 22018
+ 21955 1
+ 21225 22010
= 22020 22021
spec 21939 21217 21940
spec 22022 21953 22023
subst 21959 21961 21845 22019 22024
* 810 21947
* 1249 21947
+ 22026 22027
* 1249 21949
* 2811 21949
+ 22029 22030
= 22031 1
+ 21952 22027
+ 21955 22030
= 22034 22020
= 22030 1
* 1249 20039
* 1249 21441
+ 22037 22038
* 2811 1250
* 2811 21445
+ 22040 22041
= 22042 1
+ 21194 22038
+ 21226 22041
= 22045 21254
= 22041 1
* 1249 21440
+ 20596 22048
* 2811 127
* 2811 20609
+ 22050 22051
= 22052 1
+ 20681 22048
+ 20798 22051
= 22055 21325
= 22051 1
* 1249 777
* 17 22058
* 2811 810
* 127 22060
= 22061 341
spec 20819 777 20820
refl 22059
law 22064
subst 22062 22058 21196 22063 22065
* 20681 777
* 127 16923
= 20929 22068
spec 9993 1249 9994
spec 22069 777 22070
* 20596 777
* 22050 810
= 22073 20039
spec 20819 17 20820
refl 22072
law 22076
subst 22074 20596 20681 22075 22077
= 1 22073
* 22050 1
* 2811 341
= 22080 22081
* 20503 1
* 2299 59
= 22083 22084
all 22085
spec 86 1249 4201
spec 22086 17 22087
spec 22082 777 22088
subst 22079 22072 22048 22089 22077
subst 22057 22072 22067 22078 22090
subst 22057 22067 22059 22071 22091
subst 22057 22059 21197 22066 22092
refl 22054
law 22094
subst 22056 22048 21197 22093 22095
+ 1 22051
= 22052 22097
refl 22049
law 22099
subst 22098 20596 20681 22075 22100
subst 22053 22054 21727 22096 22101
* 2811 128
+ 22050 16923
= 22103 22104
* 2299 8
+ 20503 17002
= 22106 22107
all 22108
spec 74 1249 4201
spec 22109 17 22110
spec 22105 21440 22111
subst 22047 22049 21727 22102 22112
subst 22047 21727 21709 21728 22113
refl 22044
law 22115
subst 22046 22038 21709 22114 22116
+ 1 22041
= 22042 22118
= 22040 1
* 1 21490
* 2811 1249
* 5 22122
= 22123 59
spec 20819 810 20820
refl 22121
law 22126
subst 22124 21490 15709 22125 22127
* 20252 810
* 2904 1
* 5 16923
= 22130 22131
spec 85 1249 9931
spec 22132 810 22133
* 3259 810
* 20411 1249
= 22136 20252
refl 22135
law 22138
subst 22137 3259 20252 21672 22139
= 1 22136
spec 22086 1 22087
spec 20736 810 22142
subst 22141 22135 22037 22143 22139
subst 22120 22135 22129 22140 22144
subst 22120 22129 22121 22134 22145
subst 22120 22121 21194 22128 22146
refl 22039
law 22148
subst 22119 22037 21194 22147 22149
subst 22043 22044 21953 22117 22150
* 2811 21598
+ 22040 16923
= 22152 22153
spec 22109 20039 22110
spec 22154 21441 22155
subst 22036 22039 21953 22151 22156
refl 22033
law 22158
subst 22035 22027 21953 22157 22159
+ 1 22030
= 22031 22161
= 22029 1
+ 21450 21462
+ 21453 21465
= 22165 1
+ 21193 21462
+ 21225 21465
= 22168 21247
refl 22167
law 22170
subst 22169 21462 21217 21535 22171
= 22165 21539
refl 22164
law 22174
subst 22173 21450 21193 21593 22175
subst 22166 22167 21952 22172 22176
spec 21601 21441 21602
subst 22163 22164 21952 22177 22178
refl 22028
law 22180
subst 22162 22026 21952 22179 22181
subst 22032 22033 21954 22160 22182
spec 20833 21947 20839
subst 21951 22028 21954 22183 22184
subst 21951 21954 21845 22025 22185
* 15093 18715
* 15185 20988
= 22188 20831
= 20988 1
+ 21441 20039
+ 21445 1250
= 22192 1
+ 20039 21440
+ 17 22194
+ 127 21598
+ 1250 128
= 22196 22197
spec 5212 20039 5213
spec 22198 21440 22199
+ 21440 20039
+ 17 22201
+ 20609 1250
+ 127 22203
= 22204 128
+ 20609 1
+ 1 20609
= 22206 22207
spec 15 21440 4201
spec 22208 20039 22209
refl 22202
law 22211
subst 22205 22201 22194 22210 22212
+ 21445 1
+ 127 22206
= 22214 22215
spec 8565 21440 8566
spec 22216 20039 22217
subst 22193 22202 22195 22213 22218
subst 22193 22195 21947 22200 22219
+ 21441 3191
+ 21445 18770
= 22222 22214
refl 22221
law 22224
subst 22223 3191 20039 21551 22225
+ 1 18770
= 20988 22227
refl 18715
law 22229
subst 22228 18714 21441 21656 22230
subst 22190 22221 22191 22226 22231
subst 22190 22191 21947 22220 22232
refl 22187
law 22234
subst 22189 18715 21947 22233 22235
= 21190 21183
refl 21945
law 22238
subst 22237 3423 15093 16503 22239
subst 21946 22187 21948 22236 22240
subst 21946 21948 21845 22186 22241
+ 21945 20681
refl 22243
law 22244
subst 21944 21945 21845 22242 22245
subst 21192 21846 21204 21943 22246
subst 21192 21204 21209 21841 22247
subst 21189 3423 2811 20603 22248
subst 21180 20681 127 21182 22249
subst 20993 127 282 21178 22250
subst 20986 18715 5 20987 22251
mp 20577 20980 22252
intro 22253
mp 20580 20581 22254
intro 22255
mp 20568 20570 22256
intro 22257
intro 22258
mp 18716 4201 4201
intro 22260
intro 22261
mp 18718 4201 22262
intro 22263
dne 22264
mp 18716 22259 22265
intro 22266
mp 18713 4201 4201
intro 22268
intro 22269
mp 18718 4201 22270
intro 22271
dne 22272
mp 18713 22267 22273
intro 22274
mp 18719 22275 4201
mp 20556 4201 22276
intro 22277
gen 22278
mp 18721 4201 22279
intro 22280
dne 22281
mp 20542 4201 22282
intro 22283
gen 22284
mp 18724 20528 22285
intro 22286
dne 22287
intro 22288
mp 20177 4201 4201
intro 22290
intro 22291
mp 20179 4201 22292
intro 22293
dne 22294
mp 20177 22289 22295
intro 22296
mp 18712 4201 4201
intro 22298
intro 22299
mp 20179 4201 22300
intro 22301
dne 22302
mp 18712 22297 22303
intro 22304
mp 20180 22305 4201
mp 20279 4201 22306
intro 22307
gen 22308
mp 20182 20265 22309
intro 22310
dne 22311
intro 22312
mp 19964 4201 4201
intro 22314
intro 22315
mp 20065 4201 22316
intro 22317
dne 22318
mp 19964 22313 22319
intro 22320
mp 16920 4201 4201
intro 22322
intro 22323
mp 20065 4201 22324
intro 22325
dne 22326
mp 16920 22321 22327
intro 22328
mp 20066 22329 4201
mp 20176 4201 22330
intro 22331
gen 22332
mp 20068 20163 22333
intro 22334
dne 22335
intro 22336
mp 19966 4201 22316
intro 22338
dne 22339
mp 19964 22337 22340
intro 22341
mp 19963 4201 4201
intro 22343
intro 22344
mp 19966 4201 22345
intro 22346
dne 22347
mp 19963 22342 22348
intro 22349
mp 19967 22350 4201
mp 20064 4201 22351
intro 22352
gen 22353
mp 19969 20052 22354
intro 22355
dne 22356
intro 22357
intro 22358
intro 22359
gen 22360
gen 22361
gen 22362
intro 22363
gen 22364
mp 19589 19952 22365
intro 22366
gen 22367
gen 22368
gen 22369
mp 2987 19483 22370
intro 22371
imp 19487 2591
all 22373
all 22374
imp 22375 19507
imp 22376 89
imp 22377 89
imp 262 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
+ 2407 650
= 22387 0
imp 2572 22388
imp 1415 22388
+ 2810 4638
= 184 22391
imp 22392 89
all 22393
imp 22394 89
imp 22395 2591
all 22396
all 22397
+ 2820 4339
s 22399
* 22400 5
s 22401
= 752 22402
imp 22403 89
all 22404
imp 22405 89
* 1 22402
+ 22407 127
= 17 22408
imp 22409 89
all 22410
imp 22411 89
imp 22412 89
imp 22406 22413
imp 22414 89
imp 22415 89
imp 22398 22416
imp 22417 89
imp 22418 89
imp 262 22419
imp 22420 89
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
all 22425
imp 22426 89
imp 22427 2851
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 22432 2859
imp 22433 89
imp 22434 89
imp 22390 22435
imp 22436 89
imp 22437 89
imp 22389 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
imp 22443 2877
imp 22444 89
imp 22445 89
imp 2555 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
imp 2805 22451
imp 2791 22452
imp 22386 22453
all 22454
all 22455
all 22456
imp 2891 22457
all 22458
imp 2594 19605
imp 22460 89
imp 22461 89
imp 262 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
all 22468
imp 22469 89
imp 1011 2919
all 22471
all 22472
imp 22473 1046
imp 22474 89
imp 22475 89
imp 262 22476
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
+ 2702 0
= 22485 0
imp 2572 22486
imp 1415 22486
+ 7176 0
= 184 22489
imp 22490 89
all 22491
imp 22492 89
imp 22493 2591
all 22494
all 22495
+ 3423 0
s 22497
* 22498 5
s 22499
= 752 22500
imp 22501 89
all 22502
imp 22503 89
* 1 22500
+ 22505 127
= 17 22506
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
imp 22504 22511
imp 22512 89
imp 22513 89
imp 22496 22514
imp 22515 89
imp 22516 89
imp 262 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
imp 22525 2851
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 22530 2859
imp 22531 89
imp 22532 89
imp 22488 22533
imp 22534 89
imp 22535 89
imp 22487 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 2877
imp 22542 89
imp 22543 89
imp 2555 22544
imp 22545 89
imp 22546 89
all 22547
imp 22548 89
imp 22484 22549
imp 19864 22550
imp 22470 22551
all 22552
all 22553
all 22554
ind 2891
* 282 2407
+ 1 22557
= 5 22558
+ 2685 0
= 22560 0
imp 2572 22561
* 599 7529
= 22563 0
imp 22564 22561
+ 2820 0
= 184 22566
imp 22567 89
all 22568
imp 22569 89
imp 22570 2591
all 22571
all 22572
+ 2399 0
s 22574
* 22575 5
s 22576
= 752 22577
imp 22578 89
all 22579
imp 22580 89
* 1 22577
+ 22582 127
= 17 22583
imp 22584 89
all 22585
imp 22586 89
imp 22587 89
imp 22581 22588
imp 22589 89
imp 22590 89
imp 22573 22591
imp 22592 89
imp 22593 89
imp 262 22594
imp 22595 89
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
all 22600
imp 22601 89
* 606 2399
= 64 22603
imp 22604 89
imp 22602 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22564 89
imp 22611 2619
imp 1782 22612
imp 22613 89
imp 22610 22614
imp 22615 89
imp 22616 89
imp 22565 22617
imp 22618 89
imp 22619 89
imp 22562 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
= 2558 22563
imp 22626 89
all 22627
imp 22628 89
= 22557 0
imp 22630 89
imp 2619 89
imp 22631 22632
imp 22633 89
imp 22634 89
imp 22629 22635
imp 22636 89
imp 22637 89
imp 22625 22638
imp 22639 89
imp 22640 89
imp 22559 22641
imp 22642 89
spec 22547 22557 4201
+ 5 22563
= 1 22645
* 606 606
imp 6021 2315
all 22648
all 22649
s 20626
+ 22651 1
= 22652 6027
imp 22653 89
all 22654
imp 22655 89
+ 6032 20626
= 17 22657
imp 22658 89
all 22659
imp 22660 89
imp 22661 89
imp 22656 22662
imp 22663 89
imp 22664 89
imp 22650 22665
imp 22666 89
imp 22667 89
imp 262 22668
imp 22669 89
imp 22670 89
all 22671
imp 22672 89
imp 22673 89
all 22674
imp 22675 89
= 649 6027
imp 22677 89
all 22678
imp 22679 89
+ 6032 142
= 17 22681
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
imp 22680 22686
imp 22687 89
imp 22688 89
imp 22650 22689
imp 22690 89
imp 22691 89
imp 262 22692
imp 22693 89
imp 22694 89
all 22695
imp 22696 89
imp 22697 89
all 22698
imp 22699 89
imp 6021 2777
all 22701
all 22702
= 2523 6027
imp 22704 89
all 22705
imp 22706 89
+ 6032 282
= 17 22708
imp 22709 89
all 22710
imp 22711 89
imp 22712 89
imp 22707 22713
imp 22714 89
imp 22715 89
imp 22703 22716
imp 22717 89
imp 22718 89
imp 262 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 22703 6065
imp 22728 89
imp 22729 89
imp 262 22730
imp 22731 89
imp 22732 89
all 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
imp 22738 2084
imp 22727 22739
imp 6021 3165
all 22741
all 22742
imp 22743 22689
imp 22744 89
imp 22745 89
imp 262 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22743 6065
imp 22755 89
imp 22756 89
imp 262 22757
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
all 22763
imp 22764 89
imp 22765 119
imp 22754 22766
all 22767
imp 20240 1082
imp 22769 89
imp 22770 89
imp 262 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 20251 119
imp 22779 22780
all 22781
all 22782
spec 1098 606 4201
spec 22783 246 22784
spec 22768 5 22785
spec 22740 22647 22786
imp 598 2777
all 22788
all 22789
= 2523 3837
imp 22791 89
all 22792
imp 22793 89
+ 3842 282
= 17 22795
imp 22796 89
all 22797
imp 22798 89
imp 22799 89
imp 22794 22800
imp 22801 89
imp 22802 89
imp 22790 22803
imp 22804 89
imp 22805 89
imp 262 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
imp 2594 19725
imp 22815 89
imp 22816 89
imp 262 22817
imp 22818 89
imp 22819 89
all 22820
imp 22821 89
imp 22822 89
all 22823
imp 22824 89
imp 2605 13331
imp 22825 22826
spec 13711 17 13712
spec 22827 246 22828
mp 22470 22829 4201
mp 6176 22830 6204
subst 22814 17 246 22831 4201
mp 22700 22787 22832
= 10432 1802
imp 22834 89
all 22835
imp 22836 89
+ 1807 1249
= 17 22838
imp 22839 89
all 22840
imp 22841 89
imp 22842 89
imp 22837 22843
imp 22844 89
imp 22845 89
imp 19752 22846
imp 22847 89
imp 22848 89
imp 262 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 1797 2777
all 22858
all 22859
imp 22860 1816
imp 22861 89
imp 22862 89
imp 262 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
s 20798
+ 22872 1
= 22873 6027
imp 22874 89
all 22875
imp 22876 89
+ 6032 20798
= 17 22878
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
imp 22877 22883
imp 22884 89
imp 22885 89
imp 22703 22886
imp 22887 89
imp 22888 89
imp 262 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 22894 89
all 22895
imp 22896 89
imp 22871 22897
* 127 2299
s 22899
+ 22900 1
= 22901 889
imp 22902 89
all 22903
imp 22904 89
+ 894 22899
= 17 22906
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
imp 22905 22911
imp 22912 89
imp 22913 89
imp 20226 22914
imp 22915 89
imp 22916 89
imp 262 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 18954 22925
all 22926
spec 917 606 4201
spec 22927 51 22928
spec 22898 606 22929
spec 1827 606 4201
mp 22857 22930 22931
mp 22676 22833 22932
subst 1767 5 22647 22933 11167
* 777 777
+ 1 22563
= 22935 22936
* 599 599
imp 6021 2919
all 22939
all 22940
s 20606
+ 22942 1
= 22943 6027
imp 22944 89
all 22945
imp 22946 89
+ 6032 20606
= 17 22948
imp 22949 89
all 22950
imp 22951 89
imp 22952 89
imp 22947 22953
imp 22954 89
imp 22955 89
imp 22941 22956
imp 22957 89
imp 22958 89
imp 262 22959
imp 22960 89
imp 22961 89
all 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
imp 22941 6065
imp 22968 89
imp 22969 89
imp 262 22970
imp 22971 89
imp 22972 89
all 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
imp 22650 6065
imp 22979 89
imp 22980 89
imp 262 22981
imp 22982 89
imp 22983 89
all 22984
imp 22985 89
imp 22986 89
all 22987
imp 22988 89
imp 22989 119
imp 22700 22990
imp 22703 22689
imp 22992 89
imp 22993 89
imp 262 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
imp 22738 119
imp 23002 23003
all 23004
imp 3168 1082
imp 23006 89
imp 23007 89
imp 262 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 3179 119
imp 23016 23017
all 23018
all 23019
spec 1098 599 4201
spec 23020 246 23021
spec 23005 1 23022
spec 22991 22938 23023
imp 598 2315
all 23025
all 23026
= 649 3837
imp 23028 89
all 23029
imp 23030 89
+ 3842 142
= 17 23032
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
imp 23031 23037
imp 23038 89
imp 23039 89
imp 23027 23040
imp 23041 89
imp 23042 89
imp 262 23043
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
imp 23048 89
all 23049
imp 23050 89
subst 23051 17 246 22831 4201
mp 22978 23024 23052
= 4505 1802
imp 23054 89
all 23055
imp 23056 89
+ 1807 810
= 17 23058
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
imp 23057 23063
imp 23064 89
imp 23065 89
imp 19712 23066
imp 23067 89
imp 23068 89
imp 262 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
s 20588
+ 23078 1
= 23079 6027
imp 23080 89
all 23081
imp 23082 89
+ 6032 20588
= 17 23084
imp 23085 89
all 23086
imp 23087 89
imp 23088 89
imp 23083 23089
imp 23090 89
imp 23091 89
imp 22650 23092
imp 23093 89
imp 23094 89
imp 262 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 19774 23103
imp 770 2777
all 23105
all 23106
imp 23107 864
imp 23108 89
imp 23109 89
imp 262 23110
imp 23111 89
imp 23112 89
all 23113
imp 23114 89
imp 23115 89
all 23116
imp 23117 89
= 22873 889
imp 23119 89
all 23120
imp 23121 89
+ 894 20798
= 17 23123
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
imp 23122 23128
imp 23129 89
imp 23130 89
imp 20027 23131
imp 23132 89
imp 23133 89
imp 262 23134
imp 23135 89
imp 23136 89
all 23137
imp 23138 89
imp 23139 89
all 23140
imp 23141 89
imp 23118 23142
all 23143
spec 917 599 4201
spec 23144 51 23145
spec 23104 599 23146
spec 1827 599 4201
mp 23077 23147 23148
mp 22967 23053 23149
subst 1653 1 22938 23150 6211
* 599 10824
+ 22647 23152
= 6277 23153
subst 3120 606 2702 4201 10837
* 2407 2407
= 23156 1
* 282 282
+ 16013 22938
+ 16013 23159
+ 23158 23160
+ 2702 599
* 282 23162
+ 22938 23163
+ 2407 606
* 599 23165
+ 22647 23166
= 1 23167
= 23167 1
+ 16013 16013
+ 23158 23170
+ 22938 23171
* 599 606
+ 23173 23173
+ 22938 23174
+ 22647 23175
= 23176 1
+ 22938 23170
+ 23158 23178
+ 22647 23174
+ 22938 23180
+ 22938 1
= 23181 23182
= 23180 1
+ 22938 16013
+ 16013 23185
+ 22647 23173
+ 23173 23187
+ 23173 1
= 23188 23189
+ 22647 1
+ 1 22647
= 23191 23192
spec 15 22938 4201
spec 23193 16013 23194
refl 23186
law 23196
subst 23190 23185 23159 23195 23197
+ 22647 23189
+ 23173 23191
= 23199 23200
+ 22935 8
+ 22935 1
+ 5 23203
= 23202 23204
all 23205
spec 34 22938 4201
spec 23206 16013 23207
spec 23201 16013 23208
subst 23184 23186 23160 23198 23209
refl 23179
law 23211
subst 23183 23178 23160 23210 23212
+ 22647 23182
+ 22938 23191
= 23214 23215
spec 23206 23158 23207
spec 23216 23170 23217
subst 23177 23179 23161 23213 23218
= 23167 23191
= 23166 1
+ 599 599
+ 282 23222
* 282 23223
+ 606 606
+ 599 23225
* 599 23226
= 23227 1
* 282 23222
+ 23158 23229
* 599 23225
+ 22938 23231
= 23232 23182
* 599 2292
+ 23173 2965
= 23234 23235
* 606 8
+ 8505 2337
= 23237 23238
all 23239
spec 74 282 4201
spec 23240 599 23241
spec 23236 599 23242
refl 23230
law 23244
subst 23233 23229 23170 23243 23245
* 599 13238
+ 22938 2965
= 23247 23248
spec 23240 282 23241
spec 23249 23222 23250
subst 23228 23230 23171 23246 23251
= 23166 2965
= 23165 1
+ 13196 599
+ 13785 1
+ 599 2292
= 23256 23257
+ 13767 1
+ 606 8
= 23259 23260
all 23261
spec 23 282 4201
spec 23262 599 23263
spec 23258 599 23264
= 23165 10824
= 2292 10824
spec 15 599 4201
spec 23267 282 23268
refl 23162
law 23270
subst 23266 2702 13196 23269 23271
subst 23254 23255 23223 23265 23272
refl 23163
law 23274
subst 23253 23162 23223 23273 23275
subst 23221 23224 23171 23252 23276
refl 23164
law 23278
subst 23220 23163 23171 23277 23279
subst 23169 23172 23161 23219 23280
subst 23168 23164 23161 23281 23279
* 13196 13196
* 13785 13785
= 23284 1
+ 23158 16013
+ 23286 23159
+ 22938 23173
+ 23288 1
+ 22938 23189
= 23289 23290
+ 22647 5
+ 23292 1
+ 22647 8
= 23293 23294
all 23295
spec 23 23158 4201
spec 23296 16013 23297
spec 23291 23159 23298
* 282 13196
* 599 13196
+ 23300 23301
* 599 13785
* 606 13785
+ 23303 23304
= 23305 1
+ 23286 23301
+ 23288 23304
= 23308 23289
= 23304 1
+ 2437 22938
* 606 599
+ 23312 22647
= 23313 23192
spec 19089 282 19090
refl 23311
law 23316
subst 23314 2437 16013 23315 23317
* 606 13238
+ 23312 2337
= 23319 23320
* 777 8
+ 9686 3086
= 23322 23323
all 23324
spec 74 599 4201
spec 23325 282 23326
spec 23321 599 23327
subst 23310 23311 23159 23318 23328
refl 23307
law 23330
subst 23309 23301 23159 23329 23331
+ 1 23304
= 23305 23333
spec 23249 599 23250
refl 23302
law 23336
subst 23334 23300 23286 23335 23337
subst 23306 23307 23287 23332 23338
* 13785 1
+ 2965 2337
= 23340 23341
* 13767 1
+ 2337 59
= 23343 23344
all 23345
spec 80 282 4201
spec 23346 599 23347
spec 23342 13196 23348
subst 23285 23302 23287 23339 23349
subst 23285 23287 23161 23299 23350
* 13196 2702
* 13785 2407
= 23353 23340
refl 23352
law 23355
subst 23354 2702 13196 23269 23356
* 1 2407
= 23156 23358
* 2702 2702
refl 23360
law 23361
subst 23359 2702 13196 23269 23362
subst 23157 23352 23283 23357 23363
subst 23157 23283 23161 23351 23364
subst 23157 23161 23164 23282 23365
subst 23154 2702 606 23155 23366
subst 22937 22938 1 23151 23367
subst 22646 22647 5 22934 23368
mp 22559 4201 23369
= 22603 0
imp 23371 1415
* 777 3423
= 64 23373
imp 23374 89
imp 2701 23375
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
imp 23371 89
imp 23381 2619
imp 1782 23382
imp 23383 89
imp 23380 23384
imp 23385 89
imp 23386 89
imp 23372 23387
imp 23388 89
imp 23389 89
imp 2684 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
+ 2606 0
= 1 22560
= 22560 1
+ 3488 0
add0 3488
law 23400
= 22560 6305
refl 23396
law 23403
subst 23402 2606 3488 8040 23404
subst 23398 23399 3488 23401 23405
subst 23397 23396 3488 23406 23404
subst 19882 3488 23396 23407 8040
imp 3303 2288
imp 4396 3448
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
imp 23414 3456
imp 23415 89
imp 23416 89
imp 23409 23417
imp 23418 89
imp 23419 89
imp 4367 23420
imp 23421 89
imp 23422 89
all 23423
imp 23371 7173
imp 7211 23375
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 23430 23384
imp 23431 89
imp 23432 89
imp 23425 23433
imp 23434 89
imp 23435 89
imp 7174 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 3421 2288
imp 4396 3425
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 23447 3434
imp 23448 89
imp 23449 89
imp 23442 23450
imp 23451 89
imp 23452 89
imp 4367 23453
imp 23454 89
imp 23455 89
all 23456
= 23373 0
imp 23458 7244
* 810 2820
= 64 23460
imp 23461 89
imp 7281 23462
imp 23463 89
imp 23464 89
all 23465
imp 23466 89
imp 23458 89
imp 23468 2619
imp 1782 23469
imp 23470 89
imp 23467 23471
imp 23472 89
imp 23473 89
imp 23459 23474
imp 23475 89
imp 23476 89
imp 7245 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
= 2436 23373
imp 23483 89
imp 7211 23484
imp 23485 89
imp 23486 89
all 23487
imp 23488 89
imp 23381 7309
imp 1782 23490
imp 23491 89
imp 23489 23492
imp 23493 89
imp 23494 89
imp 23425 23495
imp 23496 89
imp 23497 89
imp 7174 23498
imp 23499 89
spec 23480 59 4201
imp 3383 3303
imp 7350 17616
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
imp 3406 2568
imp 1782 23508
imp 23509 89
imp 23507 23510
imp 23511 89
imp 23512 89
imp 23502 23513
imp 23514 89
imp 23515 89
imp 7322 23516
imp 23517 89
= 3423 0
imp 23519 89
imp 4368 3383
imp 7397 17652
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
imp 4404 7405
imp 1782 23527
imp 23528 89
imp 23526 23529
imp 23530 89
imp 23531 89
imp 23521 23532
imp 23533 89
imp 23534 89
imp 7369 23535
imp 23536 89
imp 23519 3303
= 64 2820
imp 23539 89
imp 7350 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 23520 2619
imp 1782 23546
imp 23547 89
imp 23545 23548
imp 23549 89
imp 23550 89
imp 23538 23551
imp 23552 89
imp 23553 89
imp 7322 23554
imp 23555 89
= 7431 23460
imp 23557 89
imp 7281 23558
imp 23559 89
imp 23560 89
all 23561
imp 23562 89
imp 23468 7443
imp 1782 23564
imp 23565 89
imp 23563 23566
imp 23567 89
imp 23568 89
imp 23459 23569
imp 23570 89
imp 23571 89
imp 7245 23572
imp 23573 89
imp 23556 23574
imp 23537 23575
imp 23520 23576
imp 4404 23577
imp 1793 23578
= 2820 0
imp 23580 89
imp 4534 4368
imp 7496 7352
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 23587 7360
imp 23588 89
imp 23589 89
imp 23582 23590
imp 23591 89
imp 23592 89
imp 7460 23593
imp 23594 89
imp 23580 3383
= 64 7176
imp 23597 89
imp 7397 23598
imp 23599 89
imp 23600 89
all 23601
imp 23602 89
imp 23581 2619
imp 1782 23604
imp 23605 89
imp 23603 23606
imp 23607 89
imp 23608 89
imp 23596 23609
imp 23610 89
imp 23611 89
imp 7369 23612
imp 23613 89
= 23460 0
imp 23615 7530
* 1249 7176
= 2436 23617
imp 23618 89
imp 7569 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 23615 89
imp 23625 7309
imp 1782 23626
imp 23627 89
imp 23624 23628
imp 23629 89
imp 23630 89
imp 23616 23631
imp 23632 89
imp 23633 89
imp 7531 23634
imp 23635 89
imp 23614 23636
imp 23595 23637
imp 23581 23638
imp 4543 23639
imp 1793 23640
all 23641
= 7176 0
imp 23643 89
imp 4666 4534
imp 7634 17900
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 4675 2568
imp 1782 23651
imp 23652 89
imp 23650 23653
imp 23654 89
imp 23655 89
imp 23645 23656
imp 23657 89
imp 23658 89
imp 7598 23659
imp 23660 89
imp 23643 1233
= 64 2810
imp 23663 89
imp 2664 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23644 2619
imp 1782 23670
imp 23671 89
imp 23669 23672
imp 23673 89
imp 23674 89
imp 23662 23675
imp 23676 89
imp 23677 89
imp 2650 23678
imp 23679 89
= 23617 0
imp 23681 7654
* 2811 2810
= 2436 23683
imp 23684 89
imp 7694 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 23681 89
imp 23691 7309
imp 1782 23692
imp 23693 89
imp 23690 23694
imp 23695 89
imp 23696 89
imp 23682 23697
imp 23698 89
imp 23699 89
imp 7655 23700
imp 23701 89
imp 23680 23702
imp 23661 23703
imp 23644 23704
imp 4675 23705
imp 1793 23706
all 23707
all 23708
= 2810 0
imp 23710 89
imp 3398 7498
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 23716 7506
imp 23717 89
imp 23718 89
imp 4783 23719
imp 23720 89
imp 23721 89
imp 3382 23722
imp 23723 89
imp 23710 1233
= 64 7534
imp 23726 89
imp 2664 23727
imp 23728 89
imp 23729 89
all 23730
imp 23731 89
imp 23711 2619
imp 1782 23733
imp 23734 89
imp 23732 23735
imp 23736 89
imp 23737 89
imp 23725 23738
imp 23739 89
imp 23740 89
imp 2650 23741
imp 23742 89
= 23683 0
imp 23744 2394
* 2299 7534
= 2436 23746
imp 23747 89
imp 7781 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23744 89
imp 23754 7309
imp 1782 23755
imp 23756 89
imp 23753 23757
imp 23758 89
imp 23759 89
imp 23745 23760
imp 23761 89
imp 23762 89
imp 7765 23763
imp 23764 89
imp 23743 23765
imp 23724 23766
imp 23711 23767
imp 4791 23768
imp 1793 23769
all 23770
all 23771
all 23772
imp 3398 7636
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 23778 7644
imp 23779 89
imp 23780 89
imp 10607 23781
imp 23782 89
imp 23783 89
imp 3382 23784
imp 23785 89
imp 7781 18270
imp 23787 89
imp 23788 89
all 23789
imp 23790 89
imp 18276 7309
imp 1782 23792
imp 23793 89
imp 23791 23794
imp 23795 89
imp 23796 89
imp 18253 23797
imp 23798 89
imp 23799 89
imp 7765 23800
imp 23801 89
imp 7846 23802
imp 23786 23803
imp 2291 23804
imp 7597 23805
imp 1793 23806
all 23807
all 23808
all 23809
all 23810
spec 7920 606 7921
spec 23811 2399 23812
spec 23773 599 23813
spec 23709 282 23814
spec 23642 5 23815
spec 23579 1 23816
mp 1793 23817 4201
mp 3406 23818 4201
= 0 2399
= 319 3423
imp 23821 89
all 23822
imp 23823 89
spec 5535 2399 5536
= 3212 3423
imp 23826 89
all 23827
imp 23828 89
= 319 1249
imp 23830 89
all 23831
imp 23832 89
= 319 2811
imp 23834 89
all 23835
imp 23836 89
= 7938 5
imp 23838 89
all 23839
imp 23840 89
imp 23841 332
imp 23837 23842
spec 11845 810 11846
spec 23843 2399 23844
= 0 810
imp 23846 89
= 2 1249
imp 23848 89
all 23849
imp 23850 89
spec 5566 810 5567
spec 112 810 4201
mp 23851 23852 23853
refl 810
law 23855
subst 16846 810 0 4201 23856
subst 2618 0 810 23857 15175
mp 4492 4201 23858
intro 23859
subst 206 0 810 4201 5572
mp 4534 23860 23861
intro 23862
mp 23847 23854 23863
mp 23833 23845 23864
= 2399 2399
spec 23827 777 4201
refl 2399
law 23868
mp 23866 23867 23869
intro 23870
mp 23829 23865 23871
mp 23824 23825 23872
= 1 3423
subst 23874 2399 0 4201 23869
mp 23820 23873 23875
intro 23876
mp 3431 23819 23877
mp 23518 23878 4201
mp 23455 23879 4201
mp 23500 23501 23880
intro 23881
mp 23482 4201 23882
intro 23883
gen 23884
mp 23457 4201 23885
intro 23886
dne 23887
mp 23441 4201 23888
intro 23889
gen 23890
mp 23424 4201 23891
intro 23892
dne 23893
subst 23395 2606 23396 23408 23894
mp 22625 4201 23895
= 2563 7529
imp 23897 89
all 23898
imp 23899 89
= 2558 22603
imp 23901 89
all 23902
imp 23903 89
= 2563 2399
imp 23905 89
all 23906
= 2558 23373
imp 23908 89
all 23909
imp 23910 89
* 2557 59
= 23912 22603
spec 23909 59 4201
* 2557 69
* 1 3423
= 23915 23916
subst 6353 1801 606 4201 6441
subst 3120 606 1801 23918 10837
* 6352 1
= 23915 23920
subst 11540 2563 2399 4201 7011
subst 23874 2399 2563 23922 23869
= 23915 1
+ 64 9392
+ 64 23925
* 1801 2563
* 6352 1801
= 1 23928
= 23928 1
* 6376 3314
* 6382 6376
= 23932 1
+ 9392 9392
+ 9383 9383
+ 23935 1
+ 9383 9415
= 23936 23937
+ 2197 5
+ 23939 1
+ 2197 8
= 23940 23941
all 23942
spec 23 64 4201
spec 23943 64 23944
spec 23938 9392 23945
* 5 3314
+ 23947 23947
* 17 6376
+ 23949 23949
= 23950 1
+ 9392 23947
+ 23935 23949
= 23953 23936
= 23949 1
+ 69 69
= 23956 1
+ 64 59
+ 9383 69
= 23959 9415
= 70 1379
spec 66 5 4201
spec 23961 1 23962
refl 23958
law 23964
subst 23960 59 64 23963 23965
+ 1 69
= 23956 23967
refl 9397
law 23969
subst 23968 59 64 23963 23970
subst 23957 23958 9392 23966 23971
spec 6616 1 6617
spec 72 1 23973
subst 23955 9397 9392 23972 23974
refl 23952
law 23976
subst 23954 23947 9392 23975 23977
+ 1 23949
= 23950 23979
refl 23948
law 23981
subst 23980 23947 9392 23975 23982
subst 23951 23952 23934 23978 23983
spec 6658 3314 6664
subst 23933 23948 23934 23984 23985
subst 23933 23934 23926 23946 23986
* 6376 2563
* 6382 1801
= 23989 6656
refl 23988
law 23991
subst 23990 2563 3314 7013 23992
= 23928 7017
refl 23927
law 23995
subst 23994 1801 6376 6443 23996
subst 23930 23988 23931 23993 23997
subst 23930 23931 23926 23987 23998
subst 23929 23927 23926 23999 23996
* 5718 64
* 5718 9383
= 24002 1
* 5070 64
+ 9408 24004
* 5070 9383
+ 9410 24006
= 24007 1
+ 64 24004
+ 9383 24006
= 24010 9415
= 24006 1
+ 9408 9405
+ 9410 9406
= 24014 1
+ 64 9405
+ 9383 9406
= 24017 9415
refl 24016
law 24019
subst 24018 9405 9392 9428 24020
+ 1 9406
= 24014 24022
refl 24013
law 24024
subst 24023 9408 64 9417 24025
subst 24015 24016 23925 24021 24026
spec 5984 64 5985
subst 24012 24013 23925 24027 24028
refl 24009
law 24030
subst 24011 24004 23925 24029 24031
+ 1 24006
= 24007 24033
refl 24005
law 24035
subst 24034 9408 64 9417 24036
subst 24008 24009 23926 24032 24037
spec 6000 64 6001
subst 24003 24005 23926 24038 24039
* 5718 59
* 5718 69
= 24042 5998
refl 24041
law 24044
subst 24043 59 64 23963 24045
= 23915 2436
refl 23912
law 24048
subst 24047 2557 5718 5879 24049
subst 23924 24041 24001 24046 24050
subst 23924 24001 23926 24040 24051
subst 23924 23926 23927 24000 24052
subst 23921 2563 2399 23923 24053
subst 23917 1801 606 23919 24054
mp 23913 23914 24055
intro 24056
mp 23911 4201 24057
intro 24058
gen 24059
mp 23907 4201 24060
intro 24061
dne 24062
mp 23904 4201 24063
intro 24064
gen 24065
mp 10322 4201 24066
intro 24067
dne 24068
intro 24069
* 246 599
+ 24071 282
* 246 606
+ 24073 599
= 24074 10824
= 24074 1
= 1 23165
subst 24077 23162 23223 23273 23271
+ 23222 282
+ 23225 599
= 24080 1
+ 599 13196
+ 606 13238
= 24083 23257
+ 777 8
+ 5 16336
= 24085 24086
all 24087
spec 34 599 4201
spec 24088 282 24089
spec 24084 599 24090
+ 599 2702
+ 606 2407
= 24093 2292
refl 24092
law 24095
subst 24094 2702 13196 23269 24096
+ 23225 1
+ 606 2292
= 24098 24099
+ 13783 1
= 24101 24085
all 24102
spec 23 599 4201
spec 24103 599 24104
spec 24100 282 24105
subst 24081 24092 24082 24097 24106
subst 24081 24082 23223 24091 24107
= 24074 19056
= 24073 1
* 5069 599
* 5069 606
= 24112 1
* 51 599
+ 24114 24114
* 51 606
+ 24116 24116
= 24117 1
+ 599 24114
+ 606 24116
= 24120 2292
spec 56 599 4201
refl 24119
law 24123
subst 24121 24114 599 24122 24124
+ 1 24116
= 24117 24126
refl 24115
law 24128
subst 24127 24114 599 24122 24129
subst 24118 24119 23222 24125 24130
spec 5963 599 5969
subst 24113 24115 23222 24131 24132
= 24073 19088
refl 24071
law 24135
subst 24134 246 5069 5136 24136
subst 24110 24111 23222 24133 24137
refl 24072
law 24139
subst 24109 24071 23222 24138 24140
subst 24076 24079 23223 24108 24141
subst 24076 23223 23162 24078 24142
subst 24075 2702 606 23155 24143
= 2563 24073
imp 24145 89
all 24146
imp 24147 89
* 246 777
= 2563 24149
imp 24150 89
all 24151
imp 24152 89
+ 24149 5
= 2563 24154
imp 24155 89
all 24156
imp 24157 89
imp 2618 24158
imp 24153 24159
imp 2618 8350
imp 2567 24161
all 24162
spec 2477 246 4201
spec 24163 24071 24164
spec 24160 282 24165
= 24071 24071
spec 24146 599 4201
mp 24167 24168 24136
intro 24169
mp 24148 24166 24170
mp 10323 24171 4201
subst 2618 24072 2407 24144 24172
mp 23900 24070 24173
mp 22629 4201 24174
= 0 22557
= 319 22563
imp 24177 89
all 24178
imp 24179 89
spec 5535 22557 5536
= 319 7529
imp 24182 89
all 24183
imp 24184 89
= 319 8505
imp 24186 89
all 24187
imp 24188 89
imp 332 24189
imp 12115 24190
spec 339 282 4201
spec 24191 2407 24192
= 0 282
imp 24194 89
= 2 599
imp 24196 89
all 24197
imp 24198 89
spec 5566 282 5567
spec 112 282 4201
mp 24199 24200 24201
subst 206 0 282 4201 5572
mp 2288 4201 24203
intro 24204
mp 24195 24202 24205
mp 12063 24193 24206
= 0 2407
imp 24208 89
= 2 7529
imp 24210 89
all 24211
imp 24212 89
spec 5566 2407 5567
spec 112 2407 4201
mp 24213 24214 24215
spec 5535 2407 5536
= 16336 7529
imp 24218 89
all 24219
imp 24220 89
= 3142 5
imp 24222 89
all 24223
imp 24224 89
imp 24225 332
imp 5549 24226
spec 11845 606 11846
spec 24227 2407 24228
subst 3120 606 0 4201 10837
subst 2618 0 606 24230 15175
mp 4217 4201 24231
intro 24232
mp 3383 24233 5573
intro 24234
mp 5560 5570 24235
mp 5545 24229 24236
= 2407 2407
spec 24219 599 4201
refl 2407
law 24240
mp 24238 24239 24241
intro 24242
mp 24221 24237 24243
mp 24185 24217 24244
= 1 7529
subst 24246 2407 0 4201 24241
mp 24208 24245 24247
intro 24248
subst 206 0 2407 4201 5572
mp 7244 24249 24250
intro 24251
mp 24209 24216 24252
mp 24185 24207 24253
mp 24180 24181 24254
= 1 22563
refl 22557
law 24257
subst 24256 22557 0 4201 24258
mp 24176 24255 24259
intro 24260
mp 22631 4201 24261
= 2563 9686
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
imp 2619 24267
imp 4218 24268
imp 1793 24269
imp 2619 7309
imp 2568 24271
imp 1793 24272
all 24273
spec 2271 246 4201
spec 24274 599 24275
spec 24270 599 24276
mp 1793 24277 4201
= 2563 13783
imp 24279 89
all 24280
imp 24281 89
imp 2618 24282
imp 4217 24283
spec 24163 599 24164
spec 24284 282 24285
mp 3308 24286 4201
mp 10323 24287 4201
subst 2618 2702 606 23155 24288
mp 4217 4201 24289
intro 24290
mp 3866 24278 24291
mp 3866 24292 24291
subst 2619 22938 1 23151 24293
mp 2619 24262 24294
intro 24295
mp 22634 24175 24296
intro 24297
mp 22637 23896 24298
intro 24299
mp 22640 23370 24300
intro 24301
mp 22643 22644 24302
intro 24303
intro 24304
intro 24305
intro 24306
gen 24307
gen 24308
gen 24309
mp 22555 22556 24310
imp 13971 16815
imp 24312 89
imp 24313 89
imp 262 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
all 24320
imp 24321 89
= 127 6010
imp 24323 89
imp 24322 24324
imp 24325 89
imp 24326 89
all 24327
imp 19973 2591
all 24329
all 24330
imp 24331 19993
imp 24332 89
imp 24333 89
imp 262 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
imp 14006 16909
imp 24343 89
imp 24344 89
imp 262 24345
imp 24346 89
imp 24347 89
all 24348
imp 24349 89
imp 24350 89
all 24351
imp 24352 89
= 5 6010
imp 24354 89
imp 24353 24355
imp 24356 89
imp 24357 89
all 24358
imp 24359 89
imp 24342 24360
imp 6107 996
imp 24362 89
imp 24363 89
imp 262 24364
imp 24365 89
imp 24366 89
all 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
imp 2701 24355
imp 24373 89
imp 24374 89
all 24375
imp 24376 89
imp 24372 24377
all 24378
spec 1068 246 4201
spec 24379 386 24380
spec 24361 17 24381
mp 22386 24382 4201
+ 7529 876
= 24384 0
imp 2572 24385
imp 1415 24385
+ 7534 7469
= 184 24388
imp 24389 89
all 24390
imp 24391 89
imp 24392 2591
all 24393
all 24394
+ 7176 4506
s 24396
* 24397 5
s 24398
= 752 24399
imp 24400 89
all 24401
imp 24402 89
* 1 24399
+ 24404 127
= 17 24405
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
imp 24403 24410
imp 24411 89
imp 24412 89
imp 24395 24413
imp 24414 89
imp 24415 89
imp 262 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 24424 2851
imp 24425 89
imp 24426 89
all 24427
imp 24428 89
imp 24429 2859
imp 24430 89
imp 24431 89
imp 24387 24432
imp 24433 89
imp 24434 89
imp 24386 24435
imp 24436 89
imp 24437 89
all 24438
imp 24439 89
imp 7405 89
imp 207 24441
imp 24442 89
imp 24443 89
imp 2562 24444
imp 24445 89
imp 24446 89
imp 24440 24447
imp 24448 89
imp 24449 89
imp 3211 24450
imp 24451 89
imp 24452 89
all 24453
imp 24454 89
imp 770 3235
all 24456
all 24457
imp 24458 864
imp 24459 89
imp 24460 89
imp 262 24461
imp 24462 89
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
all 24470
imp 770 4767
all 24472
all 24473
imp 24474 864
imp 24475 89
imp 24476 89
imp 262 24477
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
spec 922 810 4201
spec 24488 1 24489
+ 2399 1296
= 24491 0
imp 2572 24492
imp 1415 24492
+ 13890 7607
= 184 24495
imp 24496 89
all 24497
imp 24498 89
imp 24499 2591
all 24500
all 24501
s 22391
* 24503 5
s 24504
= 752 24505
imp 24506 89
all 24507
imp 24508 89
* 1 24505
+ 24510 127
= 17 24511
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
imp 24509 24516
imp 24517 89
imp 24518 89
imp 24502 24519
imp 24520 89
imp 24521 89
imp 262 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
all 24528
imp 24529 89
imp 24530 2851
imp 24531 89
imp 24532 89
all 24533
imp 24534 89
imp 24535 2859
imp 24536 89
imp 24537 89
imp 24494 24538
imp 24539 89
imp 24540 89
imp 24493 24541
imp 24542 89
imp 24543 89
all 24544
imp 24545 89
imp 15290 89
imp 207 24547
imp 24548 89
imp 24549 89
imp 2562 24550
imp 24551 89
imp 24552 89
imp 24546 24553
imp 24554 89
imp 24555 89
imp 17234 24556
imp 24557 89
imp 24558 89
all 24559
imp 24560 89
imp 20251 89
all 24562
spec 24488 5 24489
= 282 143
+ 3423 2725
= 24566 0
imp 2572 24567
imp 1415 24567
+ 14068 15254
= 184 24570
imp 24571 89
all 24572
imp 24573 89
imp 24574 2591
all 24575
all 24576
s 24388
* 24578 5
s 24579
= 752 24580
imp 24581 89
all 24582
imp 24583 89
* 1 24580
+ 24585 127
= 17 24586
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
imp 24584 24591
imp 24592 89
imp 24593 89
imp 24577 24594
imp 24595 89
imp 24596 89
imp 262 24597
imp 24598 89
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
imp 24605 2851
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 24610 2859
imp 24611 89
imp 24612 89
imp 24569 24613
imp 24614 89
imp 24615 89
imp 24568 24616
imp 24617 89
imp 24618 89
all 24619
imp 24620 89
imp 2649 89
imp 207 24622
imp 24623 89
imp 24624 89
imp 2562 24625
imp 24626 89
imp 24627 89
imp 24621 24628
imp 24629 89
imp 24630 89
imp 24565 24631
imp 24632 89
imp 24633 89
all 24634
imp 24635 89
+ 3423 777
= 24637 0
imp 2572 24638
imp 1415 24638
+ 14068 3149
= 184 24641
imp 24642 89
all 24643
imp 24644 89
imp 24645 2591
all 24646
all 24647
+ 7534 2299
s 24649
* 24650 5
s 24651
= 752 24652
imp 24653 89
all 24654
imp 24655 89
* 1 24652
+ 24657 127
= 17 24658
imp 24659 89
all 24660
imp 24661 89
imp 24662 89
imp 24656 24663
imp 24664 89
imp 24665 89
imp 24648 24666
imp 24667 89
imp 24668 89
imp 262 24669
imp 24670 89
imp 24671 89
all 24672
imp 24673 89
imp 24674 89
all 24675
imp 24676 89
imp 24677 2851
imp 24678 89
imp 24679 89
all 24680
imp 24681 89
imp 24682 2859
imp 24683 89
imp 24684 89
imp 24640 24685
imp 24686 89
imp 24687 89
imp 24639 24688
imp 24689 89
imp 24690 89
all 24691
imp 24692 89
imp 24693 2877
imp 24694 89
imp 24695 89
imp 2555 24696
imp 24697 89
imp 24698 89
all 24699
imp 17311 1082
imp 24701 89
imp 24702 89
imp 262 24703
imp 24704 89
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
all 24709
imp 24710 89
imp 14139 18663
imp 24712 89
imp 24713 89
imp 262 24714
imp 24715 89
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
all 24720
imp 24721 89
imp 14301 20295
imp 24723 89
imp 24724 89
imp 262 24725
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
imp 1180 4865
all 24734
all 24735
imp 24736 2536
imp 24737 89
imp 24738 89
imp 262 24739
imp 24740 89
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
all 24745
imp 24746 89
imp 1180 4767
all 24748
all 24749
imp 24750 1367
imp 24751 89
imp 24752 89
imp 262 24753
imp 24754 89
imp 24755 89
all 24756
imp 24757 89
imp 24758 89
all 24759
imp 24760 89
= 2821 0
imp 2572 24762
imp 1415 24762
+ 14230 3219
= 184 24765
imp 24766 89
all 24767
imp 24768 89
imp 24769 2591
all 24770
all 24771
+ 13890 2761
s 24773
* 24774 5
s 24775
= 752 24776
imp 24777 89
all 24778
imp 24779 89
* 1 24776
+ 24781 127
= 17 24782
imp 24783 89
all 24784
imp 24785 89
imp 24786 89
imp 24780 24787
imp 24788 89
imp 24789 89
imp 24772 24790
imp 24791 89
imp 24792 89
imp 262 24793
imp 24794 89
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
imp 24801 2851
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 24806 2859
imp 24807 89
imp 24808 89
imp 24764 24809
imp 24810 89
imp 24811 89
imp 24763 24812
imp 24813 89
imp 24814 89
all 24815
imp 24816 89
imp 24817 2877
imp 24818 89
imp 24819 89
imp 14063 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 24761 24825
imp 24747 24826
imp 24733 24827
imp 20341 2591
all 24829
all 24830
imp 24831 20361
imp 24832 89
imp 24833 89
imp 262 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
imp 1292 10666
all 24843
all 24844
imp 24845 14200
imp 24846 89
imp 24847 89
imp 262 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 4868 1312
imp 24857 89
imp 24858 89
imp 262 24859
imp 24860 89
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
all 24865
imp 24866 89
+ 7176 1249
= 24868 0
imp 2572 24869
imp 1415 24869
+ 14379 4751
= 184 24872
imp 24873 89
all 24874
imp 24875 89
imp 24876 2591
all 24877
all 24878
s 24641
* 24880 5
s 24881
= 752 24882
imp 24883 89
all 24884
imp 24885 89
* 1 24882
+ 24887 127
= 17 24888
imp 24889 89
all 24890
imp 24891 89
imp 24892 89
imp 24886 24893
imp 24894 89
imp 24895 89
imp 24879 24896
imp 24897 89
imp 24898 89
imp 262 24899
imp 24900 89
imp 24901 89
all 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
imp 24907 2851
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
imp 24912 2859
imp 24913 89
imp 24914 89
imp 24871 24915
imp 24916 89
imp 24917 89
imp 24870 24918
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 24923 2877
imp 24924 89
imp 24925 89
imp 2555 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 24867 24931
imp 24856 24932
imp 24842 24933
all 24934
imp 20433 2591
all 24936
all 24937
imp 24938 20453
imp 24939 89
imp 24940 89
imp 262 24941
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 1011 10722
all 24950
all 24951
imp 24952 1082
imp 24953 89
imp 24954 89
imp 262 24955
imp 24956 89
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
= 2812 0
imp 2572 24964
imp 1415 24964
+ 14491 4849
= 184 24967
imp 24968 89
all 24969
imp 24970 89
imp 24971 2591
all 24972
all 24973
s 24765
* 24975 5
s 24976
= 752 24977
imp 24978 89
all 24979
imp 24980 89
* 1 24977
+ 24982 127
= 17 24983
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
imp 24981 24988
imp 24989 89
imp 24990 89
imp 24974 24991
imp 24992 89
imp 24993 89
imp 262 24994
imp 24995 89
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
all 25000
imp 25001 89
imp 25002 2851
imp 25003 89
imp 25004 89
all 25005
imp 25006 89
imp 25007 2859
imp 25008 89
imp 25009 89
imp 24966 25010
imp 25011 89
imp 25012 89
imp 24965 25013
imp 25014 89
imp 25015 89
all 25016
imp 25017 89
imp 25018 2877
imp 25019 89
imp 25020 89
imp 2555 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 21164 25026
imp 24963 25027
imp 24949 25028
all 25029
all 25030
spec 25031 17 4201
spec 24935 5 25032
spec 24828 1 25033
mp 24722 25034 4201
mp 24711 25035 4201
mp 20251 25036 4201
= 599 1344
= 22399 0
imp 2572 25039
imp 1415 25039
+ 14230 15299
= 184 25042
imp 25043 89
all 25044
imp 25045 89
imp 25046 2591
all 25047
all 25048
s 24495
* 25050 5
s 25051
= 752 25052
imp 25053 89
all 25054
imp 25055 89
* 1 25052
+ 25057 127
= 17 25058
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
imp 25056 25063
imp 25064 89
imp 25065 89
imp 25049 25066
imp 25067 89
imp 25068 89
imp 262 25069
imp 25070 89
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 25077 2851
imp 25078 89
imp 25079 89
all 25080
imp 25081 89
imp 25082 2859
imp 25083 89
imp 25084 89
imp 25041 25085
imp 25086 89
imp 25087 89
imp 25040 25088
imp 25089 89
imp 25090 89
all 25091
imp 25092 89
imp 15460 89
imp 207 25094
imp 25095 89
imp 25096 89
imp 2562 25097
imp 25098 89
imp 25099 89
imp 25093 25100
imp 25101 89
imp 25102 89
imp 25038 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
* 1 18
+ 142 25109
= 282 25110
* 5 2393
= 25112 0
imp 25113 24567
* 17 2606
= 64 25115
imp 25116 89
imp 24605 25117
imp 25118 89
imp 25119 89
all 25120
imp 25121 89
imp 25113 89
imp 25123 2619
imp 1782 25124
imp 25125 89
imp 25122 25126
imp 25127 89
imp 25128 89
imp 25114 25129
imp 25130 89
imp 25131 89
imp 24568 25132
imp 25133 89
imp 25134 89
all 25135
imp 25136 89
= 2558 25112
imp 25138 89
all 25139
imp 25140 89
= 25109 0
imp 25142 89
imp 25143 24622
imp 25144 89
imp 25145 89
imp 25141 25146
imp 25147 89
imp 25148 89
imp 25137 25149
imp 25150 89
imp 25151 89
imp 25111 25152
imp 25153 89
spec 25106 25109 4201
+ 282 25112
= 1 25156
imp 6021 860
all 25158
all 25159
s 23158
+ 25161 1
= 25162 6027
imp 25163 89
all 25164
imp 25165 89
+ 6032 23158
= 17 25167
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
imp 25166 25172
imp 25173 89
imp 25174 89
imp 25160 25175
imp 25176 89
imp 25177 89
imp 262 25178
imp 25179 89
imp 25180 89
all 25181
imp 25182 89
imp 25183 89
all 25184
imp 25185 89
= 4338 6027
imp 25187 89
all 25188
imp 25189 89
+ 6032 777
= 17 25191
imp 25192 89
all 25193
imp 25194 89
imp 25195 89
imp 25190 25196
imp 25197 89
imp 25198 89
imp 25160 25199
imp 25200 89
imp 25201 89
imp 262 25202
imp 25203 89
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 6021 1027
all 25211
all 25212
= 4505 6027
imp 25214 89
all 25215
imp 25216 89
+ 6032 810
= 17 25218
imp 25219 89
all 25220
imp 25221 89
imp 25222 89
imp 25217 25223
imp 25224 89
imp 25225 89
imp 25213 25226
imp 25227 89
imp 25228 89
imp 262 25229
imp 25230 89
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
all 25235
imp 25236 89
imp 25213 6065
imp 25238 89
imp 25239 89
imp 262 25240
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
= 599 1
imp 25248 25249
imp 25237 25250
imp 6021 1115
all 25252
all 25253
imp 25254 22689
imp 25255 89
imp 25256 89
imp 262 25257
imp 25258 89
imp 25259 89
all 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
imp 25254 6065
imp 25266 89
imp 25267 89
imp 262 25268
imp 25269 89
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 25276 119
imp 25265 25277
all 25278
imp 1268 1082
imp 25280 89
imp 25281 89
imp 262 25282
imp 25283 89
imp 25284 89
all 25285
imp 25286 89
imp 25287 89
all 25288
imp 25289 89
imp 1279 119
imp 25290 25291
all 25292
all 25293
spec 1098 17 4201
spec 25294 246 25295
spec 25279 282 25296
spec 25251 1727 25297
* 777 246
= 184 25299
imp 25300 89
all 25301
imp 25302 89
imp 25303 4865
all 25304
all 25305
* 599 246
s 25307
* 25308 5
s 25309
= 4338 25310
imp 25311 89
all 25312
imp 25313 89
* 1 25310
+ 25315 777
= 17 25316
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 25314 25321
imp 25322 89
imp 25323 89
imp 25306 25324
imp 25325 89
imp 25326 89
imp 262 25327
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
imp 25332 89
all 25333
imp 25334 89
imp 24845 3886
imp 25336 89
imp 25337 89
imp 262 25338
imp 25339 89
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
* 810 246
= 184 25347
imp 25348 89
all 25349
imp 25350 89
imp 25351 10666
all 25352
all 25353
* 606 246
s 25355
* 25356 5
s 25357
= 752 25358
imp 25359 89
all 25360
imp 25361 89
* 1 25358
+ 25363 127
= 17 25364
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 25362 25369
imp 25370 89
imp 25371 89
imp 25354 25372
imp 25373 89
imp 25374 89
imp 262 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 25383 25248
imp 25346 25384
* 1249 599
= 184 25386
imp 25387 89
all 25388
imp 25389 89
imp 25390 10722
all 25391
all 25392
* 777 142
s 25394
* 25395 5
s 25396
= 752 25397
imp 25398 89
all 25399
imp 25400 89
* 1 25397
+ 25402 127
= 17 25403
imp 25404 89
all 25405
imp 25406 89
imp 25407 89
imp 25401 25408
imp 25409 89
imp 25410 89
imp 25393 25411
imp 25412 89
imp 25413 89
imp 262 25414
imp 25415 89
imp 25416 89
all 25417
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
imp 25422 1129
imp 10736 25423
all 25424
imp 4334 14184
all 25426
all 25427
= 2523 4341
imp 25429 89
all 25430
imp 25431 89
+ 4346 282
= 17 25433
imp 25434 89
all 25435
imp 25436 89
imp 25437 89
imp 25432 25438
imp 25439 89
imp 25440 89
imp 25428 25441
imp 25442 89
imp 25443 89
imp 262 25444
imp 25445 89
imp 25446 89
all 25447
imp 25448 89
imp 25449 89
all 25450
imp 25451 89
imp 15842 14184
all 25453
all 25454
imp 25455 15863
imp 25456 89
imp 25457 89
imp 262 25458
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
imp 25463 89
all 25464
imp 25465 89
imp 25466 875
imp 25452 25467
all 25468
all 25469
imp 18217 2536
imp 25471 89
imp 25472 89
imp 262 25473
imp 25474 89
imp 25475 89
all 25476
imp 25477 89
imp 25478 89
all 25479
imp 25480 89
imp 2483 14346
all 25482
all 25483
imp 25484 2504
imp 25485 89
imp 25486 89
imp 262 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
imp 25492 89
all 25493
imp 25494 89
imp 25495 875
imp 25481 25496
all 25497
all 25498
all 25499
spec 2553 2299 4201
spec 25500 127 25501
spec 25470 17 25502
spec 25425 246 25503
spec 25385 282 25504
mp 24747 25505 4201
imp 598 10666
all 25507
all 25508
= 4505 3837
imp 25510 89
all 25511
imp 25512 89
+ 3842 810
= 17 25514
imp 25515 89
all 25516
imp 25517 89
imp 25518 89
imp 25513 25519
imp 25520 89
imp 25521 89
imp 25509 25522
imp 25523 89
imp 25524 89
imp 262 25525
imp 25526 89
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
all 25531
imp 25532 89
subst 25533 599 6077 4201 4201
mp 25335 25506 25534
mp 25210 25298 25535
imp 1797 860
all 25537
all 25538
imp 25539 19605
imp 25540 89
imp 25541 89
imp 262 25542
imp 25543 89
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
all 25548
imp 25549 89
imp 1797 1027
all 25551
all 25552
imp 25553 1816
imp 25554 89
imp 25555 89
imp 262 25556
imp 25557 89
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
s 10180
+ 25565 1
= 25566 6027
imp 25567 89
all 25568
imp 25569 89
+ 6032 10180
= 17 25571
imp 25572 89
all 25573
imp 25574 89
imp 25575 89
imp 25570 25576
imp 25577 89
imp 25578 89
imp 25213 25579
imp 25580 89
imp 25581 89
imp 262 25582
imp 25583 89
imp 25584 89
all 25585
imp 25586 89
imp 25587 89
all 25588
imp 25589 89
imp 25564 25590
s 8647
+ 25592 1
= 25593 889
imp 25594 89
all 25595
imp 25596 89
+ 894 8647
= 17 25598
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
imp 25597 25603
imp 25604 89
imp 25605 89
imp 15298 25606
imp 25607 89
imp 25608 89
imp 262 25609
imp 25610 89
imp 25611 89
all 25612
imp 25613 89
imp 25614 89
all 25615
imp 25616 89
imp 1129 25617
all 25618
spec 917 17 4201
spec 25619 51 25620
spec 25591 17 25621
spec 1827 17 4201
mp 25550 25622 25623
mp 25186 25536 25624
subst 19356 282 1727 25625 19880
+ 1 25112
= 6519 25627
imp 6021 952
all 25629
all 25630
* 142 142
s 25632
+ 25633 1
= 25634 6027
imp 25635 89
all 25636
imp 25637 89
+ 6032 25632
= 17 25639
imp 25640 89
all 25641
imp 25642 89
imp 25643 89
imp 25638 25644
imp 25645 89
imp 25646 89
imp 25631 25647
imp 25648 89
imp 25649 89
imp 262 25650
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
imp 25655 89
all 25656
imp 25657 89
= 3326 6027
imp 25659 89
all 25660
imp 25661 89
+ 6032 606
= 17 25663
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
imp 25662 25668
imp 25669 89
imp 25670 89
imp 25631 25671
imp 25672 89
imp 25673 89
imp 262 25674
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
imp 25679 89
all 25680
imp 25681 89
imp 25160 6065
imp 25683 89
imp 25684 89
imp 262 25685
imp 25686 89
imp 25687 89
all 25688
imp 25689 89
imp 25690 89
all 25691
imp 25692 89
imp 25693 12342
imp 25210 25694
imp 25213 22689
imp 25696 89
imp 25697 89
imp 262 25698
imp 25699 89
imp 25700 89
all 25701
imp 25702 89
imp 25703 89
all 25704
imp 25705 89
imp 25248 119
imp 25706 25707
all 25708
imp 1213 1082
imp 25710 89
imp 25711 89
imp 262 25712
imp 25713 89
imp 25714 89
all 25715
imp 25716 89
imp 25717 89
all 25718
imp 25719 89
imp 1224 119
imp 25720 25721
all 25722
all 25723
spec 1098 5 4201
spec 25724 246 25725
spec 25709 142 25726
spec 25695 427 25727
imp 25303 4767
all 25729
all 25730
= 3326 25310
imp 25732 89
all 25733
imp 25734 89
+ 25315 606
= 17 25736
imp 25737 89
all 25738
imp 25739 89
imp 25740 89
imp 25735 25741
imp 25742 89
imp 25743 89
imp 25731 25744
imp 25745 89
imp 25746 89
imp 262 25747
imp 25748 89
imp 25749 89
all 25750
imp 25751 89
imp 25752 89
all 25753
imp 25754 89
imp 24750 1199
imp 25756 89
imp 25757 89
imp 262 25758
imp 25759 89
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
all 25764
imp 25765 89
imp 4868 16088
imp 25767 89
imp 25768 89
imp 262 25769
imp 25770 89
imp 25771 89
all 25772
imp 25773 89
imp 25774 89
all 25775
imp 25776 89
imp 25351 4865
all 25778
all 25779
imp 25780 25372
imp 25781 89
imp 25782 89
imp 262 25783
imp 25784 89
imp 25785 89
all 25786
imp 25787 89
imp 25788 89
all 25789
imp 25790 89
imp 25791 25693
imp 25777 25792
imp 10669 3370
imp 25794 89
imp 25795 89
imp 262 25796
imp 25797 89
imp 25798 89
all 25799
imp 25800 89
imp 25801 89
all 25802
imp 25803 89
imp 25390 10666
all 25805
all 25806
imp 25807 25411
imp 25808 89
imp 25809 89
imp 262 25810
imp 25811 89
imp 25812 89
all 25813
imp 25814 89
imp 25815 89
all 25816
imp 25817 89
imp 25818 1541
imp 25804 25819
all 25820
imp 4334 10722
all 25822
all 25823
imp 25824 25441
imp 25825 89
imp 25826 89
imp 262 25827
imp 25828 89
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
imp 15842 10722
all 25836
all 25837
imp 25838 15863
imp 25839 89
imp 25840 89
imp 262 25841
imp 25842 89
imp 25843 89
all 25844
imp 25845 89
imp 25846 89
all 25847
imp 25848 89
imp 25849 875
imp 25835 25850
all 25851
all 25852
imp 18079 2536
imp 25854 89
imp 25855 89
imp 262 25856
imp 25857 89
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
imp 2483 14184
all 25865
all 25866
imp 25867 2504
imp 25868 89
imp 25869 89
imp 262 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
imp 25878 875
imp 25864 25879
all 25880
all 25881
all 25882
spec 2553 2811 4201
spec 25883 127 25884
spec 25853 5 25885
spec 25821 246 25886
spec 25793 142 25887
mp 25766 25888 4201
imp 598 4865
all 25890
all 25891
= 4338 3837
imp 25893 89
all 25894
imp 25895 89
+ 3842 777
= 17 25897
imp 25898 89
all 25899
imp 25900 89
imp 25901 89
imp 25896 25902
imp 25903 89
imp 25904 89
imp 25892 25905
imp 25906 89
imp 25907 89
imp 262 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
all 25914
imp 25915 89
subst 25916 599 6077 4201 4201
mp 25755 25889 25917
mp 25682 25728 25918
imp 1797 952
all 25920
all 25921
imp 25922 13697
imp 25923 89
imp 25924 89
imp 262 25925
imp 25926 89
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
imp 25539 1816
imp 25934 89
imp 25935 89
imp 262 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
all 25942
imp 25943 89
= 886 6027
imp 25945 89
all 25946
imp 25947 89
+ 6032 884
= 17 25949
imp 25950 89
all 25951
imp 25952 89
imp 25953 89
imp 25948 25954
imp 25955 89
imp 25956 89
imp 25160 25957
imp 25958 89
imp 25959 89
imp 262 25960
imp 25961 89
imp 25962 89
all 25963
imp 25964 89
imp 25965 89
all 25966
imp 25967 89
imp 25944 25968
= 25566 889
imp 25970 89
all 25971
imp 25972 89
+ 894 10180
= 17 25974
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
imp 25973 25979
imp 25980 89
imp 25981 89
imp 15327 25982
imp 25983 89
imp 25984 89
imp 262 25985
imp 25986 89
imp 25987 89
all 25988
imp 25989 89
imp 25990 89
all 25991
imp 25992 89
imp 1541 25993
all 25994
spec 917 5 4201
spec 25995 51 25996
spec 25969 5 25997
spec 1827 5 4201
mp 25933 25998 25999
mp 25658 25919 26000
subst 11121 142 427 26001 15173
* 5 42
+ 1727 26003
= 6277 26004
subst 1520 17 8 4201 18455
* 18 18
= 26007 1
+ 64 427
+ 64 26009
+ 6277 26010
+ 8 5
* 1 26012
+ 427 26013
+ 18 17
* 5 26015
+ 1727 26016
= 1 26017
= 26017 1
+ 6277 9392
+ 427 26020
+ 427 23935
+ 1727 26022
= 26023 1
+ 427 9392
+ 6277 26025
+ 1727 23935
+ 427 26027
= 26028 1604
= 26027 1
+ 427 64
+ 64 26031
+ 1727 9383
+ 9383 26033
= 26034 9415
= 1728 6854
spec 15 427 4201
spec 26036 64 26037
refl 26032
law 26039
subst 26035 26031 26009 26038 26040
+ 1727 9415
+ 9383 1728
= 26042 26043
spec 6524 64 6525
spec 26044 64 26045
subst 26030 26032 26010 26041 26046
refl 26026
law 26048
subst 26029 26025 26010 26047 26049
+ 1727 1604
+ 427 1728
= 26051 26052
spec 6524 6277 6525
spec 26053 9392 26054
subst 26024 26026 26011 26050 26055
= 26017 1728
= 26016 1
+ 1 6376
* 1 26059
+ 5 6382
* 5 26061
= 26062 1
* 1 6376
+ 6277 26064
* 5 6382
+ 427 26066
= 26067 1604
* 5 25
+ 9383 59
= 26069 26070
spec 73 5 6295
spec 26071 5 26072
refl 26065
law 26074
subst 26068 26064 9392 26073 26075
* 5 8
+ 427 59
= 26077 26078
spec 73 1 6295
spec 26079 6376 26080
subst 26063 26065 26020 26076 26081
= 26016 59
= 26015 1
+ 13 5
+ 13072 1
= 26086 31
spec 22 5 6916
spec 26087 5 26088
= 26015 42
spec 6399 1 6400
refl 26012
law 26092
subst 26090 8 13 26091 26093
subst 26084 26085 26059 26089 26094
refl 26013
law 26096
subst 26083 26012 26059 26095 26097
subst 26058 26060 26020 26082 26098
refl 26014
law 26100
subst 26057 26013 26020 26099 26101
subst 26019 26021 26011 26056 26102
subst 26018 26014 26011 26103 26101
* 13 13
* 13072 13072
= 26106 1
+ 6277 64
+ 26108 26009
+ 427 9383
+ 26110 1
+ 427 9415
= 26111 26112
+ 1727 5
+ 26114 1
+ 1727 8
= 26115 26116
all 26117
spec 23 6277 4201
spec 26118 64 26119
spec 26113 26009 26120
* 1 13
* 5 13
+ 26122 26123
* 5 13072
* 17 13072
+ 26125 26126
= 26127 1
+ 26108 26123
+ 26110 26126
= 26130 26111
= 26126 1
+ 59 427
+ 69 1727
= 26134 6854
refl 26133
law 26136
subst 26135 59 64 23963 26137
spec 72 5 23973
subst 26132 26133 26009 26138 26139
refl 26129
law 26141
subst 26131 26123 26009 26140 26142
+ 1 26126
= 26127 26144
spec 26079 5 26080
refl 26124
law 26147
subst 26145 26122 26108 26146 26148
subst 26128 26129 26109 26143 26149
* 13072 1
+ 59 70
= 26151 26152
spec 79 5 9399
spec 26153 13 26154
subst 26107 26124 26109 26150 26155
subst 26107 26109 26011 26121 26156
* 13 8
* 13072 18
= 26159 26151
refl 26158
law 26161
subst 26160 8 13 26091 26162
= 26007 25109
* 8 8
refl 26165
law 26166
subst 26164 8 13 26091 26167
subst 26008 26158 26105 26163 26168
subst 26008 26105 26011 26157 26169
subst 26008 26011 26014 26104 26170
subst 26005 8 17 26006 26171
subst 25628 427 142 26002 26172
subst 25157 1727 282 25626 26173
mp 25111 4201 26174
= 25115 0
imp 26176 1415
* 127 2685
= 64 26178
imp 26179 89
imp 2701 26180
imp 26181 89
imp 26182 89
all 26183
imp 26184 89
imp 26176 89
imp 26186 2619
imp 1782 26187
imp 26188 89
imp 26185 26189
imp 26190 89
imp 26191 89
imp 26177 26192
imp 26193 89
imp 26194 89
imp 2684 26195
imp 26196 89
imp 26197 89
all 26198
imp 26199 89
+ 2399 606
+ 26201 51
+ 24637 51
= 26203 1
+ 606 13871
+ 51 26205
= 1 24566
= 24566 1
+ 13871 4325
+ 15093 4487
= 26210 1
+ 606 810
+ 51 26212
+ 777 26213
+ 777 1249
+ 51 26215
+ 810 26216
= 26217 1
+ 777 26212
+ 51 26219
+ 810 26215
+ 51 26221
= 26222 319
+ 810 16336
+ 777 3142
= 26224 26225
+ 1249 8
+ 5 3212
= 26227 26228
all 26229
spec 34 777 4201
spec 26230 606 26231
spec 26226 810 26232
refl 26220
law 26234
subst 26223 26219 26205 26233 26235
+ 810 319
= 26237 21803
spec 26230 51 26231
spec 26238 26212 26239
subst 26218 26220 26206 26236 26240
+ 810 4325
+ 777 26242
+ 1249 4487
+ 810 26244
= 26245 3142
= 26244 1
+ 810 606
+ 51 26248
+ 1249 777
+ 51 26250
= 26251 319
+ 1 1249
= 3212 26253
spec 15 810 4201
spec 26254 606 26255
refl 26249
law 26257
subst 26252 26248 26212 26256 26258
spec 16352 606 16353
subst 26247 26249 26213 26259 26260
refl 26243
law 26262
subst 26246 26242 26213 26261 26263
+ 15093 1
+ 810 3212
= 26265 26266
+ 13869 1
= 26268 26227
all 26269
spec 23 777 4201
spec 26270 810 26271
spec 26267 4325 26272
subst 26211 26243 26214 26264 26273
subst 26211 26214 26206 26241 26274
+ 13871 1296
+ 15093 2725
= 26277 26265
refl 26276
law 26279
subst 26278 1296 4325 16417 26280
+ 1 2725
= 24566 26282
spec 26254 777 26255
refl 24491
law 26285
subst 26283 2399 13871 26284 26286
subst 26208 26276 26209 26281 26287
subst 26208 26209 26206 26275 26288
subst 26207 24491 26206 26289 26286
+ 26205 51
+ 777 15093
+ 26292 51
= 26293 1
+ 51 13871
+ 606 26295
spec 16431 13871 16437
+ 13871 51
+ 606 26298
+ 777 16439
= 26300 16336
= 16439 1
+ 777 4620
spec 26238 810 26239
+ 777 4277
= 16447 3142
spec 26254 51 26255
refl 26305
law 26308
subst 26306 4277 4620 26307 26309
spec 26267 51 26272
subst 26302 26305 26303 26310 26311
subst 26302 26303 26295 26304 26312
refl 26299
law 26314
subst 26301 26298 26295 26313 26315
+ 26292 1
+ 777 26265
= 26317 26318
spec 16464 13871 16465
spec 26319 51 26320
subst 26294 26299 26296 26316 26321
subst 26294 26296 26206 26297 26322
= 26203 6274
= 24637 1
= 15094 1
+ 777 26248
+ 810 26250
= 26328 3142
refl 26327
law 26330
subst 26329 26248 26212 26256 26331
spec 26267 606 26272
subst 26326 26327 26219 26332 26333
subst 26326 26219 26205 26233 26334
= 24637 16397
refl 26201
law 26337
subst 26336 2399 13871 26284 26338
subst 26325 13872 26205 26335 26339
refl 26202
law 26341
subst 26324 26201 26205 26340 26342
subst 26204 26291 26206 26323 26343
subst 26204 26206 24491 26290 26344
+ 2821 51
= 26346 0
imp 2572 26347
imp 26176 26347
+ 24765 51
= 184 26350
imp 26351 89
all 26352
imp 26353 89
imp 26354 2591
all 26355
all 26356
+ 24773 51
s 26358
* 26359 5
s 26360
= 752 26361
imp 26362 89
all 26363
imp 26364 89
* 1 26361
+ 26366 127
= 17 26367
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
imp 26365 26372
imp 26373 89
imp 26374 89
imp 26357 26375
imp 26376 89
imp 26377 89
imp 262 26378
imp 26379 89
imp 26380 89
all 26381
imp 26382 89
imp 26383 89
all 26384
imp 26385 89
imp 26386 26180
imp 26387 89
imp 26388 89
all 26389
imp 26390 89
imp 26391 26189
imp 26392 89
imp 26393 89
imp 26349 26394
imp 26395 89
imp 26396 89
imp 26348 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
= 2606 0
imp 26403 2573
= 64 2685
imp 26405 89
imp 2605 26406
imp 26407 89
imp 26408 89
all 26409
imp 26410 89
imp 26403 89
imp 26412 2619
imp 1782 26413
imp 26414 89
imp 26411 26415
imp 26416 89
imp 26417 89
imp 26404 26418
imp 26419 89
imp 26420 89
imp 2574 26421
imp 26422 89
imp 26423 89
all 26424
imp 2686 2573
imp 2605 2704
imp 26427 89
imp 26428 89
all 26429
imp 26430 89
imp 26431 2713
imp 26432 89
imp 26433 89
imp 26426 26434
imp 26435 89
imp 26436 89
imp 2574 26437
imp 26438 89
imp 26439 89
all 26440
imp 26441 89
imp 15290 26442
imp 2562 26443
imp 17234 26444
= 282 8
imp 17951 2573
+ 606 127
= 64 26448
imp 26449 89
imp 2605 26450
imp 26451 89
imp 26452 89
all 26453
imp 26454 89
imp 17951 89
imp 26456 2619
imp 1782 26457
imp 26458 89
imp 26455 26459
imp 26460 89
imp 26461 89
imp 26447 26462
imp 26463 89
imp 26464 89
imp 2574 26465
imp 26466 89
imp 26467 89
all 26468
imp 26469 89
imp 2568 26470
imp 2562 26471
imp 26446 26472
all 26473
spec 2638 127 4201
spec 26474 17 26475
spec 26445 5 26476
mp 15285 26477 4201
mp 15603 26478 4201
mp 7405 26479 4201
+ 24868 51
= 26481 0
imp 2572 26482
= 26178 0
imp 26484 26482
+ 24872 51
= 184 26486
imp 26487 89
all 26488
imp 26489 89
imp 26490 2591
all 26491
all 26492
+ 24641 51
s 26494
* 26495 5
s 26496
= 752 26497
imp 26498 89
all 26499
imp 26500 89
* 1 26497
+ 26502 127
= 17 26503
imp 26504 89
all 26505
imp 26506 89
imp 26507 89
imp 26501 26508
imp 26509 89
imp 26510 89
imp 26493 26511
imp 26512 89
imp 26513 89
imp 262 26514
imp 26515 89
imp 26516 89
all 26517
imp 26518 89
imp 26519 89
all 26520
imp 26521 89
* 142 2702
= 64 26523
imp 26524 89
imp 26522 26525
imp 26526 89
imp 26527 89
all 26528
imp 26529 89
imp 26484 89
imp 26531 2619
imp 1782 26532
imp 26533 89
imp 26530 26534
imp 26535 89
imp 26536 89
imp 26485 26537
imp 26538 89
imp 26539 89
imp 26483 26540
imp 26541 89
imp 26542 89
all 26543
imp 26544 89
= 2436 26178
imp 26546 89
imp 26386 26547
imp 26548 89
imp 26549 89
all 26550
imp 26551 89
imp 26186 7309
imp 1782 26553
imp 26554 89
imp 26552 26555
imp 26556 89
imp 26557 89
imp 26349 26558
imp 26559 89
imp 26560 89
imp 26348 26561
imp 26562 89
spec 26543 59 4201
imp 1233 24762
= 1379 127
imp 26566 89
imp 24801 26567
imp 26568 89
imp 26569 89
all 26570
imp 26571 89
imp 1234 2568
imp 1782 26573
imp 26574 89
imp 26572 26575
imp 26576 89
imp 26577 89
imp 26565 26578
imp 26579 89
imp 26580 89
imp 24763 26581
imp 26582 89
imp 1350 24869
= 1058 142
imp 26585 89
imp 24907 26586
imp 26587 89
imp 26588 89
all 26589
imp 26590 89
imp 1387 7405
imp 1782 26592
imp 26593 89
imp 26591 26594
imp 26595 89
imp 26596 89
imp 26584 26597
imp 26598 89
imp 26599 89
imp 24870 26600
imp 26601 89
= 7431 26523
imp 26603 89
imp 26522 26604
imp 26605 89
imp 26606 89
all 26607
imp 26608 89
imp 26531 7443
imp 1782 26610
imp 26611 89
imp 26609 26612
imp 26613 89
imp 26614 89
imp 26485 26615
imp 26616 89
imp 26617 89
imp 26483 26618
imp 26619 89
imp 26439 26620
imp 26602 26621
imp 2710 26622
imp 1387 26623
imp 1793 26624
imp 7173 89
imp 2290 24964
= 1379 282
imp 26628 89
imp 25002 26629
imp 26630 89
imp 26631 89
all 26632
imp 26633 89
imp 2291 2568
imp 1782 26635
imp 26636 89
imp 26634 26637
imp 26638 89
imp 26639 89
imp 26627 26640
imp 26641 89
imp 26642 89
imp 24965 26643
imp 26644 89
imp 7173 2573
= 64 2407
imp 26647 89
imp 2605 26648
imp 26649 89
imp 26650 89
all 26651
imp 26652 89
imp 26626 2619
imp 1782 26654
imp 26655 89
imp 26653 26656
imp 26657 89
imp 26658 89
imp 26646 26659
imp 26660 89
imp 26661 89
imp 2574 26662
imp 26663 89
+ 2812 51
= 26665 0
imp 2572 26666
= 26523 0
imp 26668 26666
+ 24967 51
= 184 26670
imp 26671 89
all 26672
imp 26673 89
imp 26674 2591
all 26675
all 26676
s 26350
* 26678 5
s 26679
= 752 26680
imp 26681 89
all 26682
imp 26683 89
* 1 26680
+ 26685 127
= 17 26686
imp 26687 89
all 26688
imp 26689 89
imp 26690 89
imp 26684 26691
imp 26692 89
imp 26693 89
imp 26677 26694
imp 26695 89
imp 26696 89
imp 262 26697
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
= 2436 22557
imp 26706 89
imp 26705 26707
imp 26708 89
imp 26709 89
all 26710
imp 26711 89
imp 26668 89
imp 26713 7309
imp 1782 26714
imp 26715 89
imp 26712 26716
imp 26717 89
imp 26718 89
imp 26669 26719
imp 26720 89
imp 26721 89
imp 26667 26722
imp 26723 89
imp 26664 26724
imp 26645 26725
imp 26626 26726
imp 2291 26727
imp 1793 26728
all 26729
imp 7244 89
= 24649 0
imp 2572 26732
imp 2288 26732
+ 14168 10706
+ 26735 10650
= 184 26736
imp 26737 89
all 26738
imp 26739 89
imp 26740 2591
all 26741
all 26742
s 24872
* 26744 5
s 26745
= 752 26746
imp 26747 89
all 26748
imp 26749 89
* 1 26746
+ 26751 127
= 17 26752
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
imp 26750 26757
imp 26758 89
imp 26759 89
imp 26743 26760
imp 26761 89
imp 26762 89
imp 262 26763
imp 26764 89
imp 26765 89
all 26766
imp 26767 89
imp 26768 89
all 26769
imp 26770 89
imp 26771 2331
imp 26772 89
imp 26773 89
all 26774
imp 26775 89
imp 26776 7886
imp 26777 89
imp 26778 89
imp 26734 26779
imp 26780 89
imp 26781 89
imp 26733 26782
imp 26783 89
imp 7244 1233
= 64 7529
imp 26786 89
imp 2664 26787
imp 26788 89
imp 26789 89
all 26790
imp 26791 89
imp 26731 2619
imp 1782 26793
imp 26794 89
imp 26792 26795
imp 26796 89
imp 26797 89
imp 26785 26798
imp 26799 89
imp 26800 89
imp 2650 26801
imp 26802 89
+ 24649 17
= 26804 0
imp 2572 26805
imp 22630 26805
+ 26736 777
= 184 26808
imp 26809 89
all 26810
imp 26811 89
imp 26812 2591
all 26813
all 26814
+ 24872 599
s 26816
* 26817 5
s 26818
= 752 26819
imp 26820 89
all 26821
imp 26822 89
* 1 26819
+ 26824 127
= 17 26825
imp 26826 89
all 26827
imp 26828 89
imp 26829 89
imp 26823 26830
imp 26831 89
imp 26832 89
imp 26815 26833
imp 26834 89
imp 26835 89
imp 262 26836
imp 26837 89
imp 26838 89
all 26839
imp 26840 89
imp 26841 89
all 26842
imp 26843 89
= 2436 22563
imp 26845 89
imp 26844 26846
imp 26847 89
imp 26848 89
all 26849
imp 26850 89
imp 22631 7309
imp 1782 26852
imp 26853 89
imp 26851 26854
imp 26855 89
imp 26856 89
imp 26807 26857
imp 26858 89
imp 26859 89
imp 26806 26860
imp 26861 89
imp 26803 26862
imp 26784 26863
imp 26731 26864
imp 2289 26865
imp 1793 26866
all 26867
all 26868
imp 7530 89
= 1379 606
imp 26871 89
imp 3398 26872
imp 26873 89
imp 26874 89
all 26875
imp 26876 89
imp 3304 2568
imp 1782 26878
imp 26879 89
imp 26877 26880
imp 26881 89
imp 26882 89
imp 3898 26883
imp 26884 89
imp 26885 89
imp 3382 26886
imp 26887 89
imp 7530 1233
= 64 2399
imp 26890 89
imp 2664 26891
imp 26892 89
imp 26893 89
all 26894
imp 26895 89
imp 26870 2619
imp 1782 26897
imp 26898 89
imp 26896 26899
imp 26900 89
imp 26901 89
imp 26889 26902
imp 26903 89
imp 26904 89
imp 2650 26905
imp 26906 89
imp 22564 2394
= 2436 22603
imp 26909 89
imp 7781 26910
imp 26911 89
imp 26912 89
all 26913
imp 26914 89
imp 22611 7309
imp 1782 26916
imp 26917 89
imp 26915 26918
imp 26919 89
imp 26920 89
imp 26908 26921
imp 26922 89
imp 26923 89
imp 7765 26924
imp 26925 89
imp 26907 26926
imp 26888 26927
imp 26870 26928
imp 3304 26929
imp 1793 26930
all 26931
all 26932
all 26933
imp 3398 17616
imp 26935 89
imp 26936 89
all 26937
imp 26938 89
imp 26939 23510
imp 26940 89
imp 26941 89
imp 3384 26942
imp 26943 89
imp 26944 89
imp 3382 26945
imp 26946 89
= 12353 0
imp 26948 2394
* 777 282
= 2436 26950
imp 26951 89
imp 7781 26952
imp 26953 89
imp 26954 89
all 26955
imp 26956 89
imp 26948 89
imp 26958 7309
imp 1782 26959
imp 26960 89
imp 26957 26961
imp 26962 89
imp 26963 89
imp 26949 26964
imp 26965 89
imp 26966 89
imp 7765 26967
imp 26968 89
imp 7846 26969
imp 26947 26970
imp 2291 26971
imp 3406 26972
imp 1793 26973
all 26974
all 26975
all 26976
all 26977
spec 7920 17 7921
spec 26978 2606 26979
spec 26934 2821 26980
spec 26869 51 26981
spec 26730 5 26982
spec 26625 1 26983
mp 1793 26984 4201
mp 1234 26985 4201
= 0 2606
= 319 2685
imp 26988 89
all 26989
imp 26990 89
spec 5535 2606 5536
= 143 2685
imp 26993 89
all 26994
imp 26995 89
imp 13219 332
imp 3654 26997
spec 11845 127 11846
spec 26998 2606 26999
subst 8981 127 0 4201 21176
subst 2618 0 127 27001 15175
mp 15289 4201 27002
intro 27003
mp 1350 27004 12475
intro 27005
mp 12467 12474 27006
mp 447 27000 27007
= 3488 2606
spec 26994 142 4201
= 1 2685
refl 2606
law 27012
subst 27011 2606 3488 8040 27013
mp 27009 27010 27014
intro 27015
mp 26996 27008 27016
mp 26991 26992 27017
subst 27011 2606 0 4201 27013
mp 26987 27018 27019
intro 27020
mp 26412 26986 27021
mp 26583 27022 4201
mp 26423 27023 4201
mp 26563 26564 27024
intro 27025
mp 26545 4201 27026
intro 27027
gen 27028
mp 26425 26480 27029
intro 27030
dne 27031
mp 26402 4201 27032
intro 27033
gen 27034
mp 24692 4201 27035
intro 27036
dne 27037
subst 26200 26202 24491 26345 27038
mp 25137 4201 27039
= 2558 69
imp 27041 89
all 27042
imp 27043 89
imp 15603 27044
all 27045
spec 352 2557 4201
spec 27046 1 27047
spec 27045 18 27048
mp 2562 27049 4201
mp 25141 4201 27050
= 0 25109
= 319 25112
imp 27053 89
all 27054
imp 27055 89
spec 5535 25109 5536
= 319 2393
imp 27058 89
all 27059
imp 27060 89
spec 339 1 4201
spec 338 18 27062
mp 332 27063 13643
= 0 18
imp 27065 89
= 2 2393
imp 27067 89
all 27068
imp 27069 89
spec 5566 18 5567
spec 112 18 4201
mp 27070 27071 27072
= 18 0
spec 5535 18 5536
= 25 2393
imp 27076 89
all 27077
imp 27078 89
imp 136 332
imp 580 27080
spec 11845 5 11846
spec 27081 18 27082
= 0 5
imp 27084 89
= 2 17
imp 27086 89
all 27087
imp 27088 89
spec 5566 5 5567
spec 112 5 4201
mp 27089 27090 27091
subst 2618 0 5 19448 15175
mp 2567 4201 27093
intro 27094
subst 206 0 5 4201 5572
mp 1415 27095 27096
intro 27097
mp 27085 27092 27098
mp 328 27083 27099
= 13072 18
spec 27077 17 4201
= 1 2393
refl 18
law 27104
subst 27103 18 13072 13082 27105
mp 27101 27102 27106
intro 27107
mp 27079 27100 27108
mp 27061 27075 27109
subst 27103 18 0 4201 27105
mp 27065 27110 27111
intro 27112
subst 206 0 18 4201 5572
mp 27074 27113 27114
intro 27115
mp 27066 27073 27116
mp 27061 27064 27117
mp 27056 27057 27118
= 1 25112
refl 25109
law 27121
subst 27120 25109 0 4201 27122
mp 27052 27119 27123
intro 27124
mp 25143 4201 27125
imp 2619 7443
imp 7405 27127
imp 1793 27128
spec 24274 5 24275
spec 27129 5 27130
mp 1793 27131 4201
mp 2568 27132 4201
mp 2568 27133 4201
subst 2619 427 142 26002 27134
mp 2649 27126 27135
intro 27136
mp 25145 27051 27137
intro 27138
mp 25148 27040 27139
intro 27140
mp 25151 26175 27141
intro 27142
mp 25154 25155 27143
intro 27144
intro 27145
mp 2568 27146 16557
intro 27147
mp 207 27148 16565
intro 27149
mp 2873 27150 16573
intro 27151
mp 2562 27152 16581
intro 27153
mp 24694 4201 16586
intro 27155
dne 27156
mp 2876 27154 27157
intro 27158
mp 24693 4201 4201
intro 27160
intro 27161
mp 24694 4201 27162
intro 27163
dne 27164
mp 24693 27159 27165
intro 27166
mp 24695 4201 4201
intro 27168
intro 27169
mp 24697 4201 27170
intro 27171
dne 27172
mp 24695 27167 27173
intro 27174
mp 24697 4201 16610
intro 27176
dne 27177
mp 2555 27175 27178
intro 27179
mp 24698 27180 4201
mp 25108 4201 27181
intro 27182
gen 27183
mp 24700 25037 27184
intro 27185
dne 27186
mp 24636 4201 27187
intro 27188
gen 27189
mp 24563 24564 27190
intro 27191
dne 27192
mp 24561 4201 27193
intro 27194
gen 27195
mp 24471 24490 27196
intro 27197
dne 27198
intro 27199
mp 24323 4201 4201
intro 27201
intro 27202
mp 24325 4201 27203
intro 27204
dne 27205
mp 24323 27200 27206
intro 27207
mp 24322 4201 4201
intro 27209
intro 27210
mp 24325 4201 27211
intro 27212
dne 27213
mp 24322 27208 27214
intro 27215
mp 24326 27216 4201
mp 24455 4201 27217
intro 27218
gen 27219
mp 24328 24383 27220
intro 27221
dne 27222
intro 27223
intro 27224
intro 27225
gen 27226
gen 27227
gen 27228
intro 27229
gen 27230
mp 22459 24311 27231
intro 27232
intro 27233
intro 27234
intro 27235
intro 27236
intro 27237
gen 27238
gen 27239
gen 27240
gen 27241
gen 27242
mp 2903 22372 27243
intro 27244
imp 26425 89
* 1 4093
= 27247 2606
imp 27248 89
imp 2605 27249
imp 27250 89
imp 27251 89
all 27252
imp 27253 89
= 2563 4093
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
imp 2614 27259
imp 1782 27260
imp 27261 89
imp 27254 27262
imp 27263 89
imp 27264 89
imp 2575 27265
imp 27266 89
imp 27267 89
imp 2574 27268
imp 27269 89
spec 26424 4094 4201
spec 196 51 4201
imp 1652 1652
imp 1782 27273
imp 123 1652
imp 1669 27275
all 27276
spec 140 246 4201
spec 27277 246 27278
spec 27274 51 27279
mp 1782 27280 11457
mp 2572 27281 4201
mp 2572 27272 27282
intro 27283
dne 27284
intro 27285
mp 2574 4201 27286
= 0 2393
= 319 2606
imp 27289 89
all 27290
imp 27291 89
spec 5535 2393 5536
* 246 4094
= 1 2606
= 2606 1
+ 17 18
+ 127 128
* 246 4093
= 27298 27299
= 1 5417
refl 2558
law 27302
subst 27301 2558 5 4201 27303
subst 1767 5 2558 27304 11167
+ 127 5417
+ 127 27306
= 27307 1
+ 1 6382
+ 1 27309
+ 1 27310
+ 1 27311
= 1 27299
= 27299 1
+ 1 42
* 5069 27315
+ 5 3606
* 5069 27317
= 27318 1
+ 27315 27315
+ 27317 27317
= 27321 1
+ 42 27315
+ 1 27323
+ 3606 27317
+ 5 27325
= 27326 8
= 27325 1
+ 17 27315
+ 1 27329
+ 127 27317
+ 5 27331
= 27332 8
= 27331 1
+ 17 42
+ 1 27335
+ 127 3606
+ 5 27337
= 27338 8
spec 5212 1 5213
spec 6391 17 27340
refl 27336
law 27342
subst 27339 27335 27309 27341 27343
spec 6391 42 27340
subst 27334 27336 27310 27344 27345
refl 27330
law 27347
subst 27333 27329 27310 27346 27348
= 13101 6390
spec 22 17 6916
spec 27350 27315 27351
subst 27328 27330 27311 27349 27352
refl 27324
law 27354
subst 27327 27323 27311 27353 27355
+ 27317 1
+ 5 13101
= 27357 27358
spec 22 42 6916
spec 27359 27315 27360
subst 27322 27324 27312 27356 27361
* 51 27315
+ 27363 27363
* 51 27317
+ 27365 27365
= 27366 1
+ 27315 27363
+ 27317 27365
= 27369 27357
= 27365 1
* 51 42
+ 55 27372
* 51 3606
+ 248 27374
= 27375 1
+ 1 27372
+ 5 27374
= 27378 8
= 27374 1
+ 55 6421
+ 248 19031
= 27382 1
+ 5 19031
= 27384 8
refl 6431
law 27386
subst 27385 6421 17 19042 27387
+ 1 19031
= 27382 27389
refl 27381
law 27391
subst 27390 55 1 6953 27392
subst 27383 6431 42 27388 27393
spec 5946 17 6963
subst 27380 27381 42 27394 27395
refl 27377
law 27397
subst 27379 27372 42 27396 27398
+ 1 27374
= 27375 27400
refl 27373
law 27402
subst 27401 55 1 6953 27403
subst 27376 27377 27315 27399 27404
spec 5946 42 6963
subst 27371 27373 27315 27405 27406
refl 27368
law 27408
subst 27370 27363 27315 27407 27409
+ 1 27365
= 27366 27411
refl 27364
law 27413
subst 27412 27363 27315 27407 27414
subst 27367 27368 27320 27410 27415
spec 5963 27315 5969
subst 27319 27364 27320 27416 27417
subst 27319 27320 27312 27362 27418
* 5069 4094
* 5069 4093
= 27421 5961
= 4093 1
+ 17 3314
+ 127 6376
= 27425 1
+ 1 25
+ 5 150
= 27428 8
refl 27427
law 27430
subst 27429 25 42 13025 27431
spec 6391 1 27340
subst 27426 27427 27315 27432 27433
= 4093 128
refl 4094
law 27436
subst 27435 2563 3314 7013 27437
subst 27423 27424 27315 27434 27438
refl 27420
law 27440
subst 27422 4094 27315 27439 27441
= 27299 27247
refl 27294
law 27444
subst 27443 246 5069 5136 27445
subst 27314 27420 27316 27442 27446
subst 27314 27316 27312 27419 27447
subst 27313 27294 27312 27448 27445
+ 1 27315
+ 1 27450
+ 17 27451
+ 5 27317
+ 5 27453
+ 127 27454
= 27455 1
+ 17 27450
+ 1 27457
+ 127 27453
+ 5 27459
= 27460 8
= 27459 1
spec 6391 27315 27340
subst 27462 27330 27311 27349 27463
refl 27458
law 27465
subst 27461 27457 27311 27464 27466
spec 6391 27450 27340
subst 27456 27458 27312 27467 27468
= 27307 128
+ 17 2558
= 27306 1
+ 17 6903
+ 5 6376
+ 5 27474
+ 127 27475
= 27476 1
+ 17 6902
+ 1 27478
+ 127 27474
+ 5 27480
= 27481 8
= 27480 1
+ 1 27424
+ 5 27425
= 27485 8
refl 27484
law 27487
subst 27486 27424 27315 27434 27488
spec 6391 3314 27340
subst 27483 27484 27450 27489 27490
refl 27479
law 27492
subst 27482 27478 27450 27491 27493
spec 6391 6902 27340
subst 27477 27479 27451 27494 27495
= 27306 128
= 5417 1
= 5417 64
subst 27499 2557 5718 5879 27303
subst 27498 5998 6903 7094 27500
refl 27471
law 27502
subst 27497 2558 6903 27501 27503
subst 27472 27473 27451 27496 27504
+ 17 27471
refl 27506
law 27507
subst 27470 27471 27451 27505 27508
subst 27308 27452 27312 27469 27509
subst 27308 27312 27294 27449 27510
subst 27300 2558 5 27305 27511
+ 127 2393
= 5098 27513
subst 8981 127 18 4201 21176
+ 2393 127
= 27516 1
= 1 27513
= 27513 1
+ 17 13072
+ 127 25
+ 17 128
= 27521 27522
spec 5212 5 5213
spec 27523 17 27524
= 27513 128
refl 27297
law 27527
subst 27526 18 13072 13082 27528
subst 27519 27520 26061 27525 27529
subst 27518 27297 26061 27530 27528
+ 13072 17
= 3596 27522
spec 6409 17 6410
spec 27533 17 27534
= 27516 5098
refl 26015
law 27537
subst 27536 18 13072 13082 27538
subst 27517 27532 26061 27535 27539
subst 27517 26061 27297 27531 27540
subst 27514 18 127 27515 27541
subst 27296 27297 27294 27512 27542
refl 2393
law 27544
subst 27295 2393 27294 27543 27545
= 319 4093
imp 27547 89
all 27548
imp 27549 89
= 319 1801
imp 27551 89
all 27552
imp 27553 89
imp 332 27554
imp 3528 27555
spec 339 246 4201
spec 27556 4094 27557
mp 3528 27558 13627
= 0 4094
imp 27560 89
= 2 4093
imp 27562 89
all 27563
imp 27564 89
spec 5566 4094 5567
spec 112 4094 4201
mp 27565 27566 27567
= 4094 0
+ 1801 127
= 2563 27570
imp 27571 89
all 27572
imp 27573 89
= 2563 1801
imp 27575 89
all 27576
imp 27577 89
= 2563 6352
imp 27579 89
all 27580
imp 27581 89
+ 6352 5
= 2563 27583
imp 27584 89
all 27585
imp 27586 89
imp 27587 2618
imp 27582 27588
imp 8350 2618
imp 2567 27590
all 27591
spec 1923 246 4201
spec 27592 2563 27593
spec 27589 17 27594
= 2563 2563
spec 27576 1 4201
mp 27596 27597 7011
intro 27598
mp 27578 27595 27599
+ 2563 17
= 1 27570
= 27570 1
+ 3314 17
spec 6915 17 6917
= 27570 5098
refl 27601
law 27607
subst 27606 2563 3314 7013 27608
subst 27603 27604 27315 27605 27609
subst 27602 27601 27315 27610 27608
subst 27423 27315 27601 27611 27439
subst 2618 4094 27601 27612 4201
mp 27574 27600 27613
mp 2644 4201 27614
intro 27615
= 1 4093
subst 27617 4094 0 4201 27437
subst 2618 0 4094 27618 15175
mp 27258 27616 27619
intro 27620
subst 206 0 4094 4201 5572
mp 27569 27621 27622
intro 27623
mp 27561 27568 27624
mp 27550 27559 27625
subst 332 27294 2393 27546 27626
mp 27292 27293 27627
subst 27295 2393 0 4201 27545
mp 27288 27628 27629
intro 27630
mp 2394 27631 4201
intro 27632
dne 27633
intro 27634
mp 2575 4201 27635
= 27294 2393
imp 27637 89
imp 6176 27638
imp 27639 89
spec 27252 246 4201
mp 6176 4201 6204
mp 27637 27642 27546
intro 27643
mp 27640 27641 27644
intro 27645
mp 27254 4201 27646
intro 27616
intro 27648
mp 27261 27647 27649
intro 27650
mp 27264 27636 27651
intro 27652
mp 27267 27287 27653
intro 27654
mp 27270 27271 27655
intro 27656
mp 27246 4201 27657
intro 27658
gen 27659
mp 2561 4201 27660
intro 27661
dne 27662
intro 27663
intro 27664
intro 27665
gen 27666
gen 27667
gen 27668
mp 2639 27245 27669
intro 27670
imp 1057 89
all 27672
imp 1129 89
all 27674
imp 27675 89
spec 922 17 4201
spec 27676 5 27677
* 810 606
= 184 27679
imp 27680 89
all 27681
imp 27682 89
imp 27683 1265
all 27684
all 27685
s 9685
* 27687 5
s 27688
= 649 27689
imp 27690 89
all 27691
imp 27692 89
* 1 27689
+ 27694 142
= 17 27695
imp 27696 89
all 27697
imp 27698 89
imp 27699 89
imp 27693 27700
imp 27701 89
imp 27702 89
imp 27686 27703
imp 27704 89
imp 27705 89
imp 262 27706
imp 27707 89
imp 27708 89
all 27709
imp 27710 89
imp 27711 89
all 27712
imp 27713 89
= 752 27689
imp 27715 89
all 27716
imp 27717 89
+ 27694 127
= 17 27719
imp 27720 89
all 27721
imp 27722 89
imp 27723 89
imp 27718 27724
imp 27725 89
imp 27726 89
imp 27686 27727
imp 27728 89
imp 27729 89
imp 262 27730
imp 27731 89
imp 27732 89
all 27733
imp 27734 89
imp 27735 89
all 27736
imp 27737 89
= 184 22058
imp 27739 89
all 27740
imp 27741 89
imp 27742 2919
all 27743
all 27744
s 2479
* 27746 5
s 27747
= 649 27748
imp 27749 89
all 27750
imp 27751 89
* 1 27748
+ 27753 142
= 17 27754
imp 27755 89
all 27756
imp 27757 89
imp 27758 89
imp 27752 27759
imp 27760 89
imp 27761 89
imp 27745 27762
imp 27763 89
imp 27764 89
imp 262 27765
imp 27766 89
imp 27767 89
all 27768
imp 27769 89
imp 27770 89
all 27771
imp 27772 89
= 752 27748
imp 27774 89
all 27775
imp 27776 89
+ 27753 127
= 17 27778
imp 27779 89
all 27780
imp 27781 89
imp 27782 89
imp 27777 27783
imp 27784 89
imp 27785 89
imp 27745 27786
imp 27787 89
imp 27788 89
imp 262 27789
imp 27790 89
imp 27791 89
all 27792
imp 27793 89
imp 27794 89
all 27795
imp 27796 89
imp 27797 119
imp 27773 27798
= 184 22060
imp 27800 89
all 27801
imp 27802 89
imp 27803 2315
all 27804
all 27805
s 27679
* 27807 5
s 27808
= 649 27809
imp 27810 89
all 27811
imp 27812 89
* 1 27809
+ 27814 142
= 17 27815
imp 27816 89
all 27817
imp 27818 89
imp 27819 89
imp 27813 27820
imp 27821 89
imp 27822 89
imp 27806 27823
imp 27824 89
imp 27825 89
imp 262 27826
imp 27827 89
imp 27828 89
all 27829
imp 27830 89
imp 27831 89
all 27832
imp 27833 89
= 752 27809
imp 27835 89
all 27836
imp 27837 89
+ 27814 127
= 17 27839
imp 27840 89
all 27841
imp 27842 89
imp 27843 89
imp 27838 27844
imp 27845 89
imp 27846 89
imp 27806 27847
imp 27848 89
imp 27849 89
imp 262 27850
imp 27851 89
imp 27852 89
all 27853
imp 27854 89
imp 27855 89
all 27856
imp 27857 89
imp 27858 119
imp 27834 27859
all 27860
spec 19792 161 19793
spec 27861 1 27862
spec 27799 5 27863
imp 19307 27797
imp 15842 2315
all 27866
all 27867
imp 27868 15863
imp 27869 89
imp 27870 89
imp 262 27871
imp 27872 89
imp 27873 89
all 27874
imp 27875 89
imp 27876 89
all 27877
imp 27878 89
imp 15888 27879
all 27880
imp 1295 3886
imp 27882 89
imp 27883 89
imp 262 27884
imp 27885 89
imp 27886 89
all 27887
imp 27888 89
imp 27889 89
all 27890
imp 27891 89
imp 3322 2919
all 27893
all 27894
imp 27895 4247
imp 27896 89
imp 27897 89
imp 262 27898
imp 27899 89
imp 27900 89
all 27901
imp 27902 89
imp 27903 89
all 27904
imp 27905 89
imp 15923 2777
all 27907
all 27908
imp 27909 15944
imp 27910 89
imp 27911 89
imp 262 27912
imp 27913 89
imp 27914 89
all 27915
imp 27916 89
imp 27917 89
all 27918
imp 27919 89
imp 875 27920
all 27921
all 27922
imp 27906 27923
imp 770 2315
all 27925
all 27926
imp 27927 864
imp 27928 89
imp 27929 89
imp 262 27930
imp 27931 89
imp 27932 89
all 27933
imp 27934 89
imp 27935 89
all 27936
imp 27937 89
imp 2483 3165
all 27939
all 27940
imp 27941 2504
imp 27942 89
imp 27943 89
imp 262 27944
imp 27945 89
imp 27946 89
all 27947
imp 27948 89
imp 27949 89
all 27950
imp 27951 89
imp 875 27952
all 27953
all 27954
imp 27938 27955
all 27956
spec 2521 282 4201
spec 27957 142 27958
spec 27924 127 27959
mp 27892 27960 4201
spec 27881 17 27961
spec 27865 1 27962
mp 1057 27963 4201
mp 27738 27864 27964
mp 27714 27965 4201
subst 19307 1 5 27966 4201
mp 1093 4201 27967
intro 27968
gen 27969
mp 27673 27678 27970
intro 27971
dne 27972
intro 27973
intro 27974
gen 27975
gen 27976
gen 27977
gen 27978
gen 27979
mp 2554 27671 27980
intro 27981
* 777 876
= 184 27983
imp 27984 89
all 27985
imp 27986 89
imp 27987 1115
all 27988
all 27989
* 599 648
s 27991
* 27992 5
s 27993
= 752 27994
imp 27995 89
all 27996
imp 27997 89
* 1 27994
+ 27999 127
= 17 28000
imp 28001 89
all 28002
imp 28003 89
imp 28004 89
imp 27998 28005
imp 28006 89
imp 28007 89
imp 27990 28008
imp 28009 89
imp 28010 89
imp 262 28011
imp 28012 89
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
all 28017
imp 28018 89
imp 1007 28019
all 28020
imp 2517 28021
all 28022
* 606 0
= 184 28024
imp 28025 89
all 28026
imp 28027 89
imp 28028 1027
all 28029
all 28030
* 282 0
s 28032
* 28033 5
s 28034
= 752 28035
imp 28036 89
all 28037
imp 28038 89
* 1 28035
+ 28040 127
= 17 28041
imp 28042 89
all 28043
imp 28044 89
imp 28045 89
imp 28039 28046
imp 28047 89
imp 28048 89
imp 28031 28049
imp 28050 89
imp 28051 89
imp 262 28052
imp 28053 89
imp 28054 89
all 28055
imp 28056 89
imp 28057 89
all 28058
imp 28059 89
imp 979 28060
all 28061
ind 2517
* 777 0
= 184 28064
imp 28065 89
all 28066
imp 28067 89
imp 28068 1115
all 28069
all 28070
* 599 0
s 28072
* 28073 5
s 28074
= 752 28075
imp 28076 89
all 28077
imp 28078 89
* 1 28075
+ 28080 127
= 17 28081
imp 28082 89
all 28083
imp 28084 89
imp 28085 89
imp 28079 28086
imp 28087 89
imp 28088 89
imp 28071 28089
imp 28090 89
imp 28091 89
imp 262 28092
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
imp 28097 89
all 28098
imp 28099 89
imp 15684 3851
imp 28101 89
imp 28102 89
imp 262 28103
imp 28104 89
imp 28105 89
all 28106
imp 28107 89
imp 28108 89
all 28109
imp 28110 89
= 1 19678
mul0 17
law 28113
refl 12259
law 28115
subst 28112 12259 0 28114 28116
spec 317 127 4201
subst 28111 0 12259 28117 28118
subst 28100 51 1 19253 28119
intro 28120
gen 28121
mp 28062 28063 28122
* 810 1296
= 184 28124
imp 28125 89
all 28126
imp 28127 89
imp 28128 1265
all 28129
all 28130
* 606 650
s 28132
* 28133 5
s 28134
= 649 28135
imp 28136 89
all 28137
imp 28138 89
* 1 28135
+ 28140 142
= 17 28141
imp 28142 89
all 28143
imp 28144 89
imp 28145 89
imp 28139 28146
imp 28147 89
imp 28148 89
imp 28131 28149
imp 28150 89
imp 28151 89
imp 262 28152
imp 28153 89
imp 28154 89
all 28155
imp 28156 89
imp 28157 89
all 28158
imp 28159 89
* 1249 2725
= 184 28161
imp 28162 89
all 28163
imp 28164 89
imp 28165 2919
all 28166
all 28167
s 27983
* 28169 5
s 28170
= 752 28171
imp 28172 89
all 28173
imp 28174 89
* 1 28171
+ 28176 127
= 17 28177
imp 28178 89
all 28179
imp 28180 89
imp 28181 89
imp 28175 28182
imp 28183 89
imp 28184 89
imp 28168 28185
imp 28186 89
imp 28187 89
imp 262 28188
imp 28189 89
imp 28190 89
all 28191
imp 28192 89
imp 28193 89
all 28194
imp 28195 89
imp 598 2919
all 28197
all 28198
* 142 606
s 28200
+ 28201 1
= 28202 3837
imp 28203 89
all 28204
imp 28205 89
+ 3842 28200
= 17 28207
imp 28208 89
all 28209
imp 28210 89
imp 28211 89
imp 28206 28212
imp 28213 89
imp 28214 89
imp 28199 28215
imp 28216 89
imp 28217 89
imp 262 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
imp 28223 89
all 28224
imp 28225 89
+ 161 142
* 142 183
+ 1138 282
= 28229 1
+ 2192 142
* 282 386
= 1 28232
= 28232 1
* 142 4970
* 282 5148
= 28236 1
+ 142 2192
spec 8019 2192 8020
+ 19664 161
* 282 51
+ 28241 1138
= 28242 1
+ 142 161
+ 282 1138
= 28245 1344
refl 28244
law 28247
subst 28246 161 2192 10234 28248
= 28242 10238
spec 53 142 4201
refl 28240
law 28252
subst 28250 19664 142 28251 28253
subst 28243 28244 28238 28249 28254
* 282 319
+ 28241 1283
= 28256 28257
* 599 8
+ 2961 2965
= 28259 28260
all 28261
spec 74 142 4201
spec 28262 51 28263
spec 28258 17 28264
subst 28237 28240 28238 28255 28265
subst 28237 28238 28231 28239 28266
= 28232 1283
= 386 1
= 1 5160
= 5160 1
s 12913
= 28272 208
refl 6866
law 28274
subst 28273 6865 17 12904 28275
addS 17 0
law 28277
subst 28271 6866 183 28276 28278
refl 5158
law 28280
subst 28270 5158 183 28279 28281
subst 28269 5158 4970 5165 28282
refl 28228
law 28284
subst 28268 183 4970 28283 28285
subst 28234 28235 28231 28267 28286
subst 28233 28228 28231 28287 28285
= 28229 8018
refl 28227
law 28290
subst 28289 161 2192 10234 28291
subst 28230 28231 28228 28288 28292
+ 22058 1249
= 184 28294
imp 28295 89
all 28296
imp 28297 89
imp 28298 2919
all 28299
all 28300
s 2068
+ 28302 1
+ 2479 777
s 28304
* 28305 5
s 28306
= 28303 28307
imp 28308 89
all 28309
imp 28310 89
* 1 28307
+ 28312 2068
= 17 28313
imp 28314 89
all 28315
imp 28316 89
imp 28317 89
imp 28311 28318
imp 28319 89
imp 28320 89
imp 28301 28321
imp 28322 89
imp 28323 89
imp 262 28324
imp 28325 89
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
all 28330
imp 28331 89
imp 27906 28332
+ 22060 599
= 184 28334
imp 28335 89
all 28336
imp 28337 89
imp 28338 2315
all 28339
all 28340
+ 27679 142
s 28342
* 28343 5
s 28344
= 1140 28345
imp 28346 89
all 28347
imp 28348 89
* 1 28345
+ 28350 1138
= 17 28351
imp 28352 89
all 28353
imp 28354 89
imp 28355 89
imp 28349 28356
imp 28357 89
imp 28358 89
imp 28341 28359
imp 28360 89
imp 28361 89
imp 262 28362
imp 28363 89
imp 28364 89
all 28365
imp 28366 89
imp 28367 89
all 28368
imp 28369 89
imp 27938 28370
all 28371
* 2299 1249
+ 28373 599
= 184 28374
imp 28375 89
all 28376
imp 28377 89
imp 28378 2777
all 28379
all 28380
+ 22058 142
s 28382
* 28383 5
s 28384
= 1140 28385
imp 28386 89
all 28387
imp 28388 89
* 1 28385
+ 28390 1138
= 17 28391
imp 28392 89
all 28393
imp 28394 89
imp 28395 89
imp 28389 28396
imp 28397 89
imp 28398 89
imp 28381 28399
imp 28400 89
imp 28401 89
imp 262 28402
imp 28403 89
imp 28404 89
all 28405
imp 28406 89
imp 28407 89
all 28408
imp 28409 89
imp 23118 28410
all 28411
all 28412
imp 27797 28413
imp 1134 3165
all 28415
all 28416
imp 28417 1158
imp 28418 89
imp 28419 89
imp 262 28420
imp 28421 89
imp 28422 89
all 28423
imp 28424 89
imp 28425 89
all 28426
imp 28427 89
imp 18954 28428
all 28429
all 28430
imp 27938 28431
all 28432
spec 1175 282 4201
spec 28433 161 28434
spec 28414 1 28435
spec 27865 1 4201
mp 1057 28437 4201
mp 27738 28436 28438
spec 28372 142 28439
spec 28333 127 28440
mp 27892 28441 4201
subst 28226 28227 28228 28293 28442
subst 28196 1058 5 19340 28443
intro 28444
mp 1059 28445 19396
intro 28446
mp 1057 28447 19404
intro 28448
mp 1062 28449 4201
mp 28160 4201 28450
intro 28451
gen 28452
mp 1064 19339 28453
intro 28454
dne 28455
intro 28456
gen 28457
intro 28458
gen 28459
mp 28023 28123 28460
intro 28461
gen 28462
gen 28463
gen 28464
mp 2522 27982 28465
intro 28466
= 1428 2393
imp 28468 89
all 28469
imp 28470 89
= 1428 17
imp 28472 89
all 28473
= 1283 2606
imp 28475 89
all 28476
imp 28477 89
= 9324 2393
spec 28476 8 4201
* 282 18
= 28481 1
+ 9749 1942
= 28483 1
= 1943 143
refl 1985
law 28486
subst 28485 1428 17 4201 28487
+ 1 1942
= 28483 28489
refl 9325
law 28491
subst 28490 1974 127 4201 28492
subst 28484 1985 2393 28488 28493
* 282 25
+ 9749 1283
= 28495 28496
spec 28262 5 28263
spec 28497 1 28498
subst 28482 9325 2393 28494 28499
mp 28479 28480 28500
intro 28501
mp 28478 4201 28502
intro 28503
gen 28504
mp 28474 4201 28505
intro 28506
dne 28507
mp 28471 4201 28508
intro 28509
gen 28510
mp 344 4201 28511
intro 28512
dne 28513
intro 28514
intro 28515
gen 28516
gen 28517
gen 28518
mp 2478 28467 28519
intro 28520
= 16336 51
imp 28522 89
all 28523
imp 28524 89
imp 28525 26403
= 2437 0
imp 28527 26403
= 184 3423
imp 28529 89
all 28530
imp 28531 89
imp 28532 2777
all 28533
all 28534
s 7529
* 28536 5
s 28537
= 752 28538
imp 28539 89
all 28540
imp 28541 89
* 1 28538
+ 28543 127
= 17 28544
imp 28545 89
all 28546
imp 28547 89
imp 28548 89
imp 28542 28549
imp 28550 89
imp 28551 89
imp 28535 28552
imp 28553 89
imp 28554 89
imp 262 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
imp 28560 89
all 28561
imp 28562 89
* 1 436
= 28564 23312
imp 28565 89
imp 28563 28566
imp 28567 89
imp 28568 89
all 28569
imp 28570 89
imp 28527 89
= 3086 436
imp 28573 89
all 28574
imp 28575 89
imp 28576 89
imp 28572 28577
imp 3115 28578
imp 28579 89
imp 28571 28580
imp 28581 89
imp 28582 89
imp 28528 28583
imp 28584 89
imp 28585 89
imp 28526 28586
imp 28587 89
imp 28525 1350
imp 1292 2777
all 28590
all 28591
imp 28592 1312
imp 28593 89
imp 28594 89
imp 262 28595
imp 28596 89
imp 28597 89
all 28598
imp 28599 89
imp 28600 89
all 28601
imp 28602 89
imp 28603 2331
imp 28604 89
imp 28605 89
all 28606
imp 28607 89
= 3086 17
imp 28609 89
all 28610
imp 28611 89
imp 28612 89
imp 2289 28613
imp 3115 28614
imp 28615 89
imp 28608 28616
imp 28617 89
imp 28618 89
imp 2298 28619
imp 28620 89
imp 28621 89
imp 28589 28622
imp 28623 89
imp 3146 2686
= 23312 0
imp 28626 2686
imp 5325 3165
all 28628
all 28629
imp 28630 5345
imp 28631 89
imp 28632 89
imp 262 28633
imp 28634 89
imp 28635 89
all 28636
imp 28637 89
imp 28638 89
all 28639
imp 28640 89
* 1 2068
* 777 606
= 28642 28643
imp 28644 89
imp 28641 28645
imp 28646 89
imp 28647 89
all 28648
imp 28649 89
imp 28626 89
= 3191 2068
imp 28652 89
all 28653
imp 28654 89
imp 28655 89
imp 28651 28656
imp 3190 28657
imp 28658 89
imp 28650 28659
imp 28660 89
imp 28661 89
imp 28627 28662
imp 28663 89
imp 28664 89
imp 28625 28665
imp 28666 89
= 3212 5
imp 28668 89
all 28669
imp 28670 89
imp 28671 1652
imp 3258 28672
spec 27277 777 27278
spec 28673 51 28674
mp 3190 4201 4201
intro 28676
intro 28677
mp 16757 4201 28678
intro 28679
dne 28680
mp 3190 28675 28681
mp 3146 28682 4201
mp 2572 27272 28683
intro 28684
dne 28685
intro 28686
mp 28625 4201 28687
= 0 23312
= 319 28643
imp 28690 89
all 28691
imp 28692 89
spec 5535 23312 5536
spec 5556 599 5557
mp 5545 28695 5576
= 0 599
imp 28697 89
= 2 606
imp 28699 89
all 28700
imp 28701 89
spec 5566 599 5567
spec 112 599 4201
mp 28702 28703 28704
subst 206 0 599 4201 5572
mp 3303 4201 28706
intro 28707
mp 28698 28705 28708
mp 12115 28696 28709
mp 28693 28694 28710
= 1 28643
refl 23312
law 28713
subst 28712 23312 0 4201 28714
mp 28689 28711 28715
intro 28716
mp 28626 28717 4201
intro 28718
dne 28719
intro 28720
mp 28627 4201 28721
= 28303 28538
imp 28723 89
all 28724
imp 28725 89
+ 28543 2068
= 17 28727
imp 28728 89
all 28729
imp 28730 89
imp 28731 89
imp 28726 28732
imp 28733 89
imp 28734 89
imp 28535 28735
imp 28736 89
imp 28737 89
imp 262 28738
imp 28739 89
imp 28740 89
all 28741
imp 28742 89
imp 28743 89
all 28744
imp 28745 89
* 59 436
= 28747 23312
imp 28748 89
imp 28746 28749
imp 28750 89
spec 28648 59 4201
imp 3322 3165
all 28753
all 28754
imp 28755 4247
imp 28756 89
imp 28757 89
imp 262 28758
imp 28759 89
imp 28760 89
all 28761
imp 28762 89
imp 28763 89
all 28764
imp 28765 89
= 1140 5331
imp 28767 89
all 28768
imp 28769 89
+ 5336 1138
= 17 28771
imp 28772 89
all 28773
imp 28774 89
imp 28775 89
imp 28770 28776
imp 28777 89
imp 28778 89
imp 28630 28779
imp 28780 89
imp 28781 89
imp 262 28782
imp 28783 89
imp 28784 89
all 28785
imp 28786 89
imp 28787 89
all 28788
imp 28789 89
imp 28766 28790
+ 2299 599
= 184 28792
imp 28793 89
all 28794
imp 28795 89
imp 28796 3235
all 28797
all 28798
s 9574
+ 28800 1
+ 1249 142
s 28802
* 28803 5
s 28804
= 28801 28805
imp 28806 89
all 28807
imp 28808 89
* 1 28805
+ 28810 9574
= 17 28811
imp 28812 89
all 28813
imp 28814 89
imp 28815 89
imp 28809 28816
imp 28817 89
imp 28818 89
imp 28799 28819
imp 28820 89
imp 28821 89
imp 262 28822
imp 28823 89
imp 28824 89
all 28825
imp 28826 89
imp 28827 89
all 28828
imp 28829 89
imp 24469 28830
all 28831
= 649 3328
imp 28833 89
all 28834
imp 28835 89
+ 3333 142
= 17 28837
imp 28838 89
all 28839
imp 28840 89
imp 28841 89
imp 28836 28842
imp 28843 89
imp 28844 89
imp 3325 28845
imp 28846 89
imp 28847 89
imp 262 28848
imp 28849 89
imp 28850 89
all 28851
imp 28852 89
imp 28853 89
all 28854
imp 28855 89
imp 4334 3165
all 28857
all 28858
imp 28859 4385
imp 28860 89
imp 28861 89
imp 262 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 28867 89
all 28868
imp 28869 89
= 184 7666
imp 28871 89
all 28872
imp 28873 89
imp 28874 4767
all 28875
all 28876
+ 2811 142
s 28878
* 28879 5
s 28880
= 1140 28881
imp 28882 89
all 28883
imp 28884 89
* 1 28881
+ 28886 1138
= 17 28887
imp 28888 89
all 28889
imp 28890 89
imp 28891 89
imp 28885 28892
imp 28893 89
imp 28894 89
imp 28877 28895
imp 28896 89
imp 28897 89
imp 262 28898
imp 28899 89
imp 28900 89
all 28901
imp 28902 89
imp 28903 89
all 28904
imp 28905 89
imp 24485 28906
all 28907
all 28908
imp 28870 28909
imp 1134 4865
all 28911
all 28912
imp 28913 1158
imp 28914 89
imp 28915 89
imp 262 28916
imp 28917 89
imp 28918 89
all 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 13813 28924
all 28925
all 28926
imp 24469 28927
all 28928
spec 1175 777 4201
spec 28929 282 28930
spec 28910 5 28931
mp 28856 28932 4201
spec 28832 142 28933
spec 28791 1 28934
mp 28603 28935 4201
mp 28746 4201 28936
* 69 2068
= 28938 1
* 9291 1379
* 2192 9291
= 28941 1
* 606 1379
* 777 9291
= 28944 3086
refl 28943
law 28946
subst 28945 1379 599 4201 28947
= 28941 9358
refl 28940
law 28950
subst 28949 9291 606 4201 28951
subst 28942 28943 23312 28948 28952
* 5 2197
* 1 28954
= 1 28941
* 1 2197
* 5 28957
* 5 9863
* 17 28959
= 28960 1
* 64 2197
* 9383 1
* 5 70
= 28963 28964
spec 85 5 9931
spec 28965 2197 28966
* 59 2197
* 69 9863
* 1 9863
= 28969 28970
refl 28968
law 28972
subst 28971 59 64 23963 28973
= 1 28969
spec 10037 1 10038
spec 84 2197 28976
subst 28975 28968 28958 28977 28973
subst 28961 28968 28962 28974 28978
subst 28961 28962 28955 28967 28979
* 127 1379
* 5 28981
* 142 9291
* 17 28983
= 28984 70
= 28983 1
* 5 2068
= 28987 59
refl 28564
law 28989
subst 28988 436 2197 10165 28990
* 1058 17
* 5 142
* 28993 1
* 5 1428
= 28994 28995
spec 85 127 9931
spec 28996 17 28997
* 341 17
* 1974 127
= 29000 1058
spec 10163 1 10164
refl 28999
law 29003
subst 29001 341 1058 29002 29004
= 1 29000
* 1942 1
* 282 59
= 29007 29008
all 29009
spec 86 127 4201
spec 29010 1 29011
spec 9992 17 29012
subst 29006 28999 28981 29013 29004
subst 28986 28999 28992 29005 29014
subst 28986 28992 28564 28998 29015
subst 28986 28564 28957 28991 29016
refl 28982
law 29018
subst 28985 28981 28957 29017 29019
* 2192 1
* 17 1428
= 29021 29022
spec 10037 127 10038
spec 29023 1379 29024
subst 28942 28982 28958 29020 29025
subst 28942 28958 28955 28980 29026
subst 28956 28940 28955 29027 28951
* 64 436
* 9383 2068
= 29030 28963
refl 29029
law 29032
subst 29031 436 2197 10165 29033
= 28938 28642
refl 28747
law 29036
subst 29035 59 64 23963 29037
subst 28939 29029 28962 29034 29038
subst 28939 28962 28955 28967 29039
subst 28939 28955 28940 29028 29040
subst 28939 28940 23312 28953 29041
mp 28748 28937 29042
intro 29043
mp 28751 28752 29044
intro 29045
mp 28650 4201 29046
= 3191 127
imp 29048 89
all 29049
imp 29050 89
imp 29051 89
= 3191 142
imp 29053 89
all 29054
imp 29055 89
imp 29056 89
= 3259 282
imp 29058 89
all 29059
imp 29060 89
imp 29061 89
= 3259 1942
imp 29063 89
all 29064
imp 29065 89
imp 29066 89
imp 3264 29067
imp 29062 29068
imp 16852 29069
imp 16928 17602
imp 17626 29071
imp 16956 29072
all 29073
spec 2271 777 4201
spec 29074 127 29075
spec 29070 17 29076
mp 16758 29077 4201
imp 3146 2288
imp 3383 2288
= 10162 777
imp 29081 89
imp 28870 29082
imp 29083 89
imp 29084 89
all 29085
imp 29086 89
imp 3406 29057
imp 3190 29088
imp 29089 89
imp 29087 29090
imp 29091 89
imp 29092 89
imp 29080 29093
imp 29094 89
imp 29095 89
imp 29079 29096
imp 29097 89
imp 3216 3303
imp 4368 3303
imp 4501 3235
all 29101
all 29102
imp 29103 7339
imp 29104 89
imp 29105 89
imp 262 29106
imp 29107 89
imp 29108 89
all 29109
imp 29110 89
imp 29111 89
all 29112
imp 29113 89
imp 29114 4398
imp 29115 89
imp 29116 89
all 29117
imp 29118 89
imp 4404 3264
imp 3258 29120
imp 29121 89
imp 29119 29122
imp 29123 89
imp 29124 89
imp 29100 29125
imp 29126 89
imp 29127 89
imp 29099 29128
imp 29129 89
imp 29130 29121
imp 17322 4537
imp 29132 89
imp 29133 89
all 29134
imp 29135 89
imp 4543 16928
imp 16946 29137
imp 29138 89
imp 29136 29139
imp 29140 89
imp 29141 89
imp 4715 29142
imp 29143 89
imp 29144 89
imp 17306 29145
imp 29146 89
imp 29147 29138
all 29148
imp 17530 1415
imp 13865 1418
imp 29151 89
imp 29152 89
all 29153
imp 29154 89
imp 1234 17007
imp 17026 29156
imp 29157 89
imp 29155 29158
imp 29159 89
imp 29160 89
imp 1417 29161
imp 29162 89
imp 29163 89
imp 29150 29164
imp 29165 89
imp 29166 29157
all 29167
all 29168
spec 1454 777 4201
spec 29169 606 29170
spec 29149 282 29171
spec 29131 127 29172
mp 29098 29173 4201
mp 3190 29174 28681
mp 3406 29175 4201
mp 29057 29078 29176
imp 3146 2290
imp 3303 2290
= 1058 606
imp 29180 89
imp 28766 29181
imp 29182 89
imp 29183 89
all 29184
imp 29185 89
imp 3304 29052
imp 3190 29187
imp 29188 89
imp 29186 29189
imp 29190 89
imp 29191 89
imp 29179 29192
imp 29193 89
imp 29194 89
imp 29178 29195
imp 29196 89
imp 3216 2288
imp 4334 3235
all 29199
all 29200
imp 29201 4385
imp 29202 89
imp 29203 89
imp 262 29204
imp 29205 89
imp 29206 89
all 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
imp 29212 3400
imp 29213 89
imp 29214 89
all 29215
imp 29216 89
imp 3406 3264
imp 3258 29218
imp 29219 89
imp 29217 29220
imp 29221 89
imp 29222 89
imp 29080 29223
imp 29224 89
imp 29225 89
imp 29198 29226
imp 29227 89
imp 29228 29219
imp 17322 4398
imp 29230 89
imp 29231 89
all 29232
imp 29233 89
imp 4404 16928
imp 16946 29235
imp 29236 89
imp 29234 29237
imp 29238 89
imp 29239 89
imp 4583 29240
imp 29241 89
imp 29242 89
imp 17306 29243
imp 29244 89
imp 29245 29236
all 29246
spec 29169 599 29170
spec 29247 142 29248
spec 29229 17 29249
mp 29197 29250 4201
mp 3190 29251 28681
mp 3304 29252 4201
mp 29052 29177 29253
intro 29254
intro 29255
mp 28658 29047 29256
intro 29257
mp 28661 28722 29258
intro 29259
mp 28664 28688 29260
intro 29261
intro 29262
mp 2330 4201 4201
intro 29264
intro 29265
mp 28604 4201 29266
intro 29267
dne 29268
mp 2330 29263 29269
intro 29270
mp 28603 4201 4201
intro 29272
intro 29273
mp 28604 4201 29274
intro 29275
dne 29276
mp 28603 29271 29277
intro 29278
mp 28605 29279 4201
mp 28667 4201 29280
intro 29281
gen 29282
mp 28607 4201 29283
intro 29284
dne 29285
intro 29286
mp 28615 4201 4201
intro 29288
intro 29289
mp 28617 4201 29290
intro 29291
dne 29292
mp 28615 29287 29293
intro 29294
mp 28608 4201 4201
intro 29296
intro 29297
mp 28617 4201 29298
intro 29299
dne 29300
mp 28608 29295 29301
intro 29302
mp 28618 4201 4201
intro 29304
intro 29305
mp 28620 4201 29306
intro 29307
dne 29308
mp 28618 29303 29309
intro 29310
mp 2298 4201 4201
intro 29312
intro 29313
mp 28620 4201 29314
intro 29315
dne 29316
mp 2298 29311 29317
intro 29318
mp 28621 4201 4201
intro 29320
intro 29321
mp 28623 4201 29322
intro 29323
dne 29324
mp 28621 29319 29325
intro 29326
mp 28589 4201 4201
intro 29328
intro 29329
mp 28623 4201 29330
intro 29331
dne 29332
mp 28589 29327 29333
intro 29334
mp 28624 29335 4201
intro 29336
mp 2332 4201 29266
intro 29338
dne 29339
mp 2330 29337 29340
intro 29341
mp 2329 4201 4201
intro 29343
intro 29344
mp 2332 4201 29345
intro 29346
dne 29347
mp 2329 29342 29348
intro 29349
mp 2333 29350 4201
mp 28588 4201 29351
intro 29352
gen 29353
mp 2335 4201 29354
intro 29355
dne 29356
intro 29357
mp 2344 4201 4201
intro 29359
intro 29360
mp 2346 4201 29361
intro 29362
dne 29363
mp 2344 29358 29364
intro 29365
mp 2336 4201 4201
intro 29367
intro 29368
mp 2346 4201 29369
intro 29370
dne 29371
mp 2336 29366 29372
intro 29373
mp 2347 4201 4201
intro 29375
intro 29376
mp 2349 4201 29377
intro 29378
dne 29379
mp 2347 29374 29380
intro 29381
mp 2349 4201 29314
intro 29383
dne 29384
mp 2298 29382 29385
intro 29386
mp 2350 4201 4201
intro 29388
intro 29389
mp 2352 4201 29390
intro 29391
dne 29392
mp 2350 29387 29393
intro 29394
mp 2297 4201 4201
intro 29396
intro 29397
mp 2352 4201 29398
intro 29399
dne 29400
mp 2297 29395 29401
intro 29402
mp 2353 29403 4201
intro 29404
intro 29405
intro 29406
intro 29407
intro 29408
gen 29409
gen 29410
gen 29411
gen 29412
gen 29413
gen 29414
gen 29415
mp 2473 28521 29416
intro 29417
imp 349 931
imp 931 349
imp 29420 89
imp 29419 29421
imp 584 2236
all 29423
imp 455 980
imp 371 29425
all 29426
= 59 161
imp 29428 89
all 29429
imp 29430 89
imp 29431 371
imp 371 29431
imp 29433 89
imp 29432 29434
imp 29435 89
imp 29427 29436
all 29437
spec 2262 5 4201
spec 29438 1 29439
spec 2260 17 29440
mp 19206 4201 4201
intro 29442
intro 29443
mp 19208 4201 29444
intro 29445
dne 29446
spec 19205 1 29447
mp 584 29448 4201
mp 1519 29449 4201
subst 584 1 127 29450 4201
mp 2000 4201 29451
intro 29452
dne 29453
intro 29454
intro 29455
gen 29456
mp 29424 29441 29457
mp 29419 4201 4201
intro 29459
intro 29460
mp 29422 29458 29461
intro 29462
dne 29463
mp 349 29464 4201
mp 931 4201 29465
intro 29466
intro 29467
intro 29468
intro 29469
gen 29470
gen 29471
gen 29472
mp 2272 29418 29473
intro 29474
imp 2201 371
imp 371 2201
imp 29477 89
imp 29476 29478
= 59 9863
imp 29480 89
all 29481
imp 29482 89
imp 29483 503
imp 503 29483
imp 29485 89
imp 29484 29486
imp 29487 89
imp 29427 29488
imp 29431 584
imp 584 29431
imp 29491 89
imp 29490 29492
imp 29493 89
imp 2238 29494
all 29495
spec 2250 5 4201
spec 29496 17 29497
spec 29489 1 29498
mp 2254 29499 4201
mp 29476 4201 4201
intro 29501
intro 29502
mp 29479 29500 29503
intro 29504
dne 29505
subst 927 69 9383 10044 4201
mp 2201 29506 29507
intro 29508
mp 2255 4201 29509
refl 69
law 29511
subst 9474 69 9383 10044 29512
= 70 163
imp 29514 89
all 29515
imp 29516 89
imp 3737 29517
spec 352 1 4201
spec 351 5 29519
spec 29518 17 29520
mp 371 29521 4201
subst 927 9383 69 29513 29522
intro 29523
mp 2256 29510 29524
intro 29525
intro 29526
gen 29527
gen 29528
gen 29529
mp 2263 29475 29530
intro 29531
spec 53 17 4201
= 59 163
imp 29534 89
all 29535
imp 29536 89
imp 503 2223
imp 371 29538
all 29539
imp 29540 89
imp 2219 29541
imp 29542 89
imp 29543 89
imp 97 29544
imp 29545 89
= 55 127
imp 29547 89
all 29548
imp 29549 89
imp 584 2223
imp 503 29551
all 29552
imp 29553 89
imp 29550 29554
imp 29555 89
imp 29556 89
imp 2219 29557
imp 29558 89
= 59 2068
imp 29560 89
all 29561
imp 29562 89
= 59 19664
imp 29564 89
all 29565
imp 29566 89
imp 29563 29567
imp 29431 29568
imp 29559 29569
= 55 142
imp 29571 89
all 29572
imp 29573 89
imp 455 2223
imp 584 29575
all 29576
imp 29577 89
imp 29574 29578
imp 29579 89
imp 29580 89
imp 29550 29581
imp 29582 89
= 59 6594
imp 29584 89
all 29585
imp 29586 89
imp 2196 29587
imp 2201 29588
imp 29583 29589
all 29590
imp 2177 584
imp 455 29592
all 29593
imp 29594 89
imp 2169 29595
imp 29596 89
imp 29597 89
imp 2173 29598
imp 29599 89
imp 2191 2201
imp 2196 29601
imp 29600 29602
all 29603
all 29604
spec 2208 1 4201
spec 2207 5 29606
spec 29605 51 29607
spec 29591 17 29608
spec 29570 1 29609
spec 2234 1 4201
spec 2233 5 29611
mp 2238 29612 4201
mp 29546 29610 29613
= 1379 70
spec 29535 17 4201
refl 70
law 29617
subst 9232 70 1379 9314 29618
mp 29615 29616 29619
intro 29620
mp 29537 29614 29621
mp 2242 29622 4201
subst 927 6594 17 29533 29623
intro 29624
mp 2243 4201 29625
= 70 1974
imp 29627 89
all 29628
imp 29629 89
imp 11606 29630
spec 351 17 29519
spec 29631 5 29632
mp 503 29633 4201
intro 29634
mp 2244 29626 29635
intro 29636
intro 29637
gen 29638
gen 29639
gen 29640
mp 2251 29532 29641
intro 29642
spec 97 5 4201
mp 2219 4201 29644
mp 97 4201 19428
spec 2211 1 4201
spec 2210 51 29647
spec 29423 1 4201
mp 503 29649 4201
mp 371 29650 4201
mp 980 29648 29651
intro 29652
intro 29653
gen 29654
mp 2226 29646 29655
intro 29656
mp 2229 29645 29657
intro 29658
intro 29659
gen 29660
gen 29661
mp 2235 29643 29662
intro 29663
spec 92 5 4201
subst 931 5 1 4201 29665
intro 29666
gen 29667
gen 29668
mp 2212 29664 29669
intro 29670
= 59 10180
imp 29672 89
all 29673
imp 29674 89
= 59 884
imp 29676 89
all 29677
imp 29678 89
= 59 28200
imp 29680 89
all 29681
imp 29682 89
= 59 9872
imp 29684 89
all 29685
imp 29686 89
imp 29687 371
imp 29683 29688
all 29689
imp 29690 89
imp 29679 29691
imp 29692 89
imp 29693 89
imp 29675 29694
imp 29695 89
imp 29696 89
all 29697
* 282 777
= 59 29699
imp 29700 89
all 29701
imp 29702 89
imp 29703 1894
all 29704
imp 29705 89
imp 371 29706
imp 29707 89
imp 29708 89
imp 29683 29709
imp 29710 89
imp 29711 89
all 29712
imp 29713 89
spec 2160 28993 4201
spec 29714 9291 29715
= 70 9863
imp 29717 89
all 29718
imp 29719 89
= 341 884
imp 29721 89
all 29722
imp 29723 89
= 341 10180
imp 29725 89
all 29726
imp 29727 89
mp 29693 4201 4201
intro 29729
intro 29730
mp 29695 4201 29731
intro 29732
dne 29733
mp 29690 4201 4201
intro 29735
intro 29736
mp 29692 29734 29737
intro 29738
dne 29739
spec 29689 17 29740
= 2187 2187
spec 29726 282 4201
refl 2187
law 29744
mp 29742 29743 29745
intro 29746
mp 29728 29741 29747
= 2192 2192
spec 29722 142 4201
refl 2192
law 29751
mp 29749 29750 29752
intro 29753
mp 29724 29748 29754
= 341 9874
imp 29756 89
all 29757
imp 29758 89
= 70 9874
imp 29760 89
all 29761
imp 29762 89
imp 931 1432
imp 2000 29764
imp 927 1287
imp 1391 29766
all 29767
spec 935 17 4201
spec 29768 5 29769
spec 29765 9863 29770
= 341 9872
imp 29772 89
all 29773
imp 29774 89
= 341 28200
imp 29776 89
all 29777
imp 29778 89
* 282 606
= 59 29780
imp 29781 89
all 29782
imp 29783 89
imp 29784 503
imp 29703 29785
= 70 9872
imp 29787 89
all 29788
imp 29789 89
all 29786
imp 29791 89
imp 29790 29792
= 70 28200
imp 29794 89
all 29795
imp 29796 89
imp 29793 89
imp 29798 89
imp 29797 29799
mp 29798 4201 4201
intro 29801
intro 29802
mp 29800 4201 29803
intro 29804
dne 29805
mp 29791 4201 4201
intro 29807
intro 29808
mp 29793 29806 29809
intro 29810
dne 29811
spec 29786 17 29812
mp 29779 29813 4201
mp 29775 29814 4201
mp 345 29771 29815
= 59 16013
imp 29817 89
all 29818
imp 29819 89
* 9749 1
= 29821 1942
imp 29822 89
all 29823
imp 29824 89
imp 927 29825
= 10097 2961
imp 29827 89
all 29828
imp 29829 89
imp 927 29830
all 29831
spec 2164 127 4201
spec 29832 1 29833
spec 29826 142 29834
imp 13656 2177
imp 2280 29836
= 1283 599
imp 29838 89
all 29839
imp 29840 89
all 29837
imp 29842 89
imp 29841 29843
= 1283 606
imp 29845 89
all 29846
imp 29847 89
imp 29844 89
imp 29849 89
imp 29848 29850
mp 29849 4201 4201
intro 29852
intro 29853
mp 29851 4201 29854
intro 29855
dne 29856
mp 29842 4201 4201
intro 29858
intro 29859
mp 29844 29857 29860
intro 29861
dne 29862
spec 29837 1 29863
= 9990 28200
imp 29865 89
all 29866
imp 29867 89
imp 29825 927
imp 2291 29869
imp 29830 927
imp 2289 29871
all 29872
spec 1243 127 4201
spec 29873 1 29874
spec 29870 599 29875
mp 1387 29876 4201
= 1 1974
refl 341
law 29879
subst 29878 341 5 4201 29880
mp 29797 4201 4201
intro 29882
intro 29883
mp 29800 4201 29884
intro 29885
dne 29886
subst 29703 5 341 29881 29887
mp 29868 29877 29888
mp 13656 29864 29889
= 9990 9872
imp 29891 89
all 29892
imp 29893 89
spec 29870 282 29875
mp 1387 29895 4201
mp 29790 4201 4201
intro 29897
intro 29898
mp 29793 29806 29899
intro 29900
dne 29901
subst 29784 5 341 29881 29902
mp 29894 29896 29903
mp 2177 29890 29904
mp 455 29835 29905
subst 29820 341 5 4201 29906
mp 29763 29816 29907
mp 29759 4201 29908
intro 29909
gen 29910
mp 930 29755 29911
intro 29912
dne 29913
mp 29720 4201 29914
intro 29915
gen 29916
mp 29698 29716 29917
intro 29918
dne 29919
mp 2201 4201 29920
intro 29921
= 1 2197
= 1058 0
spec 49 17 4201
subst 29924 0 5 19448 29925
refl 9383
law 29927
subst 29923 9383 0 29926 29928
spec 102 1 4201
subst 927 0 9383 29929 29930
mp 2201 4201 29931
intro 29932
mp 1527 29922 29933
intro 29934
dne 29935
intro 29936
intro 29937
intro 29938
gen 29939
gen 29940
gen 29941
gen 29942
gen 29943
mp 2209 29671 29944
intro 29945
* 2068 1
= 29947 161
imp 29948 89
all 29949
imp 29950 89
spec 29949 1 4201
* 2068 5
= 29953 1
* 142 163
= 29955 1428
refl 10049
law 29957
subst 29956 70 5 4201 29958
= 1 29955
= 29955 1
subst 29956 70 1379 9314 29958
subst 29961 28981 28957 29017 29962
subst 29960 10049 28957 29963 29958
* 9863 5
= 29965 1
* 17 1058
* 127 28993
= 29968 1
* 1379 127
spec 9977 127 9978
* 70 127
* 163 142
= 29973 10162
refl 29972
law 29975
subst 29974 70 1379 9314 29976
= 1 29973
spec 9989 127 9995
subst 29978 29972 29967 29979 29976
subst 29969 29972 29970 29977 29980
subst 29969 29970 28957 29971 29981
* 127 1974
= 29983 341
refl 10035
law 29985
subst 29984 341 1058 29002 29986
* 9863 1
* 127 1428
= 29988 29989
spec 9993 127 9994
spec 29990 1 29991
subst 29966 10035 29967 29987 29992
subst 29966 29967 28957 29982 29993
= 29953 64
refl 1235
law 29996
subst 29995 436 2197 10165 29997
subst 29954 10034 28957 29994 29998
subst 29954 28957 10049 29964 29999
subst 29954 10049 163 29959 30000
mp 1236 29952 30001
intro 30002
mp 29951 4201 30003
intro 30004
gen 30005
mp 926 4201 30006
intro 30007
dne 30008
intro 30009
gen 30010
gen 30011
gen 30012
mp 2165 29946 30013
intro 30014
= 25 17
imp 30016 89
all 30017
imp 30018 89
imp 455 1894
all 30020
imp 30021 89
imp 371 30022
imp 30023 89
imp 30024 89
imp 584 30025
imp 30026 89
imp 30027 89
all 30028
imp 30029 89
imp 5272 30030
= 25 142
imp 30032 89
all 30033
imp 30034 89
imp 30035 2155
all 30036
spec 2158 5 4201
spec 30037 5 30038
spec 30031 1 30039
spec 107 5 4201
mp 30019 30040 30041
gen 30042
gen 30043
mp 2161 30015 30044
intro 30045
= 25 386
imp 30047 89
all 30048
imp 30049 89
imp 30050 2155
all 30051
all 30052
imp 2158 30053
all 30054
= 25 0
imp 30056 89
all 30057
imp 30058 89
imp 30059 2155
all 30060
all 30061
ind 2158
imp 503 1834
all 30064
imp 30065 89
imp 92 30066
imp 30067 89
imp 30068 89
imp 371 30069
imp 30070 89
spec 2153 1 4201
= 70 17
imp 30073 89
all 30074
imp 30075 89
imp 503 503
imp 371 30077
all 30078
imp 30079 89
imp 30076 30080
imp 30081 89
imp 30082 89
imp 927 30083
imp 30084 89
spec 1832 5 4201
mp 30059 30086 4201
subst 1767 5 0 30087 11167
spec 1842 1 4201
subst 30085 0 5 30088 30089
mp 30071 30072 30090
intro 30091
intro 30092
gen 30093
gen 30094
mp 30062 30063 30095
imp 1233 1653
= 1859 17
imp 30098 89
all 30099
imp 30100 89
imp 30101 89
imp 510 30102
imp 30103 89
imp 580 30104
imp 30105 89
imp 30097 30106
imp 30107 89
imp 30108 89
all 30109
spec 1891 5 9027
imp 2146 89
all 30112
imp 30113 89
imp 2026 89
all 30115
= 25 282
imp 30117 89
all 30118
imp 30119 89
imp 30120 2155
= 25 599
imp 30122 89
all 30123
imp 30124 89
imp 30125 2155
all 30126
spec 30127 1 4201
spec 30121 17 30128
= 7 648
imp 30130 89
all 30131
imp 30132 89
spec 354 127 13619
= 128 648
imp 30135 89
all 30136
imp 30137 89
spec 13071 386 13077
mp 30105 4201 4201
intro 30140
intro 30141
mp 30107 4201 30142
intro 30143
dne 30144
mp 580 30145 12522
mp 510 4201 4201
intro 30147
intro 30148
mp 30103 30146 30149
intro 30150
dne 30151
mp 510 30139 30152
mp 30138 30153 4201
mp 30133 30134 30154
mp 451 30129 30155
imp 2177 2010
all 30157
imp 30158 89
imp 584 30159
imp 30160 89
imp 30161 89
imp 455 30162
imp 30163 89
imp 30164 89
all 30165
imp 30166 89
spec 30165 1 4201
= 17 127
imp 2290 30169
+ 1283 127
= 30171 142
imp 30172 89
all 30173
imp 30174 89
imp 30175 89
imp 2067 30176
imp 30177 89
imp 3654 30178
imp 30179 89
imp 30170 30180
imp 30181 89
imp 2177 371
imp 584 30183
all 30184
imp 30185 89
imp 455 30186
imp 30187 89
imp 30188 89
imp 503 30189
imp 30190 89
imp 30191 30164
imp 30182 30192
imp 2288 12455
= 12064 282
imp 30195 89
all 30196
imp 30197 89
imp 30198 89
imp 770 30199
imp 30200 89
imp 12063 30201
imp 30202 89
imp 30194 30203
imp 30204 89
imp 13656 371
imp 503 30206
all 30207
imp 30208 89
imp 2177 30209
imp 30210 89
imp 30211 89
imp 371 30212
imp 30213 89
imp 13656 30183
all 30215
imp 30216 89
imp 455 30217
imp 30218 89
imp 30219 89
imp 2177 30220
imp 30221 89
imp 30214 30222
imp 30205 30223
all 30224
imp 3303 2121
= 12116 127
imp 30227 89
all 30228
imp 30229 89
imp 30230 89
imp 1011 30231
imp 30232 89
imp 12115 30233
imp 30234 89
imp 30226 30235
imp 30236 89
imp 2280 371
imp 503 30238
all 30239
imp 30240 89
imp 13656 30241
imp 30242 89
imp 30243 89
imp 371 30244
imp 30245 89
imp 2280 1903
all 30247
imp 30248 89
imp 503 30249
imp 30250 89
imp 30251 89
imp 13656 30252
imp 30253 89
imp 30246 30254
imp 30237 30255
all 30256
all 30257
spec 2151 127 4201
spec 30258 17 30259
spec 30225 5 30260
spec 30193 1 30261
mp 2138 30262 4201
mp 2026 30263 4201
mp 2146 30168 30264
intro 30265
mp 30167 4201 30266
intro 30267
gen 30268
mp 30116 30156 30269
intro 30270
dne 30271
mp 30114 4201 30272
intro 30273
gen 30274
mp 30110 30111 30275
intro 30276
dne 30277
mp 2155 4201 30278
intro 30279
subst 30085 0 5 19448 30089
mp 30071 30072 30281
intro 30282
mp 2155 4201 30283
intro 30284
mp 1527 30280 30285
intro 30286
dne 30287
intro 30288
gen 30289
gen 30290
intro 30291
gen 30292
mp 30055 30096 30293
mp 2159 30046 30294
intro 30295
imp 455 30183
all 30297
imp 30298 89
imp 455 30299
imp 30300 89
imp 30301 89
imp 584 30302
imp 30303 89
imp 30304 30164
imp 2177 1894
all 30306
imp 30307 89
imp 371 30308
imp 30309 89
imp 30310 89
imp 455 30311
imp 30312 89
imp 503 30183
all 30314
imp 30315 89
imp 455 30316
imp 30317 89
imp 30318 89
imp 371 30319
imp 30320 89
imp 30313 30321
all 30322
spec 1914 17 4201
spec 30323 127 30324
spec 30305 1 30325
= 1952 13043
imp 30327 89
all 30328
imp 30329 89
imp 30330 89
all 30331
imp 30332 89
= 8529 12584
imp 30334 89
all 30335
imp 30336 89
imp 30337 89
all 30338
imp 30339 89
imp 30191 30304
imp 30340 30341
= 12647 9798
imp 30343 89
all 30344
imp 30345 89
imp 30346 89
all 30347
imp 30348 89
imp 455 30206
all 30350
imp 30351 89
imp 2177 30352
imp 30353 89
imp 30354 89
imp 584 30355
imp 30356 89
imp 30357 30214
imp 30349 30358
all 30359
+ 142 9686
= 30361 9688
imp 30362 89
all 30363
imp 30364 89
imp 30365 89
all 30366
imp 30367 89
imp 584 30238
all 30369
imp 30370 89
imp 13656 30371
imp 30372 89
imp 30373 89
imp 503 30374
imp 30375 89
imp 30376 30246
imp 30368 30377
all 30378
all 30379
spec 2031 127 4201
spec 30380 5 30381
spec 30360 17 30382
spec 30342 1 30383
imp 2290 1520
= 3668 142
imp 30386 89
all 30387
imp 30388 89
imp 30389 89
imp 2077 30390
imp 30391 89
imp 3654 30392
imp 30393 89
imp 30385 30394
imp 30395 89
= 12671 12584
imp 30397 89
all 30398
imp 30399 89
imp 30400 89
all 30401
imp 30402 89
imp 30396 30403
spec 9003 127 9004
spec 30404 5 30405
mp 2138 30406 4201
mp 30333 30384 30407
mp 2026 30408 4201
mp 2018 30326 30409
intro 30410
intro 30411
gen 30412
gen 30413
gen 30414
gen 30415
mp 2152 30296 30416
intro 30417
+ 163 1
= 30419 142
imp 30420 89
imp 2036 30421
imp 30422 89
imp 30423 89
all 30424
imp 30425 89
imp 580 30426
imp 30427 89
imp 11935 30428
imp 30429 89
imp 30430 89
all 30431
imp 11134 89
imp 510 30433
imp 30434 89
imp 30435 89
all 30436
imp 30437 89
imp 328 30438
imp 30439 89
imp 2054 30440
imp 30441 89
imp 30442 89
all 30443
imp 30444 89
spec 2062 17 4201
spec 30445 5 30446
= 1975 11918
imp 30448 89
all 30449
imp 30450 89
imp 30451 89
all 30452
imp 30453 89
spec 30452 1 4201
+ 127 12259
= 12965 30456
spec 2111 0 4201
= 1930 1
+ 163 17
= 30460 1
+ 142 19678
= 1 30462
= 30462 1
= 30462 143
refl 30456
law 30466
subst 30465 12259 0 28114 30467
subst 30464 12913 127 12915 30468
subst 30463 30456 127 30469 30467
= 162 282
imp 30471 89
imp 2077 30472
imp 30473 89
imp 30474 89
all 30475
imp 30476 89
imp 447 30477
imp 30478 89
imp 1544 30479
imp 30480 89
imp 1350 8981
= 11955 282
imp 30483 89
all 30484
imp 30485 89
imp 30486 89
imp 2036 30487
imp 30488 89
imp 447 30489
imp 30490 89
imp 30482 30491
imp 30492 89
imp 30493 30420
imp 30481 30494
+ 9749 1
= 30496 599
imp 30497 89
imp 12080 30498
imp 30499 89
imp 30500 89
all 30501
imp 30502 89
imp 3654 30503
imp 30504 89
imp 15427 30505
imp 30506 89
imp 2290 11121
= 3668 599
imp 30509 89
all 30510
imp 30511 89
imp 30512 89
imp 2077 30513
imp 30514 89
imp 3654 30515
imp 30516 89
imp 30508 30517
imp 30518 89
imp 30519 2079
imp 30507 30520
all 30521
= 2037 606
imp 30523 89
imp 2036 30524
imp 30525 89
imp 30526 89
all 30527
imp 30528 89
imp 580 30529
imp 30530 89
imp 1417 30531
imp 30532 89
imp 1233 19356
= 1859 606
imp 30535 89
all 30536
imp 30537 89
imp 30538 89
imp 510 30539
imp 30540 89
imp 580 30541
imp 30542 89
imp 30534 30543
imp 30544 89
= 1844 599
imp 30545 30546
imp 30533 30547
all 30548
all 30549
spec 2107 127 4201
spec 30550 17 30551
spec 30522 1 30552
spec 30495 5 30553
mp 30430 30554 4201
mp 3713 30555 4201
subst 30461 127 30456 30470 30556
+ 1379 5
= 1 30460
= 30460 42
refl 1877
law 30561
subst 30560 70 1379 9314 30562
subst 30559 1877 30558 30563 30562
+ 5 1379
spec 6399 1379 6400
= 1930 25
refl 12965
law 30568
subst 30567 70 1379 9314 30569
subst 30459 30565 30558 30566 30570
subst 30459 30558 1877 30564 30571
subst 30459 1877 30456 30557 30572
mp 30457 30458 30573
intro 30574
mp 2113 30455 30575
intro 30576
mp 30454 4201 30577
intro 30578
gen 30579
mp 30432 30447 30580
intro 30581
dne 30582
intro 30583
gen 30584
gen 30585
gen 30586
mp 2120 30418 30587
intro 30588
+ 2068 1
= 30590 282
imp 30591 89
imp 2077 30592
imp 30593 89
imp 30594 89
all 30595
imp 30596 89
imp 447 30597
imp 30598 89
imp 1351 30599
imp 30600 89
imp 30493 2041
imp 30601 30602
imp 447 30603
imp 30519 2082
imp 30507 30605
imp 3654 30606
all 30607
imp 30546 89
imp 510 30609
imp 30610 89
imp 30545 30611
imp 30533 30612
imp 580 30613
all 30614
all 30615
spec 2101 127 4201
spec 30616 17 30617
spec 30608 5 30618
spec 30604 1 30619
mp 580 30620 12522
mp 2048 30621 4201
mp 1870 30622 4201
mp 1845 4201 4201
intro 30624
intro 30625
mp 1847 30623 30626
intro 30627
dne 30628
mp 1845 4201 30629
intro 30630
= 532 1
spec 3 1 4201
= 532 13
= 436 1
= 436 1379
subst 30636 17 0 4201 29512
subst 30635 3632 0 12917 30637
refl 1844
law 30639
subst 30634 69 0 30638 30640
subst 30632 2 1 30633 30641
subst 30632 1 127 12533 30642
mp 1845 4201 30643
intro 30644
mp 1234 30631 30645
intro 30646
dne 30647
intro 30648
intro 30649
gen 30650
gen 30651
gen 30652
gen 30653
mp 2108 30589 30654
intro 30655
mp 2045 4201 4201
intro 30657
intro 30658
mp 2047 4201 30659
intro 30660
dne 30661
mp 580 30662 4201
= 532 142
imp 30664 89
imp 2126 30665
imp 30666 89
+ 2396 1
= 30668 599
imp 30669 89
imp 12080 30670
imp 30671 89
imp 2121 89
imp 13331 30673
+ 2068 5
= 30675 282
imp 30676 89
imp 598 30677
imp 30678 89
+ 2396 17
= 30680 599
imp 30681 89
imp 12566 30682
imp 30683 89
imp 12321 12370
imp 30684 30685
= 649 606
imp 30687 89
all 30688
imp 30689 89
+ 2437 127
= 30691 606
imp 30692 89
imp 30690 30693
imp 30694 89
= 282 5
imp 30696 13332
imp 30697 89
imp 12341 30698
imp 30695 30699
all 30700
+ 23312 17
= 30702 777
imp 30703 89
imp 12352 30704
imp 30705 89
= 599 5
imp 30707 2085
imp 30708 89
imp 12367 30709
imp 30706 30710
all 30711
all 30712
spec 12398 127 12414
spec 30713 5 30714
spec 30701 1 30715
spec 30686 17 30716
mp 30679 30717 4201
mp 12296 30718 4201
mp 2121 4201 4201
intro 30720
intro 30721
mp 30674 30719 30722
intro 30723
dne 30724
subst 30672 5 17 30725 4201
intro 30726
mp 12296 30727 12430
mp 2073 4201 30728
intro 30729
gen 30730
mp 12289 4201 30731
intro 30732
dne 30733
intro 30734
mp 12290 30735 12444
intro 30736
mp 2126 30737 12452
intro 30738
mp 447 12465 4201
mp 12293 30739 30740
intro 30741
mp 2038 4201 4201
intro 30743
intro 30744
mp 2040 4201 30745
intro 30746
dne 30747
mp 2038 30742 30748
intro 30749
mp 2036 4201 4201
intro 30751
intro 30752
mp 2040 4201 30753
intro 30754
dne 30755
mp 2036 30750 30756
intro 30757
mp 2041 30758 4201
mp 30667 4201 30759
intro 30760
gen 30761
mp 2043 30663 30762
intro 30763
dne 30764
intro 30765
intro 30766
intro 30767
gen 30768
gen 30769
gen 30770
gen 30771
mp 2102 30656 30772
intro 30773
spec 11842 142 11847
mp 11832 30775 11857
intro 12428
intro 30777
mp 2072 4201 30778
intro 30779
dne 30780
mp 2067 30776 30781
mp 3654 15111 30782
= 142 17
imp 2083 89
imp 30784 30785
imp 30786 89
= 649 6
imp 30788 89
all 30789
imp 30790 89
* 208 142
+ 30792 127
= 30793 599
imp 30794 89
imp 30791 30795
imp 30796 89
* 208 17
+ 30798 5
= 30799 599
imp 30800 89
imp 188 30801
imp 30802 89
= 128 282
imp 30804 89
all 30805
imp 30806 89
= 1344 127
imp 30808 89
all 30809
imp 30810 89
= 13238 5
imp 30812 89
all 30813
imp 30814 89
= 8 599
imp 30816 89
all 30817
imp 30818 89
imp 30819 12342
imp 30815 30820
spec 229 142 4201
spec 30821 17 30822
= 752 183
imp 30824 89
all 30825
imp 30826 89
* 6 127
+ 30828 17
= 30829 606
+ 58 142
= 30831 606
imp 30832 451
imp 30830 30833
imp 30827 30834
= 649 386
imp 30836 89
all 30837
imp 30838 89
* 183 5
+ 30840 127
= 30841 777
* 183 1
+ 30843 282
= 30844 777
imp 30845 219
imp 30842 30846
imp 30839 30847
all 30848
= 2523 648
imp 30850 89
all 30851
imp 30852 89
+ 3836 142
= 30854 810
= 674 810
imp 30856 219
imp 30855 30857
imp 30853 30858
all 30859
all 30860
= 656 1249
= 659 1249
imp 30863 219
imp 30862 30864
imp 654 30865
all 30866
all 30867
all 30868
= 656 2811
= 659 2811
imp 30871 219
imp 30870 30872
imp 654 30873
all 30874
all 30875
all 30876
all 30877
spec 668 599 4201
spec 30878 1 30879
spec 30869 5 30880
spec 30861 127 30881
spec 30849 17 30882
spec 30835 142 30883
mp 188 30884 4201
mp 30800 30885 4201
mp 30794 30886 4201
mp 30811 30823 30887
= 2523 183
imp 30889 89
all 30890
imp 30891 89
* 6 282
+ 30893 142
= 30894 606
+ 58 17
= 30896 606
imp 30897 30819
imp 30895 30898
imp 30892 30899
= 3357 386
imp 30901 89
all 30902
imp 30903 89
+ 30840 282
= 30905 777
+ 30843 127
= 30907 777
imp 30908 219
imp 30906 30909
imp 30904 30910
all 30911
= 3326 648
imp 30913 89
all 30914
imp 30915 89
+ 3836 599
= 30917 810
imp 30918 30857
imp 30916 30919
all 30920
all 30921
spec 30869 127 30880
spec 30922 5 30923
spec 30912 142 30924
spec 30900 17 30925
mp 30791 30926 4201
mp 30794 30927 4201
mp 30800 30928 4201
mp 30807 30888 30929
mp 30784 4201 30930
+ 30792 5
= 30793 30932
= 8553 42
imp 30934 30784
= 8018 13
imp 30936 30696
all 30937
spec 46 127 4201
spec 30938 5 30939
spec 30935 30792 30940
= 30894 1
= 606 1
= 30829 30896
subst 11121 142 17 30930 15173
refl 30799
law 30946
subst 30944 17 142 30945 30947
= 1 30829
subst 30949 30799 599 4201 30947
subst 30943 30799 30932 30948 30950
subst 30942 599 30932 30951 4201
mp 30933 30941 30952
mp 2083 30931 30953
intro 30954
intro 30955
mp 30800 4201 4201
intro 30957
intro 30958
mp 30802 4201 30959
intro 30960
dne 30961
mp 30800 30956 30962
intro 30963
mp 188 4201 4201
intro 30965
intro 30966
mp 30802 4201 30967
intro 30968
dne 30969
mp 188 30964 30970
intro 30971
+ 1058 17
= 30973 606
imp 30974 89
imp 11431 30975
imp 30976 89
subst 30977 282 208 4201 4201
mp 30803 30972 30978
intro 30979
mp 30794 4201 4201
intro 30981
intro 30982
mp 30796 4201 30983
intro 30984
dne 30985
mp 30794 30980 30986
intro 30987
mp 30791 4201 4201
intro 30989
intro 30990
mp 30796 4201 30991
intro 30992
dne 30993
mp 30791 30988 30994
intro 30995
= 2523 5
imp 30997 89
all 30998
imp 30999 89
+ 8532 142
= 31001 606
imp 31002 89
imp 31000 31003
imp 31004 89
subst 31005 282 208 4201 4201
mp 30797 30996 31006
mp 30787 4201 31007
intro 31008
gen 31009
mp 15110 30783 31010
intro 31011
dne 31012
intro 31013
intro 31014
gen 31015
gen 31016
gen 31017
gen 31018
gen 31019
gen 31020
mp 2095 30774 31021
intro 31022
= 1844 142
imp 31024 89
imp 510 31025
imp 31026 89
imp 31027 89
all 31028
imp 31029 89
imp 31030 89
all 31031
imp 31032 89
imp 332 31033
spec 1856 5 4201
spec 31034 1 31035
mp 332 31036 13643
imp 30432 89
imp 2082 89
all 31039
imp 31040 89
imp 447 31041
imp 31042 89
imp 11954 31043
imp 31044 89
imp 31045 89
all 31046
imp 31047 89
spec 31046 5 4201
imp 2041 30601
imp 2082 30507
all 31051
imp 30611 30533
all 31053
all 31054
spec 2052 127 4201
spec 31055 17 31056
spec 31052 5 31057
spec 31050 1 31058
mp 1848 31059 4201
mp 2048 31049 31060
intro 31061
mp 31048 4201 31062
intro 31063
gen 31064
mp 1850 4201 31065
intro 31066
dne 31067
mp 31038 4201 31068
intro 31069
gen 31070
mp 1853 31037 31071
intro 31072
dne 31073
mp 2061 4201 31074
intro 31075
imp 206 12204
+ 12255 1
= 31078 17
imp 31079 89
imp 466 31080
imp 31081 89
imp 31082 89
all 31083
imp 31084 89
imp 332 31085
imp 31086 89
imp 31077 31087
imp 31088 89
spec 2059 0 4201
mp 31077 4201 12252
spec 5535 1 5536
mp 332 31092 4201
mp 5533 31093 13339
intro 31094
dne 31095
intro 31096
mp 31086 31091 31097
intro 31098
mp 31089 31090 31099
intro 31100
mp 2061 4201 31101
intro 31102
mp 207 31076 31103
intro 31104
dne 31105
gen 31106
gen 31107
mp 2063 31023 31108
intro 31109
spec 5535 17 5536
= 319 183
imp 31112 89
all 31113
imp 31114 89
imp 201 332
imp 31115 31116
spec 11845 208 11846
spec 31117 17 31118
spec 11853 1 11854
mp 112 31120 13638
mp 323 31119 31121
mp 1847 4201 30149
intro 31123
dne 31124
mp 510 31122 31125
mp 580 31111 31126
mp 12515 31127 18456
intro 31128
dne 31129
intro 31130
mp 1417 4201 31131
spec 2042 1 4201
mp 1848 31133 4201
intro 31134
intro 31135
mp 2045 31132 31136
intro 31137
intro 31138
gen 31139
gen 31140
gen 31141
gen 31142
mp 2053 31110 31143
intro 31144
spec 1940 1 4201
spec 1939 5 31146
= 3747 11674
imp 31148 89
all 31149
imp 31150 89
imp 31151 89
all 31152
imp 31153 89
+ 142 70
= 11673 31155
imp 31156 89
all 31157
imp 31158 89
imp 31159 89
all 31160
imp 31161 89
= 11878 9057
imp 31163 89
all 31164
imp 31165 89
imp 31166 89
all 31167
imp 31168 89
= 11725 3622
imp 31170 89
all 31171
imp 31172 89
imp 31173 89
all 31174
imp 31175 89
= 11878 3622
imp 31177 89
all 31178
imp 31179 89
imp 31180 89
all 31181
imp 31182 89
imp 31176 31183
imp 31169 31184
= 11897 1985
imp 31186 89
all 31187
imp 31188 89
imp 31189 89
all 31190
imp 31191 89
imp 1983 11904
imp 31192 31193
all 31194
spec 1972 1 4201
spec 1971 5 31196
spec 31195 17 31197
spec 31185 0 31198
imp 31176 9064
spec 1995 1 4201
spec 1994 17 31201
spec 31200 5 31202
= 70 282
imp 31204 89
all 31205
imp 31206 89
imp 12583 31176
imp 31207 31208
= 341 599
imp 31210 89
all 31211
imp 31212 89
imp 12686 1983
imp 31213 31214
all 31215
spec 2005 1 4201
spec 2004 127 31217
spec 31216 17 31218
spec 31209 5 31219
mp 2015 4201 4201
intro 31221
intro 31222
mp 2017 4201 31223
intro 31224
dne 31225
mp 584 4201 4201
intro 31227
intro 31228
mp 2014 31226 31229
intro 31230
dne 31231
mp 584 31220 31232
mp 1951 31233 4201
mp 3755 31203 31234
mp 31162 31199 31235
spec 2008 1 4201
spec 2007 17 31237
mp 503 4201 4201
intro 31239
intro 31240
mp 2017 4201 31241
intro 31242
dne 31243
mp 503 31238 31244
mp 31154 31236 31245
mp 11681 31147 31246
mp 371 4201 31247
mp 584 4201 31232
imp 2177 503
imp 455 31250
all 31251
imp 31252 89
imp 31207 31253
imp 31254 89
imp 31255 89
imp 11606 31256
mp 31255 4201 4201
intro 31258
intro 31259
mp 31257 4201 31260
intro 31261
dne 31262
mp 31252 4201 4201
intro 31264
intro 31265
mp 31254 31263 31266
intro 31267
dne 31268
spec 31251 1 31269
+ 282 69
= 31271 11674
imp 31272 89
all 31273
imp 31274 89
imp 31275 89
all 31276
imp 31277 89
spec 1939 127 31146
= 31271 31155
imp 31280 89
all 31281
imp 31282 89
imp 31283 89
all 31284
imp 31285 89
+ 599 163
= 31287 9057
imp 31288 89
all 31289
imp 31290 89
imp 31291 89
all 31292
imp 31293 89
= 31287 3622
imp 31295 89
all 31296
imp 31297 89
imp 31298 89
all 31299
imp 31300 89
imp 31176 31301
imp 31294 31302
+ 606 1974
= 31304 1985
imp 31305 89
all 31306
imp 31307 89
imp 31308 89
all 31309
imp 31310 89
= 31304 1976
imp 31312 89
all 31313
imp 31314 89
imp 31315 89
all 31316
imp 31317 89
imp 1983 31318
imp 31311 31319
all 31320
spec 1971 127 31196
spec 31321 17 31322
spec 31303 0 31323
= 3747 12821
imp 31325 89
all 31326
imp 31327 89
imp 31328 89
all 31329
imp 31330 89
spec 31200 127 31202
= 70 599
imp 31333 89
all 31334
imp 31335 89
imp 12654 31176
imp 31336 31337
= 341 606
imp 31339 89
all 31340
imp 31341 89
imp 9704 1983
imp 31342 31343
all 31344
spec 2004 142 31217
spec 31345 17 31346
spec 31338 127 31347
mp 455 31348 4201
imp 12606 12641
spec 12704 127 12705
spec 31350 17 31351
mp 3688 31352 4201
mp 30340 31349 31353
mp 31331 31332 31354
mp 31286 31324 31355
mp 503 31238 4201
mp 31154 31356 31357
mp 31278 31279 31358
mp 584 31270 31359
mp 455 31360 4201
intro 31361
intro 31362
gen 31363
mp 2020 31249 31364
intro 31365
mp 2023 31248 31366
intro 31367
intro 31368
intro 31369
gen 31370
gen 31371
gen 31372
gen 31373
mp 2032 31145 31374
intro 31375
= 1975 11886
imp 31377 89
all 31378
imp 31379 89
imp 31380 89
all 31381
imp 31382 89
+ 17 19678
= 31384 1931
imp 31385 89
all 31386
imp 31387 89
spec 31381 0 4201
= 12964 11674
spec 31386 1 4201
= 31384 1
= 163 1
+ 0 163
= 1 31394
= 31394 1
+ 0 1379
spec 3 1379 4201
= 31394 2
refl 11674
law 31400
subst 31399 70 1379 9314 31401
subst 31396 31397 1379 31398 31402
subst 31395 11674 1379 31403 31401
subst 31393 1379 11674 31404 9314
subst 9232 70 5 4201 29618
subst 2084 70 11674 31405 31406
= 31384 25
refl 12964
law 31409
subst 31408 12259 0 28114 31410
subst 31392 6307 5 6869 31411
subst 31392 5 11674 31407 31412
mp 31390 31391 31413
intro 31414
mp 31388 31389 31415
intro 31416
mp 31383 4201 31417
intro 31418
gen 31419
mp 926 4201 31420
intro 31421
dne 31422
intro 31423
gen 31424
gen 31425
mp 2009 31376 31426
intro 31427
= 12647 12094
imp 31429 89
all 31430
imp 31431 89
imp 31432 89
all 31433
imp 31434 89
+ 599 9686
+ 282 3086
= 31436 31437
imp 31438 89
all 31439
imp 31440 89
imp 31441 89
all 31442
imp 31443 89
* 606 436
+ 282 31445
= 31446 12094
imp 31447 89
all 31448
imp 31449 89
spec 31442 69 4201
* 599 69
+ 142 31452
+ 127 10098
= 31453 31454
spec 31448 70 4201
= 31446 1
* 8515 5
+ 142 31458
* 8753 17
+ 282 31460
= 31461 1
+ 127 10097
* 8753 5
+ 142 31464
= 31465 1
* 1 8633
+ 31467 127
* 606 163
+ 142 31469
= 1 31470
= 31470 1
+ 127 31467
spec 8554 31467 8555
= 31470 143
= 31469 1
* 599 1379
* 606 9291
= 31478 1
* 1 8515
* 5 8753
= 31481 59
spec 19089 17 19090
refl 31480
law 31484
subst 31482 8515 8633 31483 31485
* 8573 17
* 845 1
* 5 2337
= 31488 31489
spec 85 599 9931
spec 31490 17 31491
* 2965 17
* 8505 127
= 31494 1058
refl 31493
law 31496
subst 31495 2965 8573 19091 31497
= 1 31494
* 9686 1
* 777 59
= 31500 31501
all 31502
spec 86 599 4201
spec 31503 1 31504
spec 9946 17 31505
subst 31499 31493 31477 31506 31497
subst 31479 31493 31487 31498 31507
subst 31479 31487 31480 31492 31508
subst 31479 31480 31467 31486 31509
= 31469 2337
refl 10098
law 31512
subst 31511 70 1379 9314 31513
subst 31476 31477 31467 31510 31514
refl 31454
law 31516
subst 31475 10098 31467 31515 31517
subst 31472 31473 31468 31474 31518
subst 31471 31454 31468 31519 31517
= 31465 143
= 31464 1
* 8647 5
= 31523 1
* 17 8573
* 127 845
= 31526 1
* 1379 599
spec 9977 599 9978
* 70 599
* 163 606
= 31531 19088
refl 31530
law 31533
subst 31532 70 1379 9314 31534
= 1 31531
spec 9989 599 9995
subst 31536 31530 31525 31537 31534
subst 31527 31530 31528 31535 31538
subst 31527 31528 31467 31529 31539
* 127 8505
= 31541 341
refl 10086
law 31543
subst 31542 2965 8573 19091 31544
* 127 2337
= 10250 31546
spec 9993 599 9994
spec 31547 1 31548
subst 31524 10086 31525 31545 31549
subst 31524 31525 31467 31540 31550
= 31464 64
refl 10097
law 31553
subst 31552 8515 8633 31483 31554
subst 31522 10085 31467 31551 31555
refl 31463
law 31557
subst 31521 10097 31467 31556 31558
subst 31466 31473 31468 31474 31559
subst 31466 31468 31454 31520 31560
+ 142 64
= 8529 31562
= 1 8753
refl 8515
law 31565
subst 31564 8515 282 4201 31566
subst 31563 282 8515 31567 8616
subst 8613 31463 31454 31561 31568
subst 8657 1944 31454 31569 4201
+ 282 1379
= 31461 31571
refl 31459
law 31573
subst 31572 8515 282 4201 31574
subst 31462 1943 31454 31570 31575
* 5 8633
+ 31577 142
= 1 31461
+ 142 31577
spec 8019 31577 8020
= 31461 1344
= 31460 1
* 8633 5
* 8647 17
= 31585 1
* 17 937
* 127 8602
= 31588 1
* 9383 599
spec 10036 599 10039
* 69 599
* 436 606
= 31593 19088
refl 31592
law 31595
subst 31594 69 9383 10044 31596
= 1 31593
spec 10050 599 10051
subst 31598 31592 31587 31599 31596
subst 31589 31592 31590 31597 31600
subst 31589 31590 31577 31591 31601
* 17 2961
* 127 9767
= 31604 341
spec 19089 5 19090
refl 31603
law 31607
subst 31605 2961 937 31606 31608
spec 31547 5 31548
subst 31586 31603 31587 31609 31610
subst 31586 31587 31577 31602 31611
= 31460 1379
refl 31458
law 31614
subst 31613 8515 8633 31483 31615
subst 31583 31584 31577 31612 31616
subst 31582 31458 31577 31617 31574
subst 31462 31580 31578 31581 31618
subst 31579 31459 31578 31619 31574
= 31446 1344
= 31445 1
* 599 9383
* 606 2197
= 31624 1
* 5 8515
* 17 8753
= 31627 70
refl 31626
law 31629
subst 31628 8515 8633 31483 31630
* 937 17
* 17 2337
= 10200 31633
spec 10037 599 10038
spec 31634 17 31635
* 2961 17
* 9767 127
= 31638 1058
refl 31637
law 31640
subst 31639 2961 937 31606 31641
= 1 31638
* 9767 1
* 606 70
= 31644 31645
spec 31503 5 31504
spec 31646 17 31647
subst 31643 31637 31623 31648 31641
subst 31625 31637 31632 31642 31649
subst 31625 31632 31626 31636 31650
subst 31625 31626 31577 31631 31651
= 31445 2337
refl 31452
law 31654
subst 31653 69 9383 10044 31655
subst 31622 31623 31577 31652 31656
refl 31453
law 31658
subst 31621 31452 31577 31657 31659
subst 31457 31580 31578 31581 31660
subst 31457 31578 31459 31620 31661
subst 31457 31459 31454 31576 31662
mp 31455 31456 31663
intro 31664
mp 31450 31451 31665
intro 31666
mp 31444 4201 31667
intro 31668
gen 31669
mp 1947 4201 31670
intro 31671
dne 31672
mp 31435 4201 31673
intro 31674
gen 31675
mp 1950 4201 31676
intro 31677
dne 31678
mp 11758 4201 31679
intro 31680
gen 31681
mp 1999 4201 31682
intro 31683
dne 31684
intro 31685
intro 31686
gen 31687
gen 31688
gen 31689
gen 31690
mp 2006 31428 31691
intro 31692
spec 30338 1 4201
= 1976 1975
spec 30328 5 4201
+ 142 9749
= 1 31697
refl 1975
law 31699
subst 31698 1975 1976 4201 31700
mp 31695 31696 31701
intro 31702
mp 30330 31694 31703
intro 31704
mp 30340 4201 31705
intro 31706
gen 31707
mp 1979 4201 31708
intro 31709
dne 31710
mp 30333 4201 31711
intro 31712
gen 31713
mp 1982 4201 31714
intro 31715
dne 31716
intro 31717
gen 31718
gen 31719
gen 31720
mp 1996 31693 31721
intro 31722
= 9759 31437
imp 31724 89
all 31725
imp 31726 89
imp 31727 89
all 31728
imp 31729 89
+ 777 5550
+ 599 3191
= 31731 31732
imp 31733 89
all 31734
imp 31735 89
imp 31736 89
all 31737
imp 31738 89
* 777 148
+ 606 31740
= 31741 31437
imp 31742 89
all 31743
imp 31744 89
spec 31737 150 4201
* 606 150
+ 599 31747
* 606 25
+ 142 31749
= 31748 31750
spec 31743 25 4201
= 31741 1
+ 8754 8505
+ 606 25394
+ 31755 18981
= 31756 1
+ 282 9767
+ 31758 8505
+ 599 12379
+ 31760 18981
= 31761 1
+ 12647 9767
+ 599 18981
+ 31764 12379
= 31765 1
+ 12094 9767
+ 9816 12379
= 31768 1
+ 8602 142
+ 19088 31770
* 777 150
+ 282 31772
= 1 31773
= 31773 1
+ 19088 8602
+ 142 31776
* 127 777
+ 1012 31778
+ 282 31779
= 31780 1
+ 142 8602
+ 19088 31782
+ 282 31778
+ 1012 31784
+ 1012 1
= 31785 31786
spec 8019 8602 8020
refl 31783
law 31789
subst 31787 31782 31770 31788 31790
+ 282 31786
+ 1012 1344
= 31792 31793
+ 599 8
+ 5 13238
= 31795 31796
all 31797
spec 34 142 4201
spec 31798 19088 31799
spec 31794 8602 31800
subst 31781 31783 31771 31791 31801
= 31773 1344
= 31772 1
* 606 42
* 777 3606
= 31806 1
+ 2337 9767
+ 9686 12379
= 31809 1
+ 19088 9767
+ 1012 12379
= 31812 31786
= 3086 20016
spec 66 606 4201
spec 31814 17 31815
refl 31811
law 31817
subst 31813 9767 8602 31816 31818
+ 1 12379
= 31809 31820
spec 31814 1 31815
refl 31808
law 31823
subst 31821 2337 19088 31822 31824
subst 31810 31811 31776 31819 31825
* 810 8
+ 5550 3191
= 31827 31828
all 31829
spec 74 606 4201
spec 31830 1 31831
spec 23324 17 31832
subst 31807 31808 31776 31826 31833
= 31772 3086
refl 31749
law 31836
subst 31835 25 42 13025 31837
subst 31804 31805 31776 31834 31838
refl 31750
law 31840
subst 31803 31749 31776 31839 31841
subst 31775 31777 31771 31802 31842
subst 31774 31750 31771 31843 31841
+ 19088 142
+ 31845 8602
+ 1012 282
+ 31847 31778
= 31848 1
+ 31847 1
= 31850 31793
+ 21198 5
+ 31852 1
+ 21198 8
= 31853 31854
all 31855
spec 23 19088 4201
spec 31856 142 31857
spec 31851 8602 31858
subst 31849 31783 31771 31791 31859
+ 31845 9767
+ 31847 12379
= 31862 31850
refl 31861
law 31864
subst 31863 9767 8602 31816 31865
= 31768 31820
= 9816 1
+ 142 19088
spec 8019 19088 8020
= 9816 1344
refl 12094
law 31872
subst 31871 2337 19088 31822 31873
subst 31868 31869 31845 31870 31874
refl 31767
law 31876
subst 31867 12094 31845 31875 31877
subst 31769 31861 31846 31866 31878
subst 31769 31846 31771 31860 31879
subst 31769 31771 31750 31844 31880
= 31765 31820
refl 31763
law 31883
subst 31882 12647 12094 4201 31884
subst 31766 31767 31750 31881 31885
+ 8602 282
+ 845 31887
= 1 31765
+ 845 282
+ 31890 8602
+ 21440 599
+ 31892 31778
= 31893 1
+ 282 8602
+ 845 31895
+ 599 31778
+ 21440 31897
+ 21440 1
= 31898 31899
spec 19057 8602 19058
refl 31896
law 31902
subst 31900 31895 31887 31901 31903
+ 31892 1
+ 21440 13238
= 31905 31906
+ 20609 5
+ 31908 1
+ 20609 8
= 31909 31910
all 31911
spec 23 845 4201
spec 31912 282 31913
spec 31907 8602 31914
subst 31894 31896 31888 31904 31915
+ 31890 9767
+ 31892 12379
= 31918 31905
refl 31917
law 31920
subst 31919 9767 8602 31816 31921
= 31764 1
+ 282 845
spec 19057 845 19058
= 31764 13238
spec 31814 5 31815
refl 12647
law 31928
subst 31926 8505 845 31927 31929
subst 31923 31924 31890 31925 31930
subst 31882 12647 31890 31931 31884
subst 31766 31917 31891 31922 31932
subst 31766 31891 31888 31916 31933
subst 31889 31763 31888 31934 31884
+ 31887 845
+ 31778 599
+ 31937 21440
= 31938 1
+ 8602 31890
+ 31778 31899
+ 31778 1
+ 21440 31942
= 31941 31943
* 142 810
+ 31945 8
+ 31945 1
+ 5 31947
= 31946 31948
all 31949
spec 34 8602 4201
spec 31950 845 31951
spec 31944 282 31952
+ 8602 31924
+ 599 21440
+ 31778 31955
= 31956 31942
refl 31954
law 31958
subst 31957 31924 31890 31925 31959
+ 31937 1
+ 31778 13238
= 31961 31962
+ 31945 5
+ 31964 1
= 31965 31946
all 31966
spec 23 8602 4201
spec 31967 282 31968
spec 31963 845 31969
subst 31939 31954 31940 31960 31970
subst 31939 31940 31888 31953 31971
+ 31887 8505
+ 31937 18981
= 31974 31961
refl 31973
law 31976
subst 31975 8505 845 31927 31977
+ 1 18981
= 31761 31979
= 31760 1
= 31760 13238
refl 31758
law 31983
subst 31982 9767 8602 31816 31984
subst 31981 31895 31887 31901 31985
refl 31759
law 31987
subst 31980 31758 31887 31986 31988
subst 31762 31973 31936 31978 31989
subst 31762 31936 31888 31972 31990
subst 31762 31888 31763 31935 31991
subst 31762 31763 31750 31886 31992
= 31756 31979
refl 31754
law 31995
subst 31994 8754 31758 4201 31996
subst 31757 31759 31750 31993 31997
+ 8647 599
+ 845 31999
= 1 31756
+ 31999 845
* 142 777
+ 32003 606
+ 32004 21440
= 32005 1
+ 845 599
+ 8647 32007
+ 32003 31899
+ 32003 1
+ 21440 32010
= 32009 32011
* 282 810
+ 32013 8
+ 32013 1
+ 5 32015
= 32014 32016
all 32017
spec 34 8647 4201
spec 32018 845 32019
spec 32012 599 32020
+ 599 845
+ 8647 32022
+ 606 21440
+ 32003 32024
= 32025 32010
spec 23267 845 23268
refl 32023
law 32028
subst 32026 32022 32007 32027 32029
+ 32004 1
+ 32003 2292
= 32031 32032
+ 32013 5
+ 32034 1
= 32035 32014
all 32036
spec 23 8647 4201
spec 32037 599 32038
spec 32033 845 32039
subst 32006 32023 32008 32030 32040
subst 32006 32008 32000 32021 32041
+ 31999 8505
+ 32004 18981
= 32044 32031
refl 32043
law 32046
subst 32045 8505 845 31927 32047
= 31755 1
+ 599 8647
spec 23267 8647 23268
= 31755 2292
spec 31814 127 31815
refl 8754
law 32054
subst 32052 8753 8647 32053 32055
subst 32049 32050 31999 32051 32056
subst 31994 8754 31999 32057 31996
subst 31757 32043 32002 32048 32058
subst 31757 32002 32000 32042 32059
subst 32001 31754 32000 32060 31996
+ 845 8647
+ 599 32062
+ 21440 32003
+ 606 32064
= 32065 1
+ 845 32050
+ 606 32003
+ 21440 32068
= 32069 31899
refl 32067
law 32071
subst 32070 32050 31999 32051 32072
+ 606 31899
+ 21440 2292
= 32074 32075
spec 24088 845 24089
spec 32076 8647 32077
subst 32066 32067 32000 32073 32078
= 31741 2292
= 31740 1
* 606 3606
* 777 3559
= 32083 1
+ 8505 8753
+ 18981 25394
= 32086 1
+ 845 8753
+ 21440 25394
= 32089 31899
refl 32088
law 32091
subst 32090 8753 8647 32053 32092
+ 1 25394
= 32086 32094
refl 32085
law 32096
subst 32095 8505 845 31927 32097
subst 32087 32088 32062 32093 32098
* 777 25
+ 18981 3086
= 32100 32101
spec 31830 5 31831
spec 32102 127 32103
subst 32084 32085 32062 32099 32104
= 31740 3086
spec 8554 5 8555
refl 31747
law 32108
subst 32106 150 3606 32107 32109
subst 32081 32082 32062 32105 32110
refl 31748
law 32112
subst 32080 31747 32062 32111 32113
subst 31753 32063 32000 32079 32114
subst 31753 32000 31754 32061 32115
subst 31753 31754 31750 31998 32116
mp 31751 31752 32117
intro 32118
mp 31745 31746 32119
intro 32120
mp 31739 4201 32121
intro 32122
gen 32123
mp 31431 4201 32124
intro 32125
dne 32126
mp 31730 4201 32127
intro 32128
gen 32129
mp 31434 4201 32130
intro 32131
dne 32132
mp 12867 4201 32133
intro 32134
gen 32135
mp 1947 4201 32136
intro 32137
dne 32138
mp 12860 4201 32139
intro 32140
gen 32141
mp 1950 4201 32142
intro 32143
dne 32144
intro 32145
intro 32146
gen 32147
gen 32148
gen 32149
gen 32150
mp 1973 31723 32151
intro 32152
+ 127 161
= 1428 32154
imp 32155 89
all 32156
imp 32157 89
= 1428 161
imp 32159 89
all 32160
imp 32161 89
= 1283 8562
imp 32163 89
all 32164
imp 32165 89
imp 32166 19344
imp 1287 32167
= 2965 18
imp 32169 89
all 32170
imp 32171 89
imp 32172 19366
imp 13298 32173
all 32174
spec 1928 127 4201
spec 32175 17 32176
spec 32168 163 32177
= 163 163
spec 32160 5 4201
refl 163
law 32181
mp 32179 32180 32182
intro 32183
mp 32162 32178 32184
= 341 1930
spec 32156 1 4201
= 1974 1
= 1 32154
refl 1930
law 32190
subst 32189 1930 1931 4201 32191
+ 0 1974
= 1 32193
= 32193 1
+ 0 1058
spec 3 1058 4201
= 32193 2
refl 1931
law 32199
subst 32198 341 1058 29002 32200
subst 32195 32196 1058 32197 32201
subst 32194 1931 1058 32202 32200
subst 32188 1058 1931 32203 29002
subst 32188 1931 1930 32192 32204
mp 32186 32187 32205
intro 32206
mp 32158 32185 32207
mp 2000 4201 32208
intro 32209
gen 32210
mp 1934 4201 32211
intro 32212
dne 32213
mp 345 4201 32214
intro 32215
gen 32216
mp 1937 4201 32217
intro 32218
dne 32219
intro 32220
gen 32221
gen 32222
mp 1941 32153 32223
intro 32224
= 341 13072
imp 32226 89
all 32227
imp 32228 89
imp 28474 89
= 1428 18
imp 32231 89
all 32232
imp 32233 89
imp 32234 1432
imp 32230 32235
= 1283 18
imp 32237 89
all 32238
imp 32239 89
imp 32240 1287
imp 1391 32241
all 32242
spec 1923 17 4201
spec 32243 1 32244
spec 32236 5 32245
mp 931 32246 4201
subst 1432 8 13 26091 4201
mp 32229 32247 32248
intro 32249
intro 32250
gen 32251
gen 32252
gen 32253
mp 1929 32225 32254
intro 32255
= 1283 127
imp 32257 89
all 32258
imp 32259 89
+ 2606 1
= 32261 142
imp 32262 89
all 32263
imp 32264 89
spec 102 142 4201
subst 13298 0 17 18456 32266
intro 32267
= 128 0
imp 32269 89
all 32270
imp 32271 89
spec 1832 17 4201
+ 0 142
= 8560 32274
imp 32275 89
all 32276
imp 32277 89
+ 0 5
= 8563 32279
imp 32280 89
all 32281
imp 32282 89
= 143 0
imp 32284 89
all 32285
imp 32286 89
imp 32283 32287
= 8028 18
imp 32289 89
all 32290
imp 32291 89
= 1344 17
imp 32293 89
all 32294
imp 32295 89
imp 32292 32296
all 32297
spec 181 17 4201
spec 32298 0 32299
spec 32288 127 32300
= 32261 32274
imp 32302 89
all 32303
imp 32304 89
= 8560 2606
imp 32306 89
all 32307
imp 32308 89
= 8025 2685
imp 32310 89
all 32311
imp 32312 89
+ 2685 1
= 32314 5
imp 32315 89
all 32316
imp 32317 89
imp 32318 13193
imp 32313 32319
+ 0 127
spec 13208 2393 13209
spec 32320 32321 32322
= 3561 2393
= 3488 1
imp 32325 13193
spec 125 3561 4201
spec 32326 2393 32327
subst 27295 2393 3561 8582 27545
mp 32324 32328 32329
mp 32309 32323 32330
= 143 32274
imp 32332 89
all 32333
imp 32334 89
= 32314 282
imp 32336 89
all 32337
imp 32338 89
imp 13219 32318
imp 32339 32340
+ 2702 1
= 32342 17
imp 32343 89
all 32344
imp 32345 89
= 32342 5
imp 32347 89
all 32348
imp 32349 89
imp 123 32350
imp 32346 32351
all 32352
spec 140 2393 4201
spec 32353 127 32354
spec 32341 32321 32355
mp 32265 32356 4201
= 127 32321
imp 12322 13219
spec 125 127 4201
spec 32359 32321 32360
= 1 32274
spec 3 127 4201
refl 32321
law 32364
subst 32362 32321 127 32363 32365
mp 32358 32361 32366
mp 32335 32357 32367
mp 32305 32331 32368
mp 32278 32301 32369
mp 32272 32273 32370
mp 1233 32268 32371
intro 32372
= 12317 142
imp 32374 89
all 32375
imp 32376 89
= 32261 1942
imp 32378 89
all 32379
imp 32380 89
= 32314 8515
imp 32382 89
all 32383
imp 32384 89
+ 8515 1
= 32386 5
imp 32387 89
all 32388
imp 32389 89
imp 32390 32318
imp 32385 32391
spec 32353 1428 32354
spec 32392 127 32393
= 2393 1428
imp 27296 32318
spec 125 2393 4201
spec 32396 1428 32397
= 1 1942
refl 1428
law 32400
subst 32399 1428 2393 4201 32401
mp 32395 32398 32402
mp 32381 32394 32403
= 30496 142
imp 32405 89
all 32406
imp 32407 89
= 12317 9749
imp 32409 89
all 32410
imp 32411 89
= 32386 9574
imp 32413 89
all 32414
imp 32415 89
+ 9574 1
= 32417 5
imp 32418 89
all 32419
imp 32420 89
imp 32421 32390
imp 32416 32422
+ 8753 1
= 32424 17
imp 32425 89
all 32426
imp 32427 89
= 32424 5
imp 32429 89
all 32430
imp 32431 89
imp 123 32432
imp 32428 32433
all 32434
spec 140 1428 4201
spec 32435 1974 32436
spec 32423 127 32437
= 13238 599
imp 32439 89
all 32440
imp 32441 89
= 32386 2961
imp 32443 89
all 32444
imp 32445 89
imp 123 32446
imp 32442 32447
= 2292 606
imp 32449 89
all 32450
imp 32451 89
+ 9767 1
= 32453 8505
imp 32454 89
all 32455
imp 32456 89
imp 123 32457
imp 32452 32458
all 32459
= 16336 127
imp 32461 89
all 32462
imp 32463 89
+ 18981 1
= 32465 163
imp 32466 89
all 32467
imp 32468 89
imp 123 32469
imp 32464 32470
all 32471
all 32472
spec 172 142 4201
spec 32473 142 32474
spec 32460 1 32475
spec 32448 5 32476
spec 107 142 4201
mp 13229 32477 32478
imp 375 367
spec 221 5 4201
spec 32480 1 32481
mp 215 32482 4201
mp 219 32479 32483
mp 32412 32438 32484
= 1974 127
= 9749 1
imp 32487 32421
spec 125 1974 4201
spec 32488 127 32489
mp 32486 32490 4201
mp 32408 32485 32491
mp 32377 32404 32492
mp 32265 32373 32493
mp 32260 4201 32494
intro 32495
= 2965 142
imp 32497 89
all 32498
imp 32499 89
spec 32498 1 4201
= 13043 2606
= 8580 8553
= 2961 142
imp 32503 32504
+ 1 9767
= 32506 13
= 9767 5
imp 32507 32508
all 32509
spec 46 1283 4201
spec 32510 127 32511
spec 32505 142 32512
= 3680 1
+ 9574 2961
= 32515 1
* 599 150
= 32517 1
= 32517 2965
refl 28495
law 32520
subst 32519 25 5 4201 32521
subst 32518 1942 2606 4201 32522
= 1 32517
* 599 128
+ 9574 2965
= 32525 32526
spec 23240 17 23241
spec 32527 1 32528
subst 32524 28495 28496 32529 32521
subst 32516 28495 2606 32523 32530
= 3680 8580
= 1 9574
refl 9749
law 32534
subst 32533 9749 142 4201 32535
refl 13043
law 32537
subst 32532 142 9749 32536 32538
subst 32514 28496 2606 32531 32539
mp 32502 32513 32540
mp 32257 32501 32541
intro 32542
mp 32500 4201 32543
intro 32544
gen 32545
mp 122 4201 32546
intro 32547
dne 32548
mp 32260 4201 32549
intro 32550
mp 215 32496 32551
intro 32552
dne 32553
mp 32260 4201 32554
intro 32555
gen 32556
mp 28470 4201 32557
intro 32558
dne 32559
mp 32230 4201 32560
intro 32561
gen 32562
mp 344 4201 32563
intro 32564
dne 32565
intro 32566
intro 32567
gen 32568
gen 32569
gen 32570
mp 1924 32256 32571
intro 32572
mp 1899 4201 4201
intro 32574
intro 32575
mp 1901 4201 32576
intro 32577
dne 32578
mp 371 4201 4201
intro 32580
intro 32581
mp 1898 32579 32582
intro 32583
dne 32584
mp 371 4201 32585
mp 1901 4201 31241
intro 32587
dne 32588
mp 503 4201 32589
imp 584 503
imp 455 32591
all 32592
imp 32593 89
imp 3737 32594
imp 32595 89
imp 32596 89
imp 11606 32597
mp 32596 4201 4201
intro 32599
intro 32600
mp 32598 4201 32601
intro 32602
dne 32603
mp 32593 4201 4201
intro 32605
intro 32606
mp 32595 32604 32607
intro 32608
dne 32609
spec 32592 1 32610
mp 584 32611 4201
mp 503 32612 4201
intro 32613
intro 32614
gen 32615
mp 1905 32590 32616
intro 32617
mp 1908 32586 32618
intro 32619
intro 32620
gen 32621
gen 32622
gen 32623
mp 1915 32573 32624
intro 32625
imp 1870 89
all 32627
imp 32628 89
imp 30493 89
all 32630
imp 32631 89
spec 32630 1 4201
imp 2041 30493
imp 2082 30519
all 32635
imp 30611 30545
all 32637
all 32638
spec 1874 127 4201
spec 32639 17 32640
spec 32636 5 32641
spec 32634 1 32642
mp 1848 32643 4201
mp 1870 32633 32644
intro 32645
mp 32632 4201 32646
intro 32647
gen 32648
mp 1850 4201 32649
intro 32650
dne 32651
mp 32629 4201 32652
intro 32653
gen 32654
mp 1853 31037 32655
intro 32656
dne 32657
mp 1891 4201 32658
intro 32659
= 5 5
imp 206 32661
+ 59 17
= 32663 17
imp 32664 89
all 32665
imp 32666 89
imp 32667 89
imp 201 32668
imp 32669 89
imp 332 32670
imp 32671 89
imp 32662 32672
imp 32673 89
spec 1889 5 4201
intro 11167
mp 32662 4201 32676
mp 32671 32677 31097
intro 32678
mp 32674 32675 32679
intro 32680
mp 1891 4201 32681
intro 32682
mp 207 32660 32683
intro 32684
dne 32685
gen 32686
gen 32687
mp 1893 32626 32688
intro 32689
mp 1858 4201 31131
mp 510 4201 31125
spec 1861 5 4201
mp 1847 4201 30626
intro 32694
dne 32695
mp 1845 32693 32696
intro 32697
mp 1863 32692 32698
intro 32699
intro 32700
mp 1867 32691 32701
intro 32702
intro 32703
gen 32704
gen 32705
gen 32706
gen 32707
mp 1875 32690 32708
intro 32709
mp 332 13651 4201
imp 30426 89
all 32712
imp 32713 89
imp 30438 89
all 32715
imp 32716 89
subst 1767 5 208 4201 11167
= 7 183
imp 32719 89
all 32720
imp 32721 89
+ 30843 5
= 32723 142
imp 32724 89
all 32725
imp 32726 89
imp 32727 89
imp 32722 32728
imp 32729 89
imp 32730 89
all 32731
spec 403 1 4201
spec 402 17 32733
+ 3836 1
= 32735 282
imp 32736 89
imp 30133 32737
imp 32738 89
imp 32739 89
all 32740
imp 32741 89
imp 32742 89
all 32743
imp 32744 89
= 7 650
imp 32746 89
all 32747
imp 32748 89
+ 655 1
= 32750 599
imp 32751 89
imp 32749 32752
imp 32753 89
imp 32754 89
all 32755
imp 32756 89
imp 32757 89
all 32758
imp 32759 89
spec 32758 1 4201
imp 673 32725
imp 32762 89
spec 32740 5 4201
mp 673 4201 4201
mp 32724 32765 4201
intro 32766
mp 32763 32764 32767
intro 32768
mp 32742 32761 32769
intro 32770
mp 32760 4201 32771
intro 32772
gen 32773
mp 32726 4201 32774
intro 32775
dne 32776
intro 32777
mp 32727 4201 4201
intro 32779
intro 32780
mp 32729 4201 32781
intro 32782
dne 32783
mp 32727 32778 32784
intro 32785
mp 32722 4201 4201
intro 32787
intro 32788
mp 32729 4201 32789
intro 32790
dne 32791
mp 32722 32786 32792
intro 32793
mp 32730 32794 4201
mp 32745 4201 32795
intro 32796
gen 32797
mp 32732 32734 32798
intro 32799
dne 32800
subst 32717 208 5 32718 32801
mp 32714 4201 32802
intro 32803
gen 32804
mp 211 32711 32805
intro 32806
dne 32807
intro 32808
gen 32809
gen 32810
mp 1857 32710 32811
intro 32812
mp 102 4201 29930
spec 92 1 4201
mp 92 4201 32815
gen 17518
mp 1836 32816 32817
intro 32818
mp 1839 32814 32819
intro 32820
gen 32821
mp 1843 32813 32822
intro 32823
spec 228 0 13617
mp 1831 32825 4201
mp 112 32826 13638
intro 32827
gen 32828
mp 1833 32824 32829
intro 32830
imp 25922 1816
imp 32832 89
imp 32833 89
imp 262 32834
imp 32835 89
imp 32836 89
all 32837
imp 32838 89
imp 32839 89
all 32840
imp 32841 89
s 9863
+ 32843 1
= 32844 1802
imp 32845 89
all 32846
imp 32847 89
+ 1807 9863
= 17 32849
imp 32850 89
all 32851
imp 32852 89
imp 32853 89
imp 32848 32854
imp 32855 89
imp 32856 89
imp 25922 32857
imp 32858 89
imp 32859 89
imp 262 32860
imp 32861 89
imp 32862 89
all 32863
imp 32864 89
imp 32865 89
all 32866
imp 32867 89
imp 979 32868
spec 917 1 4201
spec 916 0 32870
spec 32869 51 32871
spec 317 1 4201
mp 317 32872 32873
subst 32842 55 1 6953 32874
gen 32875
mp 1828 32831 32876
intro 32877
imp 1786 89
imp 13616 32879
imp 1652 32880
all 32881
= 5273 6137
imp 32883 89
all 32884
imp 32885 89
= 5273 1598
imp 32887 89
all 32888
imp 32889 89
imp 219 32879
imp 1652 32891
all 32892
imp 32893 1793
imp 32890 32894
imp 1782 32895
spec 1777 246 4201
spec 32896 51 32897
mp 1782 32898 9215
+ 2556 51
= 32900 6137
spec 32884 51 4201
= 32900 1
= 1 6137
subst 32904 6137 5718 6151 6148
= 32900 6274
refl 32900
law 32907
subst 32906 2556 5070 5141 32908
subst 32903 5739 5718 5749 32909
subst 32903 5718 6137 32905 32910
mp 32901 32902 32911
intro 32912
mp 32886 32899 32913
spec 27277 1 27278
spec 27276 51 32915
mp 1652 32916 4201
mp 13616 32917 4201
mp 2572 27272 32918
intro 32919
intro 32920
intro 32921
gen 32922
mp 32882 32914 32923
mp 1793 32878 32924
intro 32925
= 1604 142
imp 32927 89
all 32928
imp 32929 89
= 649 1598
imp 32931 89
all 32932
imp 32933 89
imp 32934 89
imp 32930 32935
imp 32936 89
imp 32937 123
all 32938
imp 32939 1763
imp 1652 32940
all 32941
imp 32942 89
imp 1669 32943
imp 32944 89
imp 1773 32945
imp 32945 1773
imp 32947 89
imp 32946 32948
spec 1761 5 4201
mp 32947 4201 4201
intro 32951
intro 32952
mp 32949 32950 32953
intro 32954
dne 32955
mp 1669 4201 4201
imp 584 89
imp 367 32958
imp 1652 32959
spec 32960 1 4201
mp 1652 32961 4201
imp 11431 89
imp 32963 367
spec 1594 5 4201
spec 32964 1 32965
imp 32937 89
all 32967
spec 1645 17 4201
= 649 142
imp 32970 89
all 32971
imp 32972 89
spec 196 127 4201
* 386 386
+ 32975 1
= 32976 142
imp 32977 89
all 32978
imp 32979 89
= 649 32975
imp 32981 89
all 32982
imp 32983 89
* 648 648
= 2523 32985
imp 32986 89
all 32987
imp 32988 89
+ 32985 1
= 32990 5
imp 32991 89
all 32992
imp 32993 89
imp 32994 31000
imp 32989 32995
= 3357 17
imp 32997 89
all 32998
imp 32999 89
= 3357 5
imp 33001 89
all 33002
imp 33003 89
imp 123 33004
imp 33000 33005
all 33006
* 183 183
spec 140 386 4201
spec 33007 33008 33009
spec 32996 127 33010
mp 32984 33011 4201
= 32976 427
imp 33013 89
all 33014
imp 33015 89
= 32990 1727
imp 33017 89
all 33018
imp 33019 89
= 1728 5
imp 33021 89
all 33022
imp 33023 89
imp 33024 32994
imp 33020 33025
* 650 650
+ 33027 1
= 33028 17
imp 33029 89
all 33030
imp 33031 89
= 33028 5
imp 33033 89
all 33034
imp 33035 89
imp 123 33036
imp 33032 33037
all 33038
spec 140 33008 4201
spec 33039 6277 33040
spec 33026 127 33041
= 32990 69
imp 33043 89
all 33044
imp 33045 89
imp 11840 33046
imp 13016 33047
= 2523 127
imp 33049 89
all 33050
imp 33051 89
+ 2964 1
= 33053 163
imp 33054 89
all 33055
imp 33056 89
imp 123 33057
imp 33052 33058
all 33059
= 3357 127
imp 33061 89
all 33062
imp 33063 89
+ 18570 1
= 33065 163
imp 33066 89
all 33067
imp 33068 89
imp 123 33069
imp 33064 33070
all 33071
all 33072
spec 172 183 4201
spec 33073 1 33074
spec 33060 183 33075
spec 33048 1 33076
imp 136 11840
imp 1459 33078
= 2523 17
imp 33080 89
all 33081
imp 33082 89
imp 123 31000
imp 33083 33084
all 33085
spec 140 183 4201
spec 33086 5 33087
spec 33079 1 33088
mp 11717 33089 4201
= 1604 282
imp 33091 89
all 33092
imp 33093 89
= 2523 1598
imp 33095 89
all 33096
imp 33097 89
imp 33098 89
imp 33094 33099
imp 33100 89
imp 33101 136
spec 33102 1 4201
mp 32937 33103 4201
mp 123 33090 33104
mp 11431 33077 33105
mp 11431 33106 33105
mp 33016 33042 33107
mp 32930 4201 4201
intro 33109
intro 33110
mp 32936 4201 33111
intro 33112
dne 33113
mp 32930 33108 33114
mp 32980 33012 33115
mp 32973 32974 33116
mp 89 4201 33117
intro 33118
gen 33119
mp 32968 32969 33120
intro 33121
dne 33122
intro 33123
mp 1592 32966 33124
mp 219 32962 33125
mp 503 33126 4201
intro 33127
intro 33128
intro 33129
gen 33130
mp 32942 32957 33131
intro 33132
mp 32945 32956 33133
intro 33134
intro 33135
intro 33136
gen 33137
gen 33138
mp 1778 32926 33139
intro 33140
mp 1652 4201 4201
intro 33142
intro 33143
mp 1658 4201 33144
intro 33145
dne 33146
mp 1652 4201 33147
imp 1743 89
all 33149
spec 1645 5 4201
imp 11431 1660
imp 1484 33152
imp 931 33153
spec 1673 5 4201
spec 33154 17 33155
mp 3737 33156 4201
mp 1669 33157 4201
imp 201 11431
imp 30827 33159
spec 13019 208 13020
spec 33160 17 33161
= 752 6
imp 33163 89
all 33164
imp 33165 89
imp 136 33166
spec 190 5 4201
spec 33167 1 33168
imp 32937 136
spec 33170 1 4201
mp 1743 33171 4201
mp 123 33169 33172
mp 188 33162 33173
imp 32937 2036
spec 1686 17 4201
mp 1484 33176 19266
spec 33175 1 33177
mp 1743 33178 4201
mp 510 33174 33179
mp 827 33158 33180
mp 1526 33181 4201
mp 89 4201 33182
intro 33183
gen 33184
mp 33150 33151 33185
intro 33186
dne 33187
intro 33188
intro 33189
intro 33190
gen 33191
mp 1753 33148 33192
intro 33193
intro 33194
mp 1757 4201 33195
spec 1725 1 4201
mp 1652 33197 4201
mp 1660 33198 4201
imp 33101 123
all 33200
imp 33201 32958
imp 1652 33202
spec 33203 1 4201
imp 19257 1652
imp 332 33205
spec 225 51 4201
spec 33206 1 33207
spec 1709 1 4201
spec 1708 17 33209
spec 501 5 4201
= 9383 1
subst 4052 59 64 23963 9537
subst 33212 59 17 4201 33213
mp 2850 33211 33214
intro 33215
mp 503 33210 33216
imp 1652 332
imp 3528 33218
spec 11845 246 11846
spec 33219 17 33220
spec 117 51 4201
mp 3528 33221 33222
mp 1484 33223 4201
mp 580 31111 33224
mp 12515 33225 18456
intro 33226
mp 1234 33217 33227
mp 206 33228 13640
intro 33229
mp 5534 13639 33230
mp 332 33208 33231
imp 11431 2085
spec 204 5 4201
spec 33233 17 33234
mp 827 33235 4201
subst 1653 1 51 4201 6211
subst 30073 51 1 33237 6625
subst 4052 59 5 33238 9537
subst 2084 59 17 4201 33239
mp 2121 33236 33240
intro 33241
refl 51
law 33243
subst 980 51 1 4201 33244
mp 980 33242 33245
intro 33246
mp 19257 33232 33247
mp 1652 33204 33248
= 1728 142
imp 33250 89
all 33251
imp 33252 89
= 6521 282
imp 33254 89
all 33255
imp 33256 89
imp 33257 33102
= 1728 599
imp 33259 89
all 33260
imp 33261 89
= 1604 599
imp 33263 89
all 33264
imp 33265 89
= 3357 1598
imp 33267 89
all 33268
imp 33269 89
imp 33270 89
imp 33266 33271
imp 33272 89
imp 33273 123
imp 33262 33274
all 33275
spec 1747 127 4201
spec 33276 5 33277
spec 33258 1 33278
all 2039
imp 33280 89
= 1728 436
imp 33282 89
all 33283
imp 33284 89
= 6521 2068
imp 33286 89
all 33287
imp 33288 89
= 30590 5
imp 33290 89
all 33291
imp 33292 89
= 6521 5
imp 33294 89
all 33295
imp 33296 89
imp 33293 33297
imp 33289 33298
+ 25632 1
= 33300 17
imp 33301 89
all 33302
imp 33303 89
= 33300 5
imp 33305 89
all 33306
imp 33307 89
imp 123 33308
imp 33304 33309
all 33310
spec 140 427 4201
spec 33311 69 33312
spec 33299 127 33313
= 128 142
imp 33315 89
all 33316
imp 33317 89
= 6521 1974
imp 33319 89
all 33320
imp 33321 89
imp 136 33322
imp 33318 33323
= 143 282
imp 33325 89
all 33326
imp 33327 89
= 162 1942
imp 33329 89
all 33330
imp 33331 89
imp 123 33332
imp 33328 33333
all 33334
= 30496 163
imp 33336 89
all 33337
imp 33338 89
imp 123 33339
imp 30811 33340
all 33341
all 33342
spec 172 5 4201
spec 33343 17 33344
spec 33335 5 33345
spec 33324 5 33346
imp 132 89
imp 722 89
imp 33349 451
spec 221 17 4201
spec 33350 5 33351
mp 33348 33352 4201
mp 462 33347 33353
mp 30019 33354 30041
mp 33285 33314 33355
= 69 127
imp 30635 33293
spec 125 69 4201
spec 33358 127 33359
mp 33357 33360 4201
mp 33281 33356 33361
mp 33253 33279 33362
mp 32937 33363 4201
intro 33364
gen 33365
mp 32939 33249 33366
mp 503 33367 33216
mp 89 4201 33368
intro 33369
all 33170
spec 33203 5 4201
mp 1669 33372 4201
= 6521 142
imp 33374 89
all 33375
imp 33376 89
= 33300 282
imp 33378 89
all 33379
imp 33380 89
imp 33101 722
imp 33381 33382
spec 33276 17 33277
spec 33383 1 33384
= 6521 436
imp 33386 89
all 33387
imp 33388 89
= 33300 2068
imp 33390 89
all 33391
imp 33392 89
imp 33293 33308
imp 33393 33394
+ 23158 1
= 33396 17
imp 33397 89
all 33398
imp 33399 89
= 33396 5
imp 33401 89
all 33402
imp 33403 89
imp 123 33404
imp 33400 33405
all 33406
spec 140 1727 4201
spec 33407 69 33408
spec 33395 127 33409
= 33300 1974
imp 33411 89
all 33412
imp 33413 89
imp 722 33414
imp 13215 33415
= 30496 1942
imp 33417 89
all 33418
imp 33419 89
imp 123 33420
imp 13229 33421
all 33422
= 32386 163
imp 33424 89
all 33425
imp 33426 89
imp 123 33427
imp 13242 33428
all 33429
all 33430
spec 172 17 4201
spec 33431 17 33432
spec 33423 17 33433
spec 33416 5 33434
mp 5272 33435 7987
mp 132 33436 4201
mp 33389 33410 33437
mp 33281 33438 33361
mp 33377 33385 33439
mp 32937 33440 4201
intro 33441
gen 33442
mp 33371 33373 33443
mp 3737 33444 4201
mp 89 4201 33445
intro 33446
mp 215 33370 33447
intro 33448
dne 33449
mp 89 4201 33450
intro 33451
gen 33452
mp 370 4201 33453
intro 33454
dne 33455
intro 33456
mp 1716 4201 11863
intro 33458
dne 33459
mp 466 33457 33460
intro 33461
mp 1716 4201 33144
intro 33463
dne 33464
mp 1652 33462 33465
intro 33466
mp 1717 4201 4201
intro 33468
intro 33469
mp 1719 4201 33470
intro 33471
dne 33472
mp 1717 33467 33473
intro 33474
mp 1719 4201 32582
intro 33476
dne 33477
mp 371 33475 33478
intro 33479
mp 1720 33480 4201
mp 89 4201 33481
intro 33482
gen 33483
mp 1722 33199 33484
intro 33485
dne 33486
intro 33487
dne 33488
intro 33489
mp 1753 4201 4201
intro 33491
intro 33492
mp 1755 4201 33493
intro 33494
dne 33495
mp 1753 33490 33496
intro 33497
mp 1755 4201 33144
intro 33499
dne 33500
mp 1652 33498 33501
intro 33502
mp 1756 33503 4201
intro 33504
mp 1758 33196 33505
intro 33506
gen 33507
mp 1762 33141 33508
intro 33509
spec 1594 1 4201
spec 1593 5 33511
= 752 127
imp 33513 89
all 33514
imp 33515 89
spec 196 17 4201
+ 1598 1
= 33518 127
imp 33519 89
all 33520
imp 33521 89
= 649 33008
imp 33523 89
all 33524
imp 33525 89
+ 33008 1
= 33527 5
imp 33528 89
all 33529
imp 33530 89
imp 33531 11840
imp 33526 33532
* 208 208
spec 33086 33534 33087
spec 33533 17 33535
mp 1740 4201 4201
intro 33537
intro 33538
mp 1742 4201 33539
intro 33540
dne 33541
mp 1740 33536 33542
= 33518 1727
imp 33544 89
all 33545
imp 33546 89
= 33527 6519
imp 33548 89
all 33549
imp 33550 89
imp 33297 33531
imp 33551 33552
= 32976 17
imp 33554 89
all 33555
imp 33556 89
= 32976 5
imp 33558 89
all 33559
imp 33560 89
imp 123 33561
imp 33557 33562
all 33563
spec 140 33534 4201
spec 33564 427 33565
spec 33553 17 33566
= 33527 163
imp 33568 89
all 33569
imp 33570 89
imp 201 33571
imp 827 33572
* 386 17
+ 33574 1
= 33575 1974
imp 33576 89
all 33577
imp 33578 89
imp 123 33579
imp 11987 33580
all 33581
* 648 17
+ 33583 1
= 33584 163
imp 33585 89
all 33586
imp 33587 89
imp 123 33588
imp 1459 33589
all 33590
all 33591
spec 172 208 4201
spec 33592 5 33593
spec 33582 208 33594
spec 33573 5 33595
mp 466 33596 4201
mp 466 33597 4201
mp 33547 33567 33598
mp 1732 33599 4201
mp 33522 33543 33600
mp 33516 33517 33601
intro 33602
mp 1715 33512 33603
intro 33604
intro 33605
gen 33606
gen 33607
gen 33608
mp 1748 33510 33609
intro 33610
spec 1699 1 4201
mp 1652 33612 4201
mp 1660 33613 4201
imp 510 89
imp 1652 33615
imp 33616 89
imp 33617 89
imp 503 33618
imp 33619 89
imp 33620 89
all 33621
imp 33622 89
spec 33621 1 4201
spec 1708 5 33209
mp 371 33625 4201
spec 5535 5 5536
spec 33219 5 33220
mp 3528 33628 33222
mp 1669 33629 4201
mp 328 33627 33630
mp 27084 33631 19448
intro 33632
mp 1527 33626 33633
mp 206 33634 13640
intro 33635
mp 5534 13639 33636
mp 332 33208 33637
mp 980 4201 33245
intro 33639
mp 19257 33638 33640
mp 1652 4201 33641
spec 225 1 4201
spec 224 5 33643
mp 1527 19443 33633
mp 219 33644 33645
mp 1688 33646 4201
mp 466 33642 33647
intro 33648
mp 1717 32580 33649
intro 33650
mp 1720 33624 33651
intro 33652
intro 33653
mp 1688 4201 4201
intro 33655
intro 33656
mp 1690 4201 33657
intro 33658
dne 33659
mp 1688 33654 33660
intro 33661
mp 1519 4201 4201
intro 33663
intro 33664
mp 1690 4201 33665
intro 33666
dne 33667
mp 1519 33662 33668
intro 33669
mp 1691 4201 4201
intro 33671
intro 33672
mp 1693 4201 33673
intro 33674
dne 33675
mp 1691 33670 33676
intro 33677
mp 1693 4201 32582
intro 33679
dne 33680
mp 371 33678 33681
intro 33682
mp 1694 33683 4201
mp 33623 4201 33684
intro 33685
gen 33686
mp 1696 33614 33687
intro 33688
dne 33689
intro 33690
intro 33691
gen 33692
mp 1726 33611 33693
intro 33694
= 30419 17
imp 33696 89
all 33697
imp 33698 89
= 128 163
imp 33700 89
all 33701
imp 33702 89
= 143 161
imp 33704 89
all 33705
imp 33706 89
= 162 5
imp 33708 89
all 33709
imp 33710 89
imp 33711 722
imp 33707 33712
imp 123 13219
imp 32296 33714
all 33715
spec 140 17 4201
spec 33716 70 33717
spec 33713 5 33718
= 143 1974
imp 33720 89
all 33721
imp 33722 89
imp 332 33723
spec 362 17 4201
spec 33724 1 33725
mp 332 33726 13643
mp 33703 33719 33727
imp 31393 33711
spec 125 70 4201
spec 33729 5 33730
mp 924 33731 4201
mp 33699 33728 33732
intro 33733
= 163 341
subst 33735 1 0 4201 29618
subst 31393 12259 0 28114 33736
subst 2084 70 0 33737 31406
mp 1415 4201 33738
intro 33739
mp 207 33734 33740
mp 132 4201 33741
intro 33742
gen 33743
mp 926 4201 33744
intro 33745
dne 33746
intro 33747
intro 33748
gen 33749
gen 33750
mp 1714 33695 33751
intro 33752
mp 206 4201 19471
intro 33754
intro 33755
intro 33756
gen 33757
gen 33758
mp 1710 33753 33759
intro 33760
= 1 3632
refl 48
law 33763
subst 33762 48 5 4201 33764
subst 2084 48 0 12906 33765
mp 1415 4201 33766
intro 33767
gen 33768
mp 1703 4201 33769
intro 33770
dne 33771
intro 33772
gen 33773
mp 1706 33761 33774
intro 33775
imp 1767 89
imp 33777 89
imp 1519 33778
imp 33779 89
imp 33780 89
imp 503 33781
imp 33782 89
imp 33783 89
all 33784
imp 33785 89
spec 33784 1 4201
mp 1688 33663 4201
intro 33788
mp 1691 32580 33789
intro 33790
mp 1694 33787 33791
intro 33792
mp 33786 4201 33793
intro 33794
dne 33795
intro 33796
intro 33797
gen 33798
mp 1656 33142 33799
intro 33800
mp 1659 4201 33801
intro 33802
dne 33803
intro 33804
intro 33805
gen 33806
mp 1700 33776 33807
intro 33808
imp 1743 510
imp 1484 33810
spec 1683 5 4201
spec 33811 1 33812
mp 1669 33813 4201
mp 1623 33814 4201
intro 33815
gen 33816
intro 33817
gen 33818
mp 1687 33809 33819
intro 33820
= 1728 17
imp 33822 89
all 33823
imp 33824 89
= 184 1727
imp 33826 89
all 33827
imp 33828 89
= 752 6519
imp 33830 89
all 33831
imp 33832 89
imp 33297 11431
imp 33833 33834
spec 13019 427 13020
spec 33835 5 33836
spec 1679 5 4201
mp 1669 33838 4201
mp 33829 33837 33839
= 1728 427
imp 33841 89
all 33842
imp 33843 89
= 6521 1727
imp 33845 89
all 33846
imp 33847 89
imp 33024 33297
imp 33848 33849
spec 33311 6277 33312
spec 33850 5 33851
= 6521 69
imp 33853 89
all 33854
imp 33855 89
imp 136 33856
imp 132 33857
spec 33343 1 33344
spec 170 5 33859
spec 33858 1 33860
mp 123 33861 4201
mp 123 33862 4201
mp 33844 33852 33863
mp 1616 4201 4201
intro 33865
intro 33866
mp 1622 4201 33867
intro 33868
dne 33869
mp 1616 33864 33870
mp 33825 33840 33871
mp 13099 13100 33872
intro 33873
mp 215 13137 33874
intro 33875
intro 33876
gen 33877
gen 33878
mp 1684 33821 33879
intro 33880
+ 249 1
= 33882 427
imp 33883 89
all 33884
imp 33885 89
= 7 249
imp 33887 89
all 33888
imp 33889 89
s 6421
= 184 33891
imp 33892 89
all 33893
imp 33894 89
+ 33891 1
= 33896 5
imp 33897 89
all 33898
imp 33899 89
imp 33900 201
imp 33895 33901
s 55
spec 13075 33903 13076
spec 33902 6277 33904
= 208 33903
imp 6300 201
spec 125 208 4201
spec 33907 33903 33908
= 1 249
= 249 1
= 249 208
refl 33903
law 33913
subst 33912 55 1 6953 33914
subst 33911 208 6274 6320 33915
subst 33911 6274 319 6302 33916
subst 33910 33903 319 33917 33914
subst 6300 319 33903 33918 6321
mp 33906 33909 33919
mp 33890 33905 33920
= 33896 1727
imp 33922 89
all 33923
imp 33924 89
imp 33024 33900
imp 33925 33926
s 19031
+ 33928 1
= 33929 17
imp 33930 89
all 33931
imp 33932 89
= 33929 5
imp 33934 89
all 33935
imp 33936 89
imp 123 33937
imp 33933 33938
all 33939
spec 140 33903 4201
spec 33940 6277 33941
spec 33927 6277 33942
= 33896 69
imp 33944 89
all 33945
imp 33946 89
imp 123 33947
imp 328 33948
imp 1669 33949
= 33896 163
imp 33951 89
all 33952
imp 33953 89
imp 123 33954
imp 328 33955
imp 1484 33956
all 33957
all 33958
spec 1471 51 4201
spec 33959 1 33960
spec 33958 1 33961
spec 33950 1 33962
mp 1652 33963 4201
spec 33219 1 33220
mp 3528 33965 33222
mp 1652 33966 4201
mp 332 33964 33967
spec 107 1 4201
mp 107 33968 33969
mp 33886 33943 33970
= 6277 6277
= 427 1
imp 33973 33024
spec 125 6277 4201
spec 33974 6277 33975
refl 6277
law 33977
mp 33972 33976 33978
mp 1608 33971 33979
mp 33886 33921 33980
intro 33981
gen 33982
mp 1680 33881 33983
intro 33984
imp 19254 89
imp 2085 1660
imp 33986 33987
imp 931 33988
spec 1664 5 4201
spec 33989 1 33990
mp 927 33991 4201
= 51 5
spec 19258 5 19259
mp 1669 33994 4201
subst 1767 5 51 4201 11167
mp 33993 33995 33996
intro 33997
mp 1648 33992 33998
spec 33233 1 33234
mp 201 34000 4201
mp 202 33999 34001
intro 34002
intro 34003
intro 34004
gen 34005
gen 34006
mp 1674 33985 34007
intro 34008
mp 1656 4201 4201
intro 34010
intro 34011
mp 1658 4201 34012
intro 34013
dne 34014
spec 1655 5 34015
mp 927 34016 4201
mp 1648 34017 4201
mp 119 4201 34018
intro 34019
intro 34020
intro 34021
intro 34022
gen 34023
gen 34024
mp 1665 34009 34025
intro 34026
= 1604 183
imp 34028 89
all 34029
imp 34030 89
+ 286 1
= 34032 1598
imp 34033 89
all 34034
imp 34035 89
imp 34036 89
imp 34031 34037
imp 34038 89
imp 34039 89
all 34040
imp 34041 89
imp 1645 34042
all 34043
= 1604 0
imp 34045 89
all 34046
imp 34047 89
= 319 1598
imp 34049 89
all 34050
imp 34051 89
imp 34052 89
imp 34048 34053
imp 34054 89
imp 34055 89
all 34056
imp 34057 89
ind 1645
spec 34056 0 4201
mp 1591 34060 4201
intro 34061
mp 34058 34059 34062
= 1604 648
imp 34064 89
all 34065
imp 34066 89
+ 887 1
= 34068 1598
imp 34069 89
all 34070
imp 34071 89
imp 34072 89
imp 34067 34073
imp 34074 89
imp 34075 89
all 34076
imp 34077 89
imp 1743 34078
spec 1641 5 4201
spec 34079 1 34080
mp 1623 34081 4201
mp 1639 4201 34082
intro 34083
gen 34084
mp 1644 4201 34085
intro 34086
dne 34087
intro 34088
gen 34089
mp 34044 34063 34090
mp 1646 34027 34091
intro 34092
= 33518 183
imp 34094 89
all 34095
imp 34096 89
s 6
* 34098 34098
= 34032 34099
imp 34100 89
all 34101
imp 34102 89
imp 34103 89
imp 34097 34104
imp 34105 89
spec 1637 208 4201
* 286 286
= 7 34108
imp 34109 89
all 34110
imp 34111 89
imp 34112 89
imp 33531 34113
imp 34114 89
= 8 33008
imp 34116 89
all 34117
imp 34118 89
= 1598 1
imp 34119 34120
imp 33531 34121
spec 229 33534 4201
spec 34122 6 34123
= 1629 5
imp 34125 89
all 34126
imp 34127 89
imp 34128 89
= 8 386
imp 34130 89
all 34131
imp 34132 89
imp 34129 34133
spec 1594 6 4201
spec 34134 33534 34135
mp 34037 34136 4201
mp 34097 34124 34137
mp 1620 4201 4201
intro 34139
intro 34140
mp 1622 4201 34141
intro 34142
dne 34143
mp 1620 34138 34144
spec 1611 208 4201
subst 34115 33534 6 34145 34146
mp 34106 34107 34147
intro 34148
mp 1639 4201 34149
intro 34150
spec 1637 1 4201
imp 136 33024
imp 1732 34153
= 6521 17
imp 34155 89
all 34156
imp 34157 89
imp 123 33297
imp 34158 34159
all 34160
spec 140 6277 4201
spec 34161 5 34162
spec 34154 6 34163
mp 1616 34164 33870
mp 13154 34165 13167
mp 34031 4201 34166
mp 34036 34167 4201
intro 34168
mp 34039 34152 34169
intro 34170
mp 1639 4201 34171
intro 34172
mp 34037 34151 34173
intro 34174
dne 34175
intro 34176
gen 34177
gen 34178
mp 1642 34093 34179
intro 34180
spec 107 6277 4201
mp 1608 4201 34182
spec 1602 1 4201
mp 1602 34183 34184
intro 34185
gen 34186
mp 1612 34181 34187
intro 34188
s 6277
+ 34190 3314
= 34191 33534
spec 1600 3314 4201
+ 1596 6376
= 34194 1
+ 1 6278
+ 51 34196
= 1 1598
* 319 319
* 3960 3960
= 34200 1
+ 319 6278
spec 5085 1 5086
spec 5084 6278 34203
+ 5941 6281
+ 11316 6282
= 34206 1
+ 319 6281
+ 3960 6282
= 34209 5082
refl 34208
law 34211
subst 34210 6281 6278 6298 34212
+ 1 6282
= 34206 34214
= 11316 1
= 11325 1
+ 51 55
= 11328 319
refl 34218
law 34220
subst 34219 55 1 6953 34221
= 11325 6957
refl 5942
law 34224
subst 34223 1584 51 5931 34225
subst 34217 34218 319 34222 34226
spec 5943 1 5949
subst 34216 5942 319 34227 34228
refl 34205
law 34230
subst 34215 5941 319 34229 34231
subst 34207 34208 34202 34213 34232
spec 5967 1 5968
spec 5966 319 34234
subst 34201 34205 34202 34233 34235
subst 34201 34202 34197 34204 34236
* 319 208
* 3960 6
= 34239 5964
refl 34238
law 34241
subst 34240 208 319 6321 34242
* 1 6
= 1598 34244
refl 33534
law 34246
subst 34245 208 319 6321 34247
subst 34120 34238 34199 34243 34248
subst 34120 34199 34197 34237 34249
subst 34198 33534 34197 34250 34247
+ 51 6277
+ 34252 3314
+ 51 427
+ 34254 6376
= 34255 1
+ 6277 3314
+ 51 34257
+ 427 6376
+ 51 34259
= 34260 319
= 34259 1
+ 6277 1
+ 1 34263
+ 427 5
+ 5 34265
= 34266 8
= 1604 6286
spec 15 6277 4201
spec 34268 1 34269
refl 34264
law 34271
subst 34267 34263 6278 34270 34272
+ 427 8
+ 5 1604
= 34274 34275
+ 5 1728
= 26116 34277
all 34278
spec 34 6277 4201
spec 34279 1 34280
spec 34276 1 34281
subst 34262 34264 34196 34273 34282
refl 34258
law 34284
subst 34261 34257 34196 34283 34285
+ 34254 1
+ 51 1604
= 34287 34288
spec 5085 6277 5086
spec 34289 3314 34290
subst 34256 34258 34197 34286 34291
= 34194 26059
= 1596 1
+ 6277 51
spec 34268 51 34269
+ 427 51
= 1 34297
= 34297 1
+ 6277 0
s 34300
+ 427 0
s 34302
= 34303 208
add0 6277
law 34305
refl 34301
law 34307
subst 34304 34300 6277 34306 34308
addS 6277 0
law 34310
subst 34299 34301 34190 34309 34311
refl 34295
law 34313
subst 34298 34295 34190 34312 34314
subst 34294 34295 34252 34296 34315
refl 34191
law 34317
subst 34293 34190 34252 34316 34318
subst 34195 34253 34197 34292 34319
subst 34195 34197 33534 34251 34320
mp 34192 34193 34321
intro 34322
gen 34323
mp 1603 34189 34324
intro 34325
mp 201 4201 11461
intro 34327
dne 34328
intro 34329
gen 34330
gen 34331
mp 1595 34326 34332
intro 34333
+ 1578 0
= 34335 0
spec 1581 0 4201
= 34335 1
= 34335 6305
mul0 0
law 34340
refl 34335
law 34342
subst 34339 1578 0 34341 34343
subst 34338 12262 0 12264 34344
mp 34336 34337 34345
intro 34346
mp 1583 4201 34347
= 5123 1584
spec 1586 0 4201
= 5123 1
= 1 1584
refl 1584
law 34353
subst 34352 1584 51 5931 34354
subst 34351 51 1584 34355 5127
mp 34349 34350 34356
intro 34357
mp 1588 34348 34358
intro 34359
mp 1591 34334 34360
intro 34361
imp 1224 371
all 34363
= 13238 51
imp 34365 89
all 34366
imp 34367 89
imp 34368 1415
imp 22484 1418
imp 34370 89
imp 34371 89
all 34372
imp 34373 89
imp 1234 19210
imp 19355 34375
imp 34376 89
imp 34374 34377
imp 34378 89
imp 34379 89
imp 1417 34380
imp 34381 89
imp 34382 89
imp 34369 34383
imp 34384 89
imp 34385 89
all 34386
imp 34387 89
imp 34388 136
all 34389
imp 34364 34390
imp 34390 34364
imp 34392 89
imp 34391 34393
imp 34394 89
imp 207 34395
imp 1427 34396
imp 1279 371
all 34398
imp 2296 1415
imp 2805 1418
imp 34401 89
imp 34402 89
all 34403
imp 34404 89
imp 1234 2381
imp 2276 34406
imp 34407 89
imp 34405 34408
imp 34409 89
imp 34410 89
imp 1417 34411
imp 34412 89
imp 34413 89
imp 34400 34414
imp 34415 89
imp 34416 89
all 34417
imp 34418 89
imp 34419 136
all 34420
imp 34399 34421
imp 34421 34399
imp 34423 89
imp 34422 34424
imp 34425 89
imp 207 34426
imp 1248 34427
all 34428
spec 1517 17 4201
spec 34429 1 34430
spec 34397 5 34431
mp 1484 34432 19266
mp 1527 34433 4201
intro 34434
intro 34435
gen 34436
gen 34437
gen 34438
mp 1577 34362 34439
intro 34440
imp 1180 2919
all 34442
all 34443
imp 34444 1367
imp 34445 89
imp 34446 89
imp 262 34447
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
imp 34452 89
all 34453
imp 34454 89
imp 34455 1545
all 34456
imp 27906 455
all 34458
imp 34459 30811
imp 30811 34459
imp 34461 89
imp 34460 34462
imp 34463 89
imp 19210 34464
imp 34457 34465
imp 1387 34466
imp 19355 34467
imp 2805 2370
all 34469
imp 4334 2315
all 34471
all 34472
imp 34473 4385
imp 34474 89
imp 34475 89
imp 262 34476
imp 34477 89
imp 34478 89
all 34479
imp 34480 89
imp 34481 89
all 34482
imp 34483 89
imp 34484 2177
all 34485
= 13238 17
imp 34487 89
all 34488
imp 34489 89
imp 34486 34490
imp 34490 34486
imp 34492 89
imp 34491 34493
imp 34494 89
imp 2381 34495
imp 34470 34496
imp 2291 34497
imp 2276 34498
all 34499
imp 19788 1280
all 34501
imp 4501 2777
all 34503
all 34504
imp 34505 7339
imp 34506 89
imp 34507 89
imp 262 34508
imp 34509 89
imp 34510 89
all 34511
imp 34512 89
imp 34513 89
all 34514
imp 34515 89
imp 34516 584
all 34517
= 2292 17
imp 34519 89
all 34520
imp 34521 89
imp 34518 34522
imp 34522 34518
imp 34524 89
imp 34523 34525
imp 34526 89
imp 3091 34527
imp 34502 34528
imp 1234 34529
imp 3115 34530
all 34531
all 34532
imp 3179 1280
all 34534
imp 1292 3165
all 34536
all 34537
imp 34538 1312
imp 34539 89
imp 34540 89
imp 262 34541
imp 34542 89
imp 34543 89
all 34544
imp 34545 89
imp 34546 89
all 34547
imp 34548 89
imp 34549 584
all 34550
imp 34551 1329
imp 1329 34551
imp 34553 89
imp 34552 34554
imp 34555 89
imp 3196 34556
imp 34535 34557
imp 1234 34558
imp 3190 34559
all 34560
all 34561
all 34562
spec 1342 142 4201
spec 34563 127 34564
spec 34533 17 34565
spec 34500 5 34566
spec 34468 1 34567
mp 1248 34568 4201
mp 1234 34569 4201
imp 34368 1233
imp 34455 1546
imp 34572 89
imp 34573 89
all 34574
imp 34575 89
imp 1387 19210
imp 19355 34577
imp 34578 89
imp 34576 34579
imp 34580 89
imp 34581 89
imp 1351 34582
imp 34583 89
imp 34584 89
imp 34571 34585
imp 34586 89
imp 34587 34457
imp 2805 2371
imp 34589 89
imp 34590 89
all 34591
imp 34592 89
imp 34593 2384
imp 34594 89
imp 34595 89
imp 15427 34596
imp 34597 89
imp 34598 89
imp 34400 34599
imp 34600 89
imp 34601 34470
all 34602
imp 28525 1415
imp 19788 1418
imp 34605 89
imp 34606 89
all 34607
imp 34608 89
imp 1234 3091
imp 3115 34610
imp 34611 89
imp 34609 34612
imp 34613 89
imp 34614 89
imp 1417 34615
imp 34616 89
imp 34617 89
imp 34604 34618
imp 34619 89
imp 34620 34502
all 34621
all 34622
spec 1449 142 4201
spec 34623 17 34624
spec 34603 5 34625
spec 34588 1 34626
mp 1503 34627 4201
mp 1282 34570 34628
imp 34587 34578
imp 34601 2383
all 34631
imp 34620 34611
all 34633
all 34634
spec 1454 142 4201
spec 34635 17 34636
spec 34632 5 34637
spec 34630 1 34638
mp 1503 34639 4201
mp 1248 34640 4201
mp 1234 34641 4201
mp 1288 34629 34642
mp 1330 4201 4201
intro 34644
intro 34645
mp 1333 34643 34646
intro 34647
dne 34648
mp 1325 34649 4201
mp 1329 4201 34650
intro 34651
gen 34652
mp 1505 4201 34653
intro 34654
dne 34655
intro 34656
gen 34657
intro 34658
mp 1509 4201 34659
imp 1506 89
all 34661
imp 34388 89
all 34663
imp 34664 89
spec 1479 17 4201
spec 34665 1 34666
imp 19307 503
all 34668
mp 1331 4201 4201
intro 34670
intro 34671
mp 1333 34643 34672
intro 34673
dne 34674
imp 34587 89
all 34676
imp 34677 89
imp 34601 89
all 34679
imp 34680 89
imp 34681 13219
spec 34682 5 4201
spec 34676 1 4201
mp 1503 34684 4201
intro 34685
mp 34678 34683 34686
mp 1329 34675 34687
mp 1325 4201 34688
intro 34689
gen 34690
mp 1505 4201 34691
intro 34692
dne 34693
mp 34669 4201 34694
intro 34695
gen 34696
mp 34662 34667 34697
intro 34698
dne 34699
intro 34700
mp 1510 34660 34701
intro 34702
intro 34703
intro 34704
gen 34705
gen 34706
gen 34707
mp 1518 34441 34708
intro 34709
imp 34662 89
imp 466 34711
all 34712
all 34713
= 7 6
imp 34715 89
all 34716
imp 34717 89
imp 32722 34711
imp 466 34665
all 34720
spec 34721 208 4201
spec 34719 1 34722
spec 107 208 4201
mp 34718 34723 34724
gen 34725
intro 34726
all 34719
imp 34713 34728
all 34729
= 7 0
imp 34731 89
all 34732
imp 34733 89
imp 34734 1478
all 34735
ind 34713
spec 196 1 4201
imp 112 201
imp 266 34739
spec 13075 0 13076
spec 34740 1 34741
mp 34734 34742 4201
mp 112 34743 13638
mp 195 34738 34744
intro 34745
dne 34746
intro 34747
gen 34748
mp 34736 34737 34749
= 128 51
imp 34751 89
all 34752
imp 34753 89
imp 34754 89
imp 1414 12204
imp 19644 2851
imp 34757 89
imp 34758 89
all 34759
imp 34760 89
imp 1527 1433
imp 1427 34762
imp 34763 89
imp 34761 34764
imp 34765 89
imp 34766 89
imp 12205 34767
imp 34768 89
imp 34769 89
imp 34756 34770
imp 34771 89
imp 34772 89
all 34773
imp 34774 89
spec 34661 0 4201
imp 34754 12204
imp 266 1027
all 34778
all 34779
imp 34780 968
imp 34781 89
imp 34782 89
imp 262 34783
imp 34784 89
imp 34785 89
all 34786
imp 34787 89
imp 34788 89
all 34789
imp 34790 89
= 64 5
imp 34792 89
imp 34791 34793
imp 34794 89
imp 34795 89
all 34796
imp 34797 89
imp 207 2265
imp 1484 34799
imp 34800 89
imp 34798 34801
imp 34802 89
imp 34803 89
imp 31077 34804
imp 34805 89
imp 34806 89
imp 34777 34807
imp 34808 89
spec 34773 1 4201
mp 34777 4201 12252
imp 19237 306
imp 34812 89
imp 34813 89
imp 262 34814
imp 34815 89
imp 34816 89
all 34817
imp 34818 89
imp 34819 89
all 34820
imp 34821 89
imp 56 89
imp 34822 34823
imp 34824 89
spec 34796 51 4201
spec 317 17 4201
mp 34822 4201 34827
mp 56 34828 6953
intro 34829
mp 34825 34826 34830
intro 34831
mp 34798 4201 34832
mp 34800 34833 17518
intro 34834
mp 34803 31091 34835
intro 34836
mp 34806 34811 34837
intro 34838
mp 34809 34810 34839
intro 34840
mp 34775 34776 34841
intro 34842
mp 34711 4201 34843
intro 34844
imp 22484 1546
imp 34846 89
imp 34847 89
all 34848
imp 34849 89
imp 34850 34579
imp 34851 89
imp 34852 89
imp 1544 34853
imp 34854 89
imp 34855 89
imp 34369 34856
imp 34857 89
imp 34858 89
all 34859
imp 34860 89
imp 34861 89
all 34862
imp 34863 89
imp 34419 89
all 34865
imp 34866 89
imp 510 34867
spec 34868 1 4201
= 33882 17
imp 34870 89
all 34871
imp 34872 89
spec 33902 5 33904
mp 33890 34874 33920
= 2078 17
imp 34876 89
all 34877
imp 34878 89
= 33882 1974
imp 34880 89
all 34881
imp 34882 89
= 33896 9749
imp 34884 89
all 34885
imp 34886 89
= 30496 5
imp 34888 89
all 34889
imp 34890 89
imp 34891 33900
imp 34887 34892
spec 33940 341 33941
spec 34893 5 34894
= 33896 1942
imp 34896 89
all 34897
imp 34898 89
imp 123 34899
imp 328 34900
imp 1248 34901
= 33896 2961
imp 34903 89
all 34904
imp 34905 89
imp 123 34906
imp 328 34907
imp 19355 34908
all 34909
spec 33959 127 33960
spec 34910 1 34911
spec 34902 1 34912
imp 1414 89
imp 13219 89
imp 34915 2077
spec 646 127 4201
spec 34916 51 34917
mp 34914 34918 4201
mp 1427 34913 34919
= 1428 0
subst 34921 0 1 13339 19927
subst 2084 341 0 34922 29881
mp 1415 4201 34923
intro 34924
mp 206 34925 13640
intro 34926
mp 5534 13639 34927
mp 332 34920 34928
mp 107 34929 33969
mp 34883 34895 34930
imp 32188 34891
spec 125 341 4201
spec 34932 5 34933
mp 928 34934 4201
mp 34879 34931 34935
mp 34873 34875 34936
mp 466 34869 34937
imp 34681 89
all 34939
imp 34940 89
imp 19788 3181
imp 34942 89
imp 34943 89
all 34944
imp 34945 89
imp 2289 3091
imp 3115 34947
imp 34948 89
imp 34946 34949
imp 34950 89
imp 34951 89
imp 3148 34952
imp 34953 89
imp 34954 89
imp 34604 34955
imp 34956 89
imp 34957 89
all 34958
imp 34959 89
imp 34960 89
all 34961
imp 34962 89
imp 3179 3448
imp 34964 89
imp 34965 89
all 34966
imp 34967 89
imp 3304 3196
imp 3190 34969
imp 34970 89
imp 34968 34971
imp 34972 89
imp 34973 89
imp 3446 34974
imp 34975 89
imp 34976 89
imp 3147 34977
imp 34978 89
imp 34979 89
all 34980
imp 34981 89
imp 34982 89
all 34983
imp 34984 89
= 386 0
imp 28525 34986
imp 2288 34986
imp 13968 2777
all 34989
all 34990
imp 34991 16815
imp 34992 89
imp 34993 89
imp 262 34994
imp 34995 89
imp 34996 89
all 34997
imp 34998 89
imp 34999 89
all 35000
imp 35001 89
imp 35002 3181
imp 35003 89
imp 35004 89
all 35005
imp 35006 89
imp 35007 34949
imp 35008 89
imp 35009 89
imp 34988 35010
imp 35011 89
imp 35012 89
imp 34987 35013
imp 35014 89
imp 35015 89
all 35016
imp 35017 89
spec 34983 183 4201
= 183 0
imp 2296 35020
imp 2290 35020
imp 15485 19558
imp 35023 89
imp 35024 89
imp 262 35025
imp 35026 89
imp 35027 89
all 35028
imp 35029 89
imp 35030 89
all 35031
imp 35032 89
imp 35033 26629
imp 35034 89
imp 35035 89
all 35036
imp 35037 89
imp 2291 2342
imp 2276 35039
imp 35040 89
imp 35038 35041
imp 35042 89
imp 35043 89
imp 35022 35044
imp 35045 89
imp 35046 89
imp 35021 35047
imp 35048 89
spec 35016 5 4201
mp 2296 4201 4201
intro 35051
dne 35052
intro 35053
mp 35021 4201 35054
mp 2290 4201 4201
intro 35056
dne 35057
intro 35058
mp 35022 4201 35059
imp 3025 2919
all 35061
all 35062
s 20609
+ 35064 1
= 35065 3031
imp 35066 89
all 35067
imp 35068 89
+ 3036 20609
= 17 35070
imp 35071 89
all 35072
imp 35073 89
imp 35074 89
imp 35069 35075
imp 35076 89
imp 35077 89
imp 35063 35078
imp 35079 89
imp 35080 89
imp 262 35081
imp 35082 89
imp 35083 89
all 35084
imp 35085 89
imp 35086 89
all 35087
imp 35088 89
* 8573 5
= 35090 142
imp 35091 89
imp 35089 35092
imp 35093 89
spec 35036 8573 4201
= 23079 2735
imp 35096 89
all 35097
imp 35098 89
+ 2740 20588
= 17 35100
imp 35101 89
all 35102
imp 35103 89
imp 35104 89
imp 35099 35105
imp 35106 89
imp 35107 89
imp 15485 35108
imp 35109 89
imp 35110 89
imp 262 35111
imp 35112 89
imp 35113 89
all 35114
imp 35115 89
imp 35116 89
all 35117
imp 35118 89
imp 2369 35119
spec 23144 17 23145
spec 35120 1 35121
mp 22484 35122 4201
mp 35089 4201 35123
* 845 17
= 35125 1
* 599 64
* 606 9383
= 35128 1
= 35128 2337
refl 35127
law 35131
subst 35130 64 127 4201 35132
subst 35129 9574 142 4201 35133
* 1 937
= 1 35128
* 1 2961
* 5 9767
= 35138 59
refl 35137
law 35140
subst 35139 2961 937 31606 35141
spec 31490 5 31491
* 2965 5
* 8505 17
= 35145 1379
refl 35144
law 35147
subst 35146 2965 8573 19091 35148
= 1 35145
spec 9946 5 31505
subst 35150 35144 35127 35151 35148
subst 35129 35144 35090 35149 35152
subst 35129 35090 35137 35143 35153
subst 35129 35137 35135 35142 35154
subst 35136 35127 35135 35155 35132
subst 35126 35137 35135 35142 35143
subst 35126 35135 35127 35156 35157
subst 35126 35127 142 35134 35158
mp 35091 35124 35159
intro 35160
mp 35094 35095 35161
intro 35162
mp 35038 4201 35163
mp 2276 4201 4201
= 2337 0
mul0 599
law 35167
subst 35166 0 127 27001 35168
= 1 12353
refl 9574
law 35171
subst 35170 9574 142 4201 35172
subst 12342 9574 0 35169 35173
mp 2290 4201 35174
intro 35175
mp 1387 35165 35176
intro 35177
intro 35178
mp 35040 35164 35179
intro 35180
mp 35043 35060 35181
intro 35182
mp 35046 35055 35183
intro 35184
mp 35049 35050 35185
intro 35186
mp 35018 35019 35187
intro 35188
intro 35189
mp 1280 4201 4201
intro 35191
intro 35192
mp 34370 4201 35193
intro 35194
dne 35195
mp 1280 35190 35196
intro 35197
mp 22484 4201 4201
intro 35199
intro 35200
mp 34370 4201 35201
intro 35202
dne 35203
mp 22484 35198 35204
intro 35205
mp 34371 35206 4201
mp 34985 4201 35207
intro 35208
gen 35209
mp 34373 4201 35210
intro 35211
dne 35212
intro 35213
mp 34376 4201 4201
intro 35215
intro 35216
mp 34378 4201 35217
intro 35218
dne 35219
mp 34376 35214 35220
intro 35221
mp 34374 4201 4201
intro 35223
intro 35224
mp 34378 4201 35225
intro 35226
dne 35227
mp 34374 35222 35228
intro 35229
mp 34379 4201 4201
intro 35231
intro 35232
mp 34381 4201 35233
intro 35234
dne 35235
mp 34379 35230 35236
intro 35237
mp 1417 4201 4201
intro 35239
intro 35240
mp 34381 4201 35241
intro 35242
dne 35243
mp 1417 35238 35244
intro 35245
mp 34382 4201 4201
intro 35247
intro 35248
mp 34384 4201 35249
intro 35250
dne 35251
mp 34382 35246 35252
intro 35253
mp 34369 4201 4201
intro 35255
intro 35256
mp 34384 4201 35257
intro 35258
dne 35259
mp 34369 35254 35260
intro 35261
mp 34385 35262 4201
mp 34963 4201 35263
intro 35264
gen 35265
mp 34387 4201 35266
intro 35267
dne 35268
mp 34941 4201 35269
intro 35270
gen 35271
mp 34664 34938 35272
intro 35273
dne 35274
mp 34864 4201 35275
intro 35276
gen 35277
mp 930 4201 35278
intro 35279
dne 35280
mp 34711 4201 35281
intro 35282
mp 2265 34845 35283
intro 35284
dne 35285
mp 34711 4201 35286
intro 35287
mp 206 4201 4201
intro 35289
dne 35290
intro 35291
intro 35292
mp 34800 34833 35293
intro 35294
mp 34803 31091 35295
intro 35296
mp 34806 34811 35297
intro 35298
mp 34809 34810 35299
intro 35300
mp 34775 34776 35301
intro 35302
mp 34711 4201 35303
intro 35304
mp 207 35288 35305
intro 35306
dne 35307
mp 34711 4201 35308
intro 35309
imp 722 1652
imp 1427 35311
spec 27277 17 27278
spec 35312 51 35313
mp 1484 35314 4201
mp 34754 35315 4201
mp 2572 27272 35316
intro 35317
dne 35318
intro 35319
intro 35320
mp 34800 34833 35321
intro 35322
mp 34803 31091 35323
intro 35324
mp 34806 34811 35325
intro 35326
mp 34809 34810 35327
intro 35328
mp 34775 34776 35329
intro 35330
mp 34711 4201 35331
intro 35332
mp 34755 35310 35333
intro 35334
dne 35335
intro 35336
imp 2036 34867
spec 35338 1 4201
imp 136 201
imp 827 35340
spec 13075 5 13076
spec 35341 17 35342
mp 466 35343 4201
imp 33166 136
spec 355 5 4201
spec 35345 17 35346
mp 673 35347 4201
mp 462 35344 35348
mp 510 35339 35349
intro 35350
gen 35351
mp 34721 35337 35352
intro 35353
gen 35354
intro 35355
gen 35356
mp 34730 34750 35357
mp 34714 34727 35358
gen 35359
mp 1480 34710 35360
intro 35361
= 1461 33583
imp 35363 89
all 35364
imp 35365 89
* 650 127
= 1140 35367
imp 35368 89
all 35369
imp 35370 89
+ 35367 1
= 35372 5
imp 35373 89
all 35374
imp 35375 89
= 1140 5
imp 35377 89
all 35378
imp 35379 89
imp 35376 35380
imp 35371 35381
+ 2488 1
= 35383 17
imp 35384 89
all 35385
imp 35386 89
= 35383 5
imp 35388 89
all 35389
imp 35390 89
imp 123 35391
imp 35387 35392
all 35393
s 163
spec 140 35395 4201
spec 35394 3836 35396
spec 35382 70 35397
+ 161 51
+ 35399 1
= 35400 33583
imp 35401 89
all 35402
imp 35403 89
= 1461 35399
imp 35405 89
all 35406
imp 35407 89
+ 1138 51
= 1140 35409
imp 35410 89
all 35411
imp 35412 89
+ 35409 1
= 35414 5
imp 35415 89
all 35416
imp 35417 89
imp 35418 35380
imp 35413 35419
+ 163 51
spec 35394 35421 35396
spec 35420 3836 35422
= 35395 35421
= 1460 1
imp 35425 35380
spec 125 35395 4201
spec 35426 35421 35427
+ 51 9291
= 1 35399
= 35399 1
+ 9291 51
+ 2192 1
+ 1 2192
= 35433 35434
spec 15 9291 4201
spec 35435 51 35436
= 35399 6274
spec 10163 5 10164
refl 35421
law 35440
subst 35438 163 9291 35439 35441
subst 35431 35432 35429 35437 35442
subst 35430 35421 35429 35443 35441
s 9291
+ 2192 51
= 1 35446
= 35446 1
+ 9291 0
s 35449
+ 2192 0
s 35451
= 35452 208
add0 9291
law 35454
refl 35450
law 35456
subst 35453 35449 9291 35455 35457
addS 9291 0
law 35459
subst 35448 35450 35445 35458 35460
refl 35432
law 35462
subst 35447 35432 35445 35461 35463
= 1460 208
refl 35395
law 35466
subst 35465 163 9291 35439 35467
subst 35425 35445 35432 35464 35468
subst 35425 35432 35429 35437 35469
subst 35425 35429 35421 35444 35470
mp 35424 35428 35471
mp 35408 35423 35472
+ 161 17
+ 35474 1
= 35475 33583
imp 35476 89
all 35477
imp 35478 89
= 35400 35474
imp 35480 89
all 35481
imp 35482 89
+ 1138 127
= 35414 35484
imp 35485 89
all 35486
imp 35487 89
+ 35484 1
= 35489 5
imp 35490 89
all 35491
imp 35492 89
imp 35493 35418
imp 35488 35494
+ 2487 51
+ 35496 1
= 35497 17
imp 35498 89
all 35499
imp 35500 89
= 35497 5
imp 35502 89
all 35503
imp 35504 89
imp 123 35505
imp 35501 35506
all 35507
+ 163 5
spec 140 35421 4201
spec 35508 35509 35510
spec 35495 3836 35511
= 162 161
imp 35513 89
all 35514
imp 35515 89
+ 1138 1
= 35517 1138
imp 35518 89
all 35519
imp 35520 89
+ 1138 5
= 35414 35522
imp 35523 89
all 35524
imp 35525 89
imp 332 35526
imp 35521 35527
+ 2487 1
= 35529 2487
imp 35530 89
all 35531
imp 35532 89
+ 2487 17
+ 35534 1
+ 2487 5
= 35535 35536
imp 35537 89
all 35538
imp 35539 89
imp 123 35540
imp 35533 35541
all 35542
+ 9685 1
= 35544 127
imp 35545 89
all 35546
imp 35547 89
+ 9685 17
+ 35549 1
= 35550 150
imp 35551 89
all 35552
imp 35553 89
imp 123 35554
imp 35548 35555
all 35556
all 35557
spec 159 163 4201
spec 35558 163 35559
spec 35543 51 35560
spec 35528 5 35561
spec 107 163 4201
mp 35516 35562 35563
mp 328 35564 4201
mp 35483 35512 35565
= 35509 3836
= 35474 1
imp 35568 35493
spec 125 35509 4201
spec 35569 3836 35570
+ 5 9291
= 1 33583
= 33583 1
* 5148 5
+ 51 142
* 35576 17
= 35577 1
+ 248 163
+ 6421 161
= 35580 1
+ 5 163
+ 17 161
= 35583 25
refl 35582
law 35585
subst 35584 163 9291 35439 35586
+ 1 161
= 35580 35588
refl 35579
law 35590
subst 35589 248 5 6427 35591
subst 35581 35582 35572 35587 35592
* 35576 1
+ 55 1428
= 35594 35595
spec 5967 127 5968
spec 35596 5 35597
subst 35578 35579 35572 35593 35598
= 33583 1379
= 648 1
spec 8554 51 8555
+ 142 51
= 1 35603
= 35603 1
s 13459
= 35606 208
refl 28272
law 35608
subst 35607 12913 127 12915 35609
addS 127 0
law 35611
subst 35605 28272 386 35610 35612
refl 5160
law 35614
subst 35604 5160 386 35613 35615
subst 35601 5160 5148 35602 35616
refl 3836
law 35618
subst 35600 386 5148 35617 35619
subst 35574 35575 35572 35599 35620
subst 35573 3836 35572 35621 35619
+ 9291 5
spec 35435 5 35436
= 35474 42
refl 35509
law 35626
subst 35625 163 9291 35439 35627
subst 35568 35623 35572 35624 35628
subst 35568 35572 3836 35622 35629
mp 35567 35571 35630
mp 35479 35566 35631
mp 35404 35473 35632
mp 35366 35398 35633
= 2523 142
imp 35635 89
all 35636
imp 35637 89
= 35372 1974
imp 35639 89
all 35640
imp 35641 89
imp 136 35642
imp 35638 35643
= 3357 282
imp 35645 89
all 35646
imp 35647 89
= 33065 1942
imp 35649 89
all 35650
imp 35651 89
imp 123 35652
imp 35648 35653
all 35654
= 3326 127
imp 35656 89
all 35657
imp 35658 89
+ 18632 1
= 35660 163
imp 35661 89
all 35662
imp 35663 89
imp 123 35664
imp 35659 35665
all 35666
all 35667
spec 172 386 4201
spec 35668 17 35669
spec 35655 5 35670
spec 35644 1 35671
mp 1459 35672 4201
mp 123 35673 4201
mp 33588 35634 35674
intro 35675
intro 35676
intro 35677
gen 35678
gen 35679
gen 35680
gen 35681
mp 1472 35362 35682
intro 35683
mp 1427 4201 4201
mp 1234 35685 4201
intro 35686
mp 1435 4201 4201
intro 35688
intro 35689
mp 1437 4201 35690
intro 35691
dne 35692
mp 1435 35687 35693
intro 35694
mp 1423 4201 4201
intro 35696
intro 35697
mp 1437 4201 35698
intro 35699
dne 35700
mp 1423 35695 35701
intro 35702
mp 1438 4201 4201
intro 35704
intro 35705
mp 1440 4201 35706
intro 35707
dne 35708
mp 1438 35703 35709
intro 35710
mp 1440 4201 35241
intro 35712
dne 35713
mp 1417 35711 35714
intro 35715
mp 1441 4201 4201
intro 35717
intro 35718
mp 1443 4201 35719
intro 35720
dne 35721
mp 1441 35716 35722
intro 35723
mp 1416 4201 4201
intro 35725
intro 35726
mp 1443 4201 35727
intro 35728
dne 35729
mp 1416 35724 35730
intro 35731
mp 1444 35732 4201
intro 35733
intro 35734
intro 35735
gen 35736
gen 35737
gen 35738
gen 35739
mp 1455 35684 35740
intro 35741
imp 34368 1350
imp 2290 1350
= 1058 282
imp 35745 89
imp 18568 35746
imp 35747 89
imp 35748 89
all 35749
imp 35750 89
= 2965 127
imp 35752 89
all 35753
imp 35754 89
imp 35755 89
imp 2291 35756
imp 19355 35757
imp 35758 89
imp 35751 35759
imp 35760 89
imp 35761 89
imp 35744 35762
imp 35763 89
imp 35764 89
imp 35743 35765
imp 35766 89
imp 1378 1380
imp 35767 35768
imp 2296 2290
imp 2288 2290
imp 18630 2331
imp 35772 89
imp 35773 89
all 35774
imp 35775 89
imp 35776 2345
imp 35777 89
imp 35778 89
imp 35771 35779
imp 35780 89
imp 35781 89
imp 35770 35782
imp 35783 89
imp 18568 2370
imp 35784 35785
all 35786
imp 28525 1233
imp 1180 2777
all 35789
all 35790
imp 35791 1367
imp 35792 89
imp 35793 89
imp 262 35794
imp 35795 89
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
all 35800
imp 35801 89
imp 35802 26872
imp 35803 89
imp 35804 89
all 35805
imp 35806 89
imp 3304 28613
imp 3115 35808
imp 35809 89
imp 35807 35810
imp 35811 89
imp 35812 89
imp 17345 35813
imp 35814 89
imp 35815 89
imp 35788 35816
imp 35817 89
imp 2805 3180
imp 35818 35819
all 35820
all 35821
imp 3146 1233
imp 18769 1381
imp 35824 89
imp 35825 89
all 35826
imp 35827 89
= 3191 17
imp 35829 89
all 35830
imp 35831 89
imp 35832 89
imp 1387 35833
imp 3190 35834
imp 35835 89
imp 35828 35836
imp 35837 89
imp 35838 89
imp 1351 35839
imp 35840 89
imp 35841 89
imp 35823 35842
imp 35843 89
imp 35844 34501
all 35845
all 35846
all 35847
spec 1409 142 4201
spec 35848 127 35849
spec 35822 17 35850
spec 35787 5 35851
spec 35769 1 35852
mp 1403 35853 4201
mp 1224 35854 4201
intro 35855
gen 35856
intro 35857
gen 35858
gen 35859
gen 35860
gen 35861
mp 1450 35742 35862
intro 35863
= 9383 142
imp 1354 1199
imp 35866 89
imp 35867 89
imp 262 35868
imp 35869 89
imp 35870 89
all 35871
imp 35872 89
imp 35873 89
all 35874
imp 35875 89
imp 3873 14200
imp 35877 89
imp 35878 89
imp 262 35879
imp 35880 89
imp 35881 89
all 35882
imp 35883 89
imp 35884 89
all 35885
imp 35886 89
imp 18568 119
imp 35887 35888
imp 3356 28845
imp 35890 89
imp 35891 89
imp 262 35892
imp 35893 89
imp 35894 89
all 35895
imp 35896 89
imp 35897 89
all 35898
imp 35899 89
imp 18630 119
imp 35900 35901
all 35902
spec 19792 127 19793
spec 35903 1 35904
spec 35889 5 35905
mp 1378 35906 4201
mp 35876 35907 4201
subst 35745 1 5 35908 4201
intro 35909
mp 1380 4201 4201
intro 35911
intro 35912
mp 1382 4201 35913
intro 35914
dne 35915
mp 1380 35910 35916
intro 35917
mp 1378 4201 4201
intro 35919
intro 35920
mp 1382 4201 35921
intro 35922
dne 35923
mp 1378 35918 35924
intro 35925
mp 1383 35926 4201
mp 35865 4201 35927
intro 35928
gen 35929
mp 1385 4201 35930
intro 35931
dne 35932
intro 35933
mp 1394 4201 4201
intro 35935
intro 35936
mp 1396 4201 35937
intro 35938
dne 35939
mp 1394 35934 35940
intro 35941
mp 1386 4201 4201
intro 35943
intro 35944
mp 1396 4201 35945
intro 35946
dne 35947
mp 1386 35942 35948
intro 35949
mp 1397 4201 4201
intro 35951
intro 35952
mp 1399 4201 35953
intro 35954
dne 35955
mp 1397 35950 35956
intro 35957
mp 1351 4201 4201
intro 35959
intro 35960
mp 1399 4201 35961
intro 35962
dne 35963
mp 1351 35958 35964
intro 35965
mp 1400 4201 4201
intro 35967
intro 35968
mp 1402 4201 35969
intro 35970
dne 35971
mp 1400 35966 35972
intro 35973
mp 1349 4201 4201
intro 35975
intro 35976
mp 1402 4201 35977
intro 35978
dne 35979
mp 1349 35974 35980
intro 35981
mp 1403 35982 4201
intro 35983
intro 35984
gen 35985
gen 35986
gen 35987
gen 35988
gen 35989
mp 1410 35864 35990
intro 35991
imp 1279 89
all 35993
spec 18543 5 18544
imp 27906 89
all 35996
imp 27938 89
all 35998
imp 35999 89
spec 922 282 4201
spec 36000 142 36001
= 10200 282
imp 36003 89
all 36004
imp 36005 89
= 2337 127
imp 36007 89
all 36008
imp 36009 89
= 10200 2197
imp 36011 89
all 36012
imp 36013 89
* 31778 1
= 36015 163
imp 36016 89
all 36017
imp 36018 89
imp 36019 3090
imp 1234 36020
* 161 1
= 36022 1974
imp 36023 89
all 36024
imp 36025 89
imp 36026 927
imp 1387 36027
all 36028
spec 1243 5 4201
spec 36029 599 36030
spec 36021 17 36031
subst 29923 9383 142 4201 29928
subst 12342 9383 0 29926 36033
mp 2290 4201 36034
intro 36035
mp 1527 36032 36036
= 36015 5
imp 36038 89
all 36039
imp 36040 89
subst 36041 142 9383 36033 4201
mp 36014 36037 36042
mp 36010 4201 36043
intro 36044
= 10200 5
imp 36046 89
all 36047
imp 36048 89
= 36015 17
imp 36050 89
all 36051
imp 36052 89
imp 927 36041
imp 36053 36054
* 31945 1
= 36056 17
imp 36057 89
all 36058
imp 36059 89
= 36056 5
imp 36061 89
all 36062
imp 36063 89
imp 927 36064
imp 36060 36065
all 36066
spec 935 937 4201
spec 36067 1 36068
spec 36055 142 36069
s 31945
+ 36071 1
= 36072 2735
imp 36073 89
all 36074
imp 36075 89
+ 2740 31945
= 17 36077
imp 36078 89
all 36079
imp 36080 89
imp 36081 89
imp 36076 36082
imp 36083 89
imp 36084 89
imp 2922 36085
imp 36086 89
imp 36087 89
imp 262 36088
imp 36089 89
imp 36090 89
all 36091
imp 36092 89
imp 36093 89
all 36094
imp 36095 89
= 649 599
imp 36097 89
all 36098
imp 36099 89
= 2523 606
imp 36101 89
all 36102
imp 36103 89
* 282 1249
s 36105
+ 36106 1
= 36107 13974
imp 36108 89
all 36109
imp 36110 89
+ 13979 36105
= 17 36112
imp 36113 89
all 36114
imp 36115 89
imp 36116 89
imp 36111 36117
imp 36118 89
imp 36119 89
imp 16775 36120
imp 36121 89
imp 36122 89
imp 262 36123
imp 36124 89
imp 36125 89
all 36126
imp 36127 89
imp 36128 89
all 36129
imp 36130 89
imp 34484 36041
imp 36131 36132
imp 36104 36133
= 3357 777
imp 36135 89
all 36136
imp 36137 89
imp 34516 927
imp 16893 36139
imp 36138 36140
all 36141
imp 18650 18690
imp 36143 89
imp 36144 89
imp 262 36145
imp 36146 89
imp 36147 89
all 36148
imp 36149 89
imp 36150 89
all 36151
imp 36152 89
imp 3179 927
imp 36153 36154
imp 35659 36155
all 36156
all 36157
imp 3238 1199
imp 36159 89
imp 36160 89
imp 262 36161
imp 36162 89
imp 36163 89
all 36164
imp 36165 89
imp 36166 89
all 36167
imp 36168 89
imp 20251 927
imp 36169 36170
imp 147 36171
all 36172
all 36173
all 36174
spec 1231 599 4201
spec 36175 386 36176
spec 36158 282 36177
spec 36142 937 36178
spec 36134 1 36179
= 13238 142
imp 36181 89
all 36182
imp 36183 89
imp 36184 89
= 2292 5
imp 36186 89
all 36187
imp 36188 89
imp 36189 89
imp 36190 12132
spec 646 282 4201
spec 36191 127 36192
mp 36185 36193 4201
mp 36100 36180 36194
imp 34444 1199
imp 36196 89
imp 36197 89
imp 262 36198
imp 36199 89
imp 36200 89
all 36201
imp 36202 89
imp 36203 89
all 36204
imp 36205 89
= 23079 13974
imp 36207 89
all 36208
imp 36209 89
+ 13979 20588
= 17 36211
imp 36212 89
all 36213
imp 36214 89
imp 36215 89
imp 36210 36216
imp 36217 89
imp 36218 89
imp 16775 36219
imp 36220 89
imp 36221 89
imp 262 36222
imp 36223 89
imp 36224 89
all 36225
imp 36226 89
imp 36227 89
all 36228
imp 36229 89
imp 2329 36230
spec 23144 127 23145
spec 36231 5 36232
mp 36206 36233 4201
mp 36096 36195 36234
mp 27906 36235 4201
mp 36049 36070 36236
spec 34485 1 4201
mp 27906 36238 4201
mp 455 36237 36239
mp 36006 36045 36240
intro 36241
imp 2329 35745
spec 36243 5 4201
mp 36206 36244 4201
mp 35865 36242 36245
mp 89 4201 36246
intro 36247
gen 36248
mp 35997 36002 36249
intro 36250
dne 36251
mp 89 4201 36252
intro 36253
gen 36254
mp 35994 35995 36255
intro 36256
dne 36257
intro 36258
dne 36259
intro 36260
mp 1330 4201 36261
imp 34455 89
all 36263
spec 36000 17 36001
imp 927 1432
imp 32230 36266
all 36267
spec 935 5 4201
spec 36268 1 36269
spec 933 142 36270
imp 27895 28845
imp 36272 89
imp 36273 89
imp 262 36274
imp 36275 89
imp 36276 89
all 36277
imp 36278 89
imp 36279 89
all 36280
imp 36281 89
= 2292 282
imp 36283 89
all 36284
imp 36285 89
imp 34473 25441
imp 36287 89
imp 36288 89
imp 262 36289
imp 36290 89
imp 36291 89
all 36292
imp 36293 89
imp 36294 89
all 36295
imp 36296 89
imp 2329 931
imp 36297 36298
imp 36286 36299
= 16336 599
imp 36301 89
all 36302
imp 36303 89
= 649 4508
imp 36305 89
all 36306
imp 36307 89
+ 4513 142
= 17 36309
imp 36310 89
all 36311
imp 36312 89
imp 36313 89
imp 36308 36314
imp 36315 89
imp 36316 89
imp 34505 36317
imp 36318 89
imp 36319 89
imp 262 36320
imp 36321 89
imp 36322 89
all 36323
imp 36324 89
imp 36325 89
all 36326
imp 36327 89
imp 3325 4247
imp 36329 89
imp 36330 89
imp 262 36331
imp 36332 89
imp 36333 89
all 36334
imp 36335 89
imp 36336 89
all 36337
imp 36338 89
imp 36339 927
imp 36328 36340
imp 36304 36341
all 36342
= 3142 127
imp 36344 89
all 36345
imp 36346 89
imp 4634 3165
all 36348
all 36349
= 649 4640
imp 36351 89
all 36352
imp 36353 89
+ 4645 142
= 17 36355
imp 36356 89
all 36357
imp 36358 89
imp 36359 89
imp 36354 36360
imp 36361 89
imp 36362 89
imp 36350 36363
imp 36364 89
imp 36365 89
imp 262 36366
imp 36367 89
imp 36368 89
all 36369
imp 36370 89
imp 36371 89
all 36372
imp 36373 89
imp 36374 36154
imp 36347 36375
all 36376
all 36377
spec 36175 282 36176
spec 36378 127 36379
spec 36343 5 36380
spec 36300 1 36381
mp 36184 36382 4201
mp 36282 36383 4201
mp 34455 36384 4201
mp 927 36271 36385
spec 453 17 4201
spec 36243 1 4201
mp 34455 36388 4201
mp 1380 36387 36389
intro 36390
mp 455 36386 36391
mp 31207 4201 36392
intro 36393
gen 36394
mp 36264 36265 36395
intro 36396
dne 36397
intro 36398
gen 36399
intro 36400
mp 1331 36262 36401
intro 36402
intro 36403
intro 36404
intro 36405
intro 36406
gen 36407
gen 36408
gen 36409
gen 36410
gen 36411
mp 1343 35992 36412
intro 36413
spec 343 1 4201
= 142 208
imp 36416 89
all 36417
spec 213 127 4201
mp 1387 36419 4201
= 163 17
* 163 208
= 36422 235
* 161 208
* 127 208
= 36424 36425
= 161 127
imp 36426 36427
* 1138 208
= 36429 236
= 1138 5
imp 36430 36431
all 36432
spec 244 163 4201
spec 36433 17 36434
spec 36428 1 36435
= 36022 341
* 161 282
= 36438 1
* 2396 17
= 36440 1
subst 36441 161 2192 10234 4201
= 1 36440
* 9874 17
= 36444 1
* 142 2187
= 36446 1
* 9291 142
spec 29023 142 29024
= 36438 8532
refl 29973
law 36451
subst 36450 163 9291 35439 36452
= 1 36438
* 142 70
= 36022 36455
spec 29010 5 29011
spec 36456 142 36457
subst 36454 29973 29968 36458 36452
subst 36447 29973 36448 36453 36459
subst 36447 36448 28959 36449 36460
* 142 9749
= 36462 1428
spec 10232 5 10233
refl 29983
law 36465
subst 36463 1974 28993 36464 36466
* 9874 1
* 142 1283
= 36468 36469
spec 29010 142 29011
spec 36470 5 36471
subst 36445 29983 29968 36467 36472
subst 36445 29968 28959 36461 36473
= 36440 1379
spec 10232 127 10233
refl 29953
law 36477
subst 36475 2068 9863 36476 36478
subst 36441 29965 28959 36474 36479
subst 36443 29953 28959 36480 36478
subst 36439 36448 28959 36449 36453
subst 36439 28959 29953 36481 36482
subst 36439 29953 2192 36442 36483
subst 36437 142 208 4201 36484
mp 36423 36436 36485
mp 36421 4201 36486
intro 36487
gen 36488
mp 36418 36420 36489
intro 36490
dne 36491
mp 924 36415 36492
intro 36493
mp 345 4201 36494
intro 36495
gen 36496
mp 1238 4201 36497
intro 36498
dne 36499
intro 36500
intro 36501
gen 36502
gen 36503
gen 36504
mp 1244 36414 36505
intro 36506
spec 36000 1 36001
imp 3873 16088
imp 36509 89
imp 36510 89
imp 262 36511
imp 36512 89
imp 36513 89
all 36514
imp 36515 89
imp 36516 89
all 36517
imp 36518 89
= 28801 1298
imp 36520 89
all 36521
imp 36522 89
+ 1303 9574
= 17 36524
imp 36525 89
all 36526
imp 36527 89
imp 36528 89
imp 36523 36529
imp 36530 89
imp 36531 89
imp 3873 36532
imp 36533 89
imp 36534 89
imp 262 36535
imp 36536 89
imp 36537 89
all 36538
imp 36539 89
imp 36540 89
all 36541
imp 36542 89
s 12353
+ 36544 1
= 36545 3328
imp 36546 89
all 36547
imp 36548 89
+ 3333 12353
= 17 36550
imp 36551 89
all 36552
imp 36553 89
imp 36554 89
imp 36549 36555
imp 36556 89
imp 36557 89
imp 3356 36558
imp 36559 89
imp 36560 89
imp 262 36561
imp 36562 89
imp 36563 89
all 36564
imp 36565 89
imp 36566 89
all 36567
imp 36568 89
imp 18630 32188
imp 36569 36570
= 649 4341
imp 36572 89
all 36573
imp 36574 89
+ 4346 142
= 17 36576
imp 36577 89
all 36578
imp 36579 89
imp 36580 89
imp 36575 36581
imp 36582 89
imp 36583 89
imp 4337 36584
imp 36585 89
imp 36586 89
imp 262 36587
imp 36588 89
imp 36589 89
all 36590
imp 36591 89
imp 36592 89
all 36593
imp 36594 89
imp 18712 119
imp 36595 36596
all 36597
spec 23020 142 23021
spec 36598 341 36599
spec 36571 17 36600
= 36545 3837
imp 36602 89
all 36603
imp 36604 89
+ 3842 12353
= 17 36606
imp 36607 89
all 36608
imp 36609 89
imp 36610 89
imp 36605 36611
imp 36612 89
imp 36613 89
imp 23027 36614
imp 36615 89
imp 36616 89
imp 262 36617
imp 36618 89
imp 36619 89
all 36620
imp 36621 89
imp 36622 89
all 36623
imp 36624 89
+ 2811 606
= 184 36626
imp 36627 89
all 36628
imp 36629 89
imp 36630 2315
all 36631
all 36632
s 8753
+ 36634 1
+ 810 282
s 36636
* 36637 5
s 36638
= 36635 36639
imp 36640 89
all 36641
imp 36642 89
* 1 36639
+ 36644 8753
= 17 36645
imp 36646 89
all 36647
imp 36648 89
imp 36649 89
imp 36643 36650
imp 36651 89
imp 36652 89
imp 36633 36653
imp 36654 89
imp 36655 89
imp 262 36656
imp 36657 89
imp 36658 89
all 36659
imp 36660 89
imp 36661 89
all 36662
imp 36663 89
imp 2805 36664
imp 28796 2777
all 36666
all 36667
s 12379
+ 36669 1
= 36670 28805
imp 36671 89
all 36672
imp 36673 89
+ 28810 12379
= 17 36675
imp 36676 89
all 36677
imp 36678 89
imp 36679 89
imp 36674 36680
imp 36681 89
imp 36682 89
imp 36668 36683
imp 36684 89
imp 36685 89
imp 262 36686
imp 36687 89
imp 36688 89
all 36689
imp 36690 89
imp 36691 89
all 36692
imp 36693 89
imp 23118 36694
all 36695
imp 27895 3370
imp 36697 89
imp 36698 89
imp 262 36699
imp 36700 89
imp 36701 89
all 36702
imp 36703 89
imp 36704 89
all 36705
imp 36706 89
imp 28874 3165
all 36708
all 36709
imp 36710 28895
imp 36711 89
imp 36712 89
imp 262 36713
imp 36714 89
imp 36715 89
all 36716
imp 36717 89
imp 36718 89
all 36719
imp 36720 89
imp 18954 36721
all 36722
all 36723
imp 34484 36724
imp 1134 3235
all 36726
all 36727
imp 36728 1158
imp 36729 89
imp 36730 89
imp 262 36731
imp 36732 89
imp 36733 89
all 36734
imp 36735 89
imp 36736 89
all 36737
imp 36738 89
imp 24469 36739
all 36740
all 36741
imp 23118 36742
all 36743
spec 1175 599 4201
spec 36744 282 36745
spec 36725 127 36746
mp 36707 36747 4201
spec 36696 5 36748
spec 36665 1 36749
mp 18540 36750 4201
subst 36625 562 142 4201 36751
mp 36543 36601 36752
mp 36519 36753 4201
= 341 341
= 1428 1974
imp 36756 89
spec 36757 1 4201
mp 36755 36758 29880
intro 36759
subst 1287 341 17 36754 36760
mp 2000 4201 36761
intro 36762
gen 36763
mp 18542 36508 36764
intro 36765
dne 36766
mp 345 4201 36767
intro 36768
gen 36769
mp 146 4201 36770
intro 36771
dne 36772
intro 36773
intro 36774
intro 36775
gen 36776
gen 36777
gen 36778
gen 36779
gen 36780
mp 1232 36507 36781
intro 36782
+ 777 876
= 184 36784
imp 36785 89
all 36786
imp 36787 89
imp 36788 1115
all 36789
all 36790
+ 599 648
s 36792
* 36793 5
s 36794
= 1140 36795
imp 36796 89
all 36797
imp 36798 89
* 1 36795
+ 36800 1138
= 17 36801
imp 36802 89
all 36803
imp 36804 89
imp 36805 89
imp 36799 36806
imp 36807 89
imp 36808 89
imp 36791 36809
imp 36810 89
imp 36811 89
imp 262 36812
imp 36813 89
imp 36814 89
all 36815
imp 36816 89
imp 36817 89
all 36818
imp 36819 89
imp 19326 36820
all 36821
imp 1171 36822
all 36823
= 184 16403
imp 36825 89
all 36826
imp 36827 89
imp 36828 1027
all 36829
all 36830
* 19063 5
s 36832
= 28303 36833
imp 36834 89
all 36835
imp 36836 89
* 1 36833
+ 36838 2068
= 17 36839
imp 36840 89
all 36841
imp 36842 89
imp 36843 89
imp 36837 36844
imp 36845 89
imp 36846 89
imp 36831 36847
imp 36848 89
imp 36849 89
imp 262 36850
imp 36851 89
imp 36852 89
all 36853
imp 36854 89
imp 36855 89
all 36856
imp 36857 89
imp 34791 36858
all 36859
ind 1171
= 184 5598
imp 36862 89
all 36863
imp 36864 89
imp 36865 1115
all 36866
all 36867
* 19065 5
s 36869
= 752 36870
imp 36871 89
all 36872
imp 36873 89
* 1 36870
+ 36875 127
= 17 36876
imp 36877 89
all 36878
imp 36879 89
imp 36880 89
imp 36874 36881
imp 36882 89
imp 36883 89
imp 36868 36884
imp 36885 89
imp 36886 89
imp 262 36887
imp 36888 89
imp 36889 89
all 36890
imp 36891 89
imp 36892 89
all 36893
imp 36894 89
imp 19644 980
spec 982 127 4201
spec 36896 1 36897
mp 34791 36898 4201
subst 1653 1 51 36899 6211
subst 30073 51 1 36900 6625
subst 4052 59 5 36901 9537
imp 15684 22803
imp 36903 89
imp 36904 89
imp 262 36905
imp 36906 89
imp 36907 89
all 36908
imp 36909 89
imp 36910 89
all 36911
imp 36912 89
subst 36913 17 6865 13345 4201
subst 36895 5 59 36902 36914
intro 36915
gen 36916
mp 36860 36861 36917
imp 3028 3072
imp 36919 89
imp 36920 89
imp 262 36921
imp 36922 89
imp 36923 89
all 36924
imp 36925 89
imp 36926 89
all 36927
imp 36928 89
= 5 8573
imp 36930 89
imp 34455 36931
imp 36932 89
imp 36933 89
all 36934
imp 36935 89
imp 36929 36936
imp 880 2919
all 36938
all 36939
imp 36940 996
imp 36941 89
imp 36942 89
imp 262 36943
imp 36944 89
imp 36945 89
all 36946
imp 36947 89
imp 36948 89
all 36949
imp 36950 89
= 5 19088
imp 36952 89
imp 2805 36953
imp 36954 89
imp 36955 89
all 36956
imp 36957 89
imp 36951 36958
all 36959
spec 1068 142 4201
spec 36960 5 36961
spec 36937 1 36962
mp 19326 36963 4201
+ 810 1296
= 184 36965
imp 36966 89
all 36967
imp 36968 89
imp 36969 1265
all 36970
all 36971
+ 606 650
s 36973
* 36974 5
s 36975
= 35383 36976
imp 36977 89
all 36978
imp 36979 89
* 1 36976
+ 36981 2487
= 17 36982
imp 36983 89
all 36984
imp 36985 89
imp 36986 89
imp 36980 36987
imp 36988 89
imp 36989 89
imp 36972 36990
imp 36991 89
imp 36992 89
imp 262 36993
imp 36994 89
imp 36995 89
all 36996
imp 36997 89
imp 36998 89
all 36999
imp 37000 89
+ 1249 2725
= 184 37002
imp 37003 89
all 37004
imp 37005 89
imp 37006 2919
all 37007
all 37008
s 36784
* 37010 5
s 37011
= 752 37012
imp 37013 89
all 37014
imp 37015 89
* 1 37012
+ 37017 127
= 17 37018
imp 37019 89
all 37020
imp 37021 89
imp 37022 89
imp 37016 37023
imp 37024 89
imp 37025 89
imp 37009 37026
imp 37027 89
imp 37028 89
imp 262 37029
imp 37030 89
imp 37031 89
all 37032
imp 37033 89
imp 37034 89
all 37035
imp 37036 89
* 341 282
* 1974 599
= 37039 1
* 127 8532
* 142 937
= 37042 1428
subst 1767 5 8532 4201 11167
refl 37041
law 37045
subst 37043 8532 5 37044 37046
* 1 884
= 1 37042
= 37042 1
* 1058 282
spec 28996 282 28997
= 37039 8573
refl 37038
law 37054
subst 37053 341 1058 29002 37055
= 1 37039
spec 9992 282 29012
subst 37057 37038 37041 37058 37055
subst 37050 37038 37051 37056 37059
subst 37050 37051 37048 37052 37060
subst 37049 37041 37048 37061 37046
subst 37040 37051 37048 37052 37056
subst 37040 37048 37041 37062 37063
subst 37040 37041 163 37047 37064
* 12353 810
s 37066
+ 37067 1
= 37068 3837
imp 37069 89
all 37070
imp 37071 89
+ 3842 37066
= 17 37073
imp 37074 89
all 37075
imp 37076 89
imp 37077 89
imp 37072 37078
imp 37079 89
imp 37080 89
imp 28199 37081
imp 37082 89
imp 37083 89
imp 262 37084
imp 37085 89
imp 37086 89
all 37087
imp 37088 89
imp 37089 89
all 37090
imp 37091 89
s 148
+ 142 183
s 8015
= 37095 1
+ 51 3559
+ 282 386
= 1 37098
= 37098 1
+ 142 4970
+ 282 5148
= 37102 1
+ 51 148
+ 51 8015
= 37105 319
refl 37104
law 37107
subst 37106 148 3559 8021 37108
+ 282 319
+ 51 1344
= 37110 37111
spec 31798 51 31799
spec 37112 17 37113
subst 37103 37104 37097 37109 37114
= 37098 1344
refl 37094
law 37117
subst 37116 183 4970 28283 37118
subst 37100 37101 37097 37115 37119
subst 37099 37094 37097 37120 37118
+ 3559 51
+ 8670 51
= 37123 1
+ 17 35576
spec 5208 142 5214
+ 17 35603
+ 127 19055
= 37128 128
spec 8019 51 8020
refl 37127
law 37131
subst 37129 35603 35576 37130 37132
spec 8688 51 8689
subst 37124 37127 37125 37133 37134
subst 37124 37125 37097 37126 37135
s 3559
= 1 37123
+ 3559 0
s 37139
+ 8670 0
s 37141
= 37142 208
add0 3559
law 37144
refl 37140
law 37146
subst 37143 37139 3559 37145 37147
addS 3559 0
law 37149
subst 37124 37140 37137 37148 37150
refl 37122
law 37152
subst 37138 37122 37137 37151 37153
= 37095 208
refl 37093
law 37156
subst 37155 148 3559 8021 37157
subst 37096 37137 37122 37154 37158
subst 37096 37122 37097 37136 37159
subst 37096 37097 37094 37121 37160
= 184 26248
imp 37162 89
all 37163
imp 37164 89
imp 37165 1265
all 37166
all 37167
+ 606 282
s 37169
* 37170 5
s 37171
= 28801 37172
imp 37173 89
all 37174
imp 37175 89
* 1 37172
+ 37177 9574
= 17 37178
imp 37179 89
all 37180
imp 37181 89
imp 37182 89
imp 37176 37183
imp 37184 89
imp 37185 89
imp 37168 37186
imp 37187 89
imp 37188 89
imp 262 37189
imp 37190 89
imp 37191 89
all 37192
imp 37193 89
imp 37194 89
all 37195
imp 37196 89
= 184 26250
imp 37198 89
all 37199
imp 37200 89
imp 37201 2919
all 37202
all 37203
s 1130
* 37205 5
s 37206
= 752 37207
imp 37208 89
all 37209
imp 37210 89
* 1 37207
+ 37212 127
= 17 37213
imp 37214 89
all 37215
imp 37216 89
imp 37217 89
imp 37211 37218
imp 37219 89
imp 37220 89
imp 37204 37221
imp 37222 89
imp 37223 89
imp 262 37224
imp 37225 89
imp 37226 89
all 37227
imp 37228 89
imp 37229 89
all 37230
imp 37231 89
s 26250
= 184 37233
imp 37234 89
all 37235
imp 37236 89
imp 37237 2919
all 37238
all 37239
s 37205
* 37241 5
s 37242
= 35065 37243
imp 37244 89
all 37245
imp 37246 89
* 1 37243
+ 37248 20609
= 17 37249
imp 37250 89
all 37251
imp 37252 89
imp 37253 89
imp 37247 37254
imp 37255 89
imp 37256 89
imp 37240 37257
imp 37258 89
imp 37259 89
imp 262 37260
imp 37261 89
imp 37262 89
all 37263
imp 37264 89
imp 37265 89
all 37266
imp 37267 89
imp 37232 37268
imp 880 2315
all 37270
all 37271
= 23079 889
imp 37273 89
all 37274
imp 37275 89
+ 894 20588
= 17 37277
imp 37278 89
all 37279
imp 37280 89
imp 37281 89
imp 37276 37282
imp 37283 89
imp 37284 89
imp 37272 37285
imp 37286 89
imp 37287 89
imp 262 37288
imp 37289 89
imp 37290 89
all 37291
imp 37292 89
imp 37293 89
all 37294
imp 37295 89
imp 27938 37296
all 37297
spec 917 282 4201
spec 37298 148 37299
spec 37269 341 37300
= 36635 37207
imp 37302 89
all 37303
imp 37304 89
+ 37212 8753
= 17 37306
imp 37307 89
all 37308
imp 37309 89
imp 37310 89
imp 37305 37311
imp 37312 89
imp 37313 89
imp 37204 37314
imp 37315 89
imp 37316 89
imp 262 37317
imp 37318 89
imp 37319 89
all 37320
imp 37321 89
imp 37322 89
all 37323
imp 37324 89
imp 34455 37325
spec 37326 1 4201
mp 1279 37327 4201
mp 37197 37301 37328
subst 37092 37093 37094 37161 37329
subst 37037 37038 163 37065 37330
intro 37331
mp 19327 4201 4201
intro 37333
intro 37334
mp 19329 4201 37335
intro 37336
dne 37337
mp 19327 37332 37338
intro 37339
mp 1279 4201 4201
intro 37341
intro 37342
mp 19329 4201 37343
intro 37344
dne 37345
mp 1279 37340 37346
intro 37347
mp 19330 37348 4201
mp 37001 4201 37349
intro 37350
gen 37351
mp 19332 36964 37352
intro 37353
dne 37354
intro 37355
gen 37356
intro 37357
gen 37358
mp 36824 36918 37359
intro 37360
gen 37361
gen 37362
gen 37363
mp 1176 36783 37364
intro 37365
imp 19285 3045
imp 37367 89
imp 37368 89
imp 262 37369
imp 37370 89
imp 37371 89
all 37372
imp 37373 89
imp 37374 89
all 37375
imp 37376 89
imp 19296 119
imp 37377 37378
all 37379
all 37380
imp 1097 37381
all 37382
= 649 249
imp 37384 89
all 37385
imp 37386 89
+ 254 142
= 17 37388
imp 37389 89
all 37390
imp 37391 89
imp 37392 89
imp 37387 37393
imp 37394 89
imp 37395 89
imp 19237 37396
imp 37397 89
imp 37398 89
imp 262 37399
imp 37400 89
imp 37401 89
all 37402
imp 37403 89
imp 37404 89
all 37405
imp 37406 89
imp 19248 119
imp 37407 37408
all 37409
all 37410
ind 1097
imp 34791 980
spec 982 17 4201
spec 37413 1 37414
mp 19248 37415 4201
subst 1653 1 51 37416 6211
spec 37413 5 37414
mp 37407 37418 4201
subst 2084 51 1 37417 37419
intro 37420
intro 37421
gen 37422
gen 37423
mp 37411 37412 37424
= 17 10162
imp 37426 89
imp 19307 37427
imp 37428 89
imp 37429 89
all 37430
imp 2729 1115
all 37432
all 37433
imp 37434 19558
imp 37435 89
imp 37436 89
imp 262 37437
imp 37438 89
imp 37439 89
all 37440
imp 37441 89
imp 37442 89
all 37443
imp 37444 89
imp 1323 19328
imp 37446 89
imp 37447 89
all 37448
imp 37449 89
imp 37445 37450
imp 880 1265
all 37452
all 37453
imp 37454 996
imp 37455 89
imp 37456 89
imp 262 37457
imp 37458 89
imp 37459 89
all 37460
imp 37461 89
imp 37462 89
all 37463
imp 37464 89
imp 22484 36931
imp 37466 89
imp 37467 89
all 37468
imp 37469 89
imp 37465 37470
all 37471
spec 1068 127 4201
spec 37472 17 37473
spec 37451 5 37474
mp 37377 37475 4201
= 17 8532
imp 37477 89
imp 1323 37478
imp 37479 89
imp 37480 89
all 37481
imp 37434 2949
imp 37483 89
imp 37484 89
imp 262 37485
imp 37486 89
imp 37487 89
all 37488
imp 37489 89
imp 37490 89
all 37491
imp 37492 89
imp 13968 1265
all 37494
all 37495
imp 37496 16815
imp 37497 89
imp 37498 89
imp 262 37499
imp 37500 89
imp 37501 89
all 37502
imp 37503 89
imp 37504 89
all 37505
imp 37506 89
imp 27906 36931
imp 37508 89
imp 37509 89
all 37510
imp 37511 89
imp 37507 37512
spec 36960 127 36961
spec 37513 5 37514
mp 37493 37515 4201
= 8633 1
mp 37477 4201 4201
intro 37518
intro 37519
mp 37479 4201 37520
intro 37521
dne 37522
subst 1520 17 8532 37523 18455
= 8633 8573
imp 1295 14200
imp 37526 89
imp 37527 89
imp 262 37528
imp 37529 89
imp 37530 89
all 37531
imp 37532 89
imp 37533 89
all 37534
imp 37535 89
imp 27895 18928
imp 37537 89
imp 37538 89
imp 262 37539
imp 37540 89
imp 37541 89
all 37542
imp 37543 89
imp 37544 89
all 37545
imp 37546 89
imp 27906 2084
imp 37547 37548
imp 34473 36584
imp 37550 89
imp 37551 89
imp 262 37552
imp 37553 89
imp 37554 89
all 37555
imp 37556 89
imp 37557 89
all 37558
imp 37559 89
imp 34484 119
imp 37560 37561
all 37562
spec 37563 5 4201
spec 37549 1 37564
= 127 283
imp 37566 89
imp 37536 37567
mp 37536 4201 4201
intro 37569
intro 37570
mp 37568 4201 37571
intro 37572
dne 37573
mp 37536 37565 37574
mp 1323 4201 4201
intro 37576
intro 37577
mp 37479 4201 37578
intro 37579
dne 37580
mp 1323 37575 37581
refl 283
law 37583
subst 37525 5 1 37582 37584
subst 37517 8532 17 37524 37585
mp 37566 4201 4201
intro 37587
intro 37588
mp 37568 4201 37589
intro 37590
dne 37591
subst 12322 283 17 37586 37592
mp 12294 4201 37593
intro 37594
gen 37595
mp 37482 37516 37596
intro 37597
dne 37598
mp 37 4201 37599
intro 37600
gen 37601
mp 37431 37476 37602
intro 37603
dne 37604
intro 37605
intro 37606
gen 37607
gen 37608
intro 37609
gen 37610
mp 37383 37425 37611
gen 37612
mp 1099 37366 37613
intro 37614
imp 37431 89
= 127 8532
imp 37617 89
imp 1323 37618
imp 37619 89
imp 37620 89
all 37621
imp 37622 89
s 2964
= 7 37624
imp 37625 89
all 37626
imp 37627 89
* 1 37624
+ 37629 5
= 127 37630
imp 37631 89
all 37632
imp 37633 89
imp 37634 89
imp 37628 37635
imp 37636 89
imp 37637 89
all 37638
= 282 274
imp 37640 89
all 37641
imp 37642 89
imp 37643 89
imp 272 37644
imp 37645 89
imp 37646 89
all 37647
imp 37648 89
all 37649
spec 423 5 4201
spec 37650 1 37651
spec 421 127 37652
= 142 8573
imp 37654 89
imp 27906 37655
imp 37656 89
imp 37657 89
all 37658
imp 37659 89
spec 37658 1 4201
= 142 255
imp 37662 89
all 37663
imp 37664 89
imp 37665 89
imp 253 37666
imp 37667 89
= 599 274
imp 37669 89
all 37670
imp 37671 89
imp 37672 89
imp 272 37673
imp 37674 89
= 599 1107
imp 37676 89
all 37677
imp 37678 89
imp 37679 89
imp 1106 37680
imp 37681 89
imp 37675 37682
imp 1180 37683
all 37684
all 37685
= 184 1185
imp 37687 89
all 37688
imp 37689 89
+ 1190 17
= 142 37691
imp 37692 89
all 37693
imp 37694 89
imp 37695 89
imp 37690 37696
imp 37697 89
imp 37698 89
imp 37686 37699
imp 37700 89
imp 37701 89
imp 37668 37702
imp 37703 89
imp 37704 89
all 37705
imp 37706 89
spec 1321 17 4201
= 247 33891
imp 37709 89
all 37710
imp 37711 89
* 1 33891
+ 37713 51
= 127 37714
imp 37715 89
all 37716
imp 37717 89
imp 37718 89
imp 37712 37719
imp 37720 89
* 286 142
s 37722
= 1014 37723
imp 37724 89
all 37725
imp 37726 89
* 1 37723
+ 37728 1012
= 282 37729
imp 37730 89
all 37731
imp 37732 89
imp 37733 89
imp 37727 37734
imp 37735 89
imp 834 37736
imp 1011 37737
all 37738
all 37739
imp 37740 37638
imp 37741 89
imp 37742 89
imp 37721 37743
imp 37744 89
spec 37705 5 4201
mp 37721 4201 4201
= 752 2725
imp 37748 89
all 37749
imp 37750 89
= 7 471
imp 37752 89
all 37753
imp 37754 89
* 1 471
+ 37756 5
= 599 37757
imp 37758 89
all 37759
imp 37760 89
imp 37761 89
imp 37755 37762
imp 37763 89
* 1628 282
s 37765
= 1102 37766
imp 37767 89
all 37768
imp 37769 89
* 1 37766
+ 37771 1100
= 599 37772
imp 37773 89
all 37774
imp 37775 89
imp 37776 89
imp 37770 37777
imp 37778 89
imp 37764 37779
imp 37751 37780
* 286 599
s 37782
= 1252 37783
imp 37784 89
all 37785
imp 37786 89
* 1 37783
+ 37788 1250
= 606 37789
imp 37790 89
all 37791
imp 37792 89
imp 37793 89
imp 37787 37794
imp 37795 89
imp 615 37796
imp 13968 37797
all 37798
spec 37799 5 4201
spec 37781 1 37800
= 2292 1296
imp 37802 89
all 37803
imp 37804 89
= 16336 5
imp 37806 89
all 37807
imp 37808 89
imp 37809 11431
imp 12352 37810
spec 13019 599 13020
spec 37811 876 37812
mp 1011 37813 4201
spec 117 599 4201
mp 37805 37814 37815
mp 3025 37801 37816
mp 834 37817 4201
intro 37818
intro 37819
gen 37820
gen 37821
mp 37740 4201 37822
mp 37637 37823 4201
intro 37824
mp 37742 37747 37825
intro 37826
mp 37745 37746 37827
intro 37828
mp 37707 37708 37829
intro 37830
mp 1323 4201 37831
s 19570
= 939 37833
imp 37834 89
all 37835
imp 37836 89
* 1 37833
+ 37838 937
= 127 37839
imp 37840 89
all 37841
imp 37842 89
imp 37843 89
imp 37837 37844
imp 37845 89
= 649 37833
imp 37847 89
all 37848
imp 37849 89
+ 37838 142
= 127 37851
imp 37852 89
all 37853
imp 37854 89
imp 37855 89
imp 37850 37856
imp 37857 89
s 20053
= 2523 37859
imp 37860 89
all 37861
imp 37862 89
* 1 37859
+ 37864 282
= 142 37865
imp 37866 89
all 37867
imp 37868 89
imp 37869 89
imp 37863 37870
imp 37871 89
= 7 37859
imp 37873 89
all 37874
imp 37875 89
+ 37864 5
= 142 37877
imp 37878 89
all 37879
imp 37880 89
imp 37881 89
imp 37876 37882
imp 37883 89
imp 37884 12322
imp 37872 37885
s 20165
= 184 37887
imp 37888 89
all 37889
imp 37890 89
* 1 37887
+ 37892 17
= 282 37893
imp 37894 89
all 37895
imp 37896 89
imp 37897 89
imp 37891 37898
imp 37899 89
= 7 37887
imp 37901 89
all 37902
imp 37903 89
+ 37892 5
= 282 37905
imp 37906 89
all 37907
imp 37908 89
imp 37909 89
imp 37904 37910
imp 37911 89
imp 37912 119
imp 37900 37913
all 37914
= 184 471
imp 37916 89
all 37917
imp 37918 89
+ 37756 17
= 599 37920
imp 37921 89
all 37922
imp 37923 89
imp 37924 89
imp 37919 37925
imp 37926 89
imp 37764 119
imp 37927 37928
all 37929
all 37930
= 606 549
imp 37932 89
all 37933
imp 37934 89
imp 37935 89
imp 547 37936
imp 37937 89
= 606 704
imp 37939 89
all 37940
imp 37941 89
imp 37942 89
imp 703 37943
imp 37944 89
imp 37945 119
imp 37938 37946
all 37947
all 37948
all 37949
spec 717 17 4201
spec 37950 5 37951
spec 37931 648 37952
spec 37915 127 37953
spec 37886 8532 37954
mp 37858 37955 4201
= 2523 650
imp 37957 89
all 37958
imp 37959 89
= 3357 876
imp 37961 89
all 37962
imp 37963 89
s 18874
= 7 37965
imp 37966 89
all 37967
imp 37968 89
* 1 37965
+ 37970 5
= 142 37971
imp 37972 89
all 37973
imp 37974 89
imp 37975 89
imp 37969 37976
imp 37977 89
= 847 37859
imp 37979 89
all 37980
imp 37981 89
+ 37864 845
= 142 37983
imp 37984 89
all 37985
imp 37986 89
imp 37987 89
imp 37982 37988
imp 37989 89
imp 37978 37990
imp 37964 37991
imp 3025 37737
all 37993
spec 37994 142 4201
spec 37992 1 37995
spec 107 648 4201
mp 37960 37996 37997
mp 37637 37998 4201
mp 37846 37956 37999
mp 37617 37832 38000
intro 38001
mp 37620 37661 38002
intro 38003
mp 37660 4201 38004
intro 38005
gen 38006
mp 37639 37653 38007
intro 38008
dne 38009
intro 38010
mp 995 4201 4201
intro 38012
intro 38013
mp 997 4201 38014
intro 38015
dne 38016
mp 995 38011 38017
intro 38018
mp 883 4201 4201
intro 38020
intro 38021
mp 997 4201 38022
intro 38023
dne 38024
mp 883 38019 38025
intro 38026
mp 998 4201 4201
intro 38028
intro 38029
mp 1000 4201 38030
intro 38031
dne 38032
mp 998 38027 38033
intro 38034
mp 262 4201 4201
intro 38036
intro 38037
mp 1000 4201 38038
intro 38039
dne 38040
mp 262 38035 38041
intro 38042
mp 1001 38043 4201
mp 37623 4201 38044
intro 38045
gen 38046
mp 1003 4201 38047
intro 38048
dne 38049
mp 37616 4201 38050
intro 38051
gen 38052
mp 1006 4201 38053
intro 38054
dne 38055
intro 38056
gen 38057
gen 38058
gen 38059
mp 1069 37615 38060
intro 38061
= 649 33891
imp 38063 89
all 38064
imp 38065 89
+ 37713 142
= 127 38067
imp 38068 89
all 38069
imp 38070 89
imp 38071 89
imp 38066 38072
imp 38073 89
= 7 33891
imp 38075 89
all 38076
imp 38077 89
+ 37713 5
= 127 38079
imp 38080 89
all 38081
imp 38082 89
imp 38083 89
imp 38078 38084
imp 38085 89
imp 38086 13331
imp 38074 38087
= 184 33928
imp 38089 89
all 38090
imp 38091 89
* 1 33928
+ 38093 17
= 142 38094
imp 38095 89
all 38096
imp 38097 89
imp 38098 89
imp 38092 38099
imp 38100 89
= 7 33928
imp 38102 89
all 38103
imp 38104 89
+ 38093 5
= 142 38106
imp 38107 89
all 38108
imp 38109 89
imp 38110 89
imp 38105 38111
imp 38112 89
imp 38113 119
imp 38101 38114
all 38115
= 599 549
imp 38117 89
all 38118
imp 38119 89
imp 38120 89
imp 547 38121
imp 38122 89
= 599 704
imp 38124 89
all 38125
imp 38126 89
imp 38127 89
imp 703 38128
imp 38129 89
imp 38130 119
imp 38123 38131
all 38132
all 38133
all 38134
spec 717 5 4201
spec 38135 1 38136
spec 715 0 38137
spec 38116 17 38138
spec 38088 51 38139
mp 967 38140 4201
mp 262 38141 4201
intro 38142
mp 967 4201 4201
intro 38144
intro 38145
mp 969 4201 38146
intro 38147
dne 38148
mp 967 38143 38149
intro 38150
mp 955 4201 4201
intro 38152
intro 38153
mp 969 4201 38154
intro 38155
dne 38156
mp 955 38151 38157
intro 38158
mp 970 4201 4201
intro 38160
intro 38161
mp 972 4201 38162
intro 38163
dne 38164
mp 970 38159 38165
intro 38166
mp 972 4201 38038
intro 38168
dne 38169
mp 262 38167 38170
intro 38171
mp 973 38172 4201
mp 19254 4201 38173
intro 38174
gen 38175
mp 975 4201 38176
intro 38177
dne 38178
mp 1647 4201 38179
intro 38180
gen 38181
mp 978 4201 38182
intro 38183
dne 38184
intro 38185
gen 38186
gen 38187
mp 983 38062 38188
intro 38189
= 9991 17
spec 32258 59 4201
= 9890 1
* 9749 5
= 38194 1
= 38194 64
refl 9990
law 38197
subst 38196 1974 127 4201 38198
subst 38195 341 17 4201 38199
= 1 38194
= 29821 9892
all 9943
spec 86 142 4201
spec 38203 5 38204
spec 38202 1 38205
subst 38201 9990 9991 38206 38198
subst 38193 9990 17 38200 38207
mp 38191 38192 38208
intro 38209
mp 32260 4201 38210
intro 38211
gen 38212
mp 344 4201 38213
intro 38214
dne 38215
mp 32230 4201 38216
intro 38217
gen 38218
mp 344 4201 38219
intro 38220
dne 38221
intro 38222
intro 38223
gen 38224
gen 38225
gen 38226
mp 936 38190 38227
intro 38228
imp 1007 89
all 38230
imp 38231 89
imp 921 38232
all 38233
imp 979 89
all 38235
imp 38236 89
ind 921
spec 38235 51 4201
mp 317 38239 32873
intro 38240
mp 38237 38238 38241
imp 19296 89
all 38243
imp 38244 89
spec 38243 1379 4201
= 25566 3031
imp 38247 89
all 38248
imp 38249 89
+ 3036 10180
= 17 38251
imp 38252 89
all 38253
imp 38254 89
imp 38255 89
imp 38250 38256
imp 38257 89
imp 38258 89
imp 19285 38259
imp 38260 89
imp 38261 89
imp 262 38262
imp 38263 89
imp 38264 89
all 38265
imp 38266 89
imp 38267 89
all 38268
imp 38269 89
imp 1057 38270
spec 25619 5 25620
spec 38271 1 38272
mp 875 38273 4201
mp 914 38246 38274
intro 38275
mp 38245 4201 38276
intro 38277
gen 38278
mp 920 4201 38279
intro 38280
dne 38281
intro 38282
gen 38283
mp 38234 38242 38284
gen 38285
mp 923 38229 38286
intro 38287
s 9872
+ 38289 1
= 38290 3031
imp 38291 89
all 38292
imp 38293 89
+ 3036 9872
= 17 38295
imp 38296 89
all 38297
imp 38298 89
imp 38299 89
imp 38294 38300
imp 38301 89
imp 38302 89
imp 19285 38303
imp 38304 89
imp 38305 89
imp 262 38306
imp 38307 89
imp 38308 89
all 38309
imp 38310 89
imp 38311 89
all 38312
imp 38313 89
s 29780
+ 38315 1
= 38316 2735
imp 38317 89
all 38318
imp 38319 89
+ 2740 29780
= 17 38321
imp 38322 89
all 38323
imp 38324 89
imp 38325 89
imp 38320 38326
imp 38327 89
imp 38328 89
imp 37434 38329
imp 38330 89
imp 38331 89
imp 262 38332
imp 38333 89
imp 38334 89
all 38335
imp 38336 89
imp 38337 89
all 38338
imp 38339 89
= 7 468
imp 38341 89
all 38342
imp 38343 89
* 1 468
+ 38345 5
= 599 38346
imp 38347 89
all 38348
imp 38349 89
imp 38350 89
imp 38344 38351
imp 38352 89
imp 38353 281
imp 2729 38354
all 38355
all 38356
imp 38357 89
imp 38328 38358
imp 38359 89
imp 38360 89
all 38361
imp 38362 89
imp 38363 89
all 38364
imp 615 281
imp 13968 38366
all 38367
all 38368
imp 38369 89
imp 16814 38370
imp 38371 89
imp 38372 89
all 38373
imp 38374 89
imp 38375 89
all 38376
imp 38377 89
= 810 779
imp 38379 89
all 38380
imp 38381 89
imp 38382 89
imp 776 38383
imp 38384 89
imp 38385 281
imp 770 38386
all 38387
all 38388
imp 38389 89
imp 766 38390
imp 38391 89
imp 38392 89
all 38393
imp 38394 89
imp 38395 89
all 38396
imp 38397 89
all 38398
all 38399
spec 802 5 4201
spec 38400 1 38401
spec 800 386 38402
spec 38378 2192 38403
* 599 777
s 38405
+ 38406 1
= 38407 13974
imp 38408 89
all 38409
imp 38410 89
+ 13979 38405
= 17 38412
imp 38413 89
all 38414
imp 38415 89
imp 38416 89
imp 38411 38417
imp 38418 89
imp 38419 89
imp 37496 38420
imp 38421 89
imp 38422 89
imp 262 38423
imp 38424 89
imp 38425 89
all 38426
imp 38427 89
imp 38428 89
all 38429
imp 38430 89
imp 14003 2919
all 38432
all 38433
* 606 810
s 38435
+ 38436 1
= 38437 14009
imp 38438 89
all 38439
imp 38440 89
+ 14014 38435
= 17 38442
imp 38443 89
all 38444
imp 38445 89
imp 38446 89
imp 38441 38447
imp 38448 89
imp 38449 89
imp 38434 38450
imp 38451 89
imp 38452 89
imp 262 38453
imp 38454 89
imp 38455 89
all 38456
imp 38457 89
imp 38458 89
all 38459
imp 38460 89
= 127 255
imp 38462 89
all 38463
imp 38464 89
imp 38465 89
imp 253 38466
imp 38467 89
= 282 1257
imp 38469 89
all 38470
imp 38471 89
imp 38472 89
imp 1256 38473
imp 38474 89
imp 37646 38475
imp 13968 38476
all 38477
all 38478
= 127 38412
imp 38480 89
all 38481
imp 38482 89
imp 38483 89
imp 38411 38484
imp 38485 89
imp 38486 89
imp 38479 38487
imp 38488 89
imp 38489 89
imp 38468 38490
imp 38491 89
imp 38492 89
all 38493
imp 38494 89
spec 38459 5 4201
spec 38493 1 4201
= 247 33928
imp 38498 89
all 38499
imp 38500 89
+ 38093 51
= 142 38502
imp 38503 89
all 38504
imp 38505 89
imp 38506 89
imp 38501 38507
imp 38508 89
= 319 876
imp 38510 89
all 38511
imp 38512 89
= 319 1296
imp 38514 89
all 38515
imp 38516 89
* 51 142
s 38518
= 7 38519
imp 38520 89
all 38521
imp 38522 89
* 1 38519
+ 38524 5
= 282 38525
imp 38526 89
all 38527
imp 38528 89
imp 38529 89
imp 38523 38530
imp 38531 89
imp 38532 38086
imp 38517 38533
spec 38356 0 4201
spec 38534 51 38535
spec 323 282 4201
mp 38513 38536 38537
mp 38509 38538 4201
mp 262 4201 38539
= 5 606
imp 38541 89
* 286 282
s 38543
= 1102 38544
imp 38545 89
all 38546
imp 38547 89
* 1 38544
+ 38549 1100
= 599 38550
imp 38551 89
all 38552
imp 38553 89
imp 38554 89
imp 38548 38555
imp 38556 89
= 34032 2725
imp 38558 89
all 38559
imp 38560 89
= 1629 4339
imp 38562 89
all 38563
imp 38564 89
* 1628 599
s 38566
= 7 38567
imp 38568 89
all 38569
imp 38570 89
* 1 38567
+ 38572 5
= 606 38573
imp 38574 89
all 38575
imp 38576 89
imp 38577 89
imp 38571 38578
imp 38579 89
* 1628 142
s 38581
= 7 38582
imp 38583 89
all 38584
imp 38585 89
* 1 38582
+ 38587 5
= 282 38588
imp 38589 89
all 38590
imp 38591 89
imp 38592 89
imp 38586 38593
imp 38594 89
imp 38580 38595
imp 38565 38596
imp 786 38353
imp 14003 38598
all 38599
spec 38600 6 4201
spec 38597 20016 38601
= 1629 6
imp 38603 89
all 38604
imp 38605 89
imp 11431 38606
spec 190 6 4201
spec 38607 606 38608
mp 1180 38609 4201
mp 38561 38602 38610
* 386 599
s 38612
= 7 38613
imp 38614 89
all 38615
imp 38616 89
* 1 38613
+ 38618 5
= 606 38619
imp 38620 89
all 38621
imp 38622 89
imp 38623 89
imp 38617 38624
imp 38625 89
= 1252 38567
imp 38627 89
all 38628
imp 38629 89
+ 38572 1250
= 606 38631
imp 38632 89
all 38633
imp 38634 89
imp 38635 89
imp 38630 38636
imp 38637 89
imp 38626 38638
imp 12378 38639
* 286 606
s 38641
= 2906 38642
imp 38643 89
all 38644
imp 38645 89
* 1 38642
+ 38647 2904
= 777 38648
imp 38649 89
all 38650
imp 38651 89
imp 38652 89
imp 38646 38653
imp 38654 89
imp 786 38655
imp 3322 38656
all 38657
spec 38658 5 4201
spec 38640 1 38659
mp 1180 38660 4201
all 38600
imp 14136 820
all 38663
all 38664
= 752 4339
imp 38666 89
all 38667
imp 38668 89
imp 711 38626
imp 38669 38670
imp 38665 38671
* 183 810
s 38673
= 7 38674
imp 38675 89
all 38676
imp 38677 89
* 1 38674
+ 38679 5
= 1249 38680
imp 38681 89
all 38682
imp 38683 89
imp 38684 89
imp 38678 38685
imp 38686 89
imp 38687 786
imp 14298 38688
all 38689
all 38690
imp 38353 786
imp 14003 38692
imp 38691 38693
all 38694
* 183 1249
s 38696
= 7 38697
imp 38698 89
all 38699
imp 38700 89
* 1 38697
+ 38702 5
= 2811 38703
imp 38704 89
all 38705
imp 38706 89
imp 38707 89
imp 38701 38708
imp 38709 89
imp 38710 819
imp 598 38711
all 38712
all 38713
imp 615 819
imp 827 38715
imp 38714 38716
all 38717
all 38718
* 183 2811
s 38720
= 7 38721
imp 38722 89
all 38723
imp 38724 89
* 1 38721
+ 38726 5
= 2299 38727
imp 38728 89
all 38729
imp 38730 89
imp 38731 89
imp 38725 38732
imp 38733 89
= 1249 608
imp 38735 89
all 38736
imp 38737 89
imp 38738 89
imp 605 38739
imp 38740 89
imp 38734 38741
imp 598 38742
all 38743
all 38744
= 777 730
imp 38746 89
all 38747
imp 38748 89
imp 38749 89
imp 728 38750
imp 38751 89
imp 38752 38687
imp 827 38753
imp 38745 38754
all 38755
all 38756
all 38757
* 183 2299
s 38759
= 7 38760
imp 38761 89
all 38762
imp 38763 89
* 1 38760
+ 38765 5
= 2761 38766
imp 38767 89
all 38768
imp 38769 89
imp 38770 89
imp 38764 38771
imp 38772 89
imp 38773 615
imp 598 38774
all 38775
all 38776
imp 834 38710
imp 827 38778
imp 38777 38779
all 38780
all 38781
all 38782
all 38783
= 3149 812
imp 38785 89
all 38786
imp 38787 89
imp 38788 89
imp 809 38789
imp 38790 89
imp 38791 615
imp 598 38792
all 38793
all 38794
= 2299 608
imp 38796 89
all 38797
imp 38798 89
imp 38799 89
imp 605 38800
imp 38801 89
imp 834 38802
imp 827 38803
imp 38795 38804
all 38805
all 38806
all 38807
all 38808
all 38809
spec 843 282 4201
spec 38810 142 38811
spec 38784 127 38812
spec 38758 17 38813
spec 38719 1296 38814
spec 38695 5 38815
spec 38672 1 38816
mp 38662 38817 4201
mp 2729 38818 4201
mp 281 38819 4201
mp 38353 38661 38820
mp 38557 38611 38821
intro 38822
= 25 777
imp 38824 89
all 38825
imp 38826 89
imp 2085 11431
imp 136 38828
spec 225 5 4201
spec 38829 606 38830
spec 35345 606 35346
mp 2729 38832 4201
mp 38827 38831 38833
mp 38542 38834 4201
mp 1180 38823 38835
mp 1114 4201 38836
intro 38837
s 20681
+ 38839 1
* 34098 142
s 38841
= 38840 38842
imp 38843 89
all 38844
imp 38845 89
* 1 38842
+ 38847 20681
= 282 38848
imp 38849 89
all 38850
imp 38851 89
imp 38852 89
imp 38846 38853
imp 38854 89
subst 1767 5 606 4201 11167
* 14140 142
s 38857
= 1252 38858
imp 38859 89
all 38860
imp 38861 89
* 1 38858
+ 38863 1250
= 282 38864
imp 38865 89
all 38866
imp 38867 89
imp 38868 89
imp 38862 38869
imp 38870 89
* 2725 127
s 38872
= 7 38873
imp 38874 89
all 38875
imp 38876 89
* 1 38873
+ 38878 5
= 142 38879
imp 38880 89
all 38881
imp 38882 89
imp 38883 89
imp 38877 38884
imp 38885 89
= 3326 38873
imp 38887 89
all 38888
imp 38889 89
+ 38878 606
= 142 38891
imp 38892 89
all 38893
imp 38894 89
imp 38895 89
imp 38890 38896
imp 38897 89
* 4339 142
s 38899
= 4338 38900
imp 38901 89
all 38902
imp 38903 89
* 1 38900
+ 38905 777
= 282 38906
imp 38907 89
all 38908
imp 38909 89
imp 38910 89
imp 38904 38911
imp 38912 89
= 7 38900
imp 38914 89
all 38915
imp 38916 89
+ 38905 5
= 282 38918
imp 38919 89
all 38920
imp 38921 89
imp 38922 89
imp 38917 38923
imp 38924 89
imp 38925 30943
imp 38913 38926
* 4506 282
s 38928
= 184 38929
imp 38930 89
all 38931
imp 38932 89
* 1 38929
+ 38934 17
= 599 38935
imp 38936 89
all 38937
imp 38938 89
imp 38939 89
imp 38933 38940
imp 38941 89
= 7 38929
imp 38943 89
all 38944
imp 38945 89
+ 38934 5
= 599 38947
imp 38948 89
all 38949
imp 38950 89
imp 38951 89
imp 38946 38952
imp 38953 89
imp 38954 119
imp 38942 38955
all 38956
= 184 38613
imp 38958 89
all 38959
imp 38960 89
+ 38618 17
= 606 38962
imp 38963 89
all 38964
imp 38965 89
imp 38966 89
imp 38961 38967
imp 38968 89
imp 38626 119
imp 38969 38970
all 38971
all 38972
= 777 549
imp 38974 89
all 38975
imp 38976 89
imp 38977 89
imp 547 38978
imp 38979 89
= 777 704
imp 38981 89
all 38982
imp 38983 89
imp 38984 89
imp 703 38985
imp 38986 89
imp 38987 119
imp 38980 38988
all 38989
all 38990
all 38991
spec 717 127 4201
spec 38992 17 38993
spec 38973 606 38994
spec 38957 599 38995
spec 38927 1 38996
* 2725 282
s 38998
= 3326 38999
imp 39000 89
all 39001
imp 39002 89
* 1 38999
+ 39004 606
= 599 39005
imp 39006 89
all 39007
imp 39008 89
imp 39009 89
imp 39003 39010
imp 39011 89
= 4338 2725
imp 39013 89
all 39014
imp 39015 89
= 4505 4339
imp 39017 89
all 39018
imp 39019 89
* 4339 599
s 39021
= 7 39022
imp 39023 89
all 39024
imp 39025 89
* 1 39022
+ 39027 5
= 606 39028
imp 39029 89
all 39030
imp 39031 89
imp 39032 89
imp 39026 39033
imp 39034 89
imp 39035 38925
imp 39020 39036
spec 38600 606 4201
spec 39037 599 39038
spec 107 1296 4201
mp 39016 39039 39040
mp 39012 39041 4201
mp 38898 38997 39042
= 184 512
imp 39044 89
all 39045
imp 39046 89
* 1 512
+ 39048 17
= 282 39049
imp 39050 89
all 39051
imp 39052 89
imp 39053 89
imp 39047 39054
imp 39055 89
subst 39056 5 606 4201 4201
mp 38886 39043 39057
subst 38871 599 1 39058 4201
subst 38855 606 5 38856 39059
mp 1114 4201 39060
intro 39061
mp 38542 38838 39062
intro 39063
dne 39064
intro 39065
intro 39066
gen 39067
gen 39068
mp 37434 4201 39069
mp 38328 39070 4201
intro 39071
mp 38331 38540 39072
intro 39073
mp 38334 38497 39074
intro 39075
mp 38495 38496 39076
intro 39077
intro 39078
mp 38357 4201 4201
intro 39080
intro 39081
mp 38359 4201 39082
intro 39083
dne 39084
mp 38357 39079 39085
intro 39086
mp 38328 4201 4201
intro 39088
intro 39089
mp 38359 4201 39090
intro 39091
dne 39092
mp 38328 39087 39093
intro 39094
mp 38360 39095 4201
mp 38461 4201 39096
intro 39097
gen 39098
mp 38362 4201 39099
intro 39100
dne 39101
mp 38431 4201 39102
intro 39103
gen 39104
mp 38365 38404 39105
intro 39106
dne 39107
intro 39108
mp 766 4201 4201
intro 39110
intro 39111
mp 865 4201 39112
intro 39113
dne 39114
mp 766 39109 39115
intro 39116
mp 863 4201 4201
intro 39118
intro 39119
mp 865 4201 39120
intro 39121
dne 39122
mp 863 39117 39123
intro 39124
mp 866 4201 4201
intro 39126
intro 39127
mp 868 4201 39128
intro 39129
dne 39130
mp 866 39125 39131
intro 39132
mp 868 4201 38038
intro 39134
dne 39135
mp 262 39133 39136
intro 39137
mp 869 39138 4201
mp 38340 4201 39139
intro 39140
gen 39141
mp 871 4201 39142
intro 39143
dne 39144
mp 38314 4201 39145
intro 39146
gen 39147
mp 874 4201 39148
intro 39149
dne 39150
intro 39151
gen 39152
gen 39153
gen 39154
mp 918 38288 39155
intro 39156
* 386 606
s 39158
= 7 39159
imp 39160 89
all 39161
imp 39162 89
* 1 39159
+ 39164 5
= 777 39165
imp 39166 89
all 39167
imp 39168 89
imp 39169 89
imp 39163 39170
imp 39171 89
imp 39172 89
all 39173
imp 819 89
all 39175
imp 39176 89
= 1249 274
imp 39178 89
all 39179
imp 39180 89
imp 39181 89
imp 272 39182
imp 39183 89
imp 39184 89
all 39185
imp 39186 89
all 39187
spec 423 599 4201
spec 39188 282 39189
spec 39177 5 39190
= 184 39159
imp 39192 89
all 39193
imp 39194 89
+ 39164 17
= 777 39196
imp 39197 89
all 39198
imp 39199 89
imp 39200 89
imp 39195 39201
imp 39202 89
* 648 777
s 39204
= 7 39205
imp 39206 89
all 39207
imp 39208 89
* 1 39205
+ 39210 5
= 810 39211
imp 39212 89
all 39213
imp 39214 89
imp 39215 89
imp 39209 39216
imp 39217 89
* 648 599
s 39219
= 184 39220
imp 39221 89
all 39222
imp 39223 89
* 1 39220
+ 39225 17
= 606 39226
imp 39227 89
all 39228
imp 39229 89
imp 39230 89
imp 39224 39231
imp 39232 89
= 7 39220
imp 39234 89
all 39235
imp 39236 89
+ 39225 5
= 606 39238
imp 39239 89
all 39240
imp 39241 89
imp 39242 89
imp 39237 39243
imp 39244 89
imp 39245 119
imp 39233 39246
* 650 606
s 39248
= 184 39249
imp 39250 89
all 39251
imp 39252 89
* 1 39249
+ 39254 17
= 777 39255
imp 39256 89
all 39257
imp 39258 89
imp 39259 89
imp 39253 39260
imp 39261 89
= 7 39249
imp 39263 89
all 39264
imp 39265 89
+ 39254 5
= 777 39267
imp 39268 89
all 39269
imp 39270 89
imp 39271 89
imp 39266 39272
imp 39273 89
imp 39274 119
imp 39262 39275
all 39276
* 386 777
s 39278
= 184 39279
imp 39280 89
all 39281
imp 39282 89
* 1 39279
+ 39284 17
= 810 39285
imp 39286 89
all 39287
imp 39288 89
imp 39289 89
imp 39283 39290
imp 39291 89
= 7 39279
imp 39293 89
all 39294
imp 39295 89
+ 39284 5
= 810 39297
imp 39298 89
all 39299
imp 39300 89
imp 39301 89
imp 39296 39302
imp 39303 89
imp 39304 119
imp 39292 39305
all 39306
all 39307
= 1249 549
imp 39309 89
all 39310
imp 39311 89
imp 39312 89
imp 547 39313
imp 39314 89
= 1249 704
imp 39316 89
all 39317
imp 39318 89
imp 39319 89
imp 703 39320
imp 39321 89
imp 39322 119
imp 39315 39323
all 39324
all 39325
all 39326
spec 717 282 4201
spec 39327 142 39328
spec 39308 17 39329
spec 39277 1 39330
spec 39247 5 39331
imp 39218 39245
imp 12302 39333
imp 770 38688
all 39335
spec 39336 17 4201
spec 39334 1 39337
mp 11987 39338 4201
mp 39172 39339 4201
mp 37764 39332 39340
mp 37927 39341 4201
subst 39218 1 5 39342 4201
mp 39203 4201 39343
intro 39344
gen 39345
mp 39174 39191 39346
intro 39347
dne 39348
intro 39349
intro 39350
intro 39351
gen 39352
gen 39353
gen 39354
gen 39355
gen 39356
gen 39357
gen 39358
mp 844 39157 39359
intro 39360
imp 451 371
imp 332 39362
all 39363
= 13230 5
imp 39365 89
all 39366
imp 39367 89
imp 39368 89
imp 39364 39369
imp 39370 89
imp 39371 89
imp 332 39372
imp 39373 89
imp 39374 89
all 39375
+ 599 127
+ 39377 1
= 39378 5
imp 39379 89
all 39380
imp 39381 89
imp 39382 89
imp 374 39383
imp 39384 89
imp 39385 89
imp 332 39386
imp 39387 89
imp 39388 89
all 39389
imp 39390 89
spec 384 128 4201
spec 39391 5 39392
imp 819 281
imp 1011 39394
all 39395
all 39396
imp 39397 89
imp 1081 39398
imp 39399 89
imp 39400 89
all 39401
imp 39402 89
imp 39403 89
all 39404
imp 39405 89
imp 786 737
imp 770 39407
all 39408
all 39409
imp 39410 89
all 39411
= 8 282
imp 39413 89
all 39414
imp 39415 89
imp 39416 371
imp 332 39417
all 39418
imp 819 737
imp 1011 39420
all 39421
all 39422
imp 39423 89
all 39424
imp 39425 89
imp 30815 39426
imp 39419 39427
imp 332 39428
imp 38687 737
imp 598 39430
all 39431
all 39432
imp 39433 89
all 39434
imp 39435 89
imp 36189 39436
imp 374 39437
imp 332 39438
all 39439
= 2811 608
imp 39441 89
all 39442
imp 39443 89
imp 39444 89
imp 605 39445
imp 39446 89
imp 39447 737
imp 598 39448
all 39449
all 39450
imp 39451 89
all 39452
imp 39453 89
imp 37809 39454
imp 374 39455
imp 332 39456
all 39457
all 39458
spec 750 142 4201
spec 39459 127 39460
spec 39440 17 39461
spec 39429 1 39462
mp 332 39463 4201
mp 39364 39464 4201
= 1344 8256
imp 39466 89
all 39467
imp 39468 89
= 13238 39377
imp 39470 89
all 39471
imp 39472 89
imp 39382 30815
imp 39473 39474
imp 123 36189
imp 34522 39476
all 39477
spec 140 142 4201
spec 39478 8562 39479
spec 39475 1 39480
= 8562 8562
spec 39467 5 4201
refl 8562
law 39484
mp 39482 39483 39485
intro 39486
mp 39469 39481 39487
mp 39368 39488 4201
mp 13219 39465 39489
imp 38687 281
imp 1180 39491
all 39492
all 39493
imp 39494 89
imp 2535 39495
imp 39496 89
imp 39497 89
all 39498
imp 39499 89
imp 39500 89
all 39501
imp 39502 89
s 35367
= 649 39504
imp 39505 89
all 39506
imp 39507 89
* 1 39504
+ 39509 142
= 5 39510
imp 39511 89
all 39512
imp 39513 89
imp 39514 89
imp 39508 39515
imp 39516 89
= 142 38346
imp 39518 89
all 39519
imp 39520 89
imp 39521 89
imp 38344 39522
imp 39523 89
= 127 38346
imp 39525 89
all 39526
imp 39527 89
imp 39528 89
imp 38344 39529
imp 39530 89
imp 39524 39531
imp 1011 39532
all 39533
all 39534
imp 39535 89
imp 39517 39536
imp 39537 89
imp 39538 89
all 39539
imp 39416 503
imp 332 39541
all 39542
imp 30819 584
imp 332 39544
all 39545
* 876 142
s 39547
= 184 39548
imp 39549 89
all 39550
imp 39551 89
* 1 39548
+ 39553 17
= 5 39554
imp 39555 89
all 39556
imp 39557 89
imp 39558 89
imp 39552 39559
imp 39560 89
= 282 608
imp 39562 89
all 39563
imp 39564 89
imp 39565 89
imp 605 39566
imp 39567 89
imp 39568 622
imp 1180 39569
all 39570
all 39571
imp 39572 89
imp 39561 39573
imp 39574 89
imp 39575 89
all 39576
imp 39577 89
imp 367 39578
imp 39546 39579
imp 580 39580
imp 367 455
imp 332 39582
all 39583
= 5 37920
imp 39585 89
all 39586
imp 39587 89
imp 39588 89
imp 37919 39589
imp 39590 89
= 599 779
imp 39592 89
all 39593
imp 39594 89
imp 39595 89
imp 776 39596
imp 39597 89
= 127 779
imp 39599 89
all 39600
imp 39601 89
imp 39602 89
imp 776 39603
imp 39604 89
imp 39598 39605
imp 598 39606
all 39607
all 39608
imp 39609 89
imp 39591 39610
imp 39611 89
imp 39612 89
all 39613
imp 39614 89
imp 451 39615
imp 39584 39616
imp 447 39617
all 39618
spec 638 1 4201
spec 637 5 39620
spec 39619 127 39621
spec 39581 17 39622
mp 328 39623 4201
mp 39543 39624 4201
= 39378 17
imp 39626 89
all 39627
imp 39628 89
= 128 39377
imp 39630 89
all 39631
imp 39632 89
= 143 15520
imp 39634 89
all 39635
imp 39636 89
+ 15520 1
= 39638 5
imp 39639 89
all 39640
imp 39641 89
imp 39642 722
imp 39637 39643
spec 33716 8256 33717
spec 39644 5 39645
= 13122 8256
spec 39631 282 4201
spec 5163 282 5164
mp 39647 39648 39649
intro 39650
mp 39633 39646 39651
mp 39629 39652 4201
mp 132 39625 39653
imp 38710 281
imp 1292 39655
all 39656
all 39657
imp 39658 89
imp 3885 39659
imp 39660 89
imp 39661 89
all 39662
imp 39663 89
imp 39664 89
all 39665
imp 39666 89
spec 39665 1 4201
imp 819 39531
imp 1011 39669
all 39670
all 39671
imp 39672 89
imp 39517 39673
imp 39674 89
spec 39498 17 4201
mp 39517 4201 4201
= 282 38619
imp 39678 89
all 39679
imp 39680 89
imp 39681 89
imp 38617 39682
imp 39683 89
= 142 38619
imp 39685 89
all 39686
imp 39687 89
imp 39688 89
imp 38617 39689
imp 39690 89
imp 39684 39691
imp 12352 39692
= 282 779
imp 39694 89
all 39695
imp 39696 89
imp 39697 89
imp 776 39698
imp 39699 89
imp 39598 39700
imp 1292 39701
all 39702
spec 39703 5 4201
spec 39693 1 39704
mp 1011 39705 4201
* 386 810
s 39707
= 7 39708
imp 39709 89
all 39710
imp 39711 89
* 1 39708
+ 39713 5
= 1249 39714
imp 39715 89
all 39716
imp 39717 89
imp 39718 89
imp 39712 39719
imp 39720 89
imp 39721 39684
imp 12352 39722
imp 38710 39598
imp 1292 39724
all 39725
spec 39726 5 4201
spec 39723 1 39727
mp 1011 39728 4201
mp 819 39729 4201
mp 39524 39706 39730
intro 39731
intro 39732
gen 39733
gen 39734
mp 39672 39677 39735
intro 39736
mp 39675 39676 39737
intro 39738
mp 39500 39668 39739
intro 39740
intro 39741
mp 39535 4201 4201
intro 39743
intro 39744
mp 39537 4201 39745
intro 39746
dne 39747
mp 39535 39742 39748
intro 39749
intro 39677
intro 39751
mp 39537 4201 39752
intro 39753
dne 39754
mp 39517 39750 39755
intro 39756
mp 39538 39757 4201
mp 39667 4201 39758
intro 39759
gen 39760
mp 39540 39654 39761
intro 39762
dne 39763
mp 39503 4201 39764
intro 39765
gen 39766
mp 39412 39490 39767
intro 39768
dne 39769
intro 39770
mp 39368 4201 4201
intro 39772
intro 39773
mp 39370 4201 39774
intro 39775
dne 39776
mp 39368 39771 39777
intro 39778
mp 39364 4201 4201
intro 39780
intro 39781
mp 39370 4201 39782
intro 39783
dne 39784
mp 39364 39779 39785
intro 39786
mp 39371 4201 4201
intro 39788
intro 39789
mp 39373 4201 39790
intro 39791
dne 39792
mp 39371 39787 39793
intro 39794
mp 332 4201 4201
intro 39796
intro 39797
mp 39373 4201 39798
intro 39799
dne 39800
mp 332 39795 39801
intro 39802
mp 39374 39803 4201
mp 39406 4201 39804
intro 39805
gen 39806
mp 39376 39393 39807
intro 39808
dne 39809
gen 39810
gen 39811
gen 39812
gen 39813
mp 803 39361 39814
intro 39815
imp 786 39531
imp 2126 39817
all 39818
all 39819
imp 39820 89
all 39821
imp 39822 89
imp 367 39823
all 39824
spec 39824 5 4201
mp 30019 39826 30041
intro 39827
= 184 648
imp 39829 89
all 39830
imp 39831 89
imp 39832 39817
all 39833
all 39834
imp 39835 89
all 39836
imp 39837 89
imp 510 39838
imp 39824 39839
all 39840
imp 266 738
all 39842
all 39843
imp 39844 89
all 39845
imp 39846 89
imp 27089 39847
ind 39824
= 0 274
imp 39850 89
all 39851
imp 39852 89
imp 39853 89
imp 272 39854
imp 39855 89
imp 38353 39856
imp 266 39857
all 39858
all 39859
spec 39845 0 4201
= 752 0
imp 39862 89
all 39863
imp 39864 89
imp 112 11431
imp 39865 39866
spec 13019 0 13020
spec 39867 5 39868
mp 266 39869 4201
mp 27089 39870 27091
mp 13099 13100 39871
intro 39872
dne 39873
intro 39874
intro 39875
gen 39876
gen 39877
mp 39860 39861 39878
intro 39879
intro 39880
mp 39848 39849 39881
mp 367 4201 4201
imp 819 622
imp 10911 39884
all 39885
all 39886
imp 39887 89
all 39888
imp 39889 89
imp 38626 89
all 39891
imp 786 89
all 39893
imp 39894 89
= 810 274
imp 39896 89
all 39897
imp 39898 89
imp 39899 89
imp 272 39900
imp 39901 89
imp 39902 89
all 39903
imp 39904 89
all 39905
spec 423 282 4201
spec 39906 142 39907
spec 39895 5 39908
imp 38687 39605
imp 880 39910
all 39911
all 39912
imp 39913 89
all 39914
imp 39915 89
* 648 282
s 39917
= 184 39918
imp 39919 89
all 39920
imp 39921 89
* 1 39918
+ 39923 17
= 5 39924
imp 39925 89
all 39926
imp 39927 89
imp 39928 89
imp 39922 39929
imp 39930 89
imp 39700 39605
imp 770 39932
all 39933
all 39934
imp 39935 89
imp 39931 39936
imp 39937 89
imp 39938 89
all 39939
imp 39416 2177
imp 332 39941
all 39942
* 650 599
s 39944
= 184 39945
imp 39946 89
all 39947
imp 39948 89
* 1 39945
+ 39950 17
= 5 39951
imp 39952 89
all 39953
imp 39954 89
imp 39955 89
imp 39949 39956
imp 39957 89
= 599 812
imp 39959 89
all 39960
imp 39961 89
imp 39962 89
imp 809 39963
imp 39964 89
= 127 812
imp 39966 89
all 39967
imp 39968 89
imp 39969 89
imp 809 39970
imp 39971 89
imp 39965 39972
imp 1011 39973
all 39974
all 39975
imp 39976 89
imp 39958 39977
imp 39978 89
imp 39979 89
all 39980
imp 39981 89
imp 39416 39982
imp 39943 39983
imp 3654 39984
imp 367 13656
imp 332 39986
all 39987
= 5 39196
imp 39989 89
all 39990
imp 39991 89
imp 39992 89
imp 39195 39993
imp 39994 89
= 606 38680
imp 39996 89
all 39997
imp 39998 89
imp 39999 89
imp 38678 40000
imp 40001 89
= 127 38680
imp 40003 89
all 40004
imp 40005 89
imp 40006 89
imp 38678 40007
imp 40008 89
imp 40002 40009
imp 598 40010
all 40011
all 40012
imp 40013 89
imp 39995 40014
imp 40015 89
imp 40016 89
all 40017
imp 40018 89
imp 30819 40019
imp 39988 40020
imp 12063 40021
all 40022
= 777 608
imp 40024 89
all 40025
imp 40026 89
imp 40027 89
imp 605 40028
imp 40029 89
imp 40030 622
imp 598 40031
all 40032
all 40033
imp 40034 89
imp 594 40035
imp 40036 89
imp 40037 89
all 40038
imp 40039 89
imp 367 40040
imp 587 40041
imp 580 40042
all 40043
all 40044
spec 638 5 4201
spec 40045 127 40046
spec 40023 17 40047
spec 39985 1 40048
mp 447 40049 4201
= 8 606
imp 40051 89
all 40052
imp 40053 89
imp 40054 2177
imp 332 40055
spec 40056 1 4201
mp 332 40057 4201
= 143 599
imp 40059 89
all 40060
imp 40061 89
imp 13219 123
imp 30120 40063
spec 140 1 4201
spec 139 127 40065
spec 40064 282 40066
mp 451 40067 4201
mp 40062 40068 4201
mp 30819 40058 40069
intro 40070
intro 40071
gen 40072
mp 458 40050 40073
= 2292 142
imp 40075 89
all 40076
imp 40077 89
imp 37809 123
imp 38827 40079
spec 139 599 40065
spec 40080 127 40081
* 648 606
s 40083
= 7 40084
imp 40085 89
all 40086
imp 40087 89
* 1 40084
+ 40089 5
= 777 40090
imp 40091 89
all 40092
imp 40093 89
imp 40094 89
imp 40088 40095
imp 40096 89
= 8 777
imp 40098 89
all 40099
imp 40100 89
imp 40097 40101
= 8 810
imp 40103 89
all 40104
imp 40105 89
imp 819 40106
all 40107
= 8 1249
imp 40109 89
all 40110
imp 40111 89
imp 39184 40112
all 40113
all 40114
spec 643 599 4201
spec 40115 282 40116
spec 40108 17 40117
spec 40102 1 40118
mp 38626 40119 4201
mp 40054 40082 40120
mp 40078 40121 4201
mp 451 40074 40122
imp 38710 39972
imp 3025 40124
all 40125
all 40126
imp 40127 89
all 40128
imp 40129 89
spec 40128 1 4201
imp 12016 89
= 752 606
imp 40133 89
all 40134
imp 40135 89
= 599 39297
imp 40137 89
all 40138
imp 40139 89
imp 40140 89
imp 39296 40141
imp 40142 89
= 142 39297
imp 40144 89
all 40145
imp 40146 89
imp 40147 89
imp 39296 40148
imp 40149 89
imp 40143 40150
imp 40136 40151
= 282 38680
imp 40153 89
all 40154
imp 40155 89
imp 40156 89
imp 38678 40157
imp 40158 89
imp 40002 40159
imp 1180 40160
all 40161
spec 40162 5 4201
spec 40152 1 40163
mp 770 40164 4201
* 386 1249
s 40166
= 7 40167
imp 40168 89
all 40169
imp 40170 89
* 1 40167
+ 40172 5
= 2811 40173
imp 40174 89
all 40175
imp 40176 89
imp 40177 89
imp 40171 40178
imp 40179 89
imp 40180 40143
imp 40136 40181
imp 38734 40002
imp 1180 40183
all 40184
spec 40185 5 4201
spec 40182 1 40186
mp 770 40187 4201
mp 38687 40188 4201
mp 39700 40165 40189
intro 40190
spec 38829 282 38830
spec 35345 282 35346
mp 880 40193 4201
mp 30125 40192 40194
mp 40132 40195 4201
mp 770 40191 40196
mp 39605 4201 40197
intro 40198
* 6 777
s 40200
= 184 40201
imp 40202 89
all 40203
imp 40204 89
* 1 40201
+ 40206 17
= 142 40207
imp 40208 89
all 40209
imp 40210 89
imp 40211 89
imp 40205 40212
imp 40213 89
subst 1767 5 282 4201 11167
* 876 810
s 40216
= 7 40217
imp 40218 89
all 40219
imp 40220 89
* 1 40217
+ 40222 5
= 1249 40223
imp 40224 89
all 40225
imp 40226 89
imp 40227 89
imp 40221 40228
imp 40229 89
* 1296 777
s 40231
= 7 40232
imp 40233 89
all 40234
imp 40235 89
* 1 40232
+ 40237 5
= 142 40238
imp 40239 89
all 40240
imp 40241 89
imp 40242 89
imp 40236 40243
imp 40244 89
= 649 40217
imp 40246 89
all 40247
imp 40248 89
+ 40222 142
= 1249 40250
imp 40251 89
all 40252
imp 40253 89
imp 40254 89
imp 40249 40255
imp 40256 89
* 1296 1249
s 40258
= 2523 40259
imp 40260 89
all 40261
imp 40262 89
* 1 40259
+ 40264 282
= 2811 40265
imp 40266 89
all 40267
imp 40268 89
imp 40269 89
imp 40263 40270
imp 40271 89
= 7 40259
imp 40273 89
all 40274
imp 40275 89
+ 40264 5
= 2811 40277
imp 40278 89
all 40279
imp 40280 89
imp 40281 89
imp 40276 40282
imp 40283 89
imp 40284 12322
imp 40272 40285
* 2725 2811
s 40287
= 184 40288
imp 40289 89
all 40290
imp 40291 89
* 1 40288
+ 40293 17
= 2299 40294
imp 40295 89
all 40296
imp 40297 89
imp 40298 89
imp 40292 40299
imp 40300 89
= 7 40288
imp 40302 89
all 40303
imp 40304 89
+ 40293 5
= 2299 40306
imp 40307 89
all 40308
imp 40309 89
imp 40310 89
imp 40305 40311
imp 40312 89
imp 40313 119
imp 40301 40314
all 40315
* 386 2299
s 40317
= 184 40318
imp 40319 89
all 40320
imp 40321 89
* 1 40318
+ 40323 17
= 2761 40324
imp 40325 89
all 40326
imp 40327 89
imp 40328 89
imp 40322 40329
imp 40330 89
= 7 40318
imp 40332 89
all 40333
imp 40334 89
+ 40323 5
= 2761 40336
imp 40337 89
all 40338
imp 40339 89
imp 40340 89
imp 40335 40341
imp 40342 89
imp 40343 119
imp 40331 40344
all 40345
all 40346
= 3149 549
imp 40348 89
all 40349
imp 40350 89
imp 40351 89
imp 547 40352
imp 40353 89
= 3149 704
imp 40355 89
all 40356
imp 40357 89
imp 40358 89
imp 703 40359
imp 40360 89
imp 40361 119
imp 40354 40362
all 40363
all 40364
all 40365
spec 717 810 4201
spec 40366 777 40367
spec 40347 282 40368
spec 40316 127 40369
spec 40286 1 40370
mp 40257 40371 4201
mp 40230 40372 4201
subst 40245 127 1 40373 4201
intro 40374
* 6 1249
s 40376
= 184 40377
imp 40378 89
all 40379
imp 40380 89
* 1 40377
+ 40382 17
= 2811 40383
imp 40384 89
all 40385
imp 40386 89
imp 40387 89
imp 40381 40388
imp 40389 89
subst 19356 282 5 40215 19880
subst 40390 5 282 40391 4201
mp 40230 40375 40392
subst 40214 282 5 40215 40393
mp 39605 4201 40394
intro 40395
mp 40132 40199 40396
intro 40397
dne 40398
intro 40399
intro 40400
gen 40401
gen 40402
mp 39913 40131 40403
intro 40404
intro 40405
mp 39935 4201 4201
intro 40407
intro 40408
mp 39937 4201 40409
intro 40410
dne 40411
mp 39935 40406 40412
intro 40413
mp 39931 4201 4201
intro 40415
intro 40416
mp 39937 4201 40417
intro 40418
dne 40419
mp 39931 40414 40420
intro 40421
mp 39938 40422 4201
mp 40130 4201 40423
intro 40424
gen 40425
mp 39940 40123 40426
intro 40427
dne 40428
mp 39916 4201 40429
intro 40430
gen 40431
mp 39892 39909 40432
intro 40433
dne 40434
mp 39890 4201 40435
intro 40436
gen 40437
mp 39822 39883 40438
intro 40439
dne 40440
intro 40441
imp 201 123
imp 13154 40443
spec 139 208 40065
spec 40444 17 40445
spec 117 1 4201
mp 117 40446 40447
mp 510 40448 4201
mp 367 40442 40449
intro 40450
intro 40451
gen 40452
mp 39841 39882 40453
mp 39825 39828 40454
intro 40455
intro 40456
intro 40457
gen 40458
gen 40459
gen 40460
gen 40461
mp 751 39816 40462
intro 40463
+ 557 5
= 40465 282
imp 40466 89
all 40467
imp 40468 89
imp 40469 89
imp 703 40470
imp 40471 89
+ 557 17
= 40473 282
imp 40474 89
all 40475
imp 40476 89
imp 40477 89
imp 547 40478
imp 40479 89
= 752 39918
imp 40481 89
all 40482
imp 40483 89
* 39918 1
+ 40485 127
= 40486 599
imp 40487 89
all 40488
imp 40489 89
imp 40490 89
imp 40484 40491
imp 40492 89
= 7 39918
imp 40494 89
all 40495
imp 40496 89
+ 40485 5
= 40498 599
imp 40499 89
all 40500
imp 40501 89
imp 40502 89
imp 40497 40503
imp 40504 89
imp 40505 2084
imp 40493 40506
* 39945 1
+ 40508 17
= 40509 606
imp 40510 89
all 40511
imp 40512 89
imp 40513 89
imp 39949 40514
imp 40515 89
= 7 39945
imp 40517 89
all 40518
imp 40519 89
+ 40508 5
= 40521 606
imp 40522 89
all 40523
imp 40524 89
imp 40525 89
imp 40520 40526
imp 40527 89
imp 40528 119
imp 40516 40529
all 40530
= 674 777
imp 40532 89
all 40533
imp 40534 89
imp 40535 89
imp 673 40536
imp 40537 89
= 392 777
imp 40539 89
all 40540
imp 40541 89
imp 40542 89
imp 390 40543
imp 40544 89
imp 40545 119
imp 40538 40546
all 40547
all 40548
spec 693 142 4201
spec 40549 267 40550
spec 40531 5 40551
spec 40507 1 40552
+ 39923 5
= 599 40554
imp 40555 89
all 40556
imp 40557 89
imp 40558 89
imp 40497 40559
imp 40560 89
imp 40561 40505
* 601 1
+ 40563 5
= 40564 606
imp 40565 89
all 40566
imp 40567 89
imp 40568 89
imp 605 40569
imp 40570 89
imp 615 40571
all 40572
= 777 274
imp 40574 89
all 40575
imp 40576 89
imp 40577 89
imp 272 40578
imp 40579 89
= 406 777
imp 40581 89
all 40582
imp 40583 89
imp 40584 89
imp 272 40585
imp 40586 89
imp 40580 40587
all 40588
all 40589
spec 698 142 4201
spec 40590 127 40591
spec 40573 17 40592
spec 40562 5 40593
mp 556 40594 4201
mp 40480 40553 40595
spec 40562 1 40593
mp 711 40597 4201
mp 40472 40596 40598
intro 40599
intro 40600
gen 40601
gen 40602
gen 40603
gen 40604
gen 40605
mp 718 40464 40606
intro 40607
mp 272 4201 4201
intro 40609
intro 40610
mp 280 4201 40611
intro 40612
dne 40613
mp 272 4201 40614
mp 278 4201 4201
intro 40616
intro 40617
mp 280 4201 40618
intro 40619
dne 40620
spec 40475 1 4201
* 515 5
+ 40623 17
= 40624 1
subst 11121 142 274 4201 15173
= 40624 42
= 557 548
spec 66 268 4201
spec 40628 1 40629
refl 406
law 40631
subst 40627 405 273 40630 40632
subst 40625 274 142 40626 40633
mp 407 40622 40634
intro 40635
mp 40477 4201 40636
intro 40637
gen 40638
mp 277 40621 40639
intro 40640
dne 40641
mp 410 40615 40642
intro 40643
intro 40644
gen 40645
gen 40646
gen 40647
gen 40648
mp 699 40608 40649
intro 40650
imp 660 89
all 40652
+ 655 17
= 656 40654
= 8553 5098
= 142 127
imp 40656 40657
spec 30938 17 30939
spec 40658 655 40659
+ 2964 142
= 40661 1
* 650 1
+ 40663 127
+ 2964 127
= 40664 40665
= 752 650
imp 40667 89
all 40668
imp 40669 89
= 649 876
imp 40671 89
all 40672
imp 40673 89
+ 1031 127
= 40675 599
+ 40663 142
= 40677 599
imp 40678 219
imp 40676 40679
imp 40674 40680
= 2523 1296
imp 40682 89
all 40683
imp 40684 89
+ 1184 142
= 40686 606
* 876 1
+ 40688 282
= 40689 606
imp 40690 219
imp 40687 40691
imp 40685 40692
all 40693
= 3357 2725
imp 40695 89
all 40696
imp 40697 89
+ 1297 282
= 40699 777
* 1296 1
+ 40701 17
= 40702 777
imp 40703 219
imp 40700 40704
imp 40698 40705
all 40706
all 40707
= 649 4339
imp 40709 89
all 40710
imp 40711 89
+ 3327 127
= 40713 810
* 2725 1
+ 40715 17
= 40716 810
imp 40717 219
imp 40714 40718
imp 40712 40719
all 40720
all 40721
all 40722
all 30869
spec 668 282 4201
spec 40724 142 40725
spec 40723 17 40726
spec 40708 127 40727
spec 40694 1 40728
spec 40681 5 40729
mp 40670 40730 4201
mp 660 40731 4201
mp 657 40732 4201
mp 123 12987 40733
= 2523 876
imp 40735 89
all 40736
imp 40737 89
= 40661 599
= 40664 599
imp 40740 367
imp 40739 40741
imp 40738 40742
= 3357 1296
imp 40744 89
all 40745
imp 40746 89
+ 1184 282
= 40748 606
+ 40688 142
= 40750 606
imp 40751 219
imp 40749 40752
imp 40747 40753
all 40754
= 3326 2725
imp 40756 89
all 40757
imp 40758 89
+ 1297 599
= 40760 777
imp 40761 40704
imp 40759 40762
all 40763
all 40764
spec 40723 127 40726
spec 40765 17 40766
spec 40755 5 40767
spec 40743 1 40768
mp 654 40769 4201
mp 657 40770 4201
mp 660 40771 4201
mp 219 40734 40772
subst 1767 5 1 40773 11167
subst 1653 1 5 40774 6211
refl 40654
law 40776
subst 40666 5 1 40775 40777
= 1 40675
refl 659
law 40780
subst 40779 659 282 4201 40781
subst 25249 659 40654 40778 40782
subst 40662 282 40654 40783 4201
mp 40655 40660 40784
mp 12294 4201 40785
intro 40786
gen 40787
mp 40653 4201 40788
intro 40789
dne 40790
mp 37 4201 40791
intro 40792
gen 40793
mp 677 4201 40794
intro 40795
dne 40796
intro 40797
mp 685 4201 4201
intro 40799
intro 40800
mp 687 4201 40801
intro 40802
dne 40803
mp 685 40798 40804
intro 40805
mp 390 4201 4201
intro 40807
intro 40808
mp 687 4201 40809
intro 40810
dne 40811
mp 390 40806 40812
intro 40813
mp 688 40814 4201
intro 40815
mp 678 4201 4201
intro 40817
intro 40818
mp 680 4201 40819
intro 40820
dne 40821
mp 678 40816 40822
intro 40823
intro 32765
intro 40825
mp 680 4201 40826
intro 40827
dne 40828
mp 673 40824 40829
intro 40830
mp 681 40831 4201
intro 40832
intro 40833
gen 40834
gen 40835
gen 40836
gen 40837
mp 694 40651 40838
intro 40839
s 40661
+ 40841 1
= 40842 40661
imp 40843 89
all 40844
imp 40845 89
spec 196 656 4201
+ 40675 1
= 40848 40661
imp 40849 89
all 40850
imp 40851 89
= 40842 40675
imp 40853 89
all 40854
imp 40855 89
+ 18874 282
s 40857
+ 40858 1
+ 18570 142
= 40859 40860
imp 40861 89
all 40862
imp 40863 89
+ 40860 1
= 40865 5
imp 40866 89
all 40867
imp 40868 89
= 40859 5
imp 40870 89
all 40871
imp 40872 89
imp 40869 40873
imp 40864 40874
* 1296 142
+ 40876 599
s 40877
+ 40878 1
= 40879 17
imp 40880 89
all 40881
imp 40882 89
= 40879 5
imp 40884 89
all 40885
imp 40886 89
imp 123 40887
imp 40883 40888
all 40889
s 656
spec 140 40891 4201
spec 40890 659 40892
spec 40875 656 40893
+ 2964 650
+ 40895 1
= 40896 40675
imp 40897 89
all 40898
imp 40899 89
= 40842 40895
imp 40901 89
all 40902
imp 40903 89
+ 18874 876
= 40859 40905
imp 40906 89
all 40907
imp 40908 89
+ 40905 1
= 40910 5
imp 40911 89
all 40912
imp 40913 89
imp 40914 40873
imp 40909 40915
+ 655 648
spec 40890 40917 40892
spec 40916 659 40918
+ 2964 648
+ 40920 1
= 40921 40895
imp 40922 89
all 40923
imp 40924 89
= 40842 40920
imp 40926 89
all 40927
imp 40928 89
+ 18874 650
= 40859 40930
imp 40931 89
all 40932
imp 40933 89
+ 40930 1
= 40935 5
imp 40936 89
all 40937
imp 40938 89
imp 40939 40873
imp 40934 40940
+ 655 386
spec 40890 40942 40892
spec 40941 40917 40943
= 40891 40942
= 40841 1
imp 40946 40873
spec 125 40891 4201
spec 40947 40942 40948
= 1 40920
addS 655 127
law 40951
refl 40942
law 40953
subst 40950 40942 40891 40952 40954
mp 40945 40949 40955
mp 40929 40944 40956
= 33053 2964
imp 40958 89
all 40959
imp 40960 89
+ 18874 1
= 40962 18874
imp 40963 89
all 40964
imp 40965 89
+ 18874 5
= 40935 40967
imp 40968 89
all 40969
imp 40970 89
imp 31000 40971
imp 40966 40972
+ 40876 1
= 40974 40876
imp 40975 89
all 40976
imp 40977 89
+ 40876 17
+ 40979 1
+ 40876 5
= 40980 40981
imp 40982 89
all 40983
imp 40984 89
imp 123 40985
imp 40978 40986
all 40987
+ 38998 1
= 40989 127
imp 40990 89
all 40991
imp 40992 89
+ 38998 17
+ 40994 1
= 40995 150
imp 40996 89
all 40997
imp 40998 89
imp 123 40999
imp 40993 41000
all 41001
all 41002
spec 159 655 4201
spec 41003 655 41004
spec 40988 386 41005
spec 40973 648 41006
spec 107 655 4201
mp 40961 41007 41008
mp 654 41009 4201
mp 40925 40957 41010
mp 40904 40919 41011
+ 1031 1
= 41013 40675
imp 41014 89
all 41015
imp 41016 89
= 40896 1031
imp 41018 89
all 41019
imp 41020 89
= 40910 18570
imp 41022 89
all 41023
imp 41024 89
= 33065 5
imp 41026 89
all 41027
imp 41028 89
imp 41029 40914
imp 41025 41030
+ 40876 1296
+ 41032 1
= 41033 17
imp 41034 89
all 41035
imp 41036 89
= 41033 5
imp 41038 89
all 41039
imp 41040 89
imp 123 41041
imp 41037 41042
all 41043
spec 140 40917 4201
spec 41044 658 41045
spec 41031 659 41046
* 650 183
+ 41048 1
= 41049 1031
imp 41050 89
all 41051
imp 41052 89
= 40896 41048
imp 41054 89
all 41055
imp 41056 89
* 876 386
= 40910 41058
imp 41059 89
all 41060
imp 41061 89
+ 41058 1
= 41063 5
imp 41064 89
all 41065
imp 41066 89
imp 41067 40914
imp 41062 41068
* 648 6
spec 41044 41070 41045
spec 41069 658 41071
= 40917 41070
= 40895 1
imp 41074 40914
spec 125 40917 4201
spec 41075 41070 41076
= 1 41048
mulS 648 5
law 41079
refl 41070
law 41081
subst 41078 41070 40917 41080 41082
mp 41073 41077 41083
mp 41057 41072 41084
= 41063 1184
imp 41086 89
all 41087
imp 41088 89
imp 11431 41089
imp 37964 41090
= 3326 1296
imp 41092 89
all 41093
imp 41094 89
= 35660 1297
imp 41096 89
all 41097
imp 41098 89
imp 123 41099
imp 41095 41100
all 41101
= 4338 127
imp 41103 89
all 41104
imp 41105 89
+ 18714 1
= 41107 163
imp 41108 89
all 41109
imp 41110 89
imp 123 41111
imp 41106 41112
all 41113
all 41114
spec 172 648 4201
spec 41115 648 41116
spec 41102 6 41117
spec 41091 1 41118
mp 37960 41119 37997
mp 201 41120 4201
mp 41053 41085 41121
mp 41021 41047 41122
= 659 659
spec 41015 17 4201
mp 41124 41125 40781
intro 41126
mp 41017 41123 41127
mp 40900 41012 41128
mp 40856 40894 41129
= 659 656
= 40675 1
imp 41132 40869
spec 125 659 4201
spec 41133 656 41134
= 1 40661
refl 656
law 41137
subst 41136 656 282 4201 41138
subst 41132 282 656 41139 4201
mp 41131 41135 41140
mp 40852 41130 41141
mp 40846 40847 41142
intro 41143
mp 201 41144 11461
intro 41145
dne 41146
intro 41147
intro 41148
intro 41149
gen 41150
gen 41151
gen 41152
gen 41153
gen 41154
gen 41155
mp 669 40840 41156
intro 41157
mp 219 33644 32483
imp 2084 136
spec 125 5 4201
spec 41160 1 41161
subst 1653 1 5 4201 6211
mp 119 41162 41163
mp 123 4201 41164
intro 41165
mp 1688 41159 41166
intro 41167
gen 41168
gen 41169
mp 647 41158 41170
intro 41171
+ 5 273
= 41173 142
spec 30118 273 4201
* 5 515
+ 17 41176
= 41177 1
spec 6399 273 6400
subst 41178 274 142 40626 41179
mp 41174 41175 41180
intro 41181
mp 30120 4201 41182
intro 41183
gen 41184
mp 277 40621 41185
intro 41186
dne 41187
intro 41188
gen 41189
gen 41190
gen 41191
gen 41192
mp 644 41172 41193
intro 41194
s 30893
* 41196 1
* 39918 17
s 41198
= 41197 41199
imp 41200 89
all 41201
imp 41202 89
imp 2036 41203
all 41204
imp 41205 89
all 41206
imp 219 455
imp 332 41208
all 41209
* 6 599
s 41211
* 41212 1
* 38613 17
s 41214
= 41213 41215
imp 41216 89
all 41217
imp 41218 89
imp 510 41219
all 41220
imp 41221 89
all 41222
imp 41223 89
imp 41210 41224
imp 447 41225
spec 529 17 4201
spec 41226 5 41227
mp 580 41228 4201
mp 587 41229 4201
+ 39923 127
= 5 41231
imp 41232 89
all 41233
imp 41234 89
imp 41235 89
imp 40484 41236
imp 41237 89
imp 786 39605
imp 770 41239
all 41240
all 41241
imp 41242 89
imp 41238 41243
imp 41244 89
imp 41245 89
all 41246
imp 41247 89
s 40623
* 514 282
+ 41250 17
* 41249 41251
+ 282 41252
= 41253 549
imp 41254 89
all 41255
imp 41256 89
imp 41257 89
imp 547 41258
imp 41259 89
* 39945 127
s 41261
* 39944 606
+ 41263 142
* 41262 41264
+ 606 41265
= 41266 608
imp 41267 89
all 41268
imp 41269 89
imp 41270 89
imp 605 41271
imp 41272 89
imp 615 41273
imp 598 41274
all 41275
all 41276
imp 41277 89
imp 41260 41278
imp 41279 89
s 405
* 267 142
+ 41282 5
* 41281 41283
+ 142 41284
spec 41246 41285 4201
= 25 514
imp 41287 89
all 41288
imp 41289 89
spec 33167 267 33168
= 143 514
imp 41292 89
all 41293
imp 41294 89
imp 13219 136
imp 30807 41296
spec 13163 127 13164
spec 41297 267 41298
mp 30035 41299 4201
+ 38518 1
= 41301 514
imp 41302 89
all 41303
imp 41304 89
= 143 38518
imp 41306 89
all 41307
imp 41308 89
* 51 282
= 1344 41310
imp 41311 89
all 41312
imp 41313 89
+ 41310 1
= 41315 5
imp 41316 89
all 41317
imp 41318 89
imp 41319 13219
imp 41314 41320
imp 123 30815
imp 34490 41322
all 41323
spec 140 127 4201
spec 41324 19031 41325
spec 41321 267 41326
= 127 19031
spec 32359 19031 32360
= 1 38518
spec 56 127 4201
refl 19031
law 41332
subst 41330 19031 127 41331 41333
mp 41328 41329 41334
mp 41309 41327 41335
= 41315 655
imp 41337 89
all 41338
imp 41339 89
imp 13219 41340
imp 11836 41341
= 319 650
imp 41343 89
all 41344
imp 41345 89
+ 6421 1
= 41347 1031
imp 41348 89
all 41349
imp 41350 89
imp 123 41351
imp 41346 41352
all 41353
= 41347 163
imp 41355 89
all 41356
imp 41357 89
imp 123 41358
imp 580 41359
all 41360
all 41361
spec 172 51 4201
spec 41362 183 41363
spec 41354 127 41364
spec 41342 127 41365
spec 323 17 4201
mp 11832 41366 41367
spec 107 127 4201
mp 13215 41368 41369
mp 41305 41336 41370
mp 41295 41300 41371
mp 41290 41291 41372
mp 547 4201 41373
* 1 41283
+ 41375 142
* 41376 268
+ 41377 5
= 41285 41378
spec 41255 41376 4201
s 557
* 41381 41251
+ 282 41382
* 1 41251
+ 41384 282
* 41385 515
+ 41386 17
= 41383 41387
s 40485
* 39917 599
+ 41390 5
* 41389 41391
+ 599 41392
* 1 41391
+ 41394 599
* 41395 39918
+ 41396 5
= 41393 41397
all 41398
s 40508
* 39944 17
+ 41401 5
* 41400 41402
+ 17 41403
* 1 41402
+ 41405 17
* 41406 39945
+ 41407 5
= 41404 41408
all 41409
all 41410
spec 542 267 4201
spec 41411 142 41412
spec 41399 5 41413
spec 41388 1 41414
mp 41379 41380 41415
intro 41416
mp 41257 41374 41417
intro 41418
mp 41260 4201 41419
= 40563 41265
imp 41421 89
all 41422
imp 41423 89
* 39159 1
= 41425 5
imp 41426 89
all 41427
imp 41428 89
= 13783 39196
imp 41430 89
all 41431
imp 41432 89
imp 41433 89
imp 39195 41434
imp 41435 89
imp 41429 41436
imp 39203 41437
+ 41390 127
* 41199 41439
= 184 39205
imp 41441 89
all 41442
imp 41443 89
+ 39210 17
= 810 41445
imp 41446 89
all 41447
imp 41448 89
imp 41449 89
imp 41444 41450
imp 41451 89
* 39205 1
= 41453 5
imp 41454 89
all 41455
imp 41456 89
= 13835 41445
imp 41458 89
all 41459
imp 41460 89
imp 41461 89
imp 41444 41462
imp 41463 89
imp 41457 41464
imp 41452 41465
all 41466
= 184 39708
imp 41468 89
all 41469
imp 41470 89
+ 39713 17
= 1249 41472
imp 41473 89
all 41474
imp 41475 89
imp 41476 89
imp 41471 41477
imp 41478 89
* 39708 1
= 41480 5
imp 41481 89
all 41482
imp 41483 89
= 13869 41472
imp 41485 89
all 41486
imp 41487 89
imp 41488 89
imp 41471 41489
imp 41490 89
imp 41484 41491
imp 41479 41492
all 41493
all 41494
= 2811 549
imp 41496 89
all 41497
imp 41498 89
imp 41499 89
imp 547 41500
imp 41501 89
= 15091 549
imp 41503 89
all 41504
imp 41505 89
imp 41506 89
imp 547 41507
imp 41508 89
imp 561 41509
imp 41502 41510
all 41511
all 41512
all 41513
spec 575 599 4201
spec 41514 282 41515
spec 41495 5 41516
spec 41467 1 41517
spec 41438 41440 41518
mp 615 41519 4201
= 40563 41262
imp 41521 89
all 41522
imp 41523 89
* 876 606
s 41525
* 41526 142
s 41527
= 41425 41528
imp 41529 89
all 41530
imp 41531 89
* 41528 5
= 41425 41533
imp 41534 89
all 41535
imp 41536 89
imp 41532 41537
= 41453 17
imp 41539 89
all 41540
imp 41541 89
= 41453 69
imp 41543 89
all 41544
imp 41545 89
imp 41542 41546
all 41547
spec 352 41196 4201
spec 41548 41199 41549
spec 41538 41439 41550
* 6 606
s 41552
* 41553 1
= 41554 41528
imp 41555 89
all 41556
imp 41557 89
imp 12080 41558
spec 41559 5 4201
mp 598 41560 4201
mp 41524 41551 41561
mp 41424 41520 41562
intro 41563
intro 41564
gen 41565
gen 41566
mp 41277 41420 41567
intro 41568
mp 41280 41286 41569
intro 41570
mp 41248 4201 41571
intro 41572
gen 41573
mp 41207 41230 41574
intro 41575
dne 41576
intro 41577
intro 41578
intro 41579
gen 41580
gen 41581
gen 41582
gen 41583
mp 639 41195 41584
intro 41585
mp 547 4201 4201
intro 41587
intro 41588
mp 555 4201 41589
intro 41590
dne 41591
mp 547 4201 41592
mp 553 4201 4201
intro 41594
intro 41595
mp 555 4201 41596
intro 41597
dne 41598
= 13243 41231
imp 41600 89
all 41601
imp 41602 89
= 40485 17
imp 41604 89
all 41605
+ 39950 142
= 26448 41607
imp 41608 89
all 41609
imp 41610 89
* 8 39918
+ 41612 127
= 13243 41613
spec 41609 8 4201
* 18 39945
+ 41616 142
= 5098 41617
* 5 39918
+ 41619 127
subst 2281 599 41620 4201 20590
* 17 39945
+ 41622 142
+ 41623 1
= 41624 41617
* 39945 5
= 1 41626
refl 40485
law 41628
subst 41627 40485 17 4201 41629
subst 1520 17 40485 41630 18455
+ 41623 41626
= 41632 1
* 1 9874
* 5 9874
+ 283 127
+ 41635 41636
+ 5 41637
+ 8532 41638
+ 41634 41639
+ 1 41640
= 1 41617
= 41617 1
+ 41635 283
+ 5 41644
+ 8532 41645
+ 41634 41646
+ 1 41647
+ 41648 127
* 5 16013
* 17 16013
+ 41651 8633
+ 17 41652
+ 937 41653
+ 41650 41654
+ 5 41655
+ 41656 142
= 41657 1
+ 41647 127
+ 1 41659
+ 41655 142
+ 5 41661
= 41662 8
= 41661 1
+ 41646 127
+ 41634 41665
+ 41654 142
+ 41650 41667
+ 41650 1
= 41668 41669
= 41667 1
+ 41645 127
+ 8532 41672
+ 41653 142
+ 937 41674
= 41675 8542
= 41674 1
+ 41644 127
+ 5 41678
+ 41652 142
+ 17 41680
= 41681 25
+ 41652 1
+ 41651 8639
= 41683 41684
* 127 23173
+ 41686 5
+ 41687 1
+ 41686 8
= 41688 41689
all 41690
spec 23 41635 4201
spec 41691 283 41692
spec 41685 127 41693
refl 41679
law 41695
subst 41682 41678 41637 41694 41696
+ 41653 1
+ 17 41683
= 41698 41699
spec 6409 41644 6410
spec 41700 127 41701
subst 41677 41679 41638 41697 41702
refl 41673
law 41704
subst 41676 41672 41638 41703 41705
+ 41654 1
+ 937 41698
= 41707 41708
spec 8607 41645 8608
spec 41709 127 41710
subst 41671 41673 41639 41706 41711
refl 41666
law 41713
subst 41670 41665 41639 41712 41714
+ 41655 1
+ 41650 41707
= 41716 41717
* 17 23173
+ 41719 5
+ 41720 1
+ 41719 8
= 41721 41722
all 41723
spec 23 41634 4201
spec 41724 41646 41725
spec 41718 127 41726
subst 41664 41666 41640 41715 41727
refl 41660
law 41729
subst 41663 41659 41640 41728 41730
+ 41656 1
+ 5 41716
= 41732 41733
spec 22 41647 6916
spec 41734 127 41735
subst 41658 41660 41641 41731 41736
= 41617 8553
= 41616 1
+ 9874 282
+ 51 41740
* 13 41741
+ 16013 599
+ 51 41743
* 13072 41744
= 41745 1
+ 41634 8532
+ 1 41747
+ 41748 41645
+ 41650 937
+ 5 41750
+ 41751 41653
= 41752 1
+ 41747 41645
+ 1 41754
+ 41750 41653
+ 5 41756
= 41757 8
+ 41750 1
+ 41650 8542
= 41759 41760
spec 41724 8532 41725
spec 41761 41645 41762
refl 41755
law 41764
subst 41758 41754 41647 41763 41765
+ 41751 1
+ 5 41759
= 41767 41768
spec 22 41747 6916
spec 41769 41645 41770
subst 41753 41755 41648 41766 41771
* 1 41741
* 5 41741
+ 41773 41774
* 5 41744
* 17 41744
+ 41776 41777
= 41778 1
+ 41748 41774
+ 41751 41777
= 41781 41767
= 41777 1
* 5 41740
+ 3817 41784
* 17 41743
+ 6594 41786
= 41787 1
+ 5 41784
+ 17 41786
= 41790 25
+ 16013 1
* 17 41792
+ 41651 70
= 41793 41794
spec 6616 9874 6617
spec 41795 282 41796
refl 41789
law 41798
subst 41791 41784 41644 41797 41799
+ 1 41786
= 41787 41801
refl 41785
law 41803
subst 41802 3817 5 6625 41804
subst 41788 41789 41645 41800 41805
spec 6632 41740 6633
subst 41783 41785 41645 41806 41807
refl 41780
law 41809
subst 41782 41774 41645 41808 41810
+ 1 41777
= 41778 41812
= 41776 1
* 1 41740
+ 52 41815
* 5 41743
+ 3817 41817
= 41818 1
+ 1 41815
+ 5 41817
= 41821 8
* 5 41792
+ 41650 59
= 41823 41824
spec 73 9874 6295
spec 41825 282 41826
refl 41820
law 41828
subst 41822 41815 41747 41827 41829
+ 1 41817
= 41818 41831
refl 41816
law 41833
subst 41832 52 1 6288 41834
subst 41819 41820 41748 41830 41835
spec 6294 41740 6296
subst 41814 41816 41748 41836 41837
refl 41775
law 41839
subst 41813 41773 41748 41838 41840
subst 41779 41780 41749 41811 41841
spec 26153 41741 26154
subst 41746 41775 41749 41842 41843
subst 41746 41749 41648 41772 41844
* 13 39918
* 13072 39945
= 41847 26151
= 39945 1
+ 41740 51
+ 41743 51
= 41851 1
+ 9874 3864
+ 16013 319
+ 51 41792
= 41854 41855
+ 23173 8
+ 5 23189
= 41857 41858
all 41859
spec 34 9874 4201
spec 41860 51 41861
spec 41856 282 41862
+ 9874 19055
+ 16013 19060
= 41865 41792
refl 41864
law 41867
subst 41866 19055 3864 19059 41868
+ 41743 1
+ 16013 13238
= 41870 41871
+ 23173 5
+ 41873 1
= 41874 41857
all 41875
spec 23 9874 4201
spec 41876 282 41877
spec 41872 51 41878
subst 41852 41864 41853 41869 41879
subst 41852 41853 41741 41863 41880
s 41740
= 1 41851
+ 41740 0
s 41884
+ 41743 0
s 41886
= 41887 208
add0 41740
law 41889
refl 41885
law 41891
subst 41888 41884 41740 41890 41892
addS 41740 0
law 41894
subst 41852 41885 41882 41893 41895
refl 41850
law 41897
subst 41883 41850 41882 41896 41898
= 39945 208
= 39944 1
* 35576 282
* 3864 599
= 41903 1
+ 282 9874
spec 19057 9874 19058
+ 41310 9874
+ 24114 16013
+ 1 16013
= 41908 41909
spec 56 282 4201
refl 41907
law 41912
subst 41910 41310 282 41911 41913
* 3864 1
+ 55 1283
= 41915 41916
spec 5967 142 5968
spec 41917 282 41918
subst 41904 41907 41905 41914 41919
subst 41904 41905 41740 41906 41920
= 39944 8573
= 650 1
= 1 19055
= 19055 1
= 19063 208
add0 142
law 41927
refl 35606
law 41929
subst 41926 13459 142 41928 41930
addS 142 0
law 41932
subst 41925 35606 648 41931 41933
refl 35603
law 41935
subst 41924 35603 648 41934 41936
subst 41923 35603 35576 37130 41937
refl 39917
law 41939
subst 41922 648 35576 41938 41940
subst 41901 41902 41740 41921 41941
refl 39918
law 41943
subst 41900 39917 41740 41942 41944
subst 41849 41882 41850 41899 41945
subst 41849 41850 41741 41881 41946
refl 41846
law 41948
subst 41848 39918 41741 41947 41949
= 41616 39950
refl 41612
law 41952
subst 41951 8 13 26091 41953
subst 41739 41846 41742 41950 41954
subst 41739 41742 41648 41845 41955
refl 41613
law 41957
subst 41738 41612 41648 41956 41958
subst 41643 41649 41641 41737 41959
subst 41642 41613 41641 41960 41958
+ 41638 41748
+ 8633 142
+ 41651 41963
+ 17 41964
+ 41965 41751
= 41966 1
+ 8532 41637
+ 41634 41968
+ 1 41969
+ 5 41970
+ 937 41964
+ 41650 41972
+ 5 41973
+ 17 41974
= 41975 1
+ 5 41969
+ 1 41977
+ 17 41973
+ 5 41979
= 41980 8
= 41979 1
+ 5 41968
+ 41634 41983
+ 17 41972
+ 41650 41985
= 41986 41669
+ 17 8542
+ 937 25
= 41988 41989
spec 6392 8532 6393
spec 41990 41637 41991
refl 41984
law 41993
subst 41987 41983 41639 41992 41994
+ 17 41669
+ 41650 25
= 41996 41997
spec 6392 41634 6393
spec 41998 41968 41999
subst 41982 41984 41640 41995 42000
refl 41978
law 42002
subst 41981 41977 41640 42001 42003
spec 6392 1 6393
spec 32 41969 42005
subst 41976 41978 41641 42004 42006
+ 41637 41748
+ 5 42008
+ 41964 41751
+ 17 42010
= 42011 25
= 42010 1
+ 8532 41636
+ 41634 42014
+ 1 42015
+ 41635 42016
+ 937 41963
+ 41650 42018
+ 5 42019
+ 41651 42020
= 42021 1
+ 41635 42015
+ 1 42023
+ 41651 42019
+ 5 42025
= 42026 8
= 42025 1
+ 41635 42014
+ 41634 42029
+ 41651 42018
+ 41650 42031
= 42032 41669
+ 41651 8542
+ 41651 1
+ 937 42035
= 42034 42036
+ 41686 1
+ 5 42038
= 41689 42039
all 42040
spec 34 41635 4201
spec 42041 8532 42042
spec 42037 41636 42043
refl 42030
law 42045
subst 42033 42029 41968 42044 42046
+ 41651 41669
+ 41650 42035
= 42048 42049
spec 42041 41634 42042
spec 42050 42014 42051
subst 42028 42030 41969 42047 42052
refl 42024
law 42054
subst 42027 42023 41969 42053 42055
+ 41651 8
+ 5 42035
= 42057 42058
spec 42041 1 42042
spec 42059 42015 42060
subst 42022 42024 41970 42056 42061
+ 41636 41748
+ 41635 42063
+ 41963 41751
+ 41651 42065
= 42066 42035
= 42065 1
+ 41634 8540
+ 1 42069
+ 283 42070
+ 41650 8590
+ 5 42072
+ 8633 42073
= 42074 1
+ 283 42069
+ 1 42076
+ 8633 42072
+ 5 42078
= 42079 8
= 42078 1
+ 283 8540
+ 41634 42082
+ 8633 8590
+ 41650 42084
= 42085 41669
+ 8633 8542
+ 937 8639
= 42087 42088
+ 8647 1
+ 5 42090
= 8650 42091
all 42092
spec 34 283 4201
spec 42093 8532 42094
spec 42089 127 42095
refl 42083
law 42097
subst 42086 42082 42014 42096 42098
+ 8633 41669
+ 41650 8639
= 42100 42101
spec 42093 41634 42094
spec 42102 8540 42103
subst 42081 42083 42015 42099 42104
refl 42077
law 42106
subst 42080 42076 42015 42105 42107
+ 8633 8
+ 5 8639
= 42109 42110
spec 42093 1 42094
spec 42111 42069 42112
subst 42075 42077 42016 42108 42113
+ 127 41748
+ 283 42115
+ 142 41751
+ 8633 42117
= 42118 8639
= 42117 1
+ 127 41747
+ 1 42121
+ 142 41750
+ 5 42123
= 42124 8
= 42123 1
+ 41634 8548
+ 41650 8550
= 42128 41669
refl 42127
law 42130
subst 42129 8548 8540 8556 42131
+ 142 41669
+ 41650 143
= 42133 42134
spec 8010 41634 8011
spec 42135 8532 42136
subst 42126 42127 42069 42132 42137
refl 42122
law 42139
subst 42125 42121 42069 42138 42140
spec 8010 1 8011
spec 5211 41747 42142
subst 42120 42122 42070 42141 42143
refl 42116
law 42145
subst 42119 42115 42070 42144 42146
+ 41963 1
+ 8633 143
= 42148 42149
spec 8652 127 8653
spec 42150 41748 42151
subst 42068 42116 42071 42147 42152
subst 42068 42071 42016 42114 42153
refl 42064
law 42155
subst 42067 42063 42016 42154 42156
+ 41964 1
+ 41651 42148
= 42158 42159
spec 41691 41636 41692
spec 42160 41748 42161
subst 42013 42064 42017 42157 42162
subst 42013 42017 41970 42062 42163
refl 42009
law 42165
subst 42012 42008 41970 42164 42166
+ 41965 1
+ 17 42158
= 42168 42169
spec 6409 41637 6410
spec 42170 41748 42171
subst 41967 42009 41971 42167 42172
subst 41967 41971 41641 42007 42173
+ 41638 40485
+ 41965 41626
= 42176 42168
= 41626 1
* 41741 1
* 41744 5
= 42180 1
* 41740 1
+ 55 42182
* 41743 5
+ 248 42184
= 42185 1
+ 1 42182
+ 5 42184
= 42188 8
= 42184 1
+ 36468 1283
* 16013 5
+ 42192 2961
= 42193 1
+ 41634 1283
+ 41650 2961
= 42196 41669
refl 42195
law 42198
subst 42197 1283 8532 8576 42199
= 42193 8580
= 42192 1
* 142 8532
* 282 937
= 42204 1
* 10162 282
* 283 1
* 5 1283
= 42207 42208
spec 85 142 9931
spec 42209 282 42210
* 1428 282
* 1942 599
= 42213 8573
spec 10232 1 10233
refl 42212
law 42216
subst 42214 1428 10162 42215 42217
= 1 42213
spec 38203 1 38204
spec 29009 282 42220
subst 42219 42212 42203 42221 42217
subst 42205 42212 42206 42218 42222
subst 42205 42206 41634 42211 42223
* 282 2961
= 42225 1283
refl 36469
law 42227
subst 42226 1283 8532 8576 42228
* 16013 1
* 282 2965
= 42230 42231
spec 38203 282 38204
spec 42232 1 42233
subst 42202 36469 42203 42229 42234
subst 42202 42203 41634 42224 42235
refl 42191
law 42237
subst 42201 36468 41634 42236 42238
subst 42194 42195 41747 42200 42239
* 41743 1
+ 42230 2965
= 42241 42242
* 41873 1
* 23173 1
+ 42245 59
= 42244 42246
all 42247
spec 80 9874 4201
spec 42248 282 42249
spec 42243 1 42250
subst 42190 42191 41747 42240 42251
refl 42187
law 42253
subst 42189 42182 41747 42252 42254
+ 1 42184
= 42185 42256
refl 42183
law 42258
subst 42257 55 1 6953 42259
subst 42186 42187 41748 42255 42260
* 41744 1
+ 55 42241
= 42262 42263
spec 5967 41740 5968
spec 42264 1 42265
subst 42181 42183 41748 42261 42266
= 41626 64
subst 42268 39918 41741 41947 41629
subst 42178 42179 41748 42267 42269
refl 42175
law 42271
subst 42177 40485 41748 42270 42272
+ 1 41626
= 41632 42274
= 41623 1
= 41623 8553
= 41622 1
= 41622 70
refl 41619
law 42280
subst 42279 39918 41741 41947 42281
subst 42278 41774 41645 41808 42282
refl 41620
law 42284
subst 42277 41619 41645 42283 42285
subst 42276 41672 41638 41703 42286
+ 41620 40485
refl 42288
law 42289
subst 42275 41620 41638 42287 42290
subst 41633 42175 41962 42273 42291
subst 41633 41962 41641 42174 42292
subst 41633 41641 41613 41961 42293
subst 41625 40485 17 41631 42294
subst 41618 41620 599 41621 42295
mp 41614 41615 42296
intro 42297
mp 41611 4201 42298
intro 42299
gen 42300
mp 41606 4201 42301
intro 42302
dne 42303
mp 41603 4201 42304
intro 42305
gen 42306
mp 552 41599 42307
intro 42308
dne 42309
mp 566 41593 42310
intro 42311
intro 42312
intro 42313
gen 42314
gen 42315
gen 42316
gen 42317
gen 42318
mp 576 41586 42319
intro 42320
* 753 2069
+ 127 42322
= 42323 1
* 17 6519
* 1 42325
+ 17 2197
+ 5 42327
+ 42326 42328
+ 28957 42329
+ 9358 42330
+ 64 42331
* 5 2069
+ 42333 127
* 42334 648
+ 42335 17
= 1 42336
= 42336 1
+ 42326 42327
+ 28957 42339
+ 9358 42340
+ 64 42341
+ 42342 5
* 5 2192
* 127 25632
* 5 42345
+ 127 9863
+ 42346 42347
+ 28959 42348
+ 42344 42349
+ 9383 42350
+ 42351 17
= 42352 1
+ 42341 5
+ 64 42354
+ 42350 17
+ 9383 42356
= 42357 9415
= 42356 1
+ 42340 5
+ 9358 42360
+ 42349 17
+ 42344 42362
+ 42344 1
= 42363 42364
= 42362 1
+ 42339 5
+ 28957 42367
+ 42348 17
+ 28959 42369
+ 28959 1
= 42370 42371
= 42369 1
+ 42327 5
+ 42326 42374
+ 42347 17
+ 42346 42376
+ 42346 1
= 42377 42378
= 42376 1
+ 5 2197
+ 17 42381
spec 27523 2197 27524
+ 17 23939
+ 9863 17
+ 127 42385
= 42386 128
spec 9912 5 9913
refl 42384
law 42389
subst 42387 23939 42381 42388 42390
+ 42347 1
+ 127 9910
= 42392 42393
spec 8565 2197 8566
spec 42394 5 42395
subst 42380 42384 42382 42391 42396
subst 42380 42382 42328 42383 42397
refl 42375
law 42399
subst 42379 42374 42328 42398 42400
+ 42348 1
+ 42346 42392
= 42402 42403
* 142 23158
* 17 42405
+ 42406 5
+ 42407 1
+ 42406 8
= 42408 42409
all 42410
spec 23 42326 4201
spec 42411 42327 42412
spec 42404 5 42413
subst 42373 42375 42329 42401 42414
refl 42368
law 42416
subst 42372 42367 42329 42415 42417
+ 42349 1
+ 28959 42402
= 42419 42420
* 17 9874
+ 42422 5
+ 42423 1
+ 42422 8
= 42424 42425
all 42426
spec 23 28957 4201
spec 42427 42339 42428
spec 42421 5 42429
subst 42366 42368 42330 42418 42430
refl 42361
law 42432
subst 42365 42360 42330 42431 42433
+ 42350 1
+ 42344 42419
= 42435 42436
* 17 884
+ 42438 5
+ 42439 1
+ 42438 8
= 42440 42441
all 42442
spec 23 9358 4201
spec 42443 42340 42444
spec 42437 5 42445
subst 42359 42361 42331 42434 42446
refl 42355
law 42448
subst 42358 42354 42331 42447 42449
+ 42351 1
+ 9383 42435
= 42451 42452
spec 23943 42341 23944
spec 42453 5 42454
subst 42353 42355 42332 42450 42455
= 42336 42
= 42335 1
+ 28957 17
+ 64 42459
* 42460 5148
+ 28959 127
+ 9383 42462
* 42463 35576
= 42464 1
+ 64 9358
+ 42466 42340
+ 9383 42344
+ 42468 1
+ 9383 42364
= 42469 42470
spec 23943 9358 23944
spec 42471 42340 42472
* 64 5148
* 42459 5148
+ 42474 42475
* 9383 35576
* 42462 35576
+ 42477 42478
= 42479 1
+ 42466 42475
+ 42468 42478
= 42482 42469
= 42478 1
+ 28957 42326
+ 42485 42327
+ 28959 42346
+ 42487 1
+ 28959 42378
= 42488 42489
spec 42427 42326 42428
spec 42490 42327 42491
* 28957 5148
* 17 5148
+ 42493 42494
* 28959 35576
* 127 35576
+ 42496 42497
= 42498 1
+ 42485 42494
+ 42487 42497
= 42501 42488
= 42497 1
+ 6594 2197
+ 10989 9863
= 42505 9911
refl 42504
law 42507
subst 42506 6594 17 29533 42508
* 127 319
+ 10989 341
= 42510 42511
spec 9327 51 9328
spec 42512 127 42513
subst 42503 42504 42327 42509 42514
refl 42500
law 42516
subst 42502 42494 42327 42515 42517
+ 1 42497
= 42498 42519
= 42496 1
* 28957 51
* 28957 127
+ 42522 42523
* 28959 51
* 28959 142
+ 42525 42526
= 42527 1
+ 28957 42523
+ 28959 42526
= 42530 42371
= 42526 1
* 2197 127
* 1 42533
* 9863 142
* 5 42535
= 42536 59
spec 29990 127 29991
refl 42534
law 42539
subst 42537 42533 42325 42538 42540
* 28959 1
* 5 29988
= 42542 42543
spec 85 2197 9931
spec 42544 127 42545
subst 42532 42534 42326 42541 42546
refl 42529
law 42548
subst 42531 42523 42326 42547 42549
+ 1 42526
= 42527 42551
spec 53 28957 4201
refl 42524
law 42554
subst 42552 42522 28957 42553 42555
subst 42528 42529 42485 42550 42556
* 28959 319
+ 42525 42542
= 42558 42559
* 42422 8
* 42422 5
* 42422 1
+ 42562 42563
= 42561 42564
all 42565
spec 74 28957 4201
spec 42566 51 42567
spec 42560 127 42568
subst 42521 42524 42485 42557 42569
refl 42495
law 42571
subst 42520 42493 42485 42570 42572
subst 42499 42500 42486 42518 42573
* 42462 1
+ 42542 341
= 42575 42576
* 42423 1
+ 42563 59
= 42578 42579
all 42580
spec 80 28957 4201
spec 42581 17 42582
spec 42577 5148 42583
subst 42484 42495 42486 42574 42584
subst 42484 42486 42340 42492 42585
refl 42481
law 42587
subst 42483 42475 42340 42586 42588
+ 1 42478
= 42479 42590
= 42477 1
* 64 51
* 64 127
+ 42593 42594
* 9383 51
* 9383 142
+ 42596 42597
= 42598 1
+ 64 42594
+ 9383 42597
= 42601 9415
spec 28965 127 28966
refl 42600
law 42604
subst 42602 42594 9358 42603 42605
+ 1 42597
= 42598 42607
spec 53 64 4201
refl 42595
law 42610
subst 42608 42593 64 42609 42611
subst 42599 42600 42466 42606 42612
* 9383 319
+ 42596 28963
= 42614 42615
* 2197 8
* 2197 5
+ 42618 10034
= 42617 42619
all 42620
spec 74 64 4201
spec 42621 51 42622
spec 42616 127 42623
subst 42592 42595 42466 42613 42624
refl 42476
law 42626
subst 42591 42474 42466 42625 42627
subst 42480 42481 42467 42589 42628
* 42463 1
+ 28963 42575
= 42630 42631
* 23939 1
+ 10034 59
= 42633 42634
all 42635
spec 80 64 4201
spec 42636 42459 42637
spec 42632 5148 42638
subst 42465 42476 42467 42629 42639
subst 42465 42467 42342 42473 42640
* 42460 386
* 42463 648
= 42643 42630
refl 42642
law 42645
subst 42644 386 5148 35617 42646
* 1 648
= 42335 42648
= 42334 1
+ 64 28957
+ 42651 17
+ 9383 28959
+ 42653 1
+ 9383 42371
= 42654 42655
spec 23943 28957 23944
spec 42656 17 42657
= 42334 5098
= 42333 1
* 1 42381
spec 26071 2197 26072
= 42333 59
= 2069 1
= 2069 42
refl 532
law 42666
subst 42665 436 2197 10165 42667
subst 42664 23939 42381 42388 42668
refl 535
law 42670
subst 42663 532 42381 42669 42671
subst 42660 42661 42651 42662 42672
refl 536
law 42674
subst 42659 535 42651 42673 42675
subst 42650 42652 42460 42658 42676
refl 537
law 42678
subst 42649 536 42460 42677 42679
subst 42458 42642 42461 42647 42680
subst 42458 42461 42342 42641 42681
refl 538
law 42683
subst 42457 537 42342 42682 42684
subst 42338 42343 42332 42456 42685
subst 42337 538 42332 42686 42684
+ 42326 42381
+ 28957 42688
+ 9358 42689
+ 64 42690
+ 17 42691
+ 17 9863
+ 42346 42693
+ 28959 42694
+ 42344 42695
+ 9383 42696
+ 127 42697
= 42698 1
+ 17 42690
+ 64 42700
+ 127 42696
+ 9383 42702
= 42703 9415
= 42702 1
+ 17 42689
+ 9358 42706
+ 127 42695
+ 42344 42708
= 42709 42364
= 42708 1
+ 17 42688
+ 28957 42712
+ 127 42694
+ 28959 42714
= 42715 42371
= 42714 1
+ 42326 42382
+ 127 42693
+ 42346 42719
= 42720 42378
refl 42718
law 42722
subst 42721 42382 42328 42383 42723
+ 127 42378
+ 42346 128
= 42725 42726
spec 5212 42326 5213
spec 42727 42381 42728
subst 42717 42718 42329 42724 42729
refl 42713
law 42731
subst 42716 42712 42329 42730 42732
+ 127 42371
+ 28959 128
= 42734 42735
spec 5212 28957 5213
spec 42736 42688 42737
subst 42711 42713 42330 42733 42738
refl 42707
law 42740
subst 42710 42706 42330 42739 42741
+ 127 42364
+ 42344 128
= 42743 42744
spec 5212 9358 5213
spec 42745 42689 42746
subst 42705 42707 42331 42742 42747
refl 42701
law 42749
subst 42704 42700 42331 42748 42750
+ 127 9415
+ 9383 128
= 42752 42753
spec 5212 64 5213
spec 42754 42690 42755
subst 42699 42701 42332 42751 42756
= 42323 128
= 42322 1
+ 1 1058
+ 51 42760
* 42761 42381
+ 5 28993
+ 51 42763
* 42764 42693
= 42765 1
+ 9358 42485
+ 64 42767
+ 42381 42768
+ 42344 42487
+ 9383 42770
+ 42693 42771
= 42772 1
+ 42326 2197
+ 28957 42774
+ 9358 42775
+ 64 42776
+ 5 42777
+ 42346 9863
+ 28959 42779
+ 42344 42780
+ 9383 42781
+ 17 42782
= 42783 1
+ 5 42776
+ 64 42785
+ 17 42781
+ 9383 42787
= 42788 9415
= 42787 1
+ 5 42775
+ 9358 42791
+ 17 42780
+ 42344 42793
= 42794 42364
= 42793 1
+ 5 42774
+ 28957 42797
+ 17 42779
+ 28959 42799
= 42800 42371
+ 17 42378
+ 42346 25
= 42802 42803
spec 6392 42326 6393
spec 42804 2197 42805
refl 42798
law 42807
subst 42801 42797 42688 42806 42808
+ 17 42371
+ 28959 25
= 42810 42811
spec 6392 28957 6393
spec 42812 42774 42813
subst 42796 42798 42689 42809 42814
refl 42792
law 42816
subst 42795 42791 42689 42815 42817
+ 17 42364
+ 42344 25
= 42819 42820
spec 6392 9358 6393
spec 42821 42775 42822
subst 42790 42792 42690 42818 42823
refl 42786
law 42825
subst 42789 42785 42690 42824 42826
+ 17 9415
+ 9383 25
= 42828 42829
spec 6392 64 6393
spec 42830 42776 42831
subst 42784 42786 42691 42827 42832
+ 2197 42768
+ 5 42834
+ 9863 42771
+ 17 42836
= 42837 25
= 42836 1
+ 2197 42767
+ 64 42840
+ 9863 42770
+ 9383 42842
= 42843 9415
= 42842 1
+ 2197 42485
+ 9358 42846
+ 9863 42487
+ 42344 42848
= 42849 42364
= 42848 1
+ 2197 42326
+ 28957 42852
+ 9863 42346
+ 28959 42854
= 42855 42371
spec 9912 42326 9913
refl 42853
law 42858
subst 42856 42852 42774 42857 42859
+ 9863 42371
+ 28959 9910
= 42861 42862
+ 9874 8
+ 9874 1
+ 5 42865
= 42864 42866
all 42867
spec 34 2197 4201
spec 42868 28957 42869
spec 42863 42326 42870
subst 42851 42853 42775 42860 42871
refl 42847
law 42873
subst 42850 42846 42775 42872 42874
+ 9863 42364
+ 42344 9910
= 42876 42877
spec 42868 9358 42869
spec 42878 42485 42879
subst 42845 42847 42776 42875 42880
refl 42841
law 42882
subst 42844 42840 42776 42881 42883
+ 9863 9415
+ 9383 9910
= 42885 42886
spec 42868 64 42869
spec 42887 42767 42888
subst 42839 42841 42777 42884 42889
refl 42835
law 42891
subst 42838 42834 42777 42890 42892
+ 42693 1
+ 17 9910
= 42894 42895
spec 6409 2197 6410
spec 42896 42768 42897
subst 42773 42835 42778 42893 42898
subst 42773 42778 42691 42833 42899
* 51 42381
* 42760 42381
+ 42901 42902
* 51 42693
* 42763 42693
+ 42904 42905
= 42906 1
+ 42381 42902
+ 42693 42905
= 42909 42894
= 42905 1
+ 9358 42326
+ 42651 42912
+ 42344 42346
+ 42653 42914
= 42915 1
+ 28957 42912
+ 64 42917
+ 28959 42914
+ 9383 42919
= 42920 9415
+ 28959 42364
+ 42344 42371
= 42922 42923
+ 42422 1
+ 5 42925
= 42425 42926
all 42927
spec 34 28957 4201
spec 42928 9358 42929
spec 42924 42326 42930
refl 42918
law 42932
subst 42921 42917 42767 42931 42933
spec 42656 42912 42657
subst 42916 42918 42768 42934 42935
* 1058 42381
+ 42661 42937
* 5 42693
* 28993 42693
+ 42939 42940
= 42941 1
+ 42651 42937
+ 42653 42940
= 42944 42654
= 42940 1
* 1058 5
* 1058 2197
+ 42947 42948
* 28993 17
* 28993 9863
+ 42950 42951
= 42952 1
+ 9358 42948
+ 42344 42951
= 42955 42364
= 42951 1
* 127 2197
* 1 42958
* 142 9863
* 5 42960
= 42961 59
= 42960 1
* 436 127
* 2068 142
= 42965 10162
refl 42964
law 42967
subst 42966 436 2197 10165 42968
= 1 42965
* 142 341
= 29947 42971
spec 29010 17 29011
spec 42972 127 42973
subst 42970 42964 42958 42974 42968
subst 42963 42964 42533 42969 42975
subst 42963 42533 42325 42538 42976
refl 42959
law 42978
subst 42962 42958 42325 42977 42979
spec 28996 2197 28997
subst 42957 42959 42326 42980 42981
refl 42954
law 42983
subst 42956 42948 42326 42982 42984
+ 1 42951
= 42952 42986
= 42950 1
* 5 161
= 42989 59
refl 7431
law 42991
subst 42990 163 9291 35439 42992
spec 28996 5 28997
subst 42988 7431 9358 42993 42994
refl 42949
law 42996
subst 42987 42947 9358 42995 42997
subst 42953 42954 42912 42985 42998
* 28993 25
+ 42950 28994
= 43000 43001
* 2187 8
* 2187 5
* 2187 1
+ 43004 43005
= 43003 43006
all 43007
spec 74 1058 4201
spec 43008 5 43009
spec 43002 2197 43010
subst 42946 42949 42912 42999 43011
refl 42943
law 43013
subst 42945 42937 42912 43012 43014
+ 1 42940
= 42941 43016
refl 42938
law 43018
subst 43017 42661 42651 42662 43019
subst 42942 42943 42913 43015 43020
* 42763 1
+ 59 28994
= 43022 43023
spec 79 1058 9399
spec 43024 42381 43025
subst 42911 42938 42913 43021 43026
subst 42911 42913 42768 42936 43027
refl 42908
law 43029
subst 42910 42902 42768 43028 43030
+ 1 42905
= 42906 43032
= 42904 1
* 51 2197
+ 248 43035
* 51 9863
+ 6421 43037
= 43038 1
+ 5 43035
+ 17 43037
= 43041 25
spec 56 2197 4201
refl 43040
law 43044
subst 43042 43035 2197 43043 43045
+ 1 43037
= 43038 43047
refl 43036
law 43049
subst 43048 248 5 6427 43050
subst 43039 43040 42381 43046 43051
spec 6807 2197 6808
subst 43034 43036 42381 43052 43053
refl 42903
law 43055
subst 43033 42901 42381 43054 43056
subst 42907 42908 42769 43031 43057
* 42764 1
+ 55 43022
= 43059 43060
spec 5967 42760 5968
spec 43061 42381 43062
subst 42766 42903 42769 43058 43063
subst 42766 42769 42691 42900 43064
* 42761 532
* 42764 2069
= 43067 43059
refl 43066
law 43069
subst 43068 532 42381 42669 43070
* 1 2069
= 42322 43072
= 753 1
+ 42760 51
+ 42763 51
= 43076 1
+ 51 1058
+ 1 43078
spec 10846 1058 10848
+ 1058 51
+ 1 43081
+ 28993 51
+ 5 43083
= 43084 8
+ 28993 1
+ 1 28993
= 43086 43087
spec 15 1058 4201
spec 43088 51 43089
refl 43082
law 43091
subst 43085 43081 43078 43090 43092
+ 42763 1
+ 5 43086
= 43094 43095
spec 22 1058 6916
spec 43096 51 43097
subst 43077 43082 43079 43093 43098
subst 43077 43079 42761 43080 43099
s 42760
= 1 43076
+ 42760 0
s 43103
+ 42763 0
s 43105
= 43106 208
add0 42760
law 43108
refl 43104
law 43110
subst 43107 43103 42760 43109 43111
addS 42760 0
law 43113
subst 43077 43104 43101 43112 43114
refl 43075
law 43116
subst 43102 43075 43101 43115 43117
= 753 208
= 655 1
* 5148 1
* 35576 5
= 43122 1
+ 55 341
+ 248 1974
= 43125 1
+ 1 341
+ 5 1974
= 43128 8
refl 43127
law 43130
subst 43129 341 1058 29002 43131
+ 1 1974
= 43125 43133
refl 43124
law 43135
subst 43134 55 1 6953 43136
subst 43126 43127 42760 43132 43137
spec 35596 1 35597
subst 43123 43124 42760 43138 43139
= 655 64
refl 391
law 43142
subst 43141 386 5148 35617 43143
subst 43120 43121 42760 43140 43144
refl 531
law 43146
subst 43119 391 42760 43145 43147
subst 43074 43101 43075 43118 43148
subst 43074 43075 42761 43100 43149
refl 533
law 43151
subst 43073 531 42761 43150 43152
subst 42759 43066 42762 43071 43153
subst 42759 42762 42691 43065 43154
refl 534
law 43156
subst 42758 533 42691 43155 43157
subst 42324 42692 42332 42757 43158
subst 42324 42332 538 42687 43159
gen 43160
gen 43161
gen 43162
gen 43163
mp 543 42321 43164
intro 43165
imp 510 41203
all 43167
imp 43168 89
all 43169
imp 43170 89
imp 219 43171
all 43172
spec 43172 1 4201
mp 107 43174 33969
intro 43175
imp 390 41203
all 43177
imp 43178 89
all 43179
imp 43180 89
imp 466 43181
imp 43172 43182
all 43183
imp 34734 521
all 43185
imp 43186 89
all 43187
imp 43188 89
imp 112 43189
ind 43172
s 30828
* 43192 1
* 268 0
s 43194
= 43193 43195
imp 43196 89
all 43197
imp 43198 89
imp 34734 43199
all 43200
spec 43187 0 4201
mp 43201 43202 34749
intro 43203
intro 43204
mp 43190 43191 43205
spec 40444 5 40445
mp 117 43207 40447
mp 466 43208 4201
mp 219 4201 43209
* 39945 17
s 43211
= 41213 43212
imp 43213 89
all 43214
imp 43215 89
imp 30133 43216
all 43217
imp 43218 89
all 43219
imp 43220 89
* 471 5
= 43222 41389
imp 43223 89
all 43224
imp 43225 89
imp 43226 89
all 43227
* 601 5
= 43229 41400
imp 43230 89
all 43231
imp 43232 89
imp 43233 89
all 43234
imp 43235 89
imp 2036 43236
imp 13215 43237
imp 39943 43238
imp 3654 43239
imp 30819 13656
imp 332 43241
all 43242
* 772 5
s 41425
= 43244 43245
imp 43246 89
all 43247
imp 43248 89
imp 43249 89
all 43250
imp 43251 89
imp 466 43252
imp 30120 43253
imp 43243 43254
imp 12063 43255
all 43256
imp 451 2280
imp 332 43258
all 43259
* 805 5
* 39279 1
s 43262
= 43261 43263
imp 43264 89
all 43265
imp 43266 89
imp 43267 89
all 43268
imp 43269 89
imp 466 43270
imp 462 43271
imp 43260 43272
imp 12115 43273
all 43274
all 43275
spec 487 127 4201
spec 43276 17 43277
spec 43257 17 43278
spec 43240 5 43279
mp 447 43280 4201
mp 458 43281 4201
mp 5272 43282 7987
mp 827 43283 4201
* 41526 17
s 43285
= 41554 43286
imp 43287 89
all 43288
imp 43289 89
imp 32749 43290
all 43291
imp 43292 89
all 43293
imp 43294 89
= 7 876
imp 43296 89
all 43297
imp 43298 89
* 40201 1
* 40232 17
s 43301
= 43300 43302
imp 43303 89
all 43304
imp 43305 89
imp 43299 43306
all 43307
imp 43308 89
all 43309
imp 43310 89
* 142 43286
+ 43312 17
* 41526 43313
s 43314
= 41554 43315
imp 43316 89
all 43317
imp 43318 89
imp 32749 43319
all 43320
* 17 41389
+ 43322 1
spec 43309 43323 4201
* 805 1
= 43325 5
imp 43326 89
all 43327
imp 43328 89
s 41626
* 41262 43330
* 127 43330
+ 43332 5
* 39945 43333
s 43334
= 1 43315
* 41526 1
s 43337
* 142 43338
+ 43339 1
* 41526 43340
s 43341
* 41528 43338
= 43342 43343
* 40232 1
s 43345
* 5 43346
+ 43347 1
* 40232 43348
s 43349
* 40232 5
s 43351
* 43352 43346
= 43350 43353
all 43354
spec 498 39945 4201
spec 43355 127 43356
spec 43344 5 43357
refl 43335
law 43359
subst 43336 43335 43331 43358 43360
imp 8981 89
* 41528 43286
= 41554 43363
imp 43364 89
all 43365
imp 43366 89
* 40232 282
s 43368
= 43325 43369
imp 43370 89
all 43371
imp 43372 89
* 43369 5
= 43325 43374
imp 43375 89
all 43376
imp 43377 89
imp 43373 43378
= 41480 17
imp 43380 89
all 43381
imp 43382 89
= 41480 69
imp 43384 89
all 43385
imp 43386 89
imp 43383 43387
all 43388
* 208 599
s 43390
spec 352 43391 4201
spec 43389 41262 43392
spec 43379 43330 43393
= 43300 43369
imp 43395 89
all 43396
imp 43397 89
imp 12080 43398
spec 43399 1 4201
spec 224 142 33643
spec 354 142 13619
mp 32749 43402 4201
mp 39416 43401 43403
mp 43362 43404 4201
mp 2077 43400 43405
mp 41558 43394 43406
mp 43367 4201 43407
intro 43408
* 40232 127
s 43410
* 43369 43411
= 43300 43412
imp 43413 89
all 43414
imp 43415 89
subst 1653 1 142 4201 6211
* 876 777
s 43418
* 43419 1
= 43420 5
imp 43421 89
all 43422
imp 43423 89
* 43330 41262
= 1 43363
* 41528 1
* 1 41528
= 43427 43428
spec 66 41262 4201
spec 43429 43330 43430
refl 43331
law 43432
subst 43426 43331 43425 43431 43433
* 39249 1
= 43435 43286
imp 43436 89
all 43437
imp 43438 89
= 43420 43411
imp 43440 89
all 43441
imp 43442 89
* 43411 5
= 43420 43444
imp 43445 89
all 43446
imp 43447 89
imp 43443 43448
* 1296 810
s 43450
* 43451 1
= 43452 17
imp 43453 89
all 43454
imp 43455 89
= 43452 69
imp 43457 89
all 43458
imp 43459 89
imp 43456 43460
all 43461
spec 352 39220 4201
spec 43462 43330 43463
spec 43449 41262 43464
* 39220 17
= 43466 43330
spec 43437 17 4201
mp 43467 43468 4201
intro 43469
mp 43439 43465 43470
subst 43424 43425 43331 43434 43471
subst 43416 142 1 43417 43472
mp 43367 4201 43473
intro 43474
mp 43362 43409 43475
intro 43476
dne 43477
subst 43329 43331 43335 43361 43478
intro 43479
gen 43480
mp 43321 43324 43481
intro 43482
mp 43311 4201 43483
intro 43484
gen 43485
mp 43225 4201 43486
intro 43487
dne 43488
mp 43295 4201 43489
intro 43490
gen 43491
mp 43228 43284 43492
intro 43493
dne 43494
mp 43221 4201 43495
intro 43496
gen 43497
mp 43170 43210 43498
intro 43499
dne 43500
intro 43501
intro 43502
gen 43503
mp 43184 43206 43504
mp 43173 43176 43505
intro 43506
intro 43507
gen 43508
gen 43509
mp 530 43166 43510
intro 43511
* 17 35395
+ 43513 5
* 127 43514
s 43515
= 43516 1
* 5 1727
* 1 43518
+ 1379 9383
+ 43519 43520
+ 51 43521
s 436
* 43523 35395
= 1 43524
= 43524 1
+ 51 9383
+ 51 1379
* 43527 43528
+ 51 2197
* 43530 35429
= 43531 1
+ 43519 9383
+ 43528 43533
* 5 42325
+ 43535 2197
+ 35429 43536
= 43537 1
+ 1379 43533
+ 51 43539
+ 9291 43536
+ 51 43541
= 43542 319
+ 43535 1
+ 9291 43544
+ 43535 9310
= 43545 43546
+ 2192 8
+ 5 35433
= 43548 43549
all 43550
spec 34 1379 4201
spec 43551 43519 43552
spec 43547 9383 43553
refl 43540
law 43555
subst 43543 43539 43521 43554 43556
+ 35429 1
+ 51 9310
= 43558 43559
spec 5085 1379 5086
spec 43560 43533 43561
subst 43538 43540 43522 43557 43562
* 51 43528
* 9383 43528
+ 43564 43565
* 51 35429
* 2197 35429
+ 43567 43568
= 43569 1
+ 43528 43565
+ 35429 43568
= 43572 43558
= 43568 1
+ 9383 43519
+ 2197 1
+ 1 2197
= 43576 43577
spec 15 9383 4201
spec 43578 43519 43579
* 9383 1379
+ 42596 43581
* 2197 51
* 2197 9291
+ 43583 43584
= 43585 1
+ 9383 43581
+ 2197 43584
= 43588 43576
= 43584 1
* 1 1727
* 5 43591
* 5 6519
* 17 43593
= 43594 1
* 64 1727
spec 28965 1727 28966
* 59 1727
* 69 6519
* 1 6519
= 43599 43600
refl 43598
law 43602
subst 43601 59 64 23963 43603
= 1 43599
spec 84 1727 28976
subst 43605 43598 43592 43606 43603
subst 43595 43598 43596 43604 43607
subst 43595 43596 43519 43597 43608
* 17 1379
* 5 43610
* 127 9291
* 17 43612
= 43613 70
= 43612 1
* 1379 17
spec 9977 17 9978
* 70 17
* 163 127
= 43619 1058
refl 43618
law 43621
subst 43620 70 1379 9314 43622
= 1 43619
spec 9989 17 9995
subst 43624 43618 43610 43625 43622
subst 43615 43618 43616 43623 43626
subst 43615 43616 43591 43617 43627
refl 43611
law 43629
subst 43614 43610 43591 43628 43630
spec 10036 1379 10039
subst 43590 43611 43592 43631 43632
subst 43590 43592 43519 43609 43633
refl 43587
law 43635
subst 43589 43581 43519 43634 43636
+ 1 43584
= 43585 43638
spec 53 9383 4201
refl 43582
law 43641
subst 43639 42596 9383 43640 43642
subst 43586 43587 43575 43637 43643
* 2197 319
+ 43583 10034
= 43645 43646
* 9863 8
+ 29965 29988
= 43648 43649
all 43650
spec 74 9383 4201
spec 43651 51 43652
spec 43647 1379 43653
subst 43574 43582 43575 43644 43654
subst 43574 43575 43533 43580 43655
refl 43571
law 43657
subst 43573 43565 43533 43656 43658
+ 1 43568
= 43569 43660
= 43567 1
+ 1584 9338
+ 1584 9340
= 43664 1
+ 51 9338
+ 51 9340
= 43667 319
refl 43666
law 43669
subst 43668 9338 1379 9346 43670
= 43664 9350
refl 43663
law 43673
subst 43672 1584 51 5931 43674
subst 43665 43666 43528 43671 43675
spec 5943 1379 5949
subst 43662 43663 43528 43676 43677
refl 43566
law 43679
subst 43661 43564 43528 43678 43680
subst 43570 43571 43534 43659 43681
* 43530 1
+ 55 10034
= 43683 43684
spec 5967 9383 5968
spec 43685 43528 43686
subst 43532 43566 43534 43682 43687
subst 43532 43534 43522 43563 43688
* 43527 489
* 43530 35395
= 43691 43683
= 35395 1
+ 1379 51
+ 1 9291
= 9310 43695
spec 15 1379 4201
spec 43696 51 43697
s 1379
= 1 35432
= 35432 1
+ 1379 0
s 43702
= 35450 208
add0 1379
law 43705
refl 43703
law 43707
subst 43704 43702 1379 43706 43708
addS 1379 0
law 43710
subst 43701 43703 43699 43709 43711
refl 43694
law 43713
subst 43700 43694 43699 43712 43714
= 35395 208
refl 489
law 43717
subst 43716 70 1379 9314 43718
subst 43693 43699 43694 43715 43719
subst 43693 43694 43528 43698 43720
refl 43690
law 43722
subst 43692 489 43528 43721 43723
* 1 35395
= 43524 43725
= 43523 1
+ 9383 51
spec 43578 51 43579
s 9383
+ 2197 51
= 1 43731
= 43731 1
+ 9383 0
s 43734
+ 2197 0
s 43736
= 43737 208
add0 9383
law 43739
refl 43735
law 43741
subst 43738 43734 9383 43740 43742
addS 9383 0
law 43744
subst 43733 43735 43730 43743 43745
refl 43728
law 43747
subst 43732 43728 43730 43746 43748
= 43523 208
refl 494
law 43751
subst 43750 69 9383 10044 43752
subst 43727 43730 43728 43749 43753
subst 43727 43728 43527 43729 43754
refl 495
law 43756
subst 43726 494 43527 43755 43757
subst 43526 43690 43529 43724 43758
subst 43526 43529 43522 43689 43759
subst 43525 495 43522 43760 43757
+ 43521 51
+ 9291 2197
+ 43535 43763
+ 43764 51
= 43765 1
+ 51 43520
+ 43519 43767
+ 43535 319
+ 51 43544
= 43769 43770
* 17 42345
+ 43772 8
+ 43772 1
+ 5 43774
= 43773 43775
all 43776
spec 34 43519 4201
spec 43777 51 43778
spec 43771 43520 43779
+ 43520 51
+ 43519 43781
+ 43763 51
+ 43535 43783
= 43784 43544
= 43783 1
+ 1379 43527
+ 9291 319
= 43788 43559
spec 43551 51 43552
spec 43789 9383 43790
+ 1379 43728
+ 9291 43731
= 43793 9310
refl 43792
law 43795
subst 43794 43728 43527 43729 43796
+ 43763 1
+ 9291 43576
= 43798 43799
+ 2192 5
+ 43801 1
= 43802 43548
all 43803
spec 23 1379 4201
spec 43804 9383 43805
spec 43800 51 43806
subst 43786 43792 43787 43797 43807
subst 43786 43787 43767 43791 43808
refl 43782
law 43810
subst 43785 43781 43767 43809 43811
+ 43764 1
+ 43535 43798
= 43813 43814
+ 43772 5
+ 43816 1
= 43817 43773
all 43818
spec 23 43519 4201
spec 43819 43520 43820
spec 43815 51 43821
subst 43766 43782 43768 43812 43822
subst 43766 43768 43522 43780 43823
s 43521
= 1 43765
+ 43521 0
s 43827
+ 43764 0
s 43829
= 43830 208
add0 43521
law 43832
refl 43828
law 43834
subst 43831 43827 43521 43833 43835
addS 43521 0
law 43837
subst 43766 43828 43825 43836 43838
refl 43762
law 43840
subst 43826 43762 43825 43839 43841
= 43516 208
= 43515 1
+ 9429 5
+ 1 43845
* 17 43846
+ 28954 17
+ 5 43848
* 127 43849
= 43850 1
* 17 43845
+ 70 43852
* 127 43848
+ 163 43854
= 43855 1
+ 1379 43852
+ 9291 43854
= 43858 9310
= 43854 1
* 17 9429
+ 43861 69
* 127 28954
+ 43863 436
= 43864 1
+ 43519 69
+ 43535 436
= 43867 43544
refl 43866
law 43869
subst 43868 69 9383 10044 43870
+ 1 436
= 43864 43872
= 43863 1
* 17 9383
* 1 43875
* 5 42958
= 43877 59
= 42958 1
* 9383 17
spec 10036 17 10039
* 69 17
= 42964 1058
refl 43882
law 43884
subst 43883 69 9383 10044 43885
= 1 42964
spec 10050 17 10051
subst 43887 43882 43875 43888 43885
subst 43879 43882 43880 43886 43889
subst 43879 43880 43518 43881 43890
refl 43876
law 43892
subst 43878 43875 43518 43891 43893
* 1379 9383
spec 9977 9383 9978
* 70 9383
* 163 2197
= 43898 28957
refl 43897
law 43900
subst 43899 70 1379 9314 43901
= 1 43898
spec 9989 9383 9995
subst 43903 43897 43861 43904 43901
subst 43874 43897 43895 43902 43905
subst 43874 43895 43876 43896 43906
subst 43874 43876 43519 43894 43907
refl 43862
law 43909
subst 43873 43861 43519 43908 43910
subst 43865 43866 43533 43871 43911
+ 28954 1
* 127 43913
+ 43863 341
= 43914 43915
spec 9327 9429 9328
spec 43916 5 43917
subst 43860 43862 43533 43912 43918
refl 43857
law 43920
subst 43859 43852 43533 43919 43921
+ 1 43854
= 43855 43923
refl 43853
law 43925
subst 43924 70 1379 9314 43926
subst 43856 43857 43539 43922 43927
spec 6615 43845 9329
subst 43851 43853 43539 43928 43929
subst 43851 43539 43521 43554 43930
= 43515 341
= 43514 1
+ 43845 1
+ 43848 5
= 43935 1
+ 9429 13
+ 28954 8
+ 5 43913
= 43938 43939
* 17 9863
+ 43941 8
+ 43941 1
+ 5 43943
= 43942 43944
all 43945
spec 34 9429 4201
spec 43946 1 43947
spec 43940 5 43948
+ 9429 8
+ 28954 18
= 43951 43913
refl 43950
law 43953
subst 43952 8 13 26091 43954
+ 43848 1
+ 28954 25
= 43956 43957
+ 43941 5
+ 43959 1
= 43960 43942
all 43961
spec 23 9429 4201
spec 43962 5 43963
spec 43958 1 43964
subst 43936 43950 43937 43955 43965
subst 43936 43937 43846 43949 43966
= 43514 13
= 43513 1
* 5 43528
* 17 35429
= 43971 1
+ 5 9429
spec 6399 9429 6400
* 5 1379
+ 3817 43975
* 17 9291
+ 6594 43977
= 43978 1
+ 5 43975
+ 17 43977
= 43981 25
= 43977 1
* 64 17
spec 28965 17 28966
* 59 17
* 69 127
= 43987 1058
refl 43986
law 43989
subst 43988 59 64 23963 43990
= 1 43987
spec 84 17 28976
subst 43992 43986 43975 43993 43990
subst 43983 43986 43984 43991 43994
subst 43983 43984 9429 43985 43995
refl 43980
law 43997
subst 43982 43975 9429 43996 43998
+ 1 43977
= 43978 44000
refl 43976
law 44002
subst 44001 3817 5 6625 44003
subst 43979 43980 43973 43999 44004
spec 6632 1379 6633
subst 43972 43976 43973 44005 44006
subst 43972 43973 43845 43974 44007
= 43513 70
refl 490
law 44010
subst 44009 489 43528 43721 44011
subst 43969 43970 43845 44008 44012
refl 491
law 44014
subst 43968 490 43845 44013 44015
subst 43933 43934 43846 43967 44016
refl 492
law 44018
subst 43932 491 43846 44017 44019
subst 43844 43847 43521 43931 44020
refl 493
law 44022
subst 43843 492 43521 44021 44023
subst 43517 43825 43762 43842 44024
subst 43517 43762 43522 43824 44025
subst 43517 43522 495 43761 44026
gen 44027
gen 44028
gen 44029
mp 499 43512 44030
intro 44031
* 38613 5
* 39220 1
s 44034
= 44033 44035
imp 44036 89
all 44037
imp 44038 89
imp 44039 89
all 44040
imp 44041 89
= 58 282
imp 44043 89
all 44044
spec 39942 208 4201
spec 323 1 4201
mp 323 44046 44047
spec 13071 127 13077
+ 208 5
= 44050 17
spec 508 5 4201
+ 6 17
= 44053 1
+ 51 13
+ 183 5
= 1 44056
= 44056 1
+ 4970 5
= 44059 1
+ 51 18
= 44061 319
refl 5083
law 44063
subst 44062 8 13 26091 44064
spec 11312 1 11313
subst 44060 5083 44055 44065 44066
= 44056 13
refl 7
law 44069
subst 44068 6 3960 6879 44070
subst 44058 5082 44055 44067 44071
subst 44057 7 44055 44072 44070
+ 319 5
spec 5084 5 34203
= 44053 42
refl 44050
law 44077
subst 44076 208 319 6321 44078
subst 44054 44074 44055 44075 44079
subst 44054 44055 7 44073 44080
subst 44054 7 17 4201 44081
mp 44051 44052 44082
intro 44083
mp 510 44049 44084
mp 33318 44085 4201
mp 2036 44048 44086
* 40084 5
s 43435
= 44088 44089
imp 44090 89
all 44091
imp 44092 89
imp 44093 89
all 44094
imp 44095 89
* 38613 1
* 38612 38612
* 38612 44098
s 44099
= 44097 44100
imp 44101 89
all 44102
= 319 38612
imp 44104 89
all 44105
imp 44106 89
spec 434 467 4201
= 319 655
imp 44109 89
all 44110
imp 44111 89
imp 332 44112
imp 11836 44113
spec 339 183 4201
spec 44114 282 44115
mp 11832 44116 41367
mp 12063 44117 4201
mp 44107 44108 44118
* 650 777
s 44120
* 44121 5
s 43420
= 44122 44123
imp 44124 89
all 44125
imp 44126 89
imp 44127 89
all 44128
imp 44129 89
* 648 40083
* 33583 44131
+ 44132 5
* 40084 44133
= 44134 44089
imp 44135 89
all 44136
imp 44137 89
* 386 38612
* 3836 44139
+ 44140 1
spec 44128 44141 4201
* 38613 44141
* 39220 44140
s 44144
= 44143 44145
spec 44136 44140 4201
= 44134 1
* 38613 44140
+ 44149 44097
* 40084 44132
+ 44151 44088
= 44152 1
+ 44149 44100
* 40083 40083
* 40083 44155
s 44156
+ 44151 44157
= 44158 1
* 600 44140
s 44160
+ 44149 44161
* 39158 44132
s 44163
+ 44151 44164
= 44165 1
+ 38613 600
* 44167 44140
s 44168
+ 40084 39158
* 44170 44132
s 44171
* 1 44132
s 44173
= 44172 44174
= 1 39249
= 39249 1
+ 386 183
* 44178 599
s 44179
+ 648 386
* 44181 606
s 44182
= 44183 1
+ 38612 600
s 44185
= 1 44170
+ 40084 1
+ 40083 1
s 44189
= 44188 44190
spec 11 38612 4201
spec 44191 600 44192
refl 44167
law 44194
subst 44187 44167 44186 44193 44195
= 44183 208
* 44181 1
+ 658 391
= 44198 44199
+ 650 5
* 44201 1
+ 40663 59
= 44202 44203
all 44204
spec 80 386 4201
spec 44205 183 44206
spec 44200 599 44207
refl 44180
law 44209
subst 44197 44179 44185 44208 44210
subst 44184 44186 44167 44196 44211
s 19088
= 39249 44213
+ 386 17
s 44215
= 1 44181
addS 386 17
law 44218
refl 44178
law 44220
subst 44217 44178 44216 44219 44221
= 650 208
+ 648 127
= 1 44224
refl 44215
law 44226
subst 44225 44215 142 4201 44227
refl 648
law 44229
subst 44223 142 44215 44228 44230
subst 41923 44216 44178 44222 44231
refl 39220
law 44233
subst 44214 648 44178 44232 44234
subst 44177 44180 44167 44212 44235
subst 44176 39220 44167 44236 44234
refl 44169
law 44238
subst 44175 44167 39220 44237 44239
+ 44149 44160
s 44241
+ 44151 44163
s 44243
= 44244 208
= 1 44171
* 44170 1
* 40084 1
* 39158 1
+ 44248 44249
= 44247 44250
+ 44121 5
* 44252 1
* 44121 1
+ 44254 59
= 44253 44255
all 44256
spec 80 38613 4201
spec 44257 600 44258
spec 44251 44140 44259
refl 44168
law 44261
subst 44246 44168 44241 44260 44262
refl 44242
law 44264
subst 44245 44241 44168 44263 44265
addS 44149 44160
law 44267
subst 44166 44242 44169 44266 44268
subst 44166 44169 44145 44240 44269
+ 44151 208
= 44158 44271
= 1 44163
= 44163 1
* 183 3836
* 599 44139
* 44275 44276
* 606 44131
* 1 44278
= 44279 44156
* 386 33583
= 1 44281
= 44281 1
* 386 30840
* 648 33574
= 44285 658
refl 44284
law 44287
subst 44286 30840 599 4201 44288
+ 28954 9291
+ 9383 44290
+ 5 44291
= 1 44285
= 44285 1
+ 5 9383
* 5148 44295
* 35576 42327
= 44297 1
+ 44295 44290
+ 42327 1
+ 17 43576
= 44300 44301
spec 6409 9383 6410
spec 44302 44290 44303
* 51 44295
* 127 44295
+ 44305 44306
* 51 42327
* 142 42327
+ 44308 44309
= 44310 1
+ 44295 44306
+ 42327 44309
= 44313 44300
= 44309 1
+ 9291 28954
spec 35435 28954 35436
* 127 9383
+ 163 44318
* 142 2197
+ 161 44320
= 44321 1
+ 9291 44318
+ 2192 44320
= 44324 35433
= 44320 1
* 5 436
* 17 2068
= 44328 70
refl 44327
law 44330
subst 44329 436 2197 10165 44331
* 9291 17
spec 29023 17 29024
* 163 17
* 161 127
= 44336 1058
refl 44335
law 44338
subst 44337 163 9291 35439 44339
= 1 44336
spec 36456 17 36457
subst 44341 44335 44318 44342 44339
subst 44326 44335 44333 44340 44343
subst 44326 44333 44327 44334 44344
subst 44326 44327 28954 44332 44345
refl 44323
law 44347
subst 44325 44318 28954 44346 44348
+ 1 44320
= 44321 44350
refl 44319
law 44352
subst 44351 163 9291 35439 44353
subst 44322 44323 44316 44349 44354
* 142 25
+ 161 1428
= 44356 44357
spec 20897 5 20898
spec 44358 9383 44359
subst 44315 44319 44316 44355 44360
subst 44315 44316 44290 44317 44361
refl 44312
law 44363
subst 44314 44306 44290 44362 44364
+ 1 44309
= 44310 44366
= 44308 1
+ 248 9410
+ 6421 43035
= 44370 1
+ 5 9410
+ 17 43035
= 44373 25
spec 56 9383 4201
refl 44372
law 44376
subst 44374 9410 9383 44375 44377
+ 1 43035
= 44370 44379
refl 44369
law 44381
subst 44380 248 5 6427 44382
subst 44371 44372 44295 44378 44383
spec 6807 9383 6808
subst 44368 44369 44295 44384 44385
refl 44307
law 44387
subst 44367 44305 44295 44386 44388
subst 44311 44312 44299 44365 44389
spec 35596 44295 35597
subst 44298 44307 44299 44390 44391
subst 44298 44299 44292 44304 44392
* 5148 30840
* 35576 33574
= 44395 35594
= 33574 1
* 4970 5
* 5148 17
= 44399 1
+ 248 69
+ 6421 436
= 44402 1
+ 5 69
+ 17 436
= 44405 25
refl 44404
law 44407
subst 44406 69 9383 10044 44408
= 44402 43872
refl 44401
law 44411
subst 44410 248 5 6427 44412
subst 44403 44404 44295 44409 44413
= 43121 43124
spec 5967 17 5968
spec 44415 5 44416
subst 44400 44401 44295 44414 44417
= 33574 1379
refl 30840
law 44420
subst 44419 183 4970 28283 44421
subst 44397 44398 44295 44418 44422
refl 44394
law 44424
subst 44396 30840 44295 44423 44425
* 1 33574
= 44285 44427
subst 44428 386 5148 35617 44288
subst 44294 44394 44296 44426 44429
subst 44294 44296 44292 44393 44430
subst 44293 44284 44292 44431 44288
* 4970 35572
+ 17 2192
* 5148 44434
= 44435 1
+ 9383 28954
+ 35572 44437
+ 2197 43941
+ 44434 44439
= 44440 1
+ 9291 44437
+ 5 44442
+ 2192 44439
+ 17 44444
= 44445 25
= 44444 1
+ 9383 44316
+ 2192 43941
+ 2197 44449
= 44450 43576
refl 44448
law 44452
subst 44451 44316 44290 44317 44453
+ 2192 43576
+ 2197 35433
= 44455 44456
+ 884 8
+ 5 10069
= 44458 44459
all 44460
spec 34 9291 4201
spec 44461 9383 44462
spec 44457 28954 44463
subst 44447 44448 44291 44454 44464
refl 44443
law 44466
subst 44446 44442 44291 44465 44467
+ 44434 1
+ 17 35433
= 44469 44470
spec 6409 9291 6410
spec 44471 44437 44472
subst 44441 44443 44292 44468 44473
* 51 35572
* 17 35572
+ 44475 44476
* 51 44434
* 127 44434
+ 44478 44479
= 44480 1
+ 35572 44476
+ 44434 44479
= 44483 44469
= 44479 1
+ 69 43977
* 127 2192
+ 436 44487
= 44488 1
+ 9383 43977
+ 2197 44487
= 44491 43576
= 44487 1
* 9383 127
spec 10036 127 10039
* 436 142
= 44496 10162
refl 43987
law 44498
subst 44497 69 9383 10044 44499
= 1 44496
spec 10050 127 10051
subst 44501 43987 43977 44502 44499
subst 44493 43987 44494 44500 44503
subst 44493 44494 28954 44495 44504
refl 44490
law 44506
subst 44492 43977 28954 44505 44507
+ 1 44487
= 44488 44509
refl 44486
law 44511
subst 44510 69 9383 10044 44512
subst 44489 44490 44437 44508 44513
* 127 25
+ 436 341
= 44515 44516
spec 9327 5 9328
spec 44517 9291 44518
subst 44485 44486 44437 44514 44519
refl 44482
law 44521
subst 44484 44476 44437 44520 44522
+ 1 44479
= 44480 44524
= 44478 1
+ 248 9340
* 51 2192
+ 6421 44528
= 44529 1
+ 5 9340
+ 17 44528
= 44532 25
spec 56 9291 4201
refl 44531
law 44535
subst 44533 9340 9291 44534 44536
+ 1 44528
= 44529 44538
refl 44527
law 44540
subst 44539 248 5 6427 44541
subst 44530 44531 35572 44537 44542
spec 6807 9291 6808
subst 44526 44527 35572 44543 44544
refl 44477
law 44546
subst 44525 44475 35572 44545 44547
subst 44481 44482 44438 44523 44548
spec 44415 35572 44416
subst 44436 44477 44438 44549 44550
subst 44436 44438 44292 44474 44551
* 4970 3836
* 5148 33583
= 44554 43121
refl 44553
law 44556
subst 44555 3836 35572 35621 44557
* 1 33583
= 44281 44559
refl 44275
law 44561
subst 44560 183 4970 28283 44562
subst 44283 44553 44433 44558 44563
subst 44283 44433 44292 44552 44564
subst 44283 44292 44284 44432 44565
subst 44283 44284 38612 44289 44566
subst 44282 44275 38612 44567 44562
* 40083 1
= 44569 44156
= 1 44278
= 44278 1
* 599 386
* 44573 38612
* 606 648
* 44575 40083
* 1 40083
= 44576 44577
spec 19089 386 19090
refl 44574
law 44580
subst 44578 44573 38612 44579 44581
= 1 44576
* 44575 1
* 606 658
= 44584 44585
spec 31503 386 31504
spec 44586 38612 44587
subst 44583 44574 44276 44588 44581
subst 44572 44574 44098 44582 44589
refl 44276
law 44591
subst 44571 44276 44098 44590 44592
refl 44099
law 44594
subst 44570 44098 44276 44593 44595
subst 44280 38612 44275 44568 44596
* 33583 1
* 39158 44598
* 44281 2337
= 44599 44600
* 39204 59
* 655 3086
= 44602 44603
all 44604
* 2964 59
* 1031 70
= 44606 44607
all 44608
all 44609
spec 442 183 4201
spec 44610 599 44611
spec 44605 3836 44612
spec 44601 44139 44613
subst 44274 44277 44099 44597 44614
refl 44160
law 44616
subst 44273 44160 44099 44615 44617
refl 44154
law 44619
subst 44272 44099 44160 44618 44620
subst 44159 44162 44145 44270 44621
+ 44151 1
= 44152 44623
refl 44150
law 44625
subst 44624 44097 44100 4201 44626
subst 44153 44154 44145 44622 44627
+ 44132 1
* 40084 44629
+ 44151 44248
= 44630 44631
* 44121 8
+ 44122 44254
= 44633 44634
all 44635
spec 74 38613 4201
spec 44636 44140 44637
spec 44632 1 44638
subst 44148 44150 44145 44628 44639
mp 44146 44147 44640
intro 44641
mp 44138 44142 44642
intro 44643
mp 44130 4201 44644
intro 44645
gen 44646
mp 44103 44119 44647
intro 44648
dne 44649
mp 44096 4201 44650
intro 44651
gen 44652
mp 44045 44087 44653
intro 44654
dne 44655
mp 44042 4201 44656
intro 44657
gen 44658
mp 465 4201 44659
intro 44660
dne 44661
intro 44662
intro 44663
intro 44664
intro 44665
gen 44666
gen 44667
gen 44668
gen 44669
mp 488 44032 44670
intro 44671
* 2068 69
= 44673 1
* 127 83
* 127 69
* 142 44676
= 44677 1
* 127 28964
* 161 163
= 1 44680
spec 36456 70 36457
refl 438
law 44683
subst 44681 438 44679 44682 44684
= 44677 1428
= 44676 1
* 17 163
= 1 44688
= 44688 1
= 44688 70
refl 28964
law 44692
subst 44691 70 1379 9314 44693
subst 44690 43975 9429 43996 44694
subst 44689 28964 9429 44695 44693
* 17 64
= 44318 1
= 44327 59
refl 2436
law 44700
subst 44699 69 9383 10044 44701
* 1379 5
spec 9977 5 9978
* 70 5
= 44335 1379
refl 44705
law 44707
subst 44706 70 1379 9314 44708
= 1 44335
spec 9989 5 9995
subst 44710 44705 44697 44711 44708
subst 44698 44705 44703 44709 44712
subst 44698 44703 2436 44704 44713
subst 44698 2436 9429 44702 44714
= 44676 341
refl 83
law 44717
subst 44716 59 64 23963 44718
subst 44687 44697 9429 44715 44719
subst 44687 9429 28964 44696 44720
refl 44675
law 44722
subst 44686 83 28964 44721 44723
subst 44678 44679 438 44685 44724
spec 42972 59 42973
subst 44674 44675 438 44725 44726
gen 44727
gen 44728
gen 44729
gen 44730
mp 443 44672 44731
intro 44732
* 17 1727
s 44734
= 30843 44735
imp 44736 89
all 44737
imp 44738 89
s 59
* 6 44740
= 44741 429
spec 44737 44740 4201
s 64
* 208 44744
* 1 6277
s 44746
= 44745 44747
* 6 5
s 44749
* 34098 44750
= 44751 1
+ 6277 44746
+ 6277 44753
+ 6277 44754
+ 1 44755
+ 1 44756
+ 1 44757
+ 51 44758
+ 51 44759
* 208 33534
s 44761
* 6 1598
s 44763
= 1 44764
= 44764 1
+ 44759 51
+ 427 428
+ 427 44768
+ 427 44769
+ 5 44770
+ 5 44771
+ 5 44772
+ 51 44773
+ 44774 51
= 44775 1
+ 44758 51
+ 51 44777
+ 44773 51
+ 51 44779
= 44780 319
= 44779 1
+ 51 44757
+ 1 44783
spec 10846 44757 10848
+ 44757 51
+ 1 44786
+ 44772 51
+ 5 44788
= 44789 8
= 44788 1
+ 51 44756
+ 1 44792
spec 10846 44756 10848
+ 44756 51
+ 1 44795
+ 44771 51
+ 5 44797
= 44798 8
= 44797 1
+ 51 44755
+ 1 44801
spec 10846 44755 10848
+ 44755 51
+ 1 44804
+ 44770 51
+ 5 44806
= 44807 8
= 44806 1
+ 51 44754
+ 6277 44810
+ 427 319
= 44812 34288
spec 34279 51 34280
spec 44813 44754 44814
+ 44754 51
+ 6277 44816
+ 44769 51
+ 427 44818
= 44819 1604
= 44818 1
+ 51 44753
+ 6277 44822
spec 44813 44753 44814
+ 44753 51
+ 6277 44825
+ 44768 51
+ 427 44827
= 44828 1604
= 44827 1
+ 51 44746
+ 6277 44831
spec 44813 44746 44814
+ 44746 51
+ 6277 44834
+ 428 51
+ 427 44836
= 44837 1604
+ 428 1
+ 1 428
= 44839 44840
spec 15 44746 4201
spec 44841 51 44842
refl 44835
law 44844
subst 44838 44834 44831 44843 44845
+ 44768 1
+ 427 44839
= 44847 44848
spec 26118 44746 26119
spec 44849 51 44850
subst 44830 44835 44832 44846 44851
subst 44830 44832 44822 44833 44852
refl 44826
law 44854
subst 44829 44825 44822 44853 44855
+ 44769 1
+ 427 44847
= 44857 44858
spec 26118 44753 26119
spec 44859 51 44860
subst 44821 44826 44823 44856 44861
subst 44821 44823 44810 44824 44862
refl 44817
law 44864
subst 44820 44816 44810 44863 44865
+ 44770 1
+ 427 44857
= 44867 44868
spec 26118 44754 26119
spec 44869 51 44870
subst 44809 44817 44811 44866 44871
subst 44809 44811 44801 44815 44872
refl 44805
law 44874
subst 44808 44804 44801 44873 44875
+ 44771 1
+ 5 44867
= 44877 44878
spec 22 44755 6916
spec 44879 51 44880
subst 44800 44805 44802 44876 44881
subst 44800 44802 44792 44803 44882
refl 44796
law 44884
subst 44799 44795 44792 44883 44885
+ 44772 1
+ 5 44877
= 44887 44888
spec 22 44756 6916
spec 44889 51 44890
subst 44791 44796 44793 44886 44891
subst 44791 44793 44783 44794 44892
refl 44787
law 44894
subst 44790 44786 44783 44893 44895
+ 44773 1
+ 5 44887
= 44897 44898
spec 22 44757 6916
spec 44899 51 44900
subst 44782 44787 44784 44896 44901
subst 44782 44784 44759 44785 44902
refl 44778
law 44904
subst 44781 44777 44759 44903 44905
+ 44774 1
+ 51 44897
= 44907 44908
spec 5085 44758 5086
spec 44909 51 44910
subst 44776 44778 44760 44906 44911
s 44759
= 1 44775
+ 44759 0
s 44915
+ 44774 0
s 44917
= 44918 208
add0 44759
law 44920
refl 44916
law 44922
subst 44919 44915 44759 44921 44923
addS 44759 0
law 44925
subst 44776 44916 44913 44924 44926
refl 44767
law 44928
subst 44914 44767 44913 44927 44929
= 44764 208
= 44763 1
* 319 34197
+ 5 6703
+ 51 44934
* 3960 44935
= 44936 1
+ 1 44754
+ 34197 44938
+ 5 44769
+ 44935 44940
= 44941 1
+ 34196 44938
+ 51 44943
+ 44934 44940
+ 51 44945
= 44946 319
= 44945 1
+ 6278 44938
+ 1 44949
+ 6703 44940
+ 5 44951
= 44952 8
= 44951 1
+ 6277 44938
+ 1 44955
+ 427 44940
+ 5 44957
= 44958 8
spec 34276 44754 34281
refl 44956
law 44961
subst 44959 44955 44756 44960 44962
+ 6703 1
= 44964 34275
spec 22 6277 6916
spec 44965 44938 44966
subst 44954 44956 44757 44963 44967
refl 44950
law 44969
subst 44953 44949 44757 44968 44970
+ 44934 1
+ 5 44964
= 44972 44973
spec 22 6278 6916
spec 44974 44938 44975
subst 44948 44950 44758 44971 44976
refl 44944
law 44978
subst 44947 44943 44758 44977 44979
+ 44935 1
+ 51 44972
= 44981 44982
spec 5085 34196 5086
spec 44983 44938 44984
subst 44942 44944 44759 44980 44985
* 51 34197
* 1 34197
+ 44987 44988
* 51 44935
* 5 44935
+ 44990 44991
= 44992 1
+ 34197 44988
+ 44935 44991
= 44995 44981
= 44991 1
* 1 34196
+ 52 44998
* 5 44934
+ 3817 45000
= 45001 1
+ 1 44998
+ 5 45000
= 45004 8
= 45000 1
* 1 6278
+ 6277 45007
* 5 6703
+ 427 45009
= 45010 1604
spec 26079 6277 26080
refl 45008
law 45013
subst 45011 45007 44753 45012 45014
spec 26079 6278 26080
subst 45006 45008 44754 45015 45016
refl 45003
law 45018
subst 45005 44998 44754 45017 45019
+ 1 45000
= 45001 45021
refl 44999
law 45023
subst 45022 52 1 6288 45024
subst 45002 45003 44938 45020 45025
spec 6294 34196 6296
subst 44997 44999 44938 45026 45027
refl 44994
law 45029
subst 44996 44988 44938 45028 45030
+ 1 44991
= 44992 45032
= 44990 1
* 51 34196
+ 1584 45035
* 51 44934
+ 1584 45037
= 45038 1
+ 51 45035
+ 51 45037
= 45041 319
= 45037 1
* 51 6278
+ 55 45044
+ 248 6735
= 45046 1
+ 1 45044
+ 5 6735
= 45049 8
= 6735 1
* 51 6277
+ 55 45052
= 6788 1
+ 1 45052
= 6792 8
spec 56 6277 4201
refl 45055
law 45058
subst 45056 45052 6277 45057 45059
+ 1 6787
= 6788 45061
refl 45053
law 45063
subst 45062 55 1 6953 45064
subst 45054 45055 6278 45060 45065
spec 5946 6277 6963
subst 45051 45053 6278 45066 45067
refl 45048
law 45069
subst 45050 45044 6278 45068 45070
+ 1 6735
= 45046 45072
refl 45045
law 45074
subst 45073 55 1 6953 45075
subst 45047 45048 34196 45071 45076
spec 5946 6278 6963
subst 45043 45045 34196 45077 45078
refl 45040
law 45080
subst 45042 45035 34196 45079 45081
+ 1 45037
= 45038 45083
refl 45036
law 45085
subst 45084 1584 51 5931 45086
subst 45039 45040 34197 45082 45087
spec 5943 34196 5949
subst 45034 45036 34197 45088 45089
refl 44989
law 45091
subst 45033 44987 34197 45090 45092
subst 44993 44994 44939 45031 45093
spec 5966 34197 34234
subst 44937 44989 44939 45094 45095
subst 44937 44939 44759 44986 45096
* 319 33534
* 3960 1598
= 45099 5964
refl 45098
law 45101
subst 45100 33534 34197 34250 45102
* 1 1598
= 44763 45104
refl 44761
law 45106
subst 45105 208 319 6321 45107
subst 44932 45098 44933 45103 45108
subst 44932 44933 44759 45097 45109
refl 44762
law 45111
subst 44931 44761 44759 45110 45112
subst 44766 44913 44767 44930 45113
subst 44766 44767 44760 44912 45114
subst 44765 44762 44760 45115 45112
+ 51 6278
* 5080 45117
+ 51 3960
+ 51 6703
* 45119 45120
= 45121 1
+ 1 44938
+ 51 45123
+ 45117 45124
+ 5 44940
+ 51 45126
+ 45120 45127
= 45128 1
+ 6278 45124
+ 51 45130
+ 6703 45127
+ 51 45132
= 45133 319
= 45132 1
+ 6277 45124
+ 1 45136
+ 427 45127
+ 5 45138
= 45139 8
= 45138 1
+ 6277 45123
+ 51 45142
+ 427 45126
+ 51 45144
= 45145 319
= 45144 1
spec 34276 44938 34281
subst 45147 44956 44757 44963 45148
refl 45143
law 45150
subst 45146 45142 44757 45149 45151
spec 44813 45123 44814
subst 45141 45143 44783 45152 45153
refl 45137
law 45155
subst 45140 45136 44783 45154 45156
spec 44965 45124 44966
subst 45135 45137 44784 45157 45158
subst 45135 44784 44759 44785 45159
refl 45131
law 45161
subst 45134 45130 44759 45160 45162
+ 45120 1
+ 51 44964
= 45164 45165
spec 5085 6278 5086
spec 45166 45124 45167
subst 45129 45131 44760 45163 45168
* 51 45117
* 319 45117
+ 45170 45171
* 51 45120
* 3960 45120
+ 45173 45174
= 45175 1
+ 45117 45171
+ 45120 45174
= 45178 45164
= 45174 1
+ 1 44753
+ 45117 45181
+ 5 44768
+ 45120 45183
= 45184 1
+ 6278 45181
+ 51 45186
+ 6703 45183
+ 51 45188
= 45189 319
= 45188 1
+ 6277 45181
+ 1 45192
+ 427 45183
+ 5 45194
= 45195 8
spec 34276 44753 34281
refl 45193
law 45198
subst 45196 45192 44938 45197 45199
spec 44965 45181 44966
subst 45191 45193 45123 45200 45201
refl 45187
law 45203
subst 45190 45186 45123 45202 45204
spec 45166 45181 45167
subst 45185 45187 45124 45205 45206
* 1 45117
+ 45170 45208
* 5 45120
+ 45173 45210
= 45211 1
+ 45117 45208
+ 45120 45210
= 45214 45164
= 45210 1
+ 52 45007
+ 3817 45009
= 45218 1
+ 1 45007
+ 5 45009
= 45221 8
refl 45220
law 45223
subst 45222 45007 44753 45012 45224
+ 1 45009
= 45218 45226
refl 45217
law 45228
subst 45227 52 1 6288 45229
subst 45219 45220 45181 45225 45230
spec 6294 6278 6296
subst 45216 45217 45181 45231 45232
refl 45213
law 45234
subst 45215 45208 45181 45233 45235
+ 1 45210
= 45211 45237
= 45173 1
+ 1584 45044
+ 1584 6735
= 45241 1
+ 51 45044
+ 51 6735
= 45244 319
refl 45243
law 45246
subst 45245 45044 6278 45068 45247
= 45241 45072
refl 45240
law 45250
subst 45249 1584 51 5931 45251
subst 45242 45243 45117 45248 45252
spec 5943 6278 5949
subst 45239 45240 45117 45253 45254
refl 45209
law 45256
subst 45238 45170 45117 45255 45257
subst 45212 45213 45182 45236 45258
spec 5966 45117 34234
subst 45180 45209 45182 45259 45260
subst 45180 45182 45124 45207 45261
refl 45177
law 45263
subst 45179 45171 45124 45262 45264
+ 1 45174
= 45175 45266
refl 45172
law 45268
subst 45267 45170 45117 45255 45269
subst 45176 45177 45125 45265 45270
* 45119 1
+ 55 5964
= 45272 45273
spec 5967 319 5968
spec 45274 45117 45275
subst 45122 45172 45125 45271 45276
subst 45122 45125 44760 45169 45277
* 208 1
s 45279
* 5080 45280
* 45119 44750
= 45282 45272
= 44750 1
+ 6278 51
+ 6703 51
= 45286 1
+ 1 34252
spec 10846 6277 10848
+ 1 34295
+ 5 34297
= 45291 8
refl 45290
law 45293
subst 45292 34295 34252 34296 45294
spec 44965 51 44966
subst 45287 45290 45288 45295 45296
subst 45287 45288 45117 45289 45297
s 6278
= 1 45286
+ 6278 0
s 45301
+ 6703 0
s 45303
= 45304 208
add0 6278
law 45306
refl 45302
law 45308
subst 45305 45301 6278 45307 45309
addS 6278 0
law 45311
subst 45287 45302 45299 45310 45312
refl 45285
law 45314
subst 45300 45285 45299 45313 45315
= 44750 208
= 44749 1
* 319 1
* 3960 5
= 45320 1
+ 55 6277
+ 248 427
= 45323 6286
refl 45322
law 45325
subst 45324 55 1 6953 45326
spec 5966 1 34234
subst 45321 45322 6278 45327 45328
= 44749 64
refl 45279
law 45331
subst 45330 208 319 6321 45332
subst 45318 45319 6278 45329 45333
refl 45280
law 45335
subst 45317 45279 6278 45334 45336
subst 45284 45299 45285 45316 45337
subst 45284 45285 45117 45298 45338
refl 45281
law 45340
subst 45283 45280 45117 45339 45341
* 1 44750
= 44751 45343
s 208
= 34098 1
+ 319 51
+ 3960 51
= 45348 1
+ 51 6274
+ 51 4144
= 45351 319
refl 45350
law 45353
subst 45352 6274 319 6302 45354
spec 5084 51 34203
subst 45349 45350 5080 45355 45356
s 319
= 1 45348
+ 319 0
s 45360
+ 3960 0
s 45362
= 45363 208
add0 319
law 45365
refl 45361
law 45367
subst 45364 45360 319 45366 45368
addS 319 0
law 45370
subst 45349 45361 45358 45369 45371
refl 45347
law 45373
subst 45359 45347 45358 45372 45374
= 34098 208
refl 45345
law 45377
subst 45376 208 319 6321 45378
subst 45346 45358 45347 45375 45379
subst 45346 45347 5080 45357 45380
* 45345 45280
refl 45382
law 45383
subst 45344 45345 5080 45381 45384
subst 44752 45281 45118 45342 45385
subst 44752 45118 44760 45278 45386
subst 44752 44760 44762 45116 45387
subst 44748 208 5 32718 45388
mp 44742 44743 45389
intro 45390
mp 44739 4201 45391
intro 45392
gen 45393
mp 211 32711 45394
intro 45395
dne 45396
intro 45397
gen 45398
mp 435 44733 45399
intro 45400
spec 213 1 4201
mp 207 45402 31095
intro 45403
gen 45404
mp 426 45401 45405
intro 45406
imp 413 89
all 45408
= 40465 17
imp 45410 89
all 45411
imp 45412 89
imp 45413 89
imp 703 45414
imp 45415 89
imp 45416 89
all 45417
imp 45418 89
* 208 5
spec 403 45420 4201
spec 45419 17 45421
imp 711 89
all 45423
imp 45424 89
spec 45423 1 4201
imp 40472 711
* 468 1
+ 45428 5
= 45429 599
imp 45430 89
all 45431
imp 45432 89
imp 45433 89
imp 38344 45434
imp 45435 89
imp 45436 38353
all 45437
= 406 606
imp 45439 89
all 45440
imp 45441 89
imp 45442 89
imp 272 45443
imp 45444 89
= 606 274
imp 45446 89
all 45447
imp 45448 89
imp 45449 89
imp 272 45450
imp 45451 89
imp 45445 45452
all 45453
all 45454
spec 417 127 4201
spec 45455 17 45456
spec 45438 5 45457
spec 45427 1 45458
mp 413 45459 4201
mp 281 45426 45460
intro 45461
mp 45425 4201 45462
intro 45463
gen 45464
mp 45409 45422 45465
intro 45466
dne 45467
gen 45468
gen 45469
gen 45470
mp 424 45407 45471
intro 45472
mp 412 4201 40611
intro 45474
dne 45475
mp 272 4201 45476
mp 410 4201 4201
intro 45478
intro 45479
mp 412 4201 45480
intro 45481
dne 45482
spec 551 1 4201
= 1 40624
subst 45485 406 142 4201 40632
subst 12342 406 274 40633 45486
mp 275 45484 45487
intro 45488
mp 553 4201 45489
intro 45490
gen 45491
mp 409 45483 45492
intro 45493
dne 45494
mp 278 45477 45495
intro 45496
intro 45497
gen 45498
gen 45499
gen 45500
gen 45501
mp 418 45473 45502
intro 45503
= 392 183
imp 45505 89
all 45506
imp 45507 89
imp 45508 89
imp 390 45509
imp 45510 89
imp 45511 89
all 45512
imp 45513 89
imp 402 45514
all 45515
= 32723 0
imp 45517 89
all 45518
imp 45519 89
imp 45520 89
imp 32722 45521
imp 45522 89
imp 45523 89
all 45524
imp 45525 89
ind 402
+ 58 0
= 45528 0
imp 45529 89
all 45530
imp 45531 89
imp 45532 89
imp 323 45533
imp 45534 89
spec 45524 0 4201
mp 323 4201 44047
* 208 0
+ 45538 0
= 45539 0
spec 45530 0 4201
* 6 0
+ 45542 0
= 45543 1
mul0 208
law 45545
add0 45538
law 45547
subst 45544 45538 0 45546 45548
mp 45540 45541 45549
intro 45550
mp 45532 45537 45551
intro 45552
mp 45535 45536 45553
intro 45554
mp 45526 45527 45555
+ 658 5
= 45557 386
imp 45558 89
all 45559
imp 45560 89
imp 45561 89
imp 30133 45562
imp 45563 89
imp 45564 89
all 45565
imp 45566 89
mp 396 4201 4201
intro 45568
intro 45569
mp 398 4201 45570
intro 45571
dne 45572
+ 40663 5
= 45574 648
imp 45575 89
all 45576
imp 45577 89
imp 45578 89
imp 32749 45579
imp 45580 89
imp 45581 89
all 45582
imp 45583 89
= 6 386
imp 45585 89
= 34032 648
imp 45587 89
all 45588
imp 45589 89
+ 658 183
= 45591 386
imp 45592 89
all 45593
imp 45594 89
imp 45595 89
imp 45590 45596
imp 45597 89
spec 45582 6 4201
imp 6862 89
imp 45600 34128
imp 11431 45601
spec 225 6 4201
spec 45602 386 45603
mp 39832 45604 4201
mp 45586 45605 4201
mp 45590 4201 45606
+ 391 6
= 45608 183
spec 45593 1 4201
+ 655 183
= 45611 1
s 392
s 40654
= 45614 208
refl 45613
law 45616
subst 45615 392 17 4201 45617
addS 391 5
law 45619
subst 45612 45613 183 45618 45620
mp 45609 45610 45621
intro 45622
mp 45595 45607 45623
intro 45624
mp 45598 45599 45625
intro 45626
mp 45584 4201 45627
intro 45628
+ 658 0
= 45630 386
imp 45631 89
all 45632
imp 45633 89
imp 45634 89
imp 11836 45635
imp 45636 89
spec 45582 0 4201
spec 323 127 4201
mp 11836 4201 45639
* 386 208
+ 45641 0
= 45642 183
spec 45632 208 4201
+ 41070 0
= 45645 1
+ 391 386
= 40917 1
+ 64 1
+ 64 183
= 45649 45650
= 1 648
= 1 183
refl 6
law 45654
subst 45653 6 386 4201 45655
refl 386
law 45657
subst 45652 386 6 45656 45658
+ 58 6
refl 45660
law 45661
subst 45651 6 386 45659 45662
subst 45648 45608 183 45621 45663
mulS 386 1
law 45665
add0 45641
law 45667
subst 45646 45641 45647 45666 45668
subst 45646 45647 183 45664 45669
mp 45643 45644 45670
intro 45671
mp 45634 45640 45672
intro 45673
mp 45637 45638 45674
intro 45675
mp 45584 4201 45676
intro 45677
mp 45586 45629 45678
intro 45679
dne 45680
mp 45584 4201 45681
intro 45682
gen 45683
mp 395 45573 45684
intro 45685
dne 45686
intro 45687
mp 398 4201 40809
intro 45689
dne 45690
mp 390 45688 45691
mp 45567 4201 45692
intro 45693
gen 45694
mp 401 4201 45695
intro 45696
dne 45697
intro 45698
gen 45699
mp 45516 45556 45700
gen 45701
mp 404 45504 45702
intro 45703
imp 34133 371
imp 332 45705
all 45706
imp 45707 375
imp 45708 89
imp 45709 89
imp 332 45710
imp 45711 89
imp 45712 89
all 45713
imp 45714 89
imp 383 45715
all 45716
imp 1831 371
imp 332 45718
all 45719
imp 45720 215
imp 45721 89
imp 45722 89
imp 332 45723
imp 45724 89
imp 45725 89
all 45726
imp 45727 89
ind 383
= 59 183
imp 45730 89
all 45731
imp 45732 89
imp 1831 45733
imp 332 45734
all 45735
imp 117 89
imp 45736 45737
imp 45738 89
imp 45739 89
imp 323 45740
imp 45741 89
spec 45726 208 4201
= 319 0
imp 45744 89
all 45745
imp 45746 89
spec 196 0 4201
spec 11845 1 11846
spec 11844 0 45749
mp 332 45750 4201
mp 1831 45751 4201
mp 45747 45748 45752
intro 45753
dne 45754
intro 45755
intro 45756
gen 45757
mp 45736 4201 45758
mp 117 45759 40447
intro 45760
mp 45739 45537 45761
intro 45762
mp 45742 45743 45763
intro 45764
mp 45728 45729 45765
= 8 648
imp 45767 89
all 45768
imp 45769 89
imp 45770 371
imp 332 45771
all 45772
imp 45773 33349
imp 45774 89
imp 45775 89
imp 332 45776
imp 45777 89
imp 45778 89
all 45779
imp 45780 89
* 5 183
= 319 45782
imp 45783 89
all 45784
imp 45785 89
* 17 386
= 59 45787
imp 45788 89
all 45789
imp 45790 89
imp 34133 45791
imp 332 45792
all 45793
= 128 45782
imp 45795 89
all 45796
imp 45797 89
imp 45798 89
imp 45794 45799
imp 45800 89
imp 45801 89
imp 45786 45802
imp 45803 89
spec 45779 34244 4201
spec 338 6 27062
mp 332 45806 4201
spec 323 5 4201
mp 31115 45807 45808
mp 45786 4201 45809
imp 45653 89
spec 29518 183 29520
imp 451 503
imp 332 45813
spec 45814 1 4201
mp 332 45815 4201
spec 354 17 13619
spec 224 183 33643
mp 34133 45818 4201
mp 45811 45819 4201
mp 390 45817 45820
mp 367 45816 45821
mp 371 45812 45822
mp 45791 4201 45823
intro 45824
= 64 45782
spec 45789 5 4201
= 1379 45787
subst 1653 1 183 4201 6211
* 1 386
= 391 45830
spec 66 183 4201
spec 45831 5 45832
subst 45828 183 1 45829 45833
mp 45826 45827 45834
intro 45835
mp 45791 4201 45836
intro 45837
mp 45811 45825 45838
intro 45839
dne 45840
intro 45841
intro 45842
gen 45843
mp 45794 4201 45844
= 8 45782
imp 45846 89
all 45847
imp 45848 89
spec 33716 1 33717
spec 13162 34244 45850
mp 136 45851 4201
spec 362 1 4201
spec 361 6 45853
mp 31115 45854 45808
mp 45849 45852 45855
mp 45798 45845 45856
intro 45857
mp 45801 45810 45858
intro 45859
mp 45804 45805 45860
intro 45861
intro 45862
mp 136 4201 4201
intro 45864
intro 45865
mp 376 4201 45866
intro 45867
dne 45868
mp 136 45863 45869
intro 45870
mp 374 4201 4201
intro 45872
intro 45873
mp 376 4201 45874
intro 45875
dne 45876
mp 374 45871 45877
intro 45878
mp 377 4201 4201
intro 45880
intro 45881
mp 379 4201 45882
intro 45883
dne 45884
mp 377 45879 45885
intro 45886
mp 379 4201 39798
intro 45888
dne 45889
mp 332 45887 45890
intro 45891
mp 380 45892 4201
mp 45781 4201 45893
intro 45894
gen 45895
mp 382 4201 45896
intro 45897
dne 45898
intro 45899
gen 45900
mp 45717 45766 45901
gen 45902
mp 385 45704 45903
intro 45904
+ 6594 1
= 45906 69
imp 45907 89
all 45908
imp 45909 89
= 25 6594
imp 45911 89
all 45912
imp 45913 89
= 128 10989
imp 45915 89
all 45916
imp 45917 89
+ 10989 1
= 45919 5
imp 45920 89
all 45921
imp 45922 89
imp 45923 136
imp 45918 45924
spec 13163 3817 13164
spec 45925 59 45926
= 5 3817
spec 41160 3817 41161
= 1 6594
refl 3817
law 45931
subst 45930 3817 5 6625 45932
mp 45928 45929 45933
mp 45914 45927 45934
= 45919 163
imp 45936 89
all 45937
imp 45938 89
imp 332 45939
imp 5272 45940
= 162 1974
imp 45942 89
all 45943
imp 45944 89
imp 123 45945
imp 13215 45946
all 45947
spec 33343 5 33344
spec 45948 51 45949
spec 45941 1 45950
mp 30019 45951 30041
mp 332 45952 4201
mp 45910 45935 45953
intro 45954
gen 45955
gen 45956
mp 363 45905 45957
intro 45958
+ 5158 1
= 45960 4144
imp 45961 89
all 45962
imp 45963 89
= 8563 18
imp 45965 89
all 45966
imp 45967 89
imp 45968 1329
all 45969
spec 181 5 4201
spec 45970 1 45971
spec 179 51 45972
= 184 4144
imp 45974 89
all 45975
imp 45976 89
= 45960 183
imp 45978 89
all 45979
imp 45980 89
+ 5160 1
= 45982 386
imp 45983 89
all 45984
imp 45985 89
= 45982 5
imp 45987 89
all 45988
imp 45989 89
imp 11431 45990
imp 45986 45991
+ 35603 1
= 45993 17
imp 45994 89
all 45995
imp 45996 89
= 45993 5
imp 45998 89
all 45999
imp 46000 89
imp 123 46001
imp 45997 46002
all 46003
spec 140 4144 4201
spec 46004 6 46005
spec 45992 6274 46006
= 4144 6
imp 6864 45990
spec 125 4144 4201
spec 46009 6 46010
subst 45653 6 3960 6879 45655
subst 6864 3960 6 46012 6401
mp 46008 46011 46013
mp 45981 46007 46014
= 7 4144
imp 46016 89
all 46017
imp 46018 89
spec 33160 6274 33161
mp 188 46020 4201
= 208 6274
spec 33907 6274 33908
subst 6303 6274 319 6302 6319
subst 6300 319 6274 46024 6321
mp 46022 46023 46025
mp 46019 46021 46026
mp 45977 46015 46027
mp 45964 45973 46028
intro 46029
gen 46030
gen 46031
mp 356 45959 46032
intro 46033
= 1428 436
imp 46035 89
all 46036
imp 46037 89
* 127 64
= 46039 69
spec 46036 64 4201
* 142 9383
= 46042 1
* 341 5
* 1974 17
= 46045 1379
refl 46044
law 46047
subst 46046 341 17 4201 46048
= 1 46045
spec 9992 5 29012
subst 46050 46044 46039 46051 46048
subst 46043 46044 69 46049 46052
mp 46040 46041 46053
intro 46054
mp 46038 4201 46055
intro 46056
gen 46057
mp 344 4201 46058
intro 46059
dne 46060
intro 46061
gen 46062
gen 46063
gen 46064
mp 353 46034 46065
intro 46066
+ 1584 1
= 46068 69
imp 46069 89
all 46070
imp 46071 89
= 46068 5
imp 46073 89
all 46074
imp 46075 89
imp 46076 332
imp 1588 46077
spec 11845 1584 11846
spec 46078 59 46079
= 51 1584
imp 19256 332
spec 125 51 4201
spec 46082 1584 46083
mp 46081 46084 34355
mp 1588 46080 46085
= 46068 163
imp 46087 89
all 46088
imp 46089 89
imp 332 46090
imp 580 46091
= 41347 1974
imp 46093 89
all 46094
imp 46095 89
imp 123 46096
imp 447 46097
all 46098
spec 41362 5 41363
spec 46099 51 46100
spec 46092 1 46101
mp 328 46102 4201
mp 332 46103 4201
mp 46072 46086 46104
intro 46105
intro 46106
gen 46107
gen 46108
mp 340 46067 46109
intro 46110
gen 31121
mp 324 46111 46112
intro 46113
= 51 255
imp 46115 89
all 46116
imp 46117 89
imp 46118 89
imp 253 46119
imp 46120 89
= 51 274
imp 46122 89
all 46123
imp 46124 89
imp 46125 89
imp 272 46126
imp 46127 89
s 28993
+ 46129 1
= 46130 288
imp 46131 89
all 46132
imp 46133 89
+ 293 28993
= 51 46135
imp 46136 89
all 46137
imp 46138 89
imp 46139 89
imp 46134 46140
imp 46141 89
imp 46128 46142
imp 266 46143
all 46144
all 46145
imp 46121 89
imp 46146 46147
imp 46148 89
imp 46149 89
imp 46121 46150
imp 46151 89
imp 46152 89
all 46153
imp 46154 89
spec 315 51 4201
s 1584
= 247 46157
imp 46158 89
all 46159
imp 46160 89
* 1 46157
+ 46162 51
= 51 46163
imp 46164 89
all 46165
imp 46166 89
imp 46167 89
imp 46161 46168
imp 46169 89
* 183 51
s 46171
= 7 46172
imp 46173 89
all 46174
imp 46175 89
* 1 46172
+ 46177 5
= 51 46178
imp 46179 89
all 46180
imp 46181 89
imp 46182 89
imp 46176 46183
imp 46184 89
+ 35445 1
* 286 51
s 46187
= 46186 46188
imp 46189 89
all 46190
imp 46191 89
* 1 46188
+ 46193 9291
= 51 46194
imp 46195 89
all 46196
imp 46197 89
imp 46198 89
imp 46192 46199
imp 46200 89
imp 46185 46201
imp 266 46202
all 46203
all 46204
imp 46170 89
imp 46205 46206
imp 46207 89
imp 46208 89
imp 46170 46209
imp 46210 89
spec 46153 51 4201
= 9201 46157
spec 46159 0 4201
= 1 46157
= 46157 1
= 46157 208
refl 46157
law 46218
subst 46217 1584 51 5931 46219
subst 46216 246 5069 5136 46220
subst 46215 46157 5069 46221 46219
subst 9204 5069 46157 46222 9212
mp 46213 46214 46223
intro 46224
mp 46161 4201 46225
* 0 46157
+ 46227 51
= 51 46228
spec 46165 0 4201
= 1 46228
= 46228 1
+ 0 51
spec 3 51 4201
= 46228 6274
= 46227 1
* 0 5069
spec 49 5069 4201
= 46227 48
refl 46227
law 46240
subst 46239 46157 5069 46221 46241
subst 46236 46237 0 46238 46242
refl 46228
law 46244
subst 46235 46227 0 46243 46245
subst 46232 46233 51 46234 46246
subst 46231 46228 51 46247 46245
mp 46229 46230 46248
intro 46249
mp 46167 46226 46250
intro 46251
mp 46170 4201 46252
mp 46205 4201 39878
mp 46170 46254 46252
intro 46255
mp 46208 46253 46256
intro 46257
mp 46211 46212 46258
intro 46259
mp 46155 46156 46260
intro 46261
gen 46262
mp 318 46114 46263
intro 46264
= 236 235
= 235 36425
imp 46267 30169
imp 33318 46268
= 36425 236
imp 46270 2083
imp 1329 46271
all 46272
spec 241 5 4201
spec 46273 17 46274
spec 46269 1 46275
mp 462 46276 33353
* 127 6
= 1 46278
refl 235
law 46280
subst 46279 235 236 4201 46281
mp 46266 46277 46282
subst 1767 5 17 46283 11167
mp 37 4201 46284
intro 46285
= 36425 235
imp 46287 12294
imp 147 46288
* 142 208
= 46290 236
imp 46291 12368
imp 32296 46292
all 46293
spec 241 17 4201
spec 46294 5 46295
spec 46289 1 46296
mp 132 46297 4201
mp 237 46298 4201
mp 37 4201 46299
intro 46300
mp 33348 46286 46301
intro 46302
dne 46303
intro 46304
gen 46305
gen 46306
gen 46307
mp 245 46265 46308
intro 46309
= 34244 0
= 142 143
= 1 13459
refl 12913
law 46314
subst 46313 12913 127 12915 46315
subst 46312 0 1 13339 46316
subst 12322 128 17 4201 46317
intro 46318
= 45649 0
= 9415 0
imp 46321 206
spec 233 64 4201
spec 46322 1 46323
+ 9383 5
= 46325 1
= 1 45782
mulS 1 5
law 46328
refl 34244
law 46330
subst 46327 34244 45649 46329 46331
subst 46326 34244 0 4201 46332
mp 46320 46324 46333
mp 206 46319 46334
intro 46335
+ 46278 34244
+ 46278 0
= 46337 46338
+ 1 45782
= 46340 6305
= 45782 0
imp 46341 46342
+ 1 45787
= 46344 13
= 45787 5
imp 46345 46346
all 46347
spec 46 34244 4201
spec 46348 0 46349
spec 46343 46278 46350
+ 28228 45782
= 46352 1
* 128 6
* 8562 183
= 46355 1
* 17 6
* 127 183
= 46358 1
+ 28228 0
= 1 46360
add0 46278
law 46362
refl 46338
law 46364
subst 46361 46338 46278 46363 46365
= 1 28228
refl 46278
law 46368
subst 46367 46278 46357 4201 46369
subst 46359 46278 46338 46366 46370
= 46355 11359
refl 46354
law 46373
subst 46372 128 17 4201 46374
subst 46356 46357 46338 46371 46375
+ 9291 127
+ 64 46377
+ 1 46378
= 1 46355
* 5098 3960
* 12988 4970
= 46382 1
+ 1 64
+ 46384 46377
+ 44295 1
+ 5 9415
= 46386 46387
spec 22 64 6916
spec 46388 46377 46389
* 1 3960
* 127 3960
+ 46391 46392
* 5 4970
+ 46394 28235
= 46395 1
+ 46384 46392
+ 44295 28235
= 46398 46386
= 28235 1
+ 127 9291
spec 8554 9291 8555
+ 10989 163
= 28240 1
+ 127 163
= 28244 143
refl 46405
law 46407
subst 46406 163 9291 35439 46408
= 28240 35588
refl 46403
law 46411
subst 46410 10989 127 19886 46412
subst 46404 46405 46401 46409 46413
* 142 319
+ 19664 1428
= 46415 46416
spec 20897 51 20898
spec 46417 5 46418
subst 46400 46403 46401 46414 46419
subst 46400 46401 46377 46402 46420
refl 46397
law 46422
subst 46399 46392 46377 46421 46423
+ 1 28235
= 46395 46425
= 46394 1
+ 52 64
+ 3817 9383
+ 1 9383
= 46429 46430
refl 46428
law 46432
subst 46431 52 1 6288 46433
spec 6294 5 6296
subst 46427 46428 46384 46434 46435
refl 46393
law 46437
subst 46426 46391 46384 46436 46438
subst 46396 46397 46385 46424 46439
* 12988 1
+ 59 1428
= 46441 46442
spec 79 127 9399
spec 46443 3960 46444
subst 46383 46393 46385 46440 46445
subst 46383 46385 46379 46390 46446
* 5098 6
* 12988 183
= 46449 46441
refl 46448
law 46451
subst 46450 6 3960 6879 46452
spec 8554 1 8555
subst 46372 128 5098 46454 46374
subst 46356 46448 46381 46453 46455
subst 46356 46381 46379 46447 46456
subst 46380 46354 46379 46457 46374
+ 46377 46384
+ 28231 44295
= 46460 1
+ 64 127
+ 1 46462
+ 9291 46463
+ 9383 142
+ 5 46465
+ 2192 46466
= 46467 1
+ 9291 46462
+ 1 46469
+ 2192 46465
+ 5 46471
= 46472 8
+ 2192 9415
+ 9383 35433
= 46474 46475
spec 44461 64 44462
spec 46476 127 46477
refl 46470
law 46479
subst 46473 46469 46378 46478 46480
spec 44461 1 44462
spec 43550 46462 46482
subst 46468 46470 46379 46481 46483
+ 127 46384
+ 9291 46485
+ 142 44295
+ 2192 46487
= 46488 35433
= 46487 1
+ 127 64
+ 1 46491
+ 142 9383
+ 5 46493
= 46494 8
spec 8554 64 8555
refl 46492
law 46497
subst 46495 46491 46462 46496 46498
spec 5211 64 42142
subst 46490 46492 46463 46499 46500
refl 46486
law 46502
subst 46489 46485 46463 46501 46503
+ 28231 1
+ 2192 143
= 46505 46506
+ 884 5
+ 46508 1
= 46509 44458
all 46510
spec 23 9291 4201
spec 46511 127 46512
spec 46507 46384 46513
subst 46461 46486 46464 46504 46514
subst 46461 46464 46379 46484 46515
+ 46377 34244
+ 28231 45782
= 46518 46505
= 45782 1
= 45782 59
subst 46521 6 3960 6879 46331
subst 46520 46391 46384 46436 46522
refl 46517
law 46524
subst 46519 34244 46384 46523 46525
= 46352 46340
= 28228 1
= 28228 1428
subst 46529 6 3960 6879 46369
subst 46528 46392 46377 46421 46530
refl 46337
law 46532
subst 46527 46278 46377 46531 46533
subst 46353 46517 46459 46526 46534
subst 46353 46459 46379 46516 46535
subst 46353 46379 46354 46458 46536
subst 46353 46354 46338 46376 46537
mp 46339 46351 46538
mp 46311 46336 46539
mp 12294 4201 46540
intro 46541
gen 46542
mp 131 4201 46543
intro 46544
dne 46545
intro 46546
intro 46547
gen 46548
gen 46549
gen 46550
mp 242 46310 46551
intro 46552
+ 5 208
= 46554 0
= 208 0
imp 46555 46556
imp 232 46557
all 46558
= 6305 0
imp 46560 12204
ind 232
mp 46561 46562 12252
= 9 0
nz 8
law 46565
s 18
= 46567 1
+ 17 6
= 1 46569
addS 5 1
law 46571
refl 46554
law 46573
subst 46570 46554 9 46572 46574
subst 46568 46554 0 4201 46575
mp 46564 46566 46576
intro 46577
dne 46578
intro 46579
intro 46580
gen 46581
mp 46559 46563 46582
gen 46583
mp 234 46553 46584
intro 46585
spec 13019 1 13020
spec 13074 5 46587
spec 38829 1 38830
mp 123 46589 4201
mp 202 46590 4201
mp 201 46588 46591
mp 219 46592 4201
mp 13099 13100 46593
intro 46594
dne 46595
intro 46596
intro 46597
gen 46598
gen 46599
mp 230 46586 46600
intro 46601
mp 207 45402 4201
spec 1457 1 4201
+ 648 5
= 46605 1
= 1 148
refl 150
law 46608
subst 46607 150 17 4201 46609
subst 1520 17 150 46610 18455
= 46605 143
+ 51 5098
+ 127 208
+ 142 6
= 1 46615
= 46615 1
+ 142 3960
= 46618 1
+ 51 8562
= 46620 319
refl 5170
law 46622
subst 46621 128 5098 46454 46623
+ 142 319
+ 51 143
= 46625 46626
spec 8010 51 8011
spec 46627 1 46628
subst 46619 5170 46613 46624 46629
= 46615 143
refl 46614
law 46632
subst 46631 208 319 6321 46633
subst 46617 5207 46613 46630 46634
subst 46616 46614 46613 46635 46633
+ 35576 5
= 46637 1
+ 35576 1
= 46639 46626
spec 5085 127 5086
spec 46640 1 46641
subst 46638 5170 46613 46624 46642
= 46605 13
refl 752
law 46645
subst 46644 386 5148 35617 46646
subst 46606 5169 46613 46643 46647
subst 46606 46613 46614 46636 46648
subst 46612 208 5 32718 46649
subst 46606 150 17 46611 46650
mp 11714 46604 46651
intro 46652
mp 1459 4201 46653
intro 46654
gen 46655
mp 211 46603 46656
intro 46657
dne 46658
mp 11717 4201 46659
intro 46660
= 127 128
subst 46662 0 1 13339 13345
subst 13331 25 5 4201 46663
mp 37 4201 46664
intro 46665
dne 46666
mp 11717 4201 46667
intro 46668
mp 207 46661 46669
intro 46670
dne 46671
mp 11717 4201 46672
intro 46673
gen 46674
mp 122 4201 46675
intro 46676
dne 46677
intro 46678
intro 46679
gen 46680
gen 46681
mp 226 46602 46682
intro 46683
= 8 183
imp 46685 89
all 46686
imp 46687 89
imp 1592 46688
all 46689
imp 221 46690
all 46691
imp 112 89
imp 46693 1831
all 46694
ind 221
mp 112 4201 13638
intro 46697
dne 46698
intro 46699
gen 46700
mp 46695 46696 46701
spec 190 1 4201
spec 189 17 46703
spec 33350 1 4201
imp 722 30791
spec 190 17 4201
spec 46706 1 46707
mp 136 46708 4201
subst 11840 208 5 32718 46709
mp 11717 4201 46710
intro 46711
mp 375 46705 46712
mp 367 46704 46713
subst 45770 208 5 32718 46714
mp 30050 4201 46715
intro 46716
gen 46717
mp 211 46603 46718
intro 46719
dne 46720
mp 46688 4201 46721
intro 46722
spec 112 6 4201
subst 34133 0 1 13339 46724
mp 46688 4201 46725
intro 46726
mp 207 46723 46727
intro 46728
dne 46729
intro 46730
gen 46731
intro 46732
gen 46733
mp 46692 46702 46734
mp 222 46684 46735
intro 46736
imp 46556 89
= 6 208
imp 46739 89
all 46740
imp 46741 89
imp 46738 46742
imp 213 46743
all 46744
imp 12204 89
= 0 208
imp 46747 89
all 46748
imp 46749 89
imp 46746 46750
ind 213
mp 12204 4201 5572
intro 46753
dne 46754
intro 46755
mp 46751 46752 46756
= 208 208
spec 46740 1 4201
mp 46758 46759 7997
intro 46760
intro 46761
intro 46762
gen 46763
mp 46745 46757 46764
mp 214 46737 46765
intro 46766
mp 201 46588 4201
spec 125 1 4201
spec 124 5 46769
mp 1653 46770 12884
mp 219 46768 46771
mp 13099 13100 46772
intro 46773
intro 46774
gen 46775
gen 46776
mp 205 46767 46777
intro 46778
nz 1
law 46780
= 46554 6307
+ 1 6
= 46783 6305
= 6 0
imp 46784 46785
+ 1 183
= 46787 13
= 183 5
imp 46788 46789
all 46790
spec 46 208 4201
spec 46791 0 46792
spec 46786 5 46793
= 46569 1
subst 44058 5 6307 13430 4201
+ 17 3960
= 46797 1
spec 6388 1 6394
subst 46798 5083 44055 44065 46799
= 46569 25
subst 46801 208 319 6321 46574
subst 46795 10845 44055 46800 46802
subst 46795 44055 7 44073 46803
subst 46795 7 6307 46796 46804
mp 46782 46794 46805
mp 46556 46781 46806
mp 89 4201 46807
intro 46808
gen 46809
mp 194 4201 46810
intro 46811
dne 46812
intro 46813
gen 46814
mp 197 46779 46815
intro 46816
spec 30825 1 4201
+ 386 5
= 46819 208
subst 1767 5 25 13317 11167
= 46819 1
+ 51 42
s 25
s 150
= 1 46825
= 46825 1
+ 42 51
+ 3606 51
= 46829 1
+ 1 4970
spec 10846 17 10848
+ 1 5158
+ 5 5160
= 46834 8
refl 46833
law 46836
subst 46835 5158 4970 5165 46837
spec 27350 51 27351
subst 46830 46833 46831 46838 46839
subst 46830 46831 46823 46832 46840
s 42
= 1 46829
+ 42 0
s 46844
+ 3606 0
s 46846
= 46847 208
add0 42
law 46849
refl 46845
law 46851
subst 46848 46844 42 46850 46852
addS 42 0
law 46854
subst 46830 46845 46842 46853 46855
refl 46828
law 46857
subst 46843 46828 46842 46856 46858
= 46825 208
refl 46824
law 46861
subst 46860 25 42 13025 46862
subst 46827 46842 46828 46859 46863
subst 46827 46828 46823 46841 46864
subst 46826 46824 46823 46865 46862
+ 5148 5
= 46867 1
+ 51 150
= 46869 319
refl 6387
law 46871
subst 46870 25 42 13025 46872
spec 5171 1 5172
subst 46868 6387 46823 46873 46874
= 46819 13
refl 184
law 46877
subst 46876 183 4970 28283 46878
subst 46822 11311 46823 46875 46879
subst 46822 46823 46824 46866 46880
subst 46820 25 5 46821 46881
mp 185 46818 46882
intro 46883
mp 30827 4201 46884
intro 46885
gen 46886
mp 122 4201 46887
intro 46888
dne 46889
intro 46890
gen 46891
gen 46892
mp 191 46817 46893
intro 46894
spec 145 1 4201
+ 128 5
= 46897 18
= 8563 128
= 8562 127
imp 46899 46900
= 13230 8
= 8256 5
imp 46902 46903
all 46904
spec 40 128 4201
spec 46905 17 46906
spec 46901 5 46907
+ 8562 17
= 46909 1
+ 1 3606
+ 148 5
= 1 46912
= 46912 1
+ 3559 5
= 46915 1
+ 5 5098
spec 32 127 42005
+ 17 8562
= 46919 25
refl 6390
law 46921
subst 46920 128 5098 46454 46922
+ 17 143
= 13110 46924
spec 6409 127 6410
spec 46925 1 46926
subst 46916 6390 46917 46923 46927
subst 46916 46917 46911 46918 46928
= 46912 13
refl 174
law 46931
subst 46930 150 3606 32107 46932
subst 46914 13101 46911 46929 46933
subst 46913 174 46911 46934 46932
+ 5098 5
+ 12988 17
= 46937 1
+ 1 150
+ 5 148
= 46940 8
refl 46939
law 46942
subst 46941 150 3606 32107 46943
+ 12988 1
= 46945 5210
spec 22 127 6916
spec 46946 5 46947
subst 46938 46939 46911 46944 46948
= 46909 42
refl 46897
law 46951
subst 46950 128 5098 46454 46952
subst 46910 46936 46911 46949 46953
subst 46910 46911 174 46935 46954
subst 46910 174 18 4201 46955
mp 46898 46908 46956
mp 129 46896 46957
intro 46958
mp 147 4201 46959
intro 46960
gen 46961
mp 177 4201 46962
intro 46963
dne 46964
intro 46965
gen 46966
gen 46967
gen 46968
mp 182 46895 46969
intro 46970
= 35517 161
imp 46972 89
all 46973
imp 46974 89
= 35529 1138
imp 46976 89
all 46977
imp 46978 89
+ 9291 1428
+ 1138 46980
= 46981 161
spec 46977 46980 4201
+ 2192 64
+ 2487 46984
= 46985 1058
= 1 13243
refl 562
law 46988
subst 46987 562 142 4201 46989
subst 11121 142 562 46990 15173
* 13243 5
+ 2192 46992
+ 2487 46993
* 13243 1
= 46994 46995
= 1 8562
refl 128
law 46998
subst 46997 128 17 4201 46999
subst 1520 17 128 47000 18455
= 46994 1
+ 9291 884
+ 8532 47003
+ 64 47004
* 562 128
* 13243 8562
= 1 47007
= 47007 1
* 12995 5098
+ 17 599
* 47011 12988
= 47012 1
+ 64 9291
+ 8532 884
+ 47014 47015
+ 9383 2192
+ 937 9872
+ 47017 47018
= 47019 1
+ 9291 47015
+ 64 47021
+ 2192 47018
+ 9383 47023
= 47024 9415
+ 2192 8542
+ 937 35433
= 47026 47027
spec 44461 8532 44462
spec 47028 884 47029
refl 47022
law 47031
subst 47025 47021 47004 47030 47032
+ 47017 1
= 47034 46475
spec 23943 9291 23944
spec 47035 47015 47036
subst 47020 47022 47005 47033 47037
* 5 5098
* 282 5098
+ 47039 47040
* 17 12988
* 599 12988
+ 47042 47043
= 47044 1
+ 47014 47040
+ 47017 47043
= 47047 47034
= 47043 1
+ 1283 1138
+ 2961 2487
= 47051 1
+ 8532 1138
+ 937 2487
= 47054 8542
spec 8574 127 8575
refl 47053
law 47057
subst 47055 1138 884 47056 47058
+ 1 2487
= 47051 47060
refl 47050
law 47062
subst 47061 1283 8532 8576 47063
subst 47052 47053 47015 47059 47064
spec 23240 1 23241
spec 28261 127 47066
subst 47049 47050 47015 47065 47067
refl 47046
law 47069
subst 47048 47040 47015 47068 47070
+ 1 47043
= 47044 47072
= 47042 1
+ 59 9291
+ 69 2192
= 47076 35434
refl 47075
law 47078
subst 47077 59 64 23963 47079
spec 72 127 23973
subst 47074 47075 47014 47080 47081
refl 47041
law 47083
subst 47073 47039 47014 47082 47084
subst 47045 47046 47016 47071 47085
* 47011 1
+ 70 2965
= 47087 47088
spec 6662 282 6663
spec 47089 5098 47090
subst 47013 47041 47016 47086 47091
subst 47013 47016 47005 47038 47092
* 12995 128
* 47011 8562
= 47095 47087
refl 47094
law 47097
subst 47096 128 5098 46454 47098
* 1 8562
= 47007 47100
spec 19057 5 19058
refl 47006
law 47103
subst 47101 562 12995 47102 47104
subst 47009 47094 47010 47099 47105
subst 47009 47010 47005 47093 47106
subst 47008 47006 47005 47107 47104
+ 8532 9291
+ 64 47109
+ 884 47110
+ 937 2192
+ 9383 47112
+ 9872 47113
= 47114 1
+ 884 47109
+ 64 47116
+ 9872 47112
+ 9383 47118
= 47119 9415
= 47118 1
+ 884 9291
+ 8532 47122
+ 9872 2192
+ 937 47124
= 47125 8542
+ 9872 1
+ 1 9872
= 47127 47128
spec 15 884 4201
spec 47129 9291 47130
refl 47123
law 47132
subst 47126 47122 47003 47131 47133
+ 9872 8542
+ 937 47127
= 47135 47136
+ 29780 8
+ 29780 1
+ 5 47139
= 47138 47140
all 47141
spec 34 884 4201
spec 47142 8532 47143
spec 47137 9291 47144
subst 47121 47123 47004 47134 47145
refl 47117
law 47147
subst 47120 47116 47004 47146 47148
+ 9872 9415
+ 9383 47127
= 47150 47151
spec 47142 64 47143
spec 47152 47109 47153
subst 47115 47117 47005 47149 47154
* 562 1
+ 9291 47156
+ 884 47157
+ 9872 46993
= 47159 47127
= 46993 1
+ 64 8532
+ 9291 47162
+ 9383 937
+ 2192 47164
= 47165 1
+ 9291 8532
+ 64 47167
+ 2192 937
+ 9383 47169
= 47170 9415
spec 35435 8532 35436
refl 47168
law 47173
subst 47171 47167 47109 47172 47174
spec 46476 8532 46477
subst 47166 47168 47110 47175 47176
= 46993 35433
= 46992 1
* 12995 1
* 47011 5
= 47181 1
+ 59 1283
+ 69 2961
= 47184 1
+ 64 1283
+ 9383 2961
= 47187 9415
refl 47186
law 47189
subst 47188 1283 8532 8576 47190
= 47184 8580
refl 47183
law 47193
subst 47192 59 64 23963 47194
subst 47185 47186 47162 47191 47195
spec 47089 1 47090
subst 47182 47183 47162 47196 47197
= 46992 64
refl 47156
law 47200
subst 47199 562 12995 47102 47201
subst 47179 47180 47162 47198 47202
refl 47157
law 47204
subst 47178 47156 47162 47203 47205
subst 47161 47163 47110 47177 47206
refl 47158
law 47208
subst 47160 47157 47110 47207 47209
+ 1 46993
= 46994 47211
+ 1138 47157
refl 47213
law 47214
subst 47212 1138 884 47056 47215
subst 47002 47158 47111 47210 47216
subst 47002 47111 47005 47155 47217
subst 47002 47005 47006 47108 47218
subst 46996 128 17 47001 47219
subst 46986 562 142 46991 47220
mp 46982 46983 47221
intro 47222
mp 46979 4201 47223
intro 47224
gen 47225
mp 131 4201 47226
intro 47227
dne 47228
mp 46975 4201 47229
intro 47230
gen 47231
mp 146 4201 47232
intro 47233
dne 47234
intro 47235
intro 47236
gen 47237
gen 47238
gen 47239
gen 47240
mp 173 46971 47241
intro 47242
+ 8015 1
= 47244 148
imp 47245 89
all 47246
imp 47247 89
+ 1141 1
= 47249 8015
imp 47250 89
all 47251
imp 47252 89
+ 8015 8
= 47254 148
spec 47251 8 4201
+ 1141 18
= 47257 5098
= 47257 13244
= 47257 1
+ 5 8670
+ 1 47261
+ 562 128
+ 13243 8562
= 1 47264
= 47264 1
+ 12995 5098
+ 47011 12988
= 47268 1
+ 1 8670
+ 5 47270
spec 32 8670 42005
+ 282 5098
+ 5 47273
+ 599 12988
+ 17 47275
= 47276 25
= 47275 1
+ 1 8015
+ 5 1141
= 47280 8
spec 19057 127 19058
refl 47279
law 47283
subst 47281 8015 8670 47282 47284
+ 5 2292
= 23260 47286
all 47287
spec 34 282 4201
spec 47288 1 47289
spec 31797 127 47290
subst 47278 47279 47270 47285 47291
refl 47274
law 47293
subst 47277 47273 47270 47292 47294
+ 47011 1
+ 17 13238
= 47296 47297
spec 6409 282 6410
spec 47298 5098 47299
subst 47269 47274 47271 47295 47300
subst 47269 47271 47262 47272 47301
+ 12995 128
+ 47011 8562
= 47304 47296
refl 47303
law 47306
subst 47305 128 5098 46454 47307
+ 1 8562
= 47264 47309
refl 47263
law 47311
subst 47310 562 12995 47102 47312
subst 47266 47303 47267 47308 47313
subst 47266 47267 47262 47302 47314
subst 47265 47263 47262 47315 47312
+ 8670 13
+ 13501 13072
= 47318 1
+ 1 12995
+ 127 47320
+ 5 47011
+ 142 47322
= 47323 1
+ 127 12995
+ 1 47325
+ 142 47011
+ 5 47327
= 47328 8
+ 142 25
= 47330 46924
spec 8010 5 8011
spec 47331 282 47332
refl 47326
law 47334
subst 47329 47325 47261 47333 47335
spec 5211 12995 42142
subst 47324 47326 47262 47336 47337
+ 282 13
+ 127 47339
+ 599 13072
+ 142 47341
= 47342 143
= 47341 1
+ 1 562
+ 5 13243
= 47346 8
refl 47345
law 47348
subst 47347 562 12995 47102 47349
spec 31797 5 47290
subst 47344 47345 47320 47350 47351
refl 47340
law 47353
subst 47343 47339 47320 47352 47354
+ 13501 1
+ 142 13238
= 47356 47357
spec 8030 282 8031
spec 47358 13 47359
subst 47319 47340 47321 47355 47360
subst 47319 47321 47262 47338 47361
+ 8670 8
+ 13501 18
= 47364 47356
refl 47363
law 47366
subst 47365 8 13 26091 47367
+ 1 18
= 47257 47369
refl 47254
law 47371
subst 47370 8015 8670 47282 47372
subst 47260 47363 47317 47368 47373
subst 47260 47317 47262 47362 47374
subst 47260 47262 47263 47316 47375
subst 47259 128 17 47001 47376
subst 47258 562 142 46991 47377
mp 47255 47256 47378
intro 47379
mp 47253 4201 47380
intro 47381
gen 47382
mp 131 4201 47383
intro 47384
dne 47385
mp 47248 4201 47386
intro 47387
gen 47388
mp 146 4201 47389
intro 47390
dne 47391
intro 47392
intro 47393
gen 47394
gen 47395
gen 47396
gen 47397
mp 160 47243 47398
intro 47399
= 5209 17
spec 30809 8 4201
+ 282 18
= 47403 1
= 47403 13
= 1 8256
subst 47406 8562 127 4201 39485
subst 8981 127 8562 47407 21176
+ 1 12988
+ 8256 5
= 1 47410
= 47410 1
+ 13122 5
= 47413 1
+ 5 8553
spec 32 142 42005
+ 17 562
= 47417 25
spec 8019 1 8020
refl 5210
law 47420
subst 47418 143 8553 47419 47421
+ 17 1344
= 13123 47423
spec 6409 142 6410
spec 47424 1 47425
subst 47414 5210 47415 47422 47426
subst 47414 47415 47409 47416 47427
= 47410 13
spec 8019 5 8020
refl 8563
law 47431
subst 47429 8562 12988 47430 47432
subst 47412 46945 47409 47428 47433
subst 47411 8563 47409 47434 47432
+ 142 13
+ 282 13072
= 47437 1
+ 5 8256
= 47439 8
refl 47309
law 47441
subst 47440 8562 12988 47430 47442
spec 31798 1 31799
spec 8009 5 47444
subst 47438 47309 47409 47443 47445
= 47403 1344
refl 5209
law 47448
subst 47447 8 13 26091 47449
subst 47404 47436 47409 47446 47450
subst 47404 47409 8563 47435 47451
subst 47405 8562 127 47408 47452
subst 47404 128 17 47001 47453
mp 47401 47402 47454
intro 47455
mp 30811 4201 47456
intro 47457
gen 47458
mp 131 4201 47459
intro 47460
dne 47461
mp 1329 4201 47462
intro 47463
gen 47464
mp 131 4201 47465
intro 47466
dne 47467
intro 47468
intro 47469
gen 47470
gen 47471
gen 47472
mp 141 47400 47473
intro 47474
= 6307 1
spec 121 0 4201
= 6865 1
subst 47478 5 1 4201 6869
mp 47476 47477 47479
intro 47480
intro 47481
gen 47482
gen 47483
mp 126 47475 47484
intro 47485
= 6274 208
spec 115 51 4201
subst 7995 208 319 6321 7997
subst 6304 319 208 47489 6302
mp 47487 47488 47490
intro 47491
gen 47492
mp 118 47486 47493
intro 47494
spec 110 1 4201
mp 3 47496 30633
intro 47497
gen 47498
mp 113 47495 47499
intro 47500
= 6305 1
spec 105 0 4201
mp 47502 47503 6311
intro 47504
gen 47505
mp 108 47501 47506
intro 47507
* 1 0
= 47509 0
spec 100 0 4201
mul0 1
law 47512
mp 47510 47511 47513
intro 47514
gen 47515
mp 103 47508 47516
intro 47517
spec 95 1 4201
mp 56 47519 6953
intro 47520
gen 47521
mp 98 47518 47522
intro 47523
spec 90 51 4201
mp 53 47525 6288
intro 47526
gen 47527
mp 93 47524 47528
intro 47529
* 69 208
* 17 236
= 47531 47532
imp 84 47533
all 47534
* 59 0
* 5 47509
= 47536 47537
ind 84
* 69 0
= 47540 1
= 12259 70
= 1 12255
refl 47509
law 47544
subst 47543 47509 0 47513 47545
refl 12255
law 47547
subst 47542 0 47509 47546 47548
= 1 12259
subst 47550 12255 0 12267 47548
subst 5533 12255 47537 47549 47551
mul0 59
law 47553
subst 47541 0 47537 47552 47554
mp 47538 47539 47555
* 436 6
= 47557 1
+ 82 69
* 436 5
+ 47560 436
= 47561 1
+ 83 69
+ 44676 436
= 47564 1
+ 59 5
* 17 47566
+ 69 17
* 127 47568
= 47569 341
= 1 46357
mulS 5 1
law 47572
refl 236
law 47574
subst 47571 236 47566 47573 47575
refl 47567
law 47577
subst 47570 47566 236 47576 47578
= 1 47569
* 127 1844
+ 44676 341
= 47581 47582
spec 9327 59 9328
spec 47583 5 47584
subst 47580 47567 47563 47585 47578
subst 47565 47567 47532 47579 47586
= 47561 43872
refl 47559
law 47589
subst 47588 82 83 4201 47590
subst 47562 47563 47532 47587 47591
mulS 69 1
law 47593
subst 47558 47559 47532 47592 47594
intro 47595
gen 47596
mp 47535 47556 47597
gen 47598
gen 47599
mp 87 47530 47600
intro 47601
* 2393 5
= 47603 1
= 25112 1
+ 1379 64
+ 9291 9383
= 47607 1
+ 70 64
+ 163 9383
= 47610 30419
spec 66 1 4201
spec 65 5 47612
refl 47609
law 47614
subst 47611 64 59 47613 47615
= 47607 46430
spec 65 17 47612
refl 47606
law 47619
subst 47617 1379 70 47618 47620
subst 47608 47609 77 47616 47621
* 5 128
+ 9291 59
= 47623 47624
spec 73 17 6295
spec 47625 5 47626
subst 47605 47606 77 47622 47627
* 2393 1
* 1 2393
= 47629 47630
spec 66 18 4201
spec 47631 1 47632
subst 47604 25109 77 47628 47633
gen 47634
gen 47635
gen 47636
mp 81 47602 47637
intro 47638
* 17 46554
+ 69 235
= 47640 47641
imp 72 47642
all 47643
* 5 6305
+ 59 12255
= 47645 47646
ind 72
* 17 6307
= 47649 1
= 69 1
+ 59 0
+ 69 0
= 47653 1844
refl 47652
law 47655
subst 47654 0 12255 47551 47656
= 1 47653
add0 59
law 47659
subst 47658 47652 59 47660 47656
subst 47651 47652 47646 47657 47661
= 47649 70
refl 47645
law 47664
subst 47663 6305 1 6311 47665
subst 47650 59 47646 47662 47666
mp 47647 47648 47667
* 127 46569
= 47669 1
* 17 9
* 127 46567
= 47672 1
+ 68 17
* 127 18
+ 47675 127
= 47676 1
+ 71 17
+ 436 163
+ 47679 127
= 47680 1
+ 70 17
+ 69 47682
+ 163 127
+ 436 47684
= 47685 2037
mulS 17 1
law 47687
subst 46279 235 47682 47688 46281
refl 47683
law 47690
subst 47686 47682 235 47689 47691
+ 47679 1
+ 436 30419
= 47693 47694
+ 30675 1
+ 2068 8
= 47696 47697
all 47698
spec 23 69 4201
spec 47699 70 47700
spec 47695 17 47701
subst 47681 47683 47641 47692 47702
= 47676 5098
refl 47674
law 47705
subst 47704 68 71 4201 47706
subst 47677 47678 47641 47703 47707
mulS 17 8
law 47709
subst 47673 47674 47641 47708 47710
= 47669 341
refl 47640
law 47713
subst 47712 46554 9 46572 47714
subst 47670 47671 47641 47711 47715
intro 47716
gen 47717
mp 47644 47668 47718
gen 47719
gen 47720
mp 75 47639 47721
intro 47722
= 236 45420
imp 65 47724
all 47725
= 47509 48
ind 65
= 12255 1
subst 33762 48 0 12906 33764
subst 47729 0 48 47730 47513
mp 47727 47728 47731
= 46357 1
= 47568 1
+ 64 5
* 6 17
= 1 47736
spec 62 1 4201
spec 61 5 47738
refl 45420
law 47740
subst 47737 45420 47735 47739 47741
= 47568 42
refl 47566
law 47744
subst 47743 59 64 4201 47745
subst 47734 47735 45420 47742 47746
subst 47733 47566 45420 47747 47573
intro 47748
gen 47749
mp 47726 47732 47750
gen 47751
mp 67 47723 47752
intro 47753
* 6 208
+ 236 208
= 47755 47756
imp 61 47757
all 47758
+ 47509 0
= 45538 47760
ind 61
= 45542 1
= 1 12256
add0 47509
law 47765
refl 47760
law 47767
subst 47764 47760 47509 47766 47768
subst 5533 47509 47760 47769 47546
subst 47763 0 47760 47770 45546
mp 47761 47762 47771
* 183 6
= 47773 1
+ 30840 183
= 47775 1
+ 60 6
+ 69 5
+ 47778 183
= 47779 1
+ 60 5
s 47781
+ 47778 17
s 47783
= 47784 1
+ 47566 1
s 47786
+ 47568 5
s 47788
= 47789 1
+ 47566 208
+ 47568 6
= 47792 46783
refl 47791
law 47794
subst 47793 47566 236 47576 47795
= 1 47792
addS 47566 1
law 47798
subst 47797 47791 47787 47799 47795
subst 47790 47791 47756 47796 47800
= 47784 208
+ 47778 1
+ 1844 5
= 47803 47804
+ 532 1
+ 2037 5
= 47806 47807
all 47808
spec 29 59 4201
spec 47809 1 47810
spec 47805 5 47811
refl 47782
law 47813
subst 47802 47781 47786 47812 47814
subst 47785 47787 47756 47801 47815
addS 60 5
law 47817
subst 47780 47782 47756 47816 47818
= 47775 46787
subst 47820 58 60 4201 45662
subst 47776 47777 47756 47819 47821
mulS 6 1
law 47823
subst 47774 45660 47756 47822 47824
intro 47825
gen 47826
mp 47759 47772 47827
gen 47828
mp 63 47754 47829
intro 47830
* 51 208
= 47832 208
imp 56 47833
all 47834
* 51 0
= 47836 0
ind 56
mul0 51
law 47839
mp 47837 47838 47840
* 51 6
= 47842 1
+ 55 51
+ 248 51
= 47845 1
+ 55 0
s 47847
+ 248 0
s 47849
= 47850 1
subst 33912 55 1 4201 33914
= 47850 208
add0 55
law 47854
refl 47848
law 47856
subst 47853 47847 55 47855 47857
subst 47851 33903 208 47852 47858
addS 55 0
law 47860
subst 47846 47848 208 47859 47861
mulS 51 1
law 47863
subst 47843 47844 208 47862 47864
intro 47865
gen 47866
mp 47835 47841 47867
mp 57 47831 47868
intro 47869
= 3817 1
+ 47509 1
+ 12255 5
= 47873 1
= 47873 13
refl 47872
law 47876
subst 47875 47509 0 47513 47877
subst 47874 2 1 30633 47878
mulS 1 0
law 47880
subst 47871 47872 1 47879 47881
gen 47882
mp 54 47870 47883
intro 47884
* 0 208
= 47886 0
imp 49 47887
all 47888
= 1578 0
ind 49
mp 47890 47891 34341
* 0 6
= 47893 1
+ 48 0
+ 3632 0
= 47896 1
add0 48
law 47898
subst 47897 48 0 4201 47899
mulS 0 1
law 47901
subst 47894 47895 0 47900 47902
intro 47903
gen 47904
mp 47889 47892 47905
mp 50 47885 47906
intro 47907
= 128 25
imp 47909 12294
= 143 8
imp 47911 12368
all 47912
spec 40 17 4201
spec 47913 5 47914
spec 47910 1 47915
= 3606 1
spec 14 5 6301
subst 47917 13 8 47918 4201
subst 13324 42 8 47919 13025
mp 36 47916 47920
intro 47921
gen 47922
gen 47923
gen 47924
mp 47 47908 47925
intro 47926
+ 17 208
= 47928 46554
imp 47929 37
imp 38 47930
all 47931
= 6307 6305
imp 47933 119
ind 38
subst 47478 6305 1 6311 4201
subst 2084 6307 1 47936 13430
intro 47937
mp 47934 47935 47938
= 46824 9
inj 25 8
law 47941
+ 127 6
= 47943 1
subst 47944 46554 9 46572 4201
= 1 47943
addS 17 1
law 47947
refl 47928
law 47949
subst 47946 47928 46824 47948 47950
subst 46827 47928 9 47945 47951
mp 47940 47942 47952
mp 36 4201 47953
intro 47954
intro 47955
gen 47956
mp 47932 47939 47957
gen 47958
gen 47959
mp 41 47927 47960
intro 47961
+ 127 18
= 47963 1
+ 2393 5
= 47965 1
spec 27533 1 27534
= 47965 13
refl 19
law 47969
subst 47968 18 13072 13082 47970
subst 47966 26086 31 47967 47971
= 1 47965
+ 2393 1
= 47974 27521
spec 8565 5 8566
spec 47975 1 47976
subst 47973 19 20 47977 47970
subst 47964 19 31 47972 47978
gen 47979
gen 47980
gen 47981
mp 35 47962 47982
intro 47983
+ 17 13
+ 150 17
= 1 47986
spec 8565 1 8566
spec 6408 5 47988
refl 26
law 47990
subst 47987 26 47985 47989 47991
= 47963 128
refl 20
law 47994
subst 47993 8 13 26091 47995
subst 47964 47985 26 47992 47996
subst 47966 20 26 47997 47977
gen 47998
gen 47999
gen 48000
mp 30 47984 48001
intro 48002
+ 18 208
+ 17 46554
= 48004 48005
imp 21 48006
all 48007
+ 8 0
+ 5 6305
= 48009 48010
ind 21
+ 18 0
= 48013 1
= 18 25
= 1 6307
refl 6305
law 48017
subst 48016 6305 1 6311 48018
subst 48015 1 6305 48019 13432
add0 8
law 48021
subst 48014 8 48010 48020 48022
mp 48011 48012 48023
+ 2393 6
= 48025 1
s 19
s 47965
= 48028 1
s 20
s 47963
= 48031 1
+ 17 9
+ 127 46567
= 48034 128
refl 48033
law 48036
subst 48035 9 46554 46575 48037
= 1 48034
addS 17 8
law 48040
subst 48039 48033 48030 48041 48037
subst 48032 48033 48005 48038 48042
= 48028 208
refl 48027
law 48045
subst 48044 19 20 4201 48046
subst 48029 48030 48005 48043 48047
addS 18 1
law 48049
subst 48026 48027 48005 48048 48050
intro 48051
gen 48052
mp 48008 48024 48053
gen 48054
gen 48055
mp 24 48003 48056
intro 48057
= 46554 44050
imp 14 48059
all 48060
= 6305 2
ind 14
= 1 32279
refl 2
law 48065
subst 48064 2 1 30633 48066
subst 47476 1 2 48067 6311
mp 48062 48063 48068
s 13
= 1 44053
spec 11 1 4201
spec 10 5 48072
subst 48071 44050 48070 48073 44078
= 46567 208
refl 9
law 48076
subst 48075 8 13 4201 48077
subst 46568 48070 44050 48074 48078
subst 46795 9 44050 48079 46572
intro 48080
gen 48081
mp 48061 48069 48082
gen 48083
mp 16 48058 48084
intro 48085
+ 6 208
s 46554
= 48087 48088
imp 10 48089
all 48090
+ 208 0
= 48092 6306
ind 10
+ 6 0
= 48095 1
subst 46739 1 6305 48019 7997
add0 208
law 48098
subst 48096 208 6306 48097 48099
mp 48093 48094 48100
+ 183 6
= 48102 1
s 7
s 44056
= 48105 1
s 9
s 46567
= 48108 208
refl 48107
law 48110
subst 48109 9 46554 46575 48111
= 48105 208
refl 48104
law 48114
subst 48113 7 9 4201 48115
subst 48106 48107 48088 48112 48116
addS 6 1
law 48118
subst 48103 48104 48088 48117 48119
intro 48120
gen 48121
mp 48091 48101 48122
gen 48123
mp 12 48086 48124
intro 48125
+ 0 208
= 48127 208
imp 3 48128
all 48129
= 12262 0
ind 3
mp 48131 48132 12264
+ 0 6
= 48134 1
s 2
s 32279
= 48137 208
refl 48136
law 48139
subst 48138 2 1 4201 48140
addS 0 1
law 48142
subst 48135 48136 208 48141 48143
intro 48144
gen 48145
mp 48130 48133 48146
mp 4 48126 48147"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n0 = (n1 + n2)) → (((n2 = 0) → False) → (((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) * n9) = n2) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) * n9) = n0) → False)) → False) → False) → (((n3 = 0) → False) → (((∀ n9 : Nat, ((n3 = (n9 + n9)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n2) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n2 = 0) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → ((((((n0 + n1) = 0) → (n7 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = (n0 + n1)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((n0 + n1) = 0) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n3 = 0) → (n8 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n3) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n3 = 0) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((n4 = (n5 + n9)) → (((((∀ n11 : Nat, ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ 0)) → False)) → False) → (n10 = 0)) → (((((n9 = 0) → (n10 = 0)) → (((((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n10) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n12 * n11) = n9) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n9 = 0) → False) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) = n11) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((Nat.succ n10) = ((n7 + n6) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = ((Nat.succ 0) + n1)) → (((n1 = 0) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) * n7) = n0) → False)) → False) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, ((n2 = (n7 + n7)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((n0 + (Nat.succ 0)) = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((n0 + (Nat.succ 0)) = 0) → False) → (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((n3 = ((Nat.succ 0) + n7)) → (((((∀ n9 : Nat, ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n7 = 0) → (n8 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n7) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n7 = 0) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((Nat.succ n8) = ((n5 + n4) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = ((Nat.succ 0) + n1)) → (((n1 = 0) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) * n7) = n0) → False)) → False) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, ((n2 = (n7 + n7)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((n0 + (Nat.succ 0)) = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((n0 + (Nat.succ 0)) = 0) → False) → (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((n3 = ((Nat.succ 0) + n7)) → (((((∀ n9 : Nat, ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n7 = 0) → (n8 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n7) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n7 = 0) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((n6 + (Nat.succ (Nat.succ 0))) + n9) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n0 = (n1 + n2)) → (((n2 = 0) → False) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) * n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) * n9) = n0)) → False) → (((n3 = 0) → False) → ((∃ n9 : Nat, (n3 = (n9 + n9))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n4)))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n5)))))))) → ((∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)))))))) ∧ ((n10 * n9) = n2))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0)))) → (((n2 = 0) → False) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) * n10) = n9)) → False))))))) → ((∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0))) → (n7 = 0)) ∧ ((((n0 + n1) = 0) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ ((n10 * n9) = (n0 + n1)))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0)))) → ((((n0 + n1) = 0) → False) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) * n10) = n9)) → False))))))) → ((∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n3 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ ((n10 * n9) = n3))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0)))) → (((n3 = 0) → False) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) * n10) = n9)) → False))))))) → (∃ n9 : Nat, (∃ n10 : Nat, ((n4 = (n5 + n9)) ∧ ((∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ 0))) → (n10 = 0)) ∧ (((n9 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n10)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)))))))) ∧ ((n12 * n11) = n9))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (Nat.succ 0)))) → (((n9 = 0) → False) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) * n12) = n11)) → False))))))) ∧ ((Nat.succ n10) = ((n7 + n6) + n8)))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = ((Nat.succ 0) + n1)) → (((n1 = 0) → False) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) * n7) = n0)) → False) → (((n2 = 0) → False) → ((∃ n7 : Nat, (n2 = (n7 + n7))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0)))) → (((n1 = 0) → False) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ ((((n0 + (Nat.succ 0)) = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n0 + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0)))) → ((((n0 + (Nat.succ 0)) = 0) → False) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0)))) → (((n2 = 0) → False) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) * n8) = n7)) → False))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n3 = ((Nat.succ 0) + n7)) ∧ ((∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n7 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ ((n10 * n9) = n7))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0)))) → (((n7 = 0) → False) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) * n10) = n9)) → False))))))) ∧ ((Nat.succ n8) = ((n5 + n4) + n6)))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = ((Nat.succ 0) + n1)) → (((n1 = 0) → False) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) * n7) = n0)) → False) → (((n2 = 0) → False) → ((∃ n7 : Nat, (n2 = (n7 + n7))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0)))) → (((n1 = 0) → False) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ ((((n0 + (Nat.succ 0)) = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n0 + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0)))) → ((((n0 + (Nat.succ 0)) = 0) → False) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0)))) → (((n2 = 0) → False) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) * n8) = n7)) → False))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n3 = ((Nat.succ 0) + n7)) ∧ ((∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n7 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ ((n10 * n9) = n7))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ (Nat.succ 0)))) → (((n7 = 0) → False) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) * n10) = n9)) → False))))))) ∧ (∃ n9 : Nat, (((n6 + (Nat.succ (Nat.succ 0))) + n9) = n8))))))))))))))))))))))))) :=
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
