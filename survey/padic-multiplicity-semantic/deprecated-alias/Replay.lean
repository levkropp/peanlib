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
z
s 1
= 0 2
bot
imp 3 4
v n2
= 6 1
imp 7 4
s 2
v n0
+ 9 10
v n1
* 2 12
s 13
= 11 14
imp 15 4
all 16
imp 17 4
* 10 14
+ 19 2
= 6 20
imp 21 4
all 22
imp 23 4
imp 24 4
imp 18 25
imp 26 4
s 6
+ 28 10
v n7
= 29 30
imp 31 4
all 32
imp 33 4
s 12
+ 35 10
* 28 0
s 37
= 36 38
imp 39 4
all 40
imp 41 4
v n4
* 10 38
+ 44 12
= 43 45
imp 46 4
all 47
imp 48 4
imp 49 4
imp 42 50
imp 51 4
v n9
* 12 53
s 54
+ 55 10
s 28
* 57 0
s 58
= 56 59
imp 60 4
all 61
imp 62 4
* 10 59
+ 64 54
= 43 65
imp 66 4
all 67
imp 68 4
imp 69 4
imp 63 70
imp 71 4
imp 52 72
imp 34 73
all 74
all 75
s 0
+ 77 10
v n5
s 79
* 80 12
s 81
= 78 82
imp 83 4
all 84
imp 85 4
* 10 82
+ 87 0
= 6 88
imp 89 4
all 90
imp 91 4
imp 92 4
imp 86 93
imp 94 4
imp 95 4
imp 76 96
imp 97 4
imp 98 4
imp 27 99
imp 100 4
imp 101 4
all 102
imp 103 4
imp 104 4
all 105
imp 106 4
* 12 10
= 108 43
imp 109 4
all 110
imp 111 4
imp 107 112
all 113
s 30
= 29 115
imp 116 4
all 117
imp 118 4
imp 119 73
all 120
all 121
s 80
* 123 12
s 124
= 78 125
imp 126 4
all 127
imp 128 4
* 10 125
+ 130 0
= 6 131
imp 132 4
all 133
imp 134 4
imp 135 4
imp 129 136
imp 137 4
imp 138 4
imp 122 139
imp 140 4
imp 141 4
imp 27 142
imp 143 4
imp 144 4
all 145
imp 146 4
imp 147 4
all 148
imp 149 4
imp 112 4
imp 150 151
all 152
imp 153 4
imp 114 154
imp 155 4
+ 79 10
= 157 2
imp 158 4
all 159
imp 160 4
= 12 1
imp 161 162
= 0 1
imp 164 162
v n10
* 12 166
s 167
+ 168 10
= 169 59
imp 170 4
all 171
imp 172 4
+ 64 167
= 43 174
imp 175 4
all 176
imp 177 4
imp 178 4
imp 173 179
imp 180 4
imp 52 181
imp 34 182
all 183
all 184
imp 185 96
imp 186 4
imp 187 4
imp 27 188
imp 189 4
imp 190 4
all 191
imp 192 4
imp 193 4
all 194
imp 195 4
* 10 12
= 197 43
imp 198 4
imp 196 199
imp 200 4
imp 201 4
all 202
imp 203 4
= 11 79
imp 205 4
all 206
imp 207 4
imp 164 4
* 79 10
= 210 12
imp 211 4
all 212
imp 213 4
imp 214 4
imp 209 215
imp 208 216
imp 217 4
imp 204 218
imp 219 4
imp 220 4
imp 165 221
imp 222 4
imp 223 4
imp 163 224
imp 225 4
imp 226 4
all 227
imp 228 4
= 12 10
imp 229 230
imp 156 231
imp 8 232
imp 5 233
all 234
all 235
all 236
all 237
= 6 2
imp 239 4
imp 162 4
+ 43 10
= 242 2
imp 243 4
all 244
imp 245 4
imp 246 162
imp 7 162
= 197 0
imp 249 4
imp 107 250
imp 251 4
imp 252 4
all 253
imp 254 4
= 11 43
imp 256 4
all 257
imp 258 4
* 43 10
= 260 12
imp 261 4
all 262
imp 263 4
imp 264 4
imp 8 265
imp 259 266
imp 267 4
imp 255 268
imp 269 4
imp 270 4
imp 248 271
imp 272 4
imp 273 4
imp 247 274
imp 275 4
imp 276 4
all 277
imp 278 4
v n6
= 29 280
imp 281 4
all 282
imp 283 4
v n8
* 12 285
s 286
+ 287 10
= 288 59
imp 289 4
all 290
imp 291 4
+ 64 286
= 43 293
imp 294 4
all 295
imp 296 4
imp 297 4
imp 292 298
imp 299 4
imp 52 300
imp 284 301
all 302
all 303
s 43
* 305 12
s 306
= 78 307
imp 308 4
all 309
imp 310 4
* 10 307
+ 312 0
= 6 313
imp 314 4
all 315
imp 316 4
imp 317 4
imp 311 318
imp 319 4
imp 320 4
imp 304 321
imp 322 4
imp 323 4
imp 27 324
imp 325 4
imp 326 4
all 327
imp 328 4
imp 329 4
all 330
imp 331 4
= 108 0
imp 333 4
all 334
imp 335 4
imp 332 336
all 337
s 280
= 29 339
imp 340 4
all 341
imp 342 4
imp 343 301
all 344
all 345
s 305
* 347 12
s 348
= 78 349
imp 350 4
all 351
imp 352 4
* 10 349
+ 354 0
= 6 355
imp 356 4
all 357
imp 358 4
imp 359 4
imp 353 360
imp 361 4
imp 362 4
imp 346 363
imp 364 4
imp 365 4
imp 27 366
imp 367 4
imp 368 4
all 369
imp 370 4
imp 371 4
all 372
imp 373 4
imp 336 4
imp 374 375
all 376
imp 377 4
imp 338 378
imp 379 4
imp 279 380
imp 380 279
imp 382 4
imp 381 383
imp 384 4
imp 241 385
imp 240 386
all 387
all 388
all 389
= 12 2
imp 391 4
= 10 1
imp 393 4
imp 380 4
all 395
imp 396 4
imp 394 397
imp 392 398
all 399
all 400
imp 284 73
all 402
all 403
imp 404 321
imp 405 4
imp 406 4
imp 27 407
imp 408 4
imp 409 4
all 410
imp 411 4
imp 412 4
all 413
imp 414 4
imp 415 112
all 416
imp 343 73
all 418
all 419
imp 420 363
imp 421 4
imp 422 4
imp 27 423
imp 424 4
imp 425 4
all 426
imp 427 4
imp 428 4
all 429
imp 430 4
imp 431 151
all 432
imp 433 4
imp 417 434
imp 435 4
imp 436 230
imp 156 437
imp 8 438
imp 5 439
all 440
all 441
all 442
all 443
imp 444 4
imp 401 445
imp 446 4
imp 447 4
imp 390 448
imp 449 4
imp 450 4
imp 238 451
imp 452 4"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
imp 186 89
imp 1329 204
all 1330
all 1331
imp 216 89
all 1333
imp 1334 89
imp 1335 191
all 1336
imp 965 89
= 232 5
imp 1339 89
all 1340
imp 1341 89
imp 1338 1342
imp 192 1343
all 1344
+ 267 1
= 1346 51
imp 1347 89
all 1348
imp 1349 89
imp 1350 1218
= 112 0
imp 1352 1218
imp 1165 1250
all 1354
all 1355
= 737 1170
imp 1357 89
all 1358
imp 1359 89
+ 1175 112
= 17 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1360 1366
imp 1367 89
imp 1368 89
imp 1356 1369
imp 1370 89
imp 1371 89
imp 247 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
* 1 17
= 1381 127
imp 1382 89
imp 1380 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1352 89
= 1268 17
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1389 1394
imp 1233 1395
imp 1396 89
imp 1388 1397
imp 1398 89
imp 1399 89
imp 1353 1400
imp 1401 89
imp 1402 89
imp 1351 1403
imp 1404 89
imp 1209 1265
imp 1405 1406
all 1407
all 1408
all 1409
all 1410
all 1411
= 128 51
imp 1413 89
all 1414
imp 1415 89
= 5 0
imp 1416 1417
imp 1218 1417
imp 1265 89
imp 1209 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
= 232 127
imp 1426 89
all 1427
imp 1428 89
* 127 1
= 1430 5
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1219 1435
imp 1429 1436
imp 1437 89
imp 1425 1438
imp 1439 89
imp 1440 89
imp 1419 1441
imp 1442 89
imp 1443 89
imp 1418 1444
imp 1445 89
all 1406
imp 1446 1447
all 1448
all 1449
all 1450
all 1451
imp 1446 1437
all 1453
all 1454
all 1455
all 1456
* 5 0
s 1458
+ 1459 1
= 1460 273
imp 1461 89
all 1462
imp 1463 89
+ 278 1458
= 127 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1464 1470
imp 1471 89
imp 266 1472
imp 865 1473
all 1474
all 1475
imp 1476 981
imp 1477 89
imp 1478 89
imp 247 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 191
all 1488
all 1489
= 48 5
imp 1491 89
all 1492
imp 1493 89
imp 1494 191
all 1495
imp 1446 1418
all 1497
all 1498
all 1499
all 1500
= 112 51
imp 1502 89
imp 1209 569
all 1504
= 169 1281
imp 1506 89
all 1507
imp 1508 89
imp 1509 1100
all 1510
all 1511
s 635
* 1513 5
s 1514
= 737 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 112
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
imp 1528 89
imp 1512 1529
imp 1530 89
imp 1531 89
imp 247 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 569 89
imp 1540 1541
all 1542
imp 1543 89
imp 1505 1544
imp 1545 89
imp 1350 1417
imp 1352 1417
= 64 127
imp 1549 89
imp 1264 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1389 1273
imp 1233 1556
imp 1557 89
imp 1555 1558
imp 1559 89
imp 1560 89
imp 1548 1561
imp 1562 89
imp 1563 89
imp 1547 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 104
imp 1546 1570
imp 1219 1571
imp 1503 1572
all 1573
all 1574
all 1575
all 1576
imp 1446 1505
all 1578
all 1579
all 1580
all 1581
= 169 51
imp 1583 89
all 1584
imp 1585 89
imp 1586 287
all 1587
all 1588
* 231 5
s 1590
= 737 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 112
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
imp 1604 89
imp 1589 1605
imp 1606 89
imp 1607 89
imp 247 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
all 1616
= 17 51
imp 1618 89
imp 1417 89
imp 1446 89
all 1621
imp 1622 89
imp 755 1012
all 1624
all 1625
imp 1626 849
imp 1627 89
imp 1628 89
imp 247 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 488
all 1638
imp 865 1012
all 1640
all 1641
imp 1642 981
imp 1643 89
imp 1644 89
imp 247 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 488 89
imp 1653 1654
all 1655
imp 1656 89
imp 1639 1657
imp 1658 89
imp 1623 1659
imp 1620 1660
imp 1619 1661
all 1662
all 1663
all 1664
= 634 112
imp 1666 89
all 1667
imp 1668 89
s 146
+ 1670 1
= 1671 148
imp 1672 89
all 1673
imp 1674 89
imp 108 1675
imp 313 1676
imp 1669 1677
all 1678
all 1679
all 1680
all 1681
imp 1623 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1659 1623
imp 1688 89
imp 1660 1689
imp 1690 89
imp 1620 1691
imp 1619 1692
all 1693
all 1694
all 1695
= 5 51
imp 1697 89
imp 1659 89
all 1699
imp 1700 89
imp 192 1701
imp 1698 1702
all 1703
all 1704
imp 1114 569
all 1706
imp 865 1100
all 1708
all 1709
imp 1710 981
imp 1711 89
imp 1712 89
imp 247 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 1541
all 1722
imp 1723 89
imp 1707 1724
imp 1725 89
imp 1726 104
imp 1546 1727
imp 1219 1728
imp 1503 1729
all 1730
all 1731
all 1732
all 1733
imp 1734 89
imp 1705 1735
imp 1736 89
imp 1737 89
imp 1696 1738
imp 1739 89
hyp
mp 1577 1741 1741
mp 1696 1741 1741
mp 1705 1741 1741
mp 1734 1744 1741
intro 1745
mp 1737 1743 1746
intro 1747
mp 1740 1742 1748
intro 1749
intro 1750
= 127 51
imp 1752 89
imp 1380 440
all 1754
s 762
= 169 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 1250
all 1761
all 1762
s 861
* 1764 5
s 1765
= 737 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 112
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 1779 89
imp 1763 1780
imp 1781 89
imp 1782 89
imp 247 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 440 89
imp 1791 1792
all 1793
imp 1794 89
imp 1755 1795
imp 1796 89
+ 584 1
= 1798 51
imp 1799 89
all 1800
imp 1801 89
imp 1802 1417
= 127 0
imp 1804 1417
v n11
* 5 1806
s 1807
+ 1808 1
= 1809 273
imp 1810 89
all 1811
imp 1812 89
+ 278 1807
= 127 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1813 1819
imp 1820 89
imp 266 1821
imp 996 1822
all 1823
all 1824
imp 1825 1031
imp 1826 89
imp 1827 89
imp 247 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
= 64 267
imp 1837 89
imp 1836 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
= 232 584
imp 1844 89
all 1845
imp 1846 89
imp 1804 89
* 584 1
= 1849 5
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1847 1855
imp 1856 89
imp 1843 1857
imp 1858 89
imp 1859 89
imp 1805 1860
imp 1861 89
imp 1862 89
imp 1803 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
= 17 1
imp 1868 1869
imp 1797 1870
imp 1389 1871
imp 1753 1872
= 267 51
imp 1874 89
= 59 584
imp 1876 89
all 1877
imp 1878 89
imp 1836 1879
all 1880
imp 1509 1822
all 1882
all 1883
imp 1884 1529
imp 1885 89
imp 1886 89
imp 247 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1879 89
imp 1895 1896
all 1897
imp 1898 89
imp 1881 1899
imp 1900 89
+ 591 1
= 1902 51
imp 1903 89
all 1904
imp 1905 89
imp 1906 1417
= 267 0
imp 1908 1417
v n12
* 5 1910
s 1911
+ 1912 1
= 1913 273
imp 1914 89
all 1915
imp 1916 89
+ 278 1911
= 127 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
imp 266 1925
imp 996 1926
all 1927
all 1928
imp 1929 1031
imp 1930 89
imp 1931 89
imp 247 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
= 64 584
imp 1941 89
imp 1940 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
= 232 591
imp 1948 89
all 1949
imp 1950 89
imp 1908 89
* 591 1
= 1953 5
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1951 1959
imp 1960 89
imp 1947 1961
imp 1962 89
imp 1963 89
imp 1909 1964
imp 1965 89
imp 1966 89
imp 1907 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 104
imp 1901 1973
imp 1848 1974
imp 1875 1975
all 1976
= 584 51
imp 1978 89
imp 1940 569
all 1980
imp 1509 1926
all 1982
all 1983
imp 1984 1529
imp 1985 89
imp 1986 89
imp 247 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 1541
all 1996
imp 1997 89
imp 1981 1998
imp 1999 89
+ 762 1
= 2001 51
imp 2002 89
all 2003
imp 2004 89
imp 2005 1417
v n13
* 5 2007
s 2008
+ 2009 1
= 2010 273
imp 2011 89
all 2012
imp 2013 89
+ 278 2008
= 127 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
imp 266 2022
imp 996 2023
all 2024
all 2025
imp 2026 1031
imp 2027 89
imp 2028 89
imp 247 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 1550
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
= 232 762
imp 2043 89
all 2044
imp 2045 89
* 762 1
= 2047 5
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 1389 2052
imp 2046 2053
imp 2054 89
imp 2042 2055
imp 2056 89
imp 2057 89
imp 1548 2058
imp 2059 89
imp 2060 89
imp 2006 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 104
imp 2000 2067
imp 1219 2068
imp 1979 2069
all 2070
all 2071
spec 1576 112 1741
spec 2072 17 2073
spec 1977 5 2074
spec 1873 1 2075
mp 1503 2076 1741
mp 1219 2077 1741
mp 1546 2078 1741
imp 1569 1726
imp 1726 1569
imp 2081 89
imp 2080 2082
imp 755 1250
all 2084
all 2085
imp 2086 849
imp 2087 89
imp 2088 89
imp 247 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 440
all 2098
imp 865 1250
all 2100
all 2101
imp 2102 981
imp 2103 89
imp 2104 89
imp 247 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 1792
all 2114
imp 2115 89
imp 2099 2116
imp 2117 89
imp 1868 2118
imp 2118 1868
imp 2120 89
imp 2119 2121
imp 2122 89
imp 1389 2123
imp 1753 2124
imp 1940 1420
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1219 1958
imp 1951 2131
imp 2132 89
imp 2130 2133
imp 2134 89
imp 2135 89
imp 1419 2136
imp 2137 89
imp 2138 89
imp 1907 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 755 1822
all 2145
all 2146
imp 2147 849
imp 2148 89
imp 2149 89
imp 247 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 488
all 2159
imp 865 1822
all 2161
all 2162
imp 2163 981
imp 2164 89
imp 2165 89
imp 247 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1654
all 2175
imp 2176 89
imp 2160 2177
imp 2178 89
imp 2144 2179
imp 2179 2144
imp 2181 89
imp 2180 2182
imp 2183 89
imp 1620 2184
imp 1875 2185
all 2186
spec 1695 112 1741
spec 2187 17 2188
spec 2125 1 2189
mp 1503 2190 1741
mp 1219 2191 1741
mp 2081 1741 1741
intro 2193
intro 2194
mp 2083 2192 2195
intro 2196
dne 2197
mp 1726 2198 1741
mp 1569 2079 2199
intro 2200
intro 2201
intro 2202
intro 2203
gen 2204
gen 2205
gen 2206
gen 2207
mp 1734 1751 2208
intro 2209
imp 1264 1420
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 1219 1273
imp 1233 2216
imp 2217 89
imp 2215 2218
imp 2219 89
imp 2220 89
imp 1419 2221
imp 2222 89
imp 2223 89
imp 1547 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
spec 1686 5 1741
spec 2232 1 2233
imp 1726 89
all 2235
imp 2236 89
imp 2118 89
all 2238
imp 2239 89
spec 2238 5 1741
imp 1380 1550
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 1558
imp 2247 89
imp 2248 89
imp 1353 2249
imp 2250 89
imp 2251 89
imp 1351 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 1389 2119
imp 1753 2258
imp 1620 2180
imp 1875 2260
all 2261
spec 1664 112 1741
spec 2262 17 2263
spec 2259 5 2264
mp 1503 2265 1741
mp 1219 2266 1741
spec 2255 1 1741
mp 1446 2268 1741
intro 2269
mp 2257 2267 2270
mp 1546 2241 2271
intro 2272
mp 2240 1741 2273
intro 2274
gen 2275
mp 1622 1741 2276
intro 2277
dne 2278
mp 2237 1741 2279
intro 2280
gen 2281
mp 1684 2234 2282
intro 2283
dne 2284
intro 2285
intro 2286
gen 2287
gen 2288
mp 1705 2210 2289
intro 2290
imp 1219 2080
imp 1503 2292
imp 1836 1420
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 1219 1854
imp 1847 2299
imp 2300 89
imp 2298 2301
imp 2302 89
imp 2303 89
imp 1419 2304
imp 2305 89
imp 2306 89
imp 1803 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2097 488
all 2313
imp 2113 1654
all 2315
imp 2316 89
imp 2314 2317
imp 2318 89
imp 2312 2319
imp 1620 2320
imp 1753 2321
all 2322
spec 1664 17 1741
spec 2323 5 2324
spec 2293 1 2325
mp 1619 2326 1741
mp 1620 2327 1741
mp 1623 2328 1741
intro 2329
mp 1660 1741 2330
imp 1569 89
all 2332
imp 2312 89
all 2334
imp 2335 89
spec 1686 17 1741
spec 2336 5 2337
imp 1802 1352
imp 1804 1352
imp 1277 1822
all 2341
all 2342
imp 2343 1297
imp 2344 89
imp 2345 89
imp 247 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 1838
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 1857
imp 2360 89
imp 2361 89
imp 2340 2362
imp 2363 89
imp 2364 89
imp 2339 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 1802 1218
imp 1804 1218
imp 1165 1822
all 2373
all 2374
imp 2375 1369
imp 2376 89
imp 2377 89
imp 247 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 1838
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 1857
imp 2392 89
imp 2393 89
imp 2372 2394
imp 2395 89
imp 2396 89
imp 2371 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
= 1 112
imp 2354 1879
all 2404
s 795
= 169 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 1822
all 2411
all 2412
s 1281
* 2414 5
s 2415
= 737 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 112
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2413 2430
imp 2431 89
imp 2432 89
imp 247 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 1896
all 2442
imp 2443 89
imp 2405 2444
imp 2445 89
= 112 1
imp 1972 2447
imp 2446 2448
imp 1848 2449
imp 1875 2450
= 59 591
imp 2452 89
all 2453
imp 2454 89
imp 1940 2455
all 2456
imp 2455 89
imp 1995 2458
all 2459
imp 2460 89
imp 2457 2461
imp 2462 89
= 584 0
imp 2464 1417
= 64 591
imp 2466 89
imp 2037 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2464 89
imp 2473 2052
imp 2046 2474
imp 2475 89
imp 2472 2476
imp 2477 89
imp 2478 89
imp 2465 2479
imp 2480 89
imp 2481 89
imp 2006 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 104
imp 2463 2488
imp 1952 2489
imp 1979 2490
all 2491
= 591 51
imp 2493 89
imp 2037 569
all 2495
imp 1509 2023
all 2497
all 2498
imp 2499 1529
imp 2500 89
imp 2501 89
imp 247 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 1541
all 2511
imp 2512 89
imp 2496 2513
imp 2514 89
+ 795 1
= 2516 51
imp 2517 89
all 2518
imp 2519 89
imp 2520 1417
v n14
* 5 2522
s 2523
+ 2524 1
= 2525 273
imp 2526 89
all 2527
imp 2528 89
+ 278 2523
= 127 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
imp 266 2537
imp 996 2538
all 2539
all 2540
imp 2541 1031
imp 2542 89
imp 2543 89
imp 247 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 1550
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
= 232 795
imp 2558 89
all 2559
imp 2560 89
* 795 1
= 2562 5
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 1389 2567
imp 2561 2568
imp 2569 89
imp 2557 2570
imp 2571 89
imp 2572 89
imp 1548 2573
imp 2574 89
imp 2575 89
imp 2521 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 104
imp 2515 2582
imp 1219 2583
imp 2494 2584
all 2585
all 2586
spec 1576 127 1741
spec 2587 112 2588
spec 2492 17 2589
spec 2451 5 2590
mp 1753 2591 1741
mp 1389 2592 1741
mp 1797 2593 1741
mp 2402 2594 1741
refl 17
law 2596
subst 2403 17 5 2595 2597
subst 1972 5 17 2598 1741
intro 2599
spec 2400 1 1741
mp 1566 2601 1741
intro 2602
mp 2402 2600 2603
mp 2370 1741 2604
intro 2605
gen 2606
mp 1568 1741 2607
intro 2608
dne 2609
mp 2257 1741 2610
intro 2611
gen 2612
mp 2333 2338 2613
intro 2614
dne 2615
intro 2616
mp 1688 2331 2617
intro 2618
intro 2619
intro 2620
gen 2621
gen 2622
gen 2623
mp 1696 2291 2624
intro 2625
imp 451 2232
all 2627
all 2628
= 7 6
imp 2630 89
all 2631
imp 2632 89
= 7 168
imp 2634 89
all 2635
imp 2636 89
imp 2637 2232
imp 451 2336
all 2639
spec 2640 193 1741
spec 2638 1 2641
spec 92 193 1741
mp 2633 2642 2643
gen 2644
intro 2645
all 2638
imp 2628 2647
all 2648
= 7 0
imp 2650 89
all 2651
imp 2652 89
imp 2653 1685
all 2654
ind 2628
spec 181 1 1741
imp 97 186
imp 251 2658
= 737 17
imp 2660 89
all 2661
imp 2662 89
= 737 5
imp 2664 89
all 2665
imp 2666 89
imp 108 2667
imp 2663 2668
all 2669
spec 125 193 1741
spec 2670 0 2671
spec 2659 1 2672
mp 2653 2673 1741
spec 97 1 1741
mp 97 2674 2675
mp 180 2657 2676
intro 2677
dne 2678
intro 2679
gen 2680
mp 2655 2656 2681
= 113 51
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 916 89
= 0 0
imp 1416 2689
imp 1417 2689
imp 251 1100
all 2692
all 2693
imp 2694 953
imp 2695 89
imp 2696 89
imp 247 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
= 64 17
imp 2706 89
imp 2705 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 1620 1435
imp 1429 2713
imp 2714 89
imp 2712 2715
imp 2716 89
imp 2717 89
imp 2691 2718
imp 2719 89
imp 2720 89
imp 2690 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
spec 2230 0 1741
imp 2686 2689
imp 191 2689
imp 251 1012
all 2730
all 2731
imp 2732 953
imp 2733 89
imp 2734 89
imp 247 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
= 64 5
imp 2744 89
imp 2743 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
= 232 112
imp 2751 89
all 2752
imp 2753 89
imp 192 2688
imp 2754 2755
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2759 89
imp 2729 2760
imp 2761 89
imp 2762 89
imp 2728 2763
imp 2764 89
spec 2724 1 1741
refl 0
law 2767
intro 2768
mp 2728 1741 2769
mp 2729 1741 2769
imp 251 845
all 2772
all 2773
imp 2774 291
imp 2775 89
imp 2776 89
imp 247 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 56 89
imp 2785 2786
imp 2787 89
spec 2748 51 1741
spec 302 17 1741
mp 2785 1741 2790
spec 56 1 1741
mp 56 2791 2792
intro 2793
mp 2788 2789 2794
intro 2795
mp 2750 1741 2796
intro 1741
intro 2798
mp 2756 2797 2799
intro 2800
mp 2759 2771 2801
intro 2802
mp 2762 2770 2803
intro 2804
mp 2765 2766 2805
intro 2806
mp 2726 2727 2807
intro 2808
mp 2232 1741 2809
intro 2810
imp 1836 1550
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 1389 1854
imp 1847 2817
imp 2818 89
imp 2816 2819
imp 2820 89
imp 2821 89
imp 1548 2822
imp 2823 89
imp 2824 89
imp 1803 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2144 89
all 2834
imp 2835 89
imp 495 2836
spec 2837 1 1741
+ 234 1
= 2839 17
imp 2840 89
all 2841
imp 2842 89
= 7 234
imp 2844 89
all 2845
imp 2846 89
* 51 17
s 2848
= 169 2849
imp 2850 89
all 2851
imp 2852 89
+ 2849 1
= 2854 5
imp 2855 89
all 2856
imp 2857 89
imp 2858 186
imp 2853 2859
s 55
spec 2670 2861 2671
spec 2860 5 2862
= 193 2861
= 6 1
imp 2865 186
spec 110 193 1741
spec 2866 2861 2867
= 1 234
= 234 1
+ 1 51
spec 15 1 1741
spec 14 51 2872
+ 5 51
= 1 2874
= 2874 1
+ 1 0
s 2877
+ 5 0
s 2879
= 2880 193
add0 1
law 2882
refl 2878
law 2884
subst 2881 2877 1 2883 2885
addS 1 0
law 2887
subst 2876 2878 193 2886 2888
refl 2871
law 2890
subst 2875 2871 193 2889 2891
= 234 193
refl 2861
law 2894
subst 2893 55 1 2792 2895
subst 2870 193 2871 2892 2896
subst 2870 2871 304 2873 2897
subst 2869 2861 304 2898 2895
subst 2865 2871 304 2873 2892
subst 2865 304 2861 2899 2900
mp 2864 2868 2901
mp 2847 2863 2902
* 127 5
+ 2904 1
= 2905 17
imp 2906 89
all 2907
imp 2908 89
= 2839 2904
imp 2910 89
all 2911
imp 2912 89
* 267 17
= 2854 2914
imp 2915 89
all 2916
imp 2917 89
+ 2914 1
= 2919 5
imp 2920 89
all 2921
imp 2922 89
imp 2923 2858
imp 2918 2924
* 51 112
s 2926
+ 2927 1
= 2928 17
imp 2929 89
all 2930
imp 2931 89
= 2928 5
imp 2933 89
all 2934
imp 2935 89
imp 108 2936
imp 2932 2937
all 2938
spec 125 2861 1741
spec 2939 326 2940
spec 2925 5 2941
* 267 5
= 2854 2943
imp 2944 89
all 2945
imp 2946 89
imp 108 2947
imp 313 2948
imp 1233 2949
* 584 5
= 2854 2951
imp 2952 89
all 2953
imp 2954 89
imp 108 2955
imp 313 2956
imp 1847 2957
all 2958
= 2854 148
imp 2960 89
all 2961
imp 2962 89
imp 108 2963
imp 313 2964
imp 2754 2965
all 2966
all 2967
spec 1681 51 1741
spec 2968 112 2969
spec 2959 1 2970
spec 2950 1 2971
imp 1416 89
= 1346 5
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
= 7 267
imp 2979 89
all 2980
imp 2981 89
imp 2978 2982
spec 631 112 1741
spec 2983 51 2984
mp 2973 2985 1741
mp 1429 2972 2986
= 0 1
imp 2988 89
imp 2989 317
imp 97 2990
spec 210 0 1741
spec 2991 1 2992
mp 97 2993 2675
= 1430 0
= 1 5
refl 1
law 2997
subst 2996 1 0 1741 2998
mul0 112
law 3000
subst 2995 0 1 2999 3001
= 1 2904
refl 326
law 3004
subst 3003 326 5 1741 3005
subst 1869 326 0 3002 3006
mp 1417 1741 3007
intro 3008
subst 191 0 1 1741 2768
mp 191 3009 3010
intro 3011
mp 2989 2994 3012
mp 317 2987 3013
spec 92 1 1741
mp 92 3014 3015
mp 2913 2942 3016
= 2904 1
imp 3018 2923
spec 110 326 1741
spec 3019 5 3020
mp 913 3021 1741
mp 2909 3017 3022
mp 2843 2903 3023
mp 451 2838 3024
imp 1940 1838
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 1848 1958
imp 1951 3031
imp 3032 89
imp 3030 3033
imp 3034 89
imp 3035 89
imp 1805 3036
imp 3037 89
imp 3038 89
imp 1907 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 2037 1942
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 1952 2052
imp 2046 3053
imp 3054 89
imp 3052 3055
imp 3056 89
imp 3057 89
imp 1909 3058
imp 3059 89
imp 3060 89
imp 2006 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 2552 2467
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 2473 2567
imp 2561 3075
imp 3076 89
imp 3074 3077
imp 3078 89
imp 3079 89
imp 2465 3080
imp 3081 89
imp 3082 89
imp 2521 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
= 371 0
imp 2005 3092
imp 1908 3092
imp 2410 2023
all 3095
all 3096
imp 3097 2430
imp 3098 89
imp 3099 89
imp 247 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 1942
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 3055
imp 3114 89
imp 3115 89
imp 3094 3116
imp 3117 89
imp 3118 89
imp 3093 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
spec 3089 168 1741
= 168 0
imp 1906 3126
imp 1804 3126
imp 1760 1926
all 3129
all 3130
imp 3131 1780
imp 3132 89
imp 3133 89
imp 247 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
= 1381 267
imp 3143 89
imp 3142 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
= 1953 17
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 1848 3154
imp 1951 3155
imp 3156 89
imp 3149 3157
imp 3158 89
imp 3159 89
imp 3128 3160
imp 3161 89
imp 3162 89
imp 3127 3163
imp 3164 89
spec 3122 5 1741
mp 1906 1741 1741
intro 3167
dne 3168
intro 3169
mp 3127 1741 3170
mp 1804 1741 1741
intro 3172
dne 3173
intro 3174
mp 3128 1741 3175
* 112 795
s 3177
+ 3178 1
= 3179 1515
imp 3180 89
all 3181
imp 3182 89
+ 1520 3177
= 17 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3183 3189
imp 3190 89
imp 3191 89
imp 1884 3192
imp 3193 89
imp 3194 89
imp 247 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
* 1 584
* 3204 5
= 3205 127
imp 3206 89
imp 3203 3207
imp 3208 89
spec 3147 3204 1741
imp 1165 1926
all 3211
all 3212
imp 3213 1369
imp 3214 89
imp 3215 89
imp 247 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
* 112 1234
s 3225
+ 3226 1
= 3227 1766
imp 3228 89
all 3229
imp 3230 89
+ 1771 3225
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
imp 3131 3240
imp 3241 89
imp 3242 89
imp 247 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3224 3251
imp 755 2023
all 3253
all 3254
imp 3255 849
imp 3256 89
imp 3257 89
imp 247 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 865 2023
all 3267
all 3268
* 112 1806
s 3270
+ 3271 1
= 3272 874
imp 3273 89
all 3274
imp 3275 89
+ 879 3270
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 3269 3285
imp 3286 89
imp 3287 89
imp 247 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3266 3296
all 3297
spec 902 584 1741
spec 3298 17 3299
spec 3252 1 3300
mp 1836 3301 1741
mp 3203 1741 3302
* 830 17
= 3304 1
* 584 64
* 5 17
* 591 3307
= 3308 1
* 584 112
= 3308 1953
refl 3306
law 3312
subst 3311 64 112 1741 3313
subst 3309 3310 127 1741 3314
* 1 922
= 1 3308
* 1 2951
* 591 17
* 5 3319
= 3320 59
* 1 591
= 1953 3322
spec 66 584 1741
spec 3323 5 3324
refl 3318
law 3326
subst 3321 2951 922 3325 3327
* 830 1
* 5 1953
= 3329 3330
spec 86 1 1741
spec 85 584 3332
spec 3331 5 3333
* 1849 5
* 591 5
* 3336 17
= 3337 1381
spec 3323 1 3324
refl 3335
law 3340
subst 3338 1849 3204 3339 3341
= 1 3337
* 3336 1
* 591 59
= 3344 3345
* 762 5
* 3347 1
* 762 59
= 3348 3349
all 3350
spec 86 584 1741
spec 3351 1 3352
spec 3346 5 3353
subst 3343 3335 3306 3354 3341
subst 3309 3335 3205 3342 3355
subst 3309 3205 3318 3334 3356
subst 3309 3318 3316 3328 3357
subst 3317 3306 3316 3358 3313
subst 3305 3318 3316 3328 3334
subst 3305 3316 3306 3359 3360
subst 3305 3306 127 3315 3361
mp 3206 3303 3362
intro 3363
mp 3209 3210 3364
intro 3365
mp 3149 1741 3366
mp 1951 1741 1741
= 267 1
= 1953 0
= 1 127
refl 112
law 3372
subst 3371 112 0 1741 3373
mul0 584
law 3375
subst 3370 0 112 3374 3376
* 591 127
= 1 3378
refl 3310
law 3380
subst 3379 3310 127 1741 3381
subst 3369 3310 0 3377 3382
mp 1804 1741 3383
intro 3384
mp 1389 3368 3385
intro 3386
intro 3387
mp 3156 3367 3388
intro 3389
mp 3159 3176 3390
intro 3391
mp 3162 3171 3392
intro 3393
mp 3165 3166 3394
intro 3395
mp 3124 3125 3396
intro 3397
intro 3398
mp 1265 1741 1741
intro 3400
intro 3401
mp 2294 1741 3402
intro 3403
dne 3404
mp 1265 3399 3405
intro 3406
mp 1836 1741 1741
intro 3408
intro 3409
mp 2294 1741 3410
intro 3411
dne 3412
mp 1836 3407 3413
intro 3414
mp 2295 3415 1741
mp 3091 1741 3416
intro 3417
gen 3418
mp 2297 1741 3419
intro 3420
dne 3421
intro 3422
mp 2300 1741 1741
intro 3424
intro 3425
mp 2302 1741 3426
intro 3427
dne 3428
mp 2300 3423 3429
intro 3430
mp 2298 1741 1741
intro 3432
intro 3433
mp 2302 1741 3434
intro 3435
dne 3436
mp 2298 3431 3437
intro 3438
mp 2303 1741 1741
intro 3440
intro 3441
mp 2305 1741 3442
intro 3443
dne 3444
mp 2303 3439 3445
intro 3446
mp 1419 1741 1741
intro 3448
intro 3449
mp 2305 1741 3450
intro 3451
dne 3452
mp 1419 3447 3453
intro 3454
mp 2306 1741 1741
intro 3456
intro 3457
mp 2308 1741 3458
intro 3459
dne 3460
mp 2306 3455 3461
intro 3462
mp 1803 1741 1741
intro 3464
intro 3465
mp 2308 1741 3466
intro 3467
dne 3468
mp 1803 3463 3469
intro 3470
mp 2309 3471 1741
mp 3069 1741 3472
intro 3473
gen 3474
mp 2311 1741 3475
intro 3476
dne 3477
mp 3047 1741 3478
intro 3479
gen 3480
mp 2335 3025 3481
intro 3482
dne 3483
mp 2833 1741 3484
intro 3485
gen 3486
mp 915 1741 3487
intro 3488
dne 3489
mp 2232 1741 3490
intro 3491
mp 2688 2811 3492
intro 3493
dne 3494
mp 2232 1741 3495
intro 3496
mp 191 1741 1741
intro 3498
dne 3499
intro 3500
intro 3501
mp 2756 2797 3502
intro 3503
mp 2759 2771 3504
intro 3505
mp 2762 2770 3506
intro 3507
mp 2765 2766 3508
intro 3509
mp 2726 2727 3510
intro 3511
mp 2232 1741 3512
intro 3513
mp 192 3497 3514
intro 3515
dne 3516
mp 2232 1741 3517
intro 3518
= 232 51
imp 3520 89
all 3521
imp 3522 89
spec 181 51 1741
imp 707 1342
imp 1429 3525
= 232 17
imp 3527 89
all 3528
imp 3529 89
imp 108 1342
imp 3530 3531
all 3532
spec 125 231 1741
spec 3533 17 3534
spec 3526 51 3535
mp 2754 3536 1741
mp 2686 3537 1741
mp 3523 3524 3538
intro 3539
dne 3540
intro 3541
intro 3542
mp 2756 2797 3543
intro 3544
mp 2759 2771 3545
intro 3546
mp 2762 2770 3547
intro 3548
mp 2765 2766 3549
intro 3550
mp 2726 2727 3551
intro 3552
mp 2232 1741 3553
intro 3554
mp 2687 3519 3555
intro 3556
dne 3557
intro 3558
= 7 127
imp 3560 89
all 3561
imp 3562 89
imp 3563 2836
spec 3564 1 1741
imp 121 186
imp 812 3566
spec 2670 5 2671
spec 3567 17 3568
mp 451 3569 1741
= 737 6
imp 3571 89
all 3572
imp 3573 89
imp 3574 121
spec 340 5 1741
spec 3575 17 3576
mp 658 3577 1741
mp 447 3570 3578
mp 495 3565 3579
intro 3580
gen 3581
mp 2640 3559 3582
intro 3583
gen 3584
intro 3585
gen 3586
mp 2649 2682 3587
mp 2629 2646 3588
gen 3589
mp 1687 2626 3590
intro 3591
* 633 17
+ 3593 1
= 3594 148
imp 3595 89
all 3596
imp 3597 89
= 1671 3593
imp 3599 89
all 3600
imp 3601 89
* 635 112
= 1125 3603
imp 3604 89
all 3605
imp 3606 89
+ 3603 1
= 3608 5
imp 3609 89
all 3610
imp 3611 89
= 1125 5
imp 3613 89
all 3614
imp 3615 89
imp 3612 3616
imp 3607 3617
* 584 127
s 3619
+ 3620 1
= 3621 17
imp 3622 89
all 3623
imp 3624 89
= 3621 5
imp 3626 89
all 3627
imp 3628 89
imp 108 3629
imp 3625 3630
all 3631
* 371 5
s 148
spec 125 3634 1741
spec 3632 3633 3635
spec 3618 70 3636
+ 146 51
+ 3638 1
= 3639 3593
imp 3640 89
all 3641
imp 3642 89
= 1671 3638
imp 3644 89
all 3645
imp 3646 89
+ 1123 51
= 1125 3648
imp 3649 89
all 3650
imp 3651 89
+ 3648 1
= 3653 5
imp 3654 89
all 3655
imp 3656 89
imp 3657 3616
imp 3652 3658
+ 148 51
spec 3632 3660 3635
spec 3659 3633 3661
= 3634 3660
= 1670 1
imp 3664 3616
spec 110 3634 1741
spec 3665 3660 3666
* 5 112
+ 51 3668
= 1 3638
= 3638 1
+ 3668 51
* 17 127
+ 3673 1
+ 1 3673
= 3674 3675
spec 15 3668 1741
spec 3676 51 3677
= 3638 2871
* 1 127
= 1430 3680
spec 66 112 1741
spec 3681 5 3682
refl 3660
law 3684
subst 3679 148 3668 3683 3685
subst 3671 3672 3669 3678 3686
subst 3670 3660 3669 3687 3685
s 3668
+ 3673 51
= 1 3690
= 3690 1
+ 3668 0
s 3693
+ 3673 0
s 3695
= 3696 193
add0 3668
law 3698
refl 3694
law 3700
subst 3697 3693 3668 3699 3701
addS 3668 0
law 3703
subst 3692 3694 3689 3702 3704
refl 3672
law 3706
subst 3691 3672 3689 3705 3707
= 1670 193
refl 3634
law 3710
subst 3709 148 3668 3683 3711
subst 3664 3689 3672 3708 3712
subst 3664 3672 3669 3678 3713
subst 3664 3669 3660 3688 3714
mp 3663 3667 3715
mp 3647 3662 3716
+ 146 17
+ 3718 1
= 3719 3593
imp 3720 89
all 3721
imp 3722 89
= 3639 3718
imp 3724 89
all 3725
imp 3726 89
+ 1123 112
= 3653 3728
imp 3729 89
all 3730
imp 3731 89
+ 3728 1
= 3733 5
imp 3734 89
all 3735
imp 3736 89
imp 3737 3657
imp 3732 3738
+ 3619 51
+ 3740 1
= 3741 17
imp 3742 89
all 3743
imp 3744 89
= 3741 5
imp 3746 89
all 3747
imp 3748 89
imp 108 3749
imp 3745 3750
all 3751
+ 148 5
spec 125 3660 1741
spec 3752 3753 3754
spec 3739 3633 3755
= 147 146
imp 3757 89
all 3758
imp 3759 89
+ 1123 1
= 3761 1123
imp 3762 89
all 3763
imp 3764 89
+ 1123 5
= 3653 3766
imp 3767 89
all 3768
imp 3769 89
imp 317 3770
imp 3765 3771
+ 3619 1
= 3773 3619
imp 3774 89
all 3775
imp 3776 89
+ 3619 17
+ 3778 1
+ 3619 5
= 3779 3780
imp 3781 89
all 3782
imp 3783 89
imp 108 3784
imp 3777 3785
all 3786
* 591 267
+ 3788 1
= 3789 112
imp 3790 89
all 3791
imp 3792 89
+ 3788 17
+ 3794 1
= 3795 135
imp 3796 89
all 3797
imp 3798 89
imp 108 3799
imp 3793 3800
all 3801
all 3802
spec 144 148 1741
spec 3803 148 3804
spec 3787 51 3805
spec 3772 5 3806
spec 92 148 1741
mp 3760 3807 3808
mp 313 3809 1741
mp 3727 3756 3810
= 3753 3633
= 3718 1
imp 3813 3737
spec 110 3753 1741
spec 3814 3633 3815
+ 5 3668
= 1 3593
= 3593 1
+ 51 112
* 3820 5
+ 51 127
* 3822 17
= 3823 1
+ 233 148
+ 2848 146
= 3826 1
+ 5 148
+ 17 146
= 3829 25
refl 3828
law 3831
subst 3830 148 3668 3683 3832
+ 1 146
= 3826 3834
spec 56 5 1741
refl 3825
law 3837
subst 3835 233 5 3836 3838
subst 3827 3828 3817 3833 3839
* 3822 1
+ 55 1430
= 3841 3842
+ 51 5
* 3844 1
+ 55 59
= 3845 3846
all 3847
spec 80 51 1741
spec 3848 112 3849
spec 3843 5 3850
subst 3824 3825 3817 3840 3851
= 3593 1381
= 633 1
+ 112 51
+ 1 127
= 128 3856
spec 15 112 1741
spec 3857 51 3858
+ 127 51
= 1 3860
= 3860 1
+ 112 0
s 3863
+ 127 0
s 3865
= 3866 193
add0 112
law 3868
refl 3864
law 3870
subst 3867 3863 112 3869 3871
addS 112 0
law 3873
subst 3862 3864 371 3872 3874
refl 3855
law 3876
subst 3861 3855 371 3875 3877
subst 3854 3855 3820 3859 3878
refl 3633
law 3880
subst 3853 371 3820 3879 3881
subst 3819 3821 3817 3852 3882
subst 3818 3633 3817 3883 3881
+ 3668 5
spec 3676 5 3677
= 3718 42
refl 3753
law 3888
subst 3887 148 3668 3683 3889
subst 3813 3885 3817 3886 3890
subst 3813 3817 3633 3884 3891
mp 3812 3816 3892
mp 3723 3811 3893
mp 3643 3717 3894
mp 3602 3637 3895
+ 635 1
= 3897 127
imp 3898 89
all 3899
imp 3900 89
= 3608 2904
imp 3902 89
all 3903
imp 3904 89
imp 121 3905
imp 3901 3906
+ 861 1
= 3908 267
imp 3909 89
all 3910
imp 3911 89
* 861 17
+ 3913 1
= 3914 2943
imp 3915 89
all 3916
imp 3917 89
imp 108 3918
imp 3912 3919
all 3920
+ 1281 1
= 3922 112
imp 3923 89
all 3924
imp 3925 89
* 1281 17
+ 3927 1
= 3928 148
imp 3929 89
all 3930
imp 3931 89
imp 108 3932
imp 3926 3933
all 3934
all 3935
spec 157 371 1741
spec 3936 17 3937
spec 3921 5 3938
spec 3907 1 3939
mp 1669 3940 1741
mp 108 3941 1741
mp 3598 3896 3942
intro 3943
intro 3944
intro 3945
gen 3946
gen 3947
gen 3948
gen 3949
mp 1682 3592 3950
intro 3951
imp 2254 1755
imp 1865 1881
all 3954
imp 2141 1981
all 3956
all 3957
spec 1581 112 1741
spec 3958 17 3959
spec 3955 5 3960
spec 3953 1 3961
mp 1446 3962 1741
mp 1505 1741 3963
= 737 112
imp 3965 89
all 3966
imp 3967 89
spec 181 17 1741
imp 1791 440
all 3970
imp 3971 3968
imp 3968 3971
imp 3973 89
imp 3972 3974
imp 1380 1382
all 3976
imp 2354 1837
all 3978
imp 2441 1879
all 3980
= 634 127
imp 3982 89
all 3983
imp 3984 89
imp 3981 3985
imp 3985 3981
imp 3987 89
imp 3986 3988
imp 3989 89
imp 1854 3990
imp 3979 3991
imp 1848 3992
imp 1847 3993
imp 1940 1941
all 3995
s 1234
= 169 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 1926
all 4002
all 4003
s 1756
* 4005 5
s 4006
= 737 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 112
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
imp 4020 89
imp 4004 4021
imp 4022 89
imp 4023 89
imp 247 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 2455
all 4033
= 3897 17
imp 4035 89
all 4036
imp 4037 89
imp 4034 4038
imp 4038 4034
imp 4040 89
imp 4039 4041
imp 4042 89
imp 1958 4043
imp 3996 4044
imp 1952 4045
imp 1951 4046
all 4047
imp 2037 1265
all 4049
s 1806
= 169 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 2023
all 4056
all 4057
s 2406
* 4059 5
s 4060
= 737 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 112
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
imp 4074 89
imp 4058 4075
imp 4076 89
imp 4077 89
imp 247 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 569
all 4087
= 3908 17
imp 4089 89
all 4090
imp 4091 89
imp 4088 4092
imp 4092 4088
imp 4094 89
imp 4093 4095
imp 4096 89
imp 2052 4097
imp 4050 4098
imp 1219 4099
imp 2046 4100
all 4101
all 4102
imp 2552 1265
all 4104
imp 1277 2538
all 4106
all 4107
imp 4108 1297
imp 4109 89
imp 4110 89
imp 247 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 569
all 4120
imp 4121 1314
imp 1314 4121
imp 4123 89
imp 4122 4124
imp 4125 89
imp 2567 4126
imp 4105 4127
imp 1219 4128
imp 2561 4129
all 4130
all 4131
all 4132
spec 1327 127 1741
spec 4133 168 4134
spec 4103 112 4135
spec 4048 17 4136
spec 3994 5 4137
spec 1344 127 1741
mp 1848 4139 1741
mp 1753 4140 1741
mp 1233 4138 4141
mp 1389 4142 1741
imp 2367 3979
imp 1969 3996
all 4145
imp 2037 1420
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 1219 2052
imp 2046 4152
imp 4153 89
imp 4151 4154
imp 4155 89
imp 4156 89
imp 1419 4157
imp 4158 89
imp 4159 89
imp 2006 4160
imp 4161 89
imp 4162 4050
all 4163
all 4164
spec 1451 127 1741
spec 4165 112 4166
spec 4146 17 4167
spec 4144 5 4168
mp 1405 4169 1741
mp 3977 4143 4170
imp 2367 1856
imp 1969 1960
all 4173
imp 4162 4153
all 4175
all 4176
spec 1456 127 1741
spec 4177 112 4178
spec 4174 17 4179
spec 4172 5 4180
mp 1405 4181 1741
mp 1233 4182 4141
mp 1389 4183 1741
mp 1394 4171 4184
mp 3972 1741 1741
intro 4186
intro 4187
mp 3975 4185 4188
intro 4189
dne 4190
= 634 1766
imp 4192 89
all 4193
imp 4194 89
+ 1771 127
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 4203 89
imp 1763 4204
imp 4205 89
imp 4206 89
imp 247 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
= 3897 2416
imp 4216 89
all 4217
imp 4218 89
+ 2421 267
= 17 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 89
imp 2413 4228
imp 4229 89
imp 4230 89
imp 247 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 2441 1869
imp 4239 4240
= 634 4007
imp 4242 89
all 4243
imp 4244 89
+ 4012 127
= 17 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 89
imp 4004 4254
imp 4255 89
imp 4256 89
imp 247 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4032 104
imp 4265 4266
all 4267
imp 2026 1067
imp 4269 89
imp 4270 89
imp 247 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 2037 104
imp 4279 4280
all 4281
all 4282
spec 1083 267 1741
spec 4283 371 4284
spec 4268 5 4285
spec 4241 1 4286
mp 4215 4287 1741
mp 1791 4288 1741
subst 1879 5 1 4289 1741
intro 4290
gen 4291
mp 3971 4191 4292
mp 3968 3969 4293
intro 4294
intro 4295
gen 4296
mp 1543 1741 4297
intro 4298
= 48 127
imp 4300 89
all 4301
imp 4302 89
spec 1495 112 1741
mp 4303 4304 1741
mp 1352 1741 4305
intro 4306
subst 440 1 0 1741 1741
mp 4303 4307 4308
intro 4309
= 304 1515
imp 4311 89
all 4312
imp 4313 89
+ 1520 0
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 4322 89
imp 1512 4323
imp 4324 89
imp 4325 89
imp 247 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 1791 104
imp 4215 4335
= 634 2416
imp 4337 89
all 4338
imp 4339 89
+ 2421 127
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4340 4346
imp 4347 89
imp 4348 89
imp 2413 4349
imp 4350 89
imp 4351 89
imp 247 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 2441 104
imp 4360 4361
all 4362
imp 1929 1067
imp 4364 89
imp 4365 89
imp 247 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 1940 104
imp 4374 4375
all 4376
all 4377
spec 1083 127 1741
spec 4378 168 4379
spec 4363 1 4380
spec 4336 0 4381
mp 1540 4382 1741
imp 1760 287
all 4384
all 4385
= 304 1766
imp 4387 89
all 4388
imp 4389 89
+ 1771 0
= 17 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4390 4396
imp 4397 89
imp 4398 89
imp 4386 4399
imp 4400 89
imp 4401 89
imp 247 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
= 1 267
refl 127
law 4412
subst 4411 127 0 1741 4413
imp 583 1473
all 4415
all 4416
s 3633
= 304 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 0
= 17 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
imp 4431 89
imp 4417 4432
imp 4433 89
imp 4434 89
imp 247 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
= 51 193
imp 2367 2339
imp 1969 1907
all 4446
imp 4162 2006
all 4448
all 4449
spec 1500 127 1741
spec 4450 112 4451
spec 4447 17 4452
spec 4445 5 4453
mp 1405 4454 1741
= 8 51
imp 4456 89
all 4457
imp 4458 89
spec 97 51 1741
subst 4459 0 127 4414 4460
mp 1350 4455 4461
subst 2403 17 0 4462 2597
refl 51
law 4464
subst 4444 0 17 4463 4465
spec 1616 0 1741
subst 4443 51 168 4466 4467
subst 4410 0 127 4414 4468
mp 4334 4383 4469
mp 191 4310 4470
intro 4471
intro 4472
gen 4473
mp 1543 1741 4474
intro 4475
mp 1389 4299 4476
intro 4477
dne 4478
mp 1543 3964 4479
intro 4480
mp 1546 1741 4481
intro 4482
gen 4483
mp 1622 1741 4484
intro 4485
dne 4486
intro 4487
intro 4488
intro 4489
gen 4490
gen 4491
gen 4492
mp 1665 3952 4493
intro 4494
imp 1586 937
all 4496
all 4497
imp 4498 1605
imp 4499 89
imp 4500 89
imp 247 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
* 112 127
s 4510
+ 4511 1
= 4512 1591
imp 4513 89
all 4514
imp 4515 89
+ 1596 4510
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
imp 4524 89
imp 4498 4525
imp 4526 89
imp 4527 89
imp 247 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 964 4536
spec 902 1 1741
spec 901 0 4538
spec 4537 51 4539
spec 302 1 1741
mp 302 4540 4541
subst 4509 55 1 2792 4542
gen 4543
mp 1617 4495 4544
intro 4545
spec 567 5 1741
= 1043 267
imp 4548 89
imp 2354 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
= 1849 112
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 1848 4559
imp 1847 4560
imp 4561 89
imp 4554 4562
imp 4563 89
imp 4564 89
imp 2340 4565
imp 4566 89
imp 4567 89
imp 2339 4568
imp 4569 89
imp 4570 3976
imp 1906 1804
imp 1908 1804
= 169 1234
imp 4574 89
all 4575
imp 4576 89
imp 4577 1926
all 4578
all 4579
* 1756 5
s 4581
= 737 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 112
= 17 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 4595 89
imp 4580 4596
imp 4597 89
imp 4598 89
imp 247 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
= 1381 584
imp 4608 89
imp 4607 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 1952 3154
imp 1951 4615
imp 4616 89
imp 4614 4617
imp 4618 89
imp 4619 89
imp 4573 4620
imp 4621 89
imp 4622 89
imp 4572 4623
imp 4624 89
imp 4625 3978
all 4626
imp 2005 1218
imp 2464 1218
imp 1165 2023
all 4630
all 4631
imp 4632 1369
imp 4633 89
imp 4634 89
imp 247 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
= 1381 591
imp 4644 89
imp 4643 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
= 2047 17
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 2473 4655
imp 2046 4656
imp 4657 89
imp 4650 4658
imp 4659 89
imp 4660 89
imp 4629 4661
imp 4662 89
imp 4663 89
imp 4628 4664
imp 4665 89
imp 4666 3995
all 4667
all 4668
imp 2520 1218
imp 1165 2538
all 4671
all 4672
imp 4673 1369
imp 4674 89
imp 4675 89
imp 247 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 1383
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
= 2562 17
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 1389 4694
imp 2561 4695
imp 4696 89
imp 4689 4697
imp 4698 89
imp 4699 89
imp 1353 4700
imp 4701 89
imp 4702 89
imp 4670 4703
imp 4704 89
imp 4705 4049
all 4706
all 4707
all 4708
spec 1411 127 1741
spec 4709 112 4710
spec 4669 17 4711
spec 4627 5 4712
spec 4571 1 4713
mp 1405 4714 1741
mp 1209 4715 1741
mp 1265 4547 4716
intro 4717
intro 4718
gen 4719
intro 4720
gen 4721
gen 4722
gen 4723
gen 4724
mp 1582 4546 4725
intro 4726
imp 436 2447
imp 707 4728
spec 214 17 1741
spec 4729 5 4730
imp 1755 117
imp 117 1755
imp 4733 89
imp 4732 4734
imp 1264 1549
all 4736
imp 2386 1837
all 4738
imp 2405 132
imp 132 2405
imp 4741 89
imp 4740 4742
imp 4743 89
imp 1854 4744
imp 4739 4745
imp 1848 4746
imp 1847 4747
imp 4607 2455
all 4749
= 1346 17
imp 4751 89
all 4752
imp 4753 89
imp 4750 4754
imp 4754 4750
imp 4756 89
imp 4755 4757
imp 4758 89
imp 1958 4759
imp 3996 4760
imp 1952 4761
imp 1951 4762
all 4763
= 169 1806
imp 4765 89
all 4766
imp 4767 89
imp 4768 2023
all 4769
all 4770
* 2406 5
s 4772
= 737 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 112
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
imp 4786 89
imp 4771 4787
imp 4788 89
imp 4789 89
imp 247 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 569
all 4799
= 1798 17
imp 4801 89
all 4802
imp 4803 89
imp 4800 4804
imp 4804 4800
imp 4806 89
imp 4805 4807
imp 4808 89
imp 2052 4809
imp 4050 4810
imp 1219 4811
imp 2046 4812
all 4813
all 4814
spec 4133 17 4134
spec 4815 112 4816
spec 4764 5 4817
spec 4748 1 4818
mp 1233 4819 4141
mp 1389 4820 1741
imp 2399 4739
spec 4146 5 4167
spec 4822 1 4823
mp 1566 4824 1741
mp 4737 4821 4825
imp 2399 1856
spec 4174 5 4179
spec 4827 1 4828
mp 1566 4829 1741
mp 1233 4830 4141
mp 1389 4831 1741
mp 1273 4826 4832
mp 4732 1741 1741
intro 4834
intro 4835
mp 4735 4833 4836
intro 4837
dne 4838
mp 1755 1741 1741
intro 4840
intro 4841
mp 1796 1741 4842
intro 4843
dne 4844
mp 1755 4839 4845
mp 117 4731 4846
imp 2663 89
= 634 5
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
= 7 633
imp 4854 89
all 4855
imp 4856 89
imp 4853 4857
spec 631 168 1741
spec 4858 5 4859
imp 1791 89
all 4861
imp 2158 89
all 4863
imp 4864 89
spec 907 127 1741
spec 4865 168 4866
mp 2443 1741 1741
intro 4868
intro 4869
mp 2445 1741 4870
intro 4871
dne 4872
spec 2442 1 4873
mp 1791 4874 1741
imp 3981 1669
imp 1669 3981
imp 4877 89
imp 4876 4878
= 1849 17
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 2386 3143
all 4885
imp 1277 1926
all 4887
all 4888
imp 4889 1297
imp 4890 89
imp 4891 89
imp 247 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 1941
all 4901
imp 4034 3901
imp 3901 4034
imp 4904 89
imp 4903 4905
imp 4906 89
imp 1958 4907
imp 4902 4908
imp 1952 4909
imp 1951 4910
imp 2037 2466
all 4912
= 59 762
imp 4914 89
all 4915
imp 4916 89
imp 4086 4917
all 4918
imp 4919 4092
imp 4092 4919
imp 4921 89
imp 4920 4922
imp 4923 89
imp 2052 4924
imp 4913 4925
imp 2473 4926
imp 2046 4927
all 4928
s 1910
= 169 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 2538
all 4935
all 4936
s 3997
* 4938 5
s 4939
= 737 4940
imp 4941 89
all 4942
imp 4943 89
* 1 4940
+ 4945 112
= 17 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4944 4951
imp 4952 89
imp 4953 89
imp 4937 4954
imp 4955 89
imp 4956 89
imp 247 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 569
all 4966
= 3922 17
imp 4968 89
all 4969
imp 4970 89
imp 4967 4971
imp 4971 4967
imp 4973 89
imp 4972 4974
imp 4975 89
imp 2567 4976
imp 4105 4977
imp 1219 4978
imp 2561 4979
all 4980
all 4981
= 232 1234
imp 4983 89
all 4984
imp 4985 89
v n15
* 5 4987
s 4988
+ 4989 1
= 4990 273
imp 4991 89
all 4992
imp 4993 89
+ 278 4988
= 127 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4994 5000
imp 5001 89
imp 266 5002
imp 996 5003
all 5004
all 5005
imp 5006 1031
imp 5007 89
imp 5008 89
imp 247 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 1265
all 5018
* 1234 1
= 5020 5
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 1277 5003
all 5026
all 5027
imp 5028 1297
imp 5029 89
imp 5030 89
imp 247 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 569
all 5040
imp 5041 1314
imp 1314 5041
imp 5043 89
imp 5042 5044
imp 5045 89
imp 5025 5046
imp 5019 5047
imp 1219 5048
imp 4986 5049
all 5050
all 5051
all 5052
spec 1327 267 1741
spec 5053 371 5054
spec 4982 127 5055
spec 4929 17 5056
spec 4911 5 5057
spec 1344 267 1741
mp 1952 5059 1741
mp 1875 5060 1741
mp 1847 5058 5061
mp 1848 5062 1741
imp 2386 3144
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 1848 4884
imp 1847 5069
imp 5070 89
imp 5068 5071
imp 5072 89
imp 5073 89
imp 2372 5074
imp 5075 89
imp 5076 89
imp 2371 5077
imp 5078 89
imp 1906 1352
imp 1908 1352
imp 4900 1942
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 1961
imp 5087 89
imp 5088 89
imp 5081 5089
imp 5090 89
imp 5091 89
imp 5080 5092
imp 5093 89
imp 5094 4902
imp 2484 4913
all 5096
imp 2552 1420
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 1219 2567
imp 2561 5103
imp 5104 89
imp 5102 5105
imp 5106 89
imp 5107 89
imp 1419 5108
imp 5109 89
imp 5110 89
imp 2521 5111
imp 5112 89
imp 5113 4105
all 5114
all 5115
spec 1451 267 1741
spec 5116 127 5117
spec 5097 17 5118
spec 5095 5 5119
mp 5079 5120 1741
mp 4886 5063 5121
imp 5094 1960
imp 2484 2475
all 5124
imp 5113 5104
all 5126
all 5127
spec 1456 267 1741
spec 5128 127 5129
spec 5125 17 5130
spec 5123 5 5131
mp 5079 5132 1741
mp 1847 5133 5061
mp 1848 5134 1741
mp 4884 5122 5135
mp 4877 1741 1741
intro 5137
intro 5138
mp 4879 5136 5139
intro 5140
dne 5141
mp 1669 5142 1741
spec 3980 1 5143
mp 1791 5144 1741
mp 440 4875 5145
mp 89 1741 5146
intro 5147
gen 5148
mp 4862 4867 5149
intro 5150
dne 5151
intro 5152
mp 4848 4860 5153
mp 658 3577 5154
mp 447 4847 5155
mp 37 1741 5156
intro 5157
= 1 17
imp 2399 2371
spec 4447 5 4452
spec 5160 1 5161
mp 1566 5162 1741
mp 1350 5163 4461
refl 5
law 5165
subst 5159 5 0 5164 5166
subst 2447 0 5 5167 1741
intro 5168
= 112 193
imp 5170 89
all 5171
spec 198 17 1741
mp 1219 5173 1741
imp 2354 89
all 5175
imp 755 1926
all 5177
all 5178
imp 5179 849
imp 5180 89
imp 5181 89
imp 247 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
spec 907 267 1741
spec 5193 112 5194
= 48 584
imp 5196 89
all 5197
imp 5198 89
spec 1495 267 1741
mp 5199 5200 1741
mp 1908 1741 5201
intro 5202
imp 4032 2458
all 5204
imp 5205 89
imp 4750 5206
mp 4750 1741 1741
intro 5208
intro 5209
mp 5207 1741 5210
intro 5211
dne 5212
spec 4749 1 5213
mp 2354 5214 1741
subst 2455 1 0 1741 5215
mp 5199 5203 5216
intro 5217
dne 5218
intro 5219
imp 1509 1473
all 5221
all 5222
imp 5223 1529
imp 5224 89
imp 5225 89
imp 247 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 191
spec 1489 5 1741
spec 5235 1 5236
mp 1487 5237 1741
mp 191 5220 5238
intro 5239
= 634 4418
imp 5241 89
all 5242
imp 5243 89
+ 4423 127
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5244 5250
imp 5251 89
imp 5252 89
imp 4417 5253
imp 5254 89
imp 5255 89
imp 247 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 4577 287
all 5265
all 5266
= 634 4582
imp 5268 89
all 5269
imp 5270 89
+ 4587 127
= 17 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5271 5277
imp 5278 89
imp 5279 89
imp 5267 5280
imp 5281 89
imp 5282 89
imp 247 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
subst 5291 584 0 1741 1741
subst 5264 127 6 1741 5292
mp 1487 5240 5293
mp 1804 1741 5294
intro 5295
gen 5296
mp 5176 5195 5297
intro 5298
dne 5299
mp 1352 1741 5300
intro 5301
gen 5302
mp 5172 5174 5303
intro 5304
dne 5305
mp 1218 1741 5306
intro 5307
mp 1218 1741 1741
intro 5309
mp 1219 5308 5310
intro 5311
dne 5312
mp 1218 5169 5313
mp 37 1741 5314
intro 5315
mp 1848 5158 5316
intro 5317
dne 5318
mp 37 1741 5319
intro 5320
gen 5321
mp 1568 1741 5322
intro 5323
dne 5324
intro 5325
intro 5326
intro 5327
intro 5328
gen 5329
gen 5330
gen 5331
gen 5332
mp 1577 4727 5333
intro 5334
mp 1416 1741 1741
intro 5336
mp 1437 1741 1741
intro 5338
intro 5339
mp 1439 1741 5340
intro 5341
dne 5342
mp 1437 5337 5343
intro 5344
mp 1425 1741 1741
intro 5346
intro 5347
mp 1439 1741 5348
intro 5349
dne 5350
mp 1425 5345 5351
intro 5352
mp 1440 1741 1741
intro 5354
intro 5355
mp 1442 1741 5356
intro 5357
dne 5358
mp 1440 5353 5359
intro 5360
mp 1442 1741 3450
intro 5362
dne 5363
mp 1419 5361 5364
intro 5365
mp 1443 1741 1741
intro 5367
intro 5368
mp 1445 1741 5369
intro 5370
dne 5371
mp 1443 5366 5372
intro 5373
mp 1418 1741 1741
intro 5375
intro 5376
mp 1445 1741 5377
intro 5378
dne 5379
mp 1418 5374 5380
intro 5381
mp 1446 5382 1741
intro 5383
intro 5384
gen 5385
gen 5386
gen 5387
gen 5388
mp 1501 5335 5389
intro 5390
spec 49 1 1741
* 0 5
= 1 5393
refl 48
law 5395
subst 5394 48 5 1741 5396
subst 1869 48 0 5392 5397
mp 1417 1741 5398
intro 5399
gen 5400
mp 1493 1741 5401
intro 5402
dne 5403
intro 5404
gen 5405
mp 1496 5391 5406
intro 5407
imp 996 1473
all 5409
all 5410
imp 5411 1031
imp 5412 89
imp 5413 89
imp 247 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
* 1 0
= 5 5423
imp 5424 89
imp 5422 5425
imp 5426 89
imp 5427 89
all 5428
imp 1165 1473
all 5430
all 5431
imp 5432 1369
imp 5433 89
imp 5434 89
imp 247 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 5425
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5234 5448
imp 5429 89
imp 1487 5450
all 5451
spec 1053 0 1741
spec 5452 5 5453
spec 5449 1 5454
mp 1487 5455 1741
mul0 1
law 5457
subst 1869 5423 0 5458 1741
intro 5459
mp 5424 1741 1741
intro 5461
intro 5462
mp 5426 1741 5463
intro 5464
dne 5465
mp 5424 5460 5466
intro 5467
mp 5422 1741 1741
intro 5469
intro 5470
mp 5426 1741 5471
intro 5472
dne 5473
mp 5422 5468 5474
intro 5475
mp 5427 5476 1741
mp 1417 1741 5477
intro 5478
gen 5479
mp 5429 5456 5480
intro 5481
dne 5482
intro 5483
gen 5484
gen 5485
mp 1490 5408 5486
intro 5487
mp 1429 1741 1741
mp 1219 5489 1741
intro 5490
mp 1437 5491 5343
intro 5492
mp 1425 5493 5351
intro 5494
mp 1440 5495 5359
intro 5496
mp 1419 5497 5364
intro 5498
mp 1443 5499 5372
intro 5500
mp 1418 5501 5380
intro 5502
mp 1446 5503 1741
intro 5504
intro 5505
intro 5506
gen 5507
gen 5508
gen 5509
gen 5510
mp 1457 5488 5511
intro 5512
intro 4716
gen 5514
intro 5515
gen 5516
gen 5517
gen 5518
gen 5519
mp 1452 5513 5520
intro 5521
= 3307 127
imp 1356 1184
imp 5524 89
imp 5525 89
imp 247 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
= 634 1283
imp 5535 89
all 5536
imp 5537 89
+ 1288 127
= 17 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5538 5544
imp 5545 89
imp 5546 89
imp 2343 5547
imp 5548 89
imp 5549 89
imp 247 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 2354 104
imp 5558 5559
imp 4580 5280
imp 5561 89
imp 5562 89
imp 247 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 4607 104
imp 5571 5572
all 5573
spec 4283 112 4284
spec 5574 1 5575
spec 5560 5 5576
mp 1380 5577 1741
mp 5534 5578 1741
subst 4548 1 5 5579 1741
intro 5580
mp 1382 1741 1741
intro 5582
intro 5583
mp 1384 1741 5584
intro 5585
dne 5586
mp 1382 5581 5587
intro 5588
mp 1380 1741 1741
intro 5590
intro 5591
mp 1384 1741 5592
intro 5593
dne 5594
mp 1380 5589 5595
intro 5596
mp 1385 5597 1741
mp 5523 1741 5598
intro 5599
gen 5600
mp 1387 1741 5601
intro 5602
dne 5603
intro 5604
mp 1396 1741 1741
intro 5606
intro 5607
mp 1398 1741 5608
intro 5609
dne 5610
mp 1396 5605 5611
intro 5612
mp 1388 1741 1741
intro 5614
intro 5615
mp 1398 1741 5616
intro 5617
dne 5618
mp 1388 5613 5619
intro 5620
mp 1399 1741 1741
intro 5622
intro 5623
mp 1401 1741 5624
intro 5625
dne 5626
mp 1399 5621 5627
intro 5628
mp 1353 1741 1741
intro 5630
intro 5631
mp 1401 1741 5632
intro 5633
dne 5634
mp 1353 5629 5635
intro 5636
mp 1402 1741 1741
intro 5638
intro 5639
mp 1404 1741 5640
intro 5641
dne 5642
mp 1402 5637 5643
intro 5644
mp 1351 1741 1741
intro 5646
intro 5647
mp 1404 1741 5648
intro 5649
dne 5650
mp 1351 5645 5651
intro 5652
mp 1405 5653 1741
intro 5654
intro 5655
gen 5656
gen 5657
gen 5658
gen 5659
gen 5660
mp 1412 5522 5661
intro 5662
= 51 1
imp 5664 89
imp 5665 1342
imp 317 5666
spec 210 51 1741
spec 5667 1 5668
= 7 51
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
spec 1331 1 1741
spec 1330 51 5675
spec 1336 1 1741
spec 340 1 1741
spec 339 0 5678
mp 5673 5679 1741
mp 1335 5677 5680
mp 191 1741 5681
intro 5682
mp 5674 5676 5683
mp 317 5669 5684
subst 965 51 1 1741 4465
mp 965 1741 5686
intro 5687
mp 5665 5685 5688
intro 5689
intro 5690
gen 5691
mp 1345 5663 5692
intro 5693
spec 214 1 1741
spec 213 0 5695
mp 1335 5696 1741
mp 97 5697 2675
intro 5698
gen 5699
mp 1337 5694 5700
intro 5701
imp 204 89
spec 631 1 1741
spec 630 5 5704
mp 5703 5705 1741
mp 186 1741 5706
intro 5707
dne 5708
intro 5709
gen 5710
gen 5711
mp 1332 5702 5712
intro 5713
imp 1264 89
all 5715
spec 4865 5 4866
imp 4577 1822
all 5718
all 5719
imp 5720 4596
imp 5721 89
imp 5722 89
imp 247 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
spec 5193 127 5194
* 17 591
* 5735 1
= 5736 267
imp 5737 89
all 5738
imp 5739 89
= 1953 112
imp 5741 89
all 5742
imp 5743 89
* 17 112
= 5736 5745
imp 5746 89
all 5747
imp 5748 89
* 112 762
* 5750 1
= 5751 148
imp 5752 89
all 5753
imp 5754 89
imp 5755 2051
imp 1219 5756
* 146 1
= 5758 2904
imp 5759 89
all 5760
imp 5761 89
imp 5762 912
imp 1389 5763
all 5764
spec 1228 5 1741
spec 5765 584 5766
spec 5757 17 5767
= 1043 0
subst 5159 5 0 1741 5166
spec 49 17 1741
subst 5769 0 5 5770 5771
= 1 5745
refl 3307
law 5774
subst 5773 3307 127 1741 5775
subst 3369 3307 0 5772 5776
mp 1804 1741 5777
intro 5778
mp 1620 5768 5779
= 5751 5
imp 5781 89
all 5782
imp 5783 89
subst 5784 127 3307 5776 1741
mp 5749 5780 5785
mp 5744 1741 5786
intro 5787
= 5736 5
imp 5789 89
all 5790
imp 5791 89
= 5751 17
imp 5793 89
all 5794
imp 5795 89
imp 912 5784
imp 5796 5797
* 127 795
* 5799 1
= 5800 17
imp 5801 89
all 5802
imp 5803 89
= 5800 5
imp 5805 89
all 5806
imp 5807 89
imp 912 5808
imp 5804 5809
all 5810
spec 920 922 1741
spec 5811 1 5812
spec 5798 127 5813
imp 1760 1822
all 5815
all 5816
s 5799
+ 5818 1
= 5819 1766
imp 5820 89
all 5821
imp 5822 89
+ 1771 5799
= 17 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5823 5829
imp 5830 89
imp 5831 89
imp 5817 5832
imp 5833 89
imp 5834 89
imp 247 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
= 634 584
imp 5844 89
all 5845
imp 5846 89
= 3897 591
imp 5848 89
all 5849
imp 5850 89
imp 2410 1926
all 5852
all 5853
* 267 1234
s 5855
+ 5856 1
= 5857 2416
imp 5858 89
all 5859
imp 5860 89
+ 2421 5855
= 17 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5861 5867
imp 5868 89
imp 5869 89
imp 5854 5870
imp 5871 89
imp 5872 89
imp 247 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 4768 1926
all 5882
all 5883
imp 5884 4787
imp 5885 89
imp 5886 89
imp 247 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 5784
imp 5881 5896
imp 5851 5897
= 3908 762
imp 5899 89
all 5900
imp 5901 89
imp 4001 2023
all 5903
all 5904
imp 5905 4254
imp 5906 89
imp 5907 89
imp 247 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
= 169 1910
imp 5917 89
all 5918
imp 5919 89
imp 5920 2023
all 5921
all 5922
* 3997 5
s 5924
= 737 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 112
= 17 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
imp 5938 89
imp 5923 5939
imp 5940 89
imp 5941 89
imp 247 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 912
imp 5916 5951
imp 5902 5952
all 5953
imp 4055 2538
all 5955
all 5956
= 634 4061
imp 5958 89
all 5959
imp 5960 89
+ 4066 127
= 17 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
imp 5969 89
imp 5957 5970
imp 5971 89
imp 5972 89
imp 247 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 2552 912
imp 5981 5982
imp 3926 5983
all 5984
all 5985
imp 1165 5003
all 5987
all 5988
imp 5989 1184
imp 5990 89
imp 5991 89
imp 247 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 5017 912
imp 6000 6001
imp 132 6002
all 6003
all 6004
all 6005
spec 1216 584 1741
spec 6006 371 6007
spec 5986 267 6008
spec 5954 922 6009
spec 5898 1 6010
= 1798 127
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
= 1902 5
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
= 7 591
imp 6022 89
all 6023
imp 6024 89
imp 6021 6025
spec 631 267 1741
spec 6026 112 6027
mp 6016 6028 1741
mp 5847 6011 6029
imp 2375 1184
imp 6031 89
imp 6032 89
imp 247 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
= 3227 2416
imp 6042 89
all 6043
imp 6044 89
+ 2421 3225
= 17 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6045 6051
imp 6052 89
imp 6053 89
imp 5854 6054
imp 6055 89
imp 6056 89
imp 247 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 4900 6065
spec 3298 112 3299
spec 6066 5 6067
mp 6041 6068 1741
mp 5843 6030 6069
mp 5731 6070 1741
mp 5792 5814 6071
imp 5895 1879
spec 6073 1 1741
mp 5731 6074 1741
mp 440 6072 6075
mp 5740 5788 6076
intro 6077
imp 4900 4548
spec 6079 5 1741
mp 6041 6080 1741
mp 5523 6078 6081
mp 89 1741 6082
intro 6083
gen 6084
mp 5733 5734 6085
intro 6086
dne 6087
mp 89 1741 6088
intro 6089
gen 6090
mp 5716 5717 6091
intro 6092
dne 6093
intro 6094
dne 6095
intro 6096
mp 1315 1741 6097
imp 2386 89
all 6099
spec 5193 17 5194
= 70 267
imp 6102 89
all 6103
imp 6104 89
= 1430 17
imp 6106 89
all 6107
imp 6108 89
imp 912 1434
imp 6109 6110
all 6111
spec 920 5 1741
spec 6112 1 6113
spec 918 127 6114
imp 5720 5280
imp 6116 89
imp 6117 89
imp 247 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
= 1902 267
imp 6127 89
all 6128
imp 6129 89
= 3897 4773
imp 6131 89
all 6132
imp 6133 89
+ 4778 267
= 17 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 89
imp 5884 6143
imp 6144 89
imp 6145 89
imp 247 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 4900 916
imp 6154 6155
imp 6130 6156
= 2001 584
imp 6158 89
all 6159
imp 6160 89
= 634 5925
imp 6162 89
all 6163
imp 6164 89
+ 5930 127
= 17 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6165 6171
imp 6172 89
imp 6173 89
imp 5923 6174
imp 6175 89
imp 6176 89
imp 247 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 4577 2023
all 6186
all 6187
imp 6188 4596
imp 6189 89
imp 6190 89
imp 247 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 912
imp 6185 6200
imp 6161 6201
all 6202
= 2516 112
imp 6204 89
all 6205
imp 6206 89
= 169 2007
imp 6208 89
all 6209
imp 6210 89
imp 6211 2538
all 6212
all 6213
* 4051 5
s 6215
= 634 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 127
= 17 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
imp 6229 89
imp 6214 6230
imp 6231 89
imp 6232 89
imp 247 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 5982
imp 6207 6242
all 6243
all 6244
spec 6006 267 6007
spec 6245 112 6246
spec 6203 5 6247
spec 6157 1 6248
mp 6015 6249 1741
mp 6126 6250 1741
mp 2386 6251 1741
mp 912 6115 6252
spec 438 17 1741
spec 6079 1 1741
mp 2386 6255 1741
mp 1382 6254 6256
intro 6257
mp 440 6253 6258
mp 6105 1741 6259
intro 6260
gen 6261
mp 6100 6101 6262
intro 6263
dne 6264
intro 6265
gen 6266
intro 6267
mp 1316 6098 6268
intro 6269
intro 6270
intro 6271
intro 6272
intro 6273
gen 6274
gen 6275
gen 6276
gen 6277
gen 6278
mp 1328 5714 6279
intro 6280
spec 328 1 1741
= 127 193
imp 6283 89
all 6284
spec 198 112 1741
mp 1389 6286 1741
= 148 17
* 148 193
= 6289 220
* 146 193
* 112 193
= 6291 6292
= 146 112
imp 6293 6294
* 1123 193
= 6296 221
= 1123 5
imp 6297 6298
all 6299
spec 229 148 1741
spec 6300 17 6301
spec 6295 1 6302
= 5758 326
* 146 267
= 6305 1
* 127 112
* 6307 5
* 267 127
* 6309 17
= 6310 1
* 1 267
= 1268 6312
spec 66 127 1741
spec 6313 17 6314
subst 6311 146 3673 6315 1741
* 5 4510
= 1 6310
* 4510 5
* 127 267
* 6320 17
= 6321 1
* 5 127
* 112 6323
* 17 267
* 127 6325
= 6326 1
* 3668 127
* 3673 1
* 17 1430
= 6329 6330
* 148 1
* 112 59
= 6332 6333
all 6334
spec 86 5 1741
spec 6335 112 6336
spec 6331 127 6337
* 148 127
= 6305 6312
refl 6339
law 6341
subst 6340 148 3668 3683 6342
= 1 6305
* 127 70
= 5758 6345
* 2943 1
* 267 59
= 6347 6348
all 6349
spec 86 112 1741
spec 6350 5 6351
spec 6346 127 6352
subst 6344 6339 6324 6353 6342
subst 6327 6339 6328 6343 6354
subst 6327 6328 6317 6338 6355
* 112 2904
* 127 2914
= 6358 1430
spec 6313 5 6314
refl 6357
law 6361
subst 6359 2904 6323 6360 6362
* 6320 1
* 127 1268
= 6364 6365
spec 6350 127 6351
spec 6366 5 6367
subst 6322 6357 6324 6363 6368
subst 6322 6324 6317 6356 6369
= 6310 1381
spec 6313 112 6314
refl 6308
law 6373
subst 6371 6307 4510 6372 6374
subst 6311 6319 6317 6370 6375
subst 6318 6308 6317 6376 6374
subst 6306 6328 6317 6338 6343
subst 6306 6317 6308 6377 6378
subst 6306 6308 3673 6316 6379
subst 6304 127 193 1741 6380
mp 6290 6303 6381
mp 6288 1741 6382
intro 6383
gen 6384
mp 6285 6287 6385
intro 6386
dne 6387
mp 909 6282 6388
intro 6389
mp 330 1741 6390
intro 6391
gen 6392
mp 1223 1741 6393
intro 6394
dne 6395
intro 6396
intro 6397
gen 6398
gen 6399
gen 6400
mp 1229 6281 6401
intro 6402
spec 5193 1 5194
= 1430 112
imp 6405 89
all 6406
imp 6407 89
= 3897 1283
imp 6409 89
all 6410
imp 6411 89
+ 1288 267
= 17 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
imp 6420 89
imp 2343 6421
imp 6422 89
imp 6423 89
imp 247 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
s 3310
+ 6433 1
= 6434 1283
imp 6435 89
all 6436
imp 6437 89
+ 1288 3310
= 17 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6438 6444
imp 6445 89
imp 6446 89
imp 2343 6447
imp 6448 89
imp 6449 89
imp 247 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
s 3378
+ 6459 1
= 6460 4582
imp 6461 89
all 6462
imp 6463 89
+ 4587 3378
= 17 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
imp 6472 89
imp 4580 6473
imp 6474 89
imp 6475 89
imp 247 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 4607 3018
imp 6484 6485
= 634 4773
imp 6487 89
all 6488
imp 6489 89
+ 4778 127
= 17 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6490 6496
imp 6497 89
imp 6498 89
imp 4771 6499
imp 6500 89
imp 6501 89
imp 247 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 4798 104
imp 6510 6511
all 6512
imp 2541 1067
imp 6514 89
imp 6515 89
imp 247 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 2552 104
imp 6524 6525
all 6526
all 6527
spec 1083 584 1741
spec 6528 127 6529
spec 6513 326 6530
spec 6486 17 6531
imp 583 1926
all 6533
all 6534
= 6460 4418
imp 6536 89
all 6537
imp 6538 89
+ 4423 3378
= 17 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
imp 6547 89
imp 6535 6548
imp 6549 89
imp 6550 89
imp 247 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
+ 1806 591
= 169 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 1926
all 6565
all 6566
* 591 112
s 6568
+ 6569 1
+ 795 267
s 6571
* 6572 5
s 6573
= 6570 6574
imp 6575 89
all 6576
imp 6577 89
* 1 6574
+ 6579 6568
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6578 6585
imp 6586 89
imp 6587 89
imp 6567 6588
imp 6589 89
imp 6590 89
imp 247 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 1940 6599
+ 1910 584
= 169 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 2023
all 6606
all 6607
* 762 112
s 6609
+ 6610 1
+ 1234 127
s 6612
* 6613 5
s 6614
= 6611 6615
imp 6616 89
all 6617
imp 6618 89
* 1 6615
+ 6620 6609
= 17 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6619 6626
imp 6627 89
imp 6628 89
imp 6608 6629
imp 6630 89
imp 6631 89
imp 247 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 3266 6640
all 6641
= 3908 4582
imp 6643 89
all 6644
imp 6645 89
+ 4587 584
= 17 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6646 6652
imp 6653 89
imp 6654 89
imp 5720 6655
imp 6656 89
imp 6657 89
imp 247 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 755 2538
all 6667
all 6668
imp 6669 849
imp 6670 89
imp 6671 89
imp 247 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
+ 2007 584
= 169 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 2538
all 6686
all 6687
+ 1806 127
s 6689
* 6690 5
s 6691
= 1125 6692
imp 6693 89
all 6694
imp 6695 89
* 1 6692
+ 6697 1123
= 17 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6696 6703
imp 6704 89
imp 6705 89
imp 6688 6706
imp 6707 89
imp 6708 89
imp 247 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6680 6717
all 6718
all 6719
imp 5895 6720
imp 755 5003
all 6722
all 6723
imp 6724 849
imp 6725 89
imp 6726 89
imp 247 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 1119 5003
all 6736
all 6737
imp 6738 1143
imp 6739 89
imp 6740 89
imp 247 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6735 6749
all 6750
all 6751
imp 3266 6752
all 6753
spec 1160 584 1741
spec 6754 267 6755
spec 6721 112 6756
mp 6666 6757 1741
spec 6642 5 6758
spec 6600 1 6759
mp 2158 6760 1741
subst 6559 547 127 1741 6761
mp 6458 6532 6762
mp 6432 6763 1741
= 326 326
= 1430 2904
imp 6766 89
spec 6767 1 1741
mp 6765 6768 3005
intro 6769
subst 1272 326 17 6764 6770
mp 6408 1741 6771
intro 6772
gen 6773
mp 4864 6404 6774
intro 6775
dne 6776
mp 330 1741 6777
intro 6778
gen 6779
mp 131 1741 6780
intro 6781
dne 6782
intro 6783
intro 6784
intro 6785
gen 6786
gen 6787
gen 6788
gen 6789
gen 6790
mp 1217 6403 6791
intro 6792
+ 762 861
= 169 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 1100
all 6799
all 6800
+ 584 633
s 6802
* 6803 5
s 6804
= 1125 6805
imp 6806 89
all 6807
imp 6808 89
* 1 6805
+ 6810 1123
= 17 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6809 6816
imp 6817 89
imp 6818 89
imp 6801 6819
imp 6820 89
imp 6821 89
imp 247 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 1721 6830
all 6831
imp 1156 6832
all 6833
+ 591 0
= 169 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 1012
all 6840
all 6841
s 6307
+ 6843 1
+ 267 0
s 6845
* 6846 5
s 6847
= 6844 6848
imp 6849 89
all 6850
imp 6851 89
* 1 6848
+ 6853 6307
= 17 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6852 6859
imp 6860 89
imp 6861 89
imp 6842 6862
imp 6863 89
imp 6864 89
imp 247 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 2743 6873
all 6874
ind 1156
+ 762 0
= 169 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 1100
all 6882
all 6883
+ 584 0
s 6885
* 6886 5
s 6887
= 737 6888
imp 6889 89
all 6890
imp 6891 89
* 1 6888
+ 6893 112
= 17 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6892 6899
imp 6900 89
imp 6901 89
imp 6884 6902
imp 6903 89
imp 6904 89
imp 247 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
= 1 69
= 70 17
imp 2705 965
spec 967 112 1741
spec 6916 1 6917
mp 2743 6918 1741
subst 2996 1 51 6919 2998
spec 53 5 1741
subst 6915 51 1 6920 6921
refl 59
law 6923
subst 6914 59 5 6922 6924
imp 583 1100
all 6926
all 6927
= 3897 4418
imp 6929 89
all 6930
imp 6931 89
+ 4423 267
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 6928 6941
imp 6942 89
imp 6943 89
imp 247 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
+ 17 0
= 1 3863
add0 17
law 6955
refl 6953
law 6957
subst 6954 6953 17 6956 6958
subst 6952 17 6953 6959 1741
subst 6913 5 59 6925 6960
intro 6961
gen 6962
mp 6875 6876 6963
= 5 6312
imp 6965 89
imp 1264 6966
imp 6967 89
imp 6968 89
all 6969
imp 1509 1250
all 6971
all 6972
imp 6973 1529
imp 6974 89
imp 6975 89
imp 247 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
= 5 3204
imp 6985 89
imp 2386 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6984 6991
= 5 3322
imp 6993 89
imp 1940 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 2174 6999
all 7000
spec 1053 127 1741
spec 7001 5 7002
spec 6992 1 7003
mp 1721 7004 1741
+ 795 1281
= 169 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 1250
all 7011
all 7012
+ 591 635
s 7014
* 7015 5
s 7016
= 3621 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 3619
= 17 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
imp 7030 89
imp 7013 7031
imp 7032 89
imp 7033 89
imp 247 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
+ 1234 1756
= 169 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 1822
all 7048
all 7049
s 6794
* 7051 5
s 7052
= 737 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 112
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
imp 247 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
* 326 267
* 2904 584
= 7080 1
* 112 6312
* 127 922
= 7083 1430
subst 5159 5 6312 1741 5166
refl 7082
law 7086
subst 7084 6312 5 7085 7087
* 1 869
= 1 7083
= 7083 1
* 1043 267
* 6323 1
* 5 1430
= 7093 7094
spec 85 112 3332
spec 7095 267 7096
= 7080 3204
spec 3681 1 3682
refl 7079
law 7100
subst 7098 326 1043 7099 7101
= 1 7080
* 2904 1
* 127 59
= 7104 7105
spec 6350 1 6351
spec 7106 267 7107
subst 7103 7079 7082 7108 7101
subst 7091 7079 7092 7102 7109
subst 7091 7092 7089 7097 7110
subst 7090 7082 7089 7111 7087
subst 7081 7092 7089 7097 7102
subst 7081 7089 7082 7112 7113
subst 7081 7082 148 7088 7114
imp 583 1822
all 7116
all 7117
* 3378 795
s 7119
+ 7120 1
= 7121 4418
imp 7122 89
all 7123
imp 7124 89
+ 4423 7119
= 17 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 89
imp 7118 7134
imp 7135 89
imp 7136 89
imp 247 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
s 133
+ 127 168
+ 267 112
s 7148
= 7149 1
+ 17 127
+ 51 7151
+ 267 371
= 1 7153
= 7153 1
+ 51 17
+ 127 7156
+ 267 3820
= 7158 1
+ 51 133
+ 51 7148
= 7161 304
+ 1 267
= 1346 7163
spec 15 127 1741
spec 7164 17 7165
refl 7160
law 7167
subst 7162 133 7151 7166 7168
+ 267 304
+ 51 1346
= 7170 7171
+ 584 8
+ 5 1798
= 7173 7174
all 7175
spec 34 127 1741
spec 7176 51 7177
spec 7172 17 7178
subst 7159 7160 7152 7169 7179
= 7153 1346
= 371 1
+ 17 51
+ 1 112
= 113 7184
spec 15 17 1741
spec 7185 51 7186
= 1 3855
= 3855 1
s 6953
= 3864 193
refl 7190
law 7192
subst 7191 6953 17 6956 7193
addS 17 0
law 7195
subst 7189 7190 168 7194 7196
refl 7183
law 7198
subst 7188 7183 168 7197 7199
subst 7182 7183 7156 7187 7200
refl 7147
law 7202
subst 7181 168 7156 7201 7203
subst 7155 7157 7152 7180 7204
subst 7154 7147 7152 7205 7203
+ 7151 51
+ 112 267
+ 7208 51
= 7209 1
+ 17 3822
+ 112 304
+ 51 113
= 7212 7213
+ 127 8
+ 5 128
= 7215 7216
all 7217
spec 34 17 1741
spec 7218 51 7219
spec 7214 127 7220
+ 17 3860
+ 267 51
+ 112 7223
= 7224 113
spec 7164 51 7165
refl 7222
law 7227
subst 7225 3860 3822 7226 7228
+ 7208 1
+ 112 1346
= 7230 7231
+ 127 5
+ 7233 1
= 7234 7215
all 7235
spec 23 17 1741
spec 7236 127 7237
spec 7232 51 7238
subst 7210 7222 7211 7229 7239
subst 7210 7211 7152 7221 7240
s 7151
= 1 7209
+ 7151 0
s 7244
+ 7208 0
s 7246
= 7247 193
add0 7151
law 7249
refl 7245
law 7251
subst 7248 7244 7151 7250 7252
addS 7151 0
law 7254
subst 7210 7245 7242 7253 7255
refl 7207
law 7257
subst 7243 7207 7242 7256 7258
= 7149 193
refl 7146
law 7261
subst 7260 133 7151 7166 7262
subst 7150 7242 7207 7259 7263
subst 7150 7207 7152 7241 7264
subst 7150 7152 7147 7206 7265
+ 795 591
= 169 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 1250
all 7272
all 7273
+ 591 267
s 7275
* 7276 5
s 7277
= 6434 7278
imp 7279 89
all 7280
imp 7281 89
* 1 7278
+ 7283 3310
= 17 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7282 7289
imp 7290 89
imp 7291 89
imp 7274 7292
imp 7293 89
imp 7294 89
imp 247 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
+ 1234 762
= 169 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 1822
all 7309
all 7310
s 1115
* 7312 5
s 7313
= 737 7314
imp 7315 89
all 7316
imp 7317 89
* 1 7314
+ 7319 112
= 17 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
imp 7327 89
imp 7311 7328
imp 7329 89
imp 7330 89
imp 247 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
s 7304
= 169 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 1822
all 7345
all 7346
s 7312
* 7348 5
s 7349
= 3179 7350
imp 7351 89
all 7352
imp 7353 89
* 1 7350
+ 7355 3177
= 17 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 7354 7361
imp 7362 89
imp 7363 89
imp 7347 7364
imp 7365 89
imp 7366 89
imp 247 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7339 7375
imp 865 1926
all 7377
all 7378
= 3227 874
imp 7380 89
all 7381
imp 7382 89
+ 879 3225
= 17 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7383 7389
imp 7390 89
imp 7391 89
imp 7379 7392
imp 7393 89
imp 7394 89
imp 247 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 5190 7403
all 7404
spec 902 267 1741
spec 7405 133 7406
spec 7376 326 7407
= 6570 7314
imp 7409 89
all 7410
imp 7411 89
+ 7319 6568
= 17 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7412 7418
imp 7419 89
imp 7420 89
imp 7311 7421
imp 7422 89
imp 7423 89
imp 247 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 2386 7432
spec 7433 1 1741
mp 1264 7434 1741
mp 7303 7408 7435
subst 7145 7146 7147 7266 7436
subst 7078 7079 148 7115 7437
intro 7438
mp 6965 1741 1741
intro 7440
intro 7441
mp 6967 1741 7442
intro 7443
dne 7444
mp 6965 7439 7445
intro 7446
mp 1264 1741 1741
intro 7448
intro 7449
mp 6967 1741 7450
intro 7451
dne 7452
mp 1264 7447 7453
intro 7454
mp 6968 7455 1741
mp 7042 1741 7456
intro 7457
gen 7458
mp 6970 7005 7459
intro 7460
dne 7461
intro 7462
gen 7463
intro 7464
gen 7465
mp 6834 6964 7466
intro 7467
gen 7468
gen 7469
gen 7470
mp 1161 6793 7471
intro 7472
imp 1509 1012
all 7474
all 7475
= 634 1515
imp 7477 89
all 7478
imp 7479 89
+ 1520 127
= 17 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7480 7486
imp 7487 89
imp 7488 89
imp 7476 7489
imp 7490 89
imp 7491 89
imp 247 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7476 1529
imp 7501 89
imp 7502 89
imp 247 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 104
imp 7500 7512
all 7513
all 7514
imp 1082 7515
all 7516
= 634 234
imp 7518 89
all 7519
imp 7520 89
+ 239 127
= 17 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
imp 7529 89
imp 2774 7530
imp 7531 89
imp 7532 89
imp 247 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 2774 953
imp 7542 89
imp 7543 89
imp 247 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 104
imp 7541 7553
all 7554
all 7555
ind 1082
imp 2743 965
spec 967 17 1741
spec 7558 1 7559
mp 7552 7560 1741
subst 2996 1 51 7561 2998
spec 7558 5 7559
mp 7541 7563 1741
subst 1869 51 1 7562 7564
intro 7565
intro 7566
gen 7567
gen 7568
mp 7556 7557 7569
imp 1168 1369
imp 7571 89
imp 7572 89
imp 247 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
= 17 3680
imp 7582 89
imp 7581 7583
imp 7584 89
imp 7585 89
all 7586
imp 1760 1100
all 7588
all 7589
imp 7590 1780
imp 7591 89
imp 7592 89
imp 247 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 1308 6966
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7601 7606
imp 1836 6986
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 2113 7612
all 7613
spec 1053 112 1741
spec 7614 17 7615
spec 7607 5 7616
mp 7500 7617 1741
= 17 6312
imp 7619 89
imp 1308 7620
imp 7621 89
imp 7622 89
all 7623
imp 7590 4204
imp 7625 89
imp 7626 89
imp 247 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 2410 1250
all 7636
all 7637
imp 7638 2430
imp 7639 89
imp 7640 89
imp 247 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 5731 6986
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7649 7654
spec 7001 112 7002
spec 7655 5 7656
mp 7635 7657 1741
= 112 17
= 127 1
* 17 584
= 7661 1
mp 7619 1741 1741
intro 7663
intro 7664
mp 7621 1741 7665
intro 7666
dne 7667
subst 2403 17 6312 7668 2597
= 7661 3204
imp 1280 5547
imp 7671 89
imp 7672 89
imp 247 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
= 3897 4582
imp 7682 89
all 7683
imp 7684 89
+ 4587 267
= 17 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
imp 7693 89
imp 5720 7694
imp 7695 89
imp 7696 89
imp 247 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 5731 1869
imp 7705 7706
imp 5884 6499
imp 7708 89
imp 7709 89
imp 247 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 5895 104
imp 7718 7719
all 7720
spec 7721 5 1741
spec 7707 1 7722
= 112 268
imp 7724 89
imp 7681 7725
mp 7681 1741 1741
intro 7727
intro 7728
mp 7726 1741 7729
intro 7730
dne 7731
mp 7681 7723 7732
mp 1308 1741 1741
intro 7734
intro 7735
mp 7621 1741 7736
intro 7737
dne 7738
mp 1308 7733 7739
refl 268
law 7741
subst 7670 5 1 7740 7742
subst 7662 6312 17 7669 7743
mp 7724 1741 1741
intro 7745
intro 7746
mp 7726 1741 7747
intro 7748
dne 7749
subst 7660 268 17 7744 7750
mp 7659 1741 7751
intro 7752
gen 7753
mp 7624 7658 7754
intro 7755
dne 7756
mp 37 1741 7757
intro 7758
gen 7759
mp 7587 7618 7760
intro 7761
dne 7762
intro 7763
intro 7764
gen 7765
gen 7766
intro 7767
gen 7768
mp 7517 7570 7769
gen 7770
mp 1084 7473 7771
intro 7772
imp 7587 89
= 112 6312
imp 7775 89
imp 1308 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
* 635 17
s 7782
= 7 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 5
= 112 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
imp 7796 89
all 7797
= 267 259
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 257 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
all 7808
spec 408 5 1741
spec 7809 1 7810
spec 406 112 7811
= 127 3204
imp 7813 89
imp 5731 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
spec 7817 1 1741
= 127 240
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 238 7825
imp 7826 89
= 584 259
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 257 7832
imp 7833 89
= 584 1092
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 1091 7839
imp 7840 89
imp 7834 7841
imp 1165 7842
all 7843
all 7844
= 169 1170
imp 7846 89
all 7847
imp 7848 89
+ 1175 17
= 127 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7849 7855
imp 7856 89
imp 7857 89
imp 7845 7858
imp 7859 89
imp 7860 89
imp 7827 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
spec 1306 17 1741
= 232 2849
imp 7868 89
all 7869
imp 7870 89
* 1 2849
+ 7872 51
= 112 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7871 7878
imp 7879 89
* 271 127
s 7881
= 999 7882
imp 7883 89
all 7884
imp 7885 89
* 1 7882
+ 7887 997
= 267 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7886 7893
imp 7894 89
imp 819 7895
imp 996 7896
all 7897
all 7898
imp 7899 7797
imp 7900 89
imp 7901 89
imp 7880 7902
imp 7903 89
spec 7864 5 1741
mp 7880 1741 1741
= 737 1756
imp 7907 89
all 7908
imp 7909 89
= 7 456
imp 7911 89
all 7912
imp 7913 89
* 1 456
+ 7915 5
= 584 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
s 371
* 7924 267
s 7925
= 1087 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 1085
= 584 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
imp 7923 7939
imp 7910 7940
* 271 584
s 7942
= 1237 7943
imp 7944 89
all 7945
imp 7946 89
* 1 7943
+ 7948 1235
= 591 7949
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
imp 7947 7954
imp 7955 89
imp 600 7956
imp 2410 7957
all 7958
spec 7959 5 1741
spec 7941 1 7960
= 1902 1281
imp 7962 89
all 7963
imp 7964 89
= 737 762
imp 7966 89
all 7967
imp 7968 89
= 2001 5
imp 7970 89
all 7971
imp 7972 89
imp 7973 2667
imp 7969 7974
= 634 17
imp 7976 89
all 7977
imp 7978 89
imp 108 4852
imp 7979 7980
all 7981
spec 125 6 1741
spec 7982 584 7983
spec 7975 861 7984
mp 996 7985 1741
spec 102 584 1741
mp 7965 7986 7987
mp 1509 7961 7988
mp 819 7989 1741
intro 7990
intro 7991
gen 7992
gen 7993
mp 7899 1741 7994
mp 7796 7995 1741
intro 7996
mp 7901 7906 7997
intro 7998
mp 7904 7905 7999
intro 8000
mp 7866 7867 8001
intro 8002
mp 1308 1741 8003
* 1513 17
s 8005
= 924 8006
imp 8007 89
all 8008
imp 8009 89
* 1 8006
+ 8011 922
= 112 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 8010 8017
imp 8018 89
= 634 8006
imp 8020 89
all 8021
imp 8022 89
+ 8011 127
= 112 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8023 8029
imp 8030 89
* 1764 112
s 8032
= 3897 8033
imp 8034 89
all 8035
imp 8036 89
* 1 8033
+ 8038 267
= 127 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8037 8044
imp 8045 89
= 7 8033
imp 8047 89
all 8048
imp 8049 89
+ 8038 5
= 127 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8050 8056
imp 8057 89
imp 8058 7660
imp 8046 8059
* 2414 127
s 8061
= 169 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 17
= 267 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
= 7 8062
imp 8076 89
all 8077
imp 8078 89
+ 8067 5
= 267 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 8079 8085
imp 8086 89
imp 8087 104
imp 8075 8088
all 8089
= 169 456
imp 8091 89
all 8092
imp 8093 89
+ 7915 17
= 584 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
imp 7923 104
imp 8102 8103
all 8104
all 8105
= 591 534
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 532 8111
imp 8112 89
= 591 689
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 688 8118
imp 8119 89
imp 8120 104
imp 8113 8121
all 8122
all 8123
all 8124
spec 702 17 1741
spec 8125 5 8126
spec 8106 633 8127
spec 8090 112 8128
spec 8060 6312 8129
mp 8031 8130 1741
= 3897 635
imp 8132 89
all 8133
imp 8134 89
= 3908 861
imp 8136 89
all 8137
imp 8138 89
* 861 112
s 8140
= 7 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 5
= 127 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
= 832 8033
imp 8155 89
all 8156
imp 8157 89
+ 8038 830
= 127 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8158 8164
imp 8165 89
imp 8154 8166
imp 8139 8167
imp 1509 7896
all 8169
spec 8170 127 1741
spec 8168 1 8171
spec 92 633 1741
mp 8135 8172 8173
mp 7796 8174 1741
mp 8019 8131 8175
mp 7775 8004 8176
intro 8177
mp 7778 7820 8178
intro 8179
mp 7819 1741 8180
intro 8181
gen 8182
mp 7798 7812 8183
intro 8184
dne 8185
intro 8186
mp 980 1741 1741
intro 8188
intro 8189
mp 982 1741 8190
intro 8191
dne 8192
mp 980 8187 8193
intro 8194
mp 868 1741 1741
intro 8196
intro 8197
mp 982 1741 8198
intro 8199
dne 8200
mp 868 8195 8201
intro 8202
mp 983 1741 1741
intro 8204
intro 8205
mp 985 1741 8206
intro 8207
dne 8208
mp 983 8203 8209
intro 8210
mp 247 1741 1741
intro 8212
intro 8213
mp 985 1741 8214
intro 8215
dne 8216
mp 247 8211 8217
intro 8218
mp 986 8219 1741
mp 7781 1741 8220
intro 8221
gen 8222
mp 988 1741 8223
intro 8224
dne 8225
mp 7774 1741 8226
intro 8227
gen 8228
mp 991 1741 8229
intro 8230
dne 8231
intro 8232
gen 8233
gen 8234
gen 8235
mp 1054 7773 8236
intro 8237
= 634 2849
imp 8239 89
all 8240
imp 8241 89
+ 7872 127
= 112 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8242 8248
imp 8249 89
= 7 2849
imp 8251 89
all 8252
imp 8253 89
+ 7872 5
= 112 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 8254 8260
imp 8261 89
imp 8262 2447
imp 8250 8263
= 169 2927
imp 8265 89
all 8266
imp 8267 89
* 1 2927
+ 8269 17
= 127 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8268 8275
imp 8276 89
= 7 2927
imp 8278 89
all 8279
imp 8280 89
+ 8269 5
= 127 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
imp 8289 104
imp 8277 8290
all 8291
= 584 534
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 532 8297
imp 8298 89
= 584 689
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 688 8304
imp 8305 89
imp 8306 104
imp 8299 8307
all 8308
all 8309
all 8310
spec 702 5 1741
spec 8311 1 8312
spec 700 0 8313
spec 8292 17 8314
spec 8264 51 8315
mp 952 8316 1741
mp 247 8317 1741
intro 8318
mp 952 1741 1741
intro 8320
intro 8321
mp 954 1741 8322
intro 8323
dne 8324
mp 952 8319 8325
intro 8326
mp 940 1741 1741
intro 8328
intro 8329
mp 954 1741 8330
intro 8331
dne 8332
mp 940 8327 8333
intro 8334
mp 955 1741 1741
intro 8336
intro 8337
mp 957 1741 8338
intro 8339
dne 8340
mp 955 8335 8341
intro 8342
mp 957 1741 8214
intro 8344
dne 8345
mp 247 8343 8346
intro 8347
mp 958 8348 1741
mp 1618 1741 8349
intro 8350
gen 8351
mp 960 1741 8352
intro 8353
dne 8354
mp 1697 1741 8355
intro 8356
gen 8357
mp 963 1741 8358
intro 8359
dne 8360
intro 8361
gen 8362
gen 8363
mp 968 8238 8364
intro 8365
= 1268 112
imp 8367 89
all 8368
imp 8369 89
= 7105 17
spec 8368 59 1741
* 267 69
= 8373 1
* 2914 5
= 8375 1
= 8375 64
refl 7104
law 8378
subst 8377 2904 112 1741 8379
subst 8376 326 17 1741 8380
= 1 8375
* 2914 1
* 267 70
= 8383 8384
* 2951 1
* 584 59
= 8386 8387
all 8388
spec 86 127 1741
spec 8389 5 8390
spec 8385 1 8391
subst 8382 7104 7105 8392 8379
subst 8374 7104 17 8381 8393
mp 8371 8372 8394
intro 8395
mp 8370 1741 8396
intro 8397
gen 8398
mp 329 1741 8399
intro 8400
dne 8401
mp 6109 1741 8402
intro 8403
gen 8404
mp 329 1741 8405
intro 8406
dne 8407
intro 8408
intro 8409
gen 8410
gen 8411
gen 8412
mp 921 8366 8413
intro 8414
imp 992 89
all 8416
imp 8417 89
imp 906 8418
all 8419
imp 964 89
all 8421
imp 8422 89
ind 906
spec 8421 51 1741
mp 302 8425 4541
intro 8426
mp 8423 8424 8427
imp 7511 89
all 8429
imp 8430 89
spec 8429 1381 1741
* 112 584
s 8433
+ 8434 1
= 8435 1515
imp 8436 89
all 8437
imp 8438 89
+ 1520 8433
= 17 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8439 8445
imp 8446 89
imp 8447 89
imp 7476 8448
imp 8449 89
imp 8450 89
imp 247 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 1042 8459
* 112 591
s 8461
+ 8462 1
= 8463 874
imp 8464 89
all 8465
imp 8466 89
+ 879 8461
= 17 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8467 8473
imp 8474 89
imp 8475 89
imp 1710 8476
imp 8477 89
imp 8478 89
imp 247 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 1114 8487
all 8488
spec 902 17 1741
spec 8489 5 8490
spec 8460 1 8491
mp 860 8492 1741
mp 899 8432 8493
intro 8494
mp 8431 1741 8495
intro 8496
gen 8497
mp 905 1741 8498
intro 8499
dne 8500
intro 8501
gen 8502
mp 8420 8428 8503
gen 8504
mp 908 8415 8505
intro 8506
* 127 584
s 8508
+ 8509 1
= 8510 1515
imp 8511 89
all 8512
imp 8513 89
+ 1520 8508
= 17 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8514 8520
imp 8521 89
imp 8522 89
imp 7476 8523
imp 8524 89
imp 8525 89
imp 247 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
* 267 591
s 8535
+ 8536 1
= 8537 1766
imp 8538 89
all 8539
imp 8540 89
+ 1771 8535
= 17 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8541 8547
imp 8548 89
imp 8549 89
imp 7590 8550
imp 8551 89
imp 8552 89
imp 247 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
= 7 453
imp 8562 89
all 8563
imp 8564 89
* 1 453
+ 8566 5
= 584 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8565 8572
imp 8573 89
imp 8574 266
imp 1760 8575
all 8576
all 8577
imp 8578 89
imp 8549 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 600 266
imp 2410 8587
all 8588
all 8589
imp 8590 89
imp 2429 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
= 795 764
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 761 8604
imp 8605 89
imp 8606 266
imp 755 8607
all 8608
all 8609
imp 8610 89
imp 751 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
all 8619
all 8620
spec 787 5 1741
spec 8621 1 8622
spec 785 371 8623
spec 8599 3673 8624
* 584 762
s 8626
+ 8627 1
= 8628 2416
imp 8629 89
all 8630
imp 8631 89
+ 2421 8626
= 17 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8632 8638
imp 8639 89
imp 8640 89
imp 7638 8641
imp 8642 89
imp 8643 89
imp 247 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 4001 1822
all 8653
all 8654
* 591 795
s 8656
+ 8657 1
= 8658 4007
imp 8659 89
all 8660
imp 8661 89
+ 4012 8656
= 17 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8662 8668
imp 8669 89
imp 8670 89
imp 8655 8671
imp 8672 89
imp 8673 89
imp 247 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
= 112 240
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 238 8687
imp 8688 89
= 267 1242
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 1241 8694
imp 8695 89
imp 7805 8696
imp 2410 8697
all 8698
all 8699
= 112 8633
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8632 8705
imp 8706 89
imp 8707 89
imp 8700 8708
imp 8709 89
imp 8710 89
imp 8689 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
spec 8680 5 1741
spec 8714 1 1741
= 232 2927
imp 8719 89
all 8720
imp 8721 89
+ 8269 51
= 127 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 8722 8728
imp 8729 89
= 304 861
imp 8731 89
all 8732
imp 8733 89
= 304 1281
imp 8735 89
all 8736
imp 8737 89
* 51 127
s 8739
= 7 8740
imp 8741 89
all 8742
imp 8743 89
* 1 8740
+ 8745 5
= 267 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8744 8751
imp 8752 89
imp 8753 8262
imp 8738 8754
spec 8577 0 1741
spec 8755 51 8756
spec 308 267 1741
mp 8734 8757 8758
mp 8730 8759 1741
mp 247 1741 8760
= 5 591
imp 8762 89
* 271 267
s 8764
= 1087 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 1085
= 584 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
+ 271 1
= 8779 1756
imp 8780 89
all 8781
imp 8782 89
+ 7924 1
= 8784 2406
imp 8785 89
all 8786
imp 8787 89
* 7924 584
s 8789
= 7 8790
imp 8791 89
all 8792
imp 8793 89
* 1 8790
+ 8795 5
= 591 8796
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 8794 8801
imp 8802 89
* 7924 127
s 8804
= 7 8805
imp 8806 89
all 8807
imp 8808 89
* 1 8805
+ 8810 5
= 267 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 8809 8816
imp 8817 89
imp 8803 8818
imp 8788 8819
* 1 762
imp 771 8574
imp 4001 8822
all 8823
spec 8824 6 1741
spec 8820 8821 8825
= 8784 6
imp 8827 89
all 8828
imp 8829 89
imp 2667 8830
spec 175 6 1741
spec 8831 591 8832
mp 1165 8833 1741
mp 8783 8826 8834
= 737 795
imp 8836 89
all 8837
imp 8838 89
* 371 584
s 8840
= 7 8841
imp 8842 89
all 8843
imp 8844 89
* 1 8841
+ 8846 5
= 591 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8845 8852
imp 8853 89
= 1237 8790
imp 8855 89
all 8856
imp 8857 89
+ 8795 1235
= 591 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8858 8864
imp 8865 89
imp 8854 8866
imp 8839 8867
* 271 591
s 8869
= 1809 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 1807
= 762 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
imp 771 8883
imp 4577 8884
all 8885
spec 8886 5 1741
spec 8868 1 8887
mp 1165 8888 1741
all 8824
imp 4055 805
all 8891
all 8892
= 737 2406
imp 8894 89
all 8895
imp 8896 89
imp 696 8854
imp 8897 8898
imp 8893 8899
* 168 795
s 8901
= 7 8902
imp 8903 89
all 8904
imp 8905 89
* 1 8902
+ 8907 5
= 1234 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8906 8913
imp 8914 89
imp 8915 771
imp 4934 8916
all 8917
all 8918
imp 8574 771
imp 4001 8920
imp 8919 8921
all 8922
* 168 1234
s 8924
= 7 8925
imp 8926 89
all 8927
imp 8928 89
* 1 8925
+ 8930 5
= 1806 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8929 8936
imp 8937 89
imp 8938 804
imp 583 8939
all 8940
all 8941
imp 600 804
imp 812 8943
imp 8942 8944
all 8945
all 8946
* 168 1806
s 8948
= 7 8949
imp 8950 89
all 8951
imp 8952 89
* 1 8949
+ 8954 5
= 1910 8955
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 8953 8960
imp 8961 89
= 1234 593
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 590 8967
imp 8968 89
imp 8962 8969
imp 583 8970
all 8971
all 8972
= 762 715
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 713 8978
imp 8979 89
imp 8980 8915
imp 812 8981
imp 8973 8982
all 8983
all 8984
all 8985
* 168 1910
s 8987
= 7 8988
imp 8989 89
all 8990
imp 8991 89
* 1 8988
+ 8993 5
= 2007 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8992 8999
imp 9000 89
imp 9001 600
imp 583 9002
all 9003
all 9004
imp 819 8938
imp 812 9006
imp 9005 9007
all 9008
all 9009
all 9010
all 9011
= 2522 797
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 794 9017
imp 9018 89
imp 9019 600
imp 583 9020
all 9021
all 9022
= 1910 593
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 590 9028
imp 9029 89
imp 819 9030
imp 812 9031
imp 9023 9032
all 9033
all 9034
all 9035
all 9036
all 9037
spec 828 267 1741
spec 9038 127 9039
spec 9012 112 9040
spec 8986 17 9041
spec 8947 1281 9042
spec 8923 5 9043
spec 8900 1 9044
mp 8890 9045 1741
mp 1760 9046 1741
mp 266 9047 1741
mp 8574 8889 9048
mp 8778 8835 9049
intro 9050
= 25 762
imp 9052 89
all 9053
imp 9054 89
imp 1869 89
imp 9056 2667
imp 121 9057
spec 210 5 1741
spec 9058 591 9059
spec 3575 591 3576
mp 1760 9061 1741
mp 9055 9060 9062
mp 8763 9063 1741
mp 1165 9051 9064
mp 1099 1741 9065
intro 9066
* 17 1234
s 9068
+ 9069 1
s 6
* 9071 127
s 9072
= 9070 9073
imp 9074 89
all 9075
imp 9076 89
* 1 9073
+ 9078 9068
= 267 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9077 9084
imp 9085 89
subst 5159 5 591 1741 5166
* 4059 127
s 9088
= 1237 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 1235
= 267 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
* 1756 112
s 9103
= 7 9104
imp 9105 89
all 9106
imp 9107 89
* 1 9104
+ 9109 5
= 127 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9108 9115
imp 9116 89
= 3922 9104
imp 9118 89
all 9119
imp 9120 89
+ 9109 591
= 127 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9121 9127
imp 9128 89
+ 1756 1
* 2406 127
s 9131
= 9130 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 762
= 267 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
= 7 9132
imp 9146 89
all 9147
imp 9148 89
+ 9137 5
= 267 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9149 9155
imp 9156 89
= 591 1
imp 9157 9158
imp 9145 9159
* 3997 267
s 9161
= 169 9162
imp 9163 89
all 9164
imp 9165 89
* 1 9162
+ 9167 17
= 584 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9166 9173
imp 9174 89
= 7 9162
imp 9176 89
all 9177
imp 9178 89
+ 9167 5
= 584 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9179 9185
imp 9186 89
imp 9187 104
imp 9175 9188
all 9189
= 169 8841
imp 9191 89
all 9192
imp 9193 89
+ 8846 17
= 591 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9194 9200
imp 9201 89
imp 8854 104
imp 9202 9203
all 9204
all 9205
= 762 534
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 532 9211
imp 9212 89
= 762 689
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 688 9218
imp 9219 89
imp 9220 104
imp 9213 9221
all 9222
all 9223
all 9224
spec 702 112 1741
spec 9225 17 9226
spec 9206 591 9227
spec 9190 584 9228
spec 9160 1 9229
* 1756 267
s 9231
= 3922 9232
imp 9233 89
all 9234
imp 9235 89
* 1 9232
+ 9237 591
= 584 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9236 9243
imp 9244 89
= 9130 1756
imp 9246 89
all 9247
imp 9248 89
+ 2406 1
= 9250 2406
imp 9251 89
all 9252
imp 9253 89
* 2406 584
s 9255
= 7 9256
imp 9257 89
all 9258
imp 9259 89
* 1 9256
+ 9261 5
= 591 9262
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 9260 9267
imp 9268 89
imp 9269 9157
imp 9254 9270
spec 8824 591 1741
spec 9271 584 9272
spec 92 1281 1741
mp 9249 9273 9274
mp 9245 9275 1741
mp 9129 9230 9276
= 169 497
imp 9278 89
all 9279
imp 9280 89
* 1 497
+ 9282 17
= 267 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 9281 9288
imp 9289 89
subst 9290 5 591 1741 1741
mp 9117 9277 9291
subst 9102 584 1 9292 1741
subst 9086 591 5 9087 9293
mp 1099 1741 9294
intro 9295
mp 8763 9067 9296
intro 9297
dne 9298
intro 9299
intro 9300
gen 9301
gen 9302
mp 7590 1741 9303
mp 8549 9304 1741
intro 9305
mp 8552 8761 9306
intro 9307
mp 8555 8718 9308
intro 9309
mp 8716 8717 9310
intro 9311
intro 9312
mp 8578 1741 1741
intro 9314
intro 9315
mp 8580 1741 9316
intro 9317
dne 9318
mp 8578 9313 9319
intro 9320
mp 8549 1741 1741
intro 9322
intro 9323
mp 8580 1741 9324
intro 9325
dne 9326
mp 8549 9321 9327
intro 9328
mp 8581 9329 1741
mp 8682 1741 9330
intro 9331
gen 9332
mp 8583 1741 9333
intro 9334
dne 9335
mp 8652 1741 9336
intro 9337
gen 9338
mp 8586 8625 9339
intro 9340
dne 9341
intro 9342
mp 751 1741 1741
intro 9344
intro 9345
mp 850 1741 9346
intro 9347
dne 9348
mp 751 9343 9349
intro 9350
mp 848 1741 1741
intro 9352
intro 9353
mp 850 1741 9354
intro 9355
dne 9356
mp 848 9351 9357
intro 9358
mp 851 1741 1741
intro 9360
intro 9361
mp 853 1741 9362
intro 9363
dne 9364
mp 851 9359 9365
intro 9366
mp 853 1741 8214
intro 9368
dne 9369
mp 247 9367 9370
intro 9371
mp 854 9372 1741
mp 8561 1741 9373
intro 9374
gen 9375
mp 856 1741 9376
intro 9377
dne 9378
mp 8534 1741 9379
intro 9380
gen 9381
mp 859 1741 9382
intro 9383
dne 9384
intro 9385
gen 9386
gen 9387
gen 9388
mp 903 8507 9389
intro 9390
* 371 591
s 9392
= 7 9393
imp 9394 89
all 9395
imp 9396 89
* 1 9393
+ 9398 5
= 762 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9397 9404
imp 9405 89
imp 9406 89
all 9407
imp 804 89
all 9409
imp 9410 89
= 1234 259
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 257 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
all 9421
spec 408 584 1741
spec 9422 267 9423
spec 9411 5 9424
= 169 9393
imp 9426 89
all 9427
imp 9428 89
+ 9398 17
= 762 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9429 9435
imp 9436 89
* 633 762
s 9438
= 7 9439
imp 9440 89
all 9441
imp 9442 89
* 1 9439
+ 9444 5
= 795 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9443 9450
imp 9451 89
* 633 584
s 9453
= 169 9454
imp 9455 89
all 9456
imp 9457 89
* 1 9454
+ 9459 17
= 591 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9458 9465
imp 9466 89
= 7 9454
imp 9468 89
all 9469
imp 9470 89
+ 9459 5
= 591 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9471 9477
imp 9478 89
imp 9479 104
imp 9467 9480
* 635 591
s 9482
= 169 9483
imp 9484 89
all 9485
imp 9486 89
* 1 9483
+ 9488 17
= 762 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
imp 9487 9494
imp 9495 89
= 7 9483
imp 9497 89
all 9498
imp 9499 89
+ 9488 5
= 762 9501
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9500 9506
imp 9507 89
imp 9508 104
imp 9496 9509
all 9510
* 371 762
s 9512
= 169 9513
imp 9514 89
all 9515
imp 9516 89
* 1 9513
+ 9518 17
= 795 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9517 9524
imp 9525 89
= 7 9513
imp 9527 89
all 9528
imp 9529 89
+ 9518 5
= 795 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9530 9536
imp 9537 89
imp 9538 104
imp 9526 9539
all 9540
all 9541
= 1234 534
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 532 9547
imp 9548 89
= 1234 689
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 688 9554
imp 9555 89
imp 9556 104
imp 9549 9557
all 9558
all 9559
all 9560
spec 702 267 1741
spec 9561 127 9562
spec 9542 17 9563
spec 9511 1 9564
spec 9481 5 9565
= 737 127
imp 9567 89
all 9568
imp 9569 89
= 634 267
imp 9571 89
all 9572
imp 9573 89
imp 9452 9479
imp 9574 9575
imp 755 8916
all 9577
spec 9578 17 1741
spec 9576 1 9579
mp 9570 9580 1741
mp 9406 9581 1741
mp 7923 9566 9582
mp 8102 9583 1741
subst 9452 1 5 9584 1741
mp 9437 1741 9585
intro 9586
gen 9587
mp 9408 9425 9588
intro 9589
dne 9590
intro 9591
intro 9592
intro 9593
gen 9594
gen 9595
gen 9596
gen 9597
gen 9598
gen 9599
gen 9600
mp 829 9391 9601
intro 9602
imp 436 356
imp 317 9604
all 9605
+ 267 17
+ 9607 1
= 9608 5
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9606 9613
imp 9614 89
imp 9615 89
imp 317 9616
imp 9617 89
imp 9618 89
all 9619
+ 584 112
+ 9621 1
= 9622 5
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 359 9627
imp 9628 89
imp 9629 89
imp 317 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
spec 369 113 1741
spec 9635 5 9636
imp 804 266
imp 996 9638
all 9639
all 9640
imp 9641 89
imp 1066 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 771 722
imp 755 9651
all 9652
all 9653
imp 9654 89
all 9655
= 8 267
imp 9657 89
all 9658
imp 9659 89
imp 9660 356
imp 317 9661
all 9662
= 1798 5
imp 9664 89
all 9665
imp 9666 89
imp 804 722
imp 996 9668
all 9669
all 9670
imp 9671 89
all 9672
imp 9673 89
imp 9667 9674
imp 9663 9675
imp 317 9676
imp 8915 722
imp 583 9678
all 9679
all 9680
imp 9681 89
all 9682
imp 9683 89
imp 6020 9684
imp 359 9685
imp 317 9686
all 9687
= 1806 593
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 590 9693
imp 9694 89
imp 9695 722
imp 583 9696
all 9697
all 9698
imp 9699 89
all 9700
imp 9701 89
imp 7973 9702
imp 359 9703
imp 317 9704
all 9705
all 9706
spec 735 127 1741
spec 9707 112 9708
spec 9688 17 9709
spec 9677 1 9710
mp 317 9711 1741
mp 9606 9712 1741
= 1346 9607
imp 9714 89
all 9715
imp 9716 89
= 1798 9621
imp 9718 89
all 9719
imp 9720 89
imp 9626 9667
imp 9721 9722
= 1902 17
imp 9724 89
all 9725
imp 9726 89
imp 108 6020
imp 9727 9728
all 9729
spec 125 127 1741
spec 9730 7233 9731
spec 9723 1 9732
= 7233 7233
spec 9715 5 1741
refl 7233
law 9736
mp 9734 9735 9737
intro 9738
mp 9717 9733 9739
mp 9612 9740 1741
mp 2977 9713 9741
= 3897 1170
imp 9743 89
all 9744
imp 9745 89
+ 1175 267
= 17 9747
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
imp 9746 9752
imp 9753 89
imp 8915 266
imp 1165 9755
all 9756
all 9757
imp 9758 89
imp 9754 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
s 3603
= 634 9768
imp 9769 89
all 9770
imp 9771 89
* 1 9768
+ 9773 127
= 5 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9772 9779
imp 9780 89
= 127 8567
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 8565 9786
imp 9787 89
= 112 8567
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 8565 9793
imp 9794 89
imp 9788 9795
imp 996 9796
all 9797
all 9798
imp 9799 89
imp 9781 9800
imp 9801 89
imp 9802 89
all 9803
imp 9660 488
imp 317 9805
all 9806
= 8 584
imp 9808 89
all 9809
imp 9810 89
imp 9811 569
imp 317 9812
all 9813
* 861 127
s 9815
= 169 9816
imp 9817 89
all 9818
imp 9819 89
* 1 9816
+ 9821 17
= 5 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9820 9827
imp 9828 89
= 267 593
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 590 9834
imp 9835 89
imp 9836 607
imp 1165 9837
all 9838
all 9839
imp 9840 89
imp 9829 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 352 9846
imp 9814 9847
imp 565 9848
imp 352 440
imp 317 9850
all 9851
= 5 8095
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 8094 9857
imp 9858 89
= 584 764
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 761 9864
imp 9865 89
= 112 764
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 761 9871
imp 9872 89
imp 9866 9873
imp 583 9874
all 9875
all 9876
imp 9877 89
imp 9859 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 436 9883
imp 9852 9884
imp 432 9885
all 9886
spec 623 1 1741
spec 622 5 9888
spec 9887 112 9889
spec 9849 17 9890
mp 313 9891 1741
mp 9807 9892 1741
= 9622 17
imp 9894 89
all 9895
imp 9896 89
= 113 9621
imp 9898 89
all 9899
imp 9900 89
+ 591 127
= 128 9902
imp 9903 89
all 9904
imp 9905 89
+ 9902 1
= 9907 5
imp 9908 89
all 9909
imp 9910 89
imp 9911 707
imp 9906 9912
imp 108 2977
imp 4754 9914
all 9915
spec 125 17 1741
spec 9916 9607 9917
spec 9913 5 9918
+ 17 267
= 9920 9607
spec 9899 267 1741
spec 7185 267 7186
mp 9921 9922 9923
intro 9924
mp 9901 9919 9925
mp 9897 9926 1741
mp 117 9893 9927
= 3908 1283
imp 9929 89
all 9930
imp 9931 89
+ 1288 584
= 17 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9932 9938
imp 9939 89
imp 8938 266
imp 1277 9941
all 9942
all 9943
imp 9944 89
imp 9940 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
spec 9951 1 1741
imp 804 9795
imp 996 9955
all 9956
all 9957
imp 9958 89
imp 9781 9959
imp 9960 89
spec 9762 17 1741
mp 9781 1741 1741
= 267 8847
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 8845 9968
imp 9969 89
= 127 8847
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 8845 9975
imp 9976 89
imp 9970 9977
imp 7969 9978
= 267 764
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 761 9984
imp 9985 89
imp 9866 9986
imp 1277 9987
all 9988
spec 9989 5 1741
spec 9979 1 9990
mp 996 9991 1741
* 371 795
s 9993
= 7 9994
imp 9995 89
all 9996
imp 9997 89
* 1 9994
+ 9999 5
= 1234 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9998 10005
imp 10006 89
imp 10007 9970
imp 7969 10008
imp 8938 9866
imp 1277 10010
all 10011
spec 10012 5 1741
spec 10009 1 10013
mp 996 10014 1741
mp 804 10015 1741
mp 9788 9992 10016
intro 10017
intro 10018
gen 10019
gen 10020
mp 9958 9963 10021
intro 10022
mp 9961 9962 10023
intro 10024
mp 9764 9954 10025
intro 10026
intro 10027
mp 9799 1741 1741
intro 10029
intro 10030
mp 9801 1741 10031
intro 10032
dne 10033
mp 9799 10028 10034
intro 10035
intro 9963
intro 10037
mp 9801 1741 10038
intro 10039
dne 10040
mp 9781 10036 10041
intro 10042
mp 9802 10043 1741
mp 9953 1741 10044
intro 10045
gen 10046
mp 9804 9928 10047
intro 10048
dne 10049
mp 9767 1741 10050
intro 10051
gen 10052
mp 9656 9742 10053
intro 10054
dne 10055
intro 10056
mp 9612 1741 1741
intro 10058
intro 10059
mp 9614 1741 10060
intro 10061
dne 10062
mp 9612 10057 10063
intro 10064
mp 9606 1741 1741
intro 10066
intro 10067
mp 9614 1741 10068
intro 10069
dne 10070
mp 9606 10065 10071
intro 10072
mp 9615 1741 1741
intro 10074
intro 10075
mp 9617 1741 10076
intro 10077
dne 10078
mp 9615 10073 10079
intro 10080
mp 317 1741 1741
intro 10082
intro 10083
mp 9617 1741 10084
intro 10085
dne 10086
mp 317 10081 10087
intro 10088
mp 9618 10089 1741
mp 9650 1741 10090
intro 10091
gen 10092
mp 9620 9637 10093
intro 10094
dne 10095
gen 10096
gen 10097
gen 10098
gen 10099
mp 788 9603 10100
intro 10101
= 169 127
imp 10103 89
all 10104
imp 10105 89
imp 771 9795
imp 10106 10107
all 10108
all 10109
imp 10110 89
all 10111
imp 10112 89
imp 352 10113
all 10114
= 25 17
imp 10116 89
all 10117
imp 10118 89
spec 10114 5 1741
spec 92 5 1741
mp 10119 10120 10121
intro 10122
= 169 633
imp 10124 89
all 10125
imp 10126 89
imp 10127 10107
all 10128
all 10129
imp 10130 89
all 10131
imp 10132 89
imp 495 10133
imp 10114 10134
all 10135
= 2 17
imp 10137 89
all 10138
imp 10139 89
imp 251 723
all 10141
all 10142
imp 10143 89
all 10144
imp 10145 89
imp 10140 10146
ind 10114
= 0 259
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 257 10153
imp 10154 89
imp 8574 10155
imp 251 10156
all 10157
all 10158
spec 10144 0 1741
= 169 17
imp 10161 89
all 10162
imp 10163 89
spec 181 5 1741
= 737 0
imp 10166 89
all 10167
imp 10168 89
imp 97 2667
imp 10169 10170
spec 7982 0 7983
spec 10171 5 10172
mp 251 10173 1741
spec 97 5 1741
mp 10140 10174 10175
mp 10164 10165 10176
intro 10177
dne 10178
intro 10179
intro 10180
gen 10181
gen 10182
mp 10159 10160 10183
intro 10184
intro 10185
mp 10147 10148 10186
mp 352 1741 1741
= 169 635
imp 10189 89
all 10190
imp 10191 89
imp 804 607
imp 10192 10193
all 10194
all 10195
imp 10196 89
all 10197
imp 10198 89
imp 8854 89
all 10200
imp 771 89
all 10202
imp 10203 89
= 795 259
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 257 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
all 10214
spec 408 267 1741
spec 10215 127 10216
spec 10204 5 10217
imp 8915 9873
imp 865 10219
all 10220
all 10221
imp 10222 89
all 10223
imp 10224 89
* 633 267
s 10226
= 169 10227
imp 10228 89
all 10229
imp 10230 89
* 1 10227
+ 10232 17
= 5 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10231 10238
imp 10239 89
imp 9986 9873
imp 755 10241
all 10242
all 10243
imp 10244 89
imp 10240 10245
imp 10246 89
imp 10247 89
all 10248
= 304 267
imp 10250 89
all 10251
imp 10252 89
imp 9660 1879
imp 317 10254
all 10255
* 635 584
s 10257
= 169 10258
imp 10259 89
all 10260
imp 10261 89
* 1 10258
+ 10263 17
= 5 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10262 10269
imp 10270 89
= 584 797
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 794 10276
imp 10277 89
= 112 797
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 794 10283
imp 10284 89
imp 10278 10285
imp 996 10286
all 10287
all 10288
imp 10289 89
imp 10271 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 9660 10295
imp 10256 10296
imp 10253 10297
= 304 584
imp 10299 89
all 10300
imp 10301 89
imp 352 2455
imp 317 10303
all 10304
= 5 9430
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 9429 10310
imp 10311 89
= 591 8908
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 8906 10317
imp 10318 89
= 112 8908
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 8906 10324
imp 10325 89
imp 10319 10326
imp 583 10327
all 10328
all 10329
imp 10330 89
imp 10312 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 9811 10336
imp 10305 10337
imp 10302 10338
all 10339
= 762 593
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 590 10345
imp 10346 89
imp 10347 607
imp 583 10348
all 10349
all 10350
imp 10351 89
imp 579 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 352 10357
imp 572 10358
imp 565 10359
all 10360
all 10361
spec 623 5 1741
spec 10362 112 10363
spec 10340 17 10364
spec 10298 1 10365
mp 432 10366 1741
= 8 591
imp 10368 89
all 10369
imp 10370 89
imp 10371 1879
imp 317 10372
spec 10373 1 1741
mp 317 10374 1741
= 128 584
imp 10376 89
all 10377
imp 10378 89
= 25 267
imp 10380 89
all 10381
imp 10382 89
imp 2977 108
imp 10383 10384
spec 125 1 1741
spec 124 112 10386
spec 10385 267 10387
mp 436 10388 1741
mp 10379 10389 1741
mp 9811 10375 10390
intro 10391
intro 10392
gen 10393
mp 443 10367 10394
= 1902 127
imp 10396 89
all 10397
imp 10398 89
imp 7973 108
imp 9055 10400
spec 124 584 10386
spec 10401 112 10402
* 633 591
s 10404
= 7 10405
imp 10406 89
all 10407
imp 10408 89
* 1 10405
+ 10410 5
= 762 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10409 10416
imp 10417 89
= 8 762
imp 10419 89
all 10420
imp 10421 89
imp 10418 10422
= 8 795
imp 10424 89
all 10425
imp 10426 89
imp 804 10427
all 10428
= 8 1234
imp 10430 89
all 10431
imp 10432 89
imp 9418 10433
all 10434
all 10435
spec 628 584 1741
spec 10436 267 10437
spec 10429 17 10438
spec 10423 1 10439
mp 8854 10440 1741
mp 10371 10403 10441
mp 10399 10442 1741
mp 436 10395 10443
imp 8938 10285
imp 1509 10445
all 10446
all 10447
imp 10448 89
all 10449
imp 10450 89
spec 10449 1 1741
= 5 267
imp 10453 89
= 737 591
imp 10455 89
all 10456
imp 10457 89
= 584 9531
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
imp 9530 10463
imp 10464 89
= 127 9531
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 9530 10470
imp 10471 89
imp 10465 10472
imp 10458 10473
= 267 8908
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 8906 10479
imp 10480 89
imp 10319 10481
imp 1165 10482
all 10483
spec 10484 5 1741
spec 10474 1 10485
mp 755 10486 1741
* 371 1234
s 10488
= 7 10489
imp 10490 89
all 10491
imp 10492 89
* 1 10489
+ 10494 5
= 1806 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10493 10500
imp 10501 89
imp 10502 10465
imp 10458 10503
imp 8962 10319
imp 1165 10505
all 10506
spec 10507 5 1741
spec 10504 1 10508
mp 755 10509 1741
mp 8915 10510 1741
mp 9986 10487 10511
intro 10512
= 25 584
imp 10514 89
all 10515
imp 10516 89
spec 9058 267 9059
spec 3575 267 3576
mp 865 10519 1741
mp 10517 10518 10520
mp 10454 10521 1741
mp 755 10513 10522
mp 9873 1741 10523
intro 10524
* 6 762
s 10526
= 169 10527
imp 10528 89
all 10529
imp 10530 89
* 1 10527
+ 10532 17
= 127 10533
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 10531 10538
imp 10539 89
subst 5159 5 267 1741 5166
* 861 795
s 10542
= 7 10543
imp 10544 89
all 10545
imp 10546 89
* 1 10543
+ 10548 5
= 1234 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10547 10554
imp 10555 89
* 1281 762
s 10557
= 7 10558
imp 10559 89
all 10560
imp 10561 89
* 1 10558
+ 10563 5
= 127 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10562 10569
imp 10570 89
= 634 10543
imp 10572 89
all 10573
imp 10574 89
+ 10548 127
= 1234 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10575 10581
imp 10582 89
* 1281 1234
s 10584
= 3897 10585
imp 10586 89
all 10587
imp 10588 89
* 1 10585
+ 10590 267
= 1806 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10589 10596
imp 10597 89
= 7 10585
imp 10599 89
all 10600
imp 10601 89
+ 10590 5
= 1806 10603
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 10602 10608
imp 10609 89
imp 10610 7660
imp 10598 10611
* 1756 1806
s 10613
= 169 10614
imp 10615 89
all 10616
imp 10617 89
* 1 10614
+ 10619 17
= 1910 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10618 10625
imp 10626 89
= 7 10614
imp 10628 89
all 10629
imp 10630 89
+ 10619 5
= 1910 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10631 10637
imp 10638 89
imp 10639 104
imp 10627 10640
all 10641
* 371 1910
s 10643
= 169 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 17
= 2007 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
= 7 10644
imp 10658 89
all 10659
imp 10660 89
+ 10649 5
= 2007 10662
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 10661 10667
imp 10668 89
imp 10669 104
imp 10657 10670
all 10671
all 10672
= 2522 534
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 532 10678
imp 10679 89
= 2522 689
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 688 10685
imp 10686 89
imp 10687 104
imp 10680 10688
all 10689
all 10690
all 10691
spec 702 795 1741
spec 10692 762 10693
spec 10673 267 10694
spec 10642 112 10695
spec 10612 1 10696
mp 10583 10697 1741
mp 10556 10698 1741
subst 10571 112 1 10699 1741
intro 10700
* 6 1234
s 10702
= 169 10703
imp 10704 89
all 10705
imp 10706 89
* 1 10703
+ 10708 17
= 1806 10709
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
imp 10707 10714
imp 10715 89
= 1 584
refl 267
law 10718
subst 10717 267 5 10541 10719
subst 10716 5 267 10720 1741
mp 10556 10701 10721
subst 10540 267 5 10541 10722
mp 9873 1741 10723
intro 10724
mp 10454 10525 10725
intro 10726
dne 10727
intro 10728
intro 10729
gen 10730
gen 10731
mp 10222 10452 10732
intro 10733
intro 10734
mp 10244 1741 1741
intro 10736
intro 10737
mp 10246 1741 10738
intro 10739
dne 10740
mp 10244 10735 10741
intro 10742
mp 10240 1741 1741
intro 10744
intro 10745
mp 10246 1741 10746
intro 10747
dne 10748
mp 10240 10743 10749
intro 10750
mp 10247 10751 1741
mp 10451 1741 10752
intro 10753
gen 10754
mp 10249 10444 10755
intro 10756
dne 10757
mp 10225 1741 10758
intro 10759
gen 10760
mp 10201 10218 10761
intro 10762
dne 10763
mp 10199 1741 10764
intro 10765
gen 10766
mp 10112 10188 10767
intro 10768
dne 10769
intro 10770
= 25 168
imp 10772 89
all 10773
imp 10774 89
imp 186 108
imp 10775 10776
spec 124 193 10386
spec 10777 17 10778
spec 102 1 1741
mp 102 10779 10780
mp 495 10781 1741
mp 352 10771 10782
intro 10783
intro 10784
gen 10785
mp 10136 10187 10786
mp 10115 10123 10787
intro 10788
intro 10789
intro 10790
gen 10791
gen 10792
gen 10793
gen 10794
mp 736 10102 10795
intro 10796
+ 542 5
= 10798 267
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 688 10803
imp 10804 89
+ 542 17
= 10806 267
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 532 10811
imp 10812 89
= 737 10227
imp 10814 89
all 10815
imp 10816 89
* 10227 1
+ 10818 112
= 10819 584
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10817 10824
imp 10825 89
= 7 10227
imp 10827 89
all 10828
imp 10829 89
+ 10818 5
= 10831 584
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10830 10836
imp 10837 89
imp 10838 1869
imp 10826 10839
* 10258 1
+ 10841 17
= 10842 591
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10262 10847
imp 10848 89
= 7 10258
imp 10850 89
all 10851
imp 10852 89
+ 10841 5
= 10854 591
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 10853 10859
imp 10860 89
imp 10861 104
imp 10849 10862
all 10863
= 659 762
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 658 10869
imp 10870 89
= 377 762
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 375 10876
imp 10877 89
imp 10878 104
imp 10871 10879
all 10880
all 10881
spec 678 127 1741
spec 10882 252 10883
spec 10864 5 10884
spec 10840 1 10885
+ 10232 5
= 584 10887
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 10830 10892
imp 10893 89
imp 10894 10838
* 586 1
+ 10896 5
= 10897 591
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 590 10902
imp 10903 89
imp 600 10904
all 10905
= 762 259
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 257 10911
imp 10912 89
= 391 762
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 257 10918
imp 10919 89
imp 10913 10920
all 10921
all 10922
spec 683 127 1741
spec 10923 112 10924
spec 10906 17 10925
spec 10895 5 10926
mp 541 10927 1741
mp 10813 10886 10928
spec 10895 1 10926
mp 696 10930 1741
mp 10805 10929 10931
intro 10932
intro 10933
gen 10934
gen 10935
gen 10936
gen 10937
gen 10938
mp 703 10797 10939
intro 10940
mp 257 1741 1741
intro 10942
intro 10943
mp 265 1741 10944
intro 10945
dne 10946
mp 257 1741 10947
mp 263 1741 1741
intro 10949
intro 10950
mp 265 1741 10951
intro 10952
dne 10953
spec 10808 1 1741
* 500 5
+ 10956 17
= 10957 1
subst 4411 127 259 1741 4413
= 10957 42
= 542 533
spec 66 253 1741
spec 10961 1 10962
refl 391
law 10964
subst 10960 390 258 10963 10965
subst 10958 259 127 10959 10966
mp 392 10955 10967
intro 10968
mp 10810 1741 10969
intro 10970
gen 10971
mp 262 10954 10972
intro 10973
dne 10974
mp 395 10948 10975
intro 10976
intro 10977
gen 10978
gen 10979
gen 10980
gen 10981
mp 684 10941 10982
intro 10983
imp 645 89
all 10985
+ 640 17
= 641 10987
= 3856 7184
= 127 112
imp 10989 10990
= 7163 13
= 267 5
imp 10992 10993
all 10994
spec 46 112 1741
spec 10995 17 10996
spec 10991 640 10997
+ 7782 127
= 10999 1
= 584 1
* 635 1
+ 11002 112
+ 7782 112
= 11003 11004
imp 352 1869
imp 121 11006
spec 214 5 1741
spec 11007 1 11008
= 737 635
imp 11010 89
all 11011
imp 11012 89
= 634 861
imp 11014 89
all 11015
imp 11016 89
+ 1016 112
= 11018 584
+ 11002 127
= 11020 584
imp 11021 204
imp 11019 11022
imp 11017 11023
= 3897 1281
imp 11025 89
all 11026
imp 11027 89
+ 1169 127
= 11029 591
* 861 1
+ 11031 267
= 11032 591
imp 11033 204
imp 11030 11034
imp 11028 11035
all 11036
= 3908 1756
imp 11038 89
all 11039
imp 11040 89
+ 1282 267
= 11042 762
* 1281 1
+ 11044 17
= 11045 762
imp 11046 204
imp 11043 11047
imp 11041 11048
all 11049
all 11050
= 634 2406
imp 11052 89
all 11053
imp 11054 89
+ 4581 112
= 11056 795
* 1756 1
+ 11058 17
= 11059 795
imp 11060 204
imp 11057 11061
imp 11055 11062
all 11063
all 11064
all 11065
= 641 1234
= 644 1234
imp 11068 204
imp 11067 11069
imp 639 11070
all 11071
all 11072
all 11073
all 11074
spec 653 267 1741
spec 11075 127 11076
spec 11066 17 11077
spec 11051 112 11078
spec 11037 1 11079
spec 11024 5 11080
mp 11013 11081 1741
mp 645 11082 1741
mp 642 11083 1741
mp 108 11009 11084
= 3897 861
imp 11086 89
all 11087
imp 11088 89
= 10999 584
= 11003 584
imp 11091 352
imp 11090 11092
imp 11089 11093
= 3908 1281
imp 11095 89
all 11096
imp 11097 89
+ 1169 267
= 11099 591
+ 11031 127
= 11101 591
imp 11102 204
imp 11100 11103
imp 11098 11104
all 11105
= 3922 1756
imp 11107 89
all 11108
imp 11109 89
+ 1282 584
= 11111 762
imp 11112 11047
imp 11110 11113
all 11114
all 11115
spec 11066 112 11077
spec 11116 17 11117
spec 11106 5 11118
spec 11094 1 11119
mp 639 11120 1741
mp 642 11121 1741
mp 645 11122 1741
mp 204 11085 11123
subst 5159 5 1 11124 5166
subst 2996 1 5 11125 2998
refl 10987
law 11127
subst 11005 5 1 11126 11128
= 1 11018
refl 644
law 11131
subst 11130 644 267 1741 11132
subst 11001 644 10987 11129 11133
subst 11000 267 10987 11134 1741
mp 10988 10998 11135
mp 7659 1741 11136
intro 11137
gen 11138
mp 10986 1741 11139
intro 11140
dne 11141
mp 37 1741 11142
intro 11143
gen 11144
mp 662 1741 11145
intro 11146
dne 11147
intro 11148
mp 670 1741 1741
intro 11150
intro 11151
mp 672 1741 11152
intro 11153
dne 11154
mp 670 11149 11155
intro 11156
mp 375 1741 1741
intro 11158
intro 11159
mp 672 1741 11160
intro 11161
dne 11162
mp 375 11157 11163
intro 11164
mp 673 11165 1741
intro 11166
mp 663 1741 1741
intro 11168
intro 11169
mp 665 1741 11170
intro 11171
dne 11172
mp 663 11167 11173
intro 11174
mp 658 1741 1741
intro 11176
intro 11177
mp 665 1741 11178
intro 11179
dne 11180
mp 658 11175 11181
intro 11182
mp 666 11183 1741
intro 11184
intro 11185
gen 11186
gen 11187
gen 11188
gen 11189
mp 679 10984 11190
intro 11191
s 10999
+ 11193 1
= 11194 10999
imp 11195 89
all 11196
imp 11197 89
spec 181 641 1741
+ 11018 1
= 11200 10999
imp 11201 89
all 11202
imp 11203 89
= 11194 11018
imp 11205 89
all 11206
imp 11207 89
+ 8140 267
s 11209
+ 11210 1
+ 3913 127
= 11211 11212
imp 11213 89
all 11214
imp 11215 89
+ 11212 1
= 11217 5
imp 11218 89
all 11219
imp 11220 89
= 11211 5
imp 11222 89
all 11223
imp 11224 89
imp 11221 11225
imp 11216 11226
* 1281 127
+ 11228 584
s 11229
+ 11230 1
= 11231 17
imp 11232 89
all 11233
imp 11234 89
= 11231 5
imp 11236 89
all 11237
imp 11238 89
imp 108 11239
imp 11235 11240
all 11241
s 641
spec 125 11243 1741
spec 11242 644 11244
spec 11227 641 11245
+ 7782 635
+ 11247 1
= 11248 11018
imp 11249 89
all 11250
imp 11251 89
= 11194 11247
imp 11253 89
all 11254
imp 11255 89
+ 8140 861
= 11211 11257
imp 11258 89
all 11259
imp 11260 89
+ 11257 1
= 11262 5
imp 11263 89
all 11264
imp 11265 89
imp 11266 11225
imp 11261 11267
+ 640 633
spec 11242 11269 11244
spec 11268 644 11270
+ 7782 633
+ 11272 1
= 11273 11247
imp 11274 89
all 11275
imp 11276 89
= 11194 11272
imp 11278 89
all 11279
imp 11280 89
+ 8140 635
= 11211 11282
imp 11283 89
all 11284
imp 11285 89
+ 11282 1
= 11287 5
imp 11288 89
all 11289
imp 11290 89
imp 11291 11225
imp 11286 11292
+ 640 371
spec 11242 11294 11244
spec 11293 11269 11295
= 11243 11294
= 11193 1
imp 11298 11225
spec 110 11243 1741
spec 11299 11294 11300
= 1 11272
addS 640 112
law 11303
refl 11294
law 11305
subst 11302 11294 11243 11304 11306
mp 11297 11301 11307
mp 11281 11296 11308
+ 7782 1
= 11310 7782
imp 11311 89
all 11312
imp 11313 89
+ 8140 1
= 11315 8140
imp 11316 89
all 11317
imp 11318 89
= 3897 5
imp 11320 89
all 11321
imp 11322 89
+ 8140 5
= 11287 11324
imp 11325 89
all 11326
imp 11327 89
imp 11323 11328
imp 11319 11329
+ 11228 1
= 11331 11228
imp 11332 89
all 11333
imp 11334 89
+ 11228 17
+ 11336 1
+ 11228 5
= 11337 11338
imp 11339 89
all 11340
imp 11341 89
imp 108 11342
imp 11335 11343
all 11344
+ 9231 1
= 11346 112
imp 11347 89
all 11348
imp 11349 89
+ 9231 17
+ 11351 1
= 11352 135
imp 11353 89
all 11354
imp 11355 89
imp 108 11356
imp 11350 11357
all 11358
all 11359
spec 144 640 1741
spec 11360 640 11361
spec 11345 371 11362
spec 11330 633 11363
spec 92 640 1741
mp 11314 11364 11365
mp 639 11366 1741
mp 11277 11309 11367
mp 11256 11271 11368
+ 1016 1
= 11370 11018
imp 11371 89
all 11372
imp 11373 89
= 11248 1016
imp 11375 89
all 11376
imp 11377 89
= 11262 3913
imp 11379 89
all 11380
imp 11381 89
= 3914 5
imp 11383 89
all 11384
imp 11385 89
imp 11386 11266
imp 11382 11387
+ 11228 1281
+ 11389 1
= 11390 17
imp 11391 89
all 11392
imp 11393 89
= 11390 5
imp 11395 89
all 11396
imp 11397 89
imp 108 11398
imp 11394 11399
all 11400
spec 125 11269 1741
spec 11401 643 11402
spec 11388 644 11403
* 635 168
+ 11405 1
= 11406 1016
imp 11407 89
all 11408
imp 11409 89
= 11248 11405
imp 11411 89
all 11412
imp 11413 89
* 861 371
= 11262 11415
imp 11416 89
all 11417
imp 11418 89
+ 11415 1
= 11420 5
imp 11421 89
all 11422
imp 11423 89
imp 11424 11266
imp 11419 11425
* 633 6
spec 11401 11427 11402
spec 11426 643 11428
= 11269 11427
= 11247 1
imp 11431 11266
spec 110 11269 1741
spec 11432 11427 11433
= 1 11405
mulS 633 5
law 11436
refl 11427
law 11438
subst 11435 11427 11269 11437 11439
mp 11430 11434 11440
mp 11414 11429 11441
= 11420 1169
imp 11443 89
all 11444
imp 11445 89
imp 2667 11446
imp 8139 11447
= 3922 1281
imp 11449 89
all 11450
imp 11451 89
= 3928 1282
imp 11453 89
all 11454
imp 11455 89
imp 108 11456
imp 11452 11457
all 11458
= 9130 112
imp 11460 89
all 11461
imp 11462 89
* 1756 17
+ 11464 1
= 11465 148
imp 11466 89
all 11467
imp 11468 89
imp 108 11469
imp 11463 11470
all 11471
all 11472
spec 157 633 1741
spec 11473 633 11474
spec 11459 6 11475
spec 11448 1 11476
mp 8135 11477 8173
mp 186 11478 1741
mp 11410 11442 11479
mp 11378 11404 11480
= 644 644
spec 11372 17 1741
mp 11482 11483 11132
intro 11484
mp 11374 11481 11485
mp 11252 11369 11486
mp 11208 11246 11487
= 644 641
= 11018 1
imp 11490 11221
spec 110 644 1741
spec 11491 641 11492
= 1 10999
refl 641
law 11495
subst 11494 641 267 1741 11496
subst 11490 267 641 11497 1741
mp 11489 11493 11498
mp 11204 11488 11499
mp 11198 11199 11500
intro 11501
mp 186 11502 5706
intro 11503
dne 11504
intro 11505
intro 11506
intro 11507
gen 11508
gen 11509
gen 11510
gen 11511
gen 11512
gen 11513
mp 654 11192 11514
intro 11515
imp 2996 89
spec 210 1 1741
spec 209 5 11518
imp 360 352
spec 206 5 1741
spec 11520 1 11521
mp 200 11522 1741
mp 204 11519 11523
imp 1869 121
spec 110 5 1741
spec 11525 1 11526
subst 2996 1 5 1741 2998
mp 104 11527 11528
mp 108 1741 11529
intro 11530
mp 11517 11524 11531
intro 11532
gen 11533
gen 11534
mp 632 11516 11535
intro 11536
+ 5 258
= 11538 127
spec 10381 258 1741
* 5 500
+ 17 11541
= 11542 1
= 25 42
spec 15 5 1741
spec 11544 258 11545
subst 11543 259 127 10959 11546
mp 11539 11540 11547
intro 11548
mp 10383 1741 11549
intro 11550
gen 11551
mp 262 10954 11552
intro 11553
dne 11554
intro 11555
gen 11556
gen 11557
gen 11558
gen 11559
mp 629 11537 11560
intro 11561
* 6 267
s 11563
* 11564 1
* 10227 17
s 11566
= 11565 11567
imp 11568 89
all 11569
imp 11570 89
imp 3563 11571
all 11572
imp 11573 89
all 11574
imp 204 440
imp 317 11576
all 11577
* 6 584
s 11579
* 11580 1
* 8841 17
s 11582
= 11581 11583
imp 11584 89
all 11585
imp 11586 89
imp 495 11587
all 11588
imp 11589 89
all 11590
imp 11591 89
imp 11578 11592
imp 432 11593
spec 514 17 1741
spec 11594 5 11595
mp 565 11596 1741
mp 572 11597 1741
+ 10232 112
= 5 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 10817 11604
imp 11605 89
imp 771 9873
imp 755 11607
all 11608
all 11609
imp 11610 89
imp 11606 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
s 10956
* 499 267
+ 11618 17
* 11617 11619
+ 267 11620
= 11621 534
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 532 11626
imp 11627 89
* 10258 112
s 11629
* 10257 591
+ 11631 127
* 11630 11632
+ 591 11633
= 11634 593
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 590 11639
imp 11640 89
imp 600 11641
imp 583 11642
all 11643
all 11644
imp 11645 89
imp 11628 11646
imp 11647 89
s 390
* 252 127
+ 11650 5
* 11649 11651
+ 127 11652
spec 11614 11653 1741
= 25 499
imp 11655 89
all 11656
imp 11657 89
imp 121 3574
spec 175 5 1741
spec 11659 252 11660
= 128 499
imp 11662 89
all 11663
imp 11664 89
= 25 127
imp 11666 89
all 11667
imp 11668 89
= 113 267
imp 11670 89
all 11671
imp 11672 89
imp 2977 121
imp 11673 11674
imp 108 707
imp 1314 11676
all 11677
spec 125 5 1741
spec 11678 112 11679
spec 11675 252 11680
mp 11669 11681 1741
+ 8739 1
= 11683 499
imp 11684 89
all 11685
imp 11686 89
= 128 8739
imp 11688 89
all 11689
imp 11690 89
* 51 267
= 1346 11692
imp 11693 89
all 11694
imp 11695 89
+ 11692 1
= 11697 5
imp 11698 89
all 11699
imp 11700 89
imp 11701 2977
imp 11696 11702
imp 108 9667
imp 4804 11704
all 11705
spec 125 112 1741
spec 11706 2926 11707
spec 11703 252 11708
= 112 2926
imp 7660 2977
spec 110 112 1741
spec 11711 2926 11712
= 1 8739
spec 56 112 1741
refl 2926
law 11716
subst 11714 2926 112 11715 11717
mp 11710 11713 11718
mp 11691 11709 11719
= 128 127
imp 11721 89
all 11722
imp 11723 89
= 304 371
imp 11725 89
all 11726
imp 11727 89
= 304 633
imp 11729 89
all 11730
imp 11731 89
= 11697 640
imp 11733 89
all 11734
imp 11735 89
imp 2977 11736
imp 11732 11737
= 304 635
imp 11739 89
all 11740
imp 11741 89
+ 2848 1
= 11743 1016
imp 11744 89
all 11745
imp 11746 89
imp 108 11747
imp 11742 11748
all 11749
= 11743 148
imp 11751 89
all 11752
imp 11753 89
imp 108 11754
imp 565 11755
all 11756
all 11757
spec 157 51 1741
spec 11758 168 11759
spec 11750 112 11760
spec 11738 112 11761
spec 308 17 1741
mp 11728 11762 11763
spec 92 112 1741
mp 11724 11764 11765
mp 11687 11720 11766
mp 11665 11682 11767
mp 11658 11661 11768
mp 532 1741 11769
* 1 11651
+ 11771 127
* 11772 253
+ 11773 5
= 11653 11774
spec 11623 11772 1741
s 542
* 11777 11619
+ 267 11778
* 1 11619
+ 11780 267
* 11781 500
+ 11782 17
= 11779 11783
s 10818
* 10226 584
+ 11786 5
* 11785 11787
+ 584 11788
* 1 11787
+ 11790 584
* 11791 10227
+ 11792 5
= 11789 11793
all 11794
s 10841
* 10257 17
+ 11797 5
* 11796 11798
+ 17 11799
* 1 11798
+ 11801 17
* 11802 10258
+ 11803 5
= 11800 11804
all 11805
all 11806
spec 527 252 1741
spec 11807 127 11808
spec 11795 5 11809
spec 11784 1 11810
mp 11775 11776 11811
intro 11812
mp 11625 11770 11813
intro 11814
mp 11628 1741 11815
= 10896 11633
imp 11817 89
all 11818
imp 11819 89
* 9393 1
= 11821 5
imp 11822 89
all 11823
imp 11824 89
+ 762 5
= 11826 9430
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 9429 11831
imp 11832 89
imp 11825 11833
imp 9437 11834
+ 11786 112
* 11567 11836
= 169 9439
imp 11838 89
all 11839
imp 11840 89
+ 9444 17
= 795 11842
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 11841 11847
imp 11848 89
* 9439 1
= 11850 5
imp 11851 89
all 11852
imp 11853 89
+ 795 5
= 11855 11842
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11841 11860
imp 11861 89
imp 11854 11862
imp 11849 11863
all 11864
= 169 9994
imp 11866 89
all 11867
imp 11868 89
+ 9999 17
= 1234 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11869 11875
imp 11876 89
* 9994 1
= 11878 5
imp 11879 89
all 11880
imp 11881 89
+ 1234 5
= 11883 11870
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 11869 11888
imp 11889 89
imp 11882 11890
imp 11877 11891
all 11892
all 11893
= 1806 534
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 532 11899
imp 11900 89
+ 1806 5
= 11902 534
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 532 11907
imp 11908 89
imp 546 11909
imp 11901 11910
all 11911
all 11912
all 11913
spec 560 584 1741
spec 11914 267 11915
spec 11894 5 11916
spec 11865 1 11917
spec 11835 11837 11918
mp 600 11919 1741
= 10896 11630
imp 11921 89
all 11922
imp 11923 89
* 861 591
s 11925
* 11926 127
s 11927
= 11821 11928
imp 11929 89
all 11930
imp 11931 89
* 11928 5
= 11821 11933
imp 11934 89
all 11935
imp 11936 89
imp 11932 11937
= 11850 17
imp 11939 89
all 11940
imp 11941 89
= 11850 69
imp 11943 89
all 11944
imp 11945 89
imp 11942 11946
all 11947
spec 337 11564 1741
spec 11948 11567 11949
spec 11938 11836 11950
= 7 584
imp 11952 89
all 11953
imp 11954 89
* 6 591
s 11956
* 11957 1
= 11958 11928
imp 11959 89
all 11960
imp 11961 89
imp 11955 11962
spec 11963 5 1741
mp 583 11964 1741
mp 11924 11951 11965
mp 11820 11920 11966
intro 11967
intro 11968
gen 11969
gen 11970
mp 11645 11816 11971
intro 11972
mp 11648 11654 11973
intro 11974
mp 11616 1741 11975
intro 11976
gen 11977
mp 11575 11598 11978
intro 11979
dne 11980
intro 11981
intro 11982
intro 11983
gen 11984
gen 11985
gen 11986
gen 11987
mp 624 11562 11988
intro 11989
mp 532 1741 1741
intro 11991
intro 11992
mp 540 1741 11993
intro 11994
dne 11995
mp 532 1741 11996
mp 538 1741 1741
intro 11998
intro 11999
mp 540 1741 12000
intro 12001
dne 12002
+ 584 17
= 12004 11599
imp 12005 89
all 12006
imp 12007 89
= 10818 17
imp 12009 89
all 12010
+ 591 112
+ 10263 127
= 12012 12013
imp 12014 89
all 12015
imp 12016 89
* 8 10227
+ 12018 112
= 12004 12019
spec 12015 8 1741
* 18 10258
+ 12022 127
= 7184 12023
* 5 10227
+ 12025 112
= 1 591
refl 584
law 12028
subst 12027 584 12026 1741 12029
* 17 10258
+ 12031 127
+ 12032 1
= 12033 12023
* 10258 5
= 1 12035
refl 10818
law 12037
subst 12036 10818 17 1741 12038
subst 2403 17 10818 12039 2597
+ 12032 12035
= 12041 1
* 1 6320
* 5 6320
+ 268 112
+ 12044 12045
+ 5 12046
+ 6312 12047
+ 12043 12048
+ 1 12049
= 1 12023
= 12023 1
+ 12044 268
+ 5 12053
+ 6312 12054
+ 12043 12055
+ 1 12056
+ 12057 112
* 267 584
* 5 12059
* 17 12059
+ 12061 7661
+ 17 12062
+ 922 12063
+ 12060 12064
+ 5 12065
+ 12066 127
= 12067 1
+ 12056 112
+ 1 12069
+ 12065 127
+ 5 12071
= 12072 8
= 12071 1
+ 12055 112
+ 12043 12075
+ 12064 127
+ 12060 12077
+ 12060 1
= 12078 12079
= 12077 1
+ 12054 112
+ 6312 12082
+ 12063 127
+ 922 12084
+ 922 1
= 12085 12086
= 12084 1
+ 12053 112
+ 5 12089
+ 12062 127
+ 17 12091
= 12092 25
+ 12062 1
+ 7661 1
+ 12061 12095
= 12094 12096
* 584 591
* 112 12098
+ 12099 5
+ 12100 1
+ 12099 8
= 12101 12102
all 12103
spec 23 12044 1741
spec 12104 268 12105
spec 12097 112 12106
refl 12090
law 12108
subst 12093 12089 12046 12107 12109
+ 12063 1
+ 17 12094
= 12111 12112
+ 112 8
= 159 12114
all 12115
spec 23 5 1741
spec 12116 12053 12117
spec 12113 112 12118
subst 12088 12090 12047 12110 12119
refl 12083
law 12121
subst 12087 12082 12047 12120 12122
+ 12064 1
+ 922 12111
= 12124 12125
+ 5735 5
+ 12127 1
+ 5735 8
= 12128 12129
all 12130
spec 23 6312 1741
spec 12131 12054 12132
spec 12126 112 12133
subst 12081 12083 12048 12123 12134
refl 12076
law 12136
subst 12080 12075 12048 12135 12137
+ 12065 1
+ 12060 12124
= 12139 12140
* 17 12098
+ 12142 5
+ 12143 1
+ 12142 8
= 12144 12145
all 12146
spec 23 12043 1741
spec 12147 12055 12148
spec 12141 112 12149
subst 12074 12076 12049 12138 12150
refl 12070
law 12152
subst 12073 12069 12049 12151 12153
+ 12066 1
+ 5 12139
= 12155 12156
spec 23 1 1741
spec 22 12056 12158
spec 12157 112 12159
subst 12068 12070 12050 12154 12160
= 12023 3856
= 12022 1
+ 6320 267
+ 51 12164
* 13 12165
+ 5 17
+ 12059 584
+ 51 12168
* 12167 12169
= 12170 1
+ 12043 6312
+ 1 12172
+ 12173 12054
+ 12060 922
+ 5 12175
+ 12176 12063
= 12177 1
+ 12172 12054
+ 1 12179
+ 12175 12063
+ 5 12181
= 12182 8
+ 12175 1
+ 12060 12086
= 12184 12185
spec 12147 6312 12148
spec 12186 12054 12187
refl 12180
law 12189
subst 12183 12179 12056 12188 12190
+ 12176 1
+ 5 12184
= 12192 12193
spec 22 12172 12158
spec 12194 12054 12195
subst 12178 12180 12057 12191 12196
* 1 12165
* 5 12165
+ 12198 12199
* 5 12169
* 17 12169
+ 12201 12202
= 12203 1
+ 12173 12199
+ 12176 12202
= 12206 12192
= 12202 1
* 5 51
* 5 12164
+ 12209 12210
* 17 51
* 17 12168
+ 12212 12213
= 12214 1
+ 5 12210
+ 17 12213
= 12217 25
+ 12059 1
* 17 12219
+ 12061 70
= 12220 12221
* 112 8
+ 148 326
= 12223 12224
all 12225
spec 74 5 1741
spec 12226 6320 12227
spec 12222 267 12228
refl 12216
law 12230
subst 12218 12210 12053 12229 12231
+ 1 12213
= 12214 12233
refl 12211
law 12235
subst 12234 12209 5 6921 12236
subst 12215 12216 12054 12232 12237
* 17 304
+ 12212 70
= 12239 12240
spec 12226 51 12227
spec 12241 12164 12242
subst 12208 12211 12054 12238 12243
refl 12205
law 12245
subst 12207 12199 12054 12244 12246
+ 1 12202
= 12203 12248
= 12201 1
* 1 12164
+ 52 12251
* 5 12168
+ 12209 12253
= 12254 1
+ 1 12251
+ 5 12253
= 12257 8
* 5 12219
+ 12060 59
= 12259 12260
spec 74 1 1741
spec 73 6320 12262
spec 12261 267 12263
refl 12256
law 12265
subst 12258 12251 12172 12264 12266
+ 1 12253
= 12254 12268
spec 53 1 1741
refl 12252
law 12271
subst 12269 52 1 12270 12272
subst 12255 12256 12173 12267 12273
* 5 304
+ 12209 59
= 12275 12276
spec 73 51 12262
spec 12277 12164 12278
subst 12250 12252 12173 12274 12279
refl 12200
law 12281
subst 12249 12198 12173 12280 12282
subst 12204 12205 12174 12247 12283
* 12167 1
+ 59 70
= 12285 12286
spec 80 1 1741
spec 79 5 12288
spec 12287 12165 12289
subst 12171 12200 12174 12284 12290
subst 12171 12174 12057 12197 12291
* 13 10227
* 12167 10258
= 12294 12285
= 10258 1
+ 12164 51
+ 12168 51
= 12298 1
+ 51 267
+ 6320 12300
+ 12059 304
+ 51 12219
= 12302 12303
+ 12098 8
+ 12098 1
+ 5 12306
= 12305 12307
all 12308
spec 34 6320 1741
spec 12309 51 12310
spec 12304 267 12311
+ 6320 7223
+ 584 51
+ 12059 12314
= 12315 12219
+ 1 584
= 1798 12317
spec 15 267 1741
spec 12318 51 12319
refl 12313
law 12321
subst 12316 7223 12300 12320 12322
+ 12168 1
+ 12059 1798
= 12324 12325
+ 12098 5
+ 12327 1
= 12328 12305
all 12329
spec 23 6320 1741
spec 12330 267 12331
spec 12326 51 12332
subst 12299 12313 12301 12323 12333
subst 12299 12301 12165 12312 12334
s 12164
= 1 12298
+ 12164 0
s 12338
+ 12168 0
s 12340
= 12341 193
add0 12164
law 12343
refl 12339
law 12345
subst 12342 12338 12164 12344 12346
addS 12164 0
law 12348
subst 12299 12339 12336 12347 12349
refl 12297
law 12351
subst 12337 12297 12336 12350 12352
= 10258 193
= 10257 1
* 3822 267
* 12300 584
= 12357 1
+ 267 6320
spec 12318 6320 12319
+ 11692 6320
* 51 584
+ 12362 12059
+ 1 12059
= 12363 12364
spec 56 267 1741
refl 12361
law 12367
subst 12365 11692 267 12366 12368
* 12300 1
+ 55 1268
= 12370 12371
spec 3848 127 3849
spec 12372 267 12373
subst 12358 12361 12359 12369 12374
subst 12358 12359 12164 12360 12375
= 10257 3204
= 635 1
= 1 7223
= 7223 1
= 6846 193
add0 127
law 12382
refl 3866
law 12384
subst 12381 3865 127 12383 12385
addS 127 0
law 12387
subst 12380 3866 633 12386 12388
refl 3860
law 12390
subst 12379 3860 633 12389 12391
subst 12378 3860 3822 7226 12392
refl 10226
law 12394
subst 12377 633 3822 12393 12395
subst 12355 12356 12164 12376 12396
refl 10227
law 12398
subst 12354 10226 12164 12397 12399
subst 12296 12336 12297 12353 12400
subst 12296 12297 12165 12335 12401
refl 12293
law 12403
subst 12295 10227 12165 12402 12404
= 12022 10263
spec 11544 1 11545
refl 12018
law 12408
subst 12406 8 13 12407 12409
subst 12163 12293 12166 12405 12410
subst 12163 12166 12057 12292 12411
refl 12019
law 12413
subst 12162 12018 12057 12412 12414
subst 12052 12058 12050 12161 12415
subst 12051 12019 12050 12416 12414
+ 12047 12173
+ 7661 127
+ 12061 12419
+ 17 12420
+ 12421 12176
= 12422 1
+ 6312 12046
+ 12043 12424
+ 1 12425
+ 5 12426
+ 922 12420
+ 12060 12428
+ 5 12429
+ 17 12430
= 12431 1
+ 5 12425
+ 1 12433
+ 17 12429
+ 5 12435
= 12436 8
= 12435 1
+ 5 12424
+ 12043 12439
+ 17 12428
+ 12060 12441
= 12442 12079
+ 17 12086
+ 922 25
= 12444 12445
+ 5 113
= 12114 12447
all 12448
spec 34 5 1741
spec 12449 6312 12450
spec 12446 12046 12451
refl 12440
law 12453
subst 12443 12439 12048 12452 12454
+ 17 12079
+ 12060 25
= 12456 12457
spec 12449 12043 12450
spec 12458 12424 12459
subst 12438 12440 12049 12455 12460
refl 12434
law 12462
subst 12437 12433 12049 12461 12463
spec 12449 1 12450
spec 32 12425 12465
subst 12432 12434 12050 12464 12466
+ 12046 12173
+ 5 12468
+ 12420 12176
+ 17 12470
= 12471 25
= 12470 1
+ 6312 12045
+ 12043 12474
+ 1 12475
+ 12044 12476
+ 922 12419
+ 12060 12478
+ 5 12479
+ 12061 12480
= 12481 1
+ 12044 12475
+ 1 12483
+ 12061 12479
+ 5 12485
= 12486 8
= 12485 1
+ 12044 12474
+ 12043 12489
+ 12061 12478
+ 12060 12491
= 12492 12079
+ 12061 12086
+ 12061 1
+ 922 12495
= 12494 12496
+ 12099 1
+ 5 12498
= 12102 12499
all 12500
spec 34 12044 1741
spec 12501 6312 12502
spec 12497 12045 12503
refl 12490
law 12505
subst 12493 12489 12424 12504 12506
+ 12061 12079
+ 12060 12495
= 12508 12509
spec 12501 12043 12502
spec 12510 12474 12511
subst 12488 12490 12425 12507 12512
refl 12484
law 12514
subst 12487 12483 12425 12513 12515
+ 12061 8
+ 5 12495
= 12517 12518
spec 12501 1 12502
spec 12519 12475 12520
subst 12482 12484 12426 12516 12521
+ 12045 12173
+ 12044 12523
+ 12419 12176
+ 12061 12525
= 12526 12495
= 12525 1
+ 6312 112
+ 12043 12529
+ 1 12530
+ 268 12531
+ 922 127
+ 12060 12533
+ 5 12534
+ 7661 12535
= 12536 1
+ 268 12530
+ 1 12538
+ 7661 12534
+ 5 12540
= 12541 8
= 12540 1
+ 268 12529
+ 12043 12544
+ 7661 12533
+ 12060 12546
= 12547 12079
+ 7661 12086
+ 922 12095
= 12549 12550
+ 8461 8
+ 8461 1
+ 5 12553
= 12552 12554
all 12555
spec 34 268 1741
spec 12556 6312 12557
spec 12551 112 12558
refl 12545
law 12560
subst 12548 12544 12474 12559 12561
+ 7661 12079
+ 12060 12095
= 12563 12564
spec 12556 12043 12557
spec 12565 12529 12566
subst 12543 12545 12475 12562 12567
refl 12539
law 12569
subst 12542 12538 12475 12568 12570
+ 7661 8
+ 5 12095
= 12572 12573
spec 12556 1 12557
spec 12574 12530 12575
subst 12537 12539 12476 12571 12576
+ 112 12173
+ 268 12578
+ 127 12176
+ 7661 12580
= 12581 12095
= 12580 1
+ 112 12172
+ 1 12584
+ 127 12175
+ 5 12586
= 12587 8
= 12586 1
+ 112 6312
+ 12043 12590
+ 127 922
+ 12060 12592
= 12593 12079
spec 3857 6312 3858
refl 12591
law 12596
subst 12594 12590 12529 12595 12597
+ 127 12079
+ 12060 128
= 12599 12600
+ 267 8
+ 5 1346
= 12602 12603
all 12604
spec 34 112 1741
spec 12605 12043 12606
spec 12601 6312 12607
subst 12589 12591 12530 12598 12608
refl 12585
law 12610
subst 12588 12584 12530 12609 12611
spec 12605 1 12606
spec 7217 12172 12613
subst 12583 12585 12531 12612 12614
refl 12579
law 12616
subst 12582 12578 12531 12615 12617
+ 12419 1
+ 7661 128
= 12619 12620
+ 8461 5
+ 12622 1
= 12623 12552
all 12624
spec 23 268 1741
spec 12625 112 12626
spec 12621 12173 12627
subst 12528 12579 12532 12618 12628
subst 12528 12532 12476 12577 12629
refl 12524
law 12631
subst 12527 12523 12476 12630 12632
+ 12420 1
+ 12061 12619
= 12634 12635
spec 12104 12045 12105
spec 12636 12173 12637
subst 12473 12524 12477 12633 12638
subst 12473 12477 12426 12522 12639
refl 12469
law 12641
subst 12472 12468 12426 12640 12642
+ 12421 1
+ 17 12634
= 12644 12645
spec 12116 12046 12117
spec 12646 12173 12647
subst 12423 12469 12427 12643 12648
subst 12423 12427 12050 12467 12649
+ 12047 10818
+ 12421 12035
= 12652 12644
= 12035 1
* 12165 1
* 12169 5
= 12656 1
* 12164 1
+ 55 12658
* 12168 5
+ 233 12660
= 12661 1
+ 1 12658
+ 5 12660
= 12664 8
= 12660 1
+ 6364 1268
* 12059 5
+ 12668 2951
= 12669 1
+ 12043 1268
+ 12060 2951
= 12672 12079
= 1849 3204
spec 66 267 1741
spec 12674 1 12675
refl 12671
law 12677
subst 12673 1268 6312 12676 12678
+ 1 2951
= 12669 12680
= 12668 1
* 127 6312
* 267 922
= 12684 1
* 3680 267
* 268 1
* 5 1268
= 12687 12688
spec 85 127 3332
spec 12689 267 12690
* 1430 267
* 2943 584
= 12693 3204
spec 6313 1 6314
refl 12692
law 12696
subst 12694 1430 3680 12695 12697
= 1 12693
spec 8389 1 8390
spec 6349 267 12700
subst 12699 12692 12683 12701 12697
subst 12685 12692 12686 12698 12702
subst 12685 12686 12043 12691 12703
* 267 2951
= 12705 1268
refl 6365
law 12707
subst 12706 1268 6312 12676 12708
* 12059 1
* 267 1849
= 12710 12711
spec 8389 267 8390
spec 12712 1 12713
subst 12682 6365 12683 12709 12714
subst 12682 12683 12043 12704 12715
refl 12667
law 12717
subst 12681 6364 12043 12716 12718
subst 12670 12671 12172 12679 12719
* 12168 1
+ 12710 1849
= 12721 12722
* 12327 1
* 12098 1
+ 12725 59
= 12724 12726
all 12727
spec 80 6320 1741
spec 12728 267 12729
spec 12723 1 12730
subst 12666 12667 12172 12720 12731
refl 12663
law 12733
subst 12665 12658 12172 12732 12734
+ 1 12660
= 12661 12736
refl 12659
law 12738
subst 12737 55 1 2792 12739
subst 12662 12663 12173 12735 12740
* 12169 1
+ 55 12721
= 12742 12743
spec 3848 12164 3849
spec 12744 1 12745
subst 12657 12659 12173 12741 12746
= 12035 64
subst 12748 10227 12165 12402 12038
subst 12654 12655 12173 12747 12749
refl 12651
law 12751
subst 12653 10818 12173 12750 12752
+ 1 12035
= 12041 12754
= 12032 1
= 12032 3856
= 12031 1
= 12031 70
refl 12025
law 12760
subst 12759 10227 12165 12402 12761
subst 12758 12199 12054 12244 12762
refl 12026
law 12764
subst 12757 12025 12054 12763 12765
subst 12756 12082 12047 12120 12766
+ 12026 10818
refl 12768
law 12769
subst 12755 12026 12047 12767 12770
subst 12042 12651 12418 12753 12771
subst 12042 12418 12050 12650 12772
subst 12042 12050 12019 12417 12773
subst 12034 10818 17 12040 12774
subst 12024 12026 584 12030 12775
mp 12020 12021 12776
intro 12777
mp 12017 1741 12778
intro 12779
gen 12780
mp 12011 1741 12781
intro 12782
dne 12783
mp 12008 1741 12784
intro 12785
gen 12786
mp 537 12003 12787
intro 12788
dne 12789
mp 551 11997 12790
intro 12791
intro 12792
intro 12793
gen 12794
gen 12795
gen 12796
gen 12797
gen 12798
mp 561 11990 12799
intro 12800
+ 6307 17
* 738 12802
+ 112 12803
= 12804 1
* 1 3668
* 1 5745
* 112 112
* 17 12808
* 1 12809
+ 17 5745
+ 5 12811
+ 12810 12812
+ 12807 12813
+ 12806 12814
+ 64 12815
* 5 12802
+ 12817 112
* 12818 633
+ 12819 17
= 1 12820
= 12820 1
+ 12810 12811
+ 12807 12823
+ 12806 12824
+ 64 12825
+ 12826 5
* 5 3673
* 127 127
* 112 12829
* 5 12830
+ 112 4510
+ 12831 12832
+ 6317 12833
+ 12828 12834
+ 3307 12835
+ 12836 17
= 12837 1
+ 12825 5
+ 64 12839
+ 12835 17
+ 3307 12841
+ 3307 1
= 12842 12843
= 12841 1
+ 12824 5
+ 12806 12846
+ 12834 17
+ 12828 12848
+ 12828 1
= 12849 12850
= 12848 1
+ 12823 5
+ 12807 12853
+ 12833 17
+ 6317 12855
+ 6317 1
= 12856 12857
= 12855 1
+ 12811 5
+ 12810 12860
+ 12832 17
+ 12831 12862
+ 12831 1
= 12863 12864
= 12862 1
+ 5 5745
+ 17 12867
+ 112 25
+ 17 113
= 12869 12870
spec 7218 5 7219
spec 12871 5745 12872
+ 5745 5
+ 17 12874
+ 4510 17
+ 112 12876
= 12877 113
+ 4510 1
+ 1 4510
= 12879 12880
spec 15 5745 1741
spec 12881 5 12882
refl 12875
law 12884
subst 12878 12874 12867 12883 12885
+ 12832 1
+ 112 12879
= 12887 12888
spec 7236 5745 7237
spec 12889 5 12890
subst 12866 12875 12868 12886 12891
subst 12866 12868 12812 12873 12892
refl 12861
law 12894
subst 12865 12860 12812 12893 12895
+ 12833 1
+ 12831 12887
= 12897 12898
* 267 267
* 127 12900
* 17 12901
+ 12902 5
+ 12903 1
+ 12902 8
= 12904 12905
all 12906
spec 23 12810 1741
spec 12907 12811 12908
spec 12899 5 12909
subst 12859 12861 12813 12896 12910
refl 12854
law 12912
subst 12858 12853 12813 12911 12913
+ 12834 1
+ 6317 12897
= 12915 12916
* 17 6320
+ 12918 5
+ 12919 1
+ 12918 8
= 12920 12921
all 12922
spec 23 12807 1741
spec 12923 12823 12924
spec 12917 5 12925
subst 12852 12854 12814 12914 12926
refl 12847
law 12928
subst 12851 12846 12814 12927 12929
+ 12835 1
+ 12828 12915
= 12931 12932
* 17 869
+ 12934 5
+ 12935 1
+ 12934 8
= 12936 12937
all 12938
spec 23 12806 1741
spec 12939 12824 12940
spec 12933 5 12941
subst 12845 12847 12815 12930 12942
refl 12840
law 12944
subst 12844 12839 12815 12943 12945
+ 12836 1
+ 3307 12931
= 12947 12948
+ 12874 1
+ 5745 8
= 12950 12951
all 12952
spec 23 64 1741
spec 12953 12825 12954
spec 12949 5 12955
subst 12838 12840 12816 12946 12956
= 12820 42
= 12819 1
+ 12807 17
+ 64 12960
* 12961 3820
+ 6317 112
+ 3307 12963
* 12964 3822
= 12965 1
+ 64 12806
+ 12967 12824
+ 3307 12828
+ 12969 1
+ 3307 12850
= 12970 12971
spec 12953 12806 12954
spec 12972 12824 12973
* 64 3820
* 12960 3820
+ 12975 12976
* 3307 3822
* 12963 3822
+ 12978 12979
= 12980 1
+ 12967 12976
+ 12969 12979
= 12983 12970
= 12979 1
+ 12807 12810
+ 12986 12811
+ 6317 12831
+ 12988 1
+ 6317 12864
= 12989 12990
spec 12923 12810 12924
spec 12991 12811 12992
* 12807 3820
* 17 3820
+ 12994 12995
* 6317 3822
* 112 3822
+ 12997 12998
= 12999 1
+ 12986 12995
+ 12988 12998
= 13002 12989
= 12998 1
+ 12212 5745
* 112 51
+ 13006 4510
= 13007 12880
spec 53 17 1741
refl 13005
law 13010
subst 13008 12212 17 13009 13011
* 112 304
+ 13006 326
= 13013 13014
* 127 8
+ 2904 1430
= 13016 13017
all 13018
spec 74 17 1741
spec 13019 51 13020
spec 13015 112 13021
subst 13004 13005 12811 13012 13022
refl 13001
law 13024
subst 13003 12995 12811 13023 13025
+ 1 12998
= 12999 13027
= 12997 1
* 12807 51
* 12807 112
+ 13030 13031
* 6317 51
* 6317 127
+ 13033 13034
= 13035 1
+ 12807 13031
+ 6317 13034
= 13038 12857
= 13034 1
* 5745 112
* 1 13041
* 4510 127
* 5 13043
= 13044 59
* 4510 1
* 112 1430
= 13046 13047
all 7106
spec 86 17 1741
spec 13049 112 13050
spec 13048 112 13051
refl 13042
law 13053
subst 13045 13041 12809 13052 13054
* 6317 1
* 5 13046
= 13056 13057
spec 85 5745 3332
spec 13058 112 13059
subst 13040 13042 12810 13055 13060
refl 13037
law 13062
subst 13039 13031 12810 13061 13063
+ 1 13034
= 13035 13065
spec 53 12807 1741
refl 13032
law 13068
subst 13066 13030 12807 13067 13069
subst 13036 13037 12986 13064 13070
* 6317 304
+ 13033 13056
= 13072 13073
* 12918 8
* 12918 5
* 12918 1
+ 13076 13077
= 13075 13078
all 13079
spec 74 12807 1741
spec 13080 51 13081
spec 13074 112 13082
subst 13029 13032 12986 13071 13083
refl 12996
law 13085
subst 13028 12994 12986 13084 13086
subst 13000 13001 12987 13026 13087
* 12963 1
+ 13056 326
= 13089 13090
* 12919 1
+ 13077 59
= 13092 13093
all 13094
spec 80 12807 1741
spec 13095 17 13096
spec 13091 3820 13097
subst 12985 12996 12987 13088 13098
subst 12985 12987 12824 12993 13099
refl 12982
law 13101
subst 12984 12976 12824 13100 13102
+ 1 12979
= 12980 13104
= 12978 1
* 64 51
* 64 112
+ 13107 13108
* 3307 51
* 3307 127
+ 13110 13111
= 13112 1
+ 64 13108
+ 3307 13111
= 13115 12843
* 3307 1
* 5 70
= 13117 13118
spec 85 5 3332
spec 13119 112 13120
refl 13114
law 13122
subst 13116 13108 12806 13121 13123
+ 1 13111
= 13112 13125
spec 53 64 1741
refl 13109
law 13128
subst 13126 13107 64 13127 13129
subst 13113 13114 12967 13124 13130
* 3307 304
+ 13110 13117
= 13132 13133
* 5745 8
* 5745 5
* 5745 1
+ 13136 13137
= 13135 13138
all 13139
spec 74 64 1741
spec 13140 51 13141
spec 13134 112 13142
subst 13106 13109 12967 13131 13143
refl 12977
law 13145
subst 13105 12975 12967 13144 13146
subst 12981 12982 12968 13103 13147
* 12964 1
+ 13117 13089
= 13149 13150
* 12874 1
+ 13137 59
= 13152 13153
all 13154
spec 80 64 1741
spec 13155 12960 13156
spec 13151 3820 13157
subst 12966 12977 12968 13148 13158
subst 12966 12968 12826 12974 13159
* 12961 371
* 12964 633
= 13162 13149
refl 13161
law 13164
subst 13163 371 3820 3879 13165
* 1 633
= 12819 13167
= 12818 1
+ 64 12807
+ 13170 17
+ 3307 6317
+ 13172 1
+ 3307 12857
= 13173 13174
spec 12953 12807 12954
spec 13175 17 13176
= 12818 7184
= 12817 1
* 1 12867
* 5 25
+ 3307 59
= 13181 13182
spec 73 5 12262
spec 13183 5745 13184
= 12817 59
= 12802 1
= 12802 42
spec 3681 17 3682
refl 517
law 13190
subst 13188 421 5745 13189 13191
subst 13187 12874 12867 12883 13192
refl 520
law 13194
subst 13186 517 12867 13193 13195
subst 13179 13180 13170 13185 13196
refl 521
law 13198
subst 13178 520 13170 13197 13199
subst 13169 13171 12961 13177 13200
refl 522
law 13202
subst 13168 521 12961 13201 13203
subst 12959 13161 12962 13166 13204
subst 12959 12962 12826 13160 13205
refl 523
law 13207
subst 12958 522 12826 13206 13208
subst 12822 12827 12816 12957 13209
subst 12821 523 12816 13210 13208
+ 12810 12867
+ 12807 13212
+ 12806 13213
+ 64 13214
+ 17 13215
+ 17 4510
+ 12831 13217
+ 6317 13218
+ 12828 13219
+ 3307 13220
+ 112 13221
= 13222 1
+ 17 13214
+ 64 13224
+ 112 13220
+ 3307 13226
= 13227 12843
= 13226 1
+ 17 13213
+ 12806 13230
+ 112 13219
+ 12828 13232
= 13233 12850
= 13232 1
+ 17 13212
+ 12807 13236
+ 112 13218
+ 6317 13238
= 13239 12857
= 13238 1
+ 12810 12868
+ 112 13217
+ 12831 13243
= 13244 12864
refl 13242
law 13246
subst 13245 12868 12812 12873 13247
+ 112 12864
+ 12831 113
= 13249 13250
spec 7218 12810 7219
spec 13251 12867 13252
subst 13241 13242 12813 13248 13253
refl 13237
law 13255
subst 13240 13236 12813 13254 13256
+ 112 12857
+ 6317 113
= 13258 13259
spec 7218 12807 7219
spec 13260 13212 13261
subst 13235 13237 12814 13257 13262
refl 13231
law 13264
subst 13234 13230 12814 13263 13265
+ 112 12850
+ 12828 113
= 13267 13268
spec 7218 12806 7219
spec 13269 13213 13270
subst 13229 13231 12815 13266 13271
refl 13225
law 13273
subst 13228 13224 12815 13272 13274
+ 112 12843
+ 3307 113
= 13276 13277
spec 7218 64 7219
spec 13278 13214 13279
subst 13223 13225 12816 13275 13280
= 12804 113
= 12803 1
+ 1 1043
+ 51 13284
* 13285 12867
+ 5 6323
+ 51 13287
* 13288 13217
= 13289 1
+ 12806 12986
+ 64 13291
+ 12867 13292
+ 12828 12988
+ 3307 13294
+ 13217 13295
= 13296 1
+ 12810 5745
+ 12807 13298
+ 12806 13299
+ 64 13300
+ 5 13301
+ 12831 4510
+ 6317 13303
+ 12828 13304
+ 3307 13305
+ 17 13306
= 13307 1
+ 5 13300
+ 64 13309
+ 17 13305
+ 3307 13311
= 13312 12843
= 13311 1
+ 5 13299
+ 12806 13315
+ 17 13304
+ 12828 13317
= 13318 12850
= 13317 1
+ 5 13298
+ 12807 13321
+ 17 13303
+ 6317 13323
= 13324 12857
+ 17 12864
+ 12831 25
= 13326 13327
spec 12449 12810 12450
spec 13328 5745 13329
refl 13322
law 13331
subst 13325 13321 13212 13330 13332
+ 17 12857
+ 6317 25
= 13334 13335
spec 12449 12807 12450
spec 13336 13298 13337
subst 13320 13322 13213 13333 13338
refl 13316
law 13340
subst 13319 13315 13213 13339 13341
+ 17 12850
+ 12828 25
= 13343 13344
spec 12449 12806 12450
spec 13345 13299 13346
subst 13314 13316 13214 13342 13347
refl 13310
law 13349
subst 13313 13309 13214 13348 13350
+ 17 12843
+ 3307 25
= 13352 13353
spec 12449 64 12450
spec 13354 13300 13355
subst 13308 13310 13215 13351 13356
+ 5745 13292
+ 5 13358
+ 4510 13295
+ 17 13360
= 13361 25
= 13360 1
+ 5745 13291
+ 64 13364
+ 4510 13294
+ 3307 13366
= 13367 12843
= 13366 1
+ 5745 12986
+ 12806 13370
+ 4510 12988
+ 12828 13372
= 13373 12850
= 13372 1
+ 5745 12810
+ 12807 13376
+ 4510 12831
+ 6317 13378
= 13379 12857
spec 12881 12810 12882
refl 13377
law 13382
subst 13380 13376 13298 13381 13383
+ 4510 12857
+ 6317 12879
= 13385 13386
+ 6320 8
+ 6320 1
+ 5 13389
= 13388 13390
all 13391
spec 34 5745 1741
spec 13392 12807 13393
spec 13387 12810 13394
subst 13375 13377 13299 13384 13395
refl 13371
law 13397
subst 13374 13370 13299 13396 13398
+ 4510 12850
+ 12828 12879
= 13400 13401
spec 13392 12806 13393
spec 13402 12986 13403
subst 13369 13371 13300 13399 13404
refl 13365
law 13406
subst 13368 13364 13300 13405 13407
+ 4510 12843
+ 3307 12879
= 13409 13410
spec 13392 64 13393
spec 13411 13291 13412
subst 13363 13365 13301 13408 13413
refl 13359
law 13415
subst 13362 13358 13301 13414 13416
+ 13217 1
+ 17 12879
= 13418 13419
spec 12116 5745 12117
spec 13420 13292 13421
subst 13297 13359 13302 13417 13422
subst 13297 13302 13215 13357 13423
* 51 12867
* 13284 12867
+ 13425 13426
* 51 13217
* 13287 13217
+ 13428 13429
= 13430 1
+ 12867 13426
+ 13217 13429
= 13433 13418
= 13429 1
+ 12806 12810
+ 13170 13436
+ 12828 12831
+ 13172 13438
= 13439 1
+ 12807 13436
+ 64 13441
+ 6317 13438
+ 3307 13443
= 13444 12843
+ 6317 12850
+ 12828 12857
= 13446 13447
+ 12918 1
+ 5 13449
= 12921 13450
all 13451
spec 34 12807 1741
spec 13452 12806 13453
spec 13448 12810 13454
refl 13442
law 13456
subst 13445 13441 13291 13455 13457
spec 13175 13436 13176
subst 13440 13442 13292 13458 13459
* 1043 12867
+ 13180 13461
* 5 13217
* 6323 13217
+ 13463 13464
= 13465 1
+ 13170 13461
+ 13172 13464
= 13468 13173
= 13464 1
* 1043 5
* 1043 5745
+ 13471 13472
* 6323 17
* 6323 4510
+ 13474 13475
= 13476 1
+ 12806 13472
+ 12828 13475
= 13479 12850
= 13475 1
* 112 5745
* 1 13482
* 127 4510
* 5 13484
= 13485 59
= 13484 1
* 421 112
* 6307 127
= 13489 3680
refl 13488
law 13491
subst 13490 421 5745 13189 13492
= 1 13489
* 6307 1
* 127 326
= 13495 13496
spec 6350 17 6351
spec 13497 112 13498
subst 13494 13488 13482 13499 13492
subst 13487 13488 13041 13493 13500
subst 13487 13041 12809 13052 13501
refl 13483
law 13503
subst 13486 13482 12809 13502 13504
spec 7095 5745 7096
subst 13481 13483 12810 13505 13506
refl 13478
law 13508
subst 13480 13472 12810 13507 13509
+ 1 13475
= 13476 13511
= 13474 1
* 1 148
* 5 146
= 13515 59
refl 13514
law 13517
subst 13516 148 3668 3683 13518
spec 7095 5 7096
subst 13513 13514 12806 13519 13520
refl 13473
law 13522
subst 13512 13471 12806 13521 13523
subst 13477 13478 13436 13510 13524
* 6323 25
+ 13474 7093
= 13526 13527
* 6325 8
* 6325 5
* 6325 1
+ 13530 13531
= 13529 13532
all 13533
spec 74 1043 1741
spec 13534 5 13535
spec 13528 5745 13536
subst 13470 13473 13436 13525 13537
refl 13467
law 13539
subst 13469 13461 13436 13538 13540
+ 1 13464
= 13465 13542
refl 13462
law 13544
subst 13543 13180 13170 13185 13545
subst 13466 13467 13437 13541 13546
* 13287 1
+ 59 7093
= 13548 13549
spec 79 1043 12288
spec 13550 12867 13551
subst 13435 13462 13437 13547 13552
subst 13435 13437 13292 13460 13553
refl 13432
law 13555
subst 13434 13426 13292 13554 13556
+ 1 13429
= 13430 13558
= 13428 1
* 51 5745
+ 233 13561
* 51 4510
+ 2848 13563
= 13564 1
+ 5 13561
+ 17 13563
= 13567 25
spec 56 5745 1741
refl 13566
law 13570
subst 13568 13561 5745 13569 13571
+ 1 13563
= 13564 13573
refl 13562
law 13575
subst 13574 233 5 3836 13576
subst 13565 13566 12867 13572 13577
* 51 25
+ 2848 55
= 13579 13580
* 51 8
+ 233 55
= 13582 13583
all 13584
spec 74 51 1741
spec 13585 5 13586
spec 13581 5745 13587
subst 13560 13562 12867 13578 13588
refl 13427
law 13590
subst 13559 13425 12867 13589 13591
subst 13431 13432 13293 13557 13592
* 13288 1
+ 55 13548
= 13594 13595
spec 3848 13284 3849
spec 13596 12867 13597
subst 13290 13427 13293 13593 13598
subst 13290 13293 13215 13424 13599
* 13285 517
* 13288 12802
= 13602 13594
refl 13601
law 13604
subst 13603 517 12867 13193 13605
* 1 12802
= 12803 13607
= 738 1
+ 13284 51
+ 13287 51
= 13611 1
+ 51 1043
+ 1 13613
+ 5 304
+ 51 8
= 13615 13616
spec 34 1 1741
spec 33 51 13618
spec 13617 1043 13619
+ 1043 51
+ 1 13621
+ 6323 51
+ 5 13623
= 13624 8
+ 6323 1
+ 1 6323
= 13626 13627
spec 15 1043 1741
spec 13628 51 13629
refl 13622
law 13631
subst 13625 13621 13613 13630 13632
+ 13287 1
+ 5 13626
= 13634 13635
spec 22 1043 12158
spec 13636 51 13637
subst 13612 13622 13614 13633 13638
subst 13612 13614 13285 13620 13639
s 13284
= 1 13611
+ 13284 0
s 13643
+ 13287 0
s 13645
= 13646 193
add0 13284
law 13648
refl 13644
law 13650
subst 13647 13643 13284 13649 13651
addS 13284 0
law 13653
subst 13612 13644 13641 13652 13654
refl 13610
law 13656
subst 13642 13610 13641 13655 13657
= 738 193
= 640 1
* 3820 1
* 3822 5
= 13662 1
+ 55 326
+ 233 2904
= 13665 1
+ 1 326
+ 5 2904
= 13668 8
refl 13667
law 13670
subst 13669 326 1043 7099 13671
+ 1 2904
= 13665 13673
refl 13664
law 13675
subst 13674 55 1 2792 13676
subst 13666 13667 13284 13672 13677
spec 3843 1 3850
subst 13663 13664 13284 13678 13679
= 640 64
refl 376
law 13682
subst 13681 371 3820 3879 13683
subst 13660 13661 13284 13680 13684
refl 516
law 13686
subst 13659 376 13284 13685 13687
subst 13609 13641 13610 13658 13688
subst 13609 13610 13285 13640 13689
refl 518
law 13691
subst 13608 516 13285 13690 13692
subst 13283 13601 13286 13606 13693
subst 13283 13286 13215 13600 13694
refl 519
law 13696
subst 13282 518 13215 13695 13697
subst 12805 13216 12816 13281 13698
subst 12805 12816 523 13211 13699
gen 13700
gen 13701
gen 13702
gen 13703
mp 528 12801 13704
intro 13705
imp 495 11571
all 13707
imp 13708 89
all 13709
imp 13710 89
imp 204 13711
all 13712
spec 13712 1 1741
mp 92 13714 3015
intro 13715
imp 375 11571
all 13717
imp 13718 89
all 13719
imp 13720 89
imp 451 13721
imp 13712 13722
all 13723
imp 2653 506
all 13725
imp 13726 89
all 13727
imp 13728 89
imp 97 13729
ind 13712
* 6 112
s 13732
* 13733 1
* 253 0
s 13735
= 13734 13736
imp 13737 89
all 13738
imp 13739 89
imp 2653 13740
all 13741
spec 13727 0 1741
mp 13742 13743 2681
intro 13744
intro 13745
mp 13730 13731 13746
spec 10777 5 10778
mp 102 13748 10780
mp 451 13749 1741
mp 204 1741 13750
* 10258 17
s 13752
= 11581 13753
imp 13754 89
all 13755
imp 13756 89
imp 4857 13757
all 13758
imp 13759 89
all 13760
imp 13761 89
* 456 5
= 13763 11785
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
= 113 112
imp 13770 89
all 13771
imp 13772 89
* 586 5
= 13774 11796
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 3563 13781
imp 11724 13782
imp 10256 13783
imp 10253 13784
imp 9811 2455
imp 317 13786
all 13787
* 757 5
s 11821
= 13789 13790
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 451 13797
imp 10383 13798
imp 13788 13799
imp 10302 13800
all 13801
= 304 591
imp 13803 89
all 13804
imp 13805 89
imp 436 4917
imp 317 13807
all 13808
* 790 5
* 9513 1
s 13811
= 13810 13812
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 451 13819
imp 447 13820
imp 13809 13821
imp 13806 13822
all 13823
all 13824
spec 472 112 1741
spec 13825 17 13826
spec 13802 17 13827
spec 13785 5 13828
mp 432 13829 1741
mp 443 13830 1741
spec 92 17 1741
mp 13773 13831 13832
mp 812 13833 1741
= 7 635
imp 13835 89
all 13836
imp 13837 89
* 11926 17
s 13839
= 11958 13840
imp 13841 89
all 13842
imp 13843 89
imp 13838 13844
all 13845
imp 13846 89
all 13847
imp 13848 89
= 7 861
imp 13850 89
all 13851
imp 13852 89
* 10527 1
* 10558 17
s 13855
= 13854 13856
imp 13857 89
all 13858
imp 13859 89
imp 13853 13860
all 13861
imp 13862 89
all 13863
imp 13864 89
* 127 13840
+ 13866 17
* 11926 13867
s 13868
= 11958 13869
imp 13870 89
all 13871
imp 13872 89
imp 13838 13873
all 13874
* 17 11785
+ 13876 1
spec 13863 13877 1741
* 790 1
= 13879 5
imp 13880 89
all 13881
imp 13882 89
s 12035
* 11630 13884
* 112 13884
+ 13886 5
* 10258 13887
s 13888
= 1 13869
* 11926 1
s 13891
* 127 13892
+ 13893 1
* 11926 13894
s 13895
* 11928 13892
= 13896 13897
* 10558 1
s 13899
* 5 13900
+ 13901 1
* 10558 13902
s 13903
* 10558 5
s 13905
* 13906 13900
= 13904 13907
all 13908
spec 483 10258 1741
spec 13909 112 13910
spec 13898 5 13911
refl 13889
law 13913
subst 13890 13889 13885 13912 13914
imp 3371 89
* 11928 13840
= 11958 13917
imp 13918 89
all 13919
imp 13920 89
* 10558 267
s 13922
= 13879 13923
imp 13924 89
all 13925
imp 13926 89
* 13923 5
= 13879 13928
imp 13929 89
all 13930
imp 13931 89
imp 13927 13932
= 11878 17
imp 13934 89
all 13935
imp 13936 89
= 11878 69
imp 13938 89
all 13939
imp 13940 89
imp 13937 13941
all 13942
* 193 584
s 13944
spec 337 13945 1741
spec 13943 11630 13946
spec 13933 13884 13947
= 13854 13923
imp 13949 89
all 13950
imp 13951 89
imp 11955 13952
spec 13953 1 1741
spec 209 127 11518
spec 339 127 5678
mp 13838 13956 1741
mp 9660 13955 13957
mp 13916 13958 1741
mp 2982 13954 13959
mp 11962 13948 13960
mp 13921 1741 13961
intro 13962
* 10558 112
s 13964
* 13923 13965
= 13854 13966
imp 13967 89
all 13968
imp 13969 89
subst 2996 1 127 1741 2998
* 861 762
s 13972
* 13973 1
= 13974 5
imp 13975 89
all 13976
imp 13977 89
* 13884 11630
= 1 13917
* 11928 1
* 1 11928
= 13981 13982
spec 66 11630 1741
spec 13983 13884 13984
refl 13885
law 13986
subst 13980 13885 13979 13985 13987
* 9483 1
= 13989 13840
imp 13990 89
all 13991
imp 13992 89
= 13974 13965
imp 13994 89
all 13995
imp 13996 89
* 13965 5
= 13974 13998
imp 13999 89
all 14000
imp 14001 89
imp 13997 14002
* 1281 795
s 14004
* 14005 1
= 14006 17
imp 14007 89
all 14008
imp 14009 89
= 14006 69
imp 14011 89
all 14012
imp 14013 89
imp 14010 14014
all 14015
spec 337 9454 1741
spec 14016 13884 14017
spec 14003 11630 14018
* 9454 17
= 14020 13884
spec 13991 17 1741
mp 14021 14022 1741
intro 14023
mp 13993 14019 14024
subst 13978 13979 13885 13988 14025
subst 13970 127 1 13971 14026
mp 13921 1741 14027
intro 14028
mp 13916 13963 14029
intro 14030
dne 14031
subst 13883 13885 13889 13915 14032
intro 14033
gen 14034
mp 13875 13878 14035
intro 14036
mp 13865 1741 14037
intro 14038
gen 14039
mp 13766 1741 14040
intro 14041
dne 14042
mp 13849 1741 14043
intro 14044
gen 14045
mp 13769 13834 14046
intro 14047
dne 14048
mp 13762 1741 14049
intro 14050
gen 14051
mp 13710 13751 14052
intro 14053
dne 14054
intro 14055
intro 14056
gen 14057
mp 13724 13747 14058
mp 13713 13716 14059
intro 14060
intro 14061
gen 14062
gen 14063
mp 515 13706 14064
intro 14065
* 17 3634
+ 14067 5
* 112 14068
s 14069
= 14070 1
* 17 17
* 5 14072
* 1 14073
+ 1381 3307
+ 14074 14075
+ 51 14076
s 421
* 14078 3634
= 1 14079
= 14079 1
+ 51 3307
+ 51 1381
* 14082 14083
+ 51 5745
* 14085 3669
= 14086 1
+ 14074 3307
+ 14083 14088
* 5 12809
+ 14090 5745
+ 3669 14091
= 14092 1
+ 1381 14088
+ 51 14094
+ 3668 14091
+ 51 14096
= 14097 304
+ 14090 1
+ 3668 14099
+ 3668 1
+ 14090 14101
= 14100 14102
+ 3673 8
+ 5 3674
= 14104 14105
all 14106
spec 34 1381 1741
spec 14107 14074 14108
spec 14103 3307 14109
refl 14095
law 14111
subst 14098 14094 14076 14110 14112
+ 3669 1
+ 51 14101
= 14114 14115
+ 3844 1
= 14117 13616
all 14118
spec 23 51 1741
spec 14119 1381 14120
spec 14116 14088 14121
subst 14093 14095 14077 14113 14122
* 51 14083
* 3307 14083
+ 14124 14125
* 51 3669
* 5745 3669
+ 14127 14128
= 14129 1
+ 14083 14125
+ 3669 14128
= 14132 14114
= 14128 1
+ 3307 14074
+ 5745 1
+ 1 5745
= 14136 14137
spec 15 3307 1741
spec 14138 14074 14139
* 3307 1381
+ 13110 14141
* 5745 51
* 5745 3668
+ 14143 14144
= 14145 1
+ 3307 14141
+ 5745 14144
= 14148 14136
= 14144 1
* 1 14072
* 5 14151
* 5 12808
* 17 14153
= 14154 1
* 64 14072
spec 13119 14072 13120
* 59 14072
* 69 12808
* 1 12808
= 14159 14160
= 70 1381
spec 66 5 1741
spec 14162 1 14163
refl 14158
law 14165
subst 14161 59 64 14164 14166
= 1 14159
spec 6335 1 6336
spec 84 14072 14169
subst 14168 14158 14152 14170 14166
subst 14155 14158 14156 14167 14171
subst 14155 14156 14074 14157 14172
* 17 1381
* 5 14174
* 112 3668
* 17 14176
= 14177 70
= 14176 1
* 1381 17
* 3668 1
* 5 326
= 14181 14182
spec 85 17 3332
spec 14183 17 14184
* 70 17
* 148 112
= 14187 1043
= 326 1043
spec 66 17 1741
spec 14189 1 14190
refl 14186
law 14192
subst 14188 70 1381 14191 14193
= 1 14187
spec 13049 1 13050
spec 6334 17 14196
subst 14195 14186 14174 14197 14193
subst 14179 14186 14180 14194 14198
subst 14179 14180 14151 14185 14199
refl 14175
law 14201
subst 14178 14174 14151 14200 14202
* 17 326
= 13137 14204
spec 6335 17 6336
spec 14205 1381 14206
subst 14150 14175 14152 14203 14207
subst 14150 14152 14074 14173 14208
refl 14147
law 14210
subst 14149 14141 14074 14209 14211
+ 1 14144
= 14145 14213
spec 53 3307 1741
refl 14142
law 14216
subst 14214 13110 3307 14215 14217
subst 14146 14147 14135 14212 14218
* 5745 304
+ 14143 13137
= 14220 14221
* 4510 8
+ 6319 13046
= 14223 14224
all 14225
spec 74 3307 1741
spec 14226 51 14227
spec 14222 1381 14228
subst 14134 14142 14135 14219 14229
subst 14134 14135 14088 14140 14230
refl 14131
law 14232
subst 14133 14125 14088 14231 14233
+ 1 14128
= 14129 14235
= 14127 1
* 51 51
* 51 1381
+ 14238 14239
* 51 3668
+ 14238 14241
= 14242 1
+ 51 14239
+ 51 14241
= 14245 304
spec 56 1381 1741
refl 14244
law 14248
subst 14246 14239 1381 14247 14249
+ 1 14241
= 14242 14251
spec 56 51 1741
refl 14240
law 14254
subst 14252 14238 51 14253 14255
subst 14243 14244 14083 14250 14256
* 51 304
+ 14238 55
= 14258 14259
spec 13585 51 13586
spec 14260 1381 14261
subst 14237 14240 14083 14257 14262
refl 14126
law 14264
subst 14236 14124 14083 14263 14265
subst 14130 14131 14089 14234 14266
* 14085 1
+ 55 13137
= 14268 14269
spec 3848 3307 3849
spec 14270 14083 14271
subst 14087 14126 14089 14267 14272
subst 14087 14089 14077 14123 14273
* 14082 474
* 14085 3634
= 14276 14268
= 3634 1
+ 1381 51
+ 1 3668
= 14101 14280
spec 15 1381 1741
spec 14281 51 14282
s 1381
= 1 3672
= 3672 1
+ 1381 0
s 14287
= 3694 193
add0 1381
law 14290
refl 14288
law 14292
subst 14289 14287 1381 14291 14293
addS 1381 0
law 14295
subst 14286 14288 14284 14294 14296
refl 14279
law 14298
subst 14285 14279 14284 14297 14299
= 3634 193
refl 474
law 14302
subst 14301 70 1381 14191 14303
subst 14278 14284 14279 14300 14304
subst 14278 14279 14083 14283 14305
refl 14275
law 14307
subst 14277 474 14083 14306 14308
* 1 3634
= 14079 14310
= 14078 1
+ 3307 51
spec 14138 51 14139
s 3307
+ 5745 51
= 1 14316
= 14316 1
+ 3307 0
s 14319
+ 5745 0
s 14321
= 14322 193
add0 3307
law 14324
refl 14320
law 14326
subst 14323 14319 3307 14325 14327
addS 3307 0
law 14329
subst 14318 14320 14315 14328 14330
refl 14313
law 14332
subst 14317 14313 14315 14331 14333
= 14078 193
spec 14189 5 14190
refl 479
law 14337
subst 14335 69 3307 14336 14338
subst 14312 14315 14313 14334 14339
subst 14312 14313 14082 14314 14340
refl 480
law 14342
subst 14311 479 14082 14341 14343
subst 14081 14275 14084 14309 14344
subst 14081 14084 14077 14274 14345
subst 14080 480 14077 14346 14343
+ 14076 51
+ 3668 5745
+ 14090 14349
+ 14350 51
= 14351 1
+ 51 14075
+ 14074 14353
+ 14090 304
+ 51 14099
= 14355 14356
* 17 12830
+ 14358 8
+ 14358 1
+ 5 14360
= 14359 14361
all 14362
spec 34 14074 1741
spec 14363 51 14364
spec 14357 14075 14365
+ 14075 51
+ 14074 14367
+ 14349 51
+ 14090 14369
= 14370 14099
= 14369 1
+ 1381 14082
+ 3668 304
= 14374 14115
spec 14107 51 14108
spec 14375 3307 14376
+ 1381 14313
+ 3668 14316
= 14379 14101
refl 14378
law 14381
subst 14380 14313 14082 14314 14382
+ 14349 1
+ 3668 14136
= 14384 14385
+ 3673 5
+ 14387 1
= 14388 14104
all 14389
spec 23 1381 1741
spec 14390 3307 14391
spec 14386 51 14392
subst 14372 14378 14373 14383 14393
subst 14372 14373 14353 14377 14394
refl 14368
law 14396
subst 14371 14367 14353 14395 14397
+ 14350 1
+ 14090 14384
= 14399 14400
+ 14358 5
+ 14402 1
= 14403 14359
all 14404
spec 23 14074 1741
spec 14405 14075 14406
spec 14401 51 14407
subst 14352 14368 14354 14398 14408
subst 14352 14354 14077 14366 14409
s 14076
= 1 14351
+ 14076 0
s 14413
+ 14350 0
s 14415
= 14416 193
add0 14076
law 14418
refl 14414
law 14420
subst 14417 14413 14076 14419 14421
addS 14076 0
law 14423
subst 14352 14414 14411 14422 14424
refl 14348
law 14426
subst 14412 14348 14411 14425 14427
= 14070 193
= 14069 1
* 1 3307
+ 14431 5
+ 1 14432
* 17 14433
* 5 5745
+ 14435 17
+ 5 14436
* 112 14437
= 14438 1
* 17 14432
+ 70 14440
* 112 14436
+ 148 14442
= 14443 1
+ 1381 14440
+ 3668 14442
= 14446 14101
= 14442 1
* 17 14431
+ 14449 69
* 112 14435
+ 14451 421
= 14452 1
+ 14074 69
+ 14090 421
= 14455 14099
refl 14454
law 14457
subst 14456 69 3307 14336 14458
+ 1 421
= 14452 14460
= 14451 1
* 17 3307
* 1 14463
* 5 13482
= 14465 59
= 13482 1
* 3307 17
spec 14205 17 14206
* 69 17
= 13488 1043
refl 14470
law 14472
subst 14471 69 3307 14336 14473
= 1 13488
* 112 70
= 1220 14476
spec 13049 5 13050
spec 14477 17 14478
subst 14475 14470 14463 14479 14473
subst 14467 14470 14468 14474 14480
subst 14467 14468 14073 14469 14481
refl 14464
law 14483
subst 14466 14463 14073 14482 14484
* 1381 3307
spec 14183 3307 14184
* 70 3307
* 148 5745
= 14489 12807
refl 14488
law 14491
subst 14490 70 1381 14191 14492
= 1 14489
spec 6334 3307 14196
subst 14494 14488 14449 14495 14492
subst 14462 14488 14486 14493 14496
subst 14462 14486 14464 14487 14497
subst 14462 14464 14074 14485 14498
refl 14450
law 14500
subst 14461 14449 14074 14499 14501
subst 14453 14454 14088 14459 14502
+ 14435 1
* 112 14504
+ 14451 326
= 14505 14506
spec 13019 14431 13020
spec 14507 5 14508
subst 14448 14450 14088 14503 14509
refl 14445
law 14511
subst 14447 14440 14088 14510 14512
+ 1 14442
= 14443 14514
refl 14441
law 14516
subst 14515 70 1381 14191 14517
subst 14444 14445 14094 14513 14518
spec 13019 1 13020
spec 12225 14432 14520
subst 14439 14441 14094 14519 14521
subst 14439 14094 14076 14110 14522
= 14069 326
= 14068 1
+ 14432 1
+ 14436 5
= 14527 1
+ 14431 13
+ 14435 8
+ 5 14504
= 14530 14531
* 17 4510
+ 14533 8
+ 14533 1
+ 5 14535
= 14534 14536
all 14537
spec 34 14431 1741
spec 14538 1 14539
spec 14532 5 14540
+ 14431 8
+ 14435 18
= 14543 14504
refl 14542
law 14545
subst 14544 8 13 12407 14546
+ 14436 1
+ 14435 25
= 14548 14549
+ 14533 5
+ 14551 1
= 14552 14534
all 14553
spec 23 14431 1741
spec 14554 5 14555
spec 14550 1 14556
subst 14528 14542 14529 14547 14557
subst 14528 14529 14433 14541 14558
= 14068 13
= 14067 1
* 5 14083
* 17 3669
= 14563 1
+ 5 14431
spec 11544 14431 11545
* 5 1381
+ 12209 14567
* 17 3668
+ 12212 14569
= 14570 1
+ 5 14567
+ 17 14569
= 14573 25
= 14569 1
* 64 17
spec 13119 17 13120
* 59 17
* 69 112
= 14579 1043
refl 14578
law 14581
subst 14580 59 64 14164 14582
= 1 14579
spec 84 17 14169
subst 14584 14578 14567 14585 14582
subst 14575 14578 14576 14583 14586
subst 14575 14576 14431 14577 14587
refl 14572
law 14589
subst 14574 14567 14431 14588 14590
+ 1 14569
= 14570 14592
refl 14568
law 14594
subst 14593 12209 5 6921 14595
subst 14571 14572 14565 14591 14596
spec 12241 1381 12242
subst 14564 14568 14565 14597 14598
subst 14564 14565 14432 14566 14599
= 14067 70
refl 475
law 14602
subst 14601 474 14083 14306 14603
subst 14561 14562 14432 14600 14604
refl 476
law 14606
subst 14560 475 14432 14605 14607
subst 14525 14526 14433 14559 14608
refl 477
law 14610
subst 14524 476 14433 14609 14611
subst 14430 14434 14076 14523 14612
refl 478
law 14614
subst 14429 477 14076 14613 14615
subst 14071 14411 14348 14428 14616
subst 14071 14348 14077 14410 14617
subst 14071 14077 480 14347 14618
gen 14619
gen 14620
gen 14621
mp 484 14066 14622
intro 14623
* 8841 5
* 9454 1
s 14626
= 14625 14627
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
= 58 267
imp 14635 89
all 14636
spec 10255 193 1741
spec 308 1 1741
mp 308 14638 14639
= 113 127
imp 14641 89
all 14642
imp 14643 89
imp 707 186
imp 10106 14645
spec 2670 17 2671
spec 14646 112 14647
+ 193 5
= 14649 17
spec 493 5 1741
+ 6 17
= 14652 1
+ 51 13
+ 168 5
= 1 14655
= 14655 1
+ 7156 5
= 14658 1
+ 51 18
= 14660 304
refl 13616
law 14662
subst 14661 8 13 12407 14663
+ 7156 1
+ 51 25
= 14665 14666
spec 14119 5 14120
spec 14667 1 14668
subst 14659 13616 14654 14664 14669
= 14655 13
= 168 1
spec 11544 51 11545
= 1 7183
= 7183 1
= 7190 193
add0 5
law 14677
refl 2880
law 14679
subst 14676 2879 5 14678 14680
addS 5 0
law 14682
subst 14675 2880 6 14681 14683
refl 2874
law 14685
subst 14674 2874 6 14684 14686
subst 14672 2874 3844 14673 14687
refl 7
law 14689
subst 14671 6 3844 14688 14690
subst 14657 14117 14654 14670 14691
subst 14656 7 14654 14692 14690
+ 304 5
spec 14119 1 14120
spec 14118 5 14695
= 14652 42
refl 14649
law 14698
subst 14697 193 304 2900 14699
subst 14653 14694 14654 14696 14700
subst 14653 14654 7 14693 14701
subst 14653 7 17 1741 14702
mp 14650 14651 14703
intro 14704
mp 495 14648 14705
mp 14644 14706 1741
mp 3563 14640 14707
* 10405 5
s 13989
= 14709 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
* 8841 1
* 8840 8840
* 8840 14719
s 14720
= 14718 14721
imp 14722 89
all 14723
= 304 8840
imp 14725 89
all 14726
imp 14727 89
spec 419 452 1741
= 304 640
imp 14730 89
all 14731
imp 14732 89
imp 317 14733
imp 11732 14734
spec 324 168 1741
spec 14735 267 14736
mp 11728 14737 11763
mp 10302 14738 1741
mp 14728 14729 14739
* 635 762
s 14741
* 14742 5
s 13974
= 14743 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
* 633 10404
* 3593 14752
+ 14753 5
* 10405 14754
= 14755 14710
imp 14756 89
all 14757
imp 14758 89
* 371 8840
* 3633 14760
+ 14761 1
spec 14749 14762 1741
* 8841 14762
* 9454 14761
s 14765
= 14764 14766
spec 14757 14761 1741
= 14755 1
* 8841 14761
+ 14770 14718
* 10405 14753
+ 14772 14709
= 14773 1
+ 14770 14721
* 10404 10404
* 10404 14776
s 14777
+ 14772 14778
= 14779 1
* 585 14761
s 14781
+ 14770 14782
* 9392 14753
s 14784
+ 14772 14785
= 14786 1
+ 8841 585
* 14788 14761
s 14789
+ 10405 9392
* 14791 14753
s 14792
* 1 14753
s 14794
= 14793 14795
= 1 9483
= 9483 1
+ 371 168
* 14799 584
s 14800
+ 633 371
* 14802 591
s 14803
= 14804 1
+ 8840 585
s 14806
= 1 14791
+ 10405 1
+ 10404 1
s 14810
= 14809 14811
spec 11 8840 1741
spec 14812 585 14813
refl 14788
law 14815
subst 14808 14788 14807 14814 14816
= 14804 193
* 14802 1
+ 643 376
= 14819 14820
+ 635 5
* 14822 1
+ 11002 59
= 14823 14824
all 14825
spec 80 371 1741
spec 14826 168 14827
spec 14821 584 14828
refl 14801
law 14830
subst 14818 14800 14806 14829 14831
subst 14805 14807 14788 14817 14832
s 3322
= 9483 14834
+ 371 17
s 14836
= 1 14802
addS 371 17
law 14839
refl 14799
law 14841
subst 14838 14799 14837 14840 14842
= 635 193
+ 633 112
= 1 14845
refl 14836
law 14847
subst 14846 14836 127 1741 14848
refl 633
law 14850
subst 14844 127 14836 14849 14851
subst 12378 14837 14799 14843 14852
refl 9454
law 14854
subst 14835 633 14799 14853 14855
subst 14798 14801 14788 14833 14856
subst 14797 9454 14788 14857 14855
refl 14790
law 14859
subst 14796 14788 9454 14858 14860
+ 14770 14781
s 14862
+ 14772 14784
s 14864
= 14865 193
= 1 14792
* 14791 1
* 10405 1
* 9392 1
+ 14869 14870
= 14868 14871
+ 14742 5
* 14873 1
* 14742 1
+ 14875 59
= 14874 14876
all 14877
spec 80 8841 1741
spec 14878 585 14879
spec 14872 14761 14880
refl 14789
law 14882
subst 14867 14789 14862 14881 14883
refl 14863
law 14885
subst 14866 14862 14789 14884 14886
addS 14770 14781
law 14888
subst 14787 14863 14790 14887 14889
subst 14787 14790 14766 14861 14890
+ 14772 193
= 14779 14892
= 1 14784
= 14784 1
* 168 3633
* 584 14760
* 14896 14897
* 591 14752
* 1 14899
= 14900 14777
* 371 3593
= 1 14902
= 14902 1
* 168 5
* 371 14905
* 371 17
* 633 14907
= 14908 643
refl 14906
law 14910
subst 14909 14905 584 1741 14911
+ 14435 3668
+ 3307 14913
+ 5 14914
= 1 14908
= 14908 1
+ 5 3307
* 3820 14918
* 3822 12811
= 14920 1
+ 14918 14913
+ 12811 1
+ 17 14136
= 14923 14924
spec 12116 3307 12117
spec 14925 14913 14926
* 51 14918
* 112 14918
+ 14928 14929
* 51 12811
* 127 12811
+ 14931 14932
= 14933 1
+ 14918 14929
+ 12811 14932
= 14936 14923
= 14932 1
+ 3668 14435
spec 3676 14435 3677
* 112 3307
+ 148 14941
* 127 5745
+ 146 14943
= 14944 1
+ 3668 14941
+ 3673 14943
= 14947 3674
= 14943 1
* 5 421
* 17 6307
= 14951 70
refl 14950
law 14953
subst 14952 421 5745 13189 14954
* 3668 17
spec 6331 17 6337
* 148 17
* 146 112
= 14959 1043
refl 14958
law 14961
subst 14960 148 3668 3683 14962
= 1 14959
spec 6346 17 6352
subst 14964 14958 14941 14965 14962
subst 14949 14958 14956 14963 14966
subst 14949 14956 14950 14957 14967
subst 14949 14950 14435 14955 14968
refl 14946
law 14970
subst 14948 14941 14435 14969 14971
+ 1 14943
= 14944 14973
refl 14942
law 14975
subst 14974 148 3668 3683 14976
subst 14945 14946 14939 14972 14977
* 127 25
+ 146 1430
= 14979 14980
* 267 8
+ 2943 1268
= 14982 14983
all 14984
spec 74 112 1741
spec 14985 5 14986
spec 14981 3307 14987
subst 14938 14942 14939 14978 14988
subst 14938 14939 14913 14940 14989
refl 14935
law 14991
subst 14937 14929 14913 14990 14992
+ 1 14932
= 14933 14994
= 14931 1
* 51 3307
+ 233 14997
+ 2848 13561
= 14999 1
+ 5 14997
+ 17 13561
= 15002 25
spec 56 3307 1741
refl 15001
law 15005
subst 15003 14997 3307 15004 15006
+ 1 13561
= 14999 15008
refl 14998
law 15010
subst 15009 233 5 3836 15011
subst 15000 15001 14918 15007 15012
spec 13581 3307 13587
subst 14996 14998 14918 15013 15014
refl 14930
law 15016
subst 14995 14928 14918 15015 15017
subst 14934 14935 14922 14993 15018
spec 3843 14918 3850
subst 14921 14930 14922 15019 15020
subst 14921 14922 14915 14927 15021
* 3820 14905
* 3822 14907
= 15024 3841
= 14907 1
* 7156 5
* 3820 17
= 15028 1
+ 233 69
+ 2848 421
= 15031 1
+ 5 69
+ 17 421
= 15034 25
refl 15033
law 15036
subst 15035 69 3307 14336 15037
= 15031 14460
refl 15030
law 15040
subst 15039 233 5 3836 15041
subst 15032 15033 14918 15038 15042
= 13661 13664
spec 3848 17 3849
spec 15044 5 15045
subst 15029 15030 14918 15043 15046
= 14907 1381
refl 14905
law 15049
subst 15048 168 7156 7201 15050
subst 15026 15027 14918 15047 15051
refl 15023
law 15053
subst 15025 14905 14918 15052 15054
* 1 14907
= 14908 15056
subst 15057 371 3820 3879 14911
subst 14917 15023 14919 15055 15058
subst 14917 14919 14915 15022 15059
subst 14916 14906 14915 15060 14911
* 7156 3817
+ 17 3673
* 3820 15063
= 15064 1
+ 3307 14435
+ 3817 15066
+ 5745 14533
+ 15063 15068
= 15069 1
+ 3668 15066
+ 5 15071
+ 3673 15068
+ 17 15073
= 15074 25
= 15073 1
+ 3307 14939
+ 3673 14533
+ 5745 15078
= 15079 14136
refl 15077
law 15081
subst 15080 14939 14913 14940 15082
+ 3673 14136
+ 5745 3674
= 15084 15085
+ 869 8
+ 869 1
+ 5 15088
= 15087 15089
all 15090
spec 34 3668 1741
spec 15091 3307 15092
spec 15086 14435 15093
subst 15076 15077 14914 15083 15094
refl 15072
law 15096
subst 15075 15071 14914 15095 15097
+ 15063 1
+ 17 3674
= 15099 15100
spec 12116 3668 12117
spec 15101 15066 15102
subst 15070 15072 14915 15098 15103
* 51 3817
* 17 3817
+ 15105 15106
* 51 15063
* 112 15063
+ 15108 15109
= 15110 1
+ 3817 15106
+ 15063 15109
= 15113 15099
= 15109 1
+ 69 14569
* 112 3673
+ 421 15117
= 15118 1
+ 3307 14569
+ 5745 15117
= 15121 14136
= 15117 1
* 3307 112
spec 14205 112 14206
* 421 127
= 15126 3680
refl 14579
law 15128
subst 15127 69 3307 14336 15129
= 1 15126
spec 14477 112 14478
subst 15131 14579 14569 15132 15129
subst 15123 14579 15124 15130 15133
subst 15123 15124 14435 15125 15134
refl 15120
law 15136
subst 15122 14569 14435 15135 15137
+ 1 15117
= 15118 15139
refl 15116
law 15141
subst 15140 69 3307 14336 15142
subst 15119 15120 15066 15138 15143
* 112 25
+ 421 326
= 15145 15146
spec 13019 5 13020
spec 15147 3668 15148
subst 15115 15116 15066 15144 15149
refl 15112
law 15151
subst 15114 15106 15066 15150 15152
+ 1 15109
= 15110 15154
= 15108 1
+ 233 14241
* 51 3673
+ 2848 15158
= 15159 1
+ 5 14241
+ 17 15158
= 15162 25
spec 56 3668 1741
refl 15161
law 15165
subst 15163 14241 3668 15164 15166
+ 1 15158
= 15159 15168
refl 15157
law 15170
subst 15169 233 5 3836 15171
subst 15160 15161 3817 15167 15172
spec 13581 3668 13587
subst 15156 15157 3817 15173 15174
refl 15107
law 15176
subst 15155 15105 3817 15175 15177
subst 15111 15112 15067 15153 15178
spec 15044 3817 15045
subst 15065 15107 15067 15179 15180
subst 15065 15067 14915 15104 15181
* 7156 3633
* 3820 3593
= 15184 13661
refl 15183
law 15186
subst 15185 3633 3817 3883 15187
* 1 3593
= 14902 15189
refl 14896
law 15191
subst 15190 168 7156 7201 15192
subst 14904 15183 15062 15188 15193
subst 14904 15062 14915 15182 15194
subst 14904 14915 14906 15061 15195
subst 14904 14906 8840 14912 15196
subst 14903 14896 8840 15197 15192
* 10404 1
= 15199 14777
= 1 14899
= 14899 1
* 584 371
* 15203 8840
* 591 633
* 15205 10404
* 1 10404
= 15206 15207
spec 3323 371 3324
refl 15204
law 15210
subst 15208 15203 8840 15209 15211
= 1 15206
* 15205 1
* 591 643
= 15214 15215
spec 3351 371 3352
spec 15216 8840 15217
subst 15213 15204 14897 15218 15211
subst 15202 15204 14719 15212 15219
refl 14897
law 15221
subst 15201 14897 14719 15220 15222
refl 14720
law 15224
subst 15200 14719 14897 15223 15225
subst 14901 8840 14896 15198 15226
* 3593 1
* 9392 15228
* 14902 1953
= 15229 15230
* 9438 59
* 640 2047
= 15232 15233
all 15234
* 7782 59
* 1016 70
= 15236 15237
all 15238
all 15239
spec 427 168 1741
spec 15240 584 15241
spec 15235 3633 15242
spec 15231 14760 15243
subst 14895 14898 14720 15227 15244
refl 14781
law 15246
subst 14894 14781 14720 15245 15247
refl 14775
law 15249
subst 14893 14720 14781 15248 15250
subst 14780 14783 14766 14891 15251
+ 14772 1
= 14773 15253
refl 14771
law 15255
subst 15254 14718 14721 1741 15256
subst 14774 14775 14766 15252 15257
+ 14753 1
* 10405 15259
+ 14772 14869
= 15260 15261
* 14742 8
+ 14743 14875
= 15263 15264
all 15265
spec 74 8841 1741
spec 15266 14761 15267
spec 15262 1 15268
subst 14769 14771 14766 15258 15269
mp 14767 14768 15270
intro 15271
mp 14759 14763 15272
intro 15273
mp 14751 1741 15274
intro 15275
gen 15276
mp 14724 14740 15277
intro 15278
dne 15279
mp 14717 1741 15280
intro 15281
gen 15282
mp 14637 14708 15283
intro 15284
dne 15285
mp 14634 1741 15286
intro 15287
gen 15288
mp 450 1741 15289
intro 15290
dne 15291
intro 15292
intro 15293
intro 15294
intro 15295
gen 15296
gen 15297
gen 15298
gen 15299
mp 473 14624 15300
intro 15301
* 6307 69
= 15303 1
* 112 83
* 112 69
* 127 15306
= 15307 1
* 112 13118
* 146 148
= 1 15310
spec 6346 70 6352
refl 423
law 15313
subst 15311 423 15309 15312 15314
= 15307 1430
= 15306 1
* 17 148
= 1 15318
= 15318 1
= 15318 70
refl 13118
law 15322
subst 15321 70 1381 14191 15323
subst 15320 14567 14431 14588 15324
subst 15319 13118 14431 15325 15323
* 17 64
= 14941 1
* 1 69
= 14950 59
refl 15329
law 15331
subst 15330 69 3307 14336 15332
* 1381 5
spec 14183 5 14184
* 70 5
= 14958 1381
refl 15336
law 15338
subst 15337 70 1381 14191 15339
= 1 14958
spec 6334 5 14196
subst 15341 15336 15327 15342 15339
subst 15328 15336 15334 15340 15343
subst 15328 15334 15329 15335 15344
subst 15328 15329 14431 15333 15345
= 15306 326
refl 83
law 15348
subst 15347 59 64 14164 15349
subst 15317 15327 14431 15346 15350
subst 15317 14431 13118 15326 15351
refl 15305
law 15353
subst 15316 83 13118 15352 15354
subst 15308 15309 423 15315 15355
spec 13497 59 13498
subst 15304 15305 423 15356 15357
gen 15358
gen 15359
gen 15360
gen 15361
mp 428 15302 15362
intro 15363
spec 410 1 1741
mp 317 15365 1741
* 168 1
* 17 14072
s 15368
= 15367 15369
imp 15370 89
all 15371
imp 15372 89
s 59
* 6 15374
= 15375 414
spec 15371 15374 1741
s 64
* 193 15378
* 1 1
* 1 15380
s 15381
= 15379 15382
subst 5159 5 193 1741 5166
* 6 5
s 15385
* 9071 15386
= 15387 1
+ 15380 15381
+ 15380 15389
+ 15380 15390
+ 1 15391
+ 1 15392
+ 1 15393
+ 51 15394
+ 51 15395
* 193 193
* 193 15397
s 15398
* 6 6
* 6 15400
s 15401
= 1 15402
= 15402 1
+ 15395 51
+ 412 413
+ 412 15406
+ 412 15407
+ 5 15408
+ 5 15409
+ 5 15410
+ 51 15411
+ 15412 51
= 15413 1
+ 15394 51
+ 51 15415
+ 15411 51
+ 51 15417
= 15418 304
= 15417 1
+ 51 15393
+ 1 15421
spec 13617 15393 13619
+ 15393 51
+ 1 15424
+ 15410 51
+ 5 15426
= 15427 8
= 15426 1
+ 51 15392
+ 1 15430
spec 13617 15392 13619
+ 15392 51
+ 1 15433
+ 15409 51
+ 5 15435
= 15436 8
= 15435 1
+ 51 15391
+ 1 15439
spec 13617 15391 13619
+ 15391 51
+ 1 15442
+ 15408 51
+ 5 15444
= 15445 8
= 15444 1
+ 51 15390
+ 15380 15448
+ 412 304
+ 412 1
+ 51 15451
= 15450 15452
+ 14072 8
+ 14072 1
+ 5 15455
= 15454 15456
all 15457
spec 34 15380 1741
spec 15458 51 15459
spec 15453 15390 15460
+ 15390 51
+ 15380 15462
+ 15407 51
+ 412 15464
= 15465 15451
= 15464 1
+ 51 15389
+ 15380 15468
spec 15453 15389 15460
+ 15389 51
+ 15380 15471
+ 15406 51
+ 412 15473
= 15474 15451
= 15473 1
+ 51 15381
+ 15380 15477
spec 15453 15381 15460
+ 15381 51
+ 15380 15480
+ 413 51
+ 412 15482
= 15483 15451
+ 413 1
+ 1 413
= 15485 15486
spec 15 15381 1741
spec 15487 51 15488
refl 15481
law 15490
subst 15484 15480 15477 15489 15491
+ 15406 1
+ 412 15485
= 15493 15494
+ 14072 5
+ 15496 1
= 15497 15454
all 15498
spec 23 15380 1741
spec 15499 15381 15500
spec 15495 51 15501
subst 15476 15481 15478 15492 15502
subst 15476 15478 15468 15479 15503
refl 15472
law 15505
subst 15475 15471 15468 15504 15506
+ 15407 1
+ 412 15493
= 15508 15509
spec 15499 15389 15500
spec 15510 51 15511
subst 15467 15472 15469 15507 15512
subst 15467 15469 15448 15470 15513
refl 15463
law 15515
subst 15466 15462 15448 15514 15516
+ 15408 1
+ 412 15508
= 15518 15519
spec 15499 15390 15500
spec 15520 51 15521
subst 15447 15463 15449 15517 15522
subst 15447 15449 15439 15461 15523
refl 15443
law 15525
subst 15446 15442 15439 15524 15526
+ 15409 1
+ 5 15518
= 15528 15529
spec 22 15391 12158
spec 15530 51 15531
subst 15438 15443 15440 15527 15532
subst 15438 15440 15430 15441 15533
refl 15434
law 15535
subst 15437 15433 15430 15534 15536
+ 15410 1
+ 5 15528
= 15538 15539
spec 22 15392 12158
spec 15540 51 15541
subst 15429 15434 15431 15537 15542
subst 15429 15431 15421 15432 15543
refl 15425
law 15545
subst 15428 15424 15421 15544 15546
+ 15411 1
+ 5 15538
= 15548 15549
spec 22 15393 12158
spec 15550 51 15551
subst 15420 15425 15422 15547 15552
subst 15420 15422 15395 15423 15553
refl 15416
law 15555
subst 15419 15415 15395 15554 15556
+ 15412 1
+ 51 15548
= 15558 15559
spec 14119 15394 14120
spec 15560 51 15561
subst 15414 15416 15396 15557 15562
s 15395
= 1 15413
+ 15395 0
s 15566
+ 15412 0
s 15568
= 15569 193
add0 15395
law 15571
refl 15567
law 15573
subst 15570 15566 15395 15572 15574
addS 15395 0
law 15576
subst 15414 15567 15564 15575 15577
refl 15405
law 15579
subst 15565 15405 15564 15578 15580
= 15402 193
= 15401 1
+ 1 15380
+ 1 15584
+ 51 15585
* 304 15586
+ 5 412
+ 5 15588
+ 51 15589
* 3844 15590
= 15591 1
+ 1 15390
+ 15586 15593
+ 5 15407
+ 15590 15595
= 15596 1
+ 15585 15593
+ 51 15598
+ 15589 15595
+ 51 15600
= 15601 304
= 15600 1
+ 15584 15593
+ 1 15604
+ 15588 15595
+ 5 15606
= 15607 8
= 15606 1
+ 15380 15593
+ 1 15610
+ 412 15595
+ 5 15612
= 15613 8
+ 412 8
+ 5 15451
= 15615 15616
spec 15458 1 15459
spec 15617 15390 15618
refl 15611
law 15620
subst 15614 15610 15392 15619 15621
+ 15588 1
= 15623 15616
spec 22 15380 12158
spec 15624 15593 15625
subst 15609 15611 15393 15622 15626
refl 15605
law 15628
subst 15608 15604 15393 15627 15629
+ 15589 1
+ 5 15623
= 15631 15632
spec 22 15584 12158
spec 15633 15593 15634
subst 15603 15605 15394 15630 15635
refl 15599
law 15637
subst 15602 15598 15394 15636 15638
+ 15590 1
+ 51 15631
= 15640 15641
spec 14119 15585 14120
spec 15642 15593 15643
subst 15597 15599 15395 15639 15644
* 51 15586
* 1 15586
+ 15646 15647
* 51 15590
* 5 15590
+ 15649 15650
= 15651 1
+ 15586 15647
+ 15590 15650
= 15654 15640
= 15650 1
* 1 15585
+ 52 15657
* 5 15589
+ 12209 15659
= 15660 1
+ 1 15657
+ 5 15659
= 15663 8
= 15659 1
* 1 15584
+ 15380 15666
* 5 15588
+ 412 15668
= 15669 15451
* 5 8
+ 412 59
= 15671 15672
spec 73 1 12262
spec 15673 15380 15674
refl 15667
law 15676
subst 15670 15666 15389 15675 15677
spec 15673 15584 15674
subst 15665 15667 15390 15678 15679
refl 15662
law 15681
subst 15664 15657 15390 15680 15682
+ 1 15659
= 15660 15684
refl 15658
law 15686
subst 15685 52 1 12270 15687
subst 15661 15662 15593 15683 15688
spec 12277 15585 12278
subst 15656 15658 15593 15689 15690
refl 15653
law 15692
subst 15655 15647 15593 15691 15693
+ 1 15650
= 15651 15695
= 15649 1
* 51 15585
+ 14238 15698
* 51 15589
+ 14238 15700
= 15701 1
+ 51 15698
+ 51 15700
= 15704 304
= 15700 1
* 51 15584
+ 55 15707
* 51 15588
+ 233 15709
= 15710 1
+ 1 15707
+ 5 15709
= 15713 8
= 15709 1
* 51 15380
+ 55 15716
* 51 412
+ 233 15718
= 15719 1
+ 1 15716
+ 5 15718
= 15722 8
spec 56 15380 1741
refl 15721
law 15725
subst 15723 15716 15380 15724 15726
+ 1 15718
= 15719 15728
refl 15717
law 15730
subst 15729 55 1 2792 15731
subst 15720 15721 15584 15727 15732
spec 13585 1 13586
spec 13584 15380 15734
subst 15715 15717 15584 15733 15735
refl 15712
law 15737
subst 15714 15707 15584 15736 15738
+ 1 15709
= 15710 15740
refl 15708
law 15742
subst 15741 55 1 2792 15743
subst 15711 15712 15585 15739 15744
spec 13584 15584 15734
subst 15706 15708 15585 15745 15746
refl 15703
law 15748
subst 15705 15698 15585 15747 15749
+ 1 15700
= 15701 15751
refl 15699
law 15753
subst 15752 14238 51 14253 15754
subst 15702 15703 15586 15750 15755
spec 14260 15585 14261
subst 15697 15699 15586 15756 15757
refl 15648
law 15759
subst 15696 15646 15586 15758 15760
subst 15652 15653 15594 15694 15761
spec 3848 1 3849
spec 3847 15586 15763
subst 15592 15648 15594 15762 15764
subst 15592 15594 15395 15645 15765
* 304 15397
* 3844 15400
= 15768 3845
= 15400 1
* 304 304
* 3844 3844
= 15772 1
+ 304 15584
spec 14118 15584 14695
* 1 304
+ 14258 15776
* 51 3844
* 5 3844
+ 15778 15779
= 15780 1
+ 304 15776
+ 3844 15779
= 15783 14117
= 15779 1
+ 52 15380
+ 12209 412
+ 1 412
= 15787 15788
refl 15786
law 15790
subst 15789 52 1 12270 15791
spec 12277 1 12278
subst 15785 15786 15584 15792 15793
refl 15782
law 15795
subst 15784 15776 15584 15794 15796
+ 1 15779
= 15780 15798
= 15778 1
+ 14238 233
= 15801 1
+ 51 55
+ 51 233
= 15804 304
refl 15803
law 15806
subst 15805 55 1 2792 15807
+ 1 233
= 15801 15809
refl 14259
law 15811
subst 15810 14238 51 14253 15812
subst 15802 15803 304 15808 15813
spec 14260 1 14261
subst 15800 14259 304 15814 15815
refl 15777
law 15817
subst 15799 14258 304 15816 15818
subst 15781 15782 15774 15797 15819
spec 3847 304 15763
subst 15773 15777 15774 15820 15821
subst 15773 15774 15586 15775 15822
* 304 193
* 3844 6
= 15825 3845
refl 15824
law 15827
subst 15826 193 304 2900 15828
* 1 6
= 15400 15830
refl 15397
law 15832
subst 15831 193 304 2900 15833
subst 15770 15824 15771 15829 15834
subst 15770 15771 15586 15823 15835
refl 15767
law 15837
subst 15769 15397 15586 15836 15838
* 1 15400
= 15401 15840
refl 15398
law 15842
subst 15841 193 304 2900 15843
subst 15583 15767 15587 15839 15844
subst 15583 15587 15395 15766 15845
refl 15399
law 15847
subst 15582 15398 15395 15846 15848
subst 15404 15564 15405 15581 15849
subst 15404 15405 15396 15563 15850
subst 15403 15399 15396 15851 15848
+ 51 304
+ 51 15584
* 15853 15854
+ 51 3844
+ 51 15588
* 15856 15857
= 15858 1
+ 1 15593
+ 51 15860
+ 15854 15861
+ 5 15595
+ 51 15863
+ 15857 15864
= 15865 1
+ 15584 15861
+ 51 15867
+ 15588 15864
+ 51 15869
= 15870 304
= 15869 1
+ 15380 15861
+ 1 15873
+ 412 15864
+ 5 15875
= 15876 8
= 15875 1
+ 15380 15860
+ 51 15879
+ 412 15863
+ 51 15881
= 15882 304
= 15881 1
spec 15617 15593 15618
subst 15884 15611 15393 15622 15885
refl 15880
law 15887
subst 15883 15879 15393 15886 15888
spec 15453 15860 15460
subst 15878 15880 15421 15889 15890
refl 15874
law 15892
subst 15877 15873 15421 15891 15893
spec 15624 15861 15625
subst 15872 15874 15422 15894 15895
subst 15872 15422 15395 15423 15896
refl 15868
law 15898
subst 15871 15867 15395 15897 15899
+ 15857 1
+ 51 15623
= 15901 15902
spec 14119 15584 14120
spec 15903 15861 15904
subst 15866 15868 15396 15900 15905
* 51 15854
* 304 15854
+ 15907 15908
* 51 15857
* 3844 15857
+ 15910 15911
= 15912 1
+ 15854 15908
+ 15857 15911
= 15915 15901
= 15911 1
+ 1 15389
+ 15854 15918
+ 5 15406
+ 15857 15920
= 15921 1
+ 15584 15918
+ 51 15923
+ 15588 15920
+ 51 15925
= 15926 304
= 15925 1
+ 15380 15918
+ 1 15929
+ 412 15920
+ 5 15931
= 15932 8
spec 15617 15389 15618
refl 15930
law 15935
subst 15933 15929 15593 15934 15936
spec 15624 15918 15625
subst 15928 15930 15860 15937 15938
refl 15924
law 15940
subst 15927 15923 15860 15939 15941
spec 15903 15918 15904
subst 15922 15924 15861 15942 15943
* 1 15854
+ 15907 15945
* 5 15857
+ 15910 15947
= 15948 1
+ 15854 15945
+ 15857 15947
= 15951 15901
= 15947 1
+ 52 15666
+ 12209 15668
= 15955 1
+ 1 15666
+ 5 15668
= 15958 8
refl 15957
law 15960
subst 15959 15666 15389 15675 15961
+ 1 15668
= 15955 15963
refl 15954
law 15965
subst 15964 52 1 12270 15966
subst 15956 15957 15918 15962 15967
spec 12277 15584 12278
subst 15953 15954 15918 15968 15969
refl 15950
law 15971
subst 15952 15945 15918 15970 15972
+ 1 15947
= 15948 15974
= 15910 1
+ 14238 15707
+ 14238 15709
= 15978 1
+ 51 15707
+ 51 15709
= 15981 304
refl 15980
law 15983
subst 15982 15707 15584 15736 15984
= 15978 15740
refl 15977
law 15987
subst 15986 14238 51 14253 15988
subst 15979 15980 15854 15985 15989
spec 14260 15584 14261
subst 15976 15977 15854 15990 15991
refl 15946
law 15993
subst 15975 15907 15854 15992 15994
subst 15949 15950 15919 15973 15995
spec 3847 15854 15763
subst 15917 15946 15919 15996 15997
subst 15917 15919 15861 15944 15998
refl 15914
law 16000
subst 15916 15908 15861 15999 16001
+ 1 15911
= 15912 16003
refl 15909
law 16005
subst 16004 15907 15854 15992 16006
subst 15913 15914 15862 16002 16007
* 15856 1
+ 55 3845
= 16009 16010
spec 3848 304 3849
spec 16011 15854 16012
subst 15859 15909 15862 16008 16013
subst 15859 15862 15396 15906 16014
* 193 1
s 16016
* 15853 16017
* 15856 15386
= 16019 16009
= 15386 1
+ 15584 51
+ 15588 51
= 16023 1
+ 51 15380
+ 1 16025
spec 13617 15380 13619
+ 15380 51
+ 1 16028
+ 412 51
+ 5 16030
= 16031 8
= 15451 15788
spec 15 15380 1741
spec 16033 51 16034
refl 16029
law 16036
subst 16032 16028 16025 16035 16037
spec 15624 51 15625
subst 16024 16029 16026 16038 16039
subst 16024 16026 15854 16027 16040
s 15584
= 1 16023
+ 15584 0
s 16044
+ 15588 0
s 16046
= 16047 193
add0 15584
law 16049
refl 16045
law 16051
subst 16048 16044 15584 16050 16052
addS 15584 0
law 16054
subst 16024 16045 16042 16053 16055
refl 16022
law 16057
subst 16043 16022 16042 16056 16058
= 15386 193
= 15385 1
* 304 1
* 3844 5
= 16063 1
+ 55 15380
+ 233 412
= 16066 15788
refl 16065
law 16068
subst 16067 55 1 2792 16069
spec 3847 1 15763
subst 16064 16065 15584 16070 16071
= 15385 64
refl 16016
law 16074
subst 16073 193 304 2900 16075
subst 16061 16062 15584 16072 16076
refl 16017
law 16078
subst 16060 16016 15584 16077 16079
subst 16021 16042 16022 16059 16080
subst 16021 16022 15854 16041 16081
refl 16018
law 16083
subst 16020 16017 15854 16082 16084
* 1 15386
= 15387 16086
s 193
= 9071 1
+ 304 51
+ 3844 51
= 16091 1
+ 51 2871
+ 51 2874
= 16094 304
refl 16093
law 16096
subst 16095 2871 304 2873 16097
spec 14118 51 14695
subst 16092 16093 15853 16098 16099
s 304
= 1 16091
+ 304 0
s 16103
+ 3844 0
s 16105
= 16106 193
add0 304
law 16108
refl 16104
law 16110
subst 16107 16103 304 16109 16111
addS 304 0
law 16113
subst 16092 16104 16101 16112 16114
refl 16090
law 16116
subst 16102 16090 16101 16115 16117
= 9071 193
refl 16088
law 16120
subst 16119 193 304 2900 16121
subst 16089 16101 16090 16118 16122
subst 16089 16090 15853 16100 16123
* 16088 16017
refl 16125
law 16126
subst 16087 16088 15853 16124 16127
subst 15388 16018 15855 16085 16128
subst 15388 15855 15396 16015 16129
subst 15388 15396 15399 15852 16130
subst 15383 193 5 15384 16131
mp 15376 15377 16132
intro 16133
mp 15373 1741 16134
intro 16135
gen 16136
mp 196 15366 16137
intro 16138
dne 16139
intro 16140
gen 16141
mp 420 15364 16142
intro 16143
spec 198 1 1741
imp 317 2989
spec 189 0 1741
spec 16146 1 16147
mp 317 16148 1741
mp 2988 16149 2999
intro 16150
mp 192 16145 16151
intro 16152
gen 16153
mp 411 16144 16154
intro 16155
imp 398 89
all 16157
= 10798 17
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 688 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
* 193 5
spec 388 16169 1741
spec 16168 17 16170
imp 696 89
all 16172
imp 16173 89
spec 16172 1 1741
imp 10805 696
* 453 1
+ 16177 5
= 16178 584
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 8565 16183
imp 16184 89
imp 16185 8574
all 16186
= 391 591
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 257 16192
imp 16193 89
= 591 259
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 257 16199
imp 16200 89
imp 16194 16201
all 16202
all 16203
spec 402 112 1741
spec 16204 17 16205
spec 16187 5 16206
spec 16176 1 16207
mp 398 16208 1741
mp 266 16175 16209
intro 16210
mp 16174 1741 16211
intro 16212
gen 16213
mp 16158 16171 16214
intro 16215
dne 16216
gen 16217
gen 16218
gen 16219
mp 409 16156 16220
intro 16221
mp 397 1741 10944
intro 16223
dne 16224
mp 257 1741 16225
mp 395 1741 1741
intro 16227
intro 16228
mp 397 1741 16229
intro 16230
dne 16231
spec 536 1 1741
= 1 10957
subst 16234 391 127 1741 10965
subst 3369 391 259 10966 16235
mp 260 16233 16236
intro 16237
mp 538 1741 16238
intro 16239
gen 16240
mp 394 16232 16241
intro 16242
dne 16243
mp 263 16226 16244
intro 16245
intro 16246
gen 16247
gen 16248
gen 16249
gen 16250
mp 403 16222 16251
intro 16252
= 377 168
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 375 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 387 16263
all 16264
+ 15367 5
= 16266 0
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 2637 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
ind 387
+ 58 0
= 16278 0
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 308 16283
imp 16284 89
spec 16274 0 1741
mp 308 1741 14639
* 193 0
+ 16288 0
= 16289 0
spec 16280 0 1741
* 6 0
+ 16292 0
= 16293 1
mul0 193
law 16295
add0 16288
law 16297
subst 16294 16288 0 16296 16298
mp 16290 16291 16299
intro 16300
mp 16282 16287 16301
intro 16302
mp 16285 16286 16303
intro 16304
mp 16276 16277 16305
+ 643 5
= 16307 371
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
imp 4857 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
mp 381 1741 1741
intro 16318
intro 16319
mp 383 1741 16320
intro 16321
dne 16322
+ 11002 5
= 16324 633
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 13838 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
= 6 371
imp 16335 89
= 8779 633
imp 16337 89
all 16338
imp 16339 89
+ 643 168
= 16341 371
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 16340 16346
imp 16347 89
spec 16332 6 1741
imp 14672 89
= 8784 5
imp 16351 89
all 16352
imp 16353 89
imp 16350 16354
imp 2667 16355
spec 210 6 1741
spec 16356 371 16357
mp 10127 16358 1741
mp 16336 16359 1741
mp 16340 1741 16360
+ 376 6
= 16362 168
spec 16343 1 1741
+ 640 168
= 16365 1
s 377
s 10987
= 16368 193
refl 16367
law 16370
subst 16369 377 17 1741 16371
addS 376 5
law 16373
subst 16366 16367 168 16372 16374
mp 16363 16364 16375
intro 16376
mp 16345 16361 16377
intro 16378
mp 16348 16349 16379
intro 16380
mp 16334 1741 16381
intro 16382
+ 643 0
= 16384 371
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 11732 16389
imp 16390 89
spec 16332 0 1741
spec 308 112 1741
mp 11732 1741 16393
* 371 193
+ 16395 0
= 16396 168
spec 16386 193 1741
+ 11427 0
= 16399 1
+ 376 371
= 11269 1
+ 64 1
+ 64 168
= 16403 16404
= 1 633
= 1 168
refl 6
law 16408
subst 16407 6 371 1741 16409
refl 371
law 16411
subst 16406 371 6 16410 16412
+ 58 6
refl 16414
law 16415
subst 16405 6 371 16413 16416
subst 16402 16362 168 16375 16417
mulS 371 1
law 16419
add0 16395
law 16421
subst 16400 16395 16401 16420 16422
subst 16400 16401 168 16418 16423
mp 16397 16398 16424
intro 16425
mp 16388 16394 16426
intro 16427
mp 16391 16392 16428
intro 16429
mp 16334 1741 16430
intro 16431
mp 16336 16383 16432
intro 16433
dne 16434
mp 16334 1741 16435
intro 16436
gen 16437
mp 380 16323 16438
intro 16439
dne 16440
intro 16441
mp 383 1741 11160
intro 16443
dne 16444
mp 375 16442 16445
mp 16317 1741 16446
intro 16447
gen 16448
mp 386 1741 16449
intro 16450
dne 16451
intro 16452
gen 16453
mp 16265 16306 16454
gen 16455
mp 389 16253 16456
intro 16457
= 8 371
imp 16459 89
all 16460
imp 16461 89
imp 16462 356
imp 317 16463
all 16464
imp 16465 360
imp 16466 89
imp 16467 89
imp 317 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 368 16473
all 16474
imp 1335 356
imp 317 16476
all 16477
imp 16478 200
imp 16479 89
imp 16480 89
imp 317 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
ind 368
= 59 168
imp 16488 89
all 16489
imp 16490 89
imp 1335 16491
imp 317 16492
all 16493
imp 102 89
imp 16494 16495
imp 16496 89
imp 16497 89
imp 308 16498
imp 16499 89
spec 16484 193 1741
= 304 0
imp 16502 89
all 16503
imp 16504 89
spec 181 0 1741
imp 108 317
imp 313 16507
all 16508
spec 125 51 1741
spec 16509 1 16510
spec 16508 0 16511
mp 317 16512 1741
mp 1335 16513 1741
mp 16505 16506 16514
intro 16515
dne 16516
intro 16517
intro 16518
gen 16519
mp 16494 1741 16520
mp 102 16521 10780
intro 16522
mp 16497 16287 16523
intro 16524
mp 16500 16501 16525
intro 16526
mp 16486 16487 16527
= 8 633
imp 16529 89
all 16530
imp 16531 89
imp 16532 356
imp 317 16533
all 16534
imp 707 89
imp 16535 16536
imp 16537 89
imp 16538 89
imp 317 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
* 5 168
= 304 16545
imp 16546 89
all 16547
imp 16548 89
* 17 371
= 59 16550
imp 16551 89
all 16552
imp 16553 89
imp 16462 16554
imp 317 16555
all 16556
= 113 16545
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
imp 16557 16562
imp 16563 89
imp 16564 89
imp 16549 16565
imp 16566 89
spec 16542 15830 1741
= 304 168
imp 16569 89
all 16570
imp 16571 89
spec 324 1 1741
spec 323 6 16573
mp 317 16574 1741
spec 308 5 1741
mp 16572 16575 16576
mp 16549 1741 16577
imp 16407 89
= 70 112
imp 16580 89
all 16581
imp 16582 89
= 70 148
imp 16584 89
all 16585
imp 16586 89
imp 16583 16587
spec 337 1 1741
spec 336 5 16589
spec 16588 168 16590
imp 436 488
imp 317 16592
spec 16593 1 1741
mp 317 16594 1741
spec 339 17 5678
spec 209 168 11518
mp 16462 16597 1741
mp 16579 16598 1741
mp 375 16596 16599
mp 352 16595 16600
mp 356 16591 16601
mp 16554 1741 16602
intro 16603
= 64 16545
spec 16552 5 1741
= 1381 16550
subst 2996 1 168 1741 2998
* 1 371
= 376 16609
spec 66 168 1741
spec 16610 5 16611
subst 16607 168 1 16608 16612
mp 16605 16606 16613
intro 16614
mp 16554 1741 16615
intro 16616
mp 16579 16604 16617
intro 16618
dne 16619
intro 16620
intro 16621
gen 16622
mp 16557 1741 16623
= 8 16545
imp 16625 89
all 16626
imp 16627 89
spec 9916 1 9917
spec 11677 15830 16629
mp 121 16630 1741
spec 347 1 1741
spec 346 6 16632
mp 16572 16633 16576
mp 16628 16631 16634
mp 16561 16624 16635
intro 16636
mp 16564 16578 16637
intro 16638
mp 16567 16568 16639
intro 16640
intro 16641
mp 121 1741 1741
intro 16643
intro 16644
mp 361 1741 16645
intro 16646
dne 16647
mp 121 16642 16648
intro 16649
mp 359 1741 1741
intro 16651
intro 16652
mp 361 1741 16653
intro 16654
dne 16655
mp 359 16650 16656
intro 16657
mp 362 1741 1741
intro 16659
intro 16660
mp 364 1741 16661
intro 16662
dne 16663
mp 362 16658 16664
intro 16665
mp 364 1741 10084
intro 16667
dne 16668
mp 317 16666 16669
intro 16670
mp 365 16671 1741
mp 16544 1741 16672
intro 16673
gen 16674
mp 367 1741 16675
intro 16676
dne 16677
intro 16678
gen 16679
mp 16475 16528 16680
gen 16681
mp 370 16458 16682
intro 16683
+ 12212 1
= 16685 69
imp 16686 89
all 16687
imp 16688 89
= 25 12212
imp 16690 89
all 16691
imp 16692 89
= 113 13006
imp 16694 89
all 16695
imp 16696 89
+ 13006 1
= 16698 5
imp 16699 89
all 16700
imp 16701 89
imp 16702 121
imp 16697 16703
spec 11678 12209 11679
spec 16704 59 16705
= 5 12209
spec 11525 12209 11526
= 1 12212
refl 12209
law 16710
subst 16709 12209 5 6921 16711
mp 16707 16708 16712
mp 16693 16706 16713
= 16698 148
imp 16715 89
all 16716
imp 16717 89
imp 317 16718
imp 13773 16719
= 147 2904
imp 16721 89
all 16722
imp 16723 89
imp 108 16724
imp 11724 16725
all 16726
= 1346 112
imp 16728 89
all 16729
imp 16730 89
= 2919 148
imp 16732 89
all 16733
imp 16734 89
imp 108 16735
imp 16731 16736
all 16737
all 16738
spec 157 5 1741
spec 16739 5 16740
spec 16727 51 16741
spec 16720 1 16742
mp 10119 16743 10121
mp 317 16744 1741
mp 16689 16714 16745
intro 16746
gen 16747
gen 16748
mp 348 16684 16749
intro 16750
+ 7183 1
= 16752 2874
imp 16753 89
all 16754
imp 16755 89
= 7234 18
imp 16757 89
all 16758
imp 16759 89
imp 16760 1314
all 16761
spec 166 5 1741
spec 16762 1 16763
spec 164 51 16764
= 169 2874
imp 16766 89
all 16767
imp 16768 89
= 16752 168
imp 16770 89
all 16771
imp 16772 89
+ 3855 1
= 16774 371
imp 16775 89
all 16776
imp 16777 89
= 16774 5
imp 16779 89
all 16780
imp 16781 89
imp 2667 16782
imp 16778 16783
+ 3860 1
= 16785 17
imp 16786 89
all 16787
imp 16788 89
= 16785 5
imp 16790 89
all 16791
imp 16792 89
imp 108 16793
imp 16789 16794
all 16795
spec 125 2874 1741
spec 16796 6 16797
spec 16784 2871 16798
= 2874 6
imp 14675 16782
spec 110 2874 1741
spec 16801 6 16802
subst 16407 6 3844 14688 16409
subst 14675 3844 6 16804 14673
mp 16800 16803 16805
mp 16773 16799 16806
= 7 2874
imp 16808 89
all 16809
imp 16810 89
= 737 168
imp 16812 89
all 16813
imp 16814 89
imp 186 2667
imp 16815 16816
spec 7982 193 7983
spec 16817 2871 16818
mp 173 16819 1741
= 193 2871
spec 2866 2871 2867
subst 2875 2871 304 2873 2891
subst 2865 304 2871 16823 2900
mp 16821 16822 16824
mp 16811 16820 16825
mp 16769 16807 16826
mp 16756 16765 16827
intro 16828
gen 16829
gen 16830
mp 341 16751 16831
intro 16832
= 1430 421
imp 16834 89
all 16835
imp 16836 89
* 112 64
= 16838 69
spec 16835 64 1741
* 127 3307
= 16841 1
* 326 5
* 2904 17
= 16844 1381
refl 16843
law 16846
subst 16845 326 17 1741 16847
= 1 16844
spec 7106 5 7107
subst 16849 16843 16838 16850 16847
subst 16842 16843 69 16848 16851
mp 16839 16840 16852
intro 16853
mp 16837 1741 16854
intro 16855
gen 16856
mp 329 1741 16857
intro 16858
dne 16859
intro 16860
gen 16861
gen 16862
gen 16863
mp 338 16833 16864
intro 16865
+ 14238 1
= 16867 69
imp 16868 89
all 16869
imp 16870 89
= 304 14238
imp 16872 89
all 16873
imp 16874 89
= 16867 5
imp 16876 89
all 16877
imp 16878 89
imp 16879 317
imp 16875 16880
spec 16509 14238 16510
spec 16881 59 16882
= 51 14238
imp 5664 317
spec 110 51 1741
spec 16885 14238 16886
= 1 14238
refl 14238
law 16889
subst 16888 14238 51 14253 16890
mp 16884 16887 16891
mp 16875 16883 16892
= 16867 148
imp 16894 89
all 16895
imp 16896 89
imp 317 16897
imp 565 16898
= 11743 2904
imp 16900 89
all 16901
imp 16902 89
imp 108 16903
imp 432 16904
all 16905
spec 11758 5 11759
spec 16906 51 16907
spec 16899 1 16908
mp 313 16909 1741
mp 317 16910 1741
mp 16871 16893 16911
intro 16912
intro 16913
gen 16914
gen 16915
mp 325 16866 16916
intro 16917
imp 97 308
spec 175 0 1741
spec 16919 1 16920
mp 97 16921 2675
gen 16922
mp 309 16918 16923
intro 16924
= 51 240
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 238 16930
imp 16931 89
= 51 259
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
imp 257 16937
imp 16938 89
s 6323
+ 16940 1
= 16941 273
imp 16942 89
all 16943
imp 16944 89
+ 278 6323
= 51 16946
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 16945 16951
imp 16952 89
imp 16939 16953
imp 251 16954
all 16955
all 16956
imp 16932 89
imp 16957 16958
imp 16959 89
imp 16960 89
imp 16932 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
spec 300 51 1741
s 14238
= 232 16968
imp 16969 89
all 16970
imp 16971 89
* 1 16968
+ 16973 51
= 51 16974
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
imp 16972 16979
imp 16980 89
* 168 51
s 16982
= 7 16983
imp 16984 89
all 16985
imp 16986 89
* 1 16983
+ 16988 5
= 51 16989
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 16987 16994
imp 16995 89
+ 3689 1
* 271 51
s 16998
= 16997 16999
imp 17000 89
all 17001
imp 17002 89
* 1 16999
+ 17004 3668
= 51 17005
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 17003 17010
imp 17011 89
imp 16996 17012
imp 251 17013
all 17014
all 17015
imp 16981 89
imp 17016 17017
imp 17018 89
imp 17019 89
imp 16981 17020
imp 17021 89
spec 16964 51 1741
+ 231 0
= 17024 16968
spec 16970 0 1741
= 17024 1
+ 51 51
= 1 16968
= 16968 1
= 1 17028
= 17028 1
+ 51 0
s 17033
= 17034 193
add0 51
law 17036
refl 17034
law 17038
subst 17035 17033 51 17037 17039
addS 51 0
law 17041
subst 17032 17034 231 17040 17042
refl 17028
law 17044
subst 17031 17028 231 17043 17045
= 16968 193
refl 16968
law 17048
subst 17047 14238 51 14253 17049
subst 17030 231 17028 17046 17050
subst 17029 16968 17028 17051 17049
+ 17028 0
add0 17028
law 17054
= 17024 2877
refl 17024
law 17057
subst 17056 231 17028 17046 17058
subst 17027 17053 17028 17055 17059
subst 17027 17028 16968 17052 17060
mp 17025 17026 17061
intro 17062
mp 16972 1741 17063
* 0 16968
+ 17065 51
= 51 17066
spec 16976 0 1741
= 1 17066
= 17066 1
+ 0 51
spec 3 51 1741
= 17066 2871
= 17065 1
* 0 17028
spec 49 17028 1741
= 17065 48
refl 17065
law 17078
subst 17077 16968 17028 17051 17079
subst 17074 17075 0 17076 17080
refl 17066
law 17082
subst 17073 17065 0 17081 17083
subst 17070 17071 51 17072 17084
subst 17069 17066 51 17085 17083
mp 17067 17068 17086
intro 17087
mp 16978 17064 17088
intro 17089
mp 16981 1741 17090
mp 17016 1741 10183
mp 16981 17092 17090
intro 17093
mp 17019 17091 17094
intro 17095
mp 17022 17023 17096
intro 17097
mp 16966 16967 17098
intro 17099
gen 17100
mp 303 16925 17101
intro 17102
imp 117 89
= 221 220
= 220 6292
= 17 112
imp 17106 17107
imp 14644 17108
= 6292 221
= 112 5
imp 17110 17111
imp 1314 17112
all 17113
spec 226 5 1741
spec 17114 17 17115
spec 17109 1 17116
imp 16536 436
spec 206 17 1741
spec 17118 5 17119
mp 17104 17120 1741
mp 447 17117 17121
* 112 6
= 1 17123
refl 220
law 17125
subst 17124 220 221 1741 17126
mp 17105 17122 17127
subst 5159 5 17 17128 5166
mp 37 1741 17129
intro 17130
= 6292 220
imp 17132 7659
imp 132 17133
* 127 193
= 17135 221
= 127 5
imp 17136 17137
imp 4754 17138
all 17139
spec 226 17 1741
spec 17140 5 17141
spec 17134 1 17142
mp 117 17143 1741
mp 222 17144 1741
mp 37 1741 17145
intro 17146
mp 17104 17131 17147
intro 17148
dne 17149
intro 17150
gen 17151
gen 17152
gen 17153
mp 230 17103 17154
intro 17155
= 15830 0
= 127 128
= 1 3865
refl 3863
law 17160
subst 17159 3863 112 3869 17161
subst 17158 0 1 2999 17162
subst 7660 113 17 1741 17163
intro 17164
= 16403 0
= 12843 0
imp 17167 191
spec 218 64 1741
spec 17168 1 17169
+ 3307 5
= 17171 1
= 1 16545
mulS 1 5
law 17174
refl 15830
law 17176
subst 17173 15830 16403 17175 17177
subst 17172 15830 0 1741 17178
mp 17166 17170 17179
mp 191 17165 17180
intro 17181
+ 17123 15830
+ 17123 0
= 17183 17184
+ 1 16545
= 17186 2877
= 16545 0
imp 17187 17188
+ 1 16550
= 17190 13
= 16550 5
imp 17191 17192
all 17193
spec 46 15830 1741
spec 17194 0 17195
spec 17189 17123 17196
* 127 168
+ 17198 16545
= 17199 1
* 113 6
* 7233 168
= 17202 1
* 17 6
* 112 168
= 17205 1
+ 17198 0
= 1 17207
add0 17123
law 17209
refl 17184
law 17211
subst 17208 17184 17123 17210 17212
= 1 17198
refl 17123
law 17215
subst 17214 17123 17204 1741 17216
subst 17206 17123 17184 17213 17217
* 1 168
= 17202 17219
refl 17201
law 17221
subst 17220 113 17 1741 17222
subst 17203 17204 17184 17218 17223
+ 3668 112
+ 64 17225
+ 1 17226
= 1 17202
* 7184 3844
+ 5 127
* 17230 7156
= 17231 1
+ 1 64
+ 17233 17225
+ 14918 1
+ 5 12843
= 17235 17236
spec 22 64 12158
spec 17237 17225 17238
* 1 3844
* 112 3844
+ 17240 17241
* 5 7156
* 127 7156
+ 17243 17244
= 17245 1
+ 17233 17241
+ 14918 17244
= 17248 17235
= 17244 1
+ 112 3668
spec 3857 3668 3858
+ 13006 148
* 127 51
+ 17254 146
= 17255 1
+ 112 148
+ 127 146
= 17258 128
refl 17257
law 17260
subst 17259 148 3668 3683 17261
= 17255 3834
spec 53 112 1741
refl 17253
law 17265
subst 17263 13006 112 17264 17266
subst 17256 17257 17251 17262 17267
* 127 304
+ 17254 1430
= 17269 17270
spec 14985 51 14986
spec 17271 5 17272
subst 17250 17253 17251 17268 17273
subst 17250 17251 17225 17252 17274
refl 17247
law 17276
subst 17249 17241 17225 17275 17277
+ 1 17244
= 17245 17279
= 17243 1
+ 52 64
+ 12209 3307
+ 1 3307
= 17283 17284
refl 17282
law 17286
subst 17285 52 1 12270 17287
spec 12277 5 12278
subst 17281 17282 17233 17288 17289
refl 17242
law 17291
subst 17280 17240 17233 17290 17292
subst 17246 17247 17234 17278 17293
* 17230 1
+ 59 1430
= 17295 17296
spec 79 112 12288
spec 17297 3844 17298
subst 17232 17242 17234 17294 17299
subst 17232 17234 17227 17239 17300
* 7184 6
* 17230 168
= 17303 17295
refl 17302
law 17305
subst 17304 6 3844 14688 17306
spec 3857 1 3858
subst 17220 113 7184 17308 17222
subst 17203 17302 17229 17307 17309
subst 17203 17229 17227 17301 17310
subst 17228 17201 17227 17311 17222
+ 17225 17233
+ 3673 127
+ 17314 14918
= 17315 1
+ 64 112
+ 1 17317
+ 3668 17318
+ 3307 127
+ 5 17320
+ 3673 17321
= 17322 1
+ 3668 17317
+ 1 17324
+ 3673 17320
+ 5 17326
= 17327 8
+ 3673 12843
+ 3307 3674
= 17329 17330
spec 15091 64 15092
spec 17331 112 17332
refl 17325
law 17334
subst 17328 17324 17226 17333 17335
spec 15091 1 15092
spec 14106 17317 17337
subst 17323 17325 17227 17336 17338
+ 112 17233
+ 3668 17340
+ 127 14918
+ 3673 17342
= 17343 3674
= 17342 1
+ 112 64
+ 1 17346
+ 127 3307
+ 5 17348
= 17349 8
spec 3857 64 3858
refl 17347
law 17352
subst 17350 17346 17317 17351 17353
spec 7217 64 12613
subst 17345 17347 17318 17354 17355
refl 17341
law 17357
subst 17344 17340 17318 17356 17358
+ 17314 1
+ 3673 128
= 17360 17361
+ 869 5
+ 17363 1
= 17364 15087
all 17365
spec 23 3668 1741
spec 17366 112 17367
spec 17362 17233 17368
subst 17316 17341 17319 17359 17369
subst 17316 17319 17227 17339 17370
+ 17225 15830
+ 17314 16545
= 17373 17360
= 16545 1
= 16545 59
subst 17376 6 3844 14688 17177
subst 17375 17240 17233 17290 17377
refl 17372
law 17379
subst 17374 15830 17233 17378 17380
= 17199 17186
= 17198 1
= 17198 1430
subst 17384 6 3844 14688 17216
subst 17383 17241 17225 17275 17385
refl 17183
law 17387
subst 17382 17123 17225 17386 17388
subst 17200 17372 17313 17381 17389
subst 17200 17313 17227 17371 17390
subst 17200 17227 17201 17312 17391
subst 17200 17201 17184 17224 17392
mp 17185 17197 17393
mp 17157 17182 17394
mp 7659 1741 17395
intro 17396
gen 17397
mp 116 1741 17398
intro 17399
dne 17400
intro 17401
intro 17402
gen 17403
gen 17404
gen 17405
mp 227 17156 17406
intro 17407
+ 5 193
= 17409 0
= 193 0
imp 17410 17411
imp 217 17412
all 17413
= 2877 0
imp 17415 2689
ind 217
mp 17416 17417 2769
= 9 0
nz 8
law 17420
s 18
= 17422 1
+ 17 6
= 1 17424
addS 5 1
law 17426
refl 17409
law 17428
subst 17425 17409 9 17427 17429
subst 17423 17409 0 1741 17430
mp 17419 17421 17431
intro 17432
dne 17433
intro 17434
intro 17435
gen 17436
mp 17414 17418 17437
gen 17438
mp 219 17408 17439
intro 17440
spec 7982 1 7983
spec 2669 5 17442
spec 9058 1 9059
mp 108 17444 1741
mp 187 17445 1741
mp 186 17443 17446
mp 204 17447 1741
mp 10164 10165 17448
intro 17449
dne 17450
intro 17451
intro 17452
gen 17453
gen 17454
mp 215 17441 17455
intro 17456
mp 192 16145 1741
spec 1667 1 1741
+ 633 5
= 17460 1
= 1 133
refl 135
law 17463
subst 17462 135 17 1741 17464
subst 2403 17 135 17465 2597
= 17460 128
+ 51 7184
+ 112 193
+ 127 6
= 1 17470
= 17470 1
+ 127 3844
= 17473 1
+ 51 7233
= 17475 304
refl 7213
law 17477
subst 17476 113 7184 17308 17478
+ 127 304
+ 51 128
= 17480 17481
spec 12605 51 12606
spec 17482 1 17483
subst 17474 7213 17468 17479 17484
= 17470 128
refl 17469
law 17487
subst 17486 193 304 2900 17488
subst 17472 7212 17468 17485 17489
subst 17471 17469 17468 17490 17488
+ 3820 1
+ 3822 5
= 17493 1
+ 3822 1
= 17495 17481
spec 14119 112 14120
spec 17496 1 17497
subst 17494 7213 17468 17479 17498
= 17460 13
refl 737
law 17501
subst 17500 371 3820 3879 17502
subst 17461 17492 17468 17499 17503
subst 17461 17468 17469 17491 17504
subst 17467 193 5 15384 17505
subst 17461 135 17 17466 17506
mp 2660 17459 17507
intro 17508
mp 1669 1741 17509
intro 17510
gen 17511
mp 196 17458 17512
intro 17513
dne 17514
mp 2663 1741 17515
intro 17516
= 112 113
subst 17518 0 1 2999 6959
subst 2447 25 5 1741 17519
mp 37 1741 17520
intro 17521
dne 17522
mp 2663 1741 17523
intro 17524
mp 192 17517 17525
intro 17526
dne 17527
mp 2663 1741 17528
intro 17529
gen 17530
mp 107 1741 17531
intro 17532
dne 17533
intro 17534
intro 17535
gen 17536
gen 17537
mp 211 17457 17538
intro 17539
= 8 168
imp 17541 89
all 17542
imp 17543 89
imp 1329 17544
all 17545
imp 206 17546
all 17547
imp 97 89
imp 17549 1335
all 17550
ind 206
mp 97 1741 2675
intro 17553
dne 17554
intro 17555
gen 17556
mp 17551 17552 17557
= 25 371
imp 17559 89
all 17560
imp 17561 89
spec 175 1 1741
spec 174 17 17563
spec 17118 1 1741
= 634 6
imp 17566 89
all 17567
imp 17568 89
imp 707 17569
spec 175 17 1741
spec 17570 1 17571
mp 121 17572 1741
subst 4852 193 5 15384 17573
mp 2663 1741 17574
intro 17575
mp 360 17565 17576
mp 352 17564 17577
subst 16532 193 5 15384 17578
mp 17562 1741 17579
intro 17580
gen 17581
mp 196 17458 17582
intro 17583
dne 17584
mp 17544 1741 17585
intro 17586
spec 97 6 1741
subst 16462 0 1 2999 17588
mp 17544 1741 17589
intro 17590
mp 192 17587 17591
intro 17592
dne 17593
intro 17594
gen 17595
intro 17596
gen 17597
mp 17548 17558 17598
mp 207 17540 17599
intro 17600
imp 17411 89
= 6 193
imp 17603 89
all 17604
imp 17605 89
imp 17602 17606
imp 198 17607
all 17608
imp 2689 89
= 0 193
imp 17611 89
all 17612
imp 17613 89
imp 17610 17614
ind 198
mp 2689 1741 2768
intro 17617
dne 17618
intro 17619
mp 17615 17616 17620
= 193 193
spec 17604 1 1741
refl 193
law 17624
mp 17622 17623 17625
intro 17626
intro 17627
intro 17628
gen 17629
mp 17609 17621 17630
mp 199 17601 17631
intro 17632
mp 186 17443 1741
spec 110 1 1741
spec 109 5 17635
subst 5159 5 1 1741 5166
mp 2996 17636 17637
mp 204 17634 17638
mp 10164 10165 17639
intro 17640
intro 17641
gen 17642
gen 17643
mp 190 17633 17644
intro 17645
nz 1
law 17647
= 17409 2879
+ 1 6
= 17650 2877
= 6 0
imp 17651 17652
+ 1 168
= 17654 13
= 168 5
imp 17655 17656
all 17657
spec 46 193 1741
spec 17658 0 17659
spec 17653 5 17660
= 17424 1
= 1 6953
refl 2879
law 17664
subst 17663 2879 5 14678 17665
subst 14657 5 2879 17666 1741
+ 17 3844
= 17668 1
+ 17 304
= 17670 14666
spec 12449 51 12450
spec 17671 1 17672
subst 17669 13616 14654 14664 17673
= 17424 25
subst 17675 193 304 2900 17429
subst 17662 13615 14654 17674 17676
subst 17662 14654 7 14693 17677
subst 17662 7 2879 17667 17678
mp 17649 17661 17679
mp 17411 17648 17680
mp 89 1741 17681
intro 17682
gen 17683
mp 179 1741 17684
intro 17685
dne 17686
intro 17687
gen 17688
mp 182 17646 17689
intro 17690
spec 16813 1 1741
+ 371 5
= 17693 193
= 1 135
refl 25
law 17696
subst 17695 25 5 1741 17697
subst 5159 5 25 17698 5166
= 17693 1
+ 51 42
s 25
s 135
= 1 17703
= 17703 1
+ 42 51
+ 5 112
+ 17707 51
= 17708 1
+ 1 7156
spec 13617 17 13619
+ 1 7183
+ 5 3855
= 17713 8
refl 17712
law 17715
subst 17714 7183 7156 7187 17716
+ 17707 1
= 17718 12447
spec 22 17 12158
spec 17719 51 17720
subst 17709 17712 17710 17717 17721
subst 17709 17710 17701 17711 17722
s 42
= 1 17708
+ 42 0
s 17726
+ 17707 0
s 17728
= 17729 193
add0 42
law 17731
refl 17727
law 17733
subst 17730 17726 42 17732 17734
addS 42 0
law 17736
subst 17709 17727 17724 17735 17737
refl 17706
law 17739
subst 17725 17706 17724 17738 17740
= 17703 193
spec 7185 1 7186
refl 17702
law 17744
subst 17742 25 42 17743 17745
subst 17705 17724 17706 17741 17746
subst 17705 17706 17701 17723 17747
subst 17704 17702 17701 17748 17745
+ 3820 5
= 17750 1
+ 51 135
= 17752 304
refl 14666
law 17754
subst 17753 25 42 17743 17755
= 17492 7213
spec 14119 17 14120
spec 17757 1 17758
subst 17751 14666 17701 17756 17759
= 17693 13
refl 169
law 17762
subst 17761 168 7156 7201 17763
subst 17700 14665 17701 17760 17764
subst 17700 17701 17702 17749 17765
subst 17694 25 5 17699 17766
mp 170 17692 17767
intro 17768
mp 16815 1741 17769
intro 17770
gen 17771
mp 107 1741 17772
intro 17773
dne 17774
intro 17775
gen 17776
gen 17777
mp 176 17691 17778
intro 17779
spec 130 1 1741
+ 113 5
= 17782 18
= 7234 113
= 7233 112
imp 17784 17785
= 9608 8
= 9607 5
imp 17787 17788
all 17789
spec 40 113 1741
spec 17790 17 17791
spec 17786 5 17792
+ 7233 17
= 17794 1
+ 1 17707
+ 133 5
= 1 17797
= 17797 1
+ 7151 5
= 17800 1
+ 5 7184
spec 32 112 12465
+ 17 7233
= 17804 25
refl 12447
law 17806
subst 17805 113 7184 17308 17807
+ 7151 1
+ 17 128
= 17809 17810
spec 12116 112 12117
spec 17811 1 17812
subst 17801 12447 17802 17808 17813
subst 17801 17802 17796 17803 17814
= 17797 13
spec 3857 5 3858
refl 159
law 17818
subst 17816 135 17707 17817 17819
subst 17799 17718 17796 17815 17820
subst 17798 159 17796 17821 17819
+ 7184 5
+ 17230 17
= 17824 1
+ 1 135
+ 5 133
= 17827 8
refl 17826
law 17829
subst 17828 135 17707 17817 17830
+ 17230 1
= 17832 7216
spec 22 112 12158
spec 17833 5 17834
subst 17825 17826 17796 17831 17835
= 17794 42
refl 17782
law 17838
subst 17837 113 7184 17308 17839
subst 17795 17823 17796 17836 17840
subst 17795 17796 159 17822 17841
subst 17795 159 18 1741 17842
mp 17783 17793 17843
mp 114 17781 17844
intro 17845
mp 132 1741 17846
intro 17847
gen 17848
mp 162 1741 17849
intro 17850
dne 17851
intro 17852
gen 17853
gen 17854
gen 17855
mp 167 17780 17856
intro 17857
= 3761 146
imp 17859 89
all 17860
imp 17861 89
= 3773 1123
imp 17863 89
all 17864
imp 17865 89
+ 3668 1430
+ 1123 17867
= 17868 146
spec 17864 17867 1741
+ 3673 64
+ 3619 17871
= 17872 1043
= 1 12004
refl 547
law 17875
subst 17874 547 127 1741 17876
subst 4411 127 547 17877 4413
* 12004 5
+ 3673 17879
+ 3619 17880
* 12004 1
= 17881 17882
= 1 7233
refl 113
law 17885
subst 17884 113 17 1741 17886
subst 2403 17 113 17887 2597
= 17881 1
+ 3668 869
+ 6312 17890
+ 64 17891
* 547 113
* 12004 7233
= 1 17894
= 17894 1
+ 5 267
* 17897 7184
+ 17 584
* 17899 17230
= 17900 1
+ 64 3668
+ 6312 869
+ 17902 17903
+ 3307 3673
+ 922 8508
+ 17905 17906
= 17907 1
+ 3668 17903
+ 64 17909
+ 3673 17906
+ 3307 17911
= 17912 12843
+ 3673 12086
+ 922 3674
= 17914 17915
spec 15091 6312 15092
spec 17916 869 17917
refl 17910
law 17919
subst 17913 17909 17891 17918 17920
+ 17905 1
= 17922 17330
spec 12953 3668 12954
spec 17923 17903 17924
subst 17908 17910 17892 17921 17925
* 5 7184
* 267 7184
+ 17927 17928
* 17 17230
* 584 17230
+ 17930 17931
= 17932 1
+ 17902 17928
+ 17905 17931
= 17935 17922
= 17931 1
+ 1268 1123
+ 2951 3619
= 17939 1
+ 6312 1123
+ 922 3619
= 17942 12086
spec 12674 112 12675
refl 17941
law 17945
subst 17943 1123 869 17944 17946
+ 1 3619
= 17939 17948
refl 17938
law 17950
subst 17949 1268 6312 12676 17951
subst 17940 17941 17903 17947 17952
* 584 8
+ 2951 1849
= 17954 17955
* 591 8
+ 3336 1953
= 17957 17958
all 17959
spec 74 267 1741
spec 17960 1 17961
spec 17956 112 17962
subst 17937 17938 17903 17953 17963
refl 17934
law 17965
subst 17936 17928 17903 17964 17966
+ 1 17931
= 17932 17968
= 17930 1
+ 59 3668
+ 69 3673
= 17972 3675
refl 17971
law 17974
subst 17973 59 64 14164 17975
spec 12226 1 12227
spec 72 112 17977
subst 17970 17971 17902 17976 17978
refl 17929
law 17980
subst 17969 17927 17902 17979 17981
subst 17933 17934 17904 17967 17982
* 17899 1
+ 70 1849
= 17984 17985
* 135 1
+ 326 59
= 17987 17988
all 17989
spec 80 5 1741
spec 17990 267 17991
spec 17986 7184 17992
subst 17901 17929 17904 17983 17993
subst 17901 17904 17892 17926 17994
* 17897 113
* 17899 7233
= 17997 17984
refl 17996
law 17999
subst 17998 113 7184 17308 18000
* 1 7233
= 17894 18002
spec 12318 5 12319
refl 17893
law 18005
subst 18003 547 17897 18004 18006
subst 17896 17996 17898 18001 18007
subst 17896 17898 17892 17995 18008
subst 17895 17893 17892 18009 18006
+ 6312 3668
+ 64 18011
+ 869 18012
+ 922 3673
+ 3307 18014
+ 8508 18015
= 18016 1
+ 869 18011
+ 64 18018
+ 8508 18014
+ 3307 18020
= 18021 12843
= 18020 1
+ 869 3668
+ 6312 18024
+ 8508 3673
+ 922 18026
= 18027 12086
+ 8508 1
+ 1 8508
= 18029 18030
spec 15 869 1741
spec 18031 3668 18032
refl 18025
law 18034
subst 18028 18024 17890 18033 18035
+ 8508 12086
+ 922 18029
= 18037 18038
+ 8535 8
+ 8535 1
+ 5 18041
= 18040 18042
all 18043
spec 34 869 1741
spec 18044 6312 18045
spec 18039 3668 18046
subst 18023 18025 17891 18036 18047
refl 18019
law 18049
subst 18022 18018 17891 18048 18050
+ 8508 12843
+ 3307 18029
= 18052 18053
spec 18044 64 18045
spec 18054 18011 18055
subst 18017 18019 17892 18051 18056
* 547 1
+ 3668 18058
+ 869 18059
+ 8508 17880
= 18061 18029
= 17880 1
+ 64 6312
+ 3668 18064
+ 3307 922
+ 3673 18066
= 18067 1
+ 3668 6312
+ 64 18069
+ 3673 922
+ 3307 18071
= 18072 12843
spec 3676 6312 3677
refl 18070
law 18075
subst 18073 18069 18011 18074 18076
spec 17331 6312 17332
subst 18068 18070 18012 18077 18078
= 17880 3674
= 17879 1
* 17897 1
* 17899 5
= 18083 1
+ 59 1268
+ 69 2951
= 18086 1
+ 64 1268
+ 3307 2951
= 18089 12843
refl 18088
law 18091
subst 18090 1268 6312 12676 18092
= 18086 12680
refl 18085
law 18095
subst 18094 59 64 14164 18096
subst 18087 18088 18064 18093 18097
spec 17986 1 17992
subst 18084 18085 18064 18098 18099
= 17879 64
refl 18058
law 18102
subst 18101 547 17897 18004 18103
subst 18081 18082 18064 18100 18104
refl 18059
law 18106
subst 18080 18058 18064 18105 18107
subst 18063 18065 18012 18079 18108
refl 18060
law 18110
subst 18062 18059 18012 18109 18111
+ 1 17880
= 17881 18113
+ 1123 18059
refl 18115
law 18116
subst 18114 1123 869 17944 18117
subst 17889 18060 18013 18112 18118
subst 17889 18013 17892 18057 18119
subst 17889 17892 17893 18010 18120
subst 17883 113 17 17888 18121
subst 17873 547 127 17878 18122
mp 17869 17870 18123
intro 18124
mp 17866 1741 18125
intro 18126
gen 18127
mp 116 1741 18128
intro 18129
dne 18130
mp 17862 1741 18131
intro 18132
gen 18133
mp 131 1741 18134
intro 18135
dne 18136
intro 18137
intro 18138
gen 18139
gen 18140
gen 18141
gen 18142
mp 158 17858 18143
intro 18144
+ 7148 1
= 18146 133
imp 18147 89
all 18148
imp 18149 89
+ 1126 1
= 18151 7148
imp 18152 89
all 18153
imp 18154 89
+ 7148 8
= 18156 133
spec 18153 8 1741
+ 1126 18
= 18159 7184
+ 12004 1
= 18159 18161
= 18159 1
+ 5 7208
+ 1 18164
+ 547 113
+ 12004 7233
= 1 18167
= 18167 1
+ 17897 7184
+ 17899 17230
= 18171 1
+ 1 7208
+ 5 18173
spec 32 7208 12465
+ 267 7184
+ 5 18176
+ 584 17230
+ 17 18178
= 18179 25
= 18178 1
+ 1 7148
+ 5 1126
= 18183 8
spec 12318 112 12319
refl 18182
law 18186
subst 18184 7148 7208 18185 18187
+ 591 8
+ 5 1902
= 18189 18190
all 18191
spec 34 267 1741
spec 18192 1 18193
spec 7175 112 18194
subst 18181 18182 18173 18188 18195
refl 18177
law 18197
subst 18180 18176 18173 18196 18198
+ 17899 1
+ 17 1798
= 18200 18201
spec 12116 267 12117
spec 18202 7184 18203
subst 18172 18177 18174 18199 18204
subst 18172 18174 18165 18175 18205
+ 17897 113
+ 17899 7233
= 18208 18200
refl 18207
law 18210
subst 18209 113 7184 17308 18211
+ 1 7233
= 18167 18213
refl 18166
law 18215
subst 18214 547 17897 18004 18216
subst 18169 18207 18170 18212 18217
subst 18169 18170 18165 18206 18218
subst 18168 18166 18165 18219 18216
+ 7208 13
+ 127 584
+ 18222 12167
= 18223 1
+ 1 17897
+ 112 18225
+ 5 17899
+ 127 18227
= 18228 1
+ 112 17897
+ 1 18230
+ 127 17899
+ 5 18232
= 18233 8
+ 127 25
= 18235 17810
spec 12605 5 12606
spec 18236 267 18237
refl 18231
law 18239
subst 18234 18230 18164 18238 18240
spec 7217 17897 12613
subst 18229 18231 18165 18241 18242
+ 267 13
+ 112 18244
+ 584 12167
+ 127 18246
= 18247 128
= 18246 1
+ 1 547
+ 5 12004
= 18251 8
refl 18250
law 18253
subst 18252 547 17897 18004 18254
spec 7175 5 18194
subst 18249 18250 18225 18255 18256
refl 18245
law 18258
subst 18248 18244 18225 18257 18259
+ 18222 1
+ 127 1798
= 18261 18262
+ 547 1
= 18264 12602
all 18265
spec 23 112 1741
spec 18266 267 18267
spec 18263 13 18268
subst 18224 18245 18226 18260 18269
subst 18224 18226 18165 18243 18270
+ 7208 8
+ 18222 18
= 18273 18261
refl 18272
law 18275
subst 18274 8 13 12407 18276
+ 1 18
= 18159 18278
refl 18156
law 18280
subst 18279 7148 7208 18185 18281
subst 18163 18272 18221 18277 18282
subst 18163 18221 18165 18271 18283
subst 18163 18165 18166 18220 18284
subst 18162 113 17 17888 18285
subst 18160 547 127 17878 18286
mp 18157 18158 18287
intro 18288
mp 18155 1741 18289
intro 18290
gen 18291
mp 116 1741 18292
intro 18293
dne 18294
mp 18150 1741 18295
intro 18296
gen 18297
mp 131 1741 18298
intro 18299
dne 18300
intro 18301
intro 18302
gen 18303
gen 18304
gen 18305
gen 18306
mp 145 18145 18307
intro 18308
= 7215 17
spec 16729 8 1741
+ 267 18
= 18312 1
= 18312 13
= 1 9607
subst 18315 7233 112 1741 9737
subst 3371 112 7233 18316 3373
+ 1 17230
+ 9607 5
= 1 18319
= 18319 1
+ 9920 5
= 18322 1
+ 5 3856
spec 32 127 12465
+ 17 547
= 18326 25
spec 7164 1 7165
refl 7216
law 18329
subst 18327 128 3856 18328 18330
+ 9920 1
+ 17 1346
= 18332 18333
spec 12116 127 12117
spec 18334 1 18335
subst 18323 7216 18324 18331 18336
subst 18323 18324 18318 18325 18337
= 18319 13
spec 7164 5 7165
refl 7234
law 18341
subst 18339 7233 17230 18340 18342
subst 18321 17832 18318 18338 18343
subst 18320 7234 18318 18344 18342
+ 127 13
+ 267 12167
= 18347 1
+ 5 9607
= 18349 8
refl 18213
law 18351
subst 18350 7233 17230 18340 18352
spec 7176 1 7177
spec 12604 5 18354
subst 18348 18213 18318 18353 18355
= 18312 1346
refl 7215
law 18358
subst 18357 8 13 12407 18359
subst 18313 18346 18318 18356 18360
subst 18313 18318 7234 18345 18361
subst 18314 7233 112 18317 18362
subst 18313 113 17 17888 18363
mp 18310 18311 18364
intro 18365
mp 16731 1741 18366
intro 18367
gen 18368
mp 116 1741 18369
intro 18370
dne 18371
mp 1314 1741 18372
intro 18373
gen 18374
mp 116 1741 18375
intro 18376
dne 18377
intro 18378
intro 18379
gen 18380
gen 18381
gen 18382
mp 126 18309 18383
intro 18384
= 2879 1
spec 106 0 1741
= 6953 1
subst 18388 5 1 1741 14678
mp 18386 18387 18389
intro 18390
intro 18391
gen 18392
gen 18393
mp 111 18385 18394
intro 18395
= 2871 193
spec 100 51 1741
= 1 6
subst 18399 193 304 2900 17625
subst 2876 304 193 18400 2873
mp 18397 18398 18401
intro 18402
gen 18403
mp 103 18396 18404
intro 18405
spec 95 1 1741
spec 3 1 1741
mp 3 18407 18408
intro 18409
gen 18410
mp 98 18406 18411
intro 18412
= 2877 1
spec 90 0 1741
mp 18414 18415 2883
intro 18416
gen 18417
mp 93 18413 18418
intro 18419
* 69 193
* 17 221
= 18421 18422
imp 84 18423
all 18424
* 59 0
* 5 5423
= 18426 18427
ind 84
* 69 0
= 18430 1
* 17 0
= 18432 70
= 1 1458
refl 5423
law 18435
subst 18434 5423 0 5458 18436
refl 1458
law 18438
subst 18433 0 5423 18437 18439
= 1 18432
mul0 5
law 18442
subst 18441 1458 0 18443 18439
subst 2988 1458 18427 18440 18444
mul0 59
law 18446
subst 18431 0 18427 18445 18447
mp 18428 18429 18448
* 421 6
= 18450 1
+ 82 69
* 421 5
+ 18453 421
= 18454 1
+ 83 69
+ 15306 421
= 18457 1
+ 59 5
* 17 18459
+ 69 17
* 112 18461
= 18462 326
= 1 17204
mulS 5 1
law 18465
refl 221
law 18467
subst 18464 221 18459 18466 18468
refl 18460
law 18470
subst 18463 18459 221 18469 18471
= 1 18462
+ 69 1
* 112 18474
+ 15306 326
= 18475 18476
spec 13019 59 13020
spec 18477 5 18478
subst 18473 18460 18456 18479 18471
subst 18458 18460 18422 18472 18480
= 18454 14460
refl 18452
law 18483
subst 18482 82 83 1741 18484
subst 18455 18456 18422 18481 18485
mulS 69 1
law 18487
subst 18451 18452 18422 18486 18488
intro 18489
gen 18490
mp 18425 18449 18491
gen 18492
gen 18493
mp 87 18420 18494
intro 18495
+ 112 17
* 18497 5
= 18498 1
* 1 18
* 5 18497
= 18501 1
+ 1381 64
+ 3668 3307
= 18504 1
+ 70 64
+ 148 3307
+ 148 1
= 18507 18508
spec 66 1 1741
spec 65 5 18510
refl 18506
law 18512
subst 18509 64 59 18511 18513
= 18504 17284
spec 65 17 18510
refl 18503
law 18517
subst 18515 1381 70 18516 18518
subst 18505 18506 77 18514 18519
* 5 113
+ 3668 59
= 18521 18522
spec 73 17 12262
spec 18523 5 18524
subst 18502 18503 77 18520 18525
* 18497 1
* 1 18497
= 18527 18528
spec 66 18 1741
spec 18529 1 18530
subst 18499 18500 77 18526 18531
gen 18532
gen 18533
gen 18534
mp 81 18496 18535
intro 18536
* 17 17409
+ 69 220
= 18538 18539
imp 72 18540
all 18541
* 5 2877
+ 59 1458
= 18543 18544
ind 72
* 17 2879
= 18547 1
= 69 1
+ 59 0
+ 69 0
= 18551 18474
refl 18550
law 18553
subst 18552 0 1458 18444 18554
= 1 18551
add0 59
law 18557
subst 18556 18550 59 18558 18554
subst 18549 18550 18544 18555 18559
= 18547 70
refl 18543
law 18562
subst 18561 2877 1 2883 18563
subst 18548 59 18544 18560 18564
mp 18545 18546 18565
* 112 17424
= 18567 1
* 17 9
* 112 17422
= 18570 1
+ 68 17
* 112 18
+ 18573 112
= 18574 1
+ 71 17
+ 421 148
+ 18577 112
= 18578 1
+ 70 17
+ 69 18580
+ 148 112
+ 421 18582
+ 421 1
= 18583 18584
mulS 17 1
law 18586
subst 17124 220 18580 18587 17126
refl 18581
law 18589
subst 18585 18580 220 18588 18590
+ 18577 1
+ 421 18508
= 18592 18593
+ 6307 5
+ 18595 1
+ 6307 8
= 18596 18597
all 18598
spec 23 69 1741
spec 18599 70 18600
spec 18594 17 18601
subst 18579 18581 18539 18591 18602
= 18574 7184
refl 18572
law 18605
subst 18604 68 71 1741 18606
subst 18575 18576 18539 18603 18607
mulS 17 8
law 18609
subst 18571 18572 18539 18608 18610
= 18567 326
refl 18538
law 18613
subst 18612 17409 9 17427 18614
subst 18568 18569 18539 18611 18615
intro 18616
gen 18617
mp 18542 18566 18618
gen 18619
gen 18620
mp 75 18537 18621
intro 18622
= 221 16169
imp 65 18624
all 18625
= 5423 48
ind 65
= 1458 1
subst 5394 48 0 5392 5396
subst 18629 0 48 18630 5458
mp 18627 18628 18631
= 17204 1
= 18461 1
+ 64 5
* 6 17
= 1 18636
spec 62 1 1741
spec 61 5 18638
refl 16169
law 18640
subst 18637 16169 18635 18639 18641
= 18461 42
refl 18459
law 18644
subst 18643 59 64 1741 18645
subst 18634 18635 16169 18642 18646
subst 18633 18459 16169 18647 18466
intro 18648
gen 18649
mp 18626 18632 18650
gen 18651
mp 67 18623 18652
intro 18653
* 6 193
+ 221 193
= 18655 18656
imp 61 18657
all 18658
+ 5423 0
= 16288 18660
ind 61
= 16292 1
+ 1458 0
= 1 18664
add0 5423
law 18666
refl 18660
law 18668
subst 18665 18660 5423 18667 18669
subst 2988 5423 18660 18670 18437
subst 18663 0 18660 18671 16296
mp 18661 18662 18672
* 168 6
= 18674 1
+ 14905 168
= 18676 1
+ 60 6
+ 69 5
+ 18679 168
= 18680 1
+ 60 5
s 18682
+ 18679 17
s 18684
= 18685 1
+ 18459 1
s 18687
+ 18461 5
s 18689
= 18690 1
+ 18459 193
+ 18461 6
= 18693 17650
refl 18692
law 18695
subst 18694 18459 221 18469 18696
= 1 18693
addS 18459 1
law 18699
subst 18698 18692 18688 18700 18696
subst 18691 18692 18656 18697 18701
= 18685 193
+ 18679 1
+ 18474 5
= 18704 18705
+ 517 1
+ 18584 5
= 18707 18708
all 18709
spec 29 59 1741
spec 18710 1 18711
spec 18706 5 18712
refl 18683
law 18714
subst 18703 18682 18687 18713 18715
subst 18686 18688 18656 18702 18716
addS 60 5
law 18718
subst 18681 18683 18656 18717 18719
= 18676 17654
subst 18721 58 60 1741 16416
subst 18677 18678 18656 18720 18722
mulS 6 1
law 18724
subst 18675 16414 18656 18723 18725
intro 18726
gen 18727
mp 18659 18673 18728
gen 18729
mp 63 18654 18730
intro 18731
* 51 193
= 18733 193
imp 56 18734
all 18735
* 51 0
= 18737 0
ind 56
mul0 51
law 18740
mp 18738 18739 18741
* 51 6
= 18743 1
+ 55 51
+ 233 51
= 18746 1
+ 55 0
s 18748
+ 233 0
s 18750
= 18751 1
subst 2893 55 1 1741 2895
= 18751 193
add0 55
law 18755
refl 18749
law 18757
subst 18754 18748 55 18756 18758
subst 18752 2861 193 18753 18759
addS 55 0
law 18761
subst 18747 18749 193 18760 18762
mulS 51 1
law 18764
subst 18744 18745 193 18763 18765
intro 18766
gen 18767
mp 18736 18742 18768
mp 57 18732 18769
intro 18770
= 12209 1
+ 5423 1
+ 1458 5
= 18774 1
= 18774 13
refl 18773
law 18777
subst 18776 5423 0 5458 18778
subst 18775 2 1 18408 18779
mulS 1 0
law 18781
subst 18772 18773 1 18780 18782
gen 18783
mp 54 18771 18784
intro 18785
* 0 193
= 18787 0
imp 49 18788
all 18789
* 0 0
= 18791 0
ind 49
mul0 0
law 18794
mp 18792 18793 18795
* 0 6
= 18797 1
+ 48 0
+ 5393 0
= 18800 1
add0 48
law 18802
subst 18801 48 0 1741 18803
mulS 0 1
law 18805
subst 18798 18799 0 18804 18806
intro 18807
gen 18808
mp 18790 18796 18809
mp 50 18786 18810
intro 18811
= 113 25
imp 18813 7659
= 128 8
imp 18815 17137
all 18816
spec 40 17 1741
spec 18817 5 18818
spec 18814 1 18819
= 135 1
= 17707 1
spec 14 5 2872
subst 18822 13 8 18823 1741
subst 18821 42 8 18824 17743
mp 36 18820 18825
intro 18826
gen 18827
gen 18828
gen 18829
mp 47 18812 18830
intro 18831
+ 17 193
= 18833 17409
imp 18834 37
imp 38 18835
all 18836
= 2879 2877
imp 18838 104
ind 38
subst 18388 2877 1 2883 1741
subst 1869 2879 1 18841 17666
intro 18842
mp 18839 18840 18843
= 17702 9
inj 25 8
law 18846
+ 112 6
= 18848 1
subst 18849 17409 9 17427 1741
= 1 18848
addS 17 1
law 18852
refl 18833
law 18854
subst 18851 18833 17702 18853 18855
subst 17705 18833 9 18850 18856
mp 18845 18847 18857
mp 36 1741 18858
intro 18859
intro 18860
gen 18861
mp 18837 18844 18862
gen 18863
gen 18864
mp 41 18832 18865
intro 18866
+ 112 18
= 18868 1
+ 18497 5
= 18870 1
+ 12167 1
+ 17 112
+ 18873 1
= 18874 12870
spec 12116 17 12117
spec 18875 1 18876
= 18870 13
spec 7185 5 7186
refl 19
law 18880
subst 18878 18 12167 18879 18881
subst 18871 18872 31 18877 18882
= 1 18870
+ 18497 1
= 18885 12869
spec 7236 5 7237
spec 18886 1 18887
subst 18884 19 20 18888 18881
subst 18869 19 31 18883 18889
gen 18890
gen 18891
gen 18892
mp 35 18867 18893
intro 18894
+ 17 13
+ 135 17
= 1 18897
spec 7236 1 7237
spec 12115 5 18899
refl 26
law 18901
subst 18898 26 18896 18900 18902
= 18868 113
refl 20
law 18905
subst 18904 8 13 12407 18906
subst 18869 18896 26 18903 18907
subst 18871 20 26 18908 18888
gen 18909
gen 18910
gen 18911
mp 30 18895 18912
intro 18913
+ 18 193
+ 17 17409
= 18915 18916
imp 21 18917
all 18918
+ 8 0
+ 5 2877
= 18920 18921
ind 21
+ 18 0
= 18924 1
= 18 25
= 1 2879
refl 2877
law 18928
subst 18927 2877 1 2883 18929
refl 8
law 18931
subst 18926 1 2877 18930 18932
add0 8
law 18934
subst 18925 8 18921 18933 18935
mp 18922 18923 18936
+ 18497 6
= 18938 1
s 19
s 18870
= 18941 1
s 20
s 18868
= 18944 1
+ 17 9
+ 112 17422
= 18947 113
refl 18946
law 18949
subst 18948 9 17409 17430 18950
= 1 18947
addS 17 8
law 18953
subst 18952 18946 18943 18954 18950
subst 18945 18946 18916 18951 18955
= 18941 193
refl 18940
law 18958
subst 18957 19 20 1741 18959
subst 18942 18943 18916 18956 18960
addS 18 1
law 18962
subst 18939 18940 18916 18961 18963
intro 18964
gen 18965
mp 18919 18937 18966
gen 18967
gen 18968
mp 24 18914 18969
intro 18970
= 17409 14649
imp 14 18972
all 18973
= 2877 2
ind 14
+ 0 5
= 1 18977
refl 2
law 18979
subst 18978 2 1 18408 18980
subst 18386 1 2 18981 2883
mp 18975 18976 18982
s 13
= 1 14652
spec 11 1 1741
spec 10 5 18986
subst 18985 14649 18984 18987 14699
= 17422 193
refl 9
law 18990
subst 18989 8 13 1741 18991
subst 17423 18984 14649 18988 18992
subst 17662 9 14649 18993 17427
intro 18994
gen 18995
mp 18974 18983 18996
gen 18997
mp 16 18971 18998
intro 18999
+ 6 193
s 17409
= 19001 19002
imp 10 19003
all 19004
+ 193 0
= 19006 2878
ind 10
+ 6 0
= 19009 1
subst 17603 1 2877 18930 17625
add0 193
law 19012
subst 19010 193 2878 19011 19013
mp 19007 19008 19014
+ 168 6
= 19016 1
s 7
s 14655
= 19019 1
s 9
s 17422
= 19022 193
refl 19021
law 19024
subst 19023 9 17409 17430 19025
= 19019 193
refl 19018
law 19028
subst 19027 7 9 1741 19029
subst 19020 19021 19002 19026 19030
addS 6 1
law 19032
subst 19017 19018 19002 19031 19033
intro 19034
gen 19035
mp 19005 19015 19036
gen 19037
mp 12 19000 19038
intro 19039
+ 0 193
= 19041 193
imp 3 19042
all 19043
+ 0 0
= 19045 0
ind 3
add0 0
law 19048
mp 19046 19047 19049
+ 0 6
= 19051 1
s 2
s 18977
= 19054 193
refl 19053
law 19056
subst 19055 2 1 1741 19057
addS 0 1
law 19059
subst 19052 19053 193 19058 19060
intro 19061
gen 19062
mp 19044 19050 19063
mp 4 19040 19064"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False))) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False))) → False)) → False)) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False))) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False))) → False)) → False) → (n2 = n3))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 * n5) = n1)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n2 = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1)))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False))))) ∧ (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1)))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (∃ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1)))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 * n5) = n1)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))) → (((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 * n5) = n1)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))) → (n2 = n3)))))))))))) :=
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
