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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
+ 1 3
= 26 5
imp 27 7
all 28
imp 29 7
= 3 3
imp 31 7
imp 30 32
imp 33 7
imp 34 7
imp 25 35
imp 36 7
imp 25 37
all 38
= 4 12
imp 40 7
all 41
imp 42 7
v n3
= 11 44
imp 45 7
all 46
imp 47 7
= 3 12
imp 18 49
imp 48 50
all 51
imp 52 7
imp 43 53
imp 54 7
imp 19 7
imp 30 56
imp 57 7
imp 58 7
imp 55 59
imp 60 7
imp 61 19
all 62
all 63
v n4
= 4 65
imp 66 7
all 67
imp 68 7
v n5
= 11 70
imp 71 7
all 72
imp 73 7
= 3 65
imp 18 75
imp 74 76
all 77
imp 78 7
imp 69 79
imp 80 7
= 26 12
imp 82 7
all 83
imp 84 7
= 5 44
imp 86 7
imp 85 87
imp 88 7
imp 89 7
imp 81 90
imp 91 7
= 4 44
imp 93 7
all 94
imp 95 7
= 11 65
imp 97 7
all 98
imp 99 7
= 3 44
imp 18 101
imp 100 102
all 103
imp 104 7
imp 96 105
imp 106 7
imp 49 7
imp 30 108
imp 109 7
imp 110 7
imp 107 111
imp 112 7
= 5 3
= 44 12
imp 114 115
imp 115 114
imp 117 7
imp 116 118
imp 119 7
imp 113 120
imp 92 121
all 122
all 123
all 124
all 125
* 1 5
s 127
= 4 128
imp 129 7
all 130
imp 131 7
* 3 128
+ 133 1
= 12 134
imp 135 7
all 136
imp 137 7
imp 138 7
imp 132 139
imp 140 7
s 12
+ 142 3
v n6
= 143 144
imp 145 7
all 146
imp 147 7
s 5
+ 149 3
* 142 44
s 151
= 150 152
imp 153 7
all 154
imp 155 7
* 3 152
+ 157 5
= 65 158
imp 159 7
all 160
imp 161 7
imp 162 7
imp 156 163
imp 164 7
v n7
* 5 166
s 167
+ 168 3
s 142
* 170 44
s 171
= 169 172
imp 173 7
all 174
imp 175 7
* 3 172
+ 177 167
= 65 178
imp 179 7
all 180
imp 181 7
imp 182 7
imp 176 183
imp 184 7
imp 165 185
imp 148 186
all 187
all 188
s 44
+ 190 3
s 65
* 192 5
s 193
= 191 194
imp 195 7
all 196
imp 197 7
* 3 194
+ 199 44
= 12 200
imp 201 7
all 202
imp 203 7
imp 204 7
imp 198 205
imp 206 7
imp 207 7
imp 189 208
imp 209 7
imp 210 7
imp 141 211
imp 212 7
imp 213 7
all 214
imp 215 7
imp 216 7
all 217
imp 218 7
imp 219 7
all 220
imp 221 7
all 222
all 223
= 26 44
imp 225 7
all 226
imp 227 7
imp 219 30
imp 228 229
all 230
all 231
all 232
= 26 65
imp 234 7
all 235
imp 236 7
= 143 166
imp 238 7
all 239
imp 240 7
v n8
* 5 242
s 243
+ 244 3
= 245 172
imp 246 7
all 247
imp 248 7
+ 177 243
= 65 250
imp 251 7
all 252
imp 253 7
imp 254 7
imp 249 255
imp 256 7
imp 165 257
imp 241 258
all 259
all 260
+ 192 3
s 70
* 263 5
s 264
= 262 265
imp 266 7
all 267
imp 268 7
* 3 265
+ 270 65
= 12 271
imp 272 7
all 273
imp 274 7
imp 275 7
imp 269 276
imp 277 7
imp 278 7
imp 261 279
imp 280 7
imp 281 7
imp 141 282
imp 283 7
imp 284 7
all 285
imp 286 7
imp 287 7
all 288
imp 289 7
= 191 265
imp 291 7
all 292
imp 293 7
+ 270 44
= 12 295
imp 296 7
all 297
imp 298 7
imp 299 7
imp 294 300
imp 301 7
imp 302 7
imp 261 303
imp 304 7
imp 305 7
imp 141 306
imp 307 7
imp 308 7
all 309
imp 310 7
imp 311 7
all 312
imp 313 7
imp 314 114
imp 290 315
imp 237 316
all 317
all 318
all 319
all 320
imp 321 7
imp 233 322
imp 323 7
imp 324 7
imp 224 325
imp 326 7
imp 327 7
imp 126 328
imp 329 7
imp 330 7
imp 64 331
imp 332 7
imp 333 7
imp 39 334
imp 335 7"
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
s 51
+ 216 1
= 217 5
imp 218 89
all 219
imp 220 89
= 59 17
imp 222 89
all 223
imp 224 89
= 1 51
imp 226 89
= 1 5
imp 227 228
imp 225 229
all 230
imp 231 89
imp 221 232
imp 233 89
+ 51 1
= 235 5
imp 236 89
all 237
imp 238 89
= 1 1
imp 240 89
imp 239 241
imp 242 89
imp 243 89
imp 234 244
imp 245 89
imp 234 246
all 247
= 217 17
imp 249 89
all 250
imp 251 89
= 59 112
imp 253 89
all 254
imp 255 89
= 1 17
imp 227 257
imp 256 258
all 259
imp 260 89
imp 252 261
imp 262 89
imp 228 89
imp 239 264
imp 265 89
imp 266 89
imp 263 267
imp 268 89
imp 269 228
all 270
all 271
= 217 127
imp 273 89
all 274
imp 275 89
v n5
= 59 277
imp 278 89
all 279
imp 280 89
= 1 127
imp 227 282
imp 281 283
all 284
imp 285 89
imp 276 286
imp 287 89
= 235 17
imp 289 89
all 290
imp 291 89
= 5 112
imp 293 89
imp 292 294
imp 295 89
imp 296 89
imp 288 297
imp 298 89
= 217 112
imp 300 89
all 301
imp 302 89
= 59 127
imp 304 89
all 305
imp 306 89
= 1 112
imp 227 308
imp 307 309
all 310
imp 311 89
imp 303 312
imp 313 89
imp 257 89
imp 239 315
imp 316 89
imp 317 89
imp 314 318
imp 319 89
= 112 17
imp 104 321
imp 321 104
imp 323 89
imp 322 324
imp 325 89
imp 320 326
imp 299 327
all 328
all 329
all 330
all 331
* 51 5
s 333
= 217 334
imp 335 89
all 336
imp 337 89
* 1 334
+ 339 51
= 17 340
imp 341 89
all 342
imp 343 89
imp 344 89
imp 338 345
imp 346 89
= 169 0
imp 348 89
all 349
imp 350 89
* 168 112
s 352
= 7 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 5
= 127 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
* 5 277
s 367
+ 368 1
s 168
* 370 112
s 371
= 369 372
imp 373 89
all 374
imp 375 89
* 1 372
+ 377 367
= 127 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 376 383
imp 384 89
imp 366 385
imp 351 386
all 387
all 388
imp 347 89
imp 389 390
imp 391 89
imp 392 89
imp 347 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 398 89
all 399
imp 400 89
all 401
= 235 6
imp 403 89
all 404
imp 405 89
all 406
= 235 69
imp 408 89
all 409
imp 410 89
imp 239 411
imp 292 412
all 413
all 414
* 112 1
= 416 17
imp 417 89
all 418
imp 419 89
= 416 69
imp 421 89
all 422
imp 423 89
imp 420 424
all 425
all 426
all 427
imp 173 108
all 429
all 430
= 25 69
imp 432 89
all 433
imp 434 89
imp 239 435
all 436
all 437
= 8 112
imp 439 89
all 440
imp 441 89
imp 442 225
imp 239 443
all 444
imp 121 89
imp 445 446
imp 447 89
imp 448 89
imp 239 449
imp 450 89
imp 451 89
all 452
imp 453 89
all 454
all 455
s 112
= 7 457
imp 458 89
all 459
imp 460 89
* 457 1
+ 462 5
= 463 17
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
all 471
imp 472 89
all 473
all 474
* 353 1
+ 476 5
= 477 127
imp 478 89
all 479
imp 480 89
imp 481 89
imp 357 482
imp 483 89
imp 484 366
all 485
all 486
all 487
all 488
imp 366 89
all 490
imp 491 89
all 492
all 493
all 494
imp 239 197
all 496
* 5 5
* 5 498
s 499
= 58 500
imp 501 89
all 502
imp 503 89
imp 239 504
all 505
* 112 17
* 507 59
* 148 70
= 508 509
all 510
all 511
all 512
all 513
= 235 127
imp 515 89
all 516
imp 517 89
= 8 127
imp 519 89
all 520
imp 521 89
imp 522 281
imp 239 523
all 524
= 25 112
imp 526 89
all 527
imp 528 89
= 7 17
imp 530 89
all 531
imp 532 89
* 168 277
s 534
* 535 5
* 457 277
s 537
* 538 1
s 539
= 536 540
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 533 547
imp 529 548
imp 525 549
imp 518 550
all 551
all 552
all 553
all 554
s 70
* 5 556
+ 557 1
* 17 558
s 559
s 69
* 561 556
= 560 562
all 563
all 564
all 565
imp 204 256
imp 239 567
all 568
= 7 112
imp 570 89
all 571
imp 572 89
* 6 127
s 574
* 575 1
* 457 127
s 577
* 578 17
s 579
= 576 580
imp 581 89
all 582
imp 583 89
imp 573 584
all 585
imp 586 89
all 587
imp 588 89
imp 569 589
imp 292 590
all 591
all 592
s 462
+ 507 5
* 594 595
+ 17 596
* 1 595
+ 598 17
* 599 457
+ 600 5
= 597 601
all 602
all 603
all 604
all 605
= 169 578
imp 607 89
all 608
imp 609 89
* 1 578
+ 611 17
= 277 612
imp 613 89
all 614
imp 615 89
imp 616 89
imp 610 617
imp 618 89
* 578 1
= 620 5
imp 621 89
all 622
imp 623 89
+ 277 5
= 625 612
imp 626 89
all 627
imp 628 89
imp 629 89
imp 610 630
imp 631 89
imp 624 632
imp 619 633
all 634
all 635
all 636
all 637
all 638
= 235 112
imp 640 89
all 641
imp 642 89
imp 442 307
imp 239 644
all 645
= 5 612
imp 647 89
all 648
imp 649 89
imp 650 89
imp 610 651
imp 652 89
= 169 277
imp 654 89
all 655
imp 656 89
v n6
* 168 658
s 659
= 7 660
imp 661 89
all 662
imp 663 89
v n7
* 1 660
+ 666 5
= 665 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 664 672
imp 673 89
= 112 667
imp 675 89
all 676
imp 677 89
imp 678 89
imp 664 679
imp 680 89
imp 674 681
imp 657 682
all 683
all 684
imp 685 89
imp 653 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 442 691
imp 646 692
imp 643 693
all 694
all 695
all 696
all 697
imp 366 522
all 699
all 700
all 701
all 702
imp 200 533
all 704
all 705
s 127
+ 707 1
s 277
= 708 709
imp 710 89
all 711
imp 712 89
* 707 5
+ 714 112
= 715 277
* 707 1
+ 717 17
= 718 277
imp 719 204
imp 716 720
imp 713 721
all 722
all 723
all 724
all 725
all 726
all 727
= 169 457
imp 729 89
all 730
imp 731 89
+ 462 17
= 733 127
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
= 463 127
imp 741 89
all 742
imp 743 89
imp 744 89
imp 461 745
imp 746 89
imp 747 104
imp 740 748
all 749
all 750
all 751
all 752
imp 366 484
all 754
all 755
all 756
all 757
= 7 578
imp 759 89
all 760
imp 761 89
+ 611 5
= 277 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 762 768
imp 769 89
imp 770 104
imp 619 771
all 772
all 773
all 774
all 775
all 776
= 128 5
imp 778 89
all 779
imp 780 89
* 168 127
s 782
= 7 783
imp 784 89
all 785
imp 786 89
* 1 783
+ 788 5
= 112 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
imp 674 796
imp 657 797
all 798
all 799
imp 800 89
all 801
imp 802 89
imp 781 803
imp 445 804
imp 239 805
all 806
all 807
all 808
all 809
+ 457 1
s 714
= 811 812
imp 813 89
all 814
imp 815 89
* 1 812
+ 817 112
= 17 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 816 823
imp 824 89
= 169 658
imp 826 89
all 827
imp 828 89
* 168 665
s 830
= 7 831
imp 832 89
all 833
imp 834 89
v n8
* 1 831
+ 837 5
= 836 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 835 843
imp 844 89
imp 845 366
imp 829 846
all 847
all 848
imp 849 89
imp 825 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
all 858
all 859
all 860
all 861
* 168 836
s 863
= 7 864
imp 865 89
all 866
imp 867 89
v n9
* 1 864
+ 870 5
= 869 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 868 876
imp 877 89
imp 878 674
imp 657 879
all 880
all 881
= 169 112
imp 883 89
all 884
imp 885 89
= 277 789
imp 887 89
all 888
imp 889 89
imp 890 89
imp 787 891
imp 892 89
imp 893 674
imp 886 894
imp 882 895
all 896
all 897
all 898
all 899
all 900
all 901
all 902
* 5 665
s 904
+ 905 1
= 906 372
imp 907 89
all 908
imp 909 89
+ 377 904
= 127 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 910 916
imp 917 89
imp 366 918
imp 829 919
all 920
all 921
imp 825 89
imp 922 923
imp 924 89
imp 925 89
imp 347 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
s 658
= 169 935
imp 936 89
all 937
imp 938 89
imp 939 919
all 940
all 941
* 112 277
s 943
+ 944 1
s 707
* 946 5
s 947
= 945 948
imp 949 89
all 950
imp 951 89
* 1 948
+ 953 943
= 17 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 89
imp 942 962
imp 963 89
imp 964 89
imp 347 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 934 973
all 974
all 975
all 976
imp 934 89
all 978
imp 979 89
all 980
all 981
* 5 658
s 983
+ 984 1
= 985 372
imp 986 89
all 987
imp 988 89
+ 377 983
= 127 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 366 997
imp 351 998
all 999
all 1000
= 811 334
imp 1002 89
all 1003
imp 1004 89
+ 339 112
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1012 89
imp 1013 89
imp 1001 1014
imp 1015 89
imp 1016 89
imp 347 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 226
all 1026
all 1027
= 811 948
imp 1029 89
all 1030
imp 1031 89
+ 953 112
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 1040 89
imp 942 1041
imp 1042 89
imp 1043 89
imp 347 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
= 169 665
imp 1053 89
all 1054
imp 1055 89
* 5 836
s 1057
+ 1058 1
= 1059 372
imp 1060 89
all 1061
imp 1062 89
+ 377 1057
= 127 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 366 1071
imp 1056 1072
all 1073
all 1074
* 709 5
s 1076
= 811 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 112
= 17 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
imp 1090 89
imp 1075 1091
imp 1092 89
imp 1093 89
imp 347 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
* 1 112
= 5 1103
imp 1104 89
imp 1102 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1052 1110
all 1111
all 1112
all 1113
imp 934 239
all 1115
all 1116
imp 239 1117
all 1118
imp 643 1115
all 1120
all 1121
all 1122
= 708 1077
imp 1124 89
all 1125
imp 1126 89
+ 1082 127
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1127 1133
imp 1134 89
imp 1135 89
imp 1075 1136
imp 1137 89
imp 1138 89
imp 347 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1102 104
imp 1147 1148
all 1149
all 1150
all 1151
all 1152
imp 518 1149
all 1154
all 1155
all 1156
all 1157
imp 1158 89
imp 1123 1159
imp 1160 89
imp 1161 89
imp 982 1162
imp 1163 89
imp 1164 89
imp 332 1165
imp 1166 89
imp 1167 89
imp 272 1168
imp 1169 89
hyp
mp 248 1171 1171
mp 272 1171 1171
mp 332 1171 1171
mp 982 1171 1171
mp 1123 1171 1171
mp 1158 1176 1171
intro 1177
mp 1161 1175 1178
intro 1179
mp 1164 1174 1180
intro 1181
mp 1167 1173 1182
intro 1183
mp 1170 1172 1184
intro 1185
intro 1186
= 169 836
imp 1188 89
all 1189
imp 1190 89
* 5 869
s 1192
+ 1193 1
= 1194 372
imp 1195 89
all 1196
imp 1197 89
+ 377 1192
= 127 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1198 1204
imp 1205 89
imp 366 1206
imp 1191 1207
all 1208
all 1209
+ 709 1
* 935 5
s 1212
= 1211 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 277
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1210 1227
imp 1228 89
imp 1229 89
imp 347 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
= 811 1213
imp 1239 89
all 1240
imp 1241 89
+ 1218 112
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
imp 1250 89
imp 1210 1251
imp 1252 89
imp 1253 89
imp 347 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
= 17 1
imp 1262 1263
imp 1238 1264
= 169 869
imp 1266 89
all 1267
imp 1268 89
v n10
* 5 1270
s 1271
+ 1272 1
= 1273 372
imp 1274 89
all 1275
imp 1276 89
+ 377 1271
= 127 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 366 1285
imp 1269 1286
all 1287
all 1288
s 665
* 1290 5
s 1291
= 708 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 127
= 17 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
imp 1305 89
imp 1289 1306
imp 1307 89
imp 1308 89
imp 347 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
= 811 1292
imp 1318 89
all 1319
imp 1320 89
+ 1297 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 1289 1330
imp 1331 89
imp 1332 89
imp 347 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 104
imp 1317 1342
all 1343
v n11
* 5 1345
s 1346
+ 1347 1
= 1348 372
imp 1349 89
all 1350
imp 1351 89
+ 377 1346
= 127 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 366 1360
imp 1056 1361
all 1362
all 1363
imp 1364 1136
imp 1365 89
imp 1366 89
imp 347 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1364 1091
imp 1376 89
imp 1377 89
imp 347 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 104
imp 1375 1387
all 1388
all 1389
spec 1152 112 1171
spec 1390 17 1391
spec 1344 5 1392
spec 1265 1 1393
mp 1147 1394 1171
mp 1102 1395 1171
intro 1396
intro 1397
intro 1398
gen 1399
gen 1400
gen 1401
gen 1402
mp 1158 1187 1403
intro 1404
= 169 1290
imp 1406 89
all 1407
imp 1408 89
imp 1409 1072
all 1410
all 1411
s 709
* 1413 5
s 1414
= 708 1415
imp 1416 89
all 1417
imp 1418 89
* 1 1415
+ 1420 127
= 17 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1419 1426
imp 1427 89
imp 1428 89
imp 1412 1429
imp 1430 89
imp 1431 89
imp 347 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
= 811 1415
imp 1441 89
all 1442
imp 1443 89
+ 1420 112
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1412 1453
imp 1454 89
imp 1455 89
imp 347 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 104
imp 1440 1465
all 1466
all 1467
imp 1151 1468
all 1469
imp 351 919
all 1471
all 1472
= 708 334
imp 1474 89
all 1475
imp 1476 89
+ 339 127
= 17 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1477 1483
imp 1484 89
imp 1485 89
imp 1473 1486
imp 1487 89
imp 1488 89
imp 347 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1473 1014
imp 1498 89
imp 1499 89
imp 347 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 104
imp 1497 1509
all 1510
all 1511
ind 1151
imp 351 1072
all 1514
all 1515
imp 1516 1014
imp 1517 89
imp 1518 89
imp 347 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 226
spec 1027 17 1171
spec 1528 1 1529
mp 1508 1530 1171
refl 1
law 1532
subst 228 1 51 1531 1533
spec 1528 5 1529
mp 1497 1535 1171
subst 1263 51 1 1534 1536
intro 1537
intro 1538
gen 1539
gen 1540
mp 1512 1513 1541
* 1 127
= 17 1543
imp 1544 89
imp 1262 1545
imp 1546 89
imp 1547 89
all 1548
s 836
= 169 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 1207
all 1555
all 1556
s 935
* 1558 5
s 1559
= 811 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 112
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
imp 1573 89
imp 1557 1574
imp 1575 89
imp 1576 89
imp 347 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
* 1 277
= 5 1586
imp 1587 89
imp 1341 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1585 1593
imp 939 1286
all 1595
all 1596
imp 1597 1041
imp 1598 89
imp 1599 89
imp 347 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
* 1 658
= 5 1609
imp 1610 89
imp 1386 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1608 1616
all 1617
spec 1113 112 1171
spec 1618 17 1619
spec 1594 5 1620
mp 1440 1621 1171
= 17 1586
imp 1623 89
imp 1341 1624
imp 1625 89
imp 1626 89
all 1627
= 708 1560
imp 1629 89
all 1630
imp 1631 89
+ 1565 127
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1640 89
imp 1557 1641
imp 1642 89
imp 1643 89
imp 347 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
s 869
= 169 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 1286
all 1658
all 1659
s 1290
* 1661 5
s 1662
= 811 1663
imp 1664 89
all 1665
imp 1666 89
* 1 1663
+ 1668 112
= 17 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1667 1674
imp 1675 89
imp 1676 89
imp 1660 1677
imp 1678 89
imp 1679 89
imp 347 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
= 169 1270
imp 1689 89
all 1690
imp 1691 89
imp 1692 1361
all 1693
all 1694
* 1550 5
s 1696
= 811 1697
imp 1698 89
all 1699
imp 1700 89
* 1 1697
+ 1702 112
= 17 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1701 1708
imp 1709 89
imp 1710 89
imp 1695 1711
imp 1712 89
imp 1713 89
imp 347 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 1611
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1688 1727
imp 939 1361
all 1729
all 1730
imp 1731 1041
imp 1732 89
imp 1733 89
imp 347 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
v n12
* 5 1743
s 1744
+ 1745 1
= 1746 372
imp 1747 89
all 1748
imp 1749 89
+ 377 1744
= 127 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1750 1756
imp 1757 89
imp 366 1758
imp 1056 1759
all 1760
all 1761
imp 1762 1091
imp 1763 89
imp 1764 89
imp 347 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
* 1 665
= 5 1774
imp 1775 89
imp 1773 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1742 1781
all 1782
spec 1113 127 1171
spec 1783 112 1784
spec 1728 5 1785
mp 1652 1786 1171
= 127 1
* 17 658
= 1789 1
mp 1623 1171 1171
intro 1791
intro 1792
mp 1625 1171 1793
intro 1794
dne 1795
refl 17
law 1797
subst 308 17 1586 1796 1798
= 1789 1609
= 1211 1697
imp 1801 89
all 1802
imp 1803 89
+ 1702 277
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1804 1810
imp 1811 89
imp 1812 89
imp 1695 1813
imp 1814 89
imp 1815 89
imp 347 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1722 1263
imp 1824 1825
= 169 1345
imp 1827 89
all 1828
imp 1829 89
imp 1830 1759
all 1831
all 1832
* 1653 5
s 1834
= 708 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 127
= 17 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1848 89
imp 1833 1849
imp 1850 89
imp 1851 89
imp 347 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
= 811 1835
imp 1861 89
all 1862
imp 1863 89
+ 1840 112
= 17 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1864 1870
imp 1871 89
imp 1872 89
imp 1833 1873
imp 1874 89
imp 1875 89
imp 347 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 104
imp 1860 1885
all 1886
spec 1887 5 1171
spec 1826 1 1888
= 112 367
imp 1890 89
imp 1317 1891
mp 1317 1171 1171
intro 1893
intro 1894
mp 1892 1171 1895
intro 1896
dne 1897
mp 1317 1889 1898
mp 1341 1171 1171
intro 1900
intro 1901
mp 1625 1171 1902
intro 1903
dne 1904
mp 1341 1899 1905
refl 367
law 1907
subst 1800 5 1 1906 1908
subst 1790 1586 17 1799 1909
mp 1890 1171 1171
intro 1911
intro 1912
mp 1892 1171 1913
intro 1914
dne 1915
subst 1788 367 17 1910 1916
mp 321 1171 1917
intro 1918
gen 1919
mp 1628 1787 1920
intro 1921
dne 1922
mp 37 1171 1923
intro 1924
gen 1925
mp 1549 1622 1926
intro 1927
dne 1928
intro 1929
intro 1930
gen 1931
gen 1932
intro 1933
gen 1934
mp 1470 1542 1935
gen 1936
mp 1153 1405 1937
intro 1938
imp 1102 239
imp 829 1207
all 1941
all 1942
imp 1943 923
imp 1944 89
imp 1945 89
imp 347 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 239
all 1955
spec 1118 17 1171
mp 643 1957 1171
spec 1956 5 1958
spec 1940 1 1959
mp 934 1960 1171
intro 1961
intro 1962
gen 1963
gen 1964
gen 1965
mp 1123 1939 1966
intro 1967
imp 1052 239
all 1969
imp 1116 1970
all 1971
imp 1025 239
all 1973
ind 1116
imp 1508 226
spec 1027 5 1171
spec 1976 1 1977
mp 1025 1978 1171
subst 228 1 51 1979 1533
spec 92 51 1171
subst 239 51 1 1980 1981
intro 1982
gen 1983
mp 1974 1975 1984
= 5 1543
imp 1986 89
imp 1262 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1464 1992
imp 939 1207
all 1994
all 1995
imp 1996 1041
imp 1997 89
imp 1998 89
imp 347 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1056 1286
all 2008
all 2009
imp 2010 1091
imp 2011 89
imp 2012 89
imp 347 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 1588
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2007 2026
all 2027
spec 1113 17 1171
spec 2028 5 2029
spec 1993 1 2030
mp 1052 2031 1171
mp 1104 1171 1171
intro 2033
intro 2034
mp 1106 1171 2035
intro 2036
dne 2037
refl 5
law 2039
subst 257 5 1103 2038 2040
spec 414 1 1171
spec 413 112 2042
imp 1262 239
spec 2044 1 1171
mp 1102 1171 1171
intro 2046
intro 2047
mp 1106 1171 2048
intro 2049
dne 2050
mp 1102 2045 2051
mp 239 2043 2052
mp 518 2053 1171
subst 239 1103 5 2041 2054
mp 292 1171 2055
intro 2056
gen 2057
mp 1109 2032 2058
intro 2059
dne 2060
intro 2061
gen 2062
intro 2063
gen 2064
mp 1972 1985 2065
intro 2066
gen 2067
mp 1119 1968 2068
intro 2069
imp 1549 89
= 112 1586
imp 2072 89
imp 1341 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
* 709 17
s 2079
= 7 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 5
= 112 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
imp 2093 89
all 2094
= 277 359
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 357 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
all 2105
spec 494 5 1171
spec 2106 1 2107
spec 492 112 2108
= 127 1609
imp 2110 89
imp 1722 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
spec 2114 1 1171
= 127 340
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 338 2122
imp 2123 89
= 658 359
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 357 2129
imp 2130 89
= 658 1199
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 1198 2136
imp 2137 89
imp 2131 2138
imp 1191 2139
all 2140
all 2141
= 169 1213
imp 2143 89
all 2144
imp 2145 89
+ 1218 17
= 127 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 2142 2155
imp 2156 89
imp 2157 89
imp 2124 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
spec 1339 17 1171
* 51 17
s 2165
= 217 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 51
= 112 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
* 370 127
s 2180
= 1059 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 1057
= 277 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
imp 893 2194
imp 1056 2195
all 2196
all 2197
imp 2198 2094
imp 2199 89
imp 2200 89
imp 2179 2201
imp 2202 89
spec 2161 5 1171
mp 2179 1171 1171
= 811 1550
imp 2206 89
all 2207
imp 2208 89
= 7 538
imp 2210 89
all 2211
imp 2212 89
* 1 538
+ 2214 5
= 658 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
s 457
* 2223 277
s 2224
= 1194 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 1192
= 658 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2222 2238
imp 2209 2239
* 370 658
s 2241
= 1273 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 1271
= 665 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 674 2255
imp 1657 2256
all 2257
spec 2258 5 1171
spec 2240 1 2259
+ 665 1
= 2261 1290
imp 2262 89
all 2263
imp 2264 89
= 811 836
imp 2266 89
all 2267
imp 2268 89
+ 836 1
= 2270 5
imp 2271 89
all 2272
imp 2273 89
= 811 5
imp 2275 89
all 2276
imp 2277 89
imp 2274 2278
imp 2269 2279
= 708 17
imp 2281 89
all 2282
imp 2283 89
= 708 5
imp 2285 89
all 2286
imp 2287 89
imp 108 2288
imp 2284 2289
all 2290
spec 125 6 1171
spec 2291 658 2292
spec 2280 935 2293
mp 1056 2294 1171
spec 102 658 1171
mp 2265 2295 2296
mp 1409 2260 2297
mp 893 2298 1171
intro 2299
intro 2300
gen 2301
gen 2302
mp 2198 1171 2303
mp 2093 2304 1171
intro 2305
mp 2200 2205 2306
intro 2307
mp 2203 2204 2308
intro 2309
mp 2163 2164 2310
intro 2311
mp 1341 1171 2312
* 1413 17
s 2314
= 985 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 983
= 112 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
= 708 2315
imp 2329 89
all 2330
imp 2331 89
+ 2320 127
= 112 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2332 2338
imp 2339 89
* 1558 112
s 2341
= 1211 2342
imp 2343 89
all 2344
imp 2345 89
* 1 2342
+ 2347 277
= 127 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2346 2353
imp 2354 89
= 7 2342
imp 2356 89
all 2357
imp 2358 89
+ 2347 5
= 127 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2359 2365
imp 2366 89
imp 2367 1788
imp 2355 2368
* 1661 127
s 2370
= 169 2371
imp 2372 89
all 2373
imp 2374 89
* 1 2371
+ 2376 17
= 277 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2375 2382
imp 2383 89
= 7 2371
imp 2385 89
all 2386
imp 2387 89
+ 2376 5
= 277 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
imp 2396 104
imp 2384 2397
all 2398
= 169 538
imp 2400 89
all 2401
imp 2402 89
+ 2214 17
= 658 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 2222 104
imp 2411 2412
all 2413
all 2414
= 665 612
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 610 2420
imp 2421 89
= 665 763
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 762 2427
imp 2428 89
imp 2429 104
imp 2422 2430
all 2431
all 2432
all 2433
spec 776 17 1171
spec 2434 5 2435
spec 2415 707 2436
spec 2399 112 2437
spec 2369 1586 2438
mp 2340 2439 1171
= 1211 709
imp 2441 89
all 2442
imp 2443 89
+ 935 1
= 2445 935
imp 2446 89
all 2447
imp 2448 89
* 935 112
s 2450
= 7 2451
imp 2452 89
all 2453
imp 2454 89
* 1 2451
+ 2456 5
= 127 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2455 2462
imp 2463 89
= 906 2342
imp 2465 89
all 2466
imp 2467 89
+ 2347 904
= 127 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2464 2476
imp 2449 2477
imp 1409 2195
all 2479
spec 2480 127 1171
spec 2478 1 2481
spec 92 707 1171
mp 2444 2482 2483
mp 2093 2484 1171
mp 2328 2440 2485
mp 2072 2313 2486
intro 2487
mp 2075 2117 2488
intro 2489
mp 2116 1171 2490
intro 2491
gen 2492
mp 2095 2109 2493
intro 2494
dne 2495
intro 2496
mp 1040 1171 1171
intro 2498
intro 2499
mp 1042 1171 2500
intro 2501
dne 2502
mp 1040 2497 2503
intro 2504
mp 942 1171 1171
intro 2506
intro 2507
mp 1042 1171 2508
intro 2509
dne 2510
mp 942 2505 2511
intro 2512
mp 1043 1171 1171
intro 2514
intro 2515
mp 1045 1171 2516
intro 2517
dne 2518
mp 1043 2513 2519
intro 2520
mp 347 1171 1171
intro 2522
intro 2523
mp 1045 1171 2524
intro 2525
dne 2526
mp 347 2521 2527
intro 2528
mp 1046 2529 1171
mp 2078 1171 2530
intro 2531
gen 2532
mp 1048 1171 2533
intro 2534
dne 2535
mp 2071 1171 2536
intro 2537
gen 2538
mp 1051 1171 2539
intro 2540
dne 2541
intro 2542
gen 2543
gen 2544
gen 2545
mp 1114 2070 2546
intro 2547
= 5 51
= 17 51
= 708 2166
imp 2551 89
all 2552
imp 2553 89
+ 2171 127
= 112 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
= 7 2166
imp 2563 89
all 2564
imp 2565 89
+ 2171 5
= 112 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2566 2572
imp 2573 89
= 112 1
imp 2574 2575
imp 2562 2576
* 51 112
s 2578
= 169 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 17
= 127 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
= 7 2579
imp 2593 89
all 2594
imp 2595 89
+ 2584 5
= 127 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2604 104
imp 2592 2605
all 2606
= 658 612
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 610 2612
imp 2613 89
= 658 763
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 762 2619
imp 2620 89
imp 2621 104
imp 2614 2622
all 2623
all 2624
all 2625
spec 776 5 1171
spec 2626 1 2627
spec 774 0 2628
spec 2607 17 2629
spec 2577 51 2630
mp 1013 2631 1171
mp 347 2632 1171
intro 2633
mp 1013 1171 1171
intro 2635
intro 2636
mp 1015 1171 2637
intro 2638
dne 2639
mp 1013 2634 2640
intro 2641
mp 1001 1171 1171
intro 2643
intro 2644
mp 1015 1171 2645
intro 2646
dne 2647
mp 1001 2642 2648
intro 2649
mp 1016 1171 1171
intro 2651
intro 2652
mp 1018 1171 2653
intro 2654
dne 2655
mp 1016 2650 2656
intro 2657
mp 1018 1171 2524
intro 2659
dne 2660
mp 347 2658 2661
intro 2662
mp 1019 2663 1171
mp 2550 1171 2664
intro 2665
gen 2666
mp 1021 1171 2667
intro 2668
dne 2669
mp 2549 1171 2670
intro 2671
gen 2672
mp 1024 1171 2673
intro 2674
dne 2675
intro 2676
gen 2677
gen 2678
mp 1028 2548 2679
intro 2680
imp 1052 89
all 2682
imp 2683 89
imp 980 2684
all 2685
imp 1025 89
all 2687
imp 2688 89
ind 980
spec 2687 51 1171
spec 401 1 1171
mp 401 2691 2692
intro 2693
mp 2689 2690 2694
imp 1464 89
all 2696
imp 2697 89
* 1 17
spec 2696 2699 1171
* 112 658
s 2701
+ 2702 1
= 2703 1415
imp 2704 89
all 2705
imp 2706 89
+ 1420 2701
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2707 2713
imp 2714 89
imp 2715 89
imp 1412 2716
imp 2717 89
imp 2718 89
imp 347 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 1102 2727
* 112 665
s 2729
+ 2730 1
= 2731 948
imp 2732 89
all 2733
imp 2734 89
+ 953 2729
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 2743 89
imp 1996 2744
imp 2745 89
imp 2746 89
imp 347 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 1954 2755
all 2756
spec 976 17 1171
spec 2757 5 2758
spec 2728 1 2759
mp 934 2760 1171
mp 973 2700 2761
intro 2762
mp 2698 1171 2763
intro 2764
gen 2765
mp 979 1171 2766
intro 2767
dne 2768
intro 2769
gen 2770
mp 2686 2695 2771
gen 2772
mp 982 2681 2773
intro 2774
* 127 658
s 2776
+ 2777 1
= 2778 1415
imp 2779 89
all 2780
imp 2781 89
+ 1420 2776
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 89
imp 1412 2791
imp 2792 89
imp 2793 89
imp 347 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
* 277 665
s 2803
+ 2804 1
= 2805 1560
imp 2806 89
all 2807
imp 2808 89
+ 1565 2803
= 17 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2809 2815
imp 2816 89
imp 2817 89
imp 1557 2818
imp 2819 89
imp 2820 89
imp 347 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
= 7 535
imp 2830 89
all 2831
imp 2832 89
* 1 535
+ 2834 5
= 658 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 366
imp 1554 2843
all 2844
all 2845
imp 2846 89
imp 2817 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 674 366
imp 1657 2855
all 2856
all 2857
imp 2858 89
imp 1676 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
* 17 127
= 869 838
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 835 2873
imp 2874 89
imp 2875 366
imp 829 2876
all 2877
all 2878
imp 2879 89
imp 825 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
all 2888
all 2889
spec 861 5 1171
spec 2890 1 2891
spec 859 457 2892
spec 2867 2868 2893
* 658 836
s 2895
+ 2896 1
= 2897 1663
imp 2898 89
all 2899
imp 2900 89
+ 1668 2895
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 2909 89
imp 1660 2910
imp 2911 89
imp 2912 89
imp 347 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
s 1270
= 169 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 1361
all 2927
all 2928
* 665 869
s 2930
+ 2931 1
s 1550
* 2933 5
s 2934
= 2932 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 2930
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
imp 2948 89
imp 2929 2949
imp 2950 89
imp 2951 89
imp 347 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
= 112 340
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 338 2965
imp 2966 89
= 277 1278
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 1277 2972
imp 2973 89
imp 2102 2974
imp 1657 2975
all 2976
all 2977
= 112 2902
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2901 2983
imp 2984 89
imp 2985 89
imp 2978 2986
imp 2987 89
imp 2988 89
imp 2967 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
spec 2958 5 1171
spec 2992 1 1171
= 217 2579
imp 2997 89
all 2998
imp 2999 89
+ 2584 51
= 127 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 3000 3006
imp 3007 89
= 235 935
imp 3009 89
all 3010
imp 3011 89
= 235 1290
imp 3013 89
all 3014
imp 3015 89
* 51 127
s 3017
= 7 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 5
= 277 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
imp 3031 2574
imp 3016 3032
spec 2845 0 1171
spec 3033 51 3034
spec 406 277 1171
mp 3012 3035 3036
mp 3008 3037 1171
mp 347 1171 3038
= 5 665
imp 3040 89
* 370 277
s 3042
= 1194 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 1192
= 658 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
+ 370 1
= 3057 1550
imp 3058 89
all 3059
imp 3060 89
+ 2223 1
= 3062 1653
imp 3063 89
all 3064
imp 3065 89
* 2223 658
s 3067
= 7 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 5
= 665 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
* 2223 127
s 3082
= 7 3083
imp 3084 89
all 3085
imp 3086 89
* 1 3083
+ 3088 5
= 277 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3087 3094
imp 3095 89
imp 3081 3096
imp 3066 3097
* 1 836
imp 845 2842
imp 2926 3100
all 3101
spec 3102 6 1171
spec 3098 3099 3103
= 3062 6
imp 3105 89
all 3106
imp 3107 89
imp 2278 3108
spec 175 6 1171
spec 3109 665 3110
mp 1191 3111 1171
mp 3061 3104 3112
= 811 869
imp 3114 89
all 3115
imp 3116 89
* 457 658
s 3118
= 7 3119
imp 3120 89
all 3121
imp 3122 89
* 1 3119
+ 3124 5
= 665 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3123 3130
imp 3131 89
= 1273 3068
imp 3133 89
all 3134
imp 3135 89
+ 3073 1271
= 665 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3136 3142
imp 3143 89
imp 3132 3144
imp 3117 3145
* 370 665
s 3147
= 1348 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 1346
= 836 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
imp 845 3161
imp 1692 3162
all 3163
spec 3164 5 1171
spec 3146 1 3165
mp 1191 3166 1171
all 3102
s 1345
= 169 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 879
all 3174
all 3175
= 811 1653
imp 3177 89
all 3178
imp 3179 89
imp 770 3132
imp 3180 3181
imp 3176 3182
s 1743
= 169 3184
imp 3185 89
all 3186
imp 3187 89
* 168 869
s 3189
= 7 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 5
= 1270 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
imp 3203 845
imp 3188 3204
all 3205
all 3206
imp 2842 845
imp 2926 3208
imp 3207 3209
all 3210
* 168 1270
s 3212
= 7 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 5
= 1345 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
imp 3226 878
imp 657 3227
all 3228
all 3229
imp 674 878
imp 886 3231
imp 3230 3232
all 3233
all 3234
* 168 1345
s 3236
= 7 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 5
= 1743 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
= 1270 667
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 664 3255
imp 3256 89
imp 3250 3257
imp 657 3258
all 3259
all 3260
= 836 789
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 787 3266
imp 3267 89
imp 3268 3203
imp 886 3269
imp 3261 3270
all 3271
all 3272
all 3273
* 168 1743
s 3275
= 7 3276
imp 3277 89
all 3278
imp 3279 89
v n13
* 1 3276
+ 3282 5
= 3281 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3280 3288
imp 3289 89
imp 3290 674
imp 657 3291
all 3292
all 3293
imp 893 3226
imp 886 3295
imp 3294 3296
all 3297
all 3298
all 3299
all 3300
v n14
= 3302 871
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 868 3307
imp 3308 89
imp 3309 674
imp 657 3310
all 3311
all 3312
= 1743 667
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 664 3318
imp 3319 89
imp 893 3320
imp 886 3321
imp 3313 3322
all 3323
all 3324
all 3325
all 3326
all 3327
spec 902 277 1171
spec 3328 127 3329
spec 3301 112 3330
spec 3274 17 3331
spec 3235 1290 3332
spec 3211 5 3333
spec 3183 1 3334
mp 3168 3335 1171
mp 1554 3336 1171
mp 366 3337 1171
mp 2842 3167 3338
mp 3056 3113 3339
intro 3340
= 25 836
imp 3342 89
all 3343
imp 3344 89
imp 1263 89
imp 3346 2278
imp 121 3347
spec 210 5 1171
spec 3348 665 3349
= 811 6
imp 3351 89
all 3352
imp 3353 89
imp 3354 121
spec 430 5 1171
spec 3355 665 3356
mp 1554 3357 1171
mp 3345 3350 3358
mp 3041 3359 1171
mp 1191 3341 3360
mp 1206 1171 3361
intro 3362
* 17 1270
s 3364
+ 3365 1
s 6
* 3367 127
s 3368
= 3366 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 3364
= 277 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
subst 257 5 665 1171 2040
s 1653
* 3384 127
s 3385
= 1273 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 1271
= 277 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
* 1550 112
s 3400
= 7 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 5
= 127 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
+ 1290 1
= 3415 3401
imp 3416 89
all 3417
imp 3418 89
+ 3406 665
= 127 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
+ 1550 1
* 1653 127
s 3429
= 3428 3430
imp 3431 89
all 3432
imp 3433 89
* 1 3430
+ 3435 836
= 277 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3434 3441
imp 3442 89
= 7 3430
imp 3444 89
all 3445
imp 3446 89
+ 3435 5
= 277 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
= 665 1
imp 3455 3456
imp 3443 3457
* 2922 277
s 3459
= 169 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 17
= 658 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
= 7 3460
imp 3474 89
all 3475
imp 3476 89
+ 3465 5
= 658 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3477 3483
imp 3484 89
imp 3485 104
imp 3473 3486
all 3487
= 169 3119
imp 3489 89
all 3490
imp 3491 89
+ 3124 17
= 665 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3492 3498
imp 3499 89
imp 3132 104
imp 3500 3501
all 3502
all 3503
= 836 612
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 610 3509
imp 3510 89
= 836 763
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 762 3516
imp 3517 89
imp 3518 104
imp 3511 3519
all 3520
all 3521
all 3522
spec 776 112 1171
spec 3523 17 3524
spec 3504 665 3525
spec 3488 658 3526
spec 3458 1 3527
* 1550 277
s 3529
= 3415 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 665
= 658 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
= 3428 1550
imp 3544 89
all 3545
imp 3546 89
+ 1653 1
= 3548 1653
imp 3549 89
all 3550
imp 3551 89
* 1653 658
s 3553
= 7 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 5
= 665 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
imp 3567 3455
imp 3552 3568
spec 3102 665 1171
spec 3569 658 3570
spec 92 1290 1171
mp 3547 3571 3572
mp 3543 3573 1171
mp 3427 3528 3574
= 169 575
imp 3576 89
all 3577
imp 3578 89
* 1 575
+ 3580 17
= 277 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
subst 3588 5 665 1171 1171
mp 3414 3575 3589
subst 3399 658 1 3590 1171
subst 3382 665 5 3383 3591
mp 1206 1171 3592
intro 3593
mp 3041 3363 3594
intro 3595
dne 3596
intro 3597
intro 3598
gen 3599
gen 3600
mp 1557 1171 3601
mp 2817 3602 1171
intro 3603
mp 2820 3039 3604
intro 3605
mp 2823 2996 3606
intro 3607
mp 2994 2995 3608
intro 3609
intro 3610
mp 2846 1171 1171
intro 3612
intro 3613
mp 2848 1171 3614
intro 3615
dne 3616
mp 2846 3611 3617
intro 3618
mp 2817 1171 1171
intro 3620
intro 3621
mp 2848 1171 3622
intro 3623
dne 3624
mp 2817 3619 3625
intro 3626
mp 2849 3627 1171
mp 2960 1171 3628
intro 3629
gen 3630
mp 2851 1171 3631
intro 3632
dne 3633
mp 2921 1171 3634
intro 3635
gen 3636
mp 2854 2894 3637
intro 3638
dne 3639
intro 3640
mp 825 1171 1171
intro 3642
intro 3643
mp 924 1171 3644
intro 3645
dne 3646
mp 825 3641 3647
intro 3648
mp 922 1171 1171
intro 3650
intro 3651
mp 924 1171 3652
intro 3653
dne 3654
mp 922 3649 3655
intro 3656
mp 925 1171 1171
intro 3658
intro 3659
mp 927 1171 3660
intro 3661
dne 3662
mp 925 3657 3663
intro 3664
mp 927 1171 2524
intro 3666
dne 3667
mp 347 3665 3668
intro 3669
mp 928 3670 1171
mp 2829 1171 3671
intro 3672
gen 3673
mp 930 1171 3674
intro 3675
dne 3676
mp 2802 1171 3677
intro 3678
gen 3679
mp 933 1171 3680
intro 3681
dne 3682
intro 3683
gen 3684
gen 3685
gen 3686
mp 977 2775 3687
intro 3688
* 457 665
s 3690
= 7 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 5
= 836 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
imp 3704 89
all 3705
imp 878 89
all 3707
imp 3708 89
= 1270 359
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 357 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
all 3719
spec 494 658 1171
spec 3720 277 3721
spec 3709 5 3722
= 169 3691
imp 3724 89
all 3725
imp 3726 89
+ 3696 17
= 836 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
* 707 836
s 3736
= 7 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 5
= 869 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
* 707 658
s 3751
= 169 3752
imp 3753 89
all 3754
imp 3755 89
* 1 3752
+ 3757 17
= 665 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3756 3763
imp 3764 89
= 7 3752
imp 3766 89
all 3767
imp 3768 89
+ 3757 5
= 665 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 3777 104
imp 3765 3778
* 709 665
s 3780
= 169 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 17
= 836 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
= 7 3781
imp 3795 89
all 3796
imp 3797 89
+ 3786 5
= 836 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
imp 3806 104
imp 3794 3807
all 3808
* 457 836
s 3810
= 169 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 17
= 869 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
= 7 3811
imp 3825 89
all 3826
imp 3827 89
+ 3816 5
= 869 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 104
imp 3824 3837
all 3838
all 3839
= 1270 612
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 610 3845
imp 3846 89
= 1270 763
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 762 3852
imp 3853 89
imp 3854 104
imp 3847 3855
all 3856
all 3857
all 3858
spec 776 277 1171
spec 3859 127 3860
spec 3840 17 3861
spec 3809 1 3862
spec 3779 5 3863
= 811 127
imp 3865 89
all 3866
imp 3867 89
= 708 277
imp 3869 89
all 3870
imp 3871 89
imp 3750 3777
imp 3872 3873
imp 829 3204
all 3875
spec 3876 17 1171
spec 3874 1 3877
mp 3868 3878 1171
mp 3704 3879 1171
mp 2222 3864 3880
mp 2411 3881 1171
subst 3750 1 5 3882 1171
mp 3735 1171 3883
intro 3884
gen 3885
mp 3706 3723 3886
intro 3887
dne 3888
intro 3889
intro 3890
intro 3891
gen 3892
gen 3893
gen 3894
gen 3895
gen 3896
gen 3897
gen 3898
mp 903 3689 3899
intro 3900
imp 522 225
imp 239 3902
all 3903
+ 277 17
+ 3905 1
= 3906 5
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
imp 3913 89
imp 239 3914
imp 3915 89
imp 3916 89
all 3917
+ 658 112
+ 3919 1
= 3920 5
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 445 3925
imp 3926 89
imp 3927 89
imp 239 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
spec 455 113 1171
spec 3933 5 3934
imp 878 366
imp 1056 3936
all 3937
all 3938
imp 3939 89
imp 1135 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 845 796
imp 829 3949
all 3950
all 3951
imp 3952 89
all 3953
+ 277 1
= 3955 5
imp 3956 89
all 3957
imp 3958 89
= 8 277
imp 3960 89
all 3961
imp 3962 89
imp 3963 225
imp 239 3964
all 3965
+ 658 1
= 3967 5
imp 3968 89
all 3969
imp 3970 89
imp 878 796
imp 1056 3972
all 3973
all 3974
imp 3975 89
all 3976
imp 3977 89
imp 3971 3978
imp 3966 3979
imp 239 3980
= 2261 5
imp 3982 89
all 3983
imp 3984 89
imp 3203 796
imp 657 3986
all 3987
all 3988
imp 3989 89
all 3990
imp 3991 89
imp 3985 3992
imp 445 3993
imp 239 3994
all 3995
= 1345 667
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 664 4001
imp 4002 89
imp 4003 796
imp 657 4004
all 4005
all 4006
imp 4007 89
all 4008
imp 4009 89
imp 2274 4010
imp 445 4011
imp 239 4012
all 4013
all 4014
spec 809 127 1171
spec 4015 112 4016
spec 3996 17 4017
spec 3981 1 4018
mp 239 4019 1171
mp 3904 4020 1171
= 3955 3905
imp 4022 89
all 4023
imp 4024 89
= 3967 3919
imp 4026 89
all 4027
imp 4028 89
imp 3924 3971
imp 4029 4030
= 2261 17
imp 4032 89
all 4033
imp 4034 89
imp 108 3985
imp 4035 4036
all 4037
+ 127 5
spec 125 127 1171
spec 4038 4039 4040
spec 4031 1 4041
= 4039 4039
spec 4023 5 1171
refl 4039
law 4045
mp 4043 4044 4046
intro 4047
mp 4025 4042 4048
mp 3910 4049 1171
mp 3959 4021 4050
imp 3203 366
imp 1191 4052
all 4053
all 4054
imp 4055 89
imp 1226 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
* 709 112
s 4065
= 708 4066
imp 4067 89
all 4068
imp 4069 89
* 1 4066
+ 4071 127
= 5 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4070 4077
imp 4078 89
= 127 2835
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 2833 4084
imp 4085 89
= 112 2835
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 2833 4091
imp 4092 89
imp 4086 4093
imp 1056 4094
all 4095
all 4096
imp 4097 89
imp 4079 4098
imp 4099 89
imp 4100 89
all 4101
imp 3963 256
imp 239 4103
all 4104
= 8 658
imp 4106 89
all 4107
imp 4108 89
imp 4109 307
imp 239 4110
all 4111
* 935 127
s 4113
= 169 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 17
= 5 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
= 277 667
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 664 4132
imp 4133 89
imp 4134 681
imp 1191 4135
all 4136
all 4137
imp 4138 89
imp 4127 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 442 4144
imp 4112 4145
imp 643 4146
imp 442 281
imp 239 4148
all 4149
= 5 2404
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 2403 4155
imp 4156 89
= 658 838
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 835 4162
imp 4163 89
= 112 838
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 835 4169
imp 4170 89
imp 4164 4171
imp 657 4172
all 4173
all 4174
imp 4175 89
imp 4157 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 522 4181
imp 4150 4182
imp 518 4183
all 4184
spec 697 1 1171
spec 696 5 4186
spec 4185 112 4187
spec 4147 17 4188
mp 292 4189 1171
mp 4105 4190 1171
= 3920 17
imp 4192 89
all 4193
imp 4194 89
= 113 3919
imp 4196 89
all 4197
imp 4198 89
+ 665 127
= 128 4200
imp 4201 89
all 4202
imp 4203 89
+ 4200 1
= 4205 5
imp 4206 89
all 4207
imp 4208 89
imp 4209 781
imp 4204 4210
= 3955 17
imp 4212 89
all 4213
imp 4214 89
imp 108 3959
imp 4215 4216
all 4217
spec 125 17 1171
spec 4218 3905 4219
spec 4211 5 4220
+ 17 277
= 4222 3905
spec 4197 277 1171
+ 1 112
= 113 4225
spec 15 17 1171
spec 4226 277 4227
mp 4223 4224 4228
intro 4229
mp 4199 4221 4230
mp 4195 4231 1171
mp 117 4191 4232
= 2445 1292
imp 4234 89
all 4235
imp 4236 89
+ 1297 658
= 17 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4237 4243
imp 4244 89
imp 3226 366
imp 1269 4246
all 4247
all 4248
imp 4249 89
imp 4245 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
spec 4256 1 1171
imp 878 4093
imp 1056 4260
all 4261
all 4262
imp 4263 89
imp 4079 4264
imp 4265 89
spec 4059 17 1171
mp 4079 1171 1171
= 277 3125
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 3123 4273
imp 4274 89
= 127 3125
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 3123 4280
imp 4281 89
imp 4275 4282
imp 2269 4283
= 277 838
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 835 4289
imp 4290 89
imp 4164 4291
imp 1269 4292
all 4293
spec 4294 5 1171
spec 4284 1 4295
mp 1056 4296 1171
* 457 869
s 4298
= 7 4299
imp 4300 89
all 4301
imp 4302 89
* 1 4299
+ 4304 5
= 1270 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4303 4310
imp 4311 89
imp 4312 4275
imp 2269 4313
imp 3226 4164
imp 1269 4315
all 4316
spec 4317 5 1171
spec 4314 1 4318
mp 1056 4319 1171
mp 878 4320 1171
mp 4086 4297 4321
intro 4322
intro 4323
gen 4324
gen 4325
mp 4263 4268 4326
intro 4327
mp 4266 4267 4328
intro 4329
mp 4061 4259 4330
intro 4331
intro 4332
mp 4097 1171 1171
intro 4334
intro 4335
mp 4099 1171 4336
intro 4337
dne 4338
mp 4097 4333 4339
intro 4340
intro 4268
intro 4342
mp 4099 1171 4343
intro 4344
dne 4345
mp 4079 4341 4346
intro 4347
mp 4100 4348 1171
mp 4258 1171 4349
intro 4350
gen 4351
mp 4102 4233 4352
intro 4353
dne 4354
mp 4064 1171 4355
intro 4356
gen 4357
mp 3954 4051 4358
intro 4359
dne 4360
intro 4361
mp 3910 1171 1171
intro 4363
intro 4364
mp 3912 1171 4365
intro 4366
dne 4367
mp 3910 4362 4368
intro 4369
mp 3904 1171 1171
intro 4371
intro 4372
mp 3912 1171 4373
intro 4374
dne 4375
mp 3904 4370 4376
intro 4377
mp 3913 1171 1171
intro 4379
intro 4380
mp 3915 1171 4381
intro 4382
dne 4383
mp 3913 4378 4384
intro 4385
mp 239 1171 1171
intro 4387
intro 4388
mp 3915 1171 4389
intro 4390
dne 4391
mp 239 4386 4392
intro 4393
mp 3916 4394 1171
mp 3948 1171 4395
intro 4396
gen 4397
mp 3918 3935 4398
intro 4399
dne 4400
gen 4401
gen 4402
gen 4403
gen 4404
mp 862 3901 4405
intro 4406
= 169 127
imp 4408 89
all 4409
imp 4410 89
imp 845 4093
imp 4411 4412
all 4413
all 4414
imp 4415 89
all 4416
imp 4417 89
imp 442 4418
all 4419
= 25 17
imp 4421 89
all 4422
imp 4423 89
spec 4419 5 1171
spec 92 5 1171
mp 4424 4425 4426
intro 4427
= 169 707
imp 4429 89
all 4430
imp 4431 89
imp 4432 4412
all 4433
all 4434
imp 4435 89
all 4436
imp 4437 89
imp 573 4438
imp 4419 4439
all 4440
= 2 17
imp 4442 89
all 4443
imp 4444 89
imp 351 797
all 4446
all 4447
imp 4448 89
all 4449
imp 4450 89
imp 4445 4451
ind 4419
= 0 359
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 357 4458
imp 4459 89
imp 2842 4460
imp 351 4461
all 4462
all 4463
spec 4449 0 1171
= 169 17
imp 4466 89
all 4467
imp 4468 89
spec 181 5 1171
= 811 0
imp 4471 89
all 4472
imp 4473 89
imp 97 2278
imp 4474 4475
spec 2291 0 2292
spec 4476 5 4477
mp 351 4478 1171
spec 97 5 1171
mp 4445 4479 4480
mp 4469 4470 4481
intro 4482
dne 4483
intro 4484
intro 4485
gen 4486
gen 4487
mp 4464 4465 4488
intro 4489
intro 4490
mp 4452 4453 4491
mp 442 1171 1171
= 169 709
imp 4494 89
all 4495
imp 4496 89
imp 878 681
imp 4497 4498
all 4499
all 4500
imp 4501 89
all 4502
imp 4503 89
imp 3132 89
all 4505
imp 845 89
all 4507
imp 4508 89
= 869 359
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 357 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
all 4519
spec 494 277 1171
spec 4520 127 4521
spec 4509 5 4522
imp 3203 4171
imp 939 4524
all 4525
all 4526
imp 4527 89
all 4528
imp 4529 89
* 707 277
s 4531
= 169 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 17
= 5 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
imp 4291 4171
imp 829 4546
all 4547
all 4548
imp 4549 89
imp 4545 4550
imp 4551 89
imp 4552 89
all 4553
= 235 277
imp 4555 89
all 4556
imp 4557 89
= 59 658
imp 4559 89
all 4560
imp 4561 89
imp 3963 4562
imp 239 4563
all 4564
* 709 658
s 4566
= 169 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 17
= 5 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
= 658 871
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 868 4585
imp 4586 89
= 112 871
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 868 4592
imp 4593 89
imp 4587 4594
imp 1056 4595
all 4596
all 4597
imp 4598 89
imp 4580 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 3963 4604
imp 4565 4605
imp 4558 4606
= 235 658
imp 4608 89
all 4609
imp 4610 89
= 59 665
imp 4612 89
all 4613
imp 4614 89
imp 442 4615
imp 239 4616
all 4617
= 5 3728
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 3727 4623
imp 4624 89
= 665 3196
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 3194 4630
imp 4631 89
= 112 3196
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 3194 4637
imp 4638 89
imp 4632 4639
imp 657 4640
all 4641
all 4642
imp 4643 89
imp 4625 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4109 4649
imp 4618 4650
imp 4611 4651
all 4652
= 836 667
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 664 4658
imp 4659 89
imp 4660 681
imp 657 4661
all 4662
all 4663
imp 4664 89
imp 653 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 442 4670
imp 646 4671
imp 643 4672
all 4673
all 4674
spec 697 5 1171
spec 4675 112 4676
spec 4653 17 4677
spec 4607 1 4678
mp 518 4679 1171
= 8 665
imp 4681 89
all 4682
imp 4683 89
imp 4684 4562
imp 239 4685
spec 4686 1 1171
mp 239 4687 1171
= 128 658
imp 4689 89
all 4690
imp 4691 89
= 25 277
imp 4693 89
all 4694
imp 4695 89
imp 3959 108
imp 4696 4697
spec 125 1 1171
spec 124 112 4699
spec 4698 277 4700
mp 522 4701 1171
mp 4692 4702 1171
mp 4109 4688 4703
intro 4704
intro 4705
gen 4706
mp 525 4680 4707
= 2261 127
imp 4709 89
all 4710
imp 4711 89
imp 2274 108
imp 3345 4713
spec 124 658 4699
spec 4714 112 4715
* 707 665
s 4717
= 7 4718
imp 4719 89
all 4720
imp 4721 89
* 1 4718
+ 4723 5
= 836 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
= 8 836
imp 4732 89
all 4733
imp 4734 89
imp 4731 4735
= 8 869
imp 4737 89
all 4738
imp 4739 89
imp 878 4740
all 4741
= 8 1270
imp 4743 89
all 4744
imp 4745 89
imp 3716 4746
all 4747
all 4748
spec 702 658 1171
spec 4749 277 4750
spec 4742 17 4751
spec 4736 1 4752
mp 3132 4753 1171
mp 4684 4716 4754
mp 4712 4755 1171
mp 522 4708 4756
imp 3226 4594
imp 1409 4758
all 4759
all 4760
imp 4761 89
all 4762
imp 4763 89
spec 4762 1 1171
= 5 277
imp 4766 89
= 811 665
imp 4768 89
all 4769
imp 4770 89
= 658 3829
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 3828 4776
imp 4777 89
= 127 3829
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 3828 4783
imp 4784 89
imp 4778 4785
imp 4771 4786
= 277 3196
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 3194 4792
imp 4793 89
imp 4632 4794
imp 1191 4795
all 4796
spec 4797 5 1171
spec 4787 1 4798
mp 829 4799 1171
* 457 1270
s 4801
= 7 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 5
= 1345 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
imp 4815 4778
imp 4771 4816
imp 3250 4632
imp 1191 4818
all 4819
spec 4820 5 1171
spec 4817 1 4821
mp 829 4822 1171
mp 3203 4823 1171
mp 4291 4800 4824
intro 4825
= 25 658
imp 4827 89
all 4828
imp 4829 89
spec 3348 277 3349
spec 3355 277 3356
mp 939 4832 1171
mp 4830 4831 4833
mp 4767 4834 1171
mp 829 4826 4835
mp 4171 1171 4836
intro 4837
* 6 836
s 4839
= 169 4840
imp 4841 89
all 4842
imp 4843 89
* 1 4840
+ 4845 17
= 127 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4844 4851
imp 4852 89
subst 257 5 277 1171 2040
* 935 869
s 4855
= 7 4856
imp 4857 89
all 4858
imp 4859 89
* 1 4856
+ 4861 5
= 1270 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4860 4867
imp 4868 89
* 1290 836
s 4870
= 7 4871
imp 4872 89
all 4873
imp 4874 89
* 1 4871
+ 4876 5
= 127 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4875 4882
imp 4883 89
= 708 4856
imp 4885 89
all 4886
imp 4887 89
+ 4861 127
= 1270 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4888 4894
imp 4895 89
* 1290 1270
s 4897
= 1211 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 277
= 1345 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
= 7 4898
imp 4912 89
all 4913
imp 4914 89
+ 4903 5
= 1345 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 4923 1788
imp 4911 4924
* 1550 1345
s 4926
= 169 4927
imp 4928 89
all 4929
imp 4930 89
* 1 4927
+ 4932 17
= 1743 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4931 4938
imp 4939 89
= 7 4927
imp 4941 89
all 4942
imp 4943 89
+ 4932 5
= 1743 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 4952 104
imp 4940 4953
all 4954
* 457 1743
s 4956
= 169 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 17
= 3281 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
= 7 4957
imp 4971 89
all 4972
imp 4973 89
+ 4962 5
= 3281 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4974 4980
imp 4981 89
imp 4982 104
imp 4970 4983
all 4984
all 4985
= 3302 612
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 610 4991
imp 4992 89
= 3302 763
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 762 4998
imp 4999 89
imp 5000 104
imp 4993 5001
all 5002
all 5003
all 5004
spec 776 869 1171
spec 5005 836 5006
spec 4986 277 5007
spec 4955 112 5008
spec 4925 1 5009
mp 4896 5010 1171
mp 4869 5011 1171
subst 4884 112 1 5012 1171
intro 5013
* 6 1270
s 5015
= 169 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 17
= 1345 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
= 1 658
refl 277
law 5031
subst 5030 277 5 4854 5032
subst 5029 5 277 5033 1171
mp 4869 5014 5034
subst 4853 277 5 4854 5035
mp 4171 1171 5036
intro 5037
mp 4767 4838 5038
intro 5039
dne 5040
intro 5041
intro 5042
gen 5043
gen 5044
mp 4527 4765 5045
intro 5046
intro 5047
mp 4549 1171 1171
intro 5049
intro 5050
mp 4551 1171 5051
intro 5052
dne 5053
mp 4549 5048 5054
intro 5055
mp 4545 1171 1171
intro 5057
intro 5058
mp 4551 1171 5059
intro 5060
dne 5061
mp 4545 5056 5062
intro 5063
mp 4552 5064 1171
mp 4764 1171 5065
intro 5066
gen 5067
mp 4554 4757 5068
intro 5069
dne 5070
mp 4530 1171 5071
intro 5072
gen 5073
mp 4506 4523 5074
intro 5075
dne 5076
mp 4504 1171 5077
intro 5078
gen 5079
mp 4417 4493 5080
intro 5081
dne 5082
intro 5083
= 25 168
imp 5085 89
all 5086
imp 5087 89
imp 186 108
imp 5088 5089
spec 124 193 4699
spec 5090 17 5091
spec 102 1 1171
mp 102 5092 5093
mp 573 5094 1171
mp 442 5084 5095
intro 5096
intro 5097
gen 5098
mp 4441 4492 5099
mp 4420 4428 5100
intro 5101
intro 5102
intro 5103
gen 5104
gen 5105
gen 5106
gen 5107
mp 810 4407 5108
intro 5109
+ 620 5
= 5111 277
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 762 5116
imp 5117 89
+ 620 17
= 5119 277
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 610 5124
imp 5125 89
= 811 4532
imp 5127 89
all 5128
imp 5129 89
* 4532 1
+ 5131 112
= 5132 658
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
= 7 4532
imp 5140 89
all 5141
imp 5142 89
+ 5131 5
= 5144 658
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5143 5149
imp 5150 89
imp 5151 1263
imp 5139 5152
* 4567 1
+ 5154 17
= 5155 665
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 4571 5160
imp 5161 89
= 7 4567
imp 5163 89
all 5164
imp 5165 89
+ 5154 5
= 5167 665
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5166 5172
imp 5173 89
imp 5174 104
imp 5162 5175
all 5176
= 733 836
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 732 5182
imp 5183 89
= 463 836
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 461 5189
imp 5190 89
imp 5191 104
imp 5184 5192
all 5193
all 5194
spec 752 127 1171
spec 5195 352 5196
spec 5177 5 5197
spec 5153 1 5198
+ 4537 5
= 658 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5143 5205
imp 5206 89
imp 5207 5151
* 660 1
+ 5209 5
= 5210 665
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 664 5215
imp 5216 89
imp 674 5217
all 5218
= 836 359
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 357 5224
imp 5225 89
= 477 836
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 357 5231
imp 5232 89
imp 5226 5233
all 5234
all 5235
spec 757 127 1171
spec 5236 112 5237
spec 5219 17 5238
spec 5208 5 5239
mp 619 5240 1171
mp 5126 5199 5241
spec 5208 1 5239
mp 770 5243 1171
mp 5118 5242 5244
intro 5245
intro 5246
gen 5247
gen 5248
gen 5249
gen 5250
gen 5251
mp 777 5110 5252
intro 5253
mp 357 1171 1171
intro 5255
intro 5256
mp 365 1171 5257
intro 5258
dne 5259
mp 357 1171 5260
mp 363 1171 1171
intro 5262
intro 5263
mp 365 1171 5264
intro 5265
dne 5266
spec 5121 1 1171
* 578 5
+ 5269 17
= 5270 1
= 1 277
refl 127
law 5273
subst 5272 127 359 1171 5274
= 5270 42
= 620 611
spec 66 353 1171
spec 5277 1 5278
refl 477
law 5280
subst 5276 476 358 5279 5281
subst 5271 359 127 5275 5282
mp 478 5268 5283
intro 5284
mp 5123 1171 5285
intro 5286
gen 5287
mp 362 5267 5288
intro 5289
dne 5290
mp 481 5261 5291
intro 5292
intro 5293
gen 5294
gen 5295
gen 5296
gen 5297
mp 758 5254 5298
intro 5299
imp 719 89
all 5301
+ 714 17
= 715 5303
+ 1 127
= 5305 4225
= 127 112
imp 5306 5307
+ 1 277
= 5309 13
= 277 5
imp 5310 5311
all 5312
spec 46 112 1171
spec 5313 17 5314
spec 5308 714 5315
+ 2079 127
= 5317 1
= 658 1
* 709 1
+ 5320 112
+ 2079 112
= 5321 5322
imp 442 1263
imp 121 5324
spec 214 5 1171
spec 5325 1 5326
= 811 709
imp 5328 89
all 5329
imp 5330 89
= 708 935
imp 5332 89
all 5333
imp 5334 89
+ 1076 112
= 5336 658
+ 5320 127
= 5338 658
imp 5339 204
imp 5337 5340
imp 5335 5341
= 1211 1290
imp 5343 89
all 5344
imp 5345 89
+ 1212 127
= 5347 665
* 935 1
+ 5349 277
= 5350 665
imp 5351 204
imp 5348 5352
imp 5346 5353
all 5354
= 2445 1550
imp 5356 89
all 5357
imp 5358 89
+ 1291 277
= 5360 836
* 1290 1
+ 5362 17
= 5363 836
imp 5364 204
imp 5361 5365
imp 5359 5366
all 5367
all 5368
= 708 1653
imp 5370 89
all 5371
imp 5372 89
+ 1696 112
= 5374 869
* 1550 1
+ 5376 17
= 5377 869
imp 5378 204
imp 5375 5379
imp 5373 5380
all 5381
all 5382
all 5383
= 715 1270
= 718 1270
imp 5386 204
imp 5385 5387
imp 713 5388
all 5389
all 5390
all 5391
all 5392
spec 727 277 1171
spec 5393 127 5394
spec 5384 17 5395
spec 5369 112 5396
spec 5355 1 5397
spec 5342 5 5398
mp 5331 5399 1171
mp 719 5400 1171
mp 716 5401 1171
mp 108 5327 5402
= 1211 935
imp 5404 89
all 5405
imp 5406 89
= 5317 658
= 5321 658
imp 5409 442
imp 5408 5410
imp 5407 5411
= 2445 1290
imp 5413 89
all 5414
imp 5415 89
+ 1212 277
= 5417 665
+ 5349 127
= 5419 665
imp 5420 204
imp 5418 5421
imp 5416 5422
all 5423
= 3415 1550
imp 5425 89
all 5426
imp 5427 89
+ 1291 658
= 5429 836
imp 5430 5365
imp 5428 5431
all 5432
all 5433
spec 5384 112 5395
spec 5434 17 5435
spec 5424 5 5436
spec 5412 1 5437
mp 713 5438 1171
mp 716 5439 1171
mp 719 5440 1171
mp 204 5403 5441
subst 257 5 1 5442 2040
subst 228 1 5 5443 1533
refl 5303
law 5445
subst 5323 5 1 5444 5446
= 1 5336
refl 718
law 5449
subst 5448 718 277 1171 5450
subst 5319 718 5303 5447 5451
subst 5318 277 5303 5452 1171
mp 5304 5316 5453
mp 321 1171 5454
intro 5455
gen 5456
mp 5302 1171 5457
intro 5458
dne 5459
mp 37 1171 5460
intro 5461
gen 5462
mp 736 1171 5463
intro 5464
dne 5465
intro 5466
mp 744 1171 1171
intro 5468
intro 5469
mp 746 1171 5470
intro 5471
dne 5472
mp 744 5467 5473
intro 5474
mp 461 1171 1171
intro 5476
intro 5477
mp 746 1171 5478
intro 5479
dne 5480
mp 461 5475 5481
intro 5482
mp 747 5483 1171
intro 5484
mp 737 1171 1171
intro 5486
intro 5487
mp 739 1171 5488
intro 5489
dne 5490
mp 737 5485 5491
intro 5492
mp 732 1171 1171
intro 5494
intro 5495
mp 739 1171 5496
intro 5497
dne 5498
mp 732 5493 5499
intro 5500
mp 740 5501 1171
intro 5502
intro 5503
gen 5504
gen 5505
gen 5506
gen 5507
mp 753 5300 5508
intro 5509
s 5317
+ 5511 1
= 5512 5317
imp 5513 89
all 5514
imp 5515 89
spec 181 715 1171
+ 5336 1
= 5518 5317
imp 5519 89
all 5520
imp 5521 89
= 5512 5336
imp 5523 89
all 5524
imp 5525 89
+ 2450 277
s 5527
+ 5528 1
* 935 17
+ 5530 127
= 5529 5531
imp 5532 89
all 5533
imp 5534 89
+ 5531 1
= 5536 5
imp 5537 89
all 5538
imp 5539 89
= 5529 5
imp 5541 89
all 5542
imp 5543 89
imp 5540 5544
imp 5535 5545
* 1290 127
+ 5547 658
s 5548
+ 5549 1
= 5550 17
imp 5551 89
all 5552
imp 5553 89
= 5550 5
imp 5555 89
all 5556
imp 5557 89
imp 108 5558
imp 5554 5559
all 5560
s 715
spec 125 5562 1171
spec 5561 718 5563
spec 5546 715 5564
+ 2079 709
+ 5566 1
= 5567 5336
imp 5568 89
all 5569
imp 5570 89
= 5512 5566
imp 5572 89
all 5573
imp 5574 89
+ 2450 935
= 5529 5576
imp 5577 89
all 5578
imp 5579 89
+ 5576 1
= 5581 5
imp 5582 89
all 5583
imp 5584 89
imp 5585 5544
imp 5580 5586
+ 714 707
spec 5561 5588 5563
spec 5587 718 5589
+ 2079 707
+ 5591 1
= 5592 5566
imp 5593 89
all 5594
imp 5595 89
= 5512 5591
imp 5597 89
all 5598
imp 5599 89
+ 2450 709
= 5529 5601
imp 5602 89
all 5603
imp 5604 89
+ 5601 1
= 5606 5
imp 5607 89
all 5608
imp 5609 89
imp 5610 5544
imp 5605 5611
+ 714 457
spec 5561 5613 5563
spec 5612 5588 5614
= 5562 5613
= 5511 1
imp 5617 5544
spec 110 5562 1171
spec 5618 5613 5619
= 1 5591
addS 714 112
law 5622
refl 5613
law 5624
subst 5621 5613 5562 5623 5625
mp 5616 5620 5626
mp 5600 5615 5627
+ 2079 1
= 5629 2079
imp 5630 89
all 5631
imp 5632 89
+ 2450 1
= 5634 2450
imp 5635 89
all 5636
imp 5637 89
= 1211 5
imp 5639 89
all 5640
imp 5641 89
+ 2450 5
= 5606 5643
imp 5644 89
all 5645
imp 5646 89
imp 5642 5647
imp 5638 5648
+ 5547 1
= 5650 5547
imp 5651 89
all 5652
imp 5653 89
+ 5547 17
+ 5655 1
+ 5547 5
= 5656 5657
imp 5658 89
all 5659
imp 5660 89
imp 108 5661
imp 5654 5662
all 5663
+ 3529 1
= 5665 112
imp 5666 89
all 5667
imp 5668 89
+ 3529 17
+ 5670 1
= 5671 135
imp 5672 89
all 5673
imp 5674 89
imp 108 5675
imp 5669 5676
all 5677
all 5678
spec 144 714 1171
spec 5679 714 5680
spec 5664 457 5681
spec 5649 707 5682
spec 92 714 1171
mp 5633 5683 5684
mp 713 5685 1171
mp 5596 5628 5686
mp 5575 5590 5687
+ 1076 1
= 5689 5336
imp 5690 89
all 5691
imp 5692 89
= 5567 1076
imp 5694 89
all 5695
imp 5696 89
= 5581 5530
imp 5698 89
all 5699
imp 5700 89
+ 5530 1
= 5702 5
imp 5703 89
all 5704
imp 5705 89
imp 5706 5585
imp 5701 5707
+ 5547 1290
+ 5709 1
= 5710 17
imp 5711 89
all 5712
imp 5713 89
= 5710 5
imp 5715 89
all 5716
imp 5717 89
imp 108 5718
imp 5714 5719
all 5720
spec 125 5588 1171
spec 5721 717 5722
spec 5708 718 5723
* 709 168
+ 5725 1
= 5726 1076
imp 5727 89
all 5728
imp 5729 89
= 5567 5725
imp 5731 89
all 5732
imp 5733 89
* 935 457
= 5581 5735
imp 5736 89
all 5737
imp 5738 89
+ 5735 1
= 5740 5
imp 5741 89
all 5742
imp 5743 89
imp 5744 5585
imp 5739 5745
* 707 6
spec 5721 5747 5722
spec 5746 717 5748
= 5588 5747
= 5566 1
imp 5751 5585
spec 110 5588 1171
spec 5752 5747 5753
= 1 5725
mulS 707 5
law 5756
refl 5747
law 5758
subst 5755 5747 5588 5757 5759
mp 5750 5754 5760
mp 5734 5749 5761
= 5740 1212
imp 5763 89
all 5764
imp 5765 89
imp 2278 5766
imp 2449 5767
= 3415 1290
imp 5769 89
all 5770
imp 5771 89
* 1290 17
+ 5773 1
= 5774 1291
imp 5775 89
all 5776
imp 5777 89
imp 108 5778
imp 5772 5779
all 5780
= 3428 112
imp 5782 89
all 5783
imp 5784 89
* 1550 17
+ 5786 1
= 5787 148
imp 5788 89
all 5789
imp 5790 89
imp 108 5791
imp 5785 5792
all 5793
all 5794
spec 157 707 1171
spec 5795 707 5796
spec 5781 6 5797
spec 5768 1 5798
mp 2444 5799 2483
mp 186 5800 1171
mp 5730 5762 5801
mp 5697 5724 5802
= 718 718
spec 5691 17 1171
mp 5804 5805 5450
intro 5806
mp 5693 5803 5807
mp 5571 5688 5808
mp 5526 5565 5809
= 718 715
= 5336 1
imp 5812 5540
spec 110 718 1171
spec 5813 715 5814
= 1 5317
refl 715
law 5817
subst 5816 715 277 1171 5818
subst 5812 277 715 5819 1171
mp 5811 5815 5820
mp 5522 5810 5821
mp 5516 5517 5822
intro 5823
imp 204 89
spec 705 1 1171
spec 704 5 5826
mp 5825 5827 1171
mp 186 5824 5828
intro 5829
dne 5830
intro 5831
intro 5832
intro 5833
gen 5834
gen 5835
gen 5836
gen 5837
gen 5838
gen 5839
mp 728 5510 5840
intro 5841
spec 210 1 1171
spec 209 5 5843
imp 446 442
spec 206 5 1171
spec 5845 1 5846
mp 200 5847 1171
mp 204 5844 5848
imp 1263 121
spec 110 5 1171
spec 5850 1 5851
subst 228 1 5 1171 1533
mp 104 5852 5853
mp 108 1171 5854
intro 5855
mp 264 5849 5856
intro 5857
gen 5858
gen 5859
mp 706 5842 5860
intro 5861
+ 5 358
= 5863 127
spec 4694 358 1171
* 5 578
+ 17 5866
= 5867 1
= 25 42
spec 15 5 1171
spec 5869 358 5870
subst 5868 359 127 5275 5871
mp 5864 5865 5872
intro 5873
mp 4696 1171 5874
intro 5875
gen 5876
mp 362 5267 5877
intro 5878
dne 5879
intro 5880
gen 5881
gen 5882
gen 5883
gen 5884
mp 703 5862 5885
intro 5886
= 7 127
imp 5888 89
all 5889
imp 5890 89
* 6 277
s 5892
* 5893 1
* 4532 17
s 5895
= 5894 5896
imp 5897 89
all 5898
imp 5899 89
imp 5891 5900
all 5901
imp 5902 89
all 5903
imp 204 281
imp 239 5905
all 5906
* 6 658
s 5908
* 5909 1
* 3119 17
s 5911
= 5910 5912
imp 5913 89
all 5914
imp 5915 89
imp 573 5916
all 5917
imp 5918 89
all 5919
imp 5920 89
imp 5907 5921
imp 518 5922
spec 592 17 1171
spec 5923 5 5924
mp 643 5925 1171
mp 646 5926 1171
+ 4537 112
= 5 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5130 5933
imp 5934 89
imp 845 4171
imp 829 5936
all 5937
all 5938
imp 5939 89
imp 5935 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
s 5269
* 577 277
+ 5947 17
* 5946 5948
+ 277 5949
= 5950 612
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 610 5955
imp 5956 89
* 4567 112
s 5958
* 4566 665
+ 5960 127
* 5959 5961
+ 665 5962
= 5963 667
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 664 5968
imp 5969 89
imp 674 5970
imp 657 5971
all 5972
all 5973
imp 5974 89
imp 5957 5975
imp 5976 89
s 476
* 352 127
+ 5979 5
* 5978 5980
+ 127 5981
spec 5943 5982 1171
= 25 577
imp 5984 89
all 5985
imp 5986 89
imp 121 3354
spec 175 5 1171
spec 5988 352 5989
= 128 577
imp 5991 89
all 5992
imp 5993 89
= 25 127
imp 5995 89
all 5996
imp 5997 89
= 113 277
imp 5999 89
all 6000
imp 6001 89
imp 3959 121
imp 6002 6003
= 128 17
imp 6005 89
all 6006
imp 6007 89
imp 108 781
imp 6008 6009
all 6010
spec 125 5 1171
spec 6011 112 6012
spec 6004 352 6013
mp 5998 6014 1171
+ 3017 1
= 6016 577
imp 6017 89
all 6018
imp 6019 89
= 128 3017
imp 6021 89
all 6022
imp 6023 89
* 51 277
= 3955 6025
imp 6026 89
all 6027
imp 6028 89
+ 6025 1
= 6030 5
imp 6031 89
all 6032
imp 6033 89
imp 6034 3959
imp 6029 6035
= 3967 17
imp 6037 89
all 6038
imp 6039 89
imp 108 3971
imp 6040 6041
all 6042
spec 125 112 1171
spec 6043 2578 6044
spec 6036 352 6045
= 112 2578
imp 1788 3959
spec 110 112 1171
spec 6048 2578 6049
= 1 3017
spec 56 112 1171
refl 2578
law 6053
subst 6051 2578 112 6052 6054
mp 6047 6050 6055
mp 6024 6046 6056
= 128 127
imp 6058 89
all 6059
imp 6060 89
= 235 457
imp 6062 89
all 6063
imp 6064 89
= 235 707
imp 6066 89
all 6067
imp 6068 89
= 6030 714
imp 6070 89
all 6071
imp 6072 89
imp 3959 6073
imp 6069 6074
= 235 709
imp 6076 89
all 6077
imp 6078 89
+ 2165 1
= 6080 1076
imp 6081 89
all 6082
imp 6083 89
imp 108 6084
imp 6079 6085
all 6086
= 6080 148
imp 6088 89
all 6089
imp 6090 89
imp 108 6091
imp 643 6092
all 6093
all 6094
spec 157 51 1171
spec 6095 168 6096
spec 6087 112 6097
spec 6075 112 6098
spec 406 17 1171
mp 6065 6099 6100
spec 92 112 1171
mp 6061 6101 6102
mp 6020 6057 6103
mp 5994 6015 6104
mp 5987 5990 6105
mp 610 1171 6106
* 1 5980
+ 6108 127
* 6109 353
+ 6110 5
= 5982 6111
spec 5952 6109 1171
s 620
* 6114 5948
+ 277 6115
* 1 5948
+ 6117 277
* 6118 578
+ 6119 17
= 6116 6120
s 5131
* 4531 658
+ 6123 5
* 6122 6124
+ 658 6125
* 1 6124
+ 6127 658
* 6128 4532
+ 6129 5
= 6126 6130
all 6131
s 5154
* 4566 17
+ 6134 5
* 6133 6135
+ 17 6136
* 1 6135
+ 6138 17
* 6139 4567
+ 6140 5
= 6137 6141
all 6142
all 6143
spec 605 352 1171
spec 6144 127 6145
spec 6132 5 6146
spec 6121 1 6147
mp 6112 6113 6148
intro 6149
mp 5954 6107 6150
intro 6151
mp 5957 1171 6152
= 5209 5962
imp 6154 89
all 6155
imp 6156 89
* 3691 1
= 6158 5
imp 6159 89
all 6160
imp 6161 89
+ 836 5
= 6163 3728
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 3727 6168
imp 6169 89
imp 6162 6170
imp 3735 6171
+ 6123 112
* 5896 6173
= 169 3737
imp 6175 89
all 6176
imp 6177 89
+ 3742 17
= 869 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
* 3737 1
= 6187 5
imp 6188 89
all 6189
imp 6190 89
+ 869 5
= 6192 6179
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6178 6197
imp 6198 89
imp 6191 6199
imp 6186 6200
all 6201
= 169 4299
imp 6203 89
all 6204
imp 6205 89
+ 4304 17
= 1270 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
* 4299 1
= 6215 5
imp 6216 89
all 6217
imp 6218 89
+ 1270 5
= 6220 6207
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6206 6225
imp 6226 89
imp 6219 6227
imp 6214 6228
all 6229
all 6230
= 1345 612
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 610 6236
imp 6237 89
+ 1345 5
= 6239 612
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 610 6244
imp 6245 89
imp 624 6246
imp 6238 6247
all 6248
all 6249
all 6250
spec 638 658 1171
spec 6251 277 6252
spec 6231 5 6253
spec 6202 1 6254
spec 6172 6174 6255
mp 674 6256 1171
= 5209 5959
imp 6258 89
all 6259
imp 6260 89
* 935 665
s 6262
* 6263 127
s 6264
= 6158 6265
imp 6266 89
all 6267
imp 6268 89
* 6265 5
= 6158 6270
imp 6271 89
all 6272
imp 6273 89
imp 6269 6274
= 6187 17
imp 6276 89
all 6277
imp 6278 89
= 6187 69
imp 6280 89
all 6281
imp 6282 89
imp 6279 6283
all 6284
spec 427 5893 1171
spec 6285 5896 6286
spec 6275 6173 6287
= 7 658
imp 6289 89
all 6290
imp 6291 89
* 6 665
s 6293
* 6294 1
= 6295 6265
imp 6296 89
all 6297
imp 6298 89
imp 6292 6299
spec 6300 5 1171
mp 657 6301 1171
mp 6261 6288 6302
mp 6157 6257 6303
intro 6304
intro 6305
gen 6306
gen 6307
mp 5974 6153 6308
intro 6309
mp 5977 5983 6310
intro 6311
mp 5945 1171 6312
intro 6313
gen 6314
mp 5904 5927 6315
intro 6316
dne 6317
intro 6318
intro 6319
intro 6320
gen 6321
gen 6322
gen 6323
gen 6324
mp 698 5887 6325
intro 6326
mp 610 1171 1171
intro 6328
intro 6329
mp 618 1171 6330
intro 6331
dne 6332
mp 610 1171 6333
mp 616 1171 1171
intro 6335
intro 6336
mp 618 1171 6337
intro 6338
dne 6339
+ 658 17
= 6341 5928
imp 6342 89
all 6343
imp 6344 89
= 5131 17
imp 6346 89
all 6347
+ 665 112
+ 4572 127
= 6349 6350
imp 6351 89
all 6352
imp 6353 89
* 8 4532
+ 6355 112
= 6341 6356
spec 6352 8 1171
* 18 4567
+ 6359 127
= 4225 6360
* 5 4532
+ 6362 112
= 1 665
refl 658
law 6365
subst 6364 658 6363 1171 6366
* 17 4567
+ 6368 127
+ 6369 1
= 6370 6360
* 4567 5
= 1 6372
refl 5131
law 6374
subst 6373 5131 17 1171 6375
subst 308 17 5131 6376 1798
+ 6369 6372
= 6378 1
* 127 277
* 1 6380
* 5 6380
+ 367 112
+ 6382 6383
+ 5 6384
+ 1586 6385
+ 6381 6386
+ 1 6387
= 1 6360
= 6360 1
+ 6382 367
+ 5 6391
+ 1586 6392
+ 6381 6393
+ 1 6394
+ 6395 112
* 277 658
* 5 6397
* 17 6397
+ 6399 1789
+ 17 6400
+ 983 6401
+ 6398 6402
+ 5 6403
+ 6404 127
= 6405 1
+ 6394 112
+ 1 6407
+ 6403 127
+ 5 6409
= 6410 8
= 6409 1
+ 6393 112
+ 6381 6413
+ 6402 127
+ 6398 6415
+ 6398 1
= 6416 6417
= 6415 1
+ 6392 112
+ 1586 6420
+ 6401 127
+ 983 6422
+ 983 1
= 6423 6424
= 6422 1
+ 6391 112
+ 5 6427
+ 6400 127
+ 17 6429
= 6430 25
+ 6400 1
+ 1789 1
+ 6399 6433
= 6432 6434
* 658 665
* 112 6436
+ 6437 5
+ 6438 1
+ 6437 8
= 6439 6440
all 6441
spec 23 6382 1171
spec 6442 367 6443
spec 6435 112 6444
refl 6428
law 6446
subst 6431 6427 6384 6445 6447
+ 6401 1
+ 17 6432
= 6449 6450
+ 112 8
= 159 6452
all 6453
spec 23 5 1171
spec 6454 6391 6455
spec 6451 112 6456
subst 6426 6428 6385 6448 6457
refl 6421
law 6459
subst 6425 6420 6385 6458 6460
+ 6402 1
+ 983 6449
= 6462 6463
* 17 665
+ 6465 5
+ 6466 1
+ 6465 8
= 6467 6468
all 6469
spec 23 1586 1171
spec 6470 6392 6471
spec 6464 112 6472
subst 6419 6421 6386 6461 6473
refl 6414
law 6475
subst 6418 6413 6386 6474 6476
+ 6403 1
+ 6398 6462
= 6478 6479
* 17 6436
+ 6481 5
+ 6482 1
+ 6481 8
= 6483 6484
all 6485
spec 23 6381 1171
spec 6486 6393 6487
spec 6480 112 6488
subst 6412 6414 6387 6477 6489
refl 6408
law 6491
subst 6411 6407 6387 6490 6492
+ 6404 1
+ 5 6478
= 6494 6495
spec 23 1 1171
spec 22 6394 6497
spec 6496 112 6498
subst 6406 6408 6388 6493 6499
= 6360 5305
= 6359 1
+ 6380 277
+ 51 6503
* 13 6504
+ 5 17
+ 6397 658
+ 51 6507
* 6506 6508
= 6509 1
+ 6381 1586
+ 1 6511
+ 6512 6392
+ 6398 983
+ 5 6514
+ 6515 6401
= 6516 1
+ 6511 6392
+ 1 6518
+ 6514 6401
+ 5 6520
= 6521 8
+ 6514 1
+ 6398 6424
= 6523 6524
spec 6486 1586 6487
spec 6525 6392 6526
refl 6519
law 6528
subst 6522 6518 6394 6527 6529
+ 6515 1
+ 5 6523
= 6531 6532
spec 22 6511 6497
spec 6533 6392 6534
subst 6517 6519 6395 6530 6535
* 1 6504
* 5 6504
+ 6537 6538
* 5 6508
* 17 6508
+ 6540 6541
= 6542 1
+ 6512 6538
+ 6515 6541
= 6545 6531
= 6541 1
* 5 51
* 5 6503
+ 6548 6549
* 17 51
* 17 6507
+ 6551 6552
= 6553 1
+ 5 6549
+ 17 6552
= 6556 25
+ 6397 1
* 17 6558
+ 6399 70
= 6559 6560
* 112 8
+ 148 416
= 6562 6563
all 6564
spec 74 5 1171
spec 6565 6380 6566
spec 6561 277 6567
refl 6555
law 6569
subst 6557 6549 6391 6568 6570
+ 1 6552
= 6553 6572
spec 53 5 1171
refl 6550
law 6575
subst 6573 6548 5 6574 6576
subst 6554 6555 6392 6571 6577
* 17 235
+ 6551 70
= 6579 6580
spec 6565 51 6566
spec 6581 6503 6582
subst 6547 6550 6392 6578 6583
refl 6544
law 6585
subst 6546 6538 6392 6584 6586
+ 1 6541
= 6542 6588
= 6540 1
* 1 6503
+ 52 6591
* 5 6507
+ 6548 6593
= 6594 1
+ 1 6591
+ 5 6593
= 6597 8
* 5 6558
+ 6398 59
= 6599 6600
spec 74 1 1171
spec 73 6380 6602
spec 6601 277 6603
refl 6596
law 6605
subst 6598 6591 6511 6604 6606
+ 1 6593
= 6594 6608
spec 53 1 1171
refl 6592
law 6611
subst 6609 52 1 6610 6612
subst 6595 6596 6512 6607 6613
* 5 235
+ 6548 59
= 6615 6616
spec 73 51 6602
spec 6617 6503 6618
subst 6590 6592 6512 6614 6619
refl 6539
law 6621
subst 6589 6537 6512 6620 6622
subst 6543 6544 6513 6587 6623
* 6506 1
+ 59 70
= 6625 6626
spec 80 1 1171
spec 79 5 6628
spec 6627 6504 6629
subst 6510 6539 6513 6624 6630
subst 6510 6513 6395 6536 6631
* 13 4532
* 6506 4567
= 6634 6625
= 4567 1
+ 6503 51
+ 6507 51
= 6638 1
+ 51 277
+ 6380 6640
+ 6397 235
+ 51 6558
= 6642 6643
+ 6436 8
+ 6436 1
+ 5 6646
= 6645 6647
all 6648
spec 34 6380 1171
spec 6649 51 6650
spec 6644 277 6651
+ 277 51
+ 6380 6653
+ 658 51
+ 6397 6655
= 6656 6558
+ 1 658
= 3967 6658
spec 15 277 1171
spec 6659 51 6660
refl 6654
law 6662
subst 6657 6653 6640 6661 6663
+ 6507 1
+ 6397 3967
= 6665 6666
+ 6436 5
+ 6668 1
= 6669 6645
all 6670
spec 23 6380 1171
spec 6671 277 6672
spec 6667 51 6673
subst 6639 6654 6641 6664 6674
subst 6639 6641 6504 6652 6675
s 6503
= 1 6638
+ 6503 0
s 6679
+ 6507 0
s 6681
= 6682 193
add0 6503
law 6684
refl 6680
law 6686
subst 6683 6679 6503 6685 6687
addS 6503 0
law 6689
subst 6639 6680 6677 6688 6690
refl 6637
law 6692
subst 6678 6637 6677 6691 6693
= 4567 193
= 4566 1
+ 51 127
* 6697 277
* 6640 658
= 6699 1
+ 277 6380
spec 6659 6380 6660
+ 6025 6380
* 51 658
+ 6704 6397
+ 1 6397
= 6705 6706
spec 56 277 1171
refl 6703
law 6709
subst 6707 6025 277 6708 6710
* 6640 1
* 277 1
+ 55 6713
= 6712 6714
+ 51 5
* 6716 1
+ 55 59
= 6717 6718
all 6719
spec 80 51 1171
spec 6720 127 6721
spec 6715 277 6722
subst 6700 6703 6701 6711 6723
subst 6700 6701 6503 6702 6724
= 4566 1609
= 709 1
+ 127 51
= 3955 5309
spec 15 127 1171
spec 6729 51 6730
= 1 6653
= 6653 1
+ 127 0
s 6734
+ 277 0
s 6736
= 6737 193
add0 127
law 6739
refl 6735
law 6741
subst 6738 6734 127 6740 6742
addS 127 0
law 6744
subst 6733 6735 707 6743 6745
refl 6728
law 6747
subst 6732 6728 707 6746 6748
subst 6727 6728 6697 6731 6749
refl 4531
law 6751
subst 6726 707 6697 6750 6752
subst 6696 6698 6503 6725 6753
refl 4532
law 6755
subst 6695 4531 6503 6754 6756
subst 6636 6677 6637 6694 6757
subst 6636 6637 6504 6676 6758
refl 6633
law 6760
subst 6635 4532 6504 6759 6761
= 6359 4572
spec 5869 1 5870
refl 6355
law 6765
subst 6763 8 13 6764 6766
subst 6502 6633 6505 6762 6767
subst 6502 6505 6395 6632 6768
refl 6356
law 6770
subst 6501 6355 6395 6769 6771
subst 6390 6396 6388 6500 6772
subst 6389 6356 6388 6773 6771
+ 6385 6512
+ 1789 127
+ 6399 6776
+ 17 6777
+ 6778 6515
= 6779 1
+ 1586 6384
+ 6381 6781
+ 1 6782
+ 5 6783
+ 983 6777
+ 6398 6785
+ 5 6786
+ 17 6787
= 6788 1
+ 5 6782
+ 1 6790
+ 17 6786
+ 5 6792
= 6793 8
= 6792 1
+ 5 6781
+ 6381 6796
+ 17 6785
+ 6398 6798
= 6799 6417
+ 17 6424
+ 983 25
= 6801 6802
+ 5 113
= 6452 6804
all 6805
spec 34 5 1171
spec 6806 1586 6807
spec 6803 6384 6808
refl 6797
law 6810
subst 6800 6796 6386 6809 6811
+ 17 6417
+ 6398 25
= 6813 6814
spec 6806 6381 6807
spec 6815 6781 6816
subst 6795 6797 6387 6812 6817
refl 6791
law 6819
subst 6794 6790 6387 6818 6820
spec 6806 1 6807
spec 32 6782 6822
subst 6789 6791 6388 6821 6823
+ 6384 6512
+ 5 6825
+ 6777 6515
+ 17 6827
= 6828 25
= 6827 1
+ 1586 6383
+ 6381 6831
+ 1 6832
+ 6382 6833
+ 983 6776
+ 6398 6835
+ 5 6836
+ 6399 6837
= 6838 1
+ 6382 6832
+ 1 6840
+ 6399 6836
+ 5 6842
= 6843 8
= 6842 1
+ 6382 6831
+ 6381 6846
+ 6399 6835
+ 6398 6848
= 6849 6417
+ 6399 6424
+ 6399 1
+ 983 6852
= 6851 6853
+ 6437 1
+ 5 6855
= 6440 6856
all 6857
spec 34 6382 1171
spec 6858 1586 6859
spec 6854 6383 6860
refl 6847
law 6862
subst 6850 6846 6781 6861 6863
+ 6399 6417
+ 6398 6852
= 6865 6866
spec 6858 6381 6859
spec 6867 6831 6868
subst 6845 6847 6782 6864 6869
refl 6841
law 6871
subst 6844 6840 6782 6870 6872
+ 6399 8
+ 5 6852
= 6874 6875
spec 6858 1 6859
spec 6876 6832 6877
subst 6839 6841 6783 6873 6878
+ 6383 6512
+ 6382 6880
+ 6776 6515
+ 6399 6882
= 6883 6852
= 6882 1
+ 1586 112
+ 6381 6886
+ 1 6887
+ 367 6888
+ 983 127
+ 6398 6890
+ 5 6891
+ 1789 6892
= 6893 1
+ 367 6887
+ 1 6895
+ 1789 6891
+ 5 6897
= 6898 8
= 6897 1
+ 367 6886
+ 6381 6901
+ 1789 6890
+ 6398 6903
= 6904 6417
+ 1789 6424
+ 983 6433
= 6906 6907
+ 2729 8
+ 2729 1
+ 5 6910
= 6909 6911
all 6912
spec 34 367 1171
spec 6913 1586 6914
spec 6908 112 6915
refl 6902
law 6917
subst 6905 6901 6831 6916 6918
+ 1789 6417
+ 6398 6433
= 6920 6921
spec 6913 6381 6914
spec 6922 6886 6923
subst 6900 6902 6832 6919 6924
refl 6896
law 6926
subst 6899 6895 6832 6925 6927
+ 1789 8
+ 5 6433
= 6929 6930
spec 6913 1 6914
spec 6931 6887 6932
subst 6894 6896 6833 6928 6933
+ 112 6512
+ 367 6935
+ 127 6515
+ 1789 6937
= 6938 6433
= 6937 1
+ 112 6511
+ 1 6941
+ 127 6514
+ 5 6943
= 6944 8
= 6943 1
+ 112 1586
+ 6381 6947
+ 127 983
+ 6398 6949
= 6950 6417
= 128 5305
spec 15 112 1171
spec 6952 1586 6953
refl 6948
law 6955
subst 6951 6947 6886 6954 6956
+ 127 6417
+ 6398 128
= 6958 6959
+ 277 8
+ 5 3955
= 6961 6962
all 6963
spec 34 112 1171
spec 6964 6381 6965
spec 6960 1586 6966
subst 6946 6948 6887 6957 6967
refl 6942
law 6969
subst 6945 6941 6887 6968 6970
+ 127 8
+ 5 128
= 6972 6973
spec 6964 1 6965
spec 6974 6511 6975
subst 6940 6942 6888 6971 6976
refl 6936
law 6978
subst 6939 6935 6888 6977 6979
+ 6776 1
+ 1789 128
= 6981 6982
+ 2729 5
+ 6984 1
= 6985 6909
all 6986
spec 23 367 1171
spec 6987 112 6988
spec 6983 6512 6989
subst 6885 6936 6889 6980 6990
subst 6885 6889 6833 6934 6991
refl 6881
law 6993
subst 6884 6880 6833 6992 6994
+ 6777 1
+ 6399 6981
= 6996 6997
spec 6442 6383 6443
spec 6998 6512 6999
subst 6830 6881 6834 6995 7000
subst 6830 6834 6783 6879 7001
refl 6826
law 7003
subst 6829 6825 6783 7002 7004
+ 6778 1
+ 17 6996
= 7006 7007
spec 6454 6384 6455
spec 7008 6512 7009
subst 6780 6826 6784 7005 7010
subst 6780 6784 6388 6824 7011
+ 6385 5131
+ 6778 6372
= 7014 7006
= 6372 1
* 6504 1
* 6508 5
= 7018 1
* 6503 1
+ 55 7020
* 6507 5
+ 333 7022
= 7023 1
+ 1 7020
+ 5 7022
= 7026 8
= 7022 1
* 6380 1
+ 7029 6713
* 6397 5
* 658 5
+ 7031 7032
= 7033 1
+ 6381 6713
+ 6398 7032
= 7036 6417
* 658 1
= 7038 1609
spec 66 277 1171
spec 7039 1 7040
refl 7035
law 7042
subst 7037 6713 1586 7041 7043
+ 1 7032
= 7033 7045
= 7031 1
* 127 1586
* 277 983
= 7049 1
* 1543 277
* 367 1
* 5 6713
= 7052 7053
spec 86 1 1171
spec 85 127 7055
spec 7054 277 7056
* 127 1
* 7058 277
* 277 5
* 7060 658
= 7061 1609
= 6713 1586
spec 66 127 1171
spec 7063 1 7064
refl 7059
law 7066
subst 7062 7058 1543 7065 7067
= 1 7061
* 7060 1
* 277 59
= 7070 7071
* 7032 1
* 658 59
= 7073 7074
all 7075
spec 86 127 1171
spec 7076 1 7077
spec 7072 277 7078
subst 7069 7059 7048 7079 7067
subst 7050 7059 7051 7068 7080
subst 7050 7051 6381 7057 7081
* 127 6713
* 277 7032
= 7084 6713
refl 7083
law 7086
subst 7085 6713 1586 7041 7087
* 6397 1
* 277 7038
= 7089 7090
spec 7076 277 7077
spec 7091 1 7092
subst 7047 7083 7048 7088 7093
subst 7047 7048 6381 7082 7094
refl 7030
law 7096
subst 7046 7029 6381 7095 7097
subst 7034 7035 6511 7044 7098
* 6507 1
+ 7089 7038
= 7100 7101
* 6668 1
* 6436 1
+ 7104 59
= 7103 7105
all 7106
spec 80 6380 1171
spec 7107 277 7108
spec 7102 1 7109
subst 7028 7030 6511 7099 7110
refl 7025
law 7112
subst 7027 7020 6511 7111 7113
+ 1 7022
= 7023 7115
spec 56 1 1171
refl 7021
law 7118
subst 7116 55 1 7117 7119
subst 7024 7025 6512 7114 7120
* 6508 1
+ 55 7100
= 7122 7123
spec 6720 6503 6721
spec 7124 1 7125
subst 7019 7021 6512 7121 7126
= 6372 64
subst 7128 4532 6504 6759 6375
subst 7016 7017 6512 7127 7129
refl 7013
law 7131
subst 7015 5131 6512 7130 7132
+ 1 6372
= 6378 7134
= 6369 1
= 6369 5305
= 6368 1
= 6368 70
refl 6362
law 7140
subst 7139 4532 6504 6759 7141
subst 7138 6538 6392 6584 7142
refl 6363
law 7144
subst 7137 6362 6392 7143 7145
subst 7136 6420 6385 6458 7146
+ 6363 5131
refl 7148
law 7149
subst 7135 6363 6385 7147 7150
subst 6379 7013 6775 7133 7151
subst 6379 6775 6388 7012 7152
subst 6379 6388 6356 6774 7153
subst 6371 5131 17 6377 7154
subst 6361 6363 658 6367 7155
mp 6357 6358 7156
intro 7157
mp 6354 1171 7158
intro 7159
gen 7160
mp 6348 1171 7161
intro 7162
dne 7163
mp 6345 1171 7164
intro 7165
gen 7166
mp 615 6340 7167
intro 7168
dne 7169
mp 629 6334 7170
intro 7171
intro 7172
intro 7173
gen 7174
gen 7175
gen 7176
gen 7177
gen 7178
mp 639 6327 7179
intro 7180
* 127 112
+ 7182 17
* 812 7183
+ 112 7184
= 7185 1
* 5 112
* 1 7187
* 17 112
* 1 7189
* 112 112
* 17 7191
* 1 7192
+ 17 7189
+ 5 7194
+ 7193 7195
+ 7190 7196
+ 7188 7197
+ 64 7198
* 5 7183
+ 7200 112
* 7201 707
+ 7202 17
= 1 7203
= 7203 1
+ 7193 7194
+ 7190 7206
+ 7188 7207
+ 64 7208
+ 7209 5
* 5 17
* 5 2868
* 112 127
* 5 7213
* 127 127
* 112 7215
* 5 7216
+ 112 7213
+ 7217 7218
+ 7214 7219
+ 7212 7220
+ 7211 7221
+ 7222 17
= 7223 1
+ 7208 5
+ 64 7225
+ 7221 17
+ 7211 7227
+ 7211 1
= 7228 7229
= 7227 1
+ 7207 5
+ 7188 7232
+ 7220 17
+ 7212 7234
+ 7212 1
= 7235 7236
= 7234 1
+ 7206 5
+ 7190 7239
+ 7219 17
+ 7214 7241
+ 7214 1
= 7242 7243
= 7241 1
+ 7194 5
+ 7193 7246
+ 7218 17
+ 7217 7248
+ 7217 1
= 7249 7250
= 7248 1
+ 5 7189
+ 17 7253
+ 112 25
+ 17 113
= 7255 7256
all 6974
spec 34 17 1171
spec 7258 5 7259
spec 7257 7189 7260
+ 7189 5
+ 17 7262
+ 7213 17
+ 112 7264
= 7265 113
+ 7213 1
+ 1 7213
= 7267 7268
spec 15 7189 1171
spec 7269 5 7270
refl 7263
law 7272
subst 7266 7262 7253 7271 7273
+ 7218 1
+ 112 7267
= 7275 7276
+ 4039 1
= 7278 6972
all 7279
spec 23 17 1171
spec 7280 7189 7281
spec 7277 5 7282
subst 7252 7263 7254 7274 7283
subst 7252 7254 7195 7261 7284
refl 7247
law 7286
subst 7251 7246 7195 7285 7287
+ 7219 1
+ 7217 7275
= 7289 7290
* 277 277
* 127 7292
* 17 7293
+ 7294 5
+ 7295 1
+ 7294 8
= 7296 7297
all 7298
spec 23 7193 1171
spec 7299 7194 7300
spec 7291 5 7301
subst 7245 7247 7196 7288 7302
refl 7240
law 7304
subst 7244 7239 7196 7303 7305
+ 7220 1
+ 7214 7289
= 7307 7308
* 17 6380
+ 7310 5
+ 7311 1
+ 7310 8
= 7312 7313
all 7314
spec 23 7190 1171
spec 7315 7206 7316
spec 7309 5 7317
subst 7238 7240 7197 7306 7318
refl 7233
law 7320
subst 7237 7232 7197 7319 7321
+ 7221 1
+ 7212 7307
= 7323 7324
* 17 943
+ 7326 5
+ 7327 1
+ 7326 8
= 7328 7329
all 7330
spec 23 7188 1171
spec 7331 7207 7332
spec 7325 5 7333
subst 7231 7233 7198 7322 7334
refl 7226
law 7336
subst 7230 7225 7198 7335 7337
+ 7222 1
+ 7211 7323
= 7339 7340
+ 7262 1
+ 7189 8
= 7342 7343
all 7344
spec 23 64 1171
spec 7345 7208 7346
spec 7341 5 7347
subst 7224 7226 7199 7338 7348
= 7203 42
= 7202 1
+ 7190 17
+ 64 7352
+ 51 112
* 7353 7354
+ 7214 112
+ 7211 7356
* 7357 6697
= 7358 1
+ 64 7188
+ 7360 7207
+ 7211 7212
+ 7362 1
+ 7211 7236
= 7363 7364
spec 7345 7188 7346
spec 7365 7207 7366
* 64 7354
* 7352 7354
+ 7368 7369
* 7211 6697
* 7356 6697
+ 7371 7372
= 7373 1
+ 7360 7369
+ 7362 7372
= 7376 7363
= 7372 1
+ 7190 7193
+ 7379 7194
+ 7214 7217
+ 7381 1
+ 7214 7250
= 7382 7383
spec 7315 7193 7316
spec 7384 7194 7385
* 7190 7354
* 17 7354
+ 7387 7388
* 7214 6697
* 112 6697
+ 7390 7391
= 7392 1
+ 7379 7388
+ 7381 7391
= 7395 7382
= 7391 1
+ 6551 7189
* 112 51
+ 7399 7213
= 7400 7268
spec 53 17 1171
refl 7398
law 7403
subst 7401 6551 17 7402 7404
* 112 235
+ 7399 416
= 7406 7407
* 127 8
* 127 5
+ 7410 7058
= 7409 7411
all 7412
spec 74 17 1171
spec 7413 51 7414
spec 7408 112 7415
subst 7397 7398 7194 7405 7416
refl 7394
law 7418
subst 7396 7388 7194 7417 7419
+ 1 7391
= 7392 7421
= 7390 1
* 7190 51
* 7190 112
+ 7424 7425
* 7214 51
* 7214 127
+ 7427 7428
= 7429 1
+ 7190 7425
+ 7214 7428
= 7432 7243
= 7428 1
* 7189 112
* 1 7435
* 7213 127
* 5 7437
= 7438 59
* 7213 1
* 112 7058
= 7440 7441
* 7410 1
* 127 59
= 7443 7444
all 7445
spec 86 17 1171
spec 7446 112 7447
spec 7442 112 7448
refl 7436
law 7450
subst 7439 7435 7192 7449 7451
* 7214 1
* 5 7440
= 7453 7454
spec 85 7189 7055
spec 7455 112 7456
subst 7434 7436 7193 7452 7457
refl 7431
law 7459
subst 7433 7425 7193 7458 7460
+ 1 7428
= 7429 7462
spec 53 7190 1171
refl 7426
law 7465
subst 7463 7424 7190 7464 7466
subst 7430 7431 7379 7461 7467
* 7214 235
+ 7427 7453
= 7469 7470
* 7310 8
* 7310 5
* 7310 1
+ 7473 7474
= 7472 7475
all 7476
spec 74 7190 1171
spec 7477 51 7478
spec 7471 112 7479
subst 7423 7426 7379 7468 7480
refl 7389
law 7482
subst 7422 7387 7379 7481 7483
subst 7393 7394 7380 7420 7484
* 7356 1
+ 7453 416
= 7486 7487
* 7311 1
+ 7474 59
= 7489 7490
all 7491
spec 80 7190 1171
spec 7492 17 7493
spec 7488 7354 7494
subst 7378 7389 7380 7485 7495
subst 7378 7380 7207 7386 7496
refl 7375
law 7498
subst 7377 7369 7207 7497 7499
+ 1 7372
= 7373 7501
= 7371 1
* 64 51
* 64 112
+ 7504 7505
* 7211 51
* 7211 127
+ 7507 7508
= 7509 1
+ 64 7505
+ 7211 7508
= 7512 7229
* 7211 1
* 5 70
= 7514 7515
spec 85 5 7055
spec 7516 112 7517
refl 7511
law 7519
subst 7513 7505 7188 7518 7520
+ 1 7508
= 7509 7522
spec 53 64 1171
refl 7506
law 7525
subst 7523 7504 64 7524 7526
subst 7510 7511 7360 7521 7527
* 7211 235
+ 7507 7514
= 7529 7530
* 7189 8
* 7189 5
* 7189 1
+ 7533 7534
= 7532 7535
all 7536
spec 74 64 1171
spec 7537 51 7538
spec 7531 112 7539
subst 7503 7506 7360 7528 7540
refl 7370
law 7542
subst 7502 7368 7360 7541 7543
subst 7374 7375 7361 7500 7544
* 7357 1
+ 7514 7486
= 7546 7547
* 7262 1
+ 7534 59
= 7549 7550
all 7551
spec 80 64 1171
spec 7552 7352 7553
spec 7548 7354 7554
subst 7359 7370 7361 7545 7555
subst 7359 7361 7209 7367 7556
* 7353 457
* 7357 707
= 7559 7546
= 707 1
+ 112 51
spec 6952 51 6953
= 1 6728
= 6728 1
+ 112 0
s 7566
= 6735 193
add0 112
law 7569
refl 7567
law 7571
subst 7568 7566 112 7570 7572
addS 112 0
law 7574
subst 7565 7567 457 7573 7575
refl 7562
law 7577
subst 7564 7562 457 7576 7578
subst 7561 7562 7354 7563 7579
refl 7558
law 7581
subst 7560 457 7354 7580 7582
* 1 707
= 7202 7584
= 7201 1
+ 64 7190
+ 7587 17
+ 7211 7214
+ 7589 1
+ 7211 7243
= 7590 7591
spec 7345 7190 7346
spec 7592 17 7593
= 7201 4225
= 7200 1
* 1 7253
* 5 25
+ 7211 59
= 7598 7599
spec 73 5 6602
spec 7600 7189 7601
= 7200 59
= 7183 1
= 7183 42
= 7058 1543
spec 66 112 1171
spec 7606 17 7607
refl 595
law 7609
subst 7605 507 7189 7608 7610
subst 7604 7262 7253 7271 7611
refl 598
law 7613
subst 7603 595 7253 7612 7614
subst 7596 7597 7587 7602 7615
refl 599
law 7617
subst 7595 598 7587 7616 7618
subst 7586 7588 7353 7594 7619
refl 600
law 7621
subst 7585 599 7353 7620 7622
subst 7351 7558 7355 7583 7623
subst 7351 7355 7209 7557 7624
refl 601
law 7626
subst 7350 600 7209 7625 7627
subst 7205 7210 7199 7349 7628
subst 7204 601 7199 7629 7627
+ 7193 7253
+ 7190 7631
+ 7188 7632
+ 64 7633
+ 17 7634
+ 17 7213
+ 7217 7636
+ 7214 7637
+ 7212 7638
+ 7211 7639
+ 112 7640
= 7641 1
+ 17 7633
+ 64 7643
+ 112 7639
+ 7211 7645
= 7646 7229
= 7645 1
+ 17 7632
+ 7188 7649
+ 112 7638
+ 7212 7651
= 7652 7236
= 7651 1
+ 17 7631
+ 7190 7655
+ 112 7637
+ 7214 7657
= 7658 7243
= 7657 1
+ 7193 7254
+ 112 7636
+ 7217 7662
= 7663 7250
refl 7661
law 7665
subst 7664 7254 7195 7261 7666
+ 112 7250
+ 7217 113
= 7668 7669
spec 7258 7193 7259
spec 7670 7253 7671
subst 7660 7661 7196 7667 7672
refl 7656
law 7674
subst 7659 7655 7196 7673 7675
+ 112 7243
+ 7214 113
= 7677 7678
spec 7258 7190 7259
spec 7679 7631 7680
subst 7654 7656 7197 7676 7681
refl 7650
law 7683
subst 7653 7649 7197 7682 7684
+ 112 7236
+ 7212 113
= 7686 7687
spec 7258 7188 7259
spec 7688 7632 7689
subst 7648 7650 7198 7685 7690
refl 7644
law 7692
subst 7647 7643 7198 7691 7693
+ 112 7229
+ 7211 113
= 7695 7696
spec 7258 64 7259
spec 7697 7633 7698
subst 7642 7644 7199 7694 7699
= 7185 113
= 7184 1
+ 1 1103
+ 51 7703
* 7704 7253
* 5 127
+ 5 7706
+ 51 7707
* 7708 7636
= 7709 1
+ 7188 7379
+ 64 7711
+ 7253 7712
+ 7212 7381
+ 7211 7714
+ 7636 7715
= 7716 1
+ 7193 7189
+ 7190 7718
+ 7188 7719
+ 64 7720
+ 5 7721
+ 7217 7213
+ 7214 7723
+ 7212 7724
+ 7211 7725
+ 17 7726
= 7727 1
+ 5 7720
+ 64 7729
+ 17 7725
+ 7211 7731
= 7732 7229
= 7731 1
+ 5 7719
+ 7188 7735
+ 17 7724
+ 7212 7737
= 7738 7236
= 7737 1
+ 5 7718
+ 7190 7741
+ 17 7723
+ 7214 7743
= 7744 7243
+ 17 7250
+ 7217 25
= 7746 7747
spec 6806 7193 6807
spec 7748 7189 7749
refl 7742
law 7751
subst 7745 7741 7631 7750 7752
+ 17 7243
+ 7214 25
= 7754 7755
spec 6806 7190 6807
spec 7756 7718 7757
subst 7740 7742 7632 7753 7758
refl 7736
law 7760
subst 7739 7735 7632 7759 7761
+ 17 7236
+ 7212 25
= 7763 7764
spec 6806 7188 6807
spec 7765 7719 7766
subst 7734 7736 7633 7762 7767
refl 7730
law 7769
subst 7733 7729 7633 7768 7770
+ 17 7229
+ 7211 25
= 7772 7773
spec 6806 64 6807
spec 7774 7720 7775
subst 7728 7730 7634 7771 7776
+ 7189 7712
+ 5 7778
+ 7213 7715
+ 17 7780
= 7781 25
= 7780 1
+ 7189 7711
+ 64 7784
+ 7213 7714
+ 7211 7786
= 7787 7229
= 7786 1
+ 7189 7379
+ 7188 7790
+ 7213 7381
+ 7212 7792
= 7793 7236
= 7792 1
+ 7189 7193
+ 7190 7796
+ 7213 7217
+ 7214 7798
= 7799 7243
spec 7269 7193 7270
refl 7797
law 7802
subst 7800 7796 7718 7801 7803
+ 7213 7243
+ 7214 7267
= 7805 7806
+ 6380 8
+ 6380 1
+ 5 7809
= 7808 7810
all 7811
spec 34 7189 1171
spec 7812 7190 7813
spec 7807 7193 7814
subst 7795 7797 7719 7804 7815
refl 7791
law 7817
subst 7794 7790 7719 7816 7818
+ 7213 7236
+ 7212 7267
= 7820 7821
spec 7812 7188 7813
spec 7822 7379 7823
subst 7789 7791 7720 7819 7824
refl 7785
law 7826
subst 7788 7784 7720 7825 7827
+ 7213 7229
+ 7211 7267
= 7829 7830
spec 7812 64 7813
spec 7831 7711 7832
subst 7783 7785 7721 7828 7833
refl 7779
law 7835
subst 7782 7778 7721 7834 7836
+ 7636 1
+ 17 7267
= 7838 7839
spec 6454 7189 6455
spec 7840 7712 7841
subst 7717 7779 7722 7837 7842
subst 7717 7722 7634 7777 7843
* 51 7253
* 7703 7253
+ 7845 7846
* 51 7636
* 7707 7636
+ 7848 7849
= 7850 1
+ 7253 7846
+ 7636 7849
= 7853 7838
= 7849 1
+ 7188 7193
+ 7587 7856
+ 7212 7217
+ 7589 7858
= 7859 1
+ 7190 7856
+ 64 7861
+ 7214 7858
+ 7211 7863
= 7864 7229
+ 7214 7236
+ 7212 7243
= 7866 7867
+ 7310 1
+ 5 7869
= 7313 7870
all 7871
spec 34 7190 1171
spec 7872 7188 7873
spec 7868 7193 7874
refl 7862
law 7876
subst 7865 7861 7711 7875 7877
spec 7592 7856 7593
subst 7860 7862 7712 7878 7879
* 1103 7253
+ 7597 7881
* 5 7636
* 7706 7636
+ 7883 7884
= 7885 1
+ 7587 7881
+ 7589 7884
= 7888 7590
= 7884 1
* 1103 5
* 1103 7189
+ 7891 7892
* 7706 17
* 7706 7213
+ 7894 7895
= 7896 1
+ 7188 7892
+ 7212 7895
= 7899 7236
= 7895 1
* 112 7189
* 1 7902
* 127 7213
* 5 7904
= 7905 59
= 7904 1
* 507 112
* 7182 127
= 7909 1543
refl 7908
law 7911
subst 7910 507 7189 7608 7912
= 1 7909
* 7182 1
* 127 416
= 7915 7916
all 7072
spec 86 112 1171
spec 7918 17 7919
spec 7917 112 7920
subst 7914 7908 7902 7921 7912
subst 7907 7908 7435 7913 7922
subst 7907 7435 7192 7449 7923
refl 7903
law 7925
subst 7906 7902 7192 7924 7926
* 7706 1
* 5 7058
= 7928 7929
spec 85 112 7055
spec 7930 7189 7931
subst 7901 7903 7193 7927 7932
refl 7898
law 7934
subst 7900 7892 7193 7933 7935
+ 1 7895
= 7896 7937
= 7894 1
* 1 148
* 5 146
= 7941 59
spec 7606 5 7607
refl 7940
law 7944
subst 7942 148 7187 7943 7945
spec 7930 5 7931
subst 7939 7940 7188 7946 7947
refl 7893
law 7949
subst 7938 7891 7188 7948 7950
subst 7897 7898 7856 7936 7951
* 7706 25
+ 7894 7928
= 7953 7954
* 17 277
* 7956 8
* 7956 5
* 7956 1
+ 7958 7959
= 7957 7960
all 7961
spec 74 1103 1171
spec 7962 5 7963
spec 7955 7189 7964
subst 7890 7893 7856 7952 7965
refl 7887
law 7967
subst 7889 7881 7856 7966 7968
+ 1 7884
= 7885 7970
refl 7882
law 7972
subst 7971 7597 7587 7602 7973
subst 7886 7887 7857 7969 7974
* 7707 1
+ 59 7928
= 7976 7977
spec 79 1103 6628
spec 7978 7253 7979
subst 7855 7882 7857 7975 7980
subst 7855 7857 7712 7880 7981
refl 7852
law 7983
subst 7854 7846 7712 7982 7984
+ 1 7849
= 7850 7986
= 7848 1
* 51 7189
+ 333 7989
* 51 7213
+ 2165 7991
= 7992 1
+ 5 7989
+ 17 7991
= 7995 25
spec 56 7189 1171
refl 7994
law 7998
subst 7996 7989 7189 7997 7999
+ 1 7991
= 7992 8001
spec 56 5 1171
refl 7990
law 8004
subst 8002 333 5 8003 8005
subst 7993 7994 7253 8000 8006
* 51 25
+ 2165 55
= 8008 8009
* 51 8
+ 333 55
= 8011 8012
all 8013
spec 74 51 1171
spec 8014 5 8015
spec 8010 7189 8016
subst 7988 7990 7253 8007 8017
refl 7847
law 8019
subst 7987 7845 7253 8018 8020
subst 7851 7852 7713 7985 8021
* 7708 1
+ 55 7976
= 8023 8024
spec 6720 7703 6721
spec 8025 7253 8026
subst 7710 7847 7713 8022 8027
subst 7710 7713 7634 7844 8028
* 7704 595
* 7708 7183
= 8031 8023
refl 8030
law 8033
subst 8032 595 7253 7612 8034
* 1 7183
= 7184 8036
= 812 1
+ 7703 51
+ 7707 51
= 8040 1
+ 51 1103
+ 1 8042
+ 5 235
+ 51 8
= 8044 8045
spec 34 1 1171
spec 33 51 8047
spec 8046 1103 8048
+ 1103 51
+ 1 8050
+ 7706 51
+ 5 8052
= 8053 8
+ 7706 1
+ 1 7706
= 8055 8056
spec 15 1103 1171
spec 8057 51 8058
refl 8051
law 8060
subst 8054 8050 8042 8059 8061
+ 7707 1
+ 5 8055
= 8063 8064
spec 22 1103 6497
spec 8065 51 8066
subst 8041 8051 8043 8062 8067
subst 8041 8043 7704 8049 8068
s 7703
= 1 8040
+ 7703 0
s 8072
+ 7707 0
s 8074
= 8075 193
add0 7703
law 8077
refl 8073
law 8079
subst 8076 8072 7703 8078 8080
addS 7703 0
law 8082
subst 8041 8073 8070 8081 8083
refl 8039
law 8085
subst 8071 8039 8070 8084 8086
= 812 193
= 714 1
* 7354 1
* 6697 5
= 8091 1
+ 55 416
+ 333 7410
= 8094 1
+ 1 416
+ 5 7410
= 8097 8
spec 7606 1 7607
refl 8096
law 8100
subst 8098 416 1103 8099 8101
+ 1 7410
= 8094 8103
refl 8093
law 8105
subst 8104 55 1 7117 8106
subst 8095 8096 7703 8102 8107
* 6697 1
+ 55 7058
= 8109 8110
spec 6720 112 6721
spec 8111 1 8112
subst 8092 8093 7703 8108 8113
= 714 64
refl 462
law 8116
subst 8115 457 7354 7580 8117
subst 8089 8090 7703 8114 8118
refl 594
law 8120
subst 8088 462 7703 8119 8121
subst 8038 8070 8039 8087 8122
subst 8038 8039 7704 8069 8123
refl 596
law 8125
subst 8037 594 7704 8124 8126
subst 7702 8030 7705 8035 8127
subst 7702 7705 7634 8029 8128
refl 597
law 8130
subst 7701 596 7634 8129 8131
subst 7186 7635 7199 7700 8132
subst 7186 7199 601 7630 8133
gen 8134
gen 8135
gen 8136
gen 8137
mp 606 7181 8138
intro 8139
imp 573 5900
all 8141
imp 8142 89
all 8143
imp 8144 89
imp 204 8145
all 8146
spec 8146 1 1171
spec 92 1 1171
mp 92 8148 8149
intro 8150
imp 461 5900
all 8152
imp 8153 89
all 8154
imp 8155 89
imp 533 8156
imp 8146 8157
all 8158
= 7 0
imp 8160 89
all 8161
imp 8162 89
imp 8163 584
all 8164
imp 8165 89
all 8166
imp 8167 89
imp 97 8168
ind 8146
* 6 112
s 8171
* 8172 1
* 353 0
s 8174
= 8173 8175
imp 8176 89
all 8177
imp 8178 89
imp 8163 8179
all 8180
spec 8166 0 1171
spec 181 1 1171
imp 97 186
imp 351 8184
= 811 17
imp 8186 89
all 8187
imp 8188 89
imp 108 2278
imp 8189 8190
all 8191
spec 125 193 1171
spec 8192 0 8193
spec 8185 1 8194
mp 8163 8195 1171
spec 97 1 1171
mp 97 8196 8197
mp 180 8183 8198
intro 8199
dne 8200
intro 8201
gen 8202
mp 8181 8182 8203
intro 8204
intro 8205
mp 8169 8170 8206
spec 5090 5 5091
mp 102 8208 5093
mp 533 8209 1171
mp 204 1171 8210
= 7 707
imp 8212 89
all 8213
imp 8214 89
* 4567 17
s 8216
= 5910 8217
imp 8218 89
all 8219
imp 8220 89
imp 8215 8221
all 8222
imp 8223 89
all 8224
imp 8225 89
* 538 5
= 8227 6122
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
= 113 112
imp 8234 89
all 8235
imp 8236 89
* 660 5
= 8238 6133
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 5891 8245
imp 6061 8246
imp 4565 8247
imp 4558 8248
imp 4109 4615
imp 239 8250
all 8251
* 831 5
s 6158
= 8253 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 533 8261
imp 4696 8262
imp 8252 8263
imp 4611 8264
all 8265
= 235 665
imp 8267 89
all 8268
imp 8269 89
= 59 836
imp 8271 89
all 8272
imp 8273 89
imp 522 8274
imp 239 8275
all 8276
* 864 5
* 3811 1
s 8279
= 8278 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 533 8287
imp 529 8288
imp 8277 8289
imp 8270 8290
all 8291
all 8292
spec 554 112 1171
spec 8293 17 8294
spec 8266 17 8295
spec 8249 5 8296
mp 518 8297 1171
mp 525 8298 1171
spec 92 17 1171
mp 8237 8299 8300
mp 886 8301 1171
= 7 709
imp 8303 89
all 8304
imp 8305 89
* 6263 17
s 8307
= 6295 8308
imp 8309 89
all 8310
imp 8311 89
imp 8306 8312
all 8313
imp 8314 89
all 8315
imp 8316 89
= 7 935
imp 8318 89
all 8319
imp 8320 89
* 4840 1
* 4871 17
s 8323
= 8322 8324
imp 8325 89
all 8326
imp 8327 89
imp 8321 8328
all 8329
imp 8330 89
all 8331
imp 8332 89
* 127 8308
+ 8334 17
* 6263 8335
s 8336
= 6295 8337
imp 8338 89
all 8339
imp 8340 89
imp 8306 8341
all 8342
* 17 6122
+ 8344 1
spec 8331 8345 1171
* 864 1
= 8347 5
imp 8348 89
all 8349
imp 8350 89
s 6372
* 5959 8352
* 112 8352
+ 8354 5
* 4567 8355
s 8356
= 1 8337
* 6263 1
s 8359
* 127 8360
+ 8361 1
* 6263 8362
s 8363
* 6265 8360
= 8364 8365
* 4871 1
s 8367
* 5 8368
+ 8369 1
* 4871 8370
s 8371
* 4871 5
s 8373
* 8374 8368
= 8372 8375
all 8376
spec 565 4567 1171
spec 8377 112 8378
spec 8366 5 8379
refl 8357
law 8381
subst 8358 8357 8353 8380 8382
imp 282 89
* 6265 8308
= 6295 8385
imp 8386 89
all 8387
imp 8388 89
* 4871 277
s 8390
= 8347 8391
imp 8392 89
all 8393
imp 8394 89
* 8391 5
= 8347 8396
imp 8397 89
all 8398
imp 8399 89
imp 8395 8400
= 6215 17
imp 8402 89
all 8403
imp 8404 89
= 6215 69
imp 8406 89
all 8407
imp 8408 89
imp 8405 8409
all 8410
* 193 658
s 8412
spec 427 8413 1171
spec 8411 5959 8414
spec 8401 8352 8415
= 7 277
imp 8417 89
all 8418
imp 8419 89
= 8322 8391
imp 8421 89
all 8422
imp 8423 89
imp 6292 8424
spec 8425 1 1171
spec 209 127 5843
spec 430 1 1171
spec 429 127 8428
mp 8306 8429 1171
mp 3963 8427 8430
mp 8384 8431 1171
mp 8420 8426 8432
mp 6299 8416 8433
mp 8389 1171 8434
intro 8435
* 4871 112
s 8437
* 8391 8438
= 8322 8439
imp 8440 89
all 8441
imp 8442 89
subst 228 1 127 1171 1533
* 935 836
s 8445
* 8446 1
= 8447 5
imp 8448 89
all 8449
imp 8450 89
* 8352 5959
= 1 8385
* 6265 1
* 1 6265
= 8454 8455
spec 66 5959 1171
spec 8456 8352 8457
refl 8353
law 8459
subst 8453 8353 8452 8458 8460
* 3781 1
= 8462 8308
imp 8463 89
all 8464
imp 8465 89
= 8447 8438
imp 8467 89
all 8468
imp 8469 89
* 8438 5
= 8447 8471
imp 8472 89
all 8473
imp 8474 89
imp 8470 8475
* 1290 869
s 8477
* 8478 1
= 8479 17
imp 8480 89
all 8481
imp 8482 89
= 8479 69
imp 8484 89
all 8485
imp 8486 89
imp 8483 8487
all 8488
spec 427 3752 1171
spec 8489 8352 8490
spec 8476 5959 8491
* 3752 17
= 8493 8352
spec 8464 17 1171
mp 8494 8495 1171
intro 8496
mp 8466 8492 8497
subst 8451 8452 8353 8461 8498
subst 8443 127 1 8444 8499
mp 8389 1171 8500
intro 8501
mp 8384 8436 8502
intro 8503
dne 8504
subst 8351 8353 8357 8383 8505
intro 8506
gen 8507
mp 8343 8346 8508
intro 8509
mp 8333 1171 8510
intro 8511
gen 8512
mp 8230 1171 8513
intro 8514
dne 8515
mp 8317 1171 8516
intro 8517
gen 8518
mp 8233 8302 8519
intro 8520
dne 8521
mp 8226 1171 8522
intro 8523
gen 8524
mp 8144 8211 8525
intro 8526
dne 8527
intro 8528
intro 8529
gen 8530
mp 8159 8207 8531
mp 8147 8151 8532
intro 8533
intro 8534
gen 8535
gen 8536
mp 593 8140 8537
intro 8538
s 148
* 17 8540
+ 8541 5
* 112 8542
s 8543
= 8544 1
* 17 17
* 5 8546
* 1 8547
+ 2699 7211
+ 8548 8549
+ 51 8550
s 507
* 8552 8540
= 1 8553
= 8553 1
+ 51 7211
+ 51 2699
* 8556 8557
+ 51 7189
+ 51 7187
* 8559 8560
= 8561 1
+ 8548 7211
+ 8557 8563
* 5 7192
+ 8565 7189
+ 8560 8566
= 8567 1
+ 2699 8563
+ 51 8569
+ 7187 8566
+ 51 8571
= 8572 235
+ 8565 1
+ 7187 8574
+ 7187 1
+ 8565 8576
= 8575 8577
+ 2868 8
+ 2868 1
+ 5 8580
= 8579 8581
all 8582
spec 34 2699 1171
spec 8583 8548 8584
spec 8578 7211 8585
refl 8570
law 8587
subst 8573 8569 8550 8586 8588
+ 8560 1
+ 51 8576
= 8590 8591
+ 6716 1
= 8593 8045
all 8594
spec 23 51 1171
spec 8595 2699 8596
spec 8592 8563 8597
subst 8568 8570 8551 8589 8598
* 51 8557
* 7211 8557
+ 8600 8601
* 51 8560
* 7189 8560
+ 8603 8604
= 8605 1
+ 8557 8601
+ 8560 8604
= 8608 8590
= 8604 1
+ 7211 8548
+ 7189 1
+ 1 7189
= 8612 8613
spec 15 7211 1171
spec 8614 8548 8615
* 7211 2699
+ 7507 8617
* 7189 51
* 7189 7187
+ 8619 8620
= 8621 1
+ 7211 8617
+ 7189 8620
= 8624 8612
= 8620 1
* 1 8546
* 5 8627
* 5 7191
* 17 8629
= 8630 1
* 64 8546
spec 7516 8546 7517
* 59 8546
* 69 7191
* 1 7191
= 8635 8636
= 70 2699
spec 66 5 1171
spec 8638 1 8639
refl 8634
law 8641
subst 8637 59 64 8640 8642
= 1 8635
* 148 1
* 112 59
= 8645 8646
all 8647
spec 86 5 1171
spec 8648 1 8649
spec 84 8546 8650
subst 8644 8634 8628 8651 8642
subst 8631 8634 8632 8643 8652
subst 8631 8632 8548 8633 8653
* 17 2699
* 5 8655
* 112 7187
* 17 8657
= 8658 70
= 8657 1
* 2699 17
* 7187 1
* 5 416
= 8662 8663
spec 85 17 7055
spec 8664 17 8665
* 70 17
* 148 112
= 8668 1103
= 416 1103
spec 66 17 1171
spec 8670 1 8671
refl 8667
law 8673
subst 8669 70 2699 8672 8674
= 1 8668
spec 7446 1 7447
spec 8647 17 8677
subst 8676 8667 8655 8678 8674
subst 8660 8667 8661 8675 8679
subst 8660 8661 8627 8666 8680
refl 8656
law 8682
subst 8659 8655 8627 8681 8683
* 17 416
= 7534 8685
spec 8648 17 8649
spec 8686 2699 8687
subst 8626 8656 8628 8684 8688
subst 8626 8628 8548 8654 8689
refl 8623
law 8691
subst 8625 8617 8548 8690 8692
+ 1 8620
= 8621 8694
spec 53 7211 1171
refl 8618
law 8697
subst 8695 7507 7211 8696 8698
subst 8622 8623 8611 8693 8699
* 7189 235
+ 8619 7534
= 8701 8702
* 7213 8
* 7213 5
+ 8705 7440
= 8704 8706
all 8707
spec 74 7211 1171
spec 8708 51 8709
spec 8703 2699 8710
subst 8610 8618 8611 8700 8711
subst 8610 8611 8563 8616 8712
refl 8607
law 8714
subst 8609 8601 8563 8713 8715
+ 1 8604
= 8605 8717
= 8603 1
* 51 51
* 51 2699
+ 8720 8721
* 51 7187
+ 8720 8723
= 8724 1
+ 51 8721
+ 51 8723
= 8727 235
spec 56 2699 1171
refl 8726
law 8730
subst 8728 8721 2699 8729 8731
+ 1 8723
= 8724 8733
spec 56 51 1171
refl 8722
law 8736
subst 8734 8720 51 8735 8737
subst 8725 8726 8557 8732 8738
* 51 235
+ 8720 55
= 8740 8741
spec 8014 51 8015
spec 8742 2699 8743
subst 8719 8722 8557 8739 8744
refl 8602
law 8746
subst 8718 8600 8557 8745 8747
subst 8606 8607 8564 8716 8748
* 8559 1
+ 55 7534
= 8750 8751
spec 6720 7211 6721
spec 8752 8557 8753
subst 8562 8602 8564 8749 8754
subst 8562 8564 8551 8599 8755
* 8556 556
* 8559 8540
= 8758 8750
= 8540 1
+ 2699 51
+ 1 7187
= 8576 8762
spec 15 2699 1171
spec 8763 51 8764
s 2699
+ 7187 51
= 1 8767
= 8767 1
+ 2699 0
s 8770
+ 7187 0
s 8772
= 8773 193
add0 2699
law 8775
refl 8771
law 8777
subst 8774 8770 2699 8776 8778
addS 2699 0
law 8780
subst 8769 8771 8766 8779 8781
refl 8761
law 8783
subst 8768 8761 8766 8782 8784
= 8540 193
refl 556
law 8787
subst 8786 70 2699 8672 8788
subst 8760 8766 8761 8785 8789
subst 8760 8761 8557 8765 8790
refl 8757
law 8792
subst 8759 556 8557 8791 8793
* 1 8540
= 8553 8795
= 8552 1
+ 7211 51
spec 8614 51 8615
s 7211
+ 7189 51
= 1 8801
= 8801 1
+ 7211 0
s 8804
+ 7189 0
s 8806
= 8807 193
add0 7211
law 8809
refl 8805
law 8811
subst 8808 8804 7211 8810 8812
addS 7211 0
law 8814
subst 8803 8805 8800 8813 8815
refl 8798
law 8817
subst 8802 8798 8800 8816 8818
= 8552 193
spec 8670 5 8671
refl 561
law 8822
subst 8820 69 7211 8821 8823
subst 8797 8800 8798 8819 8824
subst 8797 8798 8556 8799 8825
refl 562
law 8827
subst 8796 561 8556 8826 8828
subst 8555 8757 8558 8794 8829
subst 8555 8558 8551 8756 8830
subst 8554 562 8551 8831 8828
+ 8550 51
+ 7187 7189
+ 8565 8834
+ 8835 51
= 8836 1
+ 51 8549
+ 8548 8838
+ 8565 235
+ 51 8574
= 8840 8841
* 17 7216
+ 8843 8
+ 8843 1
+ 5 8845
= 8844 8846
all 8847
spec 34 8548 1171
spec 8848 51 8849
spec 8842 8549 8850
+ 8549 51
+ 8548 8852
+ 8834 51
+ 8565 8854
= 8855 8574
= 8854 1
+ 2699 8556
+ 7187 235
= 8859 8591
spec 8583 51 8584
spec 8860 7211 8861
+ 2699 8798
+ 7187 8801
= 8864 8576
refl 8863
law 8866
subst 8865 8798 8556 8799 8867
+ 8834 1
+ 7187 8612
= 8869 8870
+ 2868 5
+ 8872 1
= 8873 8579
all 8874
spec 23 2699 1171
spec 8875 7211 8876
spec 8871 51 8877
subst 8857 8863 8858 8868 8878
subst 8857 8858 8838 8862 8879
refl 8853
law 8881
subst 8856 8852 8838 8880 8882
+ 8835 1
+ 8565 8869
= 8884 8885
+ 8843 5
+ 8887 1
= 8888 8844
all 8889
spec 23 8548 1171
spec 8890 8549 8891
spec 8886 51 8892
subst 8837 8853 8839 8883 8893
subst 8837 8839 8551 8851 8894
s 8550
= 1 8836
+ 8550 0
s 8898
+ 8835 0
s 8900
= 8901 193
add0 8550
law 8903
refl 8899
law 8905
subst 8902 8898 8550 8904 8906
addS 8550 0
law 8908
subst 8837 8899 8896 8907 8909
refl 8833
law 8911
subst 8897 8833 8896 8910 8912
= 8544 193
= 8543 1
* 1 7211
+ 8916 5
+ 1 8917
* 17 8918
* 5 7189
+ 8920 17
+ 5 8921
* 112 8922
= 8923 1
* 17 8917
+ 70 8925
* 112 8921
+ 148 8927
= 8928 1
+ 2699 8925
+ 7187 8927
= 8931 8576
= 8927 1
* 17 8916
+ 8934 69
* 112 8920
+ 8936 507
= 8937 1
+ 8548 69
+ 8565 507
= 8940 8574
refl 8939
law 8942
subst 8941 69 7211 8821 8943
+ 1 507
= 8937 8945
= 8936 1
* 17 7211
* 1 8948
* 5 7902
= 8950 59
= 7902 1
* 7211 17
spec 8686 17 8687
* 69 17
= 7908 1103
refl 8955
law 8957
subst 8956 69 7211 8821 8958
= 1 7908
* 507 1
* 112 70
= 8961 8962
spec 7446 5 7447
spec 8963 17 8964
subst 8960 8955 8948 8965 8958
subst 8952 8955 8953 8959 8966
subst 8952 8953 8547 8954 8967
refl 8949
law 8969
subst 8951 8948 8547 8968 8970
* 2699 7211
spec 8664 7211 8665
* 70 7211
* 148 7189
= 8975 7190
refl 8974
law 8977
subst 8976 70 2699 8672 8978
= 1 8975
spec 8647 7211 8677
subst 8980 8974 8934 8981 8978
subst 8947 8974 8972 8979 8982
subst 8947 8972 8949 8973 8983
subst 8947 8949 8548 8971 8984
refl 8935
law 8986
subst 8946 8934 8548 8985 8987
subst 8938 8939 8563 8944 8988
+ 8920 1
* 112 8990
+ 8936 416
= 8991 8992
spec 7413 8916 7414
spec 8993 5 8994
subst 8933 8935 8563 8989 8995
refl 8930
law 8997
subst 8932 8925 8563 8996 8998
+ 1 8927
= 8928 9000
refl 8926
law 9002
subst 9001 70 2699 8672 9003
subst 8929 8930 8569 8999 9004
spec 7413 1 7414
spec 6564 8917 9006
subst 8924 8926 8569 9005 9007
subst 8924 8569 8550 8586 9008
= 8543 416
= 8542 1
+ 8917 1
+ 8921 5
= 9013 1
+ 8916 13
+ 8920 8
+ 5 8990
= 9016 9017
* 17 7213
+ 9019 8
+ 9019 1
+ 5 9021
= 9020 9022
all 9023
spec 34 8916 1171
spec 9024 1 9025
spec 9018 5 9026
+ 8916 8
+ 8920 18
= 9029 8990
refl 9028
law 9031
subst 9030 8 13 6764 9032
+ 8921 1
+ 8920 25
= 9034 9035
+ 9019 5
+ 9037 1
= 9038 9020
all 9039
spec 23 8916 1171
spec 9040 5 9041
spec 9036 1 9042
subst 9014 9028 9015 9033 9043
subst 9014 9015 8918 9027 9044
= 8542 13
= 8541 1
* 5 8557
* 17 8560
= 9049 1
+ 5 8916
spec 5869 8916 5870
* 5 2699
+ 6548 9053
* 17 7187
+ 6551 9055
= 9056 1
+ 5 9053
+ 17 9055
= 9059 25
= 9055 1
* 64 17
spec 7516 17 7517
* 59 17
* 69 112
= 9065 1103
refl 9064
law 9067
subst 9066 59 64 8640 9068
= 1 9065
spec 84 17 8650
subst 9070 9064 9053 9071 9068
subst 9061 9064 9062 9069 9072
subst 9061 9062 8916 9063 9073
refl 9058
law 9075
subst 9060 9053 8916 9074 9076
+ 1 9055
= 9056 9078
refl 9054
law 9080
subst 9079 6548 5 6574 9081
subst 9057 9058 9051 9077 9082
spec 6581 2699 6582
subst 9050 9054 9051 9083 9084
subst 9050 9051 8917 9052 9085
= 8541 70
refl 557
law 9088
subst 9087 556 8557 8791 9089
subst 9047 9048 8917 9086 9090
refl 558
law 9092
subst 9046 557 8917 9091 9093
subst 9011 9012 8918 9045 9094
refl 559
law 9096
subst 9010 558 8918 9095 9097
subst 8915 8919 8550 9009 9098
refl 560
law 9100
subst 8914 559 8550 9099 9101
subst 8545 8896 8833 8913 9102
subst 8545 8833 8551 8895 9103
subst 8545 8551 562 8832 9104
gen 9105
gen 9106
gen 9107
mp 566 8539 9108
intro 9109
* 3119 5
* 3752 1
s 9112
= 9111 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
= 58 277
imp 9121 89
all 9122
spec 4564 193 1171
spec 406 1 1171
mp 406 9124 9125
= 113 127
imp 9127 89
all 9128
imp 9129 89
imp 781 186
imp 4411 9131
spec 8192 17 8193
spec 9132 112 9133
+ 193 5
= 9135 17
spec 571 5 1171
+ 6 17
= 9138 1
+ 51 13
+ 168 5
= 1 9141
= 9141 1
+ 51 17
+ 9144 5
= 9145 1
+ 51 18
= 9147 235
refl 8045
law 9149
subst 9148 8 13 6764 9150
+ 9144 1
+ 51 25
= 9152 9153
spec 8595 5 8596
spec 9154 1 9155
subst 9146 8045 9140 9151 9156
= 9141 13
= 168 1
+ 5 51
spec 5869 51 5870
+ 17 51
= 1 9162
= 9162 1
+ 5 0
s 9165
+ 17 0
s 9167
= 9168 193
add0 5
law 9170
refl 9166
law 9172
subst 9169 9165 5 9171 9173
addS 5 0
law 9175
subst 9164 9166 6 9174 9176
refl 9160
law 9178
subst 9163 9160 6 9177 9179
subst 9159 9160 6716 9161 9180
refl 7
law 9182
subst 9158 6 6716 9181 9183
subst 9143 8593 9140 9157 9184
subst 9142 7 9140 9185 9183
+ 235 5
spec 8595 1 8596
spec 8594 5 9188
= 9138 42
= 6 1
+ 1 51
spec 15 1 1171
spec 14 51 9193
= 1 9160
= 9160 1
+ 1 0
s 9197
= 9166 193
add0 1
law 9200
refl 9198
law 9202
subst 9199 9197 1 9201 9203
addS 1 0
law 9205
subst 9196 9198 193 9204 9206
refl 9192
law 9208
subst 9195 9192 193 9207 9209
subst 9191 9192 235 9194 9210
refl 9135
law 9212
subst 9190 193 235 9211 9213
subst 9139 9187 9140 9189 9214
subst 9139 9140 7 9186 9215
subst 9139 7 17 1171 9216
mp 9136 9137 9217
intro 9218
mp 573 9134 9219
mp 9130 9220 1171
mp 5891 9126 9221
* 4718 5
s 8462
= 9223 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
* 3119 1
* 3118 3118
* 3118 9233
s 9234
= 9232 9235
imp 9236 89
all 9237
= 235 3118
imp 9239 89
all 9240
imp 9241 89
spec 505 534 1171
= 235 714
imp 9244 89
all 9245
imp 9246 89
imp 239 9247
imp 6069 9248
spec 414 168 1171
spec 9249 277 9250
mp 6065 9251 6100
mp 4611 9252 1171
mp 9242 9243 9253
* 709 836
s 9255
* 9256 5
s 8447
= 9257 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
* 707 17
* 707 4717
* 9266 9267
+ 9268 5
* 4718 9269
= 9270 9224
imp 9271 89
all 9272
imp 9273 89
* 457 5
* 457 3118
* 9275 9276
+ 9277 1
spec 9263 9278 1171
* 3119 9278
* 3752 9277
s 9281
= 9280 9282
spec 9272 9277 1171
= 9270 1
* 3119 9277
+ 9286 9232
* 4718 9268
+ 9288 9223
= 9289 1
+ 9286 9235
* 4717 4717
* 4717 9292
s 9293
+ 9288 9294
= 9295 1
* 659 9277
s 9297
+ 9286 9298
* 3690 9268
s 9300
+ 9288 9301
= 9302 1
+ 3119 659
* 9304 9277
s 9305
+ 4718 3690
* 9307 9268
s 9308
* 1 9268
s 9310
= 9309 9311
= 1 3781
= 3781 1
+ 457 168
* 9315 658
s 9316
+ 707 457
* 9318 665
s 9319
= 9320 1
+ 3118 659
s 9322
= 1 9307
+ 4718 1
+ 4717 1
s 9326
= 9325 9327
spec 11 3118 1171
spec 9328 659 9329
refl 9304
law 9331
subst 9324 9304 9323 9330 9332
= 9320 193
* 9318 1
+ 717 462
= 9335 9336
+ 709 5
* 9338 1
+ 5320 59
= 9339 9340
all 9341
spec 80 457 1171
spec 9342 168 9343
spec 9337 658 9344
refl 9317
law 9346
subst 9334 9316 9322 9345 9347
subst 9321 9323 9304 9333 9348
s 1774
= 3781 9350
+ 457 17
s 9352
= 1 9318
addS 457 17
law 9355
refl 9315
law 9357
subst 9354 9315 9353 9356 9358
= 709 193
+ 707 112
= 1 9361
refl 9352
law 9363
subst 9362 9352 127 1171 9364
refl 707
law 9366
subst 9360 127 9352 9365 9367
subst 6727 9353 9315 9359 9368
refl 3752
law 9370
subst 9351 707 9315 9369 9371
subst 9314 9317 9304 9349 9372
subst 9313 3752 9304 9373 9371
refl 9306
law 9375
subst 9312 9304 3752 9374 9376
+ 9286 9297
s 9378
+ 9288 9300
s 9380
= 9381 193
= 1 9308
* 9307 1
* 4718 1
* 3690 1
+ 9385 9386
= 9384 9387
+ 9256 5
* 9389 1
* 9256 1
+ 9391 59
= 9390 9392
all 9393
spec 80 3119 1171
spec 9394 659 9395
spec 9388 9277 9396
refl 9305
law 9398
subst 9383 9305 9378 9397 9399
refl 9379
law 9401
subst 9382 9378 9305 9400 9402
addS 9286 9297
law 9404
subst 9303 9379 9306 9403 9405
subst 9303 9306 9282 9377 9406
+ 9288 193
= 9295 9408
= 1 9300
= 9300 1
* 168 9275
* 658 9276
* 9412 9413
* 665 9267
* 1 9415
= 9416 9293
* 457 9266
= 1 9418
= 9418 1
* 168 5
* 457 9421
* 457 17
* 707 9423
= 9424 717
refl 9422
law 9426
subst 9425 9421 658 1171 9427
+ 8920 7187
+ 7211 9429
+ 5 9430
= 1 9424
= 9424 1
+ 5 7211
* 7354 9434
* 6697 7194
= 9436 1
+ 9434 9429
+ 7194 1
+ 17 8612
= 9439 9440
spec 6454 7211 6455
spec 9441 9429 9442
* 51 9434
* 112 9434
+ 9444 9445
* 51 7194
* 127 7194
+ 9447 9448
= 9449 1
+ 9434 9445
+ 7194 9448
= 9452 9439
= 9448 1
+ 7187 8920
+ 1 2868
= 8580 9456
spec 15 7187 1171
spec 9457 8920 9458
* 112 7211
+ 148 9460
* 127 7189
+ 146 9462
= 9463 1
+ 7187 9460
+ 2868 9462
= 9466 8580
= 9462 1
* 5 507
* 17 7182
= 9470 70
refl 9469
law 9472
subst 9471 507 7189 7608 9473
* 7187 17
* 2868 1
* 17 7058
= 9476 9477
spec 8648 112 8649
spec 9478 17 9479
* 148 17
* 146 112
= 9482 1103
refl 9481
law 9484
subst 9483 148 7187 7943 9485
= 1 9482
* 146 1
* 127 70
= 9488 9489
spec 7918 5 7919
spec 9490 17 9491
subst 9487 9481 9460 9492 9485
subst 9468 9481 9475 9486 9493
subst 9468 9475 9469 9480 9494
subst 9468 9469 8920 9474 9495
refl 9465
law 9497
subst 9467 9460 8920 9496 9498
+ 1 9462
= 9463 9500
refl 9461
law 9502
subst 9501 148 7187 7943 9503
subst 9464 9465 9455 9499 9504
* 127 25
+ 146 7058
= 9506 9507
* 277 8
+ 7060 6713
= 9509 9510
all 9511
spec 74 112 1171
spec 9512 5 9513
spec 9508 7211 9514
subst 9454 9461 9455 9505 9515
subst 9454 9455 9429 9459 9516
refl 9451
law 9518
subst 9453 9445 9429 9517 9519
+ 1 9448
= 9449 9521
= 9447 1
* 51 7211
+ 333 9524
+ 2165 7989
= 9526 1
+ 5 9524
+ 17 7989
= 9529 25
spec 56 7211 1171
refl 9528
law 9532
subst 9530 9524 7211 9531 9533
+ 1 7989
= 9526 9535
refl 9525
law 9537
subst 9536 333 5 8003 9538
subst 9527 9528 9434 9534 9539
spec 8010 7211 8016
subst 9523 9525 9434 9540 9541
refl 9446
law 9543
subst 9522 9444 9434 9542 9544
subst 9450 9451 9438 9520 9545
spec 8111 9434 8112
subst 9437 9446 9438 9546 9547
subst 9437 9438 9431 9443 9548
* 7354 9421
* 6697 9423
= 9551 8109
= 9423 1
* 9144 5
* 7354 17
= 9555 1
+ 333 69
+ 2165 507
= 9558 1
+ 5 69
+ 17 507
= 9561 25
refl 9560
law 9563
subst 9562 69 7211 8821 9564
= 9558 8945
refl 9557
law 9567
subst 9566 333 5 8003 9568
subst 9559 9560 9434 9565 9569
= 8090 8093
spec 6720 17 6721
spec 9571 5 9572
subst 9556 9557 9434 9570 9573
= 9423 2699
= 457 1
spec 4226 51 4227
= 1 7562
= 7562 1
= 7567 193
add0 17
law 9581
refl 9168
law 9583
subst 9580 9167 17 9582 9584
addS 17 0
law 9586
subst 9579 9168 168 9585 9587
refl 9162
law 9589
subst 9578 9162 168 9588 9590
subst 9576 9162 9144 9577 9591
refl 9421
law 9593
subst 9575 168 9144 9592 9594
subst 9553 9554 9434 9574 9595
refl 9550
law 9597
subst 9552 9421 9434 9596 9598
* 1 9423
= 9424 9600
subst 9601 457 7354 7580 9427
subst 9433 9550 9435 9599 9602
subst 9433 9435 9431 9549 9603
subst 9432 9422 9431 9604 9427
+ 5 7187
* 9144 9606
+ 17 2868
* 7354 9608
= 9609 1
+ 7211 8920
+ 9606 9611
+ 7189 9019
+ 9608 9613
= 9614 1
+ 7187 9611
+ 5 9616
+ 2868 9613
+ 17 9618
= 9619 25
= 9618 1
+ 7211 9455
+ 2868 9019
+ 7189 9623
= 9624 8612
refl 9622
law 9626
subst 9625 9455 9429 9459 9627
+ 2868 8612
+ 7189 8580
= 9629 9630
+ 943 8
+ 943 1
+ 5 9633
= 9632 9634
all 9635
spec 34 7187 1171
spec 9636 7211 9637
spec 9631 8920 9638
subst 9621 9622 9430 9628 9639
refl 9617
law 9641
subst 9620 9616 9430 9640 9642
+ 9608 1
+ 17 8580
= 9644 9645
spec 6454 7187 6455
spec 9646 9611 9647
subst 9615 9617 9431 9643 9648
* 51 9606
* 17 9606
+ 9650 9651
* 51 9608
* 112 9608
+ 9653 9654
= 9655 1
+ 9606 9651
+ 9608 9654
= 9658 9644
= 9654 1
+ 69 9055
* 112 2868
+ 507 9662
= 9663 1
+ 7211 9055
+ 7189 9662
= 9666 8612
= 9662 1
* 7211 112
spec 8686 112 8687
* 507 127
= 9671 1543
refl 9065
law 9673
subst 9672 69 7211 8821 9674
= 1 9671
spec 8963 112 8964
subst 9676 9065 9055 9677 9674
subst 9668 9065 9669 9675 9678
subst 9668 9669 8920 9670 9679
refl 9665
law 9681
subst 9667 9055 8920 9680 9682
+ 1 9662
= 9663 9684
refl 9661
law 9686
subst 9685 69 7211 8821 9687
subst 9664 9665 9611 9683 9688
* 112 25
+ 507 416
= 9690 9691
spec 7413 5 7414
spec 9692 7187 9693
subst 9660 9661 9611 9689 9694
refl 9657
law 9696
subst 9659 9651 9611 9695 9697
+ 1 9654
= 9655 9699
= 9653 1
+ 333 8723
* 51 2868
+ 2165 9703
= 9704 1
+ 5 8723
+ 17 9703
= 9707 25
spec 56 7187 1171
refl 9706
law 9710
subst 9708 8723 7187 9709 9711
+ 1 9703
= 9704 9713
refl 9702
law 9715
subst 9714 333 5 8003 9716
subst 9705 9706 9606 9712 9717
spec 8010 7187 8016
subst 9701 9702 9606 9718 9719
refl 9652
law 9721
subst 9700 9650 9606 9720 9722
subst 9656 9657 9612 9698 9723
spec 9571 9606 9572
subst 9610 9652 9612 9724 9725
subst 9610 9612 9431 9649 9726
* 9144 9275
* 7354 9266
= 9729 8090
= 9266 1
* 7354 5
* 6697 17
= 9733 1
+ 333 148
+ 2165 146
= 9736 1
+ 5 148
+ 17 146
= 9739 25
refl 9738
law 9741
subst 9740 148 7187 7943 9742
+ 1 146
= 9736 9744
refl 9735
law 9746
subst 9745 333 5 8003 9747
subst 9737 9738 9606 9743 9748
spec 8111 5 8112
subst 9734 9735 9606 9749 9750
= 9266 2699
refl 9275
law 9753
subst 9752 457 7354 7580 9754
subst 9731 9732 9606 9751 9755
refl 9728
law 9757
subst 9730 9275 9606 9756 9758
* 1 9266
= 9418 9760
refl 9412
law 9762
subst 9761 168 9144 9592 9763
subst 9420 9728 9607 9759 9764
subst 9420 9607 9431 9727 9765
subst 9420 9431 9422 9605 9766
subst 9420 9422 3118 9428 9767
subst 9419 9412 3118 9768 9763
* 4717 1
= 9770 9293
= 1 9415
= 9415 1
* 658 457
* 9774 3118
* 665 707
* 9776 4717
* 1 4717
= 9777 9778
* 665 1
= 9780 1774
spec 66 658 1171
spec 9781 457 9782
refl 9775
law 9784
subst 9779 9774 3118 9783 9785
= 1 9777
* 9776 1
* 665 717
= 9788 9789
* 836 5
* 9791 1
* 836 59
= 9792 9793
all 9794
spec 86 658 1171
spec 9795 457 9796
spec 9790 3118 9797
subst 9787 9775 9413 9798 9785
subst 9773 9775 9233 9786 9799
refl 9413
law 9801
subst 9772 9413 9233 9800 9802
refl 9234
law 9804
subst 9771 9233 9413 9803 9805
subst 9417 3118 9412 9769 9806
* 9266 1
* 3690 9808
* 9418 9780
= 9809 9810
* 3736 59
* 836 1
* 714 9813
= 9812 9814
all 9815
* 2079 59
* 1076 70
= 9817 9818
all 9819
all 9820
spec 513 168 1171
spec 9821 658 9822
spec 9816 9275 9823
spec 9811 9276 9824
subst 9411 9414 9234 9807 9825
refl 9297
law 9827
subst 9410 9297 9234 9826 9828
refl 9291
law 9830
subst 9409 9234 9297 9829 9831
subst 9296 9299 9282 9407 9832
+ 9288 1
= 9289 9834
refl 9287
law 9836
subst 9835 9232 9235 1171 9837
subst 9290 9291 9282 9833 9838
+ 9268 1
* 4718 9840
+ 9288 9385
= 9841 9842
* 9256 8
+ 9257 9391
= 9844 9845
all 9846
spec 74 3119 1171
spec 9847 9277 9848
spec 9843 1 9849
subst 9285 9287 9282 9839 9850
mp 9283 9284 9851
intro 9852
mp 9274 9279 9853
intro 9854
mp 9265 1171 9855
intro 9856
gen 9857
mp 9238 9254 9858
intro 9859
dne 9860
mp 9231 1171 9861
intro 9862
gen 9863
mp 9123 9222 9864
intro 9865
dne 9866
mp 9120 1171 9867
intro 9868
gen 9869
mp 532 1171 9870
intro 9871
dne 9872
intro 9873
intro 9874
intro 9875
intro 9876
gen 9877
gen 9878
gen 9879
gen 9880
mp 555 9110 9881
intro 9882
* 7182 69
= 9884 1
* 112 83
* 112 69
* 127 9887
= 9888 1
* 112 7515
* 146 148
= 1 9891
spec 9490 70 9491
refl 509
law 9894
subst 9892 509 9890 9893 9895
= 9888 7058
= 9887 1
* 17 148
= 1 9899
= 9899 1
= 9899 70
refl 7515
law 9903
subst 9902 70 2699 8672 9904
subst 9901 9053 8916 9074 9905
subst 9900 7515 8916 9906 9904
* 17 64
= 9460 1
* 1 69
= 9469 59
refl 9910
law 9912
subst 9911 69 7211 8821 9913
* 2699 5
spec 8664 5 8665
* 70 5
= 9481 2699
refl 9917
law 9919
subst 9918 70 2699 8672 9920
= 1 9481
spec 8647 5 8677
subst 9922 9917 9908 9923 9920
subst 9909 9917 9915 9921 9924
subst 9909 9915 9910 9916 9925
subst 9909 9910 8916 9914 9926
= 9887 416
refl 83
law 9929
subst 9928 59 64 8640 9930
subst 9898 9908 8916 9927 9931
subst 9898 8916 7515 9907 9932
refl 9886
law 9934
subst 9897 83 7515 9933 9935
subst 9889 9890 509 9896 9936
spec 7917 59 7920
subst 9885 9886 509 9937 9938
gen 9939
gen 9940
gen 9941
gen 9942
mp 514 9883 9943
intro 9944
spec 496 1 1171
mp 239 9946 1171
* 168 1
* 17 8546
s 9949
= 9948 9950
imp 9951 89
all 9952
imp 9953 89
s 59
* 6 9955
= 9956 500
spec 9952 9955 1171
s 64
* 193 9959
* 1 1
* 1 9961
s 9962
= 9960 9963
subst 257 5 193 1171 2040
* 6 5
s 9966
* 3367 9967
= 9968 1
+ 9961 9962
+ 9961 9970
+ 9961 9971
+ 1 9972
+ 1 9973
+ 1 9974
+ 51 9975
+ 51 9976
* 193 193
* 193 9978
s 9979
* 6 6
* 6 9981
s 9982
= 1 9983
= 9983 1
+ 9976 51
+ 498 499
+ 498 9987
+ 498 9988
+ 5 9989
+ 5 9990
+ 5 9991
+ 51 9992
+ 9993 51
= 9994 1
+ 9975 51
+ 51 9996
+ 9992 51
+ 51 9998
= 9999 235
= 9998 1
+ 51 9974
+ 1 10002
spec 8046 9974 8048
+ 9974 51
+ 1 10005
+ 9991 51
+ 5 10007
= 10008 8
= 10007 1
+ 51 9973
+ 1 10011
spec 8046 9973 8048
+ 9973 51
+ 1 10014
+ 9990 51
+ 5 10016
= 10017 8
= 10016 1
+ 51 9972
+ 1 10020
spec 8046 9972 8048
+ 9972 51
+ 1 10023
+ 9989 51
+ 5 10025
= 10026 8
= 10025 1
+ 51 9971
+ 9961 10029
+ 498 235
+ 498 1
+ 51 10032
= 10031 10033
+ 8546 8
+ 8546 1
+ 5 10036
= 10035 10037
all 10038
spec 34 9961 1171
spec 10039 51 10040
spec 10034 9971 10041
+ 9971 51
+ 9961 10043
+ 9988 51
+ 498 10045
= 10046 10032
= 10045 1
+ 51 9970
+ 9961 10049
spec 10034 9970 10041
+ 9970 51
+ 9961 10052
+ 9987 51
+ 498 10054
= 10055 10032
= 10054 1
+ 51 9962
+ 9961 10058
spec 10034 9962 10041
+ 9962 51
+ 9961 10061
+ 499 51
+ 498 10063
= 10064 10032
+ 499 1
+ 1 499
= 10066 10067
spec 15 9962 1171
spec 10068 51 10069
refl 10062
law 10071
subst 10065 10061 10058 10070 10072
+ 9987 1
+ 498 10066
= 10074 10075
+ 8546 5
+ 10077 1
= 10078 10035
all 10079
spec 23 9961 1171
spec 10080 9962 10081
spec 10076 51 10082
subst 10057 10062 10059 10073 10083
subst 10057 10059 10049 10060 10084
refl 10053
law 10086
subst 10056 10052 10049 10085 10087
+ 9988 1
+ 498 10074
= 10089 10090
spec 10080 9970 10081
spec 10091 51 10092
subst 10048 10053 10050 10088 10093
subst 10048 10050 10029 10051 10094
refl 10044
law 10096
subst 10047 10043 10029 10095 10097
+ 9989 1
+ 498 10089
= 10099 10100
spec 10080 9971 10081
spec 10101 51 10102
subst 10028 10044 10030 10098 10103
subst 10028 10030 10020 10042 10104
refl 10024
law 10106
subst 10027 10023 10020 10105 10107
+ 9990 1
+ 5 10099
= 10109 10110
spec 22 9972 6497
spec 10111 51 10112
subst 10019 10024 10021 10108 10113
subst 10019 10021 10011 10022 10114
refl 10015
law 10116
subst 10018 10014 10011 10115 10117
+ 9991 1
+ 5 10109
= 10119 10120
spec 22 9973 6497
spec 10121 51 10122
subst 10010 10015 10012 10118 10123
subst 10010 10012 10002 10013 10124
refl 10006
law 10126
subst 10009 10005 10002 10125 10127
+ 9992 1
+ 5 10119
= 10129 10130
spec 22 9974 6497
spec 10131 51 10132
subst 10001 10006 10003 10128 10133
subst 10001 10003 9976 10004 10134
refl 9997
law 10136
subst 10000 9996 9976 10135 10137
+ 9993 1
+ 51 10129
= 10139 10140
spec 8595 9975 8596
spec 10141 51 10142
subst 9995 9997 9977 10138 10143
s 9976
= 1 9994
+ 9976 0
s 10147
+ 9993 0
s 10149
= 10150 193
add0 9976
law 10152
refl 10148
law 10154
subst 10151 10147 9976 10153 10155
addS 9976 0
law 10157
subst 9995 10148 10145 10156 10158
refl 9986
law 10160
subst 10146 9986 10145 10159 10161
= 9983 193
= 9982 1
+ 1 9961
+ 1 10165
+ 51 10166
* 235 10167
+ 5 498
+ 5 10169
+ 51 10170
* 6716 10171
= 10172 1
+ 1 9971
+ 10167 10174
+ 5 9988
+ 10171 10176
= 10177 1
+ 10166 10174
+ 51 10179
+ 10170 10176
+ 51 10181
= 10182 235
= 10181 1
+ 10165 10174
+ 1 10185
+ 10169 10176
+ 5 10187
= 10188 8
= 10187 1
+ 9961 10174
+ 1 10191
+ 498 10176
+ 5 10193
= 10194 8
+ 498 8
+ 5 10032
= 10196 10197
spec 10039 1 10040
spec 10198 9971 10199
refl 10192
law 10201
subst 10195 10191 9973 10200 10202
+ 10169 1
= 10204 10197
spec 22 9961 6497
spec 10205 10174 10206
subst 10190 10192 9974 10203 10207
refl 10186
law 10209
subst 10189 10185 9974 10208 10210
+ 10170 1
+ 5 10204
= 10212 10213
spec 22 10165 6497
spec 10214 10174 10215
subst 10184 10186 9975 10211 10216
refl 10180
law 10218
subst 10183 10179 9975 10217 10219
+ 10171 1
+ 51 10212
= 10221 10222
spec 8595 10166 8596
spec 10223 10174 10224
subst 10178 10180 9976 10220 10225
* 51 10167
* 1 10167
+ 10227 10228
* 51 10171
* 5 10171
+ 10230 10231
= 10232 1
+ 10167 10228
+ 10171 10231
= 10235 10221
= 10231 1
* 1 10166
+ 52 10238
* 5 10170
+ 6548 10240
= 10241 1
+ 1 10238
+ 5 10240
= 10244 8
= 10240 1
* 1 10165
+ 9961 10247
* 5 10169
+ 498 10249
= 10250 10032
* 5 8
+ 498 59
= 10252 10253
spec 73 1 6602
spec 10254 9961 10255
refl 10248
law 10257
subst 10251 10247 9970 10256 10258
spec 10254 10165 10255
subst 10246 10248 9971 10259 10260
refl 10243
law 10262
subst 10245 10238 9971 10261 10263
+ 1 10240
= 10241 10265
refl 10239
law 10267
subst 10266 52 1 6610 10268
subst 10242 10243 10174 10264 10269
spec 6617 10166 6618
subst 10237 10239 10174 10270 10271
refl 10234
law 10273
subst 10236 10228 10174 10272 10274
+ 1 10231
= 10232 10276
= 10230 1
* 51 10166
+ 8720 10279
* 51 10170
+ 8720 10281
= 10282 1
+ 51 10279
+ 51 10281
= 10285 235
= 10281 1
* 51 10165
+ 55 10288
* 51 10169
+ 333 10290
= 10291 1
+ 1 10288
+ 5 10290
= 10294 8
= 10290 1
* 51 9961
+ 55 10297
* 51 498
+ 333 10299
= 10300 1
+ 1 10297
+ 5 10299
= 10303 8
spec 56 9961 1171
refl 10302
law 10306
subst 10304 10297 9961 10305 10307
+ 1 10299
= 10300 10309
refl 10298
law 10311
subst 10310 55 1 7117 10312
subst 10301 10302 10165 10308 10313
spec 8014 1 8015
spec 8013 9961 10315
subst 10296 10298 10165 10314 10316
refl 10293
law 10318
subst 10295 10288 10165 10317 10319
+ 1 10290
= 10291 10321
refl 10289
law 10323
subst 10322 55 1 7117 10324
subst 10292 10293 10166 10320 10325
spec 8013 10165 10315
subst 10287 10289 10166 10326 10327
refl 10284
law 10329
subst 10286 10279 10166 10328 10330
+ 1 10281
= 10282 10332
refl 10280
law 10334
subst 10333 8720 51 8735 10335
subst 10283 10284 10167 10331 10336
spec 8742 10166 8743
subst 10278 10280 10167 10337 10338
refl 10229
law 10340
subst 10277 10227 10167 10339 10341
subst 10233 10234 10175 10275 10342
spec 6720 1 6721
spec 6719 10167 10344
subst 10173 10229 10175 10343 10345
subst 10173 10175 9976 10226 10346
* 235 9978
* 6716 9981
= 10349 6717
= 9981 1
* 235 235
* 6716 6716
= 10353 1
+ 235 10165
spec 8594 10165 9188
* 1 235
+ 8740 10357
* 51 6716
* 5 6716
+ 10359 10360
= 10361 1
+ 235 10357
+ 6716 10360
= 10364 8593
= 10360 1
+ 52 9961
+ 6548 498
+ 1 498
= 10368 10369
refl 10367
law 10371
subst 10370 52 1 6610 10372
spec 6617 1 6618
subst 10366 10367 10165 10373 10374
refl 10363
law 10376
subst 10365 10357 10165 10375 10377
+ 1 10360
= 10361 10379
= 10359 1
+ 8720 333
= 10382 1
+ 51 55
+ 51 333
= 10385 235
refl 10384
law 10387
subst 10386 55 1 7117 10388
+ 1 333
= 10382 10390
refl 8741
law 10392
subst 10391 8720 51 8735 10393
subst 10383 10384 235 10389 10394
spec 8742 1 8743
subst 10381 8741 235 10395 10396
refl 10358
law 10398
subst 10380 8740 235 10397 10399
subst 10362 10363 10355 10378 10400
spec 6719 235 10344
subst 10354 10358 10355 10401 10402
subst 10354 10355 10167 10356 10403
* 235 193
* 6716 6
= 10406 6717
refl 10405
law 10408
subst 10407 193 235 9211 10409
* 1 6
= 9981 10411
refl 9978
law 10413
subst 10412 193 235 9211 10414
subst 10351 10405 10352 10410 10415
subst 10351 10352 10167 10404 10416
refl 10348
law 10418
subst 10350 9978 10167 10417 10419
* 1 9981
= 9982 10421
refl 9979
law 10423
subst 10422 193 235 9211 10424
subst 10164 10348 10168 10420 10425
subst 10164 10168 9976 10347 10426
refl 9980
law 10428
subst 10163 9979 9976 10427 10429
subst 9985 10145 9986 10162 10430
subst 9985 9986 9977 10144 10431
subst 9984 9980 9977 10432 10429
+ 51 235
+ 51 10165
* 10434 10435
+ 51 6716
+ 51 10169
* 10437 10438
= 10439 1
+ 1 10174
+ 51 10441
+ 10435 10442
+ 5 10176
+ 51 10444
+ 10438 10445
= 10446 1
+ 10165 10442
+ 51 10448
+ 10169 10445
+ 51 10450
= 10451 235
= 10450 1
+ 9961 10442
+ 1 10454
+ 498 10445
+ 5 10456
= 10457 8
= 10456 1
+ 9961 10441
+ 51 10460
+ 498 10444
+ 51 10462
= 10463 235
= 10462 1
spec 10198 10174 10199
subst 10465 10192 9974 10203 10466
refl 10461
law 10468
subst 10464 10460 9974 10467 10469
spec 10034 10441 10041
subst 10459 10461 10002 10470 10471
refl 10455
law 10473
subst 10458 10454 10002 10472 10474
spec 10205 10442 10206
subst 10453 10455 10003 10475 10476
subst 10453 10003 9976 10004 10477
refl 10449
law 10479
subst 10452 10448 9976 10478 10480
+ 10438 1
+ 51 10204
= 10482 10483
spec 8595 10165 8596
spec 10484 10442 10485
subst 10447 10449 9977 10481 10486
* 51 10435
* 235 10435
+ 10488 10489
* 51 10438
* 6716 10438
+ 10491 10492
= 10493 1
+ 10435 10489
+ 10438 10492
= 10496 10482
= 10492 1
+ 1 9970
+ 10435 10499
+ 5 9987
+ 10438 10501
= 10502 1
+ 10165 10499
+ 51 10504
+ 10169 10501
+ 51 10506
= 10507 235
= 10506 1
+ 9961 10499
+ 1 10510
+ 498 10501
+ 5 10512
= 10513 8
spec 10198 9970 10199
refl 10511
law 10516
subst 10514 10510 10174 10515 10517
spec 10205 10499 10206
subst 10509 10511 10441 10518 10519
refl 10505
law 10521
subst 10508 10504 10441 10520 10522
spec 10484 10499 10485
subst 10503 10505 10442 10523 10524
* 1 10435
+ 10488 10526
* 5 10438
+ 10491 10528
= 10529 1
+ 10435 10526
+ 10438 10528
= 10532 10482
= 10528 1
+ 52 10247
+ 6548 10249
= 10536 1
+ 1 10247
+ 5 10249
= 10539 8
refl 10538
law 10541
subst 10540 10247 9970 10256 10542
+ 1 10249
= 10536 10544
refl 10535
law 10546
subst 10545 52 1 6610 10547
subst 10537 10538 10499 10543 10548
spec 6617 10165 6618
subst 10534 10535 10499 10549 10550
refl 10531
law 10552
subst 10533 10526 10499 10551 10553
+ 1 10528
= 10529 10555
= 10491 1
+ 8720 10288
+ 8720 10290
= 10559 1
+ 51 10288
+ 51 10290
= 10562 235
refl 10561
law 10564
subst 10563 10288 10165 10317 10565
= 10559 10321
refl 10558
law 10568
subst 10567 8720 51 8735 10569
subst 10560 10561 10435 10566 10570
spec 8742 10165 8743
subst 10557 10558 10435 10571 10572
refl 10527
law 10574
subst 10556 10488 10435 10573 10575
subst 10530 10531 10500 10554 10576
spec 6719 10435 10344
subst 10498 10527 10500 10577 10578
subst 10498 10500 10442 10525 10579
refl 10495
law 10581
subst 10497 10489 10442 10580 10582
+ 1 10492
= 10493 10584
refl 10490
law 10586
subst 10585 10488 10435 10573 10587
subst 10494 10495 10443 10583 10588
* 10437 1
+ 55 6717
= 10590 10591
spec 6720 235 6721
spec 10592 10435 10593
subst 10440 10490 10443 10589 10594
subst 10440 10443 9977 10487 10595
* 193 1
s 10597
* 10434 10598
* 10437 9967
= 10600 10590
= 9967 1
+ 10165 51
+ 10169 51
= 10604 1
+ 51 9961
+ 1 10606
spec 8046 9961 8048
+ 9961 51
+ 1 10609
+ 498 51
+ 5 10611
= 10612 8
= 10032 10369
spec 15 9961 1171
spec 10614 51 10615
refl 10610
law 10617
subst 10613 10609 10606 10616 10618
spec 10205 51 10206
subst 10605 10610 10607 10619 10620
subst 10605 10607 10435 10608 10621
s 10165
= 1 10604
+ 10165 0
s 10625
+ 10169 0
s 10627
= 10628 193
add0 10165
law 10630
refl 10626
law 10632
subst 10629 10625 10165 10631 10633
addS 10165 0
law 10635
subst 10605 10626 10623 10634 10636
refl 10603
law 10638
subst 10624 10603 10623 10637 10639
= 9967 193
= 9966 1
* 235 1
* 6716 5
= 10644 1
+ 55 9961
+ 333 498
= 10647 10369
refl 10646
law 10649
subst 10648 55 1 7117 10650
spec 6719 1 10344
subst 10645 10646 10165 10651 10652
= 9966 64
refl 10597
law 10655
subst 10654 193 235 9211 10656
subst 10642 10643 10165 10653 10657
refl 10598
law 10659
subst 10641 10597 10165 10658 10660
subst 10602 10623 10603 10640 10661
subst 10602 10603 10435 10622 10662
refl 10599
law 10664
subst 10601 10598 10435 10663 10665
* 1 9967
= 9968 10667
s 193
= 3367 1
+ 235 51
+ 6716 51
= 10672 1
+ 51 9192
+ 51 9160
= 10675 235
refl 10674
law 10677
subst 10676 9192 235 9194 10678
spec 8594 51 9188
subst 10673 10674 10434 10679 10680
s 235
= 1 10672
+ 235 0
s 10684
+ 6716 0
s 10686
= 10687 193
add0 235
law 10689
refl 10685
law 10691
subst 10688 10684 235 10690 10692
addS 235 0
law 10694
subst 10673 10685 10682 10693 10695
refl 10671
law 10697
subst 10683 10671 10682 10696 10698
= 3367 193
refl 10669
law 10701
subst 10700 193 235 9211 10702
subst 10670 10682 10671 10699 10703
subst 10670 10671 10434 10681 10704
* 10669 10598
refl 10706
law 10707
subst 10668 10669 10434 10705 10708
subst 9969 10599 10436 10666 10709
subst 9969 10436 9977 10596 10710
subst 9969 9977 9980 10433 10711
subst 9964 193 5 9965 10712
mp 9957 9958 10713
intro 10714
mp 9954 1171 10715
intro 10716
gen 10717
mp 196 9947 10718
intro 10719
dne 10720
intro 10721
gen 10722
mp 506 9945 10723
intro 10724
spec 198 1 1171
= 0 1
imp 10727 89
imp 239 10728
spec 189 0 1171
spec 10729 1 10730
mp 239 10731 1171
subst 228 1 0 1171 1533
mp 10727 10732 10733
intro 10734
mp 192 10726 10735
intro 10736
gen 10737
mp 497 10725 10738
intro 10739
imp 484 89
all 10741
= 5111 17
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 762 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
* 193 5
spec 474 10753 1171
spec 10752 17 10754
imp 770 89
all 10756
imp 10757 89
spec 10756 1 1171
imp 5118 770
* 535 1
+ 10761 5
= 10762 658
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 2833 10767
imp 10768 89
imp 10769 2842
all 10770
= 477 665
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 357 10776
imp 10777 89
= 665 359
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 357 10783
imp 10784 89
imp 10778 10785
all 10786
all 10787
spec 488 112 1171
spec 10788 17 10789
spec 10771 5 10790
spec 10760 1 10791
mp 484 10792 1171
mp 366 10759 10793
intro 10794
mp 10758 1171 10795
intro 10796
gen 10797
mp 10742 10755 10798
intro 10799
dne 10800
gen 10801
gen 10802
gen 10803
mp 495 10740 10804
intro 10805
mp 483 1171 5257
intro 10807
dne 10808
mp 357 1171 10809
mp 481 1171 1171
intro 10811
intro 10812
mp 483 1171 10813
intro 10814
dne 10815
spec 614 1 1171
= 277 1
= 1 5270
subst 10819 477 127 1171 5281
subst 10818 477 359 5282 10820
mp 360 10817 10821
intro 10822
mp 616 1171 10823
intro 10824
gen 10825
mp 480 10816 10826
intro 10827
dne 10828
mp 363 10810 10829
intro 10830
intro 10831
gen 10832
gen 10833
gen 10834
gen 10835
mp 489 10806 10836
intro 10837
= 463 168
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 461 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 473 10848
all 10849
= 7 168
imp 10851 89
all 10852
imp 10853 89
+ 9948 5
= 10855 0
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10854 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
ind 473
+ 58 0
= 10867 0
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 406 10872
imp 10873 89
spec 10863 0 1171
mp 406 1171 9125
* 193 0
+ 10877 0
= 10878 0
spec 10869 0 1171
* 6 0
+ 10881 0
= 10882 1
mul0 193
law 10884
add0 10877
law 10886
subst 10883 10877 0 10885 10887
mp 10879 10880 10888
intro 10889
mp 10871 10876 10890
intro 10891
mp 10874 10875 10892
intro 10893
mp 10865 10866 10894
+ 717 5
= 10896 457
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 8215 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
mp 467 1171 1171
intro 10907
intro 10908
mp 469 1171 10909
intro 10910
dne 10911
+ 5320 5
= 10913 707
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 8306 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
= 6 457
imp 10924 89
= 3057 707
imp 10926 89
all 10927
imp 10928 89
+ 717 168
= 10930 457
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
spec 10921 6 1171
imp 9159 89
= 3062 5
imp 10940 89
all 10941
imp 10942 89
imp 10939 10943
imp 2278 10944
spec 210 6 1171
spec 10945 457 10946
mp 4432 10947 1171
mp 10925 10948 1171
mp 10929 1171 10949
+ 462 6
= 10951 168
spec 10932 1 1171
+ 714 168
= 10954 1
s 463
s 5303
= 10957 193
refl 10956
law 10959
subst 10958 463 17 1171 10960
addS 462 5
law 10962
subst 10955 10956 168 10961 10963
mp 10952 10953 10964
intro 10965
mp 10934 10950 10966
intro 10967
mp 10937 10938 10968
intro 10969
mp 10923 1171 10970
intro 10971
+ 717 0
= 10973 457
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 6069 10978
imp 10979 89
spec 10921 0 1171
spec 406 112 1171
mp 6069 1171 10982
* 457 193
+ 10984 0
= 10985 168
spec 10975 193 1171
+ 5747 0
= 10988 1
+ 462 457
= 5588 1
+ 64 1
+ 64 168
= 10992 10993
= 1 707
= 1 168
refl 6
law 10997
subst 10996 6 457 1171 10998
refl 457
law 11000
subst 10995 457 6 10999 11001
+ 58 6
refl 11003
law 11004
subst 10994 6 457 11002 11005
subst 10991 10951 168 10964 11006
mulS 457 1
law 11008
add0 10984
law 11010
subst 10989 10984 10990 11009 11011
subst 10989 10990 168 11007 11012
mp 10986 10987 11013
intro 11014
mp 10977 10983 11015
intro 11016
mp 10980 10981 11017
intro 11018
mp 10923 1171 11019
intro 11020
mp 10925 10972 11021
intro 11022
dne 11023
mp 10923 1171 11024
intro 11025
gen 11026
mp 466 10912 11027
intro 11028
dne 11029
intro 11030
mp 469 1171 5478
intro 11032
dne 11033
mp 461 11031 11034
mp 10906 1171 11035
intro 11036
gen 11037
mp 472 1171 11038
intro 11039
dne 11040
intro 11041
gen 11042
mp 10850 10895 11043
gen 11044
mp 475 10838 11045
intro 11046
= 8 457
imp 11048 89
all 11049
imp 11050 89
imp 11051 225
imp 239 11052
all 11053
imp 11054 446
imp 11055 89
imp 11056 89
imp 239 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 454 11062
all 11063
= 8 0
imp 11065 89
all 11066
imp 11067 89
imp 11068 225
imp 239 11069
all 11070
imp 11071 200
imp 11072 89
imp 11073 89
imp 239 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
ind 454
= 59 168
imp 11081 89
all 11082
imp 11083 89
imp 11068 11084
imp 239 11085
all 11086
imp 102 89
imp 11087 11088
imp 11089 89
imp 11090 89
imp 406 11091
imp 11092 89
spec 11077 193 1171
= 235 0
imp 11095 89
all 11096
imp 11097 89
spec 181 0 1171
imp 108 239
imp 292 11100
all 11101
spec 125 51 1171
spec 11102 1 11103
spec 11101 0 11104
mp 239 11105 1171
mp 11068 11106 1171
mp 11098 11099 11107
intro 11108
dne 11109
intro 11110
intro 11111
gen 11112
mp 11087 1171 11113
mp 102 11114 5093
intro 11115
mp 11090 10876 11116
intro 11117
mp 11093 11094 11118
intro 11119
mp 11079 11080 11120
= 8 707
imp 11122 89
all 11123
imp 11124 89
imp 11125 225
imp 239 11126
all 11127
imp 781 89
imp 11128 11129
imp 11130 89
imp 11131 89
imp 239 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
* 5 168
= 235 11138
imp 11139 89
all 11140
imp 11141 89
* 17 457
= 59 11143
imp 11144 89
all 11145
imp 11146 89
imp 11051 11147
imp 239 11148
all 11149
= 113 11138
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
imp 11150 11155
imp 11156 89
imp 11157 89
imp 11142 11158
imp 11159 89
spec 11135 10411 1171
= 235 168
imp 11162 89
all 11163
imp 11164 89
spec 413 6 2042
mp 239 11166 1171
spec 406 5 1171
mp 11165 11167 11168
mp 11142 1171 11169
imp 10996 89
= 70 112
imp 11172 89
all 11173
imp 11174 89
= 70 148
imp 11176 89
all 11177
imp 11178 89
imp 11175 11179
spec 427 1 1171
spec 426 5 11181
spec 11180 168 11182
imp 522 256
imp 239 11184
spec 11185 1 1171
mp 239 11186 1171
spec 429 17 8428
spec 209 168 5843
mp 11051 11189 1171
mp 11171 11190 1171
mp 461 11188 11191
mp 442 11187 11192
mp 225 11183 11193
mp 11147 1171 11194
intro 11195
= 64 11138
spec 11145 5 1171
= 2699 11143
subst 228 1 168 1171 1533
* 1 457
= 462 11201
spec 66 168 1171
spec 11202 5 11203
subst 11199 168 1 11200 11204
mp 11197 11198 11205
intro 11206
mp 11147 1171 11207
intro 11208
mp 11171 11196 11209
intro 11210
dne 11211
intro 11212
intro 11213
gen 11214
mp 11150 1171 11215
= 8 11138
imp 11217 89
all 11218
imp 11219 89
spec 4218 1 4219
spec 6010 10411 11221
mp 121 11222 1171
spec 437 1 1171
spec 436 6 11224
mp 11165 11225 11168
mp 11220 11223 11226
mp 11154 11216 11227
intro 11228
mp 11157 11170 11229
intro 11230
mp 11160 11161 11231
intro 11232
intro 11233
mp 121 1171 1171
intro 11235
intro 11236
mp 447 1171 11237
intro 11238
dne 11239
mp 121 11234 11240
intro 11241
mp 445 1171 1171
intro 11243
intro 11244
mp 447 1171 11245
intro 11246
dne 11247
mp 445 11242 11248
intro 11249
mp 448 1171 1171
intro 11251
intro 11252
mp 450 1171 11253
intro 11254
dne 11255
mp 448 11250 11256
intro 11257
mp 450 1171 4389
intro 11259
dne 11260
mp 239 11258 11261
intro 11262
mp 451 11263 1171
mp 11137 1171 11264
intro 11265
gen 11266
mp 453 1171 11267
intro 11268
dne 11269
intro 11270
gen 11271
mp 11064 11121 11272
gen 11273
mp 456 11047 11274
intro 11275
+ 6551 1
= 11277 69
imp 11278 89
all 11279
imp 11280 89
= 25 6551
imp 11282 89
all 11283
imp 11284 89
= 113 7399
imp 11286 89
all 11287
imp 11288 89
+ 7399 1
= 11290 5
imp 11291 89
all 11292
imp 11293 89
imp 11294 121
imp 11289 11295
spec 6011 6548 6012
spec 11296 59 11297
= 5 6548
spec 5850 6548 5851
= 1 6551
refl 6548
law 11302
subst 11301 6548 5 6574 11303
mp 11299 11300 11304
mp 11285 11298 11305
= 11290 148
imp 11307 89
all 11308
imp 11309 89
imp 239 11310
imp 8237 11311
= 147 7410
imp 11313 89
all 11314
imp 11315 89
imp 108 11316
imp 6061 11317
all 11318
= 3955 112
imp 11320 89
all 11321
imp 11322 89
* 277 17
+ 11324 1
= 11325 148
imp 11326 89
all 11327
imp 11328 89
imp 108 11329
imp 11323 11330
all 11331
all 11332
spec 157 5 1171
spec 11333 5 11334
spec 11319 51 11335
spec 11312 1 11336
mp 4424 11337 4426
mp 239 11338 1171
mp 11281 11306 11339
intro 11340
gen 11341
gen 11342
mp 438 11276 11343
intro 11344
+ 9162 1
= 11346 9160
imp 11347 89
all 11348
imp 11349 89
= 7278 18
imp 11351 89
all 11352
imp 11353 89
imp 11354 6008
all 11355
spec 166 5 1171
spec 11356 1 11357
spec 164 51 11358
= 169 9160
imp 11360 89
all 11361
imp 11362 89
= 11346 168
imp 11364 89
all 11365
imp 11366 89
+ 7562 1
= 11368 457
imp 11369 89
all 11370
imp 11371 89
= 11368 5
imp 11373 89
all 11374
imp 11375 89
imp 2278 11376
imp 11372 11377
+ 6728 1
= 11379 17
imp 11380 89
all 11381
imp 11382 89
= 11379 5
imp 11384 89
all 11385
imp 11386 89
imp 108 11387
imp 11383 11388
all 11389
spec 125 9160 1171
spec 11390 6 11391
spec 11378 9192 11392
= 9160 6
imp 9164 11376
spec 110 9160 1171
spec 11395 6 11396
subst 10996 6 6716 9181 10998
subst 9164 6716 6 11398 9161
mp 11394 11397 11399
mp 11367 11393 11400
= 7 9160
imp 11402 89
all 11403
imp 11404 89
= 811 168
imp 11406 89
all 11407
imp 11408 89
imp 186 2278
imp 11409 11410
spec 2291 193 2292
spec 11411 9192 11412
mp 173 11413 1171
= 193 9192
imp 9191 186
spec 110 193 1171
spec 11416 9192 11417
subst 9195 9192 235 9194 9209
subst 9191 235 9192 11419 9211
mp 11415 11418 11420
mp 11405 11414 11421
mp 11363 11401 11422
mp 11350 11359 11423
intro 11424
gen 11425
gen 11426
mp 431 11345 11427
intro 11428
= 7058 507
imp 11430 89
all 11431
imp 11432 89
* 112 64
= 11434 69
spec 11431 64 1171
* 127 7211
= 11437 1
* 416 5
* 7410 17
= 11440 2699
refl 11439
law 11442
subst 11441 416 17 1171 11443
= 1 11440
spec 7918 1 7919
spec 7445 5 11446
subst 11445 11439 11434 11447 11443
subst 11438 11439 69 11444 11448
mp 11435 11436 11449
intro 11450
mp 11433 1171 11451
intro 11452
gen 11453
mp 419 1171 11454
intro 11455
dne 11456
intro 11457
gen 11458
gen 11459
gen 11460
mp 428 11429 11461
intro 11462
+ 8720 1
= 11464 69
imp 11465 89
all 11466
imp 11467 89
= 235 8720
imp 11469 89
all 11470
imp 11471 89
= 11464 5
imp 11473 89
all 11474
imp 11475 89
imp 11476 239
imp 11472 11477
spec 11102 8720 11103
spec 11478 59 11479
= 51 8720
= 51 1
imp 11482 239
spec 110 51 1171
spec 11483 8720 11484
= 1 8720
refl 8720
law 11487
subst 11486 8720 51 8735 11488
mp 11481 11485 11489
mp 11472 11480 11490
= 11464 148
imp 11492 89
all 11493
imp 11494 89
imp 239 11495
imp 643 11496
= 6080 7410
imp 11498 89
all 11499
imp 11500 89
imp 108 11501
imp 518 11502
all 11503
spec 6095 5 6096
spec 11504 51 11505
spec 11497 1 11506
mp 292 11507 1171
mp 239 11508 1171
mp 11468 11491 11509
intro 11510
intro 11511
gen 11512
gen 11513
mp 415 11463 11514
intro 11515
imp 97 406
spec 175 0 1171
spec 11517 1 11518
mp 97 11519 8197
gen 11520
mp 407 11516 11521
intro 11522
= 51 340
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 338 11528
imp 11529 89
= 51 359
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 357 11535
imp 11536 89
s 7706
+ 11538 1
= 11539 372
imp 11540 89
all 11541
imp 11542 89
+ 377 7706
= 51 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11543 11549
imp 11550 89
imp 11537 11551
imp 351 11552
all 11553
all 11554
imp 11530 89
imp 11555 11556
imp 11557 89
imp 11558 89
imp 11530 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
spec 399 51 1171
s 8720
= 217 11566
imp 11567 89
all 11568
imp 11569 89
* 1 11566
+ 11571 51
= 51 11572
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 11570 11577
imp 11578 89
* 168 51
s 11580
= 7 11581
imp 11582 89
all 11583
imp 11584 89
* 1 11581
+ 11586 5
= 51 11587
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
imp 11585 11592
imp 11593 89
s 7187
+ 11595 1
* 370 51
s 11597
= 11596 11598
imp 11599 89
all 11600
imp 11601 89
* 1 11598
+ 11603 7187
= 51 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11602 11609
imp 11610 89
imp 11594 11611
imp 351 11612
all 11613
all 11614
imp 11579 89
imp 11615 11616
imp 11617 89
imp 11618 89
imp 11579 11619
imp 11620 89
spec 11562 51 1171
+ 216 0
= 11623 11566
spec 11568 0 1171
= 11623 1
+ 51 51
= 1 11566
= 11566 1
= 1 11627
= 11627 1
+ 51 0
s 11632
= 11633 193
add0 51
law 11635
refl 11633
law 11637
subst 11634 11632 51 11636 11638
addS 51 0
law 11640
subst 11631 11633 216 11639 11641
refl 11627
law 11643
subst 11630 11627 216 11642 11644
= 11566 193
refl 11566
law 11647
subst 11646 8720 51 8735 11648
subst 11629 216 11627 11645 11649
subst 11628 11566 11627 11650 11648
+ 11627 0
add0 11627
law 11653
= 11623 9197
refl 11623
law 11656
subst 11655 216 11627 11645 11657
subst 11626 11652 11627 11654 11658
subst 11626 11627 11566 11651 11659
mp 11624 11625 11660
intro 11661
mp 11570 1171 11662
* 0 11566
+ 11664 51
= 51 11665
spec 11574 0 1171
= 1 11665
= 11665 1
+ 0 51
spec 3 51 1171
= 11665 9192
= 11664 1
* 0 11627
spec 49 11627 1171
= 11664 48
refl 11664
law 11677
subst 11676 11566 11627 11650 11678
subst 11673 11674 0 11675 11679
refl 11665
law 11681
subst 11672 11664 0 11680 11682
subst 11669 11670 51 11671 11683
subst 11668 11665 51 11684 11682
mp 11666 11667 11685
intro 11686
mp 11576 11663 11687
intro 11688
mp 11579 1171 11689
mp 11615 1171 4488
mp 11579 11691 11689
intro 11692
mp 11618 11690 11693
intro 11694
mp 11621 11622 11695
intro 11696
mp 11564 11565 11697
intro 11698
gen 11699
mp 402 11523 11700
intro 11701
mp 317 1171 1171
intro 11703
intro 11704
mp 319 1171 11705
intro 11706
dne 11707
mp 257 1171 1171
intro 11709
intro 11710
mp 316 11708 11711
intro 11712
dne 11713
subst 1263 1 17 11714 1171
mp 296 1171 1171
intro 11716
intro 11717
mp 298 1171 11718
intro 11719
dne 11720
mp 293 1171 1171
intro 11722
intro 11723
mp 295 11721 11724
intro 11725
dne 11726
subst 257 5 112 11727 2040
subst 1788 5 17 11715 11728
intro 11729
mp 322 1171 11730
subst 228 1 17 11714 1533
subst 1788 17 1 11732 1171
subst 1263 112 1 11733 11727
intro 11734
mp 323 11731 11735
intro 11736
intro 11737
intro 11738
gen 11739
gen 11740
gen 11741
gen 11742
mp 332 11702 11743
intro 11744
mp 266 1171 1171
intro 11746
intro 11747
mp 268 1171 11748
intro 11749
dne 11750
mp 228 1171 1171
intro 11752
intro 11753
mp 265 11751 11754
intro 11755
dne 11756
intro 11757
gen 11758
gen 11759
mp 272 11745 11760
intro 11761
mp 234 1171 1171
= 235 216
imp 11764 89
all 11765
imp 11766 89
imp 221 239
imp 11767 11768
spec 11102 216 11103
spec 11769 1 11770
spec 102 51 1171
mp 11767 11771 11772
mp 221 1171 1171
intro 11774
intro 11775
mp 233 1171 11776
intro 11777
dne 11778
mp 221 11773 11779
mp 239 1171 11780
mp 240 11781 1533
intro 11782
mp 243 11763 11783
intro 11784
intro 11785
gen 11786
mp 248 11762 11787
intro 11788
spec 2291 1 2292
spec 8191 5 11790
spec 3348 1 3349
mp 108 11792 1171
mp 187 11793 1171
mp 186 11791 11794
mp 204 11795 1171
mp 4469 4470 11796
intro 11797
dne 11798
intro 11799
intro 11800
gen 11801
gen 11802
mp 215 11789 11803
intro 11804
mp 192 10726 1171
= 708 112
imp 11807 89
all 11808
imp 11809 89
spec 11808 1 1171
+ 707 5
= 11812 1
= 1 133
refl 135
law 11815
subst 11814 135 17 1171 11816
subst 308 17 135 11817 1798
= 11812 128
+ 51 4225
+ 112 193
+ 127 6
= 1 11822
= 11822 1
+ 112 235
+ 127 6716
= 11826 1
+ 51 113
+ 51 4039
= 11829 235
spec 6952 1 6953
refl 11828
law 11832
subst 11830 113 4225 11831 11833
+ 127 235
+ 51 128
= 11835 11836
spec 6964 51 6965
spec 11837 1 11838
subst 11827 11828 11820 11834 11839
= 11822 128
refl 11821
law 11842
subst 11841 193 235 9211 11843
subst 11824 11825 11820 11840 11844
subst 11823 11821 11820 11845 11843
+ 7354 1
+ 6697 5
= 11848 1
+ 6697 1
= 11850 11836
spec 8595 112 8596
spec 11851 1 11852
subst 11849 11828 11820 11834 11853
= 11812 13
refl 811
law 11856
subst 11855 457 7354 7580 11857
subst 11813 11847 11820 11854 11858
subst 11813 11820 11821 11846 11859
subst 11819 193 5 9965 11860
subst 11813 135 17 11818 11861
mp 8186 11811 11862
intro 11863
mp 11810 1171 11864
intro 11865
gen 11866
mp 196 11806 11867
intro 11868
dne 11869
mp 8189 1171 11870
intro 11871
= 112 113
= 1 7566
refl 9167
law 11875
subst 11874 9167 17 9582 11876
subst 11873 0 1 10733 11877
subst 2575 25 5 1171 11878
mp 37 1171 11879
intro 11880
dne 11881
mp 8189 1171 11882
intro 11883
mp 192 11872 11884
intro 11885
dne 11886
mp 8189 1171 11887
intro 11888
gen 11889
mp 107 1171 11890
intro 11891
dne 11892
intro 11893
intro 11894
gen 11895
gen 11896
mp 211 11805 11897
intro 11898
imp 186 89
= 8 168
imp 11901 89
all 11902
imp 11903 89
imp 11900 11904
all 11905
imp 206 11906
all 11907
imp 97 89
imp 11909 11068
all 11910
ind 206
mp 97 1171 8197
intro 11913
dne 11914
intro 11915
gen 11916
mp 11911 11912 11917
= 25 457
imp 11919 89
all 11920
imp 11921 89
spec 175 1 1171
spec 174 17 11923
imp 11129 522
spec 11925 1 1171
= 708 6
imp 11927 89
all 11928
imp 11929 89
imp 781 11930
spec 175 17 1171
spec 11931 1 11932
mp 121 11933 1171
subst 2288 193 5 9965 11934
mp 8189 1171 11935
intro 11936
mp 446 11926 11937
mp 442 11924 11938
subst 11125 193 5 9965 11939
mp 11922 1171 11940
intro 11941
gen 11942
mp 196 11806 11943
intro 11944
dne 11945
mp 11904 1171 11946
intro 11947
spec 97 6 1171
subst 11051 0 1 10733 11949
mp 11904 1171 11950
intro 11951
mp 192 11948 11952
intro 11953
dne 11954
intro 11955
gen 11956
intro 11957
gen 11958
mp 11908 11918 11959
mp 207 11899 11960
intro 11961
= 193 0
imp 11963 89
= 6 193
imp 11965 89
all 11966
imp 11967 89
imp 11964 11968
imp 198 11969
all 11970
= 0 0
imp 11972 89
= 0 193
imp 11974 89
all 11975
imp 11976 89
imp 11973 11977
ind 198
refl 0
law 11980
mp 11972 1171 11981
intro 11982
dne 11983
intro 11984
mp 11978 11979 11985
= 193 193
spec 11966 1 1171
refl 193
law 11989
mp 11987 11988 11990
intro 11991
intro 11992
intro 11993
gen 11994
mp 11971 11986 11995
mp 199 11962 11996
intro 11997
mp 186 11791 1171
spec 110 1 1171
spec 109 5 12000
subst 257 5 1 1171 2040
mp 228 12001 12002
mp 204 11999 12003
mp 4469 4470 12004
intro 12005
intro 12006
gen 12007
gen 12008
mp 190 11998 12009
intro 12010
nz 1
law 12012
+ 5 193
= 12014 9165
+ 1 6
= 12016 9197
= 6 0
imp 12017 12018
+ 1 168
= 12020 13
= 168 5
imp 12021 12022
all 12023
spec 46 193 1171
spec 12024 0 12025
spec 12019 5 12026
+ 17 6
= 12028 1
= 1 9167
refl 9165
law 12031
subst 12030 9165 5 9171 12032
subst 9143 5 9165 12033 1171
+ 17 6716
= 12035 1
+ 17 235
= 12037 9153
spec 6806 51 6807
spec 12038 1 12039
subst 12036 8045 9140 9151 12040
= 12028 25
refl 12014
law 12043
subst 12042 193 235 9211 12044
subst 12029 8044 9140 12041 12045
subst 12029 9140 7 9186 12046
subst 12029 7 9165 12034 12047
mp 12015 12027 12048
mp 11963 12013 12049
mp 89 1171 12050
intro 12051
gen 12052
mp 179 1171 12053
intro 12054
dne 12055
intro 12056
gen 12057
mp 182 12011 12058
intro 12059
spec 11407 1 1171
+ 457 5
= 12062 193
= 1 135
refl 25
law 12065
subst 12064 25 5 1171 12066
subst 257 5 25 12067 2040
= 12062 1
+ 51 42
s 25
s 135
= 1 12072
= 12072 1
+ 42 51
+ 5 112
+ 12076 51
= 12077 1
+ 1 9144
spec 8046 17 8048
+ 1 9162
+ 5 7562
= 12082 8
refl 12081
law 12084
subst 12083 9162 9144 9577 12085
+ 12076 1
= 12087 6804
spec 22 17 6497
spec 12088 51 12089
subst 12078 12081 12079 12086 12090
subst 12078 12079 12070 12080 12091
s 42
= 1 12077
+ 42 0
s 12095
+ 12076 0
s 12097
= 12098 193
add0 42
law 12100
refl 12096
law 12102
subst 12099 12095 42 12101 12103
addS 42 0
law 12105
subst 12078 12096 12093 12104 12106
refl 12075
law 12108
subst 12094 12075 12093 12107 12109
= 12072 193
spec 4226 1 4227
refl 12071
law 12113
subst 12111 25 42 12112 12114
subst 12074 12093 12075 12110 12115
subst 12074 12075 12070 12092 12116
subst 12073 12071 12070 12117 12114
+ 7354 5
= 12119 1
+ 51 135
= 12121 235
refl 9153
law 12123
subst 12122 25 42 12112 12124
= 11847 11828
spec 8595 17 8596
spec 12126 1 12127
subst 12120 9153 12070 12125 12128
= 12062 13
refl 169
law 12131
subst 12130 168 9144 9592 12132
subst 12069 9152 12070 12129 12133
subst 12069 12070 12071 12118 12134
subst 12063 25 5 12068 12135
mp 170 12061 12136
intro 12137
mp 11409 1171 12138
intro 12139
gen 12140
mp 107 1171 12141
intro 12142
dne 12143
intro 12144
gen 12145
gen 12146
mp 176 12060 12147
intro 12148
spec 130 1 1171
+ 113 5
= 12151 18
= 7278 113
= 4039 112
imp 12153 12154
= 3906 8
= 3905 5
imp 12156 12157
all 12158
spec 40 113 1171
spec 12159 17 12160
spec 12155 5 12161
+ 4039 17
= 12163 1
+ 1 12076
+ 133 5
= 1 12166
= 12166 1
+ 17 127
+ 12169 5
= 12170 1
+ 5 4225
spec 32 112 6822
+ 17 4039
= 12174 25
refl 6804
law 12176
subst 12175 113 4225 11831 12177
+ 12169 1
+ 17 128
= 12179 12180
spec 6454 112 6455
spec 12181 1 12182
subst 12171 6804 12172 12178 12183
subst 12171 12172 12165 12173 12184
= 12166 13
spec 6952 5 6953
refl 159
law 12188
subst 12186 135 12076 12187 12189
subst 12168 12087 12165 12185 12190
subst 12167 159 12165 12191 12189
+ 4225 5
+ 5 127
+ 12194 17
= 12195 1
+ 1 135
+ 5 133
= 12198 8
refl 12197
law 12200
subst 12199 135 12076 12187 12201
+ 12194 1
= 12203 6973
spec 22 112 6497
spec 12204 5 12205
subst 12196 12197 12165 12202 12206
= 12163 42
refl 12151
law 12209
subst 12208 113 4225 11831 12210
subst 12164 12193 12165 12207 12211
subst 12164 12165 159 12192 12212
subst 12164 159 18 1171 12213
mp 12152 12162 12214
mp 114 12150 12215
intro 12216
mp 132 1171 12217
intro 12218
gen 12219
mp 162 1171 12220
intro 12221
dne 12222
intro 12223
gen 12224
gen 12225
gen 12226
mp 167 12149 12227
intro 12228
* 277 112
+ 12230 1
= 12231 146
imp 12232 89
all 12233
imp 12234 89
* 658 127
+ 12236 1
= 12237 12230
imp 12238 89
all 12239
imp 12240 89
+ 7187 7058
+ 12230 12242
= 12243 146
spec 12239 12242 1171
+ 2868 64
+ 12236 12246
= 12247 1103
= 1 6341
refl 625
law 12250
subst 12249 625 127 1171 12251
subst 5272 127 625 12252 5274
* 6341 5
+ 2868 12254
+ 12236 12255
* 6341 1
= 12256 12257
= 1 4039
refl 113
law 12260
subst 12259 113 17 1171 12261
subst 308 17 113 12262 1798
= 12256 1
+ 7187 943
+ 1586 12265
+ 64 12266
* 625 113
* 6341 4039
= 1 12269
= 12269 1
+ 5 277
* 12272 4225
+ 17 658
* 12274 12194
= 12275 1
+ 64 7187
+ 1586 943
+ 12277 12278
+ 7211 2868
+ 983 2776
+ 12280 12281
= 12282 1
+ 7187 12278
+ 64 12284
+ 2868 12281
+ 7211 12286
= 12287 7229
+ 2868 6424
+ 983 8580
= 12289 12290
spec 9636 1586 9637
spec 12291 943 12292
refl 12285
law 12294
subst 12288 12284 12266 12293 12295
+ 12280 1
+ 7211 8580
= 12297 12298
spec 7345 7187 7346
spec 12299 12278 12300
subst 12283 12285 12267 12296 12301
* 5 4225
* 277 4225
+ 12303 12304
* 17 12194
* 658 12194
+ 12306 12307
= 12308 1
+ 12277 12304
+ 12280 12307
= 12311 12297
= 12307 1
+ 6713 12230
+ 7032 12236
= 12315 1
+ 1586 12230
+ 983 12236
= 12318 6424
spec 7039 112 7040
refl 12317
law 12321
subst 12319 12230 943 12320 12322
+ 1 12236
= 12315 12324
refl 12314
law 12326
subst 12325 6713 1586 7041 12327
subst 12316 12317 12278 12323 12328
* 658 8
+ 7032 7038
= 12330 12331
* 665 8
* 665 5
+ 12334 9780
= 12333 12335
all 12336
spec 74 277 1171
spec 12337 1 12338
spec 12332 112 12339
subst 12313 12314 12278 12329 12340
refl 12310
law 12342
subst 12312 12304 12278 12341 12343
+ 1 12307
= 12308 12345
= 12306 1
+ 59 7187
+ 69 2868
= 12349 9456
refl 12348
law 12351
subst 12350 59 64 8640 12352
spec 6565 1 6566
spec 72 112 12354
subst 12347 12348 12277 12353 12355
refl 12305
law 12357
subst 12346 12303 12277 12356 12358
subst 12309 12310 12279 12344 12359
* 12274 1
+ 70 7038
= 12361 12362
* 135 1
+ 416 59
= 12364 12365
all 12366
spec 80 5 1171
spec 12367 277 12368
spec 12363 4225 12369
subst 12276 12305 12279 12360 12370
subst 12276 12279 12267 12302 12371
* 12272 113
* 12274 4039
= 12374 12361
refl 12373
law 12376
subst 12375 113 4225 11831 12377
* 1 4039
= 12269 12379
spec 6659 5 6660
refl 12268
law 12382
subst 12380 625 12272 12381 12383
subst 12271 12373 12273 12378 12384
subst 12271 12273 12267 12372 12385
subst 12270 12268 12267 12386 12383
+ 1586 7187
+ 64 12388
+ 943 12389
+ 983 2868
+ 7211 12391
+ 2776 12392
= 12393 1
+ 943 12388
+ 64 12395
+ 2776 12391
+ 7211 12397
= 12398 7229
= 12397 1
+ 943 7187
+ 1586 12401
+ 2776 2868
+ 983 12403
= 12404 6424
+ 2776 1
+ 1 2776
= 12406 12407
spec 15 943 1171
spec 12408 7187 12409
refl 12402
law 12411
subst 12405 12401 12265 12410 12412
+ 2776 6424
+ 983 12406
= 12414 12415
+ 2803 8
+ 2803 1
+ 5 12418
= 12417 12419
all 12420
spec 34 943 1171
spec 12421 1586 12422
spec 12416 7187 12423
subst 12400 12402 12266 12413 12424
refl 12396
law 12426
subst 12399 12395 12266 12425 12427
+ 2776 7229
+ 7211 12406
= 12429 12430
spec 12421 64 12422
spec 12431 12388 12432
subst 12394 12396 12267 12428 12433
* 625 1
+ 7187 12435
+ 943 12436
+ 2776 12255
= 12438 12406
= 12255 1
+ 64 1586
+ 7187 12441
+ 7211 983
+ 2868 12443
= 12444 1
+ 7187 1586
+ 64 12446
+ 2868 983
+ 7211 12448
= 12449 7229
spec 9457 1586 9458
refl 12447
law 12452
subst 12450 12446 12388 12451 12453
+ 2868 7229
= 12455 12298
spec 9636 64 9637
spec 12456 1586 12457
subst 12445 12447 12389 12454 12458
= 12255 8580
= 12254 1
* 12272 1
* 12274 5
= 12463 1
+ 59 6713
+ 69 7032
= 12466 1
+ 64 6713
+ 7211 7032
= 12469 7229
refl 12468
law 12471
subst 12470 6713 1586 7041 12472
= 12466 7045
refl 12465
law 12475
subst 12474 59 64 8640 12476
subst 12467 12468 12441 12473 12477
spec 12363 1 12369
subst 12464 12465 12441 12478 12479
= 12254 64
refl 12435
law 12482
subst 12481 625 12272 12381 12483
subst 12461 12462 12441 12480 12484
refl 12436
law 12486
subst 12460 12435 12441 12485 12487
subst 12440 12442 12389 12459 12488
refl 12437
law 12490
subst 12439 12436 12389 12489 12491
+ 1 12255
= 12256 12493
+ 12230 12436
refl 12495
law 12496
subst 12494 12230 943 12320 12497
subst 12264 12437 12390 12492 12498
subst 12264 12390 12267 12434 12499
subst 12264 12267 12268 12387 12500
subst 12258 113 17 12263 12501
subst 12248 625 127 12253 12502
mp 12244 12245 12503
intro 12504
mp 12241 1171 12505
intro 12506
gen 12507
mp 116 1171 12508
intro 12509
dne 12510
mp 12235 1171 12511
intro 12512
gen 12513
mp 131 1171 12514
intro 12515
dne 12516
intro 12517
intro 12518
gen 12519
gen 12520
gen 12521
gen 12522
mp 158 12229 12523
intro 12524
+ 277 112
+ 12526 1
= 12527 133
imp 12528 89
all 12529
imp 12530 89
+ 658 127
+ 12532 1
= 12533 12526
imp 12534 89
all 12535
imp 12536 89
+ 12526 8
= 12538 133
spec 12535 8 1171
+ 12532 18
= 12541 4225
+ 6341 1
= 12541 12543
= 12541 1
+ 112 277
+ 5 12546
+ 1 12547
+ 625 113
+ 6341 4039
= 1 12550
= 12550 1
+ 12272 4225
+ 12274 12194
= 12554 1
+ 1 12546
+ 5 12556
spec 32 12546 6822
+ 277 4225
+ 5 12559
+ 658 12194
+ 17 12561
= 12562 25
= 12561 1
+ 1 12526
+ 5 12532
= 12566 8
spec 6659 112 6660
refl 12565
law 12569
subst 12567 12526 12546 12568 12570
+ 658 8
+ 5 3967
= 12572 12573
+ 665 8
+ 5 2261
= 12575 12576
all 12577
spec 34 277 1171
spec 12578 1 12579
spec 12574 112 12580
subst 12564 12565 12556 12571 12581
refl 12560
law 12583
subst 12563 12559 12556 12582 12584
+ 12274 1
+ 17 3967
= 12586 12587
spec 6454 277 6455
spec 12588 4225 12589
subst 12555 12560 12557 12585 12590
subst 12555 12557 12548 12558 12591
+ 12272 113
+ 12274 4039
= 12594 12586
refl 12593
law 12596
subst 12595 113 4225 11831 12597
+ 1 4039
= 12550 12599
refl 12549
law 12601
subst 12600 625 12272 12381 12602
subst 12552 12593 12553 12598 12603
subst 12552 12553 12548 12592 12604
subst 12551 12549 12548 12605 12602
+ 12546 13
+ 127 658
+ 12608 6506
= 12609 1
+ 1 12272
+ 112 12611
+ 5 12274
+ 127 12613
= 12614 1
+ 112 12272
+ 1 12616
+ 127 12274
+ 5 12618
= 12619 8
+ 127 25
= 12621 12180
spec 6964 5 6965
spec 12622 277 12623
refl 12617
law 12625
subst 12620 12616 12547 12624 12626
spec 6974 12272 6975
subst 12615 12617 12548 12627 12628
+ 277 13
+ 112 12630
+ 658 6506
+ 127 12632
= 12633 128
= 12632 1
+ 1 625
+ 5 6341
= 12637 8
refl 12636
law 12639
subst 12638 625 12272 12381 12640
spec 12574 5 12580
subst 12635 12636 12611 12641 12642
refl 12631
law 12644
subst 12634 12630 12611 12643 12645
+ 12608 1
+ 127 3967
= 12647 12648
+ 625 1
= 12650 6961
all 12651
spec 23 112 1171
spec 12652 277 12653
spec 12649 13 12654
subst 12610 12631 12612 12646 12655
subst 12610 12612 12548 12629 12656
+ 12546 8
+ 12608 18
= 12659 12647
refl 12658
law 12661
subst 12660 8 13 6764 12662
+ 1 18
= 12541 12664
refl 12538
law 12666
subst 12665 12526 12546 12568 12667
subst 12545 12658 12607 12663 12668
subst 12545 12607 12548 12657 12669
subst 12545 12548 12549 12606 12670
subst 12544 113 17 12263 12671
subst 12542 625 127 12253 12672
mp 12539 12540 12673
intro 12674
mp 12537 1171 12675
intro 12676
gen 12677
mp 116 1171 12678
intro 12679
dne 12680
mp 12531 1171 12681
intro 12682
gen 12683
mp 131 1171 12684
intro 12685
dne 12686
intro 12687
intro 12688
gen 12689
gen 12690
gen 12691
gen 12692
mp 145 12525 12693
intro 12694
= 6972 17
spec 11321 8 1171
+ 277 18
= 12698 1
= 12698 13
= 1 3905
subst 12701 4039 112 1171 4046
refl 112
law 12703
subst 282 112 4039 12702 12704
+ 1 12194
+ 3905 5
= 1 12707
= 12707 1
+ 4222 5
= 12710 1
+ 5 5305
spec 32 127 6822
+ 17 625
= 12714 25
spec 6729 1 6730
refl 6973
law 12717
subst 12715 128 5305 12716 12718
+ 4222 1
+ 17 3955
= 12720 12721
spec 6454 127 6455
spec 12722 1 12723
subst 12711 6973 12712 12719 12724
subst 12711 12712 12706 12713 12725
= 12707 13
spec 6729 5 6730
refl 7278
law 12729
subst 12727 4039 12194 12728 12730
subst 12709 12203 12706 12726 12731
subst 12708 7278 12706 12732 12730
+ 127 13
+ 277 6506
= 12735 1
+ 5 3905
= 12737 8
refl 12599
law 12739
subst 12738 4039 12194 12728 12740
all 12574
spec 34 127 1171
spec 12742 1 12743
spec 6963 5 12744
subst 12736 12599 12706 12741 12745
= 12698 3955
refl 6972
law 12748
subst 12747 8 13 6764 12749
subst 12699 12734 12706 12746 12750
subst 12699 12706 7278 12733 12751
subst 12700 4039 112 12705 12752
subst 12699 113 17 12263 12753
mp 12696 12697 12754
intro 12755
mp 11323 1171 12756
intro 12757
gen 12758
mp 116 1171 12759
intro 12760
dne 12761
mp 6008 1171 12762
intro 12763
gen 12764
mp 116 1171 12765
intro 12766
dne 12767
intro 12768
intro 12769
gen 12770
gen 12771
gen 12772
mp 126 12695 12773
intro 12774
= 9165 1
spec 106 0 1171
= 9167 1
subst 12778 5 1 1171 9171
mp 12776 12777 12779
intro 12780
intro 12781
gen 12782
gen 12783
mp 111 12775 12784
intro 12785
= 9192 193
spec 100 51 1171
= 1 6
subst 12789 193 235 9211 11990
subst 9196 235 193 12790 9194
mp 12787 12788 12791
intro 12792
gen 12793
mp 103 12786 12794
intro 12795
spec 95 1 1171
spec 3 1 1171
mp 3 12797 12798
intro 12799
gen 12800
mp 98 12796 12801
intro 12802
= 9197 1
spec 90 0 1171
mp 12804 12805 9201
intro 12806
gen 12807
mp 93 12803 12808
intro 12809
* 69 193
* 5 193
* 17 12812
= 12811 12813
imp 84 12814
all 12815
* 59 0
* 1 0
* 5 12818
= 12817 12819
ind 84
* 69 0
= 12822 1
* 5 0
* 17 0
= 12825 70
= 1 12824
mul0 1
law 12828
refl 12818
law 12830
subst 12827 12818 0 12829 12831
refl 12824
law 12833
subst 12826 0 12818 12832 12834
= 1 12825
mul0 5
law 12837
subst 12836 12824 0 12838 12834
subst 10727 12824 12819 12835 12839
mul0 59
law 12841
subst 12823 0 12819 12840 12842
mp 12820 12821 12843
* 507 6
= 12845 1
+ 82 69
* 507 5
+ 12848 507
= 12849 1
+ 83 69
+ 9887 507
= 12852 1
+ 59 5
* 17 12854
+ 69 17
* 112 12856
= 12857 416
* 17 6
= 1 12859
mulS 5 1
law 12861
refl 12812
law 12863
subst 12860 12812 12854 12862 12864
refl 12855
law 12866
subst 12858 12854 12812 12865 12867
= 1 12857
+ 69 1
* 112 12870
+ 9887 416
= 12871 12872
spec 7413 59 7414
spec 12873 5 12874
subst 12869 12855 12851 12875 12867
subst 12853 12855 12813 12868 12876
= 12849 8945
refl 12847
law 12879
subst 12878 82 83 1171 12880
subst 12850 12851 12813 12877 12881
mulS 69 1
law 12883
subst 12846 12847 12813 12882 12884
intro 12885
gen 12886
mp 12816 12844 12887
gen 12888
gen 12889
mp 87 12810 12890
intro 12891
+ 112 17
* 12893 5
= 12894 1
* 1 18
* 5 12893
= 12897 1
+ 2699 64
+ 7187 7211
= 12900 1
+ 70 64
+ 148 7211
+ 148 1
= 12903 12904
spec 66 1 1171
spec 65 5 12906
refl 12902
law 12908
subst 12905 64 59 12907 12909
+ 1 7211
= 12900 12911
spec 65 17 12906
refl 12899
law 12914
subst 12912 2699 70 12913 12915
subst 12901 12902 77 12910 12916
* 5 113
+ 7187 59
= 12918 12919
spec 73 17 6602
spec 12920 5 12921
subst 12898 12899 77 12917 12922
* 12893 1
* 1 12893
= 12924 12925
spec 66 18 1171
spec 12926 1 12927
subst 12895 12896 77 12923 12928
gen 12929
gen 12930
gen 12931
mp 81 12892 12932
intro 12933
* 17 12014
* 17 193
+ 69 12936
= 12935 12937
imp 72 12938
all 12939
* 5 9197
+ 59 12824
= 12941 12942
ind 72
* 17 9165
= 12945 1
= 69 1
+ 59 0
+ 69 0
= 12949 12870
refl 12948
law 12951
subst 12950 0 12824 12839 12952
= 1 12949
add0 59
law 12955
subst 12954 12948 59 12956 12952
subst 12947 12948 12942 12953 12957
= 12945 70
refl 12941
law 12960
subst 12959 9197 1 9201 12961
subst 12946 59 12942 12958 12962
mp 12943 12944 12963
* 112 12028
= 12965 1
* 17 9
s 18
* 112 12968
= 12969 1
+ 68 17
* 112 18
+ 12972 112
= 12973 1
+ 71 17
+ 507 148
+ 12976 112
= 12977 1
+ 70 17
+ 69 12979
+ 148 112
+ 507 12981
+ 507 1
= 12982 12983
* 112 6
= 1 12985
mulS 17 1
law 12987
refl 12936
law 12989
subst 12986 12936 12979 12988 12990
refl 12980
law 12992
subst 12984 12979 12936 12991 12993
+ 12976 1
+ 507 12904
= 12995 12996
+ 7182 5
+ 12998 1
+ 7182 8
= 12999 13000
all 13001
spec 23 69 1171
spec 13002 70 13003
spec 12997 17 13004
subst 12978 12980 12937 12994 13005
= 12973 4225
refl 12971
law 13008
subst 13007 68 71 1171 13009
subst 12974 12975 12937 13006 13010
mulS 17 8
law 13012
subst 12970 12971 12937 13011 13013
= 12965 416
addS 5 1
law 13016
refl 12935
law 13018
subst 13015 12014 9 13017 13019
subst 12966 12967 12937 13014 13020
intro 13021
gen 13022
mp 12940 12964 13023
gen 13024
gen 13025
mp 75 12934 13026
intro 13027
= 12812 10753
imp 65 13029
all 13030
= 12818 48
ind 65
= 12824 1
* 0 5
= 1 13035
spec 49 1 1171
refl 48
law 13038
subst 13036 48 0 13037 13039
subst 13034 0 48 13040 12829
mp 13032 13033 13041
= 12859 1
= 12856 1
+ 64 5
* 6 17
= 1 13046
spec 62 1 1171
spec 61 5 13048
refl 10753
law 13050
subst 13047 10753 13045 13049 13051
= 12856 42
refl 12854
law 13054
subst 13053 59 64 1171 13055
subst 13044 13045 10753 13052 13056
subst 13043 12854 10753 13057 12862
intro 13058
gen 13059
mp 13031 13042 13060
gen 13061
mp 67 13028 13062
intro 13063
* 6 193
+ 12812 193
= 13065 13066
imp 61 13067
all 13068
+ 12818 0
= 10877 13070
ind 61
= 10881 1
+ 12824 0
= 1 13074
add0 12818
law 13076
refl 13070
law 13078
subst 13075 13070 12818 13077 13079
subst 10727 12818 13070 13080 12832
subst 13073 0 13070 13081 10885
mp 13071 13072 13082
* 168 6
= 13084 1
+ 9421 168
= 13086 1
+ 60 6
+ 69 5
+ 13089 168
= 13090 1
+ 60 5
s 13092
+ 13089 17
s 13094
= 13095 1
+ 12854 1
s 13097
+ 12856 5
s 13099
= 13100 1
+ 12854 193
+ 12856 6
= 13103 12016
refl 13102
law 13105
subst 13104 12854 12812 12865 13106
= 1 13103
addS 12854 1
law 13109
subst 13108 13102 13098 13110 13106
subst 13101 13102 13066 13107 13111
= 13095 193
+ 13089 1
+ 12870 5
= 13114 13115
+ 595 1
+ 12983 5
= 13117 13118
all 13119
spec 29 59 1171
spec 13120 1 13121
spec 13116 5 13122
refl 13093
law 13124
subst 13113 13092 13097 13123 13125
subst 13096 13098 13066 13112 13126
addS 60 5
law 13128
subst 13091 13093 13066 13127 13129
= 13086 12020
subst 13131 58 60 1171 11005
subst 13087 13088 13066 13130 13132
mulS 6 1
law 13134
subst 13085 11003 13066 13133 13135
intro 13136
gen 13137
mp 13069 13083 13138
gen 13139
mp 63 13064 13140
intro 13141
* 51 193
= 13143 193
imp 56 13144
all 13145
* 51 0
= 13147 0
ind 56
mul0 51
law 13150
mp 13148 13149 13151
* 51 6
= 13153 1
+ 55 51
+ 333 51
= 13156 1
+ 55 0
s 13158
+ 333 0
s 13160
= 13161 1
s 55
= 334 193
refl 13163
law 13165
subst 13164 55 1 1171 13166
= 13161 193
add0 55
law 13169
refl 13159
law 13171
subst 13168 13158 55 13170 13172
subst 13162 13163 193 13167 13173
addS 55 0
law 13175
subst 13157 13159 193 13174 13176
mulS 51 1
law 13178
subst 13154 13155 193 13177 13179
intro 13180
gen 13181
mp 13146 13152 13182
mp 57 13142 13183
intro 13184
= 6548 1
+ 12818 1
+ 12824 5
= 13188 1
= 13188 13
refl 13187
law 13191
subst 13190 12818 0 12829 13192
subst 13189 2 1 12798 13193
mulS 1 0
law 13195
subst 13186 13187 1 13194 13196
gen 13197
mp 54 13185 13198
intro 13199
* 0 193
= 13201 0
imp 49 13202
all 13203
* 0 0
= 13205 0
ind 49
mul0 0
law 13208
mp 13206 13207 13209
* 0 6
= 13211 1
+ 48 0
+ 13035 0
= 13214 1
add0 48
law 13216
subst 13215 48 0 1171 13217
mulS 0 1
law 13219
subst 13212 13213 0 13218 13220
intro 13221
gen 13222
mp 13204 13210 13223
mp 50 13200 13224
intro 13225
= 113 25
imp 13227 321
= 128 8
= 127 5
imp 13229 13230
all 13231
spec 40 17 1171
spec 13232 5 13233
spec 13228 1 13234
= 135 1
= 12076 1
spec 14 5 9193
subst 13237 13 8 13238 1171
subst 13236 42 8 13239 12112
mp 36 13235 13240
intro 13241
gen 13242
gen 13243
gen 13244
mp 47 13226 13245
intro 13246
+ 17 193
= 13248 12014
imp 13249 37
imp 38 13250
all 13251
= 9165 9197
imp 13253 104
ind 38
subst 12778 9197 1 9201 1171
subst 1263 9165 1 13256 12033
intro 13257
mp 13254 13255 13258
= 12071 9
inj 25 8
law 13261
+ 112 6
= 13263 1
subst 13264 12014 9 13017 1171
= 1 13263
addS 17 1
law 13267
refl 13248
law 13269
subst 13266 13248 12071 13268 13270
subst 12074 13248 9 13265 13271
mp 13260 13262 13272
mp 36 1171 13273
intro 13274
intro 13275
gen 13276
mp 13252 13259 13277
gen 13278
gen 13279
mp 41 13247 13280
intro 13281
+ 112 18
= 13283 1
+ 12893 5
= 13285 1
+ 6506 1
+ 17 112
+ 13288 1
= 13289 7256
spec 6454 17 6455
spec 13290 1 13291
= 13285 13
spec 4226 5 4227
refl 19
law 13295
subst 13293 18 6506 13294 13296
subst 13286 13287 31 13292 13297
= 1 13285
+ 12893 1
= 13300 7255
spec 7280 5 7281
spec 13301 1 13302
subst 13299 19 20 13303 13296
subst 13284 19 31 13298 13304
gen 13305
gen 13306
gen 13307
mp 35 13282 13308
intro 13309
+ 17 13
+ 135 17
= 1 13312
spec 7280 1 7281
spec 6453 5 13314
refl 26
law 13316
subst 13313 26 13311 13315 13317
= 13283 113
refl 20
law 13320
subst 13319 8 13 6764 13321
subst 13284 13311 26 13318 13322
subst 13286 20 26 13323 13303
gen 13324
gen 13325
gen 13326
mp 30 13310 13327
intro 13328
+ 18 193
+ 17 12014
= 13330 13331
imp 21 13332
all 13333
+ 8 0
+ 5 9197
= 13335 13336
ind 21
+ 18 0
= 13339 1
= 18 25
= 1 9165
refl 9197
law 13343
subst 13342 9197 1 9201 13344
refl 8
law 13346
subst 13341 1 9197 13345 13347
add0 8
law 13349
subst 13340 8 13336 13348 13350
mp 13337 13338 13351
+ 12893 6
= 13353 1
s 19
s 13285
= 13356 1
s 20
s 13283
= 13359 1
+ 17 9
+ 112 12968
= 13362 113
= 1 12028
subst 13364 12014 9 13017 12044
refl 13361
law 13366
subst 13363 9 12014 13365 13367
= 1 13362
addS 17 8
law 13370
subst 13369 13361 13358 13371 13367
subst 13360 13361 13331 13368 13372
= 13356 193
refl 13355
law 13375
subst 13374 19 20 1171 13376
subst 13357 13358 13331 13373 13377
addS 18 1
law 13379
subst 13354 13355 13331 13378 13380
intro 13381
gen 13382
mp 13334 13352 13383
gen 13384
gen 13385
mp 24 13329 13386
intro 13387
= 12014 9135
imp 14 13389
all 13390
= 9197 2
ind 14
+ 0 5
= 1 13394
refl 2
law 13396
subst 13395 2 1 12798 13397
subst 12776 1 2 13398 9201
mp 13392 13393 13399
= 12968 1
s 13
= 1 9138
spec 11 1 1171
spec 10 5 13404
subst 13403 9135 13402 13405 9213
= 12968 193
refl 9
law 13408
subst 13407 8 13 1171 13409
subst 13401 13402 9135 13406 13410
subst 12029 9 9135 13411 13017
intro 13412
gen 13413
mp 13391 13400 13414
gen 13415
mp 16 13388 13416
intro 13417
+ 6 193
s 12014
= 13419 13420
imp 10 13421
all 13422
+ 193 0
= 13424 9198
ind 10
+ 6 0
= 13427 1
subst 11965 1 9197 13345 11990
add0 193
law 13430
subst 13428 193 9198 13429 13431
mp 13425 13426 13432
+ 168 6
= 13434 1
s 7
s 9141
= 13437 1
s 9
s 12968
= 13440 193
refl 13439
law 13442
subst 13441 9 12014 13365 13443
= 13437 193
refl 13436
law 13446
subst 13445 7 9 1171 13447
subst 13438 13439 13420 13444 13448
addS 6 1
law 13450
subst 13435 13436 13420 13449 13451
intro 13452
gen 13453
mp 13423 13433 13454
gen 13455
mp 12 13418 13456
intro 13457
+ 0 193
= 13459 193
imp 3 13460
all 13461
+ 0 0
= 13463 0
ind 3
add0 0
law 13466
mp 13464 13465 13467
+ 0 6
= 13469 1
s 2
s 13394
= 13472 193
refl 13471
law 13474
subst 13473 2 1 1171 13475
addS 0 1
law 13477
subst 13470 13471 193 13476 13478
intro 13479
gen 13480
mp 13462 13468 13481
mp 4 13458 13482"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((n0 = n0) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((n1 = n0) → False)) → False) → False)) → False) → (n1 = n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((n2 = n0) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((n3 = n1) → False)) → False) → False)) → False) → ((((n2 = n3) → (n0 = n1)) → (((n0 = n1) → (n2 = n3)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (n0 = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (n1 = n0))) → (n1 = n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (n2 = n0))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (n3 = n1))) → (((n2 = n3) → (n0 = n1)) ∧ ((n0 = n1) → (n2 = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3))))))))))))) :=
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
