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
* 23 5
s 108
+ 109 3
= 110 55
imp 111 9
all 112
imp 113 9
+ 60 108
= 39 115
imp 116 9
all 117
imp 118 9
imp 119 9
imp 114 120
imp 121 9
imp 48 122
imp 29 123
all 124
all 125
imp 126 91
imp 127 9
imp 128 9
imp 22 129
imp 130 9
imp 131 9
all 132
imp 133 9
imp 134 9
all 135
imp 136 9
imp 137 9
all 138
imp 139 9
all 140
= 4 13
imp 142 9
all 143
imp 144 9
* 5 3
= 146 32
imp 147 9
all 148
imp 149 9
= 3 1
imp 151 9
= 3 13
imp 152 153
imp 150 154
all 155
imp 156 9
imp 145 157
imp 158 9
v n10
v n9
* 160 161
= 24 162
imp 163 9
all 164
imp 165 9
imp 166 123
all 167
all 168
s 25
+ 170 3
v n8
* 172 49
s 173
* 174 5
s 175
= 171 176
imp 177 9
all 178
imp 179 9
* 3 176
+ 181 25
= 13 182
imp 183 9
all 184
imp 185 9
imp 186 9
imp 180 187
imp 188 9
imp 189 9
imp 169 190
imp 191 9
imp 192 9
imp 22 193
imp 194 9
imp 195 9
all 196
imp 197 9
imp 198 9
all 199
imp 200 9
+ 49 3
= 202 1
imp 203 9
all 204
imp 205 9
= 32 0
imp 206 207
= 39 0
imp 209 207
= 24 161
imp 211 9
all 212
imp 213 9
v n12
* 5 215
s 216
+ 217 3
= 218 55
imp 219 9
all 220
imp 221 9
+ 60 216
= 39 223
imp 224 9
all 225
imp 226 9
imp 227 9
imp 222 228
imp 229 9
imp 48 230
imp 214 231
all 232
all 233
s 49
* 235 5
s 236
= 74 237
imp 238 9
all 239
imp 240 9
* 3 237
+ 242 32
= 13 243
imp 244 9
all 245
imp 246 9
imp 247 9
imp 241 248
imp 249 9
imp 250 9
imp 234 251
imp 252 9
imp 253 9
imp 22 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 259 9
all 260
imp 261 9
* 3 5
v n5
= 263 264
imp 265 9
imp 262 266
imp 267 9
imp 268 9
all 269
imp 270 9
= 4 49
imp 272 9
all 273
imp 274 9
imp 209 9
* 49 3
= 277 5
imp 278 9
all 279
imp 280 9
imp 281 9
imp 276 282
imp 275 283
imp 284 9
imp 271 285
imp 286 9
imp 287 9
imp 210 288
imp 289 9
imp 290 9
imp 208 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 214 123
all 297
all 298
+ 75 3
= 300 237
imp 301 9
all 302
imp 303 9
+ 242 39
= 13 305
imp 306 9
all 307
imp 308 9
imp 309 9
imp 304 310
imp 311 9
imp 312 9
imp 299 313
imp 314 9
imp 315 9
imp 22 316
imp 317 9
imp 318 9
all 319
imp 320 9
imp 321 9
all 322
imp 323 9
= 5 0
imp 206 325
= 13 0
imp 327 325
= 24 49
imp 329 9
all 330
imp 331 9
imp 332 231
all 333
all 334
s 264
* 336 5
s 337
= 74 338
imp 339 9
all 340
imp 341 9
* 3 338
+ 343 32
= 13 344
imp 345 9
all 346
imp 347 9
imp 348 9
imp 342 349
imp 350 9
imp 351 9
imp 335 352
imp 353 9
imp 354 9
imp 22 355
imp 356 9
imp 357 9
all 358
imp 359 9
imp 360 9
all 361
imp 362 9
= 263 32
imp 364 9
imp 363 365
imp 366 9
imp 367 9
all 368
imp 369 9
imp 327 9
imp 371 282
imp 275 372
imp 373 9
imp 370 374
imp 375 9
imp 376 9
imp 328 377
imp 378 9
imp 379 9
imp 326 380
imp 381 9
imp 382 9
all 383
imp 384 9
+ 3 39
= 13 386
imp 385 387
imp 324 388
imp 296 389
imp 201 390
all 391
all 392
all 393
all 394
imp 159 395
all 396
all 397
v n11
+ 160 1
* 399 400
= 24 401
imp 402 9
all 403
imp 404 9
imp 405 123
all 406
all 407
+ 235 3
+ 172 1
* 161 410
s 411
* 412 5
s 413
= 409 414
imp 415 9
all 416
imp 417 9
* 3 414
+ 419 49
= 13 420
imp 421 9
all 422
imp 423 9
imp 424 9
imp 418 425
imp 426 9
imp 427 9
imp 408 428
imp 429 9
imp 430 9
imp 22 431
imp 432 9
imp 433 9
all 434
imp 435 9
imp 436 9
all 437
imp 438 9
+ 172 3
= 440 1
imp 441 9
all 442
imp 443 9
imp 444 209
= 264 0
imp 446 209
= 24 160
imp 448 9
all 449
imp 450 9
v n13
* 5 452
s 453
+ 454 3
= 455 55
imp 456 9
all 457
imp 458 9
+ 60 453
= 39 460
imp 461 9
all 462
imp 463 9
imp 464 9
imp 459 465
imp 466 9
imp 48 467
imp 451 468
all 469
all 470
s 172
* 472 5
s 473
= 74 474
imp 475 9
all 476
imp 477 9
* 3 474
+ 479 32
= 13 480
imp 481 9
all 482
imp 483 9
imp 484 9
imp 478 485
imp 486 9
imp 487 9
imp 471 488
imp 489 9
imp 490 9
imp 22 491
imp 492 9
imp 493 9
all 494
imp 495 9
imp 496 9
all 497
imp 498 9
= 263 25
imp 500 9
imp 499 501
imp 502 9
imp 503 9
all 504
imp 505 9
= 4 172
imp 507 9
all 508
imp 509 9
imp 446 9
* 172 3
= 512 5
imp 513 9
all 514
imp 515 9
imp 516 9
imp 511 517
imp 510 518
imp 519 9
imp 506 520
imp 521 9
imp 522 9
imp 447 523
imp 524 9
imp 525 9
imp 445 526
imp 527 9
imp 528 9
all 529
imp 530 9
* 399 160
= 24 532
imp 533 9
all 534
imp 535 9
imp 536 123
all 537
all 538
+ 336 3
* 161 172
s 541
* 542 5
s 543
= 540 544
imp 545 9
all 546
imp 547 9
* 3 544
+ 549 264
= 13 550
imp 551 9
all 552
imp 553 9
imp 554 9
imp 548 555
imp 556 9
imp 557 9
imp 539 558
imp 559 9
imp 560 9
imp 22 561
imp 562 9
imp 563 9
all 564
imp 565 9
imp 566 9
all 567
imp 568 9
imp 444 327
imp 207 327
= 24 172
imp 572 9
all 573
imp 574 9
imp 575 468
all 576
all 577
* 170 5
s 579
= 74 580
imp 581 9
all 582
imp 583 9
* 3 580
+ 585 32
= 13 586
imp 587 9
all 588
imp 589 9
imp 590 9
imp 584 591
imp 592 9
imp 593 9
imp 578 594
imp 595 9
imp 596 9
imp 22 597
imp 598 9
imp 599 9
all 600
imp 601 9
imp 602 9
all 603
imp 604 9
= 263 39
imp 606 9
imp 605 607
imp 608 9
imp 609 9
all 610
imp 611 9
imp 207 9
imp 613 517
imp 510 614
imp 615 9
imp 612 616
imp 617 9
imp 618 9
imp 571 619
imp 620 9
imp 621 9
imp 570 622
imp 623 9
imp 624 9
all 625
imp 626 9
imp 444 325
+ 25 1
= 629 0
imp 630 325
imp 332 468
all 632
all 633
imp 634 352
imp 635 9
imp 636 9
imp 22 637
imp 638 9
imp 639 9
all 640
imp 641 9
imp 642 9
all 643
imp 644 9
+ 49 1
= 263 646
imp 647 9
imp 645 648
imp 649 9
imp 650 9
all 651
imp 652 9
imp 630 9
imp 654 517
imp 510 655
imp 656 9
imp 653 657
imp 658 9
imp 659 9
imp 631 660
imp 661 9
imp 662 9
imp 628 663
imp 664 9
imp 665 9
all 666
imp 667 9
+ 5 3
+ 669 1
= 32 670
imp 668 671
imp 627 672
imp 569 673
imp 531 674
imp 439 675
all 676
all 677
all 678
all 679
all 680
imp 159 681
all 682
all 683
= 171 237
imp 685 9
all 686
imp 687 9
+ 242 25
= 13 689
imp 690 9
all 691
imp 692 9
imp 693 9
imp 688 694
imp 695 9
imp 696 9
imp 299 697
imp 698 9
imp 699 9
imp 22 700
imp 701 9
imp 702 9
all 703
imp 704 9
imp 705 9
all 706
imp 707 9
+ 1 3
= 709 25
imp 710 9
all 711
imp 712 9
+ 1 5
= 714 264
imp 713 715
+ 25 3
= 717 1
imp 718 9
all 719
imp 720 9
imp 721 325
imp 722 9
imp 716 723
imp 724 9
= 3 0
imp 325 726
= 709 13
imp 728 9
all 729
imp 730 9
= 31 32
imp 732 9
all 733
imp 734 9
* 13 5
+ 736 3
= 737 264
imp 738 9
imp 735 739
imp 740 9
imp 741 9
all 742
imp 743 9
imp 731 744
imp 745 9
imp 727 746
imp 747 9
+ 32 3
= 749 5
imp 750 9
all 751
imp 752 9
imp 748 753
imp 725 754
imp 296 755
imp 708 756
all 757
all 758
all 759
all 760
imp 159 761
all 762
all 763
imp 764 9
imp 684 765
imp 766 9
imp 767 9
imp 398 768
imp 769 9
imp 770 9
imp 141 771
imp 772 9
imp 773 9
imp 107 774
imp 775 9"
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
* 183 5
s 924
+ 925 1
= 926 288
imp 927 89
all 928
imp 929 89
+ 293 924
= 142 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 281 938
imp 266 939
all 940
all 941
imp 942 306
imp 943 89
imp 944 89
imp 262 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 770 939
all 954
all 955
imp 956 864
imp 957 89
imp 958 89
imp 262 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 880 939
all 968
all 969
* 648 127
s 971
+ 972 1
= 973 889
imp 974 89
all 975
imp 976 89
+ 894 971
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 970 986
imp 987 89
imp 988 89
imp 262 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 967 997
all 998
all 999
imp 967 89
all 1001
imp 1002 89
all 1003
= 70 5
imp 1005 89
all 1006
imp 1007 89
= 341 5
imp 1009 89
all 1010
imp 1011 89
imp 1008 1012
imp 345 1013
all 1014
all 1015
all 1016
* 5 599
s 1018
+ 1019 1
= 1020 288
imp 1021 89
all 1022
imp 1023 89
+ 293 1018
= 142 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 281 1032
imp 266 1033
all 1034
all 1035
= 752 249
imp 1037 89
all 1038
imp 1039 89
+ 254 127
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 1048 89
imp 1036 1049
imp 1050 89
imp 1051 89
imp 262 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
= 1 51
imp 1060 1061
all 1062
all 1063
= 752 889
imp 1065 89
all 1066
imp 1067 89
+ 894 127
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 883 1077
imp 1078 89
imp 1079 89
imp 262 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
= 184 606
imp 1089 89
all 1090
imp 1091 89
* 5 777
s 1093
+ 1094 1
= 1095 288
imp 1096 89
all 1097
imp 1098 89
+ 293 1093
= 142 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 281 1107
imp 1092 1108
all 1109
all 1110
* 650 5
s 1112
= 752 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 127
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 89
imp 1111 1127
imp 1128 89
imp 1129 89
imp 262 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
* 1 127
= 5 1139
imp 1140 89
imp 1138 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1088 1146
all 1147
all 1148
all 1149
= 649 1113
imp 1151 89
all 1152
imp 1153 89
+ 1118 142
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1154 1160
imp 1161 89
imp 1162 89
imp 1111 1163
imp 1164 89
imp 1165 89
imp 262 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1138 119
imp 1174 1175
all 1176
all 1177
all 1178
all 1179
* 5 810
s 1181
+ 1182 1
= 1183 288
imp 1184 89
all 1185
imp 1186 89
+ 293 1181
= 142 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1187 1193
imp 1194 89
imp 281 1195
imp 770 1196
all 1197
all 1198
imp 1199 864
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
+ 777 599
= 184 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 1196
all 1216
all 1217
* 282 127
s 1219
+ 1220 1
+ 599 142
s 1222
* 1223 5
s 1224
= 1221 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 1219
= 17 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 89
imp 1218 1239
imp 1240 89
imp 1241 89
imp 262 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1210 1250
all 1251
all 1252
imp 875 1253
all 1254
all 1255
all 1256
= 184 777
imp 1258 89
all 1259
imp 1260 89
imp 1261 1196
all 1262
all 1263
* 876 5
s 1265
= 649 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 142
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1264 1280
imp 1281 89
imp 1282 89
imp 262 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1092 1196
all 1292
all 1293
imp 1294 1127
imp 1295 89
imp 1296 89
imp 262 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 1008
imp 1291 1306
imp 147 1307
all 1308
all 1309
all 1310
all 1311
all 1312
= 17 0
imp 1314 89
* 436 1
= 1316 163
imp 1317 89
all 1318
imp 1319 89
imp 1320 1008
imp 1315 1321
all 1322
all 1323
all 1324
= 247 282
imp 1326 89
all 1327
imp 1328 89
v n10
* 5 1330
s 1331
+ 1332 1
= 1333 288
imp 1334 89
all 1335
imp 1336 89
+ 293 1331
= 142 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 281 1345
imp 1092 1346
all 1347
all 1348
imp 1349 1127
imp 1350 89
imp 1351 89
imp 262 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
= 64 127
imp 1360 1361
all 1362
* 282 1
= 1364 5
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
= 184 810
imp 1370 89
all 1371
imp 1372 89
imp 1373 1346
all 1374
all 1375
s 606
* 1377 5
s 1378
= 752 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 127
= 17 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
imp 1392 89
imp 1376 1393
imp 1394 89
imp 1395 89
imp 262 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 584
all 1405
= 143 17
imp 1407 89
all 1408
imp 1409 89
imp 1406 1410
imp 1410 1406
imp 1412 89
imp 1411 1413
imp 1414 89
imp 1369 1415
imp 1363 1416
imp 1315 1417
imp 1329 1418
all 1419
all 1420
all 1421
all 1422
all 1423
+ 282 1
= 1425 51
imp 1426 89
all 1427
imp 1428 89
imp 1429 1314
= 127 0
imp 1431 1314
imp 1261 1346
all 1433
all 1434
= 752 1266
imp 1436 89
all 1437
imp 1438 89
+ 1271 127
= 17 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
imp 1447 89
imp 1435 1448
imp 1449 89
imp 1450 89
imp 262 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
* 1 17
= 1460 142
imp 1461 89
imp 1459 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1431 89
= 1364 17
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1468 1473
imp 1329 1474
imp 1475 89
imp 1467 1476
imp 1477 89
imp 1478 89
imp 1432 1479
imp 1480 89
imp 1481 89
imp 1430 1482
imp 1483 89
imp 1305 1361
imp 1484 1485
all 1486
all 1487
all 1488
all 1489
all 1490
= 143 51
imp 1492 89
all 1493
imp 1494 89
= 5 0
imp 1495 1496
imp 1314 1496
imp 1361 89
imp 1305 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
= 247 142
imp 1505 89
all 1506
imp 1507 89
* 142 1
= 1509 5
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1315 1514
imp 1508 1515
imp 1516 89
imp 1504 1517
imp 1518 89
imp 1519 89
imp 1498 1520
imp 1521 89
imp 1522 89
imp 1497 1523
imp 1524 89
all 1485
imp 1525 1526
all 1527
all 1528
all 1529
all 1530
imp 1525 1516
all 1532
all 1533
all 1534
all 1535
imp 1305 584
all 1537
imp 1525 1538
all 1539
all 1540
all 1541
all 1542
= 128 51
imp 1544 89
all 1545
imp 1546 89
imp 1547 1496
= 0 0
imp 1549 1496
= 64 0
imp 1551 89
imp 1138 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
= 247 127
imp 1558 89
all 1559
imp 1560 89
imp 1549 89
imp 1012 89
imp 1562 1563
imp 1561 1564
imp 1565 89
imp 1557 1566
imp 1567 89
imp 1568 89
imp 1550 1569
imp 1570 89
imp 1571 89
imp 1548 1572
imp 1573 89
imp 1574 1496
all 1575
all 1576
all 1577
imp 1525 1497
all 1579
all 1580
all 1581
all 1582
+ 599 1
= 1584 51
imp 1585 89
all 1586
imp 1587 89
imp 1588 1431
= 142 0
imp 1590 1431
v n11
* 5 1592
s 1593
+ 1594 1
= 1595 288
imp 1596 89
all 1597
imp 1598 89
+ 293 1593
= 142 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 281 1607
imp 1373 1608
all 1609
all 1610
imp 1611 1393
imp 1612 89
imp 1613 89
imp 262 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
= 1139 282
imp 1623 89
imp 1622 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
= 247 599
imp 1630 89
all 1631
imp 1632 89
imp 1590 89
* 599 1
= 1635 127
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1633 1641
imp 1642 89
imp 1629 1643
imp 1644 89
imp 1645 89
imp 1591 1646
imp 1647 89
imp 1648 89
imp 1589 1649
imp 1650 89
imp 1588 1496
imp 1590 1496
imp 1092 1608
all 1654
all 1655
imp 1656 1127
imp 1657 89
imp 1658 89
imp 262 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
= 64 282
imp 1668 89
imp 1667 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
= 1635 5
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1634 1679
imp 1633 1680
imp 1681 89
imp 1674 1682
imp 1683 89
imp 1684 89
imp 1653 1685
imp 1686 89
imp 1687 89
imp 1652 1688
imp 1689 89
= 127 5
imp 1690 1691
imp 1651 1692
all 1693
all 1694
all 1695
all 1696
all 1697
all 1698
= 64 142
imp 1700 89
imp 1459 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1468 1369
imp 1329 1707
imp 1708 89
imp 1706 1709
imp 1710 89
imp 1711 89
imp 1432 1712
imp 1713 89
imp 1714 89
imp 1430 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1429 1496
imp 1431 1496
imp 1360 1701
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 1709
imp 1728 89
imp 1729 89
imp 1722 1730
imp 1731 89
imp 1732 89
imp 1721 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 119
imp 1720 1739
all 1740
all 1741
all 1742
all 1743
imp 1061 89
= 1 127
imp 1745 1746
imp 584 1747
all 1748
imp 1749 89
imp 1561 1750
imp 1751 89
imp 1495 1314
imp 1590 1314
imp 1264 1448
imp 1755 89
imp 1756 89
imp 262 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 1669
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1634 1514
imp 1508 1771
imp 1772 89
imp 1770 1773
imp 1774 89
imp 1775 89
imp 1754 1776
imp 1777 89
imp 1778 89
imp 1753 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1752 1784
imp 1752 89
imp 1786 1496
imp 1787 89
imp 1785 1788
imp 1789 89
imp 1305 1669
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 1773
imp 1796 89
imp 1797 89
imp 1653 1798
imp 1799 89
imp 1800 89
imp 1497 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1752 1806
imp 1786 206
imp 1808 89
imp 1807 1809
imp 1810 89
imp 1811 119
imp 1790 1812
all 1813
all 1814
all 1815
all 1816
imp 942 1049
imp 1818 89
imp 1819 89
imp 262 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 1061
all 1829
imp 970 1077
imp 1831 89
imp 1832 89
imp 262 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1092 939
all 1842
all 1843
imp 1844 1127
imp 1845 89
imp 1846 89
imp 262 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
* 183 1
= 5 1856
imp 1857 89
imp 1855 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1841 1863
all 1864
all 1865
imp 1844 1163
imp 1867 89
imp 1868 89
imp 262 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1855 119
imp 1877 1878
all 1879
all 1880
all 1881
imp 1373 939
all 1883
all 1884
imp 1885 1393
imp 1886 89
imp 1887 89
imp 262 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 1 142
imp 1745 1897
imp 455 1898
all 1899
imp 1900 89
imp 1508 1901
imp 1902 89
imp 1429 1431
imp 1496 1431
= 64 17
imp 1906 89
imp 1404 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1496 89
imp 1913 1369
imp 1329 1914
imp 1915 89
imp 1912 1916
imp 1917 89
imp 1918 89
imp 1905 1919
imp 1920 89
imp 1921 89
imp 1904 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1903 1927
imp 1903 89
imp 1929 1314
imp 1930 89
imp 1928 1931
imp 1932 89
imp 1933 89
imp 1896 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1496 1314
imp 1459 1907
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 1916
imp 1946 89
imp 1947 89
imp 1940 1948
imp 1949 89
imp 1950 89
imp 1430 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1903 1956
imp 1929 1496
imp 1958 89
imp 1957 1959
imp 1960 89
imp 1961 89
imp 1896 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 119
imp 1939 1968
all 1969
all 1970
all 1971
all 1972
= 649 127
imp 1974 89
all 1975
imp 1976 89
s 161
+ 1978 1
= 1979 163
imp 1980 89
all 1981
imp 1982 89
imp 123 1983
imp 328 1984
imp 1977 1985
all 1986
all 1987
all 1988
all 1989
imp 1525 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
all 1996
all 1997
= 247 17
imp 1999 89
all 2000
imp 2001 89
= 1 17
imp 1745 2003
imp 503 2004
all 2005
imp 2006 89
imp 2002 2007
imp 2008 89
imp 1138 1701
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1468 1563
imp 1561 2015
imp 2016 89
imp 2014 2017
imp 2018 89
imp 2019 89
imp 1722 2020
imp 2021 89
imp 2022 89
imp 1548 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2009 2028
imp 2009 89
imp 2030 206
imp 2031 89
imp 2029 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
all 2037
all 2038
imp 1261 939
all 2040
all 2041
imp 2042 1448
imp 2043 89
imp 2044 89
imp 262 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 1765 1907
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 1913 1514
imp 1508 2059
imp 2060 89
imp 2058 2061
imp 2062 89
imp 2063 89
imp 1940 2064
imp 2065 89
imp 2066 89
imp 1753 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 1752 2072
imp 2073 1788
imp 2074 89
imp 2075 89
imp 2053 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
all 2084
all 2085
imp 1690 89
all 2087
imp 2088 89
imp 2089 2003
all 2090
imp 1525 2091
all 2092
all 2093
all 2094
all 2095
imp 231 89
all 2097
imp 2098 89
imp 2099 206
all 2100
imp 371 371
imp 102 2102
all 2103
imp 2104 89
imp 92 2105
imp 2106 89
imp 2107 89
imp 102 2108
imp 2109 89
all 2110
+ 69 1
= 2112 127
imp 2113 89
imp 510 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 332 2122
all 2123
all 2124
imp 1314 1746
+ 341 5
= 2127 142
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 510 2132
imp 2133 89
imp 580 2134
imp 2135 89
imp 2126 2136
imp 2137 89
imp 2116 2138
all 2139
all 2140
all 2141
all 2142
imp 1496 2003
+ 70 5
= 2145 127
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 466 2150
imp 2151 89
imp 328 2152
imp 2153 89
imp 2144 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
all 2159
all 2160
imp 503 371
imp 584 2162
all 2163
imp 2164 89
imp 371 2165
imp 2166 89
imp 2167 89
imp 503 2168
imp 2169 89
imp 584 371
imp 503 2171
all 2172
imp 2173 89
imp 503 2174
imp 2175 89
imp 2176 89
imp 371 2177
imp 2178 89
imp 2170 2179
all 2180
all 2181
all 2182
= 341 18
imp 2184 89
all 2185
imp 2186 89
imp 2187 1012
imp 345 2188
all 2189
all 2190
all 2191
imp 2187 345
imp 1012 2193
all 2194
all 2195
all 2196
+ 17 163
+ 0 341
= 2198 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 1008
all 2207
all 2208
* 282 5
+ 142 2210
+ 127 1364
= 2211 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
+ 127 2210
+ 17 1364
= 2220 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 2211 2221
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2228 2235
imp 2219 2236
all 2237
all 2238
all 2239
all 2240
* 142 5
+ 127 2242
+ 17 1509
= 2243 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
+ 17 2242
+ 127 1509
= 2252 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2251 2260
all 2261
all 2262
all 2263
= 1509 127
imp 2265 89
all 2266
imp 2267 89
imp 2251 2228
imp 2268 2269
all 2270
all 2271
all 2272
all 2273
imp 1008 2206
all 2275
all 2276
imp 455 371
imp 584 2278
all 2279
imp 2280 89
imp 584 2281
imp 2282 89
imp 2283 89
imp 503 2284
imp 2285 89
imp 503 2278
all 2287
imp 2288 89
imp 584 2289
imp 2290 89
imp 2291 89
imp 371 2292
imp 2293 89
imp 2286 2294
imp 2219 2295
all 2296
all 2297
all 2298
all 2299
= 7 142
imp 2301 89
all 2302
imp 2303 89
+ 436 1
= 2305 142
imp 2306 89
imp 2304 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 580 2312
imp 2313 89
imp 1498 2314
imp 2315 89
imp 2116 2316
all 2317
all 2318
all 2319
all 2320
imp 1496 206
imp 328 2119
imp 2323 89
imp 2322 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
all 2329
all 2330
= 752 282
imp 2332 89
all 2333
imp 2334 89
* 142 127
+ 2336 17
= 2337 282
imp 2338 89
imp 2335 2339
imp 2340 89
= 7 282
imp 2342 89
all 2343
imp 2344 89
+ 2242 1
= 2346 282
imp 2347 89
imp 2345 2348
imp 2349 89
= 17 1
imp 2351 89
imp 1691 2352
imp 2353 89
imp 2350 2354
imp 2341 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
imp 2138 2116
imp 2316 2363
imp 580 2364
all 2365
all 2366
all 2367
all 2368
imp 2138 2113
imp 2316 2370
all 2371
all 2372
all 2373
all 2374
+ 142 341
= 2198 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2156 2383
all 2384
all 2385
all 2386
= 5 17
imp 1431 2388
= 184 142
imp 2390 89
all 2391
imp 2392 89
+ 1509 17
= 2394 127
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 447 2401
imp 2402 89
imp 2389 2403
imp 2404 89
imp 455 2171
all 2406
imp 2407 89
imp 503 2408
imp 2409 89
imp 2410 89
imp 584 2411
imp 2412 89
imp 2294 2413
imp 2405 2414
all 2415
all 2416
all 2417
all 2418
imp 2170 89
all 2420
imp 2421 89
imp 462 2422
all 2423
all 2424
all 2425
all 2422
all 2427
imp 1008 1320
all 2429
all 2430
all 2431
= 341 282
imp 2433 89
all 2434
imp 2435 89
= 341 142
imp 2437 89
all 2438
imp 2439 89
= 59 599
imp 2441 89
all 2442
imp 2443 89
imp 455 584
imp 2444 2445
all 2446
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 89
imp 2436 2451
imp 2452 89
* 17 282
= 59 2454
imp 2455 89
all 2456
imp 2457 89
* 17 142
= 59 2459
imp 2460 89
all 2461
imp 2462 89
* 17 127
= 59 2464
imp 2465 89
all 2466
imp 2467 89
imp 2463 2468
imp 2458 2469
imp 2453 2470
all 2471
all 2472
all 2473
all 2474
all 2475
imp 119 1008
all 2477
all 2478
imp 371 1061
imp 503 2480
all 2481
= 55 17
imp 2483 89
all 2484
imp 2485 89
= 59 51
imp 2487 89
all 2488
imp 2489 89
imp 371 2490
imp 503 2491
all 2492
imp 2493 89
imp 97 2494
imp 2495 89
imp 2496 89
imp 2486 2497
imp 2498 89
imp 2482 2499
all 2500
all 2501
imp 503 1061
imp 371 2503
all 2504
= 59 436
imp 2506 89
all 2507
imp 2508 89
imp 2509 503
imp 503 2509
imp 2511 89
imp 2510 2512
imp 2513 89
imp 2505 2514
all 2515
all 2516
all 2517
imp 584 1061
imp 371 2519
all 2520
imp 2509 371
imp 371 2509
imp 2523 89
imp 2522 2524
imp 2525 89
imp 2521 2526
all 2527
all 2528
all 2529
imp 345 89
imp 349 89
imp 1563 2532
imp 2531 2533
imp 1752 2534
all 2535
all 2536
all 2537
= 247 606
imp 2539 89
all 2540
imp 2541 89
= 59 777
imp 2543 89
all 2544
imp 2545 89
= 1 606
imp 1745 2547
imp 2546 2548
all 2549
imp 2550 89
imp 2542 2551
imp 2552 89
= 282 0
imp 2554 89
+ 606 1
= 2556 51
imp 2557 89
all 2558
imp 2559 89
imp 2560 1431
imp 2554 1431
v n12
* 5 2563
s 2564
+ 2565 1
= 2566 288
imp 2567 89
all 2568
imp 2569 89
+ 293 2564
= 142 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 281 2578
imp 1373 2579
all 2580
all 2581
imp 2582 1393
imp 2583 89
imp 2584 89
imp 262 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 1460 599
imp 2594 89
imp 2593 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
* 606 1
= 2601 17
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2555 2606
imp 2542 2607
imp 2608 89
imp 2600 2609
imp 2610 89
imp 2611 89
imp 2562 2612
imp 2613 89
imp 2614 89
imp 2561 2615
imp 2616 89
imp 2560 1314
imp 1261 2579
all 2619
all 2620
imp 2621 1448
imp 2622 89
imp 2623 89
imp 262 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1669
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 2601 5
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 1634 2642
imp 2542 2643
imp 2644 89
imp 2637 2645
imp 2646 89
imp 2647 89
imp 1754 2648
imp 2649 89
imp 2650 89
imp 2618 2651
imp 2652 89
+ 127 17
= 2654 0
imp 2560 2655
* 282 142
= 2657 0
imp 2658 2655
+ 810 777
= 184 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 2579
all 2665
all 2666
+ 606 599
s 2668
* 2669 5
s 2670
= 752 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 127
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 2667 2685
imp 2686 89
imp 2687 89
imp 262 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
* 1 69
* 599 282
= 2697 2698
imp 2699 89
imp 2696 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2658 89
= 2601 69
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2706 2711
imp 2542 2712
imp 2713 89
imp 2705 2714
imp 2715 89
imp 2716 89
imp 2659 2717
imp 2718 89
imp 2719 89
imp 2656 2720
imp 2721 89
imp 2653 2722
imp 2617 2723
imp 1634 2724
imp 2555 2725
imp 2553 2726
all 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
imp 2658 1431
= 64 2698
imp 2736 89
imp 2593 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2706 2642
imp 2542 2743
imp 2744 89
imp 2742 2745
imp 2746 89
imp 2747 89
imp 2735 2748
imp 2749 89
imp 2750 89
imp 2561 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2554 1314
= 64 599
imp 2758 89
imp 2632 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2555 2642
imp 2542 2765
imp 2766 89
imp 2764 2767
imp 2768 89
imp 2769 89
imp 2757 2770
imp 2771 89
imp 2772 89
imp 2618 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2560 1496
imp 1092 2579
all 2780
all 2781
imp 2782 1127
imp 2783 89
imp 2784 89
imp 262 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 1669
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 2645
imp 2799 89
imp 2800 89
imp 1653 2801
imp 2802 89
imp 2803 89
imp 2779 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 17 8
imp 2809 2810
imp 2778 2811
imp 2756 2812
all 2813
all 2814
all 2815
imp 207 2816
imp 1913 2817
imp 1752 2818
all 2819
all 2820
all 2821
= 59 606
imp 2823 89
all 2824
imp 2825 89
= 1 599
imp 1745 2827
imp 2826 2828
all 2829
imp 2830 89
imp 1633 2831
imp 2832 89
imp 2833 2756
imp 2833 89
imp 2835 1314
imp 2836 89
imp 2834 2837
imp 2838 89
imp 2833 2778
imp 2835 1496
imp 2841 89
imp 2840 2842
imp 2843 89
imp 2833 2809
imp 2835 206
imp 2846 89
imp 2845 2847
imp 2848 89
imp 2849 2810
imp 2844 2850
imp 2839 2851
all 2852
all 2853
all 2854
imp 207 2855
imp 1913 2856
all 2857
all 2858
all 2859
imp 967 332
all 2861
all 2862
= 184 1330
imp 2864 89
all 2865
imp 2866 89
imp 2867 939
all 2868
all 2869
s 777
* 2871 5
s 2872
= 752 2873
imp 2874 89
all 2875
imp 2876 89
* 1 2873
+ 2878 127
= 17 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2877 2884
imp 2885 89
imp 2886 89
imp 2870 2887
imp 2888 89
imp 2889 89
imp 262 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
= 1 282
imp 1745 2899
imp 2444 2900
all 2901
imp 2902 89
imp 1329 2903
imp 2904 89
imp 1588 1590
imp 1496 1590
imp 2867 1608
all 2908
all 2909
imp 2910 2887
imp 2911 89
imp 2912 89
imp 262 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1907
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 1913 1679
imp 1633 2927
imp 2928 89
imp 2926 2929
imp 2930 89
imp 2931 89
imp 2907 2932
imp 2933 89
imp 2934 89
imp 2906 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2905 2940
imp 2905 89
imp 2942 1431
imp 2943 89
imp 2941 2944
imp 2945 89
imp 2946 89
imp 2898 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
s 1330
= 184 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 939
all 2958
all 2959
s 2871
* 2961 5
s 2962
= 752 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 127
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
imp 2976 89
imp 2960 2977
imp 2978 89
imp 2979 89
imp 262 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1622 1907
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 2929
imp 2994 89
imp 2995 89
imp 1905 2996
imp 2997 89
imp 2998 89
imp 1589 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2905 3004
imp 2942 1314
imp 3006 89
imp 3005 3007
imp 3008 89
imp 3009 89
imp 2988 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
= 650 0
imp 3016 1496
= 64 876
imp 3018 89
imp 1360 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3016 89
imp 3025 1369
imp 1329 3026
imp 3027 89
imp 3024 3028
imp 3029 89
imp 3030 89
imp 3017 3031
imp 3032 89
imp 3033 89
imp 1721 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 1903 3039
imp 1929 206
imp 3041 89
imp 3040 3042
imp 3043 89
= 5 25
imp 3044 3045
imp 3015 3046
imp 2952 3047
all 3048
all 3049
all 3050
all 3051
all 3052
imp 1008 89
imp 1993 206
all 3055
imp 3054 3056
all 3057
all 3058
imp 371 89
imp 2034 206
all 3061
imp 3060 3062
all 3063
all 3064
imp 207 123
imp 1008 3066
all 3067
all 3068
= 2337 0
imp 3070 1496
+ 2657 127
= 64 3072
imp 3073 89
imp 1360 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3070 89
imp 3080 1369
imp 1329 3081
imp 3082 89
imp 3079 3083
imp 3084 89
imp 3085 89
imp 3071 3086
imp 3087 89
imp 3088 89
imp 1721 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 1903 3094
imp 3095 3042
imp 3096 89
imp 3097 206
all 3098
imp 510 3099
imp 332 3100
all 3101
all 3102
all 3103
* 1330 810
+ 3105 777
= 184 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 939
all 3111
all 3112
* 777 606
+ 3114 599
s 3115
* 3116 5
s 3117
= 752 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 127
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 89
imp 3113 3132
imp 3133 89
imp 3134 89
imp 262 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 2593 1907
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1913 2642
imp 2542 3149
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 1905 3154
imp 3155 89
imp 3156 89
imp 2561 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 2833 3162
imp 3163 2837
imp 3164 89
imp 3165 89
imp 3143 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
= 184 3105
imp 3172 89
all 3173
imp 3174 89
imp 3175 939
all 3176
all 3177
s 3114
* 3179 5
s 3180
= 752 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 262 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2632 1907
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 3151
imp 3212 89
imp 3213 89
imp 1940 3214
imp 3215 89
imp 3216 89
imp 2618 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 2833 3222
imp 3223 2842
imp 3224 89
imp 3225 89
imp 3206 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 119
imp 3171 3232
all 3233
all 3234
imp 510 3235
all 3236
all 3237
all 3238
imp 875 332
all 3240
all 3241
imp 332 3242
all 3243
imp 770 1346
all 3245
all 3246
imp 3247 864
imp 3248 89
imp 3249 89
imp 262 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 150 0
imp 1588 3259
* 1 142
= 3261 0
imp 3262 3259
+ 810 606
= 184 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 1608
all 3269
all 3270
+ 606 282
s 3272
* 3273 5
s 3274
= 752 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 127
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3271 3289
imp 3290 89
imp 3291 89
imp 262 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 1139 283
imp 3301 89
imp 3300 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3262 89
imp 3308 1640
imp 1633 3309
imp 3310 89
imp 3307 3311
imp 3312 89
imp 3313 89
imp 3263 3314
imp 3315 89
imp 3316 89
imp 3260 3317
imp 3318 89
imp 3258 3319
imp 1651 3320
imp 1634 3321
imp 1633 3322
all 3323
all 3324
all 3325
all 3326
all 3327
all 3328
+ 650 1
= 3330 1266
imp 3331 89
all 3332
imp 3333 89
+ 1271 282
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 89
imp 1435 3343
imp 3344 89
imp 3345 89
imp 262 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 884 0
imp 3355 1314
* 142 599
= 64 3357
imp 3358 89
imp 2632 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3355 89
imp 3365 2642
imp 2542 3366
imp 3367 89
imp 3364 3368
imp 3369 89
imp 3370 89
imp 3356 3371
imp 3372 89
imp 3373 89
imp 2618 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2554 1496
imp 2793 2759
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 2767
imp 3386 89
imp 3387 89
imp 3380 3388
imp 3389 89
imp 3390 89
imp 2779 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
+ 1 127
= 5 3397
imp 3396 3398
imp 3379 3399
imp 3354 3400
all 3401
all 3402
all 3403
imp 1913 3404
imp 1561 3405
all 3406
all 3407
all 3408
= 184 51
imp 3410 89
all 3411
imp 3412 89
imp 3413 302
all 3414
all 3415
* 246 5
s 3417
= 752 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 127
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3416 3432
imp 3433 89
imp 3434 89
imp 262 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
all 3443
= 2336 0
imp 3445 1314
= 64 2657
imp 3447 89
imp 1459 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3445 89
imp 3454 1369
imp 1329 3455
imp 3456 89
imp 3453 3457
imp 3458 89
imp 3459 89
imp 3446 3460
imp 3461 89
imp 3462 89
imp 1430 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
+ 1 51
= 5 3469
imp 1738 3470
imp 3468 3471
all 3472
all 3473
imp 207 3474
imp 2002 3475
all 3476
all 3477
s 810
* 1330 3479
= 184 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 939
all 3485
all 3486
* 777 1377
s 3488
* 3489 5
s 3490
= 752 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 127
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3487 3505
imp 3506 89
imp 3507 89
imp 262 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 2560 1590
imp 2867 2579
all 3518
all 3519
imp 3520 2887
imp 3521 89
imp 3522 89
imp 262 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 1907
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 3151
imp 3537 89
imp 3538 89
imp 2907 3539
imp 3540 89
imp 3541 89
imp 3517 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 2833 3547
imp 2835 1431
imp 3549 89
imp 3548 3550
imp 3551 89
imp 3552 89
imp 3516 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3206 3166
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 648 0
imp 3564 1496
= 64 650
imp 3566 89
imp 1667 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3564 89
imp 3573 1679
imp 1633 3574
imp 3575 89
imp 3572 3576
imp 3577 89
imp 3578 89
imp 3565 3579
imp 3580 89
imp 3581 89
imp 1652 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 2905 3587
imp 2942 206
imp 3589 89
imp 3588 3590
imp 3591 89
+ 8 51
= 17 3593
imp 3592 3594
imp 3563 3595
imp 3558 3596
all 3597
all 3598
all 3599
imp 2009 3600
all 3601
all 3602
= 247 5
imp 3604 89
all 3605
imp 3606 89
= 1 5
imp 1745 3608
imp 371 3609
all 3610
imp 3611 89
imp 3607 3612
imp 3613 89
* 810 777
= 184 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 939
all 3620
all 3621
* 606 599
s 3623
* 3624 5
s 3625
= 752 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 127
= 17 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 3639 89
imp 3622 3640
imp 3641 89
imp 3642 89
imp 262 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 3010
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 1588 1314
imp 1261 1608
all 3658
all 3659
imp 3660 1448
imp 3661 89
imp 3662 89
imp 262 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 1907
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 2929
imp 3677 89
imp 3678 89
imp 1940 3679
imp 3680 89
imp 3681 89
imp 3657 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 2905 3687
imp 2942 1496
imp 3689 89
imp 3688 3690
imp 3691 89
imp 3692 89
imp 2053 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
= 5 42
imp 3698 3699
imp 3656 3700
all 3701
all 3702
all 3703
imp 3614 3704
all 3705
+ 876 1
= 3707 3181
imp 3708 89
all 3709
imp 3710 89
+ 3186 599
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
imp 3719 89
imp 3178 3720
imp 3721 89
imp 3722 89
imp 262 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 2593 1669
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 2645
imp 3737 89
imp 3738 89
imp 1591 3739
imp 3740 89
imp 3741 89
imp 2561 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
= 649 1379
imp 3748 89
all 3749
imp 3750 89
+ 1384 142
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 1885 3760
imp 3761 89
imp 3762 89
imp 262 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 2793 1499
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 1315 2642
imp 2542 3777
imp 3778 89
imp 3776 3779
imp 3780 89
imp 3781 89
imp 1498 3782
imp 3783 89
imp 3784 89
imp 2779 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
+ 1 142
= 17 3791
imp 3790 3792
imp 3771 3793
imp 3747 3794
imp 3731 3795
all 3796
all 3797
all 3798
all 3799
imp 2009 3800
all 3801
all 3802
+ 1592 51
* 1330 3804
= 184 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 939
all 3810
all 3811
+ 1377 1
+ 810 51
* 777 3814
s 3815
* 3816 5
s 3817
= 3813 3818
imp 3819 89
all 3820
imp 3821 89
* 1 3818
+ 3823 606
= 17 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3822 3829
imp 3830 89
imp 3831 89
imp 3812 3832
imp 3833 89
imp 3834 89
imp 262 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 2554 1590
imp 3531 2759
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 2767
imp 3850 89
imp 3851 89
imp 3844 3852
imp 3853 89
imp 3854 89
imp 3517 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 2833 3860
imp 3861 3550
imp 3862 89
* 1330 1592
= 184 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 939
all 3869
all 3870
* 777 810
s 3872
* 3873 5
s 3874
= 3330 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 282
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
imp 3888 89
imp 3871 3889
imp 3890 89
imp 3891 89
imp 262 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 2632 1701
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 1468 2642
imp 2542 3906
imp 3907 89
imp 3905 3908
imp 3909 89
imp 3910 89
imp 1432 3911
imp 3912 89
imp 3913 89
imp 2618 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 2833 3919
imp 3920 2842
imp 3921 89
+ 606 51
= 3923 0
imp 3924 1496
+ 777 51
= 64 3926
imp 3927 89
imp 2793 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3924 89
imp 3934 2642
imp 2542 3935
imp 3936 89
imp 3933 3937
imp 3938 89
imp 3939 89
imp 3925 3940
imp 3941 89
imp 3942 89
imp 2779 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 2833 3948
imp 3949 2847
imp 3950 89
= 127 3593
imp 3951 3952
imp 3922 3953
imp 3900 3954
imp 3863 3955
imp 3843 3956
all 3957
all 3958
all 3959
all 3960
all 3961
imp 3614 3962
all 3963
all 3964
+ 1330 51
* 1592 3966
= 184 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 939
all 3972
all 3973
* 810 3926
s 3975
* 3976 5
s 3977
= 3813 3978
imp 3979 89
all 3980
imp 3981 89
* 1 3978
+ 3983 606
= 17 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3982 3989
imp 3990 89
imp 3991 89
imp 3974 3992
imp 3993 89
imp 3994 89
imp 262 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
+ 777 1
= 4004 51
imp 4005 89
all 4006
imp 4007 89
imp 4008 1590
v n13
* 5 4010
s 4011
+ 4012 1
= 4013 288
imp 4014 89
all 4015
imp 4016 89
+ 293 4011
= 142 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4017 4023
imp 4024 89
imp 281 4025
imp 2867 4026
all 4027
all 4028
imp 4029 2887
imp 4030 89
imp 4031 89
imp 262 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 2759
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
= 247 777
imp 4046 89
all 4047
imp 4048 89
* 777 1
= 4050 5
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 2555 4055
imp 4049 4056
imp 4057 89
imp 4045 4058
imp 4059 89
imp 4060 89
imp 3844 4061
imp 4062 89
imp 4063 89
imp 4009 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
* 1592 1330
= 184 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 939
all 4075
all 4076
s 3615
* 4078 5
s 4079
= 3330 4080
imp 4081 89
all 4082
imp 4083 89
* 1 4080
+ 4085 282
= 17 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4084 4091
imp 4092 89
imp 4093 89
imp 4077 4094
imp 4095 89
imp 4096 89
imp 262 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4008 1314
imp 1261 4026
all 4107
all 4108
imp 4109 1448
imp 4110 89
imp 4111 89
imp 262 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 1701
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 1468 4055
imp 4049 4126
imp 4127 89
imp 4125 4128
imp 4129 89
imp 4130 89
imp 1432 4131
imp 4132 89
imp 4133 89
imp 4106 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4008 1496
+ 599 51
= 4141 0
imp 4142 1496
imp 1092 4026
all 4144
all 4145
imp 4146 1127
imp 4147 89
imp 4148 89
imp 262 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
= 64 3923
imp 4158 89
imp 4157 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4142 89
imp 4165 4055
imp 4049 4166
imp 4167 89
imp 4164 4168
imp 4169 89
imp 4170 89
imp 4143 4171
imp 4172 89
imp 4173 89
imp 4140 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 3952
imp 4139 4180
imp 4105 4181
imp 4069 4182
imp 4003 4183
all 4184
all 4185
all 4186
all 4187
all 4188
imp 2009 4189
all 4190
all 4191
all 2114
imp 4193 89
imp 2326 4194
all 4195
all 4196
all 4197
s 148
+ 4199 1
= 4200 150
imp 4201 89
all 4202
imp 4203 89
imp 123 4204
imp 1977 4205
all 4206
all 4207
all 4208
all 4209
* 17 6
= 752 4211
imp 4212 89
all 4213
imp 4214 89
imp 2326 4215
imp 328 4216
all 4217
all 4218
all 4219
+ 163 1
= 4221 142
imp 4222 89
all 4223
imp 4224 89
imp 219 4225
imp 4225 219
imp 4227 89
imp 4226 4228
imp 4229 89
imp 2316 4230
imp 580 4231
all 4232
all 4233
all 4234
all 4235
imp 462 216
imp 132 206
imp 4238 89
imp 4237 4239
imp 4240 89
imp 4241 4237
all 4242
all 4243
all 4244
imp 1314 206
= 4221 17
imp 4247 89
imp 2304 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 580 4253
imp 4254 89
imp 4246 4255
imp 4256 89
imp 1896 3166
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 2053 3226
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 3699
imp 4262 4268
all 4269
all 4270
imp 4257 4271
imp 1752 4272
all 4273
all 4274
all 4275
= 48 5
imp 4277 89
all 4278
imp 4279 89
imp 4280 206
all 4281
imp 371 119
imp 1008 4283
all 4284
all 4285
imp 2490 1061
all 4287
= 25 51
imp 4289 89
all 4290
imp 4291 89
imp 4292 3056
all 4293
all 4294
= 51 0
imp 4296 1496
= 64 51
imp 4298 89
imp 1138 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4296 89
imp 4305 1563
imp 1561 4306
imp 4307 89
imp 4304 4308
imp 4309 89
imp 4310 89
imp 4297 4311
imp 4312 89
imp 4313 89
imp 1548 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 206
all 4320
all 4321
imp 2009 4319
imp 4323 2032
imp 4324 89
imp 4325 206
all 4326
all 4327
imp 1828 2076
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 206
all 4334
all 4335
imp 328 329
imp 4292 206
imp 4338 89
imp 4337 4339
imp 4340 89
imp 1855 3693
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
all 4248
imp 4347 89
imp 4346 4348
all 4349
all 4350
imp 4341 4351
imp 2009 4352
all 4353
all 4354
= 3707 1379
imp 4356 89
all 4357
imp 4358 89
+ 1384 599
= 17 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
imp 4367 89
imp 1885 4368
imp 4369 89
imp 4370 89
imp 262 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 2833 3747
imp 4380 2837
imp 4381 89
= 319 599
imp 4383 89
all 4384
imp 4385 89
+ 51 5
= 4387 282
imp 4386 4388
imp 1652 89
imp 4389 4390
imp 4391 89
= 2112 282
imp 4393 89
imp 510 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 328 4399
imp 4400 89
imp 2322 4401
imp 4402 89
imp 4403 136
imp 4392 4404
imp 4382 4405
imp 4379 4406
all 4407
all 4408
all 4409
all 4410
imp 2009 4411
all 4412
all 4413
imp 3747 4405
imp 4379 4415
all 4416
all 4417
all 4418
all 4419
imp 2009 4420
all 4421
all 4422
imp 4423 89
imp 4192 4424
imp 4425 89
imp 4426 89
imp 3803 4427
imp 4428 89
imp 4429 89
imp 1004 4430
imp 4431 89
hyp
mp 923 4433 4433
mp 1004 4433 4433
mp 3803 4433 4433
mp 4192 4433 4433
mp 4423 4437 4433
intro 4438
mp 4426 4436 4439
intro 4440
mp 4429 4435 4441
intro 4442
mp 4432 4434 4443
intro 4444
intro 4445
= 3813 2873
imp 4447 89
all 4448
imp 4449 89
+ 2878 606
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
imp 4458 89
imp 2870 4459
imp 4460 89
imp 4461 89
imp 262 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 2553 4069
imp 2553 89
imp 4472 1431
imp 4473 89
imp 4471 4474
imp 4475 89
= 319 606
imp 4477 89
all 4478
imp 4479 89
+ 51 17
= 4481 599
imp 4480 4482
imp 2618 89
imp 4483 4484
imp 4485 89
= 4221 599
imp 4487 89
imp 2304 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 580 4493
imp 4494 89
imp 4246 4495
imp 4496 89
imp 4497 722
imp 4486 4498
imp 4476 4499
imp 4470 4500
= 184 1592
imp 4502 89
all 4503
imp 4504 89
imp 4505 939
all 4506
all 4507
+ 2871 1
* 3479 5
s 4510
= 4509 4511
imp 4512 89
all 4513
imp 4514 89
* 1 4511
+ 4516 777
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4515 4522
imp 4523 89
imp 4524 89
imp 4508 4525
imp 4526 89
imp 4527 89
imp 262 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
= 59 810
imp 4537 89
all 4538
imp 4539 89
= 1 777
imp 1745 4541
imp 4540 4542
all 4543
imp 4544 89
imp 4049 4545
imp 4546 89
+ 810 1
= 4548 51
imp 4549 89
all 4550
imp 4551 89
imp 4552 2554
= 599 0
imp 4554 2554
v n14
* 5 4556
s 4557
+ 4558 1
= 4559 288
imp 4560 89
all 4561
imp 4562 89
+ 293 4557
= 142 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 281 4571
imp 4505 4572
all 4573
all 4574
= 752 4511
imp 4576 89
all 4577
imp 4578 89
+ 4516 127
= 17 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4579 4585
imp 4586 89
imp 4587 89
imp 4575 4588
imp 4589 89
imp 4590 89
imp 262 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
= 64 606
imp 4600 89
imp 4599 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
= 247 810
imp 4607 89
all 4608
imp 4609 89
imp 4554 89
* 810 1
= 4612 5
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4610 4618
imp 4619 89
imp 4606 4620
imp 4621 89
imp 4622 89
imp 4555 4623
imp 4624 89
imp 4625 89
imp 4553 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4547 4631
imp 4547 89
imp 4633 1590
imp 4634 89
imp 4632 4635
imp 4636 89
= 319 777
imp 4638 89
all 4639
imp 4640 89
= 4387 606
imp 4641 4642
imp 4140 89
imp 4643 4644
imp 4645 89
= 2112 606
imp 4647 89
imp 510 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 328 4653
imp 4654 89
imp 2322 4655
imp 4656 89
= 1425 5
imp 4658 89
all 4659
imp 4660 89
imp 4657 4661
imp 4646 4662
imp 4637 4663
imp 4536 4664
all 4665
= 184 2563
imp 4667 89
all 4668
imp 4669 89
imp 4670 939
all 4671
all 4672
+ 3479 1
* 2953 5
s 4675
= 4674 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 810
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
imp 4689 89
imp 4673 4690
imp 4691 89
imp 4692 89
imp 262 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
= 59 1330
imp 4702 89
all 4703
imp 4704 89
= 1 810
imp 1745 4706
imp 4705 4707
all 4708
imp 4709 89
imp 4610 4710
imp 4711 89
+ 1330 1
= 4713 51
imp 4714 89
all 4715
imp 4716 89
imp 4717 1431
= 606 0
imp 4719 1431
v n15
* 5 4721
s 4722
+ 4723 1
= 4724 288
imp 4725 89
all 4726
imp 4727 89
+ 293 4722
= 142 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4728 4734
imp 4735 89
imp 281 4736
imp 1373 4737
all 4738
all 4739
imp 4740 1393
imp 4741 89
imp 4742 89
imp 262 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
= 64 777
imp 4752 89
imp 4751 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
= 247 1330
imp 4759 89
all 4760
imp 4761 89
imp 4719 89
* 1330 1
= 4764 5
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 4763 4769
imp 4762 4770
imp 4771 89
imp 4758 4772
imp 4773 89
imp 4774 89
imp 4720 4775
imp 4776 89
imp 4777 89
imp 4718 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4712 4783
imp 4712 89
imp 4785 1314
imp 4786 89
imp 4784 4787
imp 4788 89
= 319 810
imp 4790 89
all 4791
imp 4792 89
= 4387 777
imp 4793 4794
imp 4552 1496
imp 4796 89
imp 4795 4797
imp 4798 89
= 2112 777
imp 4800 89
imp 510 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 328 4806
imp 4807 89
imp 2322 4808
imp 4809 89
imp 4810 136
imp 4799 4811
imp 4789 4812
imp 4701 4813
all 4814
all 4815
= 184 4010
imp 4817 89
all 4818
imp 4819 89
imp 4820 939
all 4821
all 4822
s 1592
* 4824 5
s 4825
= 3707 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 599
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 4839 89
imp 4823 4840
imp 4841 89
imp 4842 89
imp 262 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
= 59 1592
imp 4852 89
all 4853
imp 4854 89
= 1 1330
imp 1745 4856
imp 4855 4857
all 4858
imp 4859 89
imp 4762 4860
imp 4861 89
+ 1592 1
= 4863 51
imp 4864 89
all 4865
imp 4866 89
imp 4867 1431
v n16
* 5 4869
s 4870
+ 4871 1
= 4872 288
imp 4873 89
all 4874
imp 4875 89
+ 293 4870
= 142 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4876 4882
imp 4883 89
imp 281 4884
imp 1373 4885
all 4886
all 4887
imp 4888 1393
imp 4889 89
imp 4890 89
imp 262 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 1669
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
= 247 1592
imp 4905 89
all 4906
imp 4907 89
* 1592 1
= 4909 5
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 1634 4914
imp 4908 4915
imp 4916 89
imp 4904 4917
imp 4918 89
imp 4919 89
imp 1591 4920
imp 4921 89
imp 4922 89
imp 4868 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4862 4928
imp 4862 89
imp 4930 1314
imp 4931 89
imp 4929 4932
imp 4933 89
= 319 1330
imp 4935 89
all 4936
imp 4937 89
= 4387 810
imp 4938 4939
imp 4717 1496
imp 4941 89
imp 4940 4942
imp 4943 89
= 2112 810
imp 4945 89
imp 510 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 328 4951
imp 4952 89
imp 2322 4953
imp 4954 89
imp 4955 136
imp 4944 4956
imp 4934 4957
imp 4851 4958
all 4959
all 4960
all 4961
= 59 2563
imp 4963 89
all 4964
imp 4965 89
= 1 1592
imp 1745 4967
imp 4966 4968
all 4969
imp 4970 89
imp 4908 4971
imp 4972 89
+ 2563 1
= 4974 51
imp 4975 89
all 4976
imp 4977 89
imp 4978 1431
v n17
* 5 4980
s 4981
+ 4982 1
= 4983 288
imp 4984 89
all 4985
imp 4986 89
+ 293 4981
= 142 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4987 4993
imp 4994 89
imp 281 4995
imp 1373 4996
all 4997
all 4998
imp 4999 1393
imp 5000 89
imp 5001 89
imp 262 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 1669
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
= 247 2563
imp 5016 89
all 5017
imp 5018 89
* 2563 1
= 5020 5
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 1634 5025
imp 5019 5026
imp 5027 89
imp 5015 5028
imp 5029 89
imp 5030 89
imp 1591 5031
imp 5032 89
imp 5033 89
imp 4979 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 4973 5039
imp 4973 89
imp 5041 1314
imp 5042 89
imp 5040 5043
imp 5044 89
= 319 1592
imp 5046 89
all 5047
imp 5048 89
= 4387 1330
imp 5049 5050
imp 4867 1496
imp 5052 89
imp 5051 5053
imp 5054 89
imp 5055 4404
imp 5045 5056
imp 4379 5057
all 5058
all 5059
all 5060
all 5061
imp 2553 5062
spec 4413 282 4433
spec 5063 142 5064
mp 2833 5065 4433
spec 4962 127 5066
spec 4816 17 5067
spec 4666 5 5068
spec 4501 1 5069
mp 4379 5070 4433
intro 4433
mp 4380 4433 5072
mp 2833 4433 4433
intro 5074
dne 5075
intro 5076
mp 2836 5073 5077
intro 5078
mp 4382 5071 5079
mp 4392 5080 4433
mp 4403 5081 4433
intro 5082
intro 5083
intro 5084
intro 5085
gen 5086
gen 5087
gen 5088
gen 5089
intro 5090
gen 5091
gen 5092
mp 4423 4446 5093
intro 5094
+ 2464 1
= 5096 282
imp 5097 89
all 5098
imp 5099 89
imp 136 5100
imp 5100 136
imp 5102 89
imp 5101 5103
= 2305 599
imp 5105 89
imp 2304 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 580 5111
imp 5112 89
imp 1498 5113
imp 5114 89
all 4488
imp 5116 89
imp 219 5117
imp 5117 219
imp 5119 89
imp 5118 5120
imp 5121 89
imp 5115 5122
imp 580 5123
= 162 606
imp 5125 89
imp 2345 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 447 5131
imp 5132 89
imp 1722 5133
imp 5134 89
= 2346 606
imp 5136 89
all 5137
imp 5138 89
imp 219 5139
imp 5139 219
imp 5141 89
imp 5140 5142
imp 5143 89
imp 5135 5144
imp 447 5145
all 5146
= 2305 777
imp 5148 89
imp 2304 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 580 5154
imp 5155 89
imp 1498 5156
imp 5157 89
= 4221 777
imp 5159 89
all 5160
imp 5161 89
imp 219 5162
imp 5162 219
imp 5164 89
imp 5163 5165
imp 5166 89
imp 5158 5167
imp 580 5168
all 5169
all 5170
spec 4235 142 4433
spec 5171 5 5172
spec 5147 1 5173
spec 5124 17 5174
= 0 5
imp 5176 89
= 2 17
imp 5178 89
all 5179
imp 5180 89
= 0 1
imp 5182 89
imp 5183 332
imp 112 5184
spec 225 0 4433
spec 5185 5 5186
spec 112 5 4433
mp 5181 5187 5188
= 282 51
= 51 282
= 51 1
imp 5192 89
imp 3607 5193
spec 204 51 4433
spec 5194 282 5195
mp 1633 4433 4433
intro 5197
intro 5198
mp 2832 4433 5199
intro 5200
dne 5201
mp 1633 5196 5202
refl 282
law 5204
subst 2827 282 51 4433 5205
mp 5191 5203 5206
intro 5207
= 599 1
= 319 51
refl 5
law 5211
subst 2003 5 0 4433 5212
add0 51
law 5214
subst 5210 0 5 5213 5215
= 1 4481
imp 4480 4383
imp 2560 206
imp 5219 89
imp 5218 5220
imp 5221 89
imp 5222 5218
= 25 777
imp 5224 89
all 5225
imp 5226 89
= 8 606
imp 5227 5228
= 4004 17
imp 5230 89
all 5231
imp 5232 89
imp 5233 206
imp 5234 89
imp 5229 5235
imp 5236 89
imp 5237 5229
all 5238
spec 4244 282 4433
spec 5239 51 5240
spec 5223 5 5241
mp 4392 5242 4433
= 319 246
imp 5244 89
all 5245
imp 5246 89
imp 3607 332
imp 5247 5248
imp 123 332
imp 328 5250
all 5251
spec 140 51 4433
spec 5252 246 5253
spec 5249 282 5254
spec 117 51 4433
mp 5247 5255 5256
mp 1633 5257 5202
mp 4386 5243 5258
refl 4387
law 5260
subst 5217 4387 282 5259 5261
subst 5209 4387 51 5216 5262
mp 5190 5208 5263
intro 5264
refl 0
law 5266
subst 206 0 5 4433 5267
mp 1496 5265 5268
intro 5269
mp 5177 5189 5270
mp 328 5175 5271
mp 4403 5272 4433
mp 5102 4433 4433
intro 5274
intro 5275
mp 5104 5273 5276
intro 5277
dne 5278
imp 4040 1907
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 1913 4055
imp 4049 5285
imp 5286 89
imp 5284 5287
imp 5288 89
imp 5289 89
imp 2907 5290
imp 5291 89
imp 5292 89
imp 4009 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 2553 5298
imp 5299 4474
imp 5300 89
imp 5301 89
imp 2898 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 4508 4588
imp 5308 89
imp 5309 89
imp 262 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 4552 1314
imp 1261 4572
all 5320
all 5321
imp 5322 1448
imp 5323 89
imp 5324 89
imp 262 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 1907
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 1913 4617
imp 4610 5339
imp 5340 89
imp 5338 5341
imp 5342 89
imp 5343 89
imp 1940 5344
imp 5345 89
imp 5346 89
imp 5319 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 4547 5352
imp 4633 1496
imp 5354 89
imp 5353 5355
imp 5356 89
imp 5357 89
imp 5318 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 5117
imp 4717 1314
imp 1261 4737
all 5366
all 5367
imp 5368 1448
imp 5369 89
imp 5370 89
imp 262 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 1907
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 1913 4769
imp 4762 5385
imp 5386 89
imp 5384 5387
imp 5388 89
imp 5389 89
imp 1940 5390
imp 5391 89
imp 5392 89
imp 5365 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 4712 5398
imp 4785 1496
imp 5400 89
imp 5399 5401
imp 5402 89
imp 5403 89
imp 1855 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
= 2346 17
imp 5410 89
all 5411
imp 5412 89
imp 5409 5413
all 5414
imp 4867 1314
imp 1261 4885
all 5417
all 5418
imp 5419 1448
imp 5420 89
imp 5421 89
imp 262 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 1907
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 1913 4914
imp 4908 5436
imp 5437 89
imp 5435 5438
imp 5439 89
imp 5440 89
imp 1940 5441
imp 5442 89
imp 5443 89
imp 5416 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 4862 5449
imp 4930 1496
imp 5451 89
imp 5450 5452
imp 5453 89
imp 5454 89
imp 1855 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 4348
all 5461
all 5462
imp 5222 5463
imp 2553 5464
spec 4354 282 4433
spec 5465 5 5466
mp 2833 5467 4433
mp 4392 5468 4433
spec 5415 142 5469
spec 5364 17 5470
imp 4382 89
imp 4379 5472
imp 5473 89
spec 5305 127 4433
mp 4379 4433 4433
mp 4382 5476 4433
intro 5477
mp 5474 5475 5478
intro 5479
mp 5307 5471 5480
mp 5100 5279 5481
intro 5482
intro 5483
intro 5484
intro 5485
gen 5486
gen 5487
gen 5488
gen 5489
intro 5490
gen 5491
gen 5492
mp 4414 5095 5493
intro 5494
imp 1855 3226
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 5413
all 5501
imp 466 5502
all 5503
all 5504
= 7 6
imp 5506 89
all 5507
imp 5508 89
= 7 183
imp 5510 89
all 5511
imp 5512 89
imp 5513 5502
imp 4120 1907
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 5287
imp 5520 89
imp 5521 89
imp 1940 5522
imp 5523 89
imp 5524 89
imp 4106 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 2553 5530
imp 4472 1496
imp 5532 89
imp 5531 5533
imp 5534 89
imp 5535 89
imp 1855 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
+ 2210 1
= 5542 17
imp 5543 89
all 5544
imp 5545 89
imp 5541 5546
all 5547
imp 466 5548
all 5549
spec 5550 208 4433
spec 5514 1 5551
spec 107 208 4433
mp 5509 5552 5553
gen 5554
intro 5555
all 5514
imp 5504 5557
all 5558
= 7 0
imp 5560 89
all 5561
imp 5562 89
imp 5563 4350
all 5564
ind 5504
spec 196 1 4433
imp 112 201
imp 266 5568
= 752 17
imp 5570 89
all 5571
imp 5572 89
= 752 5
imp 5574 89
all 5575
imp 5576 89
imp 123 5577
imp 5573 5578
all 5579
spec 140 208 4433
spec 5580 0 5581
spec 5569 1 5582
mp 5563 5583 4433
spec 112 1 4433
mp 112 5584 5585
mp 195 5567 5586
intro 5587
dne 5588
intro 5589
gen 5590
mp 5565 5566 5591
imp 2554 206
= 7 606
imp 5594 89
all 5595
imp 5596 89
* 599 5
+ 5598 1
= 5599 127
imp 5600 89
imp 5597 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 4386 5606
imp 5607 89
imp 5593 5608
imp 5609 89
imp 5610 89
all 5611
= 2112 142
imp 5613 89
imp 510 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 328 5619
imp 5620 89
imp 2322 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
spec 2330 5 4433
spec 5626 142 5627
* 282 17
+ 5629 1
= 5630 127
imp 5631 89
all 5632
imp 5633 89
imp 1855 5358
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
spec 2085 1 4433
spec 2084 282 5642
* 599 127
+ 5644 1
= 5645 142
imp 5646 89
all 5647
imp 5648 89
* 606 17
+ 5650 1
= 5651 142
imp 5652 89
all 5653
imp 5654 89
= 5645 5650
imp 5656 89
all 5657
imp 5658 89
* 606 142
+ 5660 1
* 777 127
= 5661 5662
imp 5663 89
all 5664
imp 5665 89
+ 5662 1
= 5667 5
imp 5668 89
all 5669
imp 5670 89
= 5661 5
imp 5672 89
all 5673
imp 5674 89
imp 5671 5675
imp 5666 5676
* 777 282
+ 5678 1
= 5679 17
imp 5680 89
all 5681
imp 5682 89
= 5679 5
imp 5684 89
all 5685
imp 5686 89
imp 123 5687
imp 5683 5688
all 5689
spec 140 5629 4433
spec 5690 5598 5691
spec 5677 127 5692
* 599 17
+ 5598 5694
+ 5695 1
= 5696 5650
imp 5697 89
all 5698
imp 5699 89
= 5645 5695
imp 5701 89
all 5702
imp 5703 89
* 606 127
+ 5650 5705
= 5661 5706
imp 5707 89
all 5708
imp 5709 89
+ 5706 1
= 5711 5
imp 5712 89
all 5713
imp 5714 89
imp 5715 5675
imp 5710 5716
+ 1364 2210
spec 5690 5718 5691
spec 5717 5598 5719
= 5629 5718
= 5644 1
imp 5722 5675
spec 125 5629 4433
spec 5723 5718 5724
= 1635 5695
imp 4552 1590
imp 2867 4572
all 5728
all 5729
imp 5730 2887
imp 5731 89
imp 5732 89
imp 262 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 1907
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 5341
imp 5747 89
imp 5748 89
imp 2907 5749
imp 5750 89
imp 5751 89
imp 5727 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 4547 5757
imp 4633 1431
imp 5759 89
imp 5758 5760
imp 5761 89
imp 5762 89
imp 1896 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 4717 2554
imp 1496 2554
imp 4505 4737
all 5771
all 5772
imp 5773 4588
imp 5774 89
imp 5775 89
imp 262 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 1907
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 5387
imp 5790 89
imp 5791 89
imp 5770 5792
imp 5793 89
imp 5794 89
imp 5769 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 4712 5800
imp 4785 1590
imp 5802 89
imp 5801 5803
imp 5804 89
imp 5805 89
imp 2898 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 2053 5404
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
= 127 42
imp 5816 5817
imp 5811 5818
imp 4899 1907
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 5438
imp 5825 89
imp 5826 89
imp 1905 5827
imp 5828 89
imp 5829 89
imp 4868 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 4862 5835
imp 5836 4932
imp 5837 89
imp 5838 89
imp 5318 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 1896 5455
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 3398
imp 5844 5850
all 5851
imp 4554 1496
= 7 777
imp 5854 89
all 5855
imp 5856 89
imp 5857 5653
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 4480 5862
imp 5863 89
imp 5853 5864
imp 5865 89
imp 4719 206
= 7 810
imp 5868 89
all 5869
imp 5870 89
* 777 5
+ 5872 1
= 5873 282
imp 5874 89
imp 5871 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 4641 5880
imp 5881 89
imp 5867 5882
imp 5883 89
= 752 4676
imp 5885 89
all 5886
imp 5887 89
+ 4681 127
= 17 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5888 5894
imp 5895 89
imp 5896 89
imp 4673 5897
imp 5898 89
imp 5899 89
imp 262 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5010 1907
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 1913 5025
imp 5019 5914
imp 5915 89
imp 5913 5916
imp 5917 89
imp 5918 89
imp 1905 5919
imp 5920 89
imp 5921 89
imp 4979 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 4973 5927
imp 5928 5043
imp 5929 89
imp 5930 89
imp 5908 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 4978 1314
imp 1261 4996
all 5938
all 5939
imp 5940 1448
imp 5941 89
imp 5942 89
imp 262 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 1907
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 5916
imp 5957 89
imp 5958 89
imp 1940 5959
imp 5960 89
imp 5961 89
imp 5937 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 4973 5967
imp 5041 1496
imp 5969 89
imp 5968 5970
imp 5971 89
imp 5972 89
imp 2053 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 3699
imp 5936 5979
all 5980
all 5981
imp 5884 5982
imp 4547 5983
= 777 0
imp 5985 206
= 7 1330
imp 5987 89
all 5988
imp 5989 89
* 810 5
+ 5991 1
= 5992 17
imp 5993 89
imp 5990 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 4793 5999
imp 6000 89
imp 5986 6001
imp 6002 89
= 59 4010
imp 6004 89
all 6005
imp 6006 89
= 1 2563
imp 1745 6008
imp 6007 6009
all 6010
imp 6011 89
imp 5019 6012
imp 6013 89
+ 4010 1
= 6015 51
imp 6016 89
all 6017
imp 6018 89
imp 6019 1431
v n18
* 5 6021
s 6022
+ 6023 1
= 6024 288
imp 6025 89
all 6026
imp 6027 89
+ 293 6022
= 142 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 281 6036
imp 1373 6037
all 6038
all 6039
imp 6040 1393
imp 6041 89
imp 6042 89
imp 262 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 1907
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
= 247 4010
imp 6057 89
all 6058
imp 6059 89
* 4010 1
= 6061 5
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 1913 6066
imp 6060 6067
imp 6068 89
imp 6056 6069
imp 6070 89
imp 6071 89
imp 1905 6072
imp 6073 89
imp 6074 89
imp 6020 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6014 6080
imp 6014 89
imp 6082 1314
imp 6083 89
imp 6081 6084
imp 6085 89
imp 6086 89
imp 1896 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6019 1314
imp 1261 6037
all 6094
all 6095
imp 6096 1448
imp 6097 89
imp 6098 89
imp 262 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 1907
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 6069
imp 6113 89
imp 6114 89
imp 1940 6115
imp 6116 89
imp 6117 89
imp 6093 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6014 6123
imp 6082 1496
imp 6125 89
imp 6124 6126
imp 6127 89
imp 6128 89
imp 2053 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 3699
imp 6092 6135
all 6136
all 6137
imp 6003 6138
imp 4712 6139
all 6140
spec 4275 599 4433
spec 6141 127 6142
spec 5984 5 6143
mp 2553 6144 4433
mp 5866 6145 4433
spec 5852 17 6146
spec 5819 1 6147
mp 5768 6148 4433
mp 5639 6149 4433
refl 17
law 6151
subst 1746 17 13 6150 6152
+ 5 17
* 599 6154
= 6155 1
* 1 282
+ 6157 283
= 1 5695
= 5695 1
+ 6157 2210
+ 1018 5694
+ 1018 1
= 6162 6163
* 1 599
= 1635 6165
spec 66 282 4433
spec 6166 5 6167
refl 6161
law 6169
subst 6164 2210 283 6168 6170
+ 1 5694
= 5695 6172
spec 6166 1 6167
refl 5718
law 6175
subst 6173 1364 6157 6174 6176
subst 6160 6161 6158 6171 6177
subst 6159 5718 6158 6178 6176
* 599 8
+ 5598 1635
= 6180 6181
* 606 8
* 606 5
+ 6184 2601
= 6183 6185
all 6186
spec 74 282 4433
spec 6187 1 6188
spec 6182 5 6189
subst 6156 5718 6158 6178 6190
subst 6156 6158 5718 6179 6191
subst 5726 13 17 6153 6192
mp 5721 5725 6193
mp 5704 5720 6194
+ 17 5694
+ 6196 1
= 6197 5650
imp 6198 89
all 6199
imp 6200 89
= 5696 6196
imp 6202 89
all 6203
imp 6204 89
+ 127 5705
= 5711 6206
imp 6207 89
all 6208
imp 6209 89
+ 6206 1
= 6211 5
imp 6212 89
all 6213
imp 6214 89
imp 6215 5715
imp 6210 6216
* 777 142
+ 5662 6218
+ 6219 1
= 6220 17
imp 6221 89
all 6222
imp 6223 89
= 6220 5
imp 6225 89
all 6226
imp 6227 89
imp 123 6228
imp 6224 6229
all 6230
+ 5 2210
spec 140 5718 4433
spec 6231 6232 6233
spec 6217 5598 6234
+ 5694 1
= 6236 5694
imp 6237 89
all 6238
imp 6239 89
= 5599 17
imp 6241 89
all 6242
imp 6243 89
= 5651 127
imp 6245 89
all 6246
imp 6247 89
+ 5705 1
= 6249 5
imp 6250 89
all 6251
imp 6252 89
= 5711 150
imp 6254 89
all 6255
imp 6256 89
imp 6253 6257
imp 6248 6258
= 5667 142
imp 6260 89
all 6261
imp 6262 89
+ 5662 17
+ 6264 1
+ 142 5
= 6265 6266
imp 6267 89
all 6268
imp 6269 89
imp 123 6270
imp 6263 6271
all 6272
* 810 142
+ 6274 1
= 6275 127
imp 6276 89
all 6277
imp 6278 89
+ 6274 17
+ 6280 1
= 6281 150
imp 6282 89
all 6283
imp 6284 89
imp 123 6285
imp 6279 6286
all 6287
all 6288
spec 159 1364 4433
spec 6289 5 6290
spec 6273 2210 6291
spec 6259 2210 6292
+ 6184 1
= 6294 127
imp 6295 89
all 6296
imp 6297 89
imp 5816 6298
= 5873 17
imp 6300 89
all 6301
imp 6302 89
imp 5460 6303
all 6304
imp 2345 6305
spec 6306 5 4433
= 184 5650
imp 6308 89
all 6309
imp 6310 89
= 752 5662
imp 6312 89
all 6313
imp 6314 89
imp 5671 5577
imp 6315 6316
= 649 17
imp 6318 89
all 6319
imp 6320 89
= 649 5
imp 6322 89
all 6323
imp 6324 89
imp 123 6325
imp 6321 6326
all 6327
spec 140 6 4433
spec 6328 5598 6329
spec 6317 127 6330
* 51 17
s 6332
+ 6333 1
= 6334 5650
imp 6335 89
all 6336
imp 6337 89
= 184 6333
imp 6339 89
all 6340
imp 6341 89
* 51 127
s 6343
= 752 6344
imp 6345 89
all 6346
imp 6347 89
+ 6344 1
= 6349 5
imp 6350 89
all 6351
imp 6352 89
imp 6353 5577
imp 6348 6354
spec 6328 249 6329
spec 6355 5598 6356
= 6 249
= 183 1
imp 6359 5577
spec 125 6 4433
spec 6360 249 6361
= 1 6333
= 6333 1
+ 5 51
= 25 42
spec 15 5 4433
spec 6366 51 6367
+ 17 51
= 1 6369
= 6369 1
+ 5 0
s 6372
+ 17 0
s 6374
= 6375 208
add0 5
law 6377
refl 6373
law 6379
subst 6376 6372 5 6378 6380
addS 5 0
law 6382
subst 6371 6373 6 6381 6383
refl 6365
law 6385
subst 6370 6365 6 6384 6386
= 6333 208
spec 56 5 4433
refl 249
law 6390
subst 6388 248 5 6389 6391
subst 6364 6 6365 6387 6392
subst 6364 6365 4387 6368 6393
subst 6363 249 4387 6394 6391
subst 6359 6365 4387 6368 6387
subst 6359 4387 249 6395 6396
mp 6358 6362 6397
mp 6342 6357 6398
= 5651 5650
imp 6400 89
all 6401
imp 6402 89
= 6349 5662
imp 6404 89
all 6405
imp 6406 89
imp 5671 6353
imp 6407 6408
* 51 142
s 6410
+ 6411 1
= 6412 17
imp 6413 89
all 6414
imp 6415 89
= 6412 5
imp 6417 89
all 6418
imp 6419 89
imp 123 6420
imp 6416 6421
all 6422
spec 140 249 4433
spec 6423 5598 6424
spec 6409 5598 6425
= 25 17
imp 6427 89
all 6428
imp 6429 89
= 6349 5872
imp 6431 89
all 6432
imp 6433 89
imp 136 6434
imp 580 6435
imp 4049 6436
= 6334 5991
imp 6438 89
all 6439
imp 6440 89
imp 123 6441
imp 328 6442
imp 4610 6443
all 6444
= 6334 163
imp 6446 89
all 6447
imp 6448 89
imp 123 6449
imp 328 6450
imp 1561 6451
all 6452
all 6453
spec 1989 51 4433
spec 6454 599 6455
spec 6445 5 6456
spec 6437 5 6457
mp 2542 4433 4433
intro 6459
intro 6460
mp 2552 4433 6461
intro 6462
dne 6463
mp 2542 6458 6464
mp 1496 4433 5268
intro 6466
mp 5177 5189 6467
mp 328 6465 6468
spec 107 5 4433
mp 6430 6469 6470
mp 6338 6426 6471
= 5598 5598
= 5650 1
imp 6474 5671
spec 125 5598 4433
spec 6475 5598 6476
refl 5598
law 6478
mp 6473 6477 6479
mp 6403 6472 6480
mp 6338 6399 6481
mp 6311 6331 6482
all 5875
imp 6484 89
imp 5884 6485
= 2112 599
imp 6487 89
imp 510 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 328 6493
imp 6494 89
imp 2322 6495
imp 6496 89
all 6488
imp 6498 89
imp 6497 6499
all 6500
spec 4197 127 4433
spec 6501 599 6502
spec 6486 5 6503
mp 5866 6504 4433
mp 5655 6483 6505
mp 2393 4433 6506
intro 6507
= 0 127
imp 6509 89
= 2 142
imp 6511 89
all 6512
imp 6513 89
spec 5185 127 5186
spec 112 127 4433
mp 6514 6515 6516
subst 206 0 127 4433 5267
mp 1431 4433 6518
intro 6519
mp 6510 6517 6520
subst 2345 0 5 5213 6521
mp 2393 4433 6522
intro 6523
mp 1913 6508 6524
intro 6525
dne 6526
mp 2393 6307 6527
spec 6299 1 6528
mp 5639 6529 4433
mp 6244 6293 6530
spec 107 2210 4433
mp 6240 6531 6532
mp 6205 6235 6533
= 6232 5598
= 6196 1
imp 6536 6215
spec 125 6232 4433
spec 6537 5598 6538
= 6196 1460
+ 51 282
+ 51 599
= 1 6542
= 6541 599
imp 4480 6544
imp 2560 2554
imp 6546 89
imp 6545 6547
imp 6548 89
imp 4641 4477
imp 4008 206
imp 6551 89
imp 6550 6552
imp 6553 89
imp 6554 6550
= 25 810
imp 6556 89
all 6557
imp 6558 89
= 8 777
imp 6559 6560
= 4548 17
imp 6562 89
all 6563
imp 6564 89
imp 6565 206
imp 6566 89
imp 6561 6567
imp 6568 89
imp 6569 6561
all 6570
spec 4244 599 4433
spec 6571 51 6572
spec 6555 282 6573
mp 6549 6574 4433
spec 5249 599 5254
mp 5247 6576 5256
mp 2542 6577 6464
mp 4480 6575 6578
refl 6541
law 6580
subst 6543 6541 599 6579 6581
refl 599
law 6583
subst 2547 599 6541 6582 6584
+ 5 283
* 6541 5
* 6542 17
= 1 6588
= 6588 1
+ 248 2210
+ 6332 5694
= 6592 1
= 6196 25
refl 6232
law 6595
subst 6594 2210 283 6168 6596
= 6592 6172
refl 6591
law 6599
subst 6598 248 5 6389 6600
subst 6593 6232 6586 6597 6601
* 6542 1
+ 55 1635
= 6603 6604
* 4387 1
+ 55 59
= 6606 6607
all 6608
spec 80 51 4433
spec 6609 282 6610
spec 6605 5 6611
subst 6590 6591 6586 6602 6612
refl 6587
law 6614
subst 6589 6587 6586 6613 6615
subst 6536 6586 6587 6616 6597
subst 6540 6541 599 6585 6617
mp 6535 6539 6618
mp 6201 6534 6619
mp 5700 6195 6620
mp 5659 5693 6621
mp 5655 6622 6505
mp 5649 4433 6623
intro 6624
gen 6625
mp 5641 5643 6626
intro 6627
dne 6628
mp 5634 4433 6629
intro 6630
gen 6631
mp 5612 5628 6632
intro 6633
dne 6634
mp 5413 4433 6635
intro 6636
= 2346 0
imp 6638 89
all 6639
imp 6640 89
= 5630 0
imp 6642 89
all 6643
imp 6644 89
= 5630 5
imp 6646 89
all 6647
imp 6648 89
imp 112 6649
imp 6645 6650
= 5645 17
imp 6652 89
all 6653
imp 6654 89
= 5645 5
imp 6656 89
all 6657
imp 6658 89
imp 123 6659
imp 6655 6660
all 6661
spec 140 341 4433
spec 6662 0 6663
spec 6651 5 6664
= 341 0
= 2242 1
imp 6667 6649
spec 125 341 4433
spec 6668 0 6669
= 1509 0
imp 1828 3226
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 1828 5536
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 206
spec 4335 142 4433
spec 6682 1 6683
imp 4008 1431
imp 1373 4026
all 6686
all 6687
imp 6688 1393
imp 6689 89
imp 6690 89
imp 262 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 1907
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 5287
imp 6705 89
imp 6706 89
imp 1905 6707
imp 6708 89
imp 6709 89
imp 6685 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 2553 6715
imp 4472 1314
imp 6717 89
imp 6716 6718
imp 6719 89
imp 6720 89
imp 967 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
subst 6726 5 0 4433 4433
mp 6676 6684 6727
refl 1
law 6729
subst 3608 1 0 6728 6730
mul0 127
law 6732
subst 6671 0 1 6731 6733
mp 6666 6670 6734
mp 6641 6665 6735
= 2 127
imp 6737 89
all 6738
imp 6739 89
imp 136 112
imp 6740 6741
imp 123 112
imp 5181 6743
all 6744
spec 140 0 4433
spec 6745 5 6746
spec 6742 5 6747
mp 5181 6748 5188
= 5 5
imp 2351 136
spec 125 5 4433
spec 6751 5 6752
mp 6750 6753 5212
mp 6430 6749 6754
mp 5181 6736 6755
mp 5413 4433 6756
intro 6757
mp 1913 6637 6758
intro 6759
dne 6760
intro 6761
gen 6762
intro 6763
imp 5639 6244
all 6765
imp 2304 6766
spec 6767 1 4433
imp 136 201
imp 827 6769
spec 5580 5 5581
spec 6770 17 6771
mp 466 6772 4433
= 752 6
imp 6774 89
all 6775
imp 6776 89
imp 6777 136
spec 355 5 4433
spec 6778 17 6779
mp 673 6780 4433
mp 462 6773 6781
mp 510 6768 6782
intro 6783
gen 6784
mp 5550 6764 6785
intro 6786
gen 6787
intro 6788
gen 6789
mp 5559 5592 6790
mp 5505 5556 6791
intro 6792
intro 6793
gen 6794
gen 6795
mp 4355 5495 6796
intro 6797
imp 4296 1314
imp 1765 4299
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 4305 1514
imp 1508 6805
imp 6806 89
imp 6804 6807
imp 6808 89
imp 6809 89
imp 6799 6810
imp 6811 89
imp 6812 89
imp 1753 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 1752 6818
imp 6819 1788
imp 6820 89
imp 1360 4299
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 4305 1369
imp 1329 6827
imp 6828 89
imp 6826 6829
imp 6830 89
imp 6831 89
imp 4297 6832
imp 6833 89
imp 6834 89
imp 1721 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 1903 6840
imp 6841 3042
imp 6842 89
imp 6843 206
spec 4327 17 4433
spec 6844 5 6845
= 649 249
imp 6847 89
all 6848
imp 6849 89
+ 254 142
= 17 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 6858 89
imp 942 6859
imp 6860 89
imp 6861 89
imp 262 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 1828 119
imp 6870 6871
all 6872
spec 1881 0 4433
spec 6873 1 6874
spec 6872 51 6875
mp 1828 6876 4433
mp 953 6877 4433
subst 1933 1 51 6878 4433
mp 6821 6846 6879
intro 6880
mp 2075 4433 4433
intro 6882
intro 6883
mp 4329 4433 6884
intro 6885
dne 6886
mp 2075 6881 6887
intro 6888
mp 1828 4433 4433
intro 6890
intro 6891
mp 4329 4433 6892
intro 6893
dne 6894
mp 1828 6889 6895
intro 6896
mp 4330 6897 4433
mp 1496 4433 6898
intro 6899
gen 6900
mp 4332 4433 6901
intro 6902
dne 6903
intro 6904
gen 6905
gen 6906
mp 4336 6798 6907
intro 6908
mp 2031 4433 4433
intro 6910
intro 6911
mp 4324 4433 6912
intro 6913
dne 6914
mp 2030 6915 4433
mp 206 4433 6916
intro 6917
imp 1305 4299
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 6807
imp 6924 89
imp 6925 89
imp 4297 6926
imp 6927 89
imp 6928 89
imp 1497 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 206
spec 4321 5 4433
spec 6935 1 6936
mp 4323 4433 4433
intro 6938
intro 6939
mp 4324 4433 6940
intro 6941
dne 6942
mp 2009 6943 4433
mp 4319 6937 6944
mp 206 4433 6945
intro 6946
mp 2030 6918 6947
intro 6948
dne 6949
intro 6950
gen 6951
gen 6952
mp 4328 6909 6953
intro 6954
= 8 51
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 2490 89
spec 3058 1 4433
spec 3057 51 6962
spec 125 1 4433
spec 124 51 6964
spec 4287 1 4433
mp 2490 6966 4433
mp 1061 6965 6967
mp 6959 4433 6968
intro 6969
mp 6961 6963 6970
mp 4321 4433 6971
intro 6972
spec 4294 1 4433
spec 4293 51 6974
mp 6959 6975 4433
mp 4321 4433 6976
intro 6977
mp 6960 6973 6978
intro 6979
dne 6980
gen 6981
mp 4322 6955 6982
intro 6983
imp 1717 1430
imp 1690 1652
all 6986
imp 3787 2779
all 6988
all 6989
spec 1582 127 4433
spec 6990 17 6991
spec 6987 5 6992
spec 6985 1 6993
mp 1525 6994 4433
mp 1495 6995 4433
mp 1496 4433 6996
intro 6997
gen 6998
mp 1992 4433 6999
intro 7000
dne 7001
intro 7002
gen 7003
intro 7004
gen 7005
gen 7006
mp 4295 6984 7007
intro 7008
spec 4285 1 4433
spec 4284 51 7010
mp 2490 7011 4433
spec 97 1 4433
mp 97 7012 7013
intro 7014
gen 7015
mp 4288 7009 7016
intro 7017
imp 367 2351
imp 136 7019
spec 229 5 4433
spec 7020 1 7021
imp 207 136
imp 1012 7023
spec 3068 5 4433
spec 7024 1 7025
mp 1008 7026 4433
mp 207 7027 4433
mp 123 7022 7028
spec 3068 1 4433
spec 3067 5 7030
mp 371 7031 4433
mp 1913 7032 4433
mp 219 7029 7033
mp 119 4433 7034
intro 7035
subst 119 0 5 5213 4433
intro 7037
= 48 17
imp 7039 89
all 7040
imp 7041 89
spec 4281 5 4433
subst 503 1 0 4433 4433
mp 7042 7043 7044
mp 1496 7038 7045
subst 3608 1 5 7046 6730
mp 119 4433 7047
intro 7048
mp 207 7036 7049
intro 7050
dne 7051
mp 119 4433 7052
intro 7053
subst 3608 1 0 4433 6730
subst 2351 0 1 7055 4433
intro 7056
spec 4281 1 4433
subst 371 5 0 4433 4433
mp 4280 7058 7059
mp 206 7057 7060
mp 119 4433 7061
intro 7062
mp 1913 7054 7063
intro 7064
dne 7065
intro 7066
intro 7067
gen 7068
gen 7069
mp 4286 7018 7070
intro 7071
spec 49 1 4433
* 0 5
= 1 7074
refl 48
law 7076
subst 7075 48 5 4433 7077
subst 2351 48 0 7073 7078
mp 1496 4433 7079
intro 7080
gen 7081
mp 4279 4433 7082
intro 7083
dne 7084
intro 7085
gen 7086
mp 4282 7072 7087
intro 7088
imp 2554 1897
= 7 599
imp 7091 89
all 7092
imp 7093 89
+ 1635 5
= 7095 282
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
imp 4386 7102
imp 7103 89
imp 7090 7104
imp 7105 89
imp 7106 89
all 7107
imp 1496 2899
= 2145 599
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 466 7114
imp 7115 89
imp 328 7116
imp 7117 89
imp 7109 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
spec 2160 127 4433
spec 7123 142 7124
+ 5 127
= 17 7126
* 2563 1330
= 184 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 939
all 7133
all 7134
* 1330 777
s 7136
* 7137 5
s 7138
= 752 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 127
= 17 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
imp 7152 89
imp 7135 7153
imp 7154 89
imp 7155 89
imp 262 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 5358
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
* 4010 1592
= 184 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 939
all 7177
all 7178
* 1592 810
s 7180
* 7181 5
s 7182
= 752 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 127
= 17 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
imp 7196 89
imp 7179 7197
imp 7198 89
imp 7199 89
imp 262 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 2076
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
spec 2085 1219 4433
spec 7216 282 7217
+ 17 142
= 127 7219
= 142 1
imp 2898 5763
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 4751 1907
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 5387
imp 7232 89
imp 7233 89
imp 1905 7234
imp 7235 89
imp 7236 89
imp 4718 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 4712 7242
imp 7243 4787
imp 7244 89
imp 7245 89
imp 7208 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 5318 5404
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
+ 1 282
= 5 7257
imp 7256 7258
imp 7251 7259
* 4556 2563
= 184 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 939
all 7266
all 7267
s 7128
* 7269 5
s 7270
= 752 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 127
= 17 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
imp 7284 89
imp 7268 7285
imp 7286 89
imp 7287 89
imp 262 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 5839
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 5908 5455
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
+ 1 599
= 5 7307
imp 7306 7308
imp 7301 7309
all 7310
* 4721 777
= 184 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 939
all 7317
all 7318
* 4010 599
s 7320
* 7321 5
s 7322
= 752 7323
imp 7324 89
all 7325
imp 7326 89
* 1 7323
+ 7328 127
= 17 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7327 7334
imp 7335 89
imp 7336 89
imp 7319 7337
imp 7338 89
imp 7339 89
imp 262 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 5931
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 5979
all 7354
all 7355
spec 3705 599 4433
mp 2553 7357 4433
spec 7356 142 7358
spec 7311 1 7359
spec 7260 17 7360
mp 7169 7361 4433
mp 7226 7362 4433
+ 7128 606
= 184 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 939
all 7369
all 7370
+ 7136 282
s 7372
* 7373 5
s 7374
= 752 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 127
= 17 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
imp 7388 89
imp 7371 7389
imp 7390 89
imp 7391 89
imp 262 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 4599 1907
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 5341
imp 7406 89
imp 7407 89
imp 5770 7408
imp 7409 89
imp 7410 89
imp 4553 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 4547 7416
imp 7417 4635
imp 7418 89
imp 7419 89
imp 7400 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
+ 7172 777
= 184 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 939
all 7431
all 7432
+ 7180 599
s 7434
* 7435 5
s 7436
= 752 7437
imp 7438 89
all 7439
imp 7440 89
* 1 7437
+ 7442 127
= 17 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7441 7448
imp 7449 89
imp 7450 89
imp 7433 7451
imp 7452 89
imp 7453 89
imp 262 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 4717 4554
imp 1496 4554
imp 4670 4737
all 7465
all 7466
imp 7467 5897
imp 7468 89
imp 7469 89
imp 262 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 1907
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 5387
imp 7484 89
imp 7485 89
imp 7464 7486
imp 7487 89
imp 7488 89
imp 7463 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 4712 7494
imp 4785 2554
imp 7496 89
imp 7495 7497
imp 7498 89
imp 7499 89
imp 7462 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7208 5404
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 7221
imp 7505 7511
+ 7261 810
= 184 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 939
all 7518
all 7519
s 7364
* 7521 5
s 7522
= 752 7523
imp 7524 89
all 7525
imp 7526 89
* 1 7523
+ 7528 127
= 17 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7527 7534
imp 7535 89
imp 7536 89
imp 7520 7537
imp 7538 89
imp 7539 89
imp 262 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 5839
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7296 5455
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 119
imp 7553 7559
all 7560
* 4721 4010
+ 7562 777
= 184 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 939
all 7568
all 7569
+ 7172 599
s 7571
* 7572 5
s 7573
= 752 7574
imp 7575 89
all 7576
imp 7577 89
* 1 7574
+ 7579 127
= 17 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7578 7585
imp 7586 89
imp 7587 89
imp 7570 7588
imp 7589 89
imp 7590 89
imp 262 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 5931
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
= 184 7562
imp 7605 89
all 7606
imp 7607 89
imp 7608 939
all 7609
all 7610
s 7172
* 7612 5
s 7613
= 752 7614
imp 7615 89
all 7616
imp 7617 89
* 1 7614
+ 7619 127
= 17 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7618 7625
imp 7626 89
imp 7627 89
imp 7611 7628
imp 7629 89
imp 7630 89
imp 262 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 5973
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 119
imp 7604 7645
all 7646
all 7647
imp 5857 7648
* 4869 810
+ 7650 777
= 184 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 939
all 7656
all 7657
* 4556 606
+ 7659 599
s 7660
* 7661 5
s 7662
= 752 7663
imp 7664 89
all 7665
imp 7666 89
* 1 7663
+ 7668 127
= 17 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7667 7674
imp 7675 89
imp 7676 89
imp 7658 7677
imp 7678 89
imp 7679 89
imp 262 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 6087
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
= 184 7650
imp 7694 89
all 7695
imp 7696 89
imp 7697 939
all 7698
all 7699
s 7659
* 7701 5
s 7702
= 752 7703
imp 7704 89
all 7705
imp 7706 89
* 1 7703
+ 7708 127
= 17 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7707 7714
imp 7715 89
imp 7716 89
imp 7700 7717
imp 7718 89
imp 7719 89
imp 262 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 6129
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 119
imp 7693 7734
all 7735
all 7736
imp 5871 7737
all 7738
spec 3238 599 4433
spec 7739 142 7740
spec 7649 5 7741
+ 2601 17
= 7743 599
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 1092 7748
= 5 282
imp 4554 7750
imp 7749 89
imp 4480 7752
imp 7753 89
imp 7751 7754
mp 7753 4433 4433
intro 7756
intro 7757
mp 7755 4433 7758
intro 7759
dne 7760
mp 4480 7761 6578
mp 1092 4433 4433
intro 7763
intro 7764
mp 7749 7762 7765
intro 7766
dne 7767
mp 1092 7742 7768
spec 7561 127 7769
spec 7512 1 7770
imp 967 7500
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
* 599 142
+ 7777 5
* 606 282
+ 7779 17
= 1 7780
imp 7755 89
imp 4554 1590
+ 7779 1
= 7784 599
imp 7785 89
imp 5857 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 4480 7791
imp 7792 89
imp 7783 7793
imp 7794 89
imp 4719 2554
* 777 599
+ 7797 1
= 7798 606
imp 7799 89
imp 5871 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 4641 7805
imp 7806 89
imp 7796 7807
imp 7808 89
imp 4719 2827
+ 4050 5
= 7811 606
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 5857 7816
imp 7817 89
imp 4641 7818
imp 7819 89
imp 7810 7820
imp 7821 89
imp 7822 7785
imp 7809 7823
imp 5985 1496
* 810 17
+ 7826 1
= 7827 777
imp 7828 89
imp 5990 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 4793 7834
imp 7835 89
imp 7825 7836
imp 7837 89
imp 5985 2547
+ 4612 5
= 7840 777
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 5871 7845
imp 7846 89
imp 4793 7847
imp 7848 89
imp 7839 7849
imp 7850 89
= 5873 606
imp 7851 7852
imp 7838 7853
all 7854
= 2305 810
imp 7856 89
imp 2304 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 580 7862
imp 7863 89
imp 1498 7864
imp 7865 89
imp 1314 4541
= 2127 810
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 510 7872
imp 7873 89
imp 580 7874
imp 7875 89
imp 7867 7876
imp 7877 89
imp 7878 4800
imp 7866 7879
all 7880
all 7881
spec 2374 282 4433
spec 7882 599 7883
spec 7855 142 7884
spec 7824 5 7885
mp 7795 7886 4433
mp 7782 7887 4433
refl 7778
law 7889
subst 7781 7778 282 7888 7890
subst 7776 282 7778 7891 4433
mp 7425 7771 7892
mp 7169 7893 4433
subst 7221 1 7219 7363 7894
mp 7220 4433 7895
intro 7896
gen 7897
mp 7171 7218 7898
intro 7899
dne 7900
mp 7127 4433 7901
intro 7902
gen 7903
mp 7108 7125 7904
intro 7905
dne 7906
intro 7907
intro 7908
gen 7909
gen 7910
intro 7911
intro 7912
gen 7913
gen 7914
gen 7915
mp 4276 7089 7916
intro 7917
mp 4237 4433 4433
intro 7919
intro 7920
mp 4240 4433 7921
intro 7922
dne 7923
mp 462 7924 4433
intro 7925
intro 7926
gen 7927
gen 7928
gen 7929
mp 4245 7918 7930
intro 7931
all 2307
imp 7933 89
= 4221 436
imp 7935 89
all 7936
imp 7937 89
= 162 2336
imp 7939 89
all 7940
imp 7941 89
+ 2336 1
= 7943 5
imp 7944 89
all 7945
imp 7946 89
= 162 5
imp 7948 89
all 7949
imp 7950 89
imp 7947 7951
imp 7942 7952
+ 1219 1
= 7954 17
imp 7955 89
all 7956
imp 7957 89
= 7954 5
imp 7959 89
all 7960
imp 7961 89
imp 123 7962
imp 7958 7963
all 7964
spec 140 70 4433
spec 7965 69 7966
spec 7953 127 7967
= 128 127
imp 7969 89
all 7970
imp 7971 89
= 143 142
imp 7973 89
all 7974
imp 7975 89
= 162 2242
imp 7977 89
all 7978
imp 7979 89
imp 123 7980
imp 7976 7981
= 1425 282
imp 7983 89
all 7984
imp 7985 89
= 5630 2210
imp 7987 89
all 7988
imp 7989 89
imp 123 7990
imp 7986 7991
all 7992
= 1584 127
imp 7994 89
all 7995
imp 7996 89
= 6236 163
imp 7998 89
all 7999
imp 8000 89
imp 123 8001
imp 7997 8002
all 8003
all 8004
spec 172 17 4433
spec 8005 17 8006
spec 7993 1 8007
spec 7982 5 8008
spec 107 17 4433
mp 7972 8009 8010
mp 219 8011 4433
mp 7938 7968 8012
imp 1431 206
imp 2350 89
all 8015
imp 8016 89
imp 447 8017
imp 8018 89
imp 8014 8019
imp 8020 89
all 2348
imp 8022 89
imp 8021 8023
spec 6501 17 6502
spec 8024 5 8025
mp 2316 8026 4433
mp 7934 8013 8027
intro 8028
mp 4226 4433 8029
= 649 142
imp 8031 89
all 8032
imp 8033 89
spec 196 127 4433
= 649 163
imp 8036 89
all 8037
imp 8038 89
= 3330 161
imp 8040 89
all 8041
imp 8042 89
= 3330 5
imp 8044 89
all 8045
imp 8046 89
imp 7951 8047
imp 8043 8048
= 3707 17
imp 8050 89
all 8051
imp 8052 89
= 3707 5
imp 8054 89
all 8055
imp 8056 89
imp 123 8057
imp 8053 8058
all 8059
spec 140 386 4433
spec 8060 70 8061
spec 8049 127 8062
* 127 183
+ 8064 1
= 8065 163
imp 8066 89
all 8067
imp 8068 89
= 649 8064
imp 8070 89
all 8071
imp 8072 89
* 142 386
= 3330 8074
imp 8075 89
all 8076
imp 8077 89
+ 8074 1
= 8079 5
imp 8080 89
all 8081
imp 8082 89
imp 8083 8047
imp 8078 8084
spec 8060 4211 8061
spec 8085 70 8086
* 142 6
= 3330 8088
imp 8089 89
all 8090
imp 8091 89
imp 8021 8092
imp 447 8093
= 3707 4211
imp 8095 89
all 8096
imp 8097 89
imp 6497 8098
imp 328 8099
all 8100
spec 4219 127 4433
spec 8101 17 8102
spec 8094 5 8103
mp 580 8104 4433
mp 2316 8105 4433
mp 8073 8087 8106
= 8079 2242
imp 8108 89
all 8109
imp 8110 89
imp 5577 8111
imp 7976 8112
spec 7993 6 8007
spec 8113 1 8114
mp 7972 8115 8010
imp 219 89
spec 646 1 4433
spec 645 5 8118
mp 8117 8119 4433
mp 201 8116 8120
mp 8069 8107 8121
mp 8039 8063 8122
mp 4225 8123 4433
mp 8034 8035 8124
intro 8125
dne 8126
intro 8127
mp 4227 8030 8128
intro 8129
intro 8130
intro 8131
gen 8132
gen 8133
gen 8134
gen 8135
mp 4236 7932 8136
intro 8137
mp 2323 4433 4433
intro 8139
intro 8140
mp 2325 4433 8141
intro 8142
dne 8143
mp 328 8144 4433
+ 5 436
s 8146
+ 8147 1
= 8148 8064
imp 8149 89
all 8150
imp 8151 89
= 649 8147
imp 8153 89
all 8154
imp 8155 89
+ 17 2336
s 8157
= 3330 8158
imp 8159 89
all 8160
imp 8161 89
+ 8158 1
= 8163 5
imp 8164 89
all 8165
imp 8166 89
imp 8167 8047
imp 8162 8168
+ 1 69
s 8170
spec 8060 8171 8061
spec 8169 4211 8172
= 386 8171
= 648 1
imp 8175 8047
spec 125 386 4433
spec 8176 8171 8177
= 648 208
= 532 1
* 5 17
+ 1 8181
= 1 8146
= 8146 8
= 341 1139
spec 66 17 4433
spec 8185 5 8186
refl 8170
law 8188
subst 8184 69 8181 8187 8189
subst 8183 8170 8182 8190 8189
+ 8181 1
+ 1 2464
= 5096 8193
spec 15 8181 4433
spec 8194 1 8195
= 532 13
refl 2112
law 8198
subst 8197 69 8181 8187 8199
subst 8180 8192 8182 8196 8200
subst 8180 8182 8170 8191 8201
= 1 532
subst 8203 2112 127 4433 8199
subst 7221 2112 8170 8202 8204
refl 386
law 8206
subst 8179 127 8170 8205 8207
mp 8174 8178 8208
mp 8156 8173 8209
+ 127 436
+ 8211 1
= 8212 8064
imp 8213 89
all 8214
imp 8215 89
= 8148 8211
imp 8217 89
all 8218
imp 8219 89
+ 142 2336
= 8163 8221
imp 8222 89
all 8223
imp 8224 89
+ 8221 1
= 8226 5
imp 8227 89
all 8228
imp 8229 89
imp 8230 8167
imp 8225 8231
+ 127 2657
s 8233
+ 8234 1
= 8235 17
imp 8236 89
all 8237
imp 8238 89
= 8235 5
imp 8240 89
all 8241
imp 8242 89
imp 123 8243
imp 8239 8244
all 8245
+ 17 69
spec 140 8171 4433
spec 8246 8247 8248
spec 8232 4211 8249
= 2305 436
imp 8251 89
all 8252
imp 8253 89
= 8163 6266
imp 8255 89
all 8256
imp 8257 89
imp 7947 8258
imp 2393 8259
s 2654
+ 8261 1
= 8262 562
imp 8263 89
all 8264
imp 8265 89
imp 123 8266
imp 2335 8267
all 8268
spec 4209 1 4433
spec 4208 17 8270
spec 8269 69 8271
spec 8260 69 8272
mp 510 8273 4433
spec 107 69 4433
mp 8254 8274 8275
mp 8220 8250 8276
= 8247 4211
= 8211 1
imp 8279 8230
spec 125 8247 4433
spec 8280 4211 8281
+ 8181 17
= 1 8064
= 8064 1
* 17 4387
* 127 4481
= 8287 1
+ 17 8181
= 128 3397
spec 15 17 4433
spec 8290 8181 8291
* 17 51
+ 8293 69
* 127 51
+ 8295 436
= 8296 1
= 8211 128
refl 8247
law 8299
subst 8298 69 8181 8187 8300
+ 1 436
= 8296 8302
spec 53 17 4433
refl 8294
law 8305
subst 8303 8293 17 8304 8306
subst 8297 8247 8289 8301 8307
* 127 319
+ 8295 341
= 8309 8310
* 142 8
+ 2242 1509
= 8312 8313
all 8314
spec 74 17 4433
spec 8315 51 8316
spec 8311 5 8317
subst 8288 8294 8289 8308 8318
subst 8288 8289 8283 8292 8319
= 8064 341
refl 4211
law 8322
subst 8321 6 4387 6396 8323
subst 8285 8286 8283 8320 8324
subst 8284 4211 8283 8325 8323
subst 8279 8289 8283 8292 8301
subst 8279 8283 4211 8326 8327
mp 8278 8282 8328
mp 8216 8277 8329
mp 8152 8210 8330
intro 8331
mp 2113 4433 4433
intro 8333
intro 8334
mp 2115 4433 8335
intro 8336
dne 8337
mp 2113 8332 8338
intro 8339
mp 510 4433 4433
intro 8341
intro 8342
mp 2115 4433 8343
intro 8344
dne 8345
mp 510 8340 8346
intro 8347
mp 2116 8348 4433
mp 8073 4433 8349
intro 8350
gen 8351
mp 2118 8145 8352
intro 8353
dne 8354
intro 8355
intro 8356
gen 8357
gen 8358
gen 8359
mp 4220 8138 8360
intro 8361
+ 648 17
+ 8363 1
= 8364 150
imp 8365 89
all 8366
imp 8367 89
= 4200 8363
imp 8369 89
all 8370
imp 8371 89
+ 282 127
s 8373
+ 8374 1
+ 650 127
= 8375 8376
imp 8377 89
all 8378
imp 8379 89
+ 8376 1
= 8381 5
imp 8382 89
all 8383
imp 8384 89
= 8375 5
imp 8386 89
all 8387
imp 8388 89
imp 8385 8389
imp 8380 8390
+ 1223 1
= 8392 17
imp 8393 89
all 8394
imp 8395 89
= 8392 5
imp 8397 89
all 8398
imp 8399 89
imp 123 8400
imp 8396 8401
all 8402
+ 386 5
s 150
spec 140 8405 4433
spec 8403 8404 8406
spec 8391 25 8407
= 8405 8404
= 4199 1
imp 8410 8389
spec 125 8405 4433
spec 8411 8404 8412
= 1 8363
s 143
= 649 8415
spec 11 127 4433
spec 8416 5 8417
refl 8404
law 8419
subst 8414 8404 8405 8418 8420
mp 8409 8413 8421
mp 8372 8408 8422
= 3330 142
imp 8424 89
all 8425
imp 8426 89
= 8381 6266
imp 8428 89
all 8429
imp 8430 89
imp 136 8431
imp 8427 8432
= 3707 282
imp 8434 89
all 8435
imp 8436 89
+ 876 17
+ 8438 1
= 8439 562
imp 8440 89
all 8441
imp 8442 89
imp 123 8443
imp 8437 8444
all 8445
= 3813 127
imp 8447 89
all 8448
imp 8449 89
+ 1377 17
+ 8451 1
= 8452 150
imp 8453 89
all 8454
imp 8455 89
imp 123 8456
imp 8450 8457
all 8458
all 8459
spec 159 386 4433
spec 8460 17 8461
spec 8446 5 8462
spec 8433 1 8463
mp 1977 8464 4433
mp 123 8465 4433
mp 8368 8423 8466
intro 8467
intro 8468
gen 8469
gen 8470
gen 8471
gen 8472
mp 4210 8362 8473
intro 8474
imp 2138 89
all 8476
imp 1496 1897
= 2145 282
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 466 8483
imp 8484 89
imp 328 8485
imp 8486 89
imp 8478 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
spec 2160 17 4433
spec 8492 5 8493
spec 2307 1 4433
= 7943 282
imp 8496 89
imp 2345 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 447 8502
imp 8503 89
imp 1432 8504
imp 8505 89
imp 1431 1897
+ 1509 5
= 8508 282
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 2304 8513
imp 8514 89
imp 447 8515
imp 8516 89
imp 8507 8517
imp 8518 89
imp 8519 2306
imp 8506 8520
= 319 282
imp 8522 89
all 8523
imp 8524 89
= 5630 599
imp 8526 89
imp 7094 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8525 8532
imp 8533 89
imp 1653 8534
imp 8535 89
imp 1590 2899
+ 1364 5
= 8538 599
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 2345 8543
imp 8544 89
imp 8525 8545
imp 8546 89
imp 8537 8547
imp 8548 89
imp 8549 2347
imp 8536 8550
all 8551
= 2305 606
imp 8553 89
imp 2304 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 580 8559
imp 8560 89
imp 1498 8561
imp 8562 89
imp 1314 2827
= 2127 606
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 510 8569
imp 8570 89
imp 580 8571
imp 8572 89
imp 8564 8573
imp 8574 89
imp 8575 6487
imp 8563 8576
all 8577
all 8578
spec 2374 127 4433
spec 8579 17 8580
spec 8552 5 8581
spec 8521 1 8582
mp 2316 8583 4433
mp 2138 8584 4433
mp 2113 8495 8585
intro 8586
mp 7934 4433 8587
intro 8588
gen 8589
mp 8477 8494 8590
intro 8591
dne 8592
intro 8593
gen 8594
gen 8595
gen 8596
mp 4198 8475 8597
intro 8598
imp 2553 4179
imp 4472 206
imp 8601 89
imp 8600 8602
imp 8603 89
imp 2553 4139
imp 8605 5533
imp 8606 89
* 2563 3804
= 184 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 939
all 8613
all 8614
* 1330 3814
s 8616
* 8617 5
s 8618
= 4509 8619
imp 8620 89
all 8621
imp 8622 89
* 1 8619
+ 8624 777
= 17 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8623 8630
imp 8631 89
imp 8632 89
imp 8615 8633
imp 8634 89
imp 8635 89
imp 262 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
* 2563 1592
= 184 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 939
all 8650
all 8651
s 3105
* 8653 5
s 8654
= 3707 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 599
= 17 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
imp 8668 89
imp 8652 8669
imp 8670 89
imp 8671 89
imp 262 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 4552 1431
imp 1373 4572
all 8682
all 8683
imp 8684 1393
imp 8685 89
imp 8686 89
imp 262 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 1669
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 1634 4617
imp 4610 8701
imp 8702 89
imp 8700 8703
imp 8704 89
imp 8705 89
imp 1591 8706
imp 8707 89
imp 8708 89
imp 8681 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 4547 8714
imp 4633 1314
imp 8716 89
imp 8715 8717
imp 8718 89
imp 1092 4572
all 8720
all 8721
imp 8722 1127
imp 8723 89
imp 8724 89
imp 262 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 3928
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 3934 4617
imp 4610 8739
imp 8740 89
imp 8738 8741
imp 8742 89
imp 8743 89
imp 3925 8744
imp 8745 89
imp 8746 89
imp 4796 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 4547 8752
imp 4633 206
imp 8754 89
imp 8753 8755
imp 8756 89
+ 25 51
= 142 8758
imp 8757 8759
imp 8719 8760
imp 8680 8761
imp 4637 8762
imp 8644 8763
+ 2563 51
* 4010 8765
= 184 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 939
all 8771
all 8772
s 3967
* 8774 5
s 8775
= 4674 8776
imp 8777 89
all 8778
imp 8779 89
* 1 8776
+ 8781 810
= 17 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8780 8787
imp 8788 89
imp 8789 89
imp 8773 8790
imp 8791 89
imp 8792 89
imp 262 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 4719 4554
imp 7478 4753
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 4772
imp 8808 89
imp 8809 89
imp 8802 8810
imp 8811 89
imp 8812 89
imp 7463 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 4712 8818
imp 8819 7497
imp 8820 89
* 4010 2563
= 184 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 939
all 8827
all 8828
s 4070
* 8830 5
s 8831
= 3813 8832
imp 8833 89
all 8834
imp 8835 89
* 1 8832
+ 8837 606
= 17 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8836 8843
imp 8844 89
imp 8845 89
imp 8829 8846
imp 8847 89
imp 8848 89
imp 262 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 5379 2759
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 2555 4769
imp 4762 8863
imp 8864 89
imp 8862 8865
imp 8866 89
imp 8867 89
imp 2757 8868
imp 8869 89
imp 8870 89
imp 5365 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 4712 8876
imp 8877 5401
imp 8878 89
= 3926 0
imp 8880 1496
imp 1092 4737
all 8882
all 8883
imp 8884 1127
imp 8885 89
imp 8886 89
imp 262 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
= 64 3814
imp 8896 89
imp 8895 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8880 89
imp 8903 4769
imp 4762 8904
imp 8905 89
imp 8902 8906
imp 8907 89
imp 8908 89
imp 8881 8909
imp 8910 89
imp 8911 89
imp 4941 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 4712 8917
imp 4785 206
imp 8919 89
imp 8918 8920
imp 8921 89
= 282 3593
imp 8922 8923
imp 8879 8924
imp 8857 8925
imp 8821 8926
imp 8801 8927
all 8928
+ 4010 51
* 4556 8930
= 184 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 939
all 8936
all 8937
+ 2953 1
s 8608
* 8940 5
s 8941
= 8939 8942
imp 8943 89
all 8944
imp 8945 89
* 1 8942
+ 8947 1330
= 17 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8946 8953
imp 8954 89
imp 8955 89
imp 8938 8956
imp 8957 89
imp 8958 89
imp 262 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 4867 4719
imp 5985 4719
imp 4820 4885
all 8970
all 8971
= 752 4826
imp 8973 89
all 8974
imp 8975 89
+ 4831 127
= 17 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8976 8982
imp 8983 89
imp 8984 89
imp 8972 8985
imp 8986 89
imp 8987 89
imp 262 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
= 64 810
imp 8997 89
imp 8996 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 5985 89
imp 9004 4914
imp 4908 9005
imp 9006 89
imp 9003 9007
imp 9008 89
imp 9009 89
imp 8969 9010
imp 9011 89
imp 9012 89
imp 8968 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 4862 9018
imp 4930 4554
imp 9020 89
imp 9019 9021
imp 9022 89
* 4556 4010
= 184 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 939
all 9029
all 9030
s 8645
* 9032 5
s 9033
= 3330 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 282
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
imp 9047 89
imp 9031 9048
imp 9049 89
imp 9050 89
imp 262 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 5430 1701
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 1468 4914
imp 4908 9065
imp 9066 89
imp 9064 9067
imp 9068 89
imp 9069 89
imp 1432 9070
imp 9071 89
imp 9072 89
imp 5416 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 4862 9078
imp 9079 5452
imp 9080 89
= 3814 0
imp 9082 1496
imp 1092 4885
all 9084
all 9085
imp 9086 1127
imp 9087 89
imp 9088 89
imp 262 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
= 64 3966
imp 9098 89
imp 9097 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9082 89
imp 9105 4914
imp 4908 9106
imp 9107 89
imp 9104 9108
imp 9109 89
imp 9110 89
imp 9083 9111
imp 9112 89
imp 9113 89
imp 5052 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 4862 9119
imp 4930 206
imp 9121 89
imp 9120 9122
imp 9123 89
= 599 3593
imp 9124 9125
imp 9081 9126
imp 9059 9127
imp 9023 9128
imp 8967 9129
all 9130
all 9131
+ 4556 51
* 4721 9133
= 184 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 939
all 9139
all 9140
+ 4824 1
s 8766
* 9143 5
s 9144
= 9142 9145
imp 9146 89
all 9147
imp 9148 89
* 1 9145
+ 9150 1592
= 17 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9149 9156
imp 9157 89
imp 9158 89
imp 9141 9159
imp 9160 89
imp 9161 89
imp 262 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 4978 1590
= 810 0
imp 9172 1590
imp 2867 4996
all 9174
all 9175
imp 9176 2887
imp 9177 89
imp 9178 89
imp 262 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
= 64 1330
imp 9188 89
imp 9187 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9172 89
imp 9195 5025
imp 5019 9196
imp 9197 89
imp 9194 9198
imp 9199 89
imp 9200 89
imp 9173 9201
imp 9202 89
imp 9203 89
imp 9171 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 4973 9209
imp 5041 1431
imp 9211 89
imp 9210 9212
imp 9213 89
* 4721 4556
= 184 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 939
all 9220
all 9221
s 8822
* 9223 5
s 9224
= 3330 9225
imp 9226 89
all 9227
imp 9228 89
* 1 9225
+ 9230 282
= 17 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9229 9236
imp 9237 89
imp 9238 89
imp 9222 9239
imp 9240 89
imp 9241 89
imp 262 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 5951 1701
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 1468 5025
imp 5019 9256
imp 9257 89
imp 9255 9258
imp 9259 89
imp 9260 89
imp 1432 9261
imp 9262 89
imp 9263 89
imp 5937 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 4973 9269
imp 9270 5970
imp 9271 89
imp 4978 1496
= 3966 0
imp 9274 1496
imp 1092 4996
all 9276
all 9277
imp 9278 1127
imp 9279 89
imp 9280 89
imp 262 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
= 64 3804
imp 9290 89
imp 9289 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9274 89
imp 9297 5025
imp 5019 9298
imp 9299 89
imp 9296 9300
imp 9301 89
imp 9302 89
imp 9275 9303
imp 9304 89
imp 9305 89
imp 9273 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 4973 9311
imp 5041 206
imp 9313 89
imp 9312 9314
imp 9315 89
imp 9316 3952
imp 9272 9317
imp 9250 9318
imp 9214 9319
imp 9170 9320
all 9321
all 9322
all 9323
+ 4721 51
* 4869 9325
= 184 9326
imp 9327 89
all 9328
imp 9329 89
imp 9330 939
all 9331
all 9332
s 8931
* 9334 5
s 9335
= 3813 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 606
= 17 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
imp 9349 89
imp 9333 9350
imp 9351 89
imp 9352 89
imp 262 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 6019 1590
imp 2867 6037
all 9363
all 9364
imp 9365 2887
imp 9366 89
imp 9367 89
imp 262 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 2759
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 2555 6066
imp 6060 9382
imp 9383 89
imp 9381 9384
imp 9385 89
imp 9386 89
imp 3844 9387
imp 9388 89
imp 9389 89
imp 9362 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 6014 9395
imp 6082 1431
imp 9397 89
imp 9396 9398
imp 9399 89
* 4869 4721
= 184 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 939
all 9406
all 9407
s 9024
* 9409 5
s 9410
= 3330 9411
imp 9412 89
all 9413
imp 9414 89
* 1 9411
+ 9416 282
= 17 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9415 9422
imp 9423 89
imp 9424 89
imp 9408 9425
imp 9426 89
imp 9427 89
imp 262 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 6107 1701
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 1468 6066
imp 6060 9442
imp 9443 89
imp 9441 9444
imp 9445 89
imp 9446 89
imp 1432 9447
imp 9448 89
imp 9449 89
imp 6093 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 6014 9455
imp 9456 6126
imp 9457 89
imp 6019 1496
= 3804 0
imp 9460 1496
imp 1092 6037
all 9462
all 9463
imp 9464 1127
imp 9465 89
imp 9466 89
imp 262 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
= 64 8765
imp 9476 89
imp 9475 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9460 89
imp 9483 6066
imp 6060 9484
imp 9485 89
imp 9482 9486
imp 9487 89
imp 9488 89
imp 9461 9489
imp 9490 89
imp 9491 89
imp 9459 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 6014 9497
imp 6082 206
imp 9499 89
imp 9498 9500
imp 9501 89
imp 9502 3952
imp 9458 9503
imp 9436 9504
imp 9400 9505
imp 9361 9506
all 9507
all 9508
all 9509
all 9510
+ 4869 51
* 1330 9512
= 184 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 939
all 9518
all 9519
* 777 9133
s 9521
* 9522 5
s 9523
= 3813 9524
imp 9525 89
all 9526
imp 9527 89
* 1 9524
+ 9529 606
= 17 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 9528 9535
imp 9536 89
imp 9537 89
imp 9520 9538
imp 9539 89
imp 9540 89
imp 262 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
* 1330 4869
= 184 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 939
all 9555
all 9556
* 777 4556
s 9558
* 9559 5
s 9560
= 3330 9561
imp 9562 89
all 9563
imp 9564 89
* 1 9561
+ 9566 282
= 17 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9565 9572
imp 9573 89
imp 9574 89
imp 9557 9575
imp 9576 89
imp 9577 89
imp 262 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
= 8765 0
imp 9587 1496
= 64 8930
imp 9589 89
imp 2793 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9587 89
imp 9596 2642
imp 2542 9597
imp 9598 89
imp 9595 9599
imp 9600 89
imp 9601 89
imp 9588 9602
imp 9603 89
imp 9604 89
imp 2779 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 2833 9610
imp 9611 2847
imp 9612 89
imp 9613 3952
imp 3922 9614
imp 9586 9615
imp 3863 9616
imp 9549 9617
all 9618
all 9619
all 9620
all 9621
all 9622
imp 3614 9623
spec 3964 282 4433
spec 9624 599 9625
mp 2553 9626 4433
spec 9511 142 9627
spec 9324 127 9628
spec 9132 17 9629
spec 8929 5 9630
spec 8764 1 9631
mp 4003 9632 4433
mp 4471 4433 5072
mp 2553 4433 4433
intro 9635
dne 9636
intro 9637
mp 4473 9634 9638
intro 9639
mp 4476 9633 9640
mp 4105 9641 4433
mp 8605 4433 5072
mp 5532 9643 9638
intro 9644
mp 8607 9642 9645
mp 8600 4433 5072
mp 8601 9647 9638
intro 9648
mp 8604 9646 9649
intro 9650
intro 9651
intro 9652
intro 9653
intro 9654
gen 9655
gen 9656
gen 9657
gen 9658
gen 9659
intro 9660
gen 9661
gen 9662
mp 4192 8599 9663
intro 9664
= 1377 0
imp 9666 1496
= 64 2871
imp 9668 89
imp 2793 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9666 89
imp 9675 2642
imp 2542 9676
imp 9677 89
imp 9674 9678
imp 9679 89
imp 9680 89
imp 9667 9681
imp 9682 89
imp 9683 89
imp 2779 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 2833 9689
imp 9690 2847
imp 9691 89
* 1592 2563
= 184 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 939
all 9698
all 9699
* 810 1330
s 9701
* 9702 5
s 9703
= 752 9704
imp 9705 89
all 9706
imp 9707 89
* 1 9704
+ 9709 127
= 17 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9708 9715
imp 9716 89
imp 9717 89
imp 9700 9718
imp 9719 89
imp 9720 89
imp 262 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 6721
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
s 2563
* 1592 9735
= 184 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 939
all 9741
all 9742
* 810 2953
s 9744
* 9745 5
s 9746
= 752 9747
imp 9748 89
all 9749
imp 9750 89
* 1 9747
+ 9752 127
= 17 9753
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 9751 9758
imp 9759 89
imp 9760 89
imp 9743 9761
imp 9762 89
imp 9763 89
imp 262 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 4008 2554
imp 4505 4026
all 9774
all 9775
imp 9776 4588
imp 9777 89
imp 9778 89
imp 262 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 1907
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 5287
imp 9793 89
imp 9794 89
imp 5770 9795
imp 9796 89
imp 9797 89
imp 9773 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 2553 9803
imp 4472 1590
imp 9805 89
imp 9804 9806
imp 9807 89
imp 9808 89
imp 9772 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
s 4010
* 2563 9815
= 184 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 939
all 9821
all 9822
* 1330 4824
s 9824
* 9825 5
s 9826
= 752 9827
imp 9828 89
all 9829
imp 9830 89
* 1 9827
+ 9832 127
= 17 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9831 9838
imp 9839 89
imp 9840 89
imp 9823 9841
imp 9842 89
imp 9843 89
imp 262 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 4552 4554
imp 4670 4572
all 9854
all 9855
imp 9856 5897
imp 9857 89
imp 9858 89
imp 262 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 1907
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9872 5341
imp 9873 89
imp 9874 89
imp 7464 9875
imp 9876 89
imp 9877 89
imp 9853 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 4547 9883
imp 4633 2554
imp 9885 89
imp 9884 9886
imp 9887 89
imp 9888 89
imp 9852 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
* 2563 4010
= 184 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 939
all 9900
all 9901
s 3864
* 9903 5
s 9904
= 752 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 127
= 17 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
imp 9918 89
imp 9902 9919
imp 9920 89
imp 9921 89
imp 262 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 5763
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
= 2871 0
imp 9936 1496
= 64 3479
imp 9938 89
imp 4157 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9936 89
imp 9945 4055
imp 4049 9946
imp 9947 89
imp 9944 9948
imp 9949 89
imp 9950 89
imp 9937 9951
imp 9952 89
imp 9953 89
imp 4140 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 2553 9959
imp 9960 8602
imp 9961 89
imp 9962 8759
imp 9935 9963
imp 9894 9964
s 4556
* 4010 9966
= 184 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 939
all 9972
all 9973
s 9736
* 9975 5
s 9976
= 752 9977
imp 9978 89
all 9979
imp 9980 89
* 1 9977
+ 9982 127
= 17 9983
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 9981 9988
imp 9989 89
imp 9990 89
imp 9974 9991
imp 9992 89
imp 9993 89
imp 262 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 4717 4719
imp 1496 4719
imp 4820 4737
all 10005
all 10006
imp 10007 8985
imp 10008 89
imp 10009 89
imp 262 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10018 1907
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 5387
imp 10024 89
imp 10025 89
imp 10004 10026
imp 10027 89
imp 10028 89
imp 10003 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 4712 10034
imp 4785 4554
imp 10036 89
imp 10035 10037
imp 10038 89
imp 10039 89
imp 10002 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
* 4010 4556
= 184 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 939
all 10051
all 10052
s 9693
* 10054 5
s 10055
= 752 10056
imp 10057 89
all 10058
imp 10059 89
* 1 10056
+ 10061 127
= 17 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10060 10067
imp 10068 89
imp 10069 89
imp 10053 10070
imp 10071 89
imp 10072 89
imp 262 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 7246
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
= 3479 0
imp 10087 1496
= 64 2953
imp 10089 89
imp 8733 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10087 89
imp 10096 4617
imp 4610 10097
imp 10098 89
imp 10095 10099
imp 10100 89
imp 10101 89
imp 10088 10102
imp 10103 89
imp 10104 89
imp 4796 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 4547 10110
imp 10111 8755
imp 10112 89
imp 10113 8923
imp 10086 10114
imp 10045 10115
all 10116
s 4721
* 4556 10118
= 184 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 939
all 10124
all 10125
s 9816
* 10127 5
s 10128
= 752 10129
imp 10130 89
all 10131
imp 10132 89
* 1 10129
+ 10134 127
= 17 10135
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 10133 10140
imp 10141 89
imp 10142 89
imp 10126 10143
imp 10144 89
imp 10145 89
imp 262 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 4867 1590
imp 2867 4885
all 10156
all 10157
imp 10158 2887
imp 10159 89
imp 10160 89
imp 262 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 1907
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 5438
imp 10175 89
imp 10176 89
imp 2907 10177
imp 10178 89
imp 10179 89
imp 10155 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 4862 10185
imp 4930 1431
imp 10187 89
imp 10186 10188
imp 10189 89
imp 10190 89
imp 10154 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
* 4556 4721
= 184 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 939
all 10202
all 10203
s 9895
* 10205 5
s 10206
= 752 10207
imp 10208 89
all 10209
imp 10210 89
* 1 10207
+ 10212 127
= 17 10213
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 10211 10218
imp 10219 89
imp 10220 89
imp 10204 10221
imp 10222 89
imp 10223 89
imp 262 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 5839
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
= 2953 0
imp 10238 1496
= 64 4824
imp 10240 89
imp 8895 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10238 89
imp 10247 4769
imp 4762 10248
imp 10249 89
imp 10246 10250
imp 10251 89
imp 10252 89
imp 10239 10253
imp 10254 89
imp 10255 89
imp 4941 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 4712 10261
imp 10262 8920
imp 10263 89
imp 10264 3594
imp 10237 10265
imp 10196 10266
all 10267
all 10268
* 4721 3479
= 184 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 939
all 10275
all 10276
* 4010 1377
s 10278
* 10279 5
s 10280
= 752 10281
imp 10282 89
all 10283
imp 10284 89
* 1 10281
+ 10286 127
= 17 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 10285 10292
imp 10293 89
imp 10294 89
imp 10277 10295
imp 10296 89
imp 10297 89
imp 262 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 9187 1907
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 5916
imp 10312 89
imp 10313 89
imp 2907 10314
imp 10315 89
imp 10316 89
imp 9171 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 4973 10322
imp 10323 9212
imp 10324 89
imp 10325 89
imp 10306 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
* 4721 810
= 184 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 939
all 10337
all 10338
* 4010 606
s 10340
* 10341 5
s 10342
= 752 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 127
= 17 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
imp 10356 89
imp 10339 10357
imp 10358 89
imp 10359 89
imp 262 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 5931
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 9097 3567
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 3573 4914
imp 4908 10379
imp 10380 89
imp 10378 10381
imp 10382 89
imp 10383 89
imp 3565 10384
imp 10385 89
imp 10386 89
imp 5052 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 4862 10392
imp 10393 9122
imp 10394 89
imp 10395 3594
imp 10373 10396
imp 10331 10397
all 10398
all 10399
all 10400
imp 2553 10401
spec 3602 282 4433
spec 10402 599 10403
mp 2833 10404 4433
spec 10269 127 10405
spec 10117 5 10406
spec 9965 1 10407
= 184 9824
imp 10409 89
all 10410
imp 10411 89
imp 10412 939
all 10413
all 10414
* 777 3479
s 10416
* 10417 5
s 10418
= 3813 10419
imp 10420 89
all 10421
imp 10422 89
* 1 10419
+ 10424 606
= 17 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10423 10430
imp 10431 89
imp 10432 89
imp 10415 10433
imp 10434 89
imp 10435 89
imp 262 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 3863 89
imp 10444 10445
imp 10446 89
spec 9812 142 4433
imp 598 939
all 10449
all 10450
* 386 5
s 10452
= 4509 10453
imp 10454 89
all 10455
imp 10456 89
* 1 10453
+ 10458 777
= 17 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 10457 10464
imp 10465 89
imp 10466 89
imp 10451 10467
imp 10468 89
imp 10469 89
imp 262 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
* 282 4141
* 282 876
* 599 3923
= 10481 1
* 282 599
+ 282 10483
* 599 1377
= 1 10485
= 10485 1
* 282 6542
+ 51 606
* 599 10489
= 10490 1
* 282 51
+ 10492 10483
* 599 51
* 599 606
+ 10494 10495
+ 1 10495
= 10496 10497
spec 53 282 4433
refl 10493
law 10500
subst 10498 10492 282 10499 10501
* 599 319
+ 10494 1635
= 10503 10504
spec 6187 51 6188
spec 10505 599 10506
subst 10491 10493 10484 10502 10507
= 10485 1635
= 1377 1
+ 1 606
= 2556 10511
spec 15 599 4433
spec 10512 51 10513
= 1 3923
= 3923 1
+ 599 0
s 10517
+ 606 0
s 10519
= 10520 208
add0 599
law 10522
refl 10518
law 10524
subst 10521 10517 599 10523 10525
addS 599 0
law 10527
subst 10516 10518 876 10526 10528
refl 4141
law 10530
subst 10515 4141 876 10529 10531
subst 10510 4141 6542 10514 10532
refl 10480
law 10534
subst 10509 876 6542 10533 10535
subst 10487 10488 10484 10508 10536
subst 10486 10480 10484 10537 10535
= 10481 1635
refl 10479
law 10540
subst 10539 4141 6542 10514 10541
subst 10482 10488 10484 10508 10542
subst 10482 10484 10480 10538 10543
subst 10478 10479 10480 10544 4433
mp 10444 4433 10545
mp 3863 10546 4433
intro 10547
mp 10447 10448 10548
intro 10549
mp 9814 10408 10550
imp 3922 89
imp 3900 10552
imp 10553 89
spec 9732 17 4433
mp 3900 4433 4433
mp 3922 10556 4433
intro 10557
mp 10554 10555 10558
intro 10559
mp 9734 10551 10560
= 1 1377
refl 876
law 10563
subst 10562 876 6542 10533 10564
subst 10516 6542 876 10565 10514
subst 5535 4141 876 10566 4433
mp 9692 10561 10567
intro 10568
intro 10569
intro 10570
intro 10571
intro 10572
gen 10573
gen 10574
gen 10575
gen 10576
gen 10577
intro 10578
gen 10579
gen 10580
mp 3965 9665 10581
intro 10582
imp 2898 5536
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
= 752 4080
imp 10589 89
all 10590
imp 10591 89
+ 4085 127
= 17 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 10592 10598
imp 10599 89
imp 10600 89
imp 4077 10601
imp 10602 89
imp 10603 89
imp 262 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 5302
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
= 752 8655
imp 10618 89
all 10619
imp 10620 89
+ 8660 127
= 17 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
imp 10629 89
imp 8652 10630
imp 10631 89
imp 10632 89
imp 262 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 7420
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
= 127 7257
imp 5363 10647
imp 10646 10648
= 752 8832
imp 10650 89
all 10651
imp 10652 89
+ 8837 127
= 17 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 10653 10659
imp 10660 89
imp 10661 89
imp 8829 10662
imp 10663 89
imp 10664 89
imp 262 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 7246
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 5908 5404
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 7308
imp 10678 10684
all 10685
* 4556 777
= 184 10687
imp 10688 89
all 10689
imp 10690 89
imp 10691 939
all 10692
all 10693
* 2563 599
s 10695
* 10696 5
s 10697
= 752 10698
imp 10699 89
all 10700
imp 10701 89
* 1 10698
+ 10703 127
= 17 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 10702 10709
imp 10710 89
imp 10711 89
imp 10694 10712
imp 10713 89
imp 10714 89
imp 262 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 5839
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 2053 5455
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 3699
imp 10728 10734
all 10735
all 10736
spec 3705 282 4433
mp 2833 10738 4433
spec 10737 142 10739
spec 10686 17 10740
spec 10649 1 10741
imp 3731 5472
imp 10743 89
spec 10615 127 4433
mp 3731 4433 4433
mp 4382 10746 5079
intro 10747
mp 10744 10745 10748
intro 10749
mp 10617 10742 10750
imp 2833 3790
imp 10752 2847
imp 10753 89
imp 10754 89
imp 3771 10755
imp 10756 89
spec 10586 5 4433
mp 3771 4433 4433
mp 10752 4433 5072
mp 2846 10760 5077
intro 10761
mp 10754 10759 10762
intro 10763
mp 10757 10758 10764
intro 10765
mp 10588 10751 10766
intro 10767
intro 10768
intro 10769
intro 10770
gen 10771
gen 10772
gen 10773
gen 10774
intro 10775
gen 10776
gen 10777
mp 3803 10583 10778
intro 10779
* 810 2871
= 184 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 939
all 10786
all 10787
* 606 876
s 10789
* 10790 5
s 10791
= 752 10792
imp 10793 89
all 10794
imp 10795 89
* 1 10792
+ 10797 127
= 17 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10796 10803
imp 10804 89
imp 10805 89
imp 10788 10806
imp 10807 89
imp 10808 89
imp 262 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 3010
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
= 184 2871
imp 10823 89
all 10824
imp 10825 89
imp 10826 939
all 10827
all 10828
s 876
* 10830 5
s 10831
= 752 10832
imp 10833 89
all 10834
imp 10835 89
* 1 10832
+ 10837 127
= 17 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10836 10843
imp 10844 89
imp 10845 89
imp 10829 10846
imp 10847 89
imp 10848 89
imp 262 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 3693
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
+ 1 183
= 5 10863
imp 10862 10864
imp 10822 10865
all 10866
all 10867
imp 3703 10868
all 10869
* 777 0
= 184 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 939
all 10876
all 10877
* 599 0
s 10879
* 10880 5
s 10881
= 752 10882
imp 10883 89
all 10884
imp 10885 89
* 1 10882
+ 10887 127
= 17 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10886 10893
imp 10894 89
imp 10895 89
imp 10878 10896
imp 10897 89
imp 10898 89
imp 262 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 1934
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 1828 1962
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
+ 1 0
= 5 10918
imp 10917 10919
imp 10912 10920
all 10921
all 10922
ind 3703
= 1 6372
add0 1
law 10926
refl 10918
law 10928
subst 10925 10918 1 10927 10929
imp 1828 1934
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 1828 2947
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 1828 3693
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 2351
imp 10940 10946
imp 1828 3166
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 6676 119
imp 10952 10953
all 10954
imp 10917 119
imp 10935 10956
all 10957
all 10958
spec 1972 0 4433
spec 10959 17 10960
spec 10955 5 10961
spec 10947 1 10962
imp 967 2947
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
* 17 0
mul0 17
law 10970
subst 10968 10969 0 10971 4433
mp 10935 10963 10972
mp 10917 10973 4433
subst 2351 1 10918 10930 10974
intro 10975
intro 10976
gen 10977
gen 10978
mp 10923 10924 10979
imp 3231 89
all 10981
imp 10612 2076
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
spec 2085 436 4433
spec 10990 127 10991
+ 5 386
= 17 10993
imp 10588 89
all 10995
imp 5318 2076
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
spec 2085 127 4433
spec 11004 142 11005
+ 17 648
= 127 11007
= 876 0
imp 11009 1496
= 64 1377
imp 11011 89
imp 4157 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11009 89
imp 11018 4055
imp 4049 11019
imp 11020 89
imp 11017 11021
imp 11022 89
imp 11023 89
imp 11010 11024
imp 11025 89
imp 11026 89
imp 4140 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 2553 11032
imp 11033 8602
imp 11034 89
imp 11035 89
all 11036
imp 1138 9669
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 9675 1563
imp 1561 11043
imp 11044 89
imp 11042 11045
imp 11046 89
imp 11047 89
imp 9667 11048
imp 11049 89
imp 11050 89
imp 1548 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 2009 11056
imp 11057 2032
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
spec 2038 648 4433
spec 11062 282 11063
+ 127 650
= 142 11065
= 282 1
+ 13 51
+ 142 876
= 11068 11069
+ 5 282
imp 8695 1907
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 5341
imp 11077 89
imp 11078 89
imp 1905 11079
imp 11080 89
imp 11081 89
imp 8681 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 4547 11087
imp 11088 8717
imp 11089 89
imp 11090 89
imp 5318 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 10641 5763
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 10673 5806
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
= 127 7307
imp 10683 11107
imp 11106 11108
= 752 9034
imp 11110 89
all 11111
imp 11112 89
+ 9039 127
= 17 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11113 11119
imp 11120 89
imp 11121 89
imp 9031 11122
imp 11123 89
imp 11124 89
imp 262 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 5839
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 4823 8985
imp 11139 89
imp 11140 89
imp 262 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 5455
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
= 5 10511
imp 11154 11155
imp 11138 11156
all 11157
spec 11158 17 4433
spec 11109 5 11159
mp 11101 11160 4433
mp 11096 11161 4433
subst 1746 17 11071 11162 6152
+ 17 599
+ 11164 5
+ 11165 51
+ 1 876
= 11166 11167
= 184 4824
imp 11169 89
all 11170
imp 11171 89
imp 11172 939
all 11173
all 11174
s 3479
* 11176 5
s 11177
= 752 11178
imp 11179 89
all 11180
imp 11181 89
* 1 11178
+ 11183 127
= 17 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11182 11189
imp 11190 89
imp 11191 89
imp 11175 11192
imp 11193 89
imp 11194 89
imp 262 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 7420
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 4717 1590
imp 2867 4737
all 11210
all 11211
imp 11212 2887
imp 11213 89
imp 11214 89
imp 262 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 1907
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 5387
imp 11229 89
imp 11230 89
imp 2907 11231
imp 11232 89
imp 11233 89
imp 11209 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 4712 11239
imp 4785 1431
imp 11241 89
imp 11240 11242
imp 11243 89
imp 11244 89
imp 5908 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
= 184 9735
imp 11251 89
all 11252
imp 11253 89
imp 11254 939
all 11255
all 11256
s 2953
* 11258 5
s 11259
= 752 11260
imp 11261 89
all 11262
imp 11263 89
* 1 11260
+ 11265 127
= 17 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 11264 11271
imp 11272 89
imp 11273 89
imp 11257 11274
imp 11275 89
imp 11276 89
imp 262 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 7500
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 8733 9669
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 9675 4617
imp 4610 11296
imp 11297 89
imp 11295 11298
imp 11299 89
imp 11300 89
imp 9667 11301
imp 11302 89
imp 11303 89
imp 4796 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 4547 11309
imp 11310 8755
imp 11311 89
= 142 25
imp 11312 11313
imp 11290 11314
imp 11250 11315
imp 4867 2554
imp 4505 4885
all 11318
all 11319
imp 11320 4588
imp 11321 89
imp 11322 89
imp 262 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 1907
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 5438
imp 11337 89
imp 11338 89
imp 5770 11339
imp 11340 89
imp 11341 89
imp 11317 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 4862 11347
imp 4930 1590
imp 11349 89
imp 11348 11350
imp 11351 89
imp 11352 89
imp 11149 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
= 184 9815
imp 11359 89
all 11360
imp 11361 89
imp 11362 939
all 11363
all 11364
s 4824
* 11366 5
s 11367
= 752 11368
imp 11369 89
all 11370
imp 11371 89
* 1 11368
+ 11373 127
= 17 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11372 11379
imp 11380 89
imp 11381 89
imp 11365 11382
imp 11383 89
imp 11384 89
imp 262 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 5839
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 8895 9939
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 9945 4769
imp 4762 11404
imp 11405 89
imp 11403 11406
imp 11407 89
imp 11408 89
imp 9937 11409
imp 11410 89
imp 11411 89
imp 4941 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 4712 11417
imp 11418 8920
imp 11419 89
= 5 128
imp 11420 11421
imp 11398 11422
imp 11358 11423
all 11424
= 184 4556
imp 11426 89
all 11427
imp 11428 89
imp 11429 939
all 11430
all 11431
* 9735 5
s 11433
= 752 11434
imp 11435 89
all 11436
imp 11437 89
* 1 11434
+ 11439 127
= 17 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11438 11445
imp 11446 89
imp 11447 89
imp 11432 11448
imp 11449 89
imp 11450 89
imp 262 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 10326
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
= 184 9966
imp 11465 89
all 11466
imp 11467 89
imp 11468 939
all 11469
all 11470
s 9735
* 11472 5
s 11473
= 752 11474
imp 11475 89
all 11476
imp 11477 89
* 1 11474
+ 11479 127
= 17 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11478 11485
imp 11486 89
imp 11487 89
imp 11471 11488
imp 11489 89
imp 11490 89
imp 262 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 11499 5931
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 9097 10090
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 10096 4914
imp 4908 11510
imp 11511 89
imp 11509 11512
imp 11513 89
imp 11514 89
imp 10088 11515
imp 11516 89
imp 11517 89
imp 5052 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 4862 11523
imp 11524 9122
imp 11525 89
imp 11526 3045
imp 11504 11527
imp 11464 11528
all 11529
all 11530
= 184 4721
imp 11532 89
all 11533
imp 11534 89
imp 11535 939
all 11536
all 11537
* 9815 5
s 11539
= 752 11540
imp 11541 89
all 11542
imp 11543 89
* 1 11540
+ 11545 127
= 17 11546
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11544 11551
imp 11552 89
imp 11553 89
imp 11538 11554
imp 11555 89
imp 11556 89
imp 262 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11565 2947
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
= 184 10118
imp 11571 89
all 11572
imp 11573 89
imp 11574 939
all 11575
all 11576
s 9815
* 11578 5
s 11579
= 752 11580
imp 11581 89
all 11582
imp 11583 89
* 1 11580
+ 11585 127
= 17 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11584 11591
imp 11592 89
imp 11593 89
imp 11577 11594
imp 11595 89
imp 11596 89
imp 262 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 3010
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 1360 10241
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 10247 1369
imp 1329 11616
imp 11617 89
imp 11615 11618
imp 11619 89
imp 11620 89
imp 10239 11621
imp 11622 89
imp 11623 89
imp 1721 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 1903 11629
imp 11630 3042
imp 11631 89
imp 11632 3045
imp 11610 11633
imp 11570 11634
all 11635
all 11636
all 11637
spec 3052 282 4433
spec 11638 599 11639
spec 11531 5 11640
spec 11425 127 11641
spec 11316 1 11642
mp 11096 11643 4433
mp 11208 11644 4433
mp 11035 11645 4433
refl 127
law 11647
subst 1897 127 8 11646 11648
= 11166 1
+ 1 11071
+ 51 11651
+ 8 650
+ 18 876
= 1 11654
= 11654 1
+ 13 6541
+ 6154 6542
= 11658 1
+ 51 11071
+ 1 11660
+ 5 319
+ 51 8
= 11662 11663
spec 34 1 4433
spec 33 51 11665
spec 11664 11071 11666
+ 5 6541
+ 1 11668
+ 17 6542
+ 5 11670
= 11671 8
+ 17 319
+ 51 25
= 11673 11674
+ 127 8
+ 5 128
= 11676 11677
all 11678
spec 34 5 4433
spec 11679 51 11680
spec 11675 282 11681
refl 11669
law 11683
subst 11672 11668 11660 11682 11684
+ 6154 1
= 11686 31
spec 23 1 4433
spec 22 5 11688
spec 11687 6541 11689
subst 11659 11669 11661 11685 11690
subst 11659 11661 11652 11667 11691
+ 13 650
+ 6154 876
= 11694 11686
= 876 1
+ 282 51
= 1584 7307
spec 15 282 4433
spec 11698 51 11699
= 1 4141
= 4141 1
+ 282 0
s 11703
= 10518 208
add0 282
law 11706
refl 11704
law 11708
subst 11705 11703 282 11707 11709
addS 282 0
law 11711
subst 11702 11704 650 11710 11712
refl 11697
law 11714
subst 11701 11697 650 11713 11715
subst 11696 11697 6541 11700 11716
refl 11693
law 11718
subst 11695 650 6541 11717 11719
= 11654 11167
spec 6366 1 6367
refl 11653
law 11723
subst 11721 8 13 11722 11724
subst 11656 11693 11657 11720 11725
subst 11656 11657 11652 11692 11726
subst 11655 11653 11652 11727 11724
+ 11651 51
+ 5 11164
+ 11730 51
= 11731 1
+ 11071 51
+ 1 11733
+ 11164 51
+ 5 11735
= 11736 8
= 11735 1
+ 5 11697
+ 17 4141
= 11740 25
refl 11739
law 11742
subst 11741 11697 6541 11700 11743
+ 11164 1
+ 17 1584
= 11745 11746
= 174 11676
all 11748
spec 23 5 4433
spec 11749 282 11750
spec 11747 51 11751
subst 11738 11739 11668 11744 11752
subst 11738 11668 11660 11682 11753
refl 11734
law 11755
subst 11737 11733 11660 11754 11756
+ 11730 1
+ 5 11745
= 11758 11759
spec 22 11071 11688
spec 11760 51 11761
subst 11732 11734 11661 11757 11762
subst 11732 11661 11652 11667 11763
= 11166 3469
+ 11071 1
= 11165 1
+ 5 7257
spec 11679 1 11680
spec 32 282 11769
+ 5 1425
+ 599 5
+ 17 11772
= 11773 25
spec 11698 1 11699
refl 11771
law 11776
subst 11774 1425 7257 11775 11777
spec 11747 1 11751
subst 11767 11771 11768 11778 11779
subst 11767 11768 11651 11770 11780
+ 11766 51
refl 11782
law 11783
subst 11765 11766 11651 11781 11784
subst 11650 11729 11652 11764 11785
subst 11650 11652 11653 11728 11786
subst 11168 8 127 11649 11787
subst 11070 11071 17 11163 11788
* 2563 4824
= 184 11790
imp 11791 89
all 11792
imp 11793 89
imp 11794 939
all 11795
all 11796
s 3480
* 11798 5
s 11799
= 752 11800
imp 11801 89
all 11802
imp 11803 89
* 1 11800
+ 11805 127
= 17 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11804 11811
imp 11812 89
imp 11813 89
imp 11797 11814
imp 11815 89
imp 11816 89
imp 262 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 9889
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
* 4010 9735
= 184 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 939
all 11836
all 11837
* 1592 2953
s 11839
* 11840 5
s 11841
= 752 11842
imp 11843 89
all 11844
imp 11845 89
* 1 11842
+ 11847 127
= 17 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11846 11853
imp 11854 89
imp 11855 89
imp 11838 11856
imp 11857 89
imp 11858 89
imp 262 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 10040
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
+ 128 51
= 282 11873
imp 11312 11874
imp 11106 11875
imp 11872 11876
* 4556 9815
= 184 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 939
all 11883
all 11884
s 11790
* 11886 5
s 11887
= 752 11888
imp 11889 89
all 11890
imp 11891 89
* 1 11888
+ 11893 127
= 17 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11892 11899
imp 11900 89
imp 11901 89
imp 11885 11902
imp 11903 89
imp 11904 89
imp 262 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 4867 5985
imp 1496 5985
imp 11429 4885
all 11916
all 11917
imp 11918 11448
imp 11919 89
imp 11920 89
imp 262 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 1907
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 5438
imp 11935 89
imp 11936 89
imp 11915 11937
imp 11938 89
imp 11939 89
imp 11914 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 4862 11945
imp 4930 4719
imp 11947 89
imp 11946 11948
imp 11949 89
imp 11950 89
imp 11913 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11420 9125
imp 11138 11957
imp 11956 11958
all 11959
* 4721 9966
= 184 11961
imp 11962 89
all 11963
imp 11964 89
imp 11965 939
all 11966
all 11967
s 11831
* 11969 5
s 11970
= 752 11971
imp 11972 89
all 11973
imp 11974 89
* 1 11971
+ 11976 127
= 17 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11975 11982
imp 11983 89
imp 11984 89
imp 11968 11985
imp 11986 89
imp 11987 89
imp 262 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11996 10326
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
= 752 9225
imp 12002 89
all 12003
imp 12004 89
+ 9230 127
= 17 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12005 12011
imp 12012 89
imp 12013 89
imp 9222 12014
imp 12015 89
imp 12016 89
imp 262 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 5931
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 11526 3594
imp 12030 12031
imp 12001 12032
all 12033
all 12034
* 4869 3479
= 184 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 939
all 12041
all 12042
* 4556 1377
s 12044
* 12045 5
s 12046
= 752 12047
imp 12048 89
all 12049
imp 12050 89
* 1 12047
+ 12052 127
= 17 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12051 12058
imp 12059 89
imp 12060 89
imp 12043 12061
imp 12062 89
imp 12063 89
imp 262 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 9376 1907
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 6069
imp 12078 89
imp 12079 89
imp 2907 12080
imp 12081 89
imp 12082 89
imp 9362 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 6014 12088
imp 12089 9398
imp 12090 89
imp 12091 89
imp 12072 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 7728 6087
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 9289 3567
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 3573 5025
imp 5019 12108
imp 12109 89
imp 12107 12110
imp 12111 89
imp 12112 89
imp 3565 12113
imp 12114 89
imp 12115 89
imp 9273 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 4973 12121
imp 12122 9314
imp 12123 89
imp 12124 3594
imp 12102 12125
imp 12097 12126
all 12127
all 12128
all 12129
imp 4547 12130
spec 3602 599 4433
spec 12131 282 12132
mp 2553 12133 4433
spec 12035 142 12134
spec 11960 17 12135
spec 11877 1 12136
mp 11830 12137 4433
mp 11101 12138 4433
mp 11035 12139 4433
subst 11067 8758 11065 11789 12140
mp 11066 4433 12141
intro 12142
gen 12143
mp 11037 11064 12144
intro 12145
dne 12146
mp 11008 4433 12147
intro 12148
gen 12149
mp 10996 11006 12150
intro 12151
dne 12152
mp 10994 4433 12153
intro 12154
gen 12155
mp 10982 10992 12156
intro 12157
dne 12158
intro 12159
intro 12160
gen 12161
gen 12162
intro 12163
gen 12164
mp 10870 10980 12165
intro 12166
gen 12167
mp 3706 10780 12168
intro 12169
= 282 208
imp 12171 89
all 12172
spec 425 142 4433
spec 5249 142 5254
mp 5247 12175 5256
mp 1329 4433 4433
intro 12177
intro 12178
mp 2904 4433 12179
intro 12180
dne 12181
mp 1329 12176 12182
mp 8525 12174 12183
+ 18 51
= 127 12185
+ 8645 606
= 184 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 939
all 12192
all 12193
+ 3105 282
s 12195
* 12196 5
s 12197
= 752 12198
imp 12199 89
all 12200
imp 12201 89
* 1 12198
+ 12203 127
= 17 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 12202 12209
imp 12210 89
imp 12211 89
imp 12194 12212
imp 12213 89
imp 12214 89
imp 262 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 12223 5358
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
+ 8822 777
= 184 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 939
all 12236
all 12237
+ 4070 599
s 12239
* 12240 5
s 12241
= 752 12242
imp 12243 89
all 12244
imp 12245 89
* 1 12242
+ 12247 127
= 17 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12246 12253
imp 12254 89
imp 12255 89
imp 12238 12256
imp 12257 89
imp 12258 89
imp 262 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 2076
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
+ 2657 1
spec 2085 12276 4433
spec 12275 282 12277
+ 2654 51
= 142 12279
= 3488 0
imp 12281 1496
= 64 10781
imp 12283 89
imp 8733 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12281 89
imp 12290 4617
imp 4610 12291
imp 12292 89
imp 12289 12293
imp 12294 89
imp 12295 89
imp 12282 12296
imp 12297 89
imp 12298 89
imp 4796 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 4547 12304
imp 12305 8755
imp 12306 89
imp 12307 89
all 12308
= 10781 0
imp 12310 1496
= 64 3480
imp 12312 89
imp 1138 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12310 89
imp 12319 1563
imp 1561 12320
imp 12321 89
imp 12318 12322
imp 12323 89
imp 12324 89
imp 12311 12325
imp 12326 89
imp 12327 89
imp 1548 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 2009 12333
imp 12334 2032
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
* 599 650
spec 2038 12340 4433
spec 12339 599 12341
+ 142 127
+ 12343 51
= 282 12344
+ 282 142
+ 12346 51
= 13 12347
imp 10673 7500
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12267 7246
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
+ 9024 810
= 184 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 939
all 12364
all 12365
s 12187
* 12367 5
s 12368
= 752 12369
imp 12370 89
all 12371
imp 12372 89
* 1 12369
+ 12374 127
= 17 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12373 12380
imp 12381 89
imp 12382 89
imp 12366 12383
imp 12384 89
imp 12385 89
imp 262 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 10191
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 11133 5455
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 2351
imp 12399 12405
+ 9215 1330
= 184 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 939
all 12412
all 12413
s 12231
* 12415 5
s 12416
= 752 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 127
= 17 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
imp 12430 89
imp 12414 12431
imp 12432 89
imp 12433 89
imp 262 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 5931
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12025 5973
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 119
imp 12447 12453
all 12454
= 752 777
imp 12456 89
all 12457
imp 12458 89
+ 9401 777
= 184 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 939
all 12465
all 12466
+ 9024 599
s 12468
* 12469 5
s 12470
= 752 12471
imp 12472 89
all 12473
imp 12474 89
* 1 12471
+ 12476 127
= 17 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12475 12482
imp 12483 89
imp 12484 89
imp 12467 12485
imp 12486 89
imp 12487 89
imp 262 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 6087
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
= 752 9411
imp 12502 89
all 12503
imp 12504 89
+ 9416 127
= 17 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
imp 12505 12511
imp 12512 89
imp 12513 89
imp 9408 12514
imp 12515 89
imp 12516 89
imp 262 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 6129
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 119
imp 12501 12531
all 12532
all 12533
imp 5871 12534
* 4980 810
+ 12536 777
= 184 12537
imp 12538 89
all 12539
imp 12540 89
imp 12541 939
all 12542
all 12543
* 4721 606
+ 12545 599
s 12546
* 12547 5
s 12548
= 752 12549
imp 12550 89
all 12551
imp 12552 89
* 1 12549
+ 12554 127
= 17 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12553 12560
imp 12561 89
imp 12562 89
imp 12544 12563
imp 12564 89
imp 12565 89
imp 262 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
= 59 4556
imp 12575 89
all 12576
imp 12577 89
= 1 4010
imp 1745 12579
imp 12578 12580
all 12581
imp 12582 89
imp 6060 12583
imp 12584 89
+ 4556 1
= 12586 51
imp 12587 89
all 12588
imp 12589 89
imp 12590 1431
v n19
* 5 12592
s 12593
+ 12594 1
= 12595 288
imp 12596 89
all 12597
imp 12598 89
+ 293 12593
= 142 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12599 12605
imp 12606 89
imp 281 12607
imp 1373 12608
all 12609
all 12610
imp 12611 1393
imp 12612 89
imp 12613 89
imp 262 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12622 1907
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
= 247 4556
imp 12628 89
all 12629
imp 12630 89
* 4556 1
= 12632 5
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 1913 12637
imp 12631 12638
imp 12639 89
imp 12627 12640
imp 12641 89
imp 12642 89
imp 1905 12643
imp 12644 89
imp 12645 89
imp 12591 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12585 12651
imp 12585 89
imp 12653 1314
imp 12654 89
imp 12652 12655
imp 12656 89
imp 12657 89
imp 12574 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
= 184 12536
imp 12664 89
all 12665
imp 12666 89
imp 12667 939
all 12668
all 12669
s 12545
* 12671 5
s 12672
= 752 12673
imp 12674 89
all 12675
imp 12676 89
* 1 12673
+ 12678 127
= 17 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 12677 12684
imp 12685 89
imp 12686 89
imp 12670 12687
imp 12688 89
imp 12689 89
imp 262 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12590 1314
imp 1261 12608
all 12700
all 12701
imp 12702 1448
imp 12703 89
imp 12704 89
imp 262 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 1907
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 12640
imp 12719 89
imp 12720 89
imp 1940 12721
imp 12722 89
imp 12723 89
imp 12699 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12585 12729
imp 12653 1496
imp 12731 89
imp 12730 12732
imp 12733 89
imp 12734 89
imp 12698 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12740 119
imp 12663 12741
all 12742
all 12743
imp 5990 12744
all 12745
spec 3238 606 4433
spec 12746 599 12747
spec 12535 17 12748
refl 606
law 12750
subst 4541 606 183 4433 12751
spec 107 183 4433
subst 6325 183 606 12752 12753
mp 12459 12749 12754
spec 12455 5 12755
spec 12406 142 12756
mp 12358 12757 4433
mp 12353 12758 4433
subst 2003 5 142 12759 5212
= 1425 12347
+ 127 51
imp 9666 1590
imp 5741 9669
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 11298
imp 12769 89
imp 12770 89
imp 12763 12771
imp 12772 89
imp 12773 89
imp 5727 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12310 1314
imp 5379 12313
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12319 4769
imp 4762 12786
imp 12787 89
imp 12785 12788
imp 12789 89
imp 12790 89
imp 12780 12791
imp 12792 89
imp 12793 89
imp 5365 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 11417 3470
imp 12799 12800
= 3480 0
imp 12802 1314
= 64 11839
imp 12804 89
imp 5430 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12802 89
imp 12811 4914
imp 4908 12812
imp 12813 89
imp 12810 12814
imp 12815 89
imp 12816 89
imp 12803 12817
imp 12818 89
imp 12819 89
imp 5416 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 11523 3470
imp 12825 12826
all 12827
* 1592 127
= 12829 0
imp 12830 1314
* 2563 142
= 64 12832
imp 12833 89
imp 5951 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12830 89
imp 12840 5025
imp 5019 12841
imp 12842 89
imp 12839 12843
imp 12844 89
imp 12845 89
imp 12831 12846
imp 12847 89
imp 12848 89
imp 5937 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 9289 1701
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 9258
imp 12860 89
imp 12861 89
imp 1722 12862
imp 12863 89
imp 12864 89
imp 9273 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 3470
imp 12854 12871
all 12872
all 12873
imp 207 12874
imp 4610 12875
spec 3477 606 4433
spec 12876 876 12877
mp 4049 4433 4433
intro 12879
intro 12880
mp 4546 4433 12881
intro 12882
dne 12883
mp 4049 12878 12884
= 0 876
= 319 1377
imp 12887 89
all 12888
imp 12889 89
imp 332 5183
spec 204 0 4433
spec 12891 876 12892
spec 323 599 4433
mp 12890 12893 12894
subst 10562 876 0 4433 10564
mp 12886 12895 12896
intro 12897
mp 11018 12885 12898
spec 12828 1 12899
spec 12801 127 12900
mp 12305 4433 4433
intro 12902
intro 12903
mp 12306 4433 12904
intro 12905
dne 12906
mp 4547 12907 4433
mp 12304 12901 12908
imp 4547 12779
imp 12910 5760
mp 12910 4433 4433
intro 12912
intro 12913
mp 12911 4433 12914
intro 12915
dne 12916
mp 4547 12917 4433
mp 12779 12909 12918
subst 3608 1 12762 12919 6730
+ 142 51
+ 282 12921
= 12922 1
+ 127 142
+ 51 12924
= 1 12347
= 12347 1
+ 12924 51
+ 142 282
+ 12929 51
= 12930 1
+ 51 142
+ 127 12932
+ 142 319
+ 51 143
= 12934 12935
+ 282 8
= 12937 11771
all 12938
spec 34 127 4433
spec 12939 51 12940
spec 12936 142 12941
+ 127 12921
+ 142 11697
= 12944 143
= 1425 7257
spec 15 142 4433
spec 12946 51 12947
refl 12943
law 12949
subst 12945 12921 12932 12948 12950
+ 12929 1
+ 142 1425
= 12952 12953
+ 562 1
= 12955 12937
all 12956
spec 23 127 4433
spec 12957 142 12958
spec 12954 51 12959
subst 12931 12943 12933 12951 12960
subst 12931 12933 12925 12942 12961
= 12347 3469
spec 12946 127 12947
refl 12344
law 12965
subst 12963 12343 12924 12964 12966
subst 12927 12928 12925 12962 12967
subst 12926 12344 12925 12968 12966
+ 51 127
+ 142 12970
+ 282 12932
= 12972 1
+ 51 12343
+ 51 12346
= 12975 319
refl 12974
law 12977
subst 12976 12343 12924 12964 12978
+ 282 319
+ 51 1425
= 12980 12981
+ 599 8
+ 5 1584
= 12983 12984
all 12985
spec 34 142 4433
spec 12986 51 12987
spec 12982 127 12988
subst 12973 12974 12925 12979 12989
= 12922 1425
= 143 3791
spec 15 127 4433
spec 12992 51 12993
+ 142 12762
refl 12995
law 12996
subst 12991 12762 12970 12994 12997
subst 12923 12971 12925 12990 12998
subst 12923 12925 12344 12969 12999
subst 12761 12762 1 12920 13000
subst 12348 142 5 12760 13001
+ 3114 127
s 13003
= 13004 0
imp 13005 1496
+ 3615 142
s 13007
= 64 13008
imp 13009 89
imp 8733 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13005 89
imp 13016 4617
imp 4610 13017
imp 13018 89
imp 13015 13019
imp 13020 89
imp 13021 89
imp 13006 13022
imp 13023 89
imp 13024 89
imp 4796 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 4547 13030
imp 13031 8755
imp 13032 89
= 184 12415
imp 13034 89
all 13035
imp 13036 89
imp 13037 939
all 13038
all 13039
s 12240
* 13041 5
s 13042
= 752 13043
imp 13044 89
all 13045
imp 13046 89
* 1 13043
+ 13048 127
= 17 13049
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 13047 13054
imp 13055 89
imp 13056 89
imp 13040 13057
imp 13058 89
imp 13059 89
imp 262 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 10040
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
s 12359
= 184 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 939
all 13079
all 13080
s 12367
* 13082 5
s 13083
= 752 13084
imp 13085 89
all 13086
imp 13087 89
* 1 13084
+ 13089 127
= 17 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13088 13095
imp 13096 89
imp 13097 89
imp 13081 13098
imp 13099 89
imp 13100 89
imp 262 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 11951
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
= 13008 0
imp 13115 1496
= 64 12196
imp 13117 89
imp 8895 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13115 89
imp 13124 4769
imp 4762 13125
imp 13126 89
imp 13123 13127
imp 13128 89
imp 13129 89
imp 13116 13130
imp 13131 89
imp 13132 89
imp 4941 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 4712 13138
imp 13139 8920
imp 13140 89
= 599 25
imp 13141 13142
imp 13114 13143
imp 12399 13144
imp 4978 2554
imp 4505 4996
all 13147
all 13148
imp 13149 4588
imp 13150 89
imp 13151 89
imp 262 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 1907
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 5916
imp 13166 89
imp 13167 89
imp 5770 13168
imp 13169 89
imp 13170 89
imp 13146 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 4973 13176
imp 5041 1590
imp 13178 89
imp 13177 13179
imp 13180 89
imp 13181 89
imp 12442 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
s 12407
= 184 13188
imp 13189 89
all 13190
imp 13191 89
imp 13192 939
all 13193
all 13194
s 12415
* 13196 5
s 13197
= 752 13198
imp 13199 89
all 13200
imp 13201 89
* 1 13198
+ 13203 127
= 17 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 13202 13209
imp 13210 89
imp 13211 89
imp 13195 13212
imp 13213 89
imp 13214 89
imp 262 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 5931
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
= 12196 0
imp 13229 1496
= 64 12240
imp 13231 89
imp 9097 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13229 89
imp 13238 4914
imp 4908 13239
imp 13240 89
imp 13237 13241
imp 13242 89
imp 13243 89
imp 13230 13244
imp 13245 89
imp 13246 89
imp 5052 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 4862 13252
imp 13253 9122
imp 13254 89
imp 13255 11421
imp 13228 13256
imp 13187 13257
all 13258
+ 9401 1592
= 184 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 939
all 13265
all 13266
* 13074 5
s 13268
= 752 13269
imp 13270 89
all 13271
imp 13272 89
* 1 13269
+ 13274 127
= 17 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13273 13280
imp 13281 89
imp 13282 89
imp 13267 13283
imp 13284 89
imp 13285 89
imp 262 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 12092
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
s 13260
= 184 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 939
all 13305
all 13306
s 13074
* 13308 5
s 13309
= 752 13310
imp 13311 89
all 13312
imp 13313 89
* 1 13310
+ 13315 127
= 17 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 13314 13321
imp 13322 89
imp 13323 89
imp 13307 13324
imp 13325 89
imp 13326 89
imp 262 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 6087
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
= 12240 0
imp 13341 1496
= 64 12367
imp 13343 89
imp 9289 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13341 89
imp 13350 5025
imp 5019 13351
imp 13352 89
imp 13349 13353
imp 13354 89
imp 13355 89
imp 13342 13356
imp 13357 89
imp 13358 89
imp 9273 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 4973 13364
imp 13365 9314
imp 13366 89
imp 13367 3045
imp 13340 13368
imp 13299 13369
all 13370
all 13371
* 4980 4869
+ 13373 2563
= 184 13374
imp 13375 89
all 13376
imp 13377 89
imp 13378 939
all 13379
all 13380
* 13188 5
s 13382
= 752 13383
imp 13384 89
all 13385
imp 13386 89
* 1 13383
+ 13388 127
= 17 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 13387 13394
imp 13395 89
imp 13396 89
imp 13381 13397
imp 13398 89
imp 13399 89
imp 262 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 2947
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
s 13374
= 184 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 939
all 13419
all 13420
s 13188
* 13422 5
s 13423
= 752 13424
imp 13425 89
all 13426
imp 13427 89
* 1 13424
+ 13429 127
= 17 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13428 13435
imp 13436 89
imp 13437 89
imp 13421 13438
imp 13439 89
imp 13440 89
imp 262 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 3010
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
= 12367 0
imp 13455 1496
= 64 12415
imp 13457 89
imp 1360 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 13455 89
imp 13464 1369
imp 1329 13465
imp 13466 89
imp 13463 13467
imp 13468 89
imp 13469 89
imp 13456 13470
imp 13471 89
imp 13472 89
imp 1721 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 1903 13478
imp 13479 3042
imp 13480 89
imp 13481 3045
imp 13454 13482
imp 13413 13483
all 13484
all 13485
all 13486
+ 3623 17
spec 3052 13488 4433
spec 13487 606 13489
spec 13372 5 13490
spec 13259 282 13491
spec 13145 1 13492
mp 12358 13493 4433
imp 967 11951
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
s 13488
= 1 13004
* 1 606
+ 13502 127
s 13503
* 1 1377
= 13504 13505
* 386 606
+ 13507 127
s 13508
= 13509 1
* 17 599
+ 13511 599
+ 17 13512
+ 51 13513
* 183 876
* 386 1377
= 1 13516
= 13516 1
* 4481 6542
* 12970 10489
= 13520 1
+ 17 13511
+ 6542 13522
* 127 606
+ 127 13524
+ 10489 13525
= 13526 1
+ 599 13522
+ 51 13528
+ 606 13525
+ 51 13530
= 13531 319
= 13530 1
+ 599 13511
+ 17 13534
+ 606 13524
+ 127 13536
= 13537 128
spec 10512 13511 10513
refl 13535
law 13540
subst 13538 13534 13512 13539 13541
+ 606 128
+ 127 2556
= 13543 13544
+ 777 8
+ 5 4004
= 13546 13547
all 13548
spec 34 599 4433
spec 13549 17 13550
spec 13545 13511 13551
subst 13533 13535 13513 13542 13552
refl 13529
law 13554
subst 13532 13528 13513 13553 13555
+ 10489 1
+ 51 2556
= 13557 13558
+ 4387 1
= 13560 11663
all 13561
spec 23 51 4433
spec 13562 599 13563
spec 13559 13522 13564
subst 13527 13529 13514 13556 13565
* 51 6542
* 17 6542
+ 13567 13568
* 51 10489
* 127 10489
+ 13570 13571
= 13572 1
+ 6542 13568
+ 10489 13571
= 13575 13557
= 13571 1
+ 8293 13511
+ 8295 13524
+ 1 13524
= 13579 13580
refl 13578
law 13582
subst 13581 8293 17 8304 13583
spec 8311 599 8317
subst 13577 13578 13522 13584 13585
refl 13574
law 13587
subst 13576 13568 13522 13586 13588
+ 1 13571
= 13572 13590
= 13570 1
* 51 51
* 51 599
+ 13593 13594
* 51 606
+ 13593 13596
= 13597 1
+ 51 13594
+ 51 13596
= 13600 319
spec 56 599 4433
refl 13599
law 13603
subst 13601 13594 599 13602 13604
+ 1 13596
= 13597 13606
spec 56 51 4433
refl 13595
law 13609
subst 13607 13593 51 13608 13610
subst 13598 13599 6542 13605 13611
* 51 319
+ 13593 55
= 13613 13614
* 51 8
+ 248 55
= 13616 13617
all 13618
spec 74 51 4433
spec 13619 51 13620
spec 13615 599 13621
subst 13592 13595 6542 13612 13622
refl 13569
law 13624
subst 13591 13567 6542 13623 13625
subst 13573 13574 13523 13589 13626
* 12970 1
+ 55 341
= 13628 13629
spec 6609 17 6610
spec 13630 6542 13631
subst 13521 13569 13523 13627 13632
subst 13521 13523 13514 13566 13633
* 4481 876
* 12970 1377
= 13636 13628
refl 13635
law 13638
subst 13637 876 6542 10533 13639
= 13516 13505
= 386 1
spec 8290 51 8291
= 1 12762
= 12762 1
+ 127 0
s 13646
= 13647 208
add0 17
law 13649
refl 6375
law 13651
subst 13648 6374 17 13650 13652
addS 17 0
law 13654
subst 13645 6375 183 13653 13655
refl 6369
law 13657
subst 13644 6369 183 13656 13658
subst 13642 6369 4481 13643 13659
refl 13515
law 13661
subst 13641 183 4481 13660 13662
subst 13518 13635 13519 13640 13663
subst 13518 13519 13514 13634 13664
subst 13517 13515 13514 13665 13662
+ 13513 51
+ 13524 606
+ 127 13668
+ 13669 51
= 13670 1
+ 51 13512
+ 17 13672
+ 127 319
+ 51 128
= 13674 13675
+ 142 8
+ 5 143
= 13677 13678
all 13679
spec 34 17 4433
spec 13680 51 13681
spec 13676 13512 13682
+ 13512 51
+ 17 13684
+ 13668 51
+ 127 13686
= 13687 128
= 13686 1
+ 13511 6542
+ 13524 319
+ 13524 1
+ 51 13692
= 13691 13693
* 142 777
+ 13695 8
+ 13695 1
+ 5 13697
= 13696 13698
all 13699
spec 34 13511 4433
spec 13700 51 13701
spec 13694 599 13702
+ 13511 4141
+ 13524 3923
= 13705 13692
refl 13704
law 13707
subst 13706 4141 6542 10514 13708
+ 13668 1
+ 13524 2556
= 13710 13711
+ 13695 5
+ 13713 1
= 13714 13696
all 13715
spec 23 13511 4433
spec 13716 599 13717
spec 13712 51 13718
subst 13689 13704 13690 13709 13719
subst 13689 13690 13672 13703 13720
refl 13685
law 13722
subst 13688 13684 13672 13721 13723
+ 13669 1
+ 127 13710
= 13725 13726
+ 6266 1
= 13728 13677
all 13729
spec 23 17 4433
spec 13730 13512 13731
spec 13727 51 13732
subst 13671 13685 13673 13724 13733
subst 13671 13673 13514 13683 13734
s 13513
= 1 13670
+ 13513 0
s 13738
+ 13669 0
s 13740
= 13741 208
add0 13513
law 13743
refl 13739
law 13745
subst 13742 13738 13513 13744 13746
addS 13513 0
law 13748
subst 13671 13739 13736 13747 13749
refl 13667
law 13751
subst 13737 13667 13736 13750 13752
= 13509 208
+ 600 17
= 13508 1
+ 13512 17
+ 13668 127
= 13758 1
+ 13511 11164
+ 13524 128
+ 127 13692
= 13761 13762
spec 13700 17 13701
spec 13763 599 13764
+ 599 17
+ 13511 13766
+ 606 127
+ 13524 13768
= 13769 13692
spec 10512 17 10513
refl 13767
law 13772
subst 13770 13766 11164 13771 13773
spec 13712 17 13718
subst 13759 13767 13760 13774 13775
subst 13759 13760 13513 13765 13776
= 13508 3397
= 13507 1
* 4481 599
* 12970 606
= 13781 1
+ 13594 13511
+ 13596 13524
= 13784 13580
refl 13783
law 13786
subst 13785 13594 599 13602 13787
spec 13630 599 13631
subst 13782 13783 13534 13788 13789
subst 13782 13534 13512 13539 13790
= 13507 13502
refl 600
law 13793
subst 13792 183 4481 13660 13794
subst 13779 13780 13512 13791 13795
refl 13755
law 13797
subst 13778 600 13512 13796 13798
subst 13756 13757 13513 13777 13799
s 13755
refl 13801
law 13802
subst 13754 13755 13513 13800 13803
subst 13510 13736 13667 13753 13804
subst 13510 13667 13514 13735 13805
subst 13510 13514 13515 13666 13806
subst 13506 183 606 12752 13807
refl 13500
law 13809
subst 13501 13500 10789 13808 13810
subst 13499 10789 13500 13811 4433
mp 13073 13494 13812
subst 5403 10789 13500 13811 4433
mp 13033 13813 13814
subst 5209 8 12344 13002 13815
mp 12345 4433 13816
intro 13817
gen 13818
mp 12309 12342 13819
intro 13820
dne 13821
mp 12280 4433 13822
intro 13823
gen 13824
mp 12230 12278 13825
intro 13826
dne 13827
mp 12186 4433 13828
intro 13829
gen 13830
mp 12173 12184 13831
intro 13832
dne 13833
intro 13834
intro 13835
intro 13836
gen 13837
gen 13838
gen 13839
intro 13840
gen 13841
gen 13842
mp 3603 12170 13843
intro 13844
imp 3413 1108
all 13846
all 13847
= 3707 3418
imp 13849 89
all 13850
imp 13851 89
+ 3423 599
= 17 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13852 13858
imp 13859 89
imp 13860 89
imp 13848 13861
imp 13862 89
imp 13863 89
imp 262 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 3413 1196
all 13873
all 13874
= 3813 3418
imp 13876 89
all 13877
imp 13878 89
+ 3423 606
= 17 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13879 13885
imp 13886 89
imp 13887 89
imp 13875 13888
imp 13889 89
imp 13890 89
imp 262 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 1622 2737
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 2706 1679
imp 1633 13905
imp 13906 89
imp 13904 13907
imp 13908 89
imp 13909 89
imp 2735 13910
imp 13911 89
imp 13912 89
imp 1589 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
= 17 3469
imp 2089 13919
imp 13918 13920
imp 13899 13921
imp 3413 1346
all 13923
all 13924
= 4509 3418
imp 13926 89
all 13927
imp 13928 89
+ 3423 777
= 17 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 13929 13935
imp 13936 89
imp 13937 89
imp 13925 13938
imp 13939 89
imp 13940 89
imp 262 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
= 2698 0
imp 13950 1314
= 64 3623
imp 13952 89
imp 2632 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13950 89
imp 13959 2642
imp 2542 13960
imp 13961 89
imp 13958 13962
imp 13963 89
imp 13964 89
imp 13951 13965
imp 13966 89
imp 13967 89
imp 2618 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 3396 3470
imp 13973 13974
imp 13949 13975
all 13976
imp 3413 1608
all 13978
all 13979
= 3330 3418
imp 13981 89
all 13982
imp 13983 89
+ 3423 282
= 17 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13984 13990
imp 13991 89
imp 13992 89
imp 13980 13993
imp 13994 89
imp 13995 89
imp 262 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
* 127 599
= 14005 0
imp 14006 1314
* 142 606
= 64 14008
imp 14009 89
imp 4120 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14006 89
imp 14016 4055
imp 4049 14017
imp 14018 89
imp 14015 14019
imp 14020 89
imp 14021 89
imp 14007 14022
imp 14023 89
imp 14024 89
imp 4106 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 4157 4601
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 4611 4055
imp 4049 14036
imp 14037 89
imp 14035 14038
imp 14039 89
imp 14040 89
imp 5853 14041
imp 14042 89
imp 14043 89
imp 4140 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 3470
imp 14030 14050
imp 14004 14051
all 14052
all 14053
imp 2621 3343
imp 14055 89
imp 14056 89
imp 262 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
= 13524 0
imp 14066 1314
= 64 13695
imp 14068 89
imp 5333 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14066 89
imp 14075 4617
imp 4610 14076
imp 14077 89
imp 14074 14078
imp 14079 89
imp 14080 89
imp 14067 14081
imp 14082 89
imp 14083 89
imp 5319 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 4719 1496
imp 8733 4753
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 4763 4617
imp 4610 14096
imp 14097 89
imp 14095 14098
imp 14099 89
imp 14100 89
imp 14090 14101
imp 14102 89
imp 14103 89
imp 4796 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 3398
imp 14089 14110
imp 14065 14111
all 14112
all 14113
all 14114
imp 1468 14115
imp 1329 14116
imp 4109 3343
imp 14118 89
imp 14119 89
imp 262 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 5379 3359
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 3365 4769
imp 4762 14134
imp 14135 89
imp 14133 14136
imp 14137 89
imp 14138 89
imp 3356 14139
imp 14140 89
imp 14141 89
imp 5365 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
imp 8895 2759
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 8865
imp 14153 89
imp 14154 89
imp 3380 14155
imp 14156 89
imp 14157 89
imp 4941 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14163 3398
imp 14147 14164
imp 14128 14165
all 14166
all 14167
all 14168
imp 1913 14169
imp 1633 14170
all 14171
spec 3408 127 4433
spec 14172 17 14173
spec 14117 51 14174
mp 1508 14175 4433
mp 1315 14176 4433
spec 14054 127 14177
spec 13977 5 14178
spec 13922 1 14179
spec 3443 127 4433
mp 13872 14180 14181
mp 3468 14182 4433
mp 1738 14183 4433
intro 14184
intro 14185
gen 14186
gen 14187
intro 14188
intro 14189
gen 14190
gen 14191
mp 3478 13845 14192
intro 14193
imp 3413 1033
all 14195
all 14196
imp 14197 3432
imp 14198 89
imp 14199 89
imp 262 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
spec 56 1 4433
* 127 142
s 14210
+ 14211 1
= 14212 3418
imp 14213 89
all 14214
imp 14215 89
+ 3423 14210
= 17 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14216 14222
imp 14223 89
imp 14224 89
imp 14197 14225
imp 14226 89
imp 14227 89
imp 262 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 1060 14236
spec 917 1 4433
spec 916 0 14238
spec 14237 51 14239
spec 317 1 4433
mp 317 14240 14241
subst 14208 55 1 14209 14242
gen 14243
mp 3444 14194 14244
intro 14245
+ 5 142
= 17 14247
= 3357 0
imp 14249 1431
* 282 606
= 64 14251
imp 14252 89
imp 6699 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14249 89
imp 14259 4055
imp 4049 14260
imp 14261 89
imp 14258 14262
imp 14263 89
imp 14264 89
imp 14250 14265
imp 14266 89
imp 14267 89
imp 6685 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
= 14251 0
imp 14274 1496
* 599 777
= 64 14276
imp 14277 89
imp 8733 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14274 89
imp 14284 4617
imp 4610 14285
imp 14286 89
imp 14283 14287
imp 14288 89
imp 14289 89
imp 14275 14290
imp 14291 89
imp 14292 89
imp 4796 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
+ 17 282
= 1 14299
imp 14298 14300
= 14247 0
imp 2560 14302
imp 3355 14302
+ 606 1330
= 184 14305
imp 14306 89
all 14307
imp 14308 89
imp 14309 2579
all 14310
all 14311
+ 282 777
s 14313
* 14314 5
s 14315
= 752 14316
imp 14317 89
all 14318
imp 14319 89
* 1 14316
+ 14321 127
= 17 14322
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 14320 14327
imp 14328 89
imp 14329 89
imp 14312 14330
imp 14331 89
imp 14332 89
imp 262 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 3359
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 3368
imp 14347 89
imp 14348 89
imp 14304 14349
imp 14350 89
imp 14351 89
imp 14303 14352
imp 14353 89
= 14299 0
imp 4008 14355
imp 14249 14355
+ 777 1592
= 184 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 4026
all 14363
all 14364
+ 599 810
s 14366
* 14367 5
s 14368
= 752 14369
imp 14370 89
all 14371
imp 14372 89
* 1 14369
+ 14374 127
= 17 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 14373 14380
imp 14381 89
imp 14382 89
imp 14365 14383
imp 14384 89
imp 14385 89
imp 262 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 14253
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 14262
imp 14400 89
imp 14401 89
imp 14357 14402
imp 14403 89
imp 14404 89
imp 14356 14405
imp 14406 89
= 14276 0
imp 14408 1496
* 606 810
= 64 14410
imp 14411 89
imp 8895 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14408 89
imp 14418 4769
imp 4762 14419
imp 14420 89
imp 14417 14421
imp 14422 89
imp 14423 89
imp 14409 14424
imp 14425 89
imp 14426 89
imp 4941 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
+ 127 599
= 1 14433
imp 14432 14434
all 14435
imp 14407 14436
= 14410 0
imp 14438 1496
* 777 1330
= 64 14440
imp 14441 89
imp 9097 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14438 89
imp 14448 4914
imp 4908 14449
imp 14450 89
imp 14447 14451
imp 14452 89
imp 14453 89
imp 14439 14454
imp 14455 89
imp 14456 89
imp 5052 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 14462 2003
all 14463
imp 14295 14464
all 14465
imp 8895 1499
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 1315 4769
imp 4762 14472
imp 14473 89
imp 14471 14474
imp 14475 89
imp 14476 89
imp 1498 14477
imp 14478 89
imp 14479 89
imp 4941 14480
imp 14481 89
imp 9289 1669
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 5028
imp 14488 89
imp 14489 89
imp 1653 14490
imp 14491 89
imp 14492 89
imp 9273 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 2003
all 14499
imp 14482 14500
all 14501
all 14502
spec 2095 599 4433
spec 14503 884 14504
spec 14466 14247 14505
spec 14437 1 14506
imp 1611 4368
imp 14508 89
imp 14509 89
imp 262 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 4554 1314
= 1460 606
imp 14520 89
imp 4120 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
= 4050 17
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 4611 14531
imp 4049 14532
imp 14533 89
imp 14526 14534
imp 14535 89
imp 14536 89
imp 14519 14537
imp 14538 89
imp 14539 89
imp 4106 14540
imp 14541 89
= 6165 0
imp 14543 14355
= 1460 845
imp 14545 89
imp 14394 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14543 89
imp 14552 14531
imp 4049 14553
imp 14554 89
imp 14551 14555
imp 14556 89
imp 14557 89
imp 14544 14558
imp 14559 89
imp 14560 89
imp 14356 14561
imp 14562 89
imp 3531 14563
imp 14542 14564
imp 4611 14565
imp 4049 14566
= 1139 777
imp 14568 89
imp 8695 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
= 4612 127
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 4763 14579
imp 4610 14580
imp 14581 89
imp 14574 14582
imp 14583 89
imp 14584 89
imp 4720 14585
imp 14586 89
imp 14587 89
imp 8681 14588
imp 14589 89
imp 770 4026
all 14591
all 14592
imp 14593 864
imp 14594 89
imp 14595 89
imp 262 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 4552 3259
= 13502 0
imp 14606 3259
imp 3268 4572
all 14608
all 14609
imp 14610 3289
imp 14611 89
imp 14612 89
imp 262 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
= 1139 1093
imp 14622 89
imp 14621 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 14606 89
imp 14629 14579
imp 4610 14630
imp 14631 89
imp 14628 14632
imp 14633 89
imp 14634 89
imp 14607 14635
imp 14636 89
imp 14637 89
imp 14605 14638
imp 14639 89
imp 14604 14640
imp 14590 14641
imp 4763 14642
imp 4610 14643
all 14644
imp 5985 1590
= 1139 810
imp 14647 89
imp 11223 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
= 4764 127
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 9004 14658
imp 4762 14659
imp 14660 89
imp 14653 14661
imp 14662 89
imp 14663 89
imp 14646 14664
imp 14665 89
imp 14666 89
imp 11209 14667
imp 14668 89
imp 770 4572
all 14670
all 14671
imp 14672 864
imp 14673 89
imp 14674 89
imp 262 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
= 6266 0
imp 4717 14684
* 1 777
= 14686 0
imp 14687 14684
+ 1330 606
= 184 14689
imp 14690 89
all 14691
imp 14692 89
imp 14693 4737
all 14694
all 14695
+ 777 282
s 14697
* 14698 5
s 14699
= 752 14700
imp 14701 89
all 14702
imp 14703 89
* 1 14700
+ 14705 127
= 17 14706
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 14704 14711
imp 14712 89
imp 14713 89
imp 14696 14714
imp 14715 89
imp 14716 89
imp 262 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
= 1139 1181
imp 14726 89
imp 14725 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14687 89
imp 14733 14658
imp 4762 14734
imp 14735 89
imp 14732 14736
imp 14737 89
imp 14738 89
imp 14688 14739
imp 14740 89
imp 14741 89
imp 14685 14742
imp 14743 89
imp 14683 14744
imp 14669 14745
imp 9004 14746
imp 4762 14747
all 14748
all 14749
imp 9172 1431
= 1139 1330
imp 14752 89
imp 4899 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
= 4909 127
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 9195 14763
imp 4908 14764
imp 14765 89
imp 14758 14766
imp 14767 89
imp 14768 89
imp 14751 14769
imp 14770 89
imp 14771 89
imp 4868 14772
imp 14773 89
imp 770 4737
all 14775
all 14776
imp 14777 864
imp 14778 89
imp 14779 89
imp 262 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 4867 3259
* 1 810
= 14790 0
imp 14791 3259
imp 3268 4885
all 14793
all 14794
imp 14795 3289
imp 14796 89
imp 14797 89
imp 262 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
= 1139 1331
imp 14807 89
imp 14806 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14791 89
imp 14814 14763
imp 4908 14815
imp 14816 89
imp 14813 14817
imp 14818 89
imp 14819 89
imp 14792 14820
imp 14821 89
imp 14822 89
imp 14789 14823
imp 14824 89
imp 14788 14825
imp 14774 14826
imp 9195 14827
imp 4908 14828
all 14829
all 14830
all 14831
imp 5010 1624
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
= 5020 127
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 1634 14842
imp 5019 14843
imp 14844 89
imp 14837 14845
imp 14846 89
imp 14847 89
imp 1591 14848
imp 14849 89
imp 14850 89
imp 4979 14851
imp 14852 89
imp 770 4885
all 14854
all 14855
imp 14856 864
imp 14857 89
imp 14858 89
imp 262 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 4978 3259
imp 3268 4996
all 14869
all 14870
imp 14871 3289
imp 14872 89
imp 14873 89
imp 262 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 14882 3302
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 3308 14842
imp 5019 14888
imp 14889 89
imp 14887 14890
imp 14891 89
imp 14892 89
imp 3263 14893
imp 14894 89
imp 14895 89
imp 14868 14896
imp 14897 89
imp 14867 14898
imp 14853 14899
imp 1634 14900
imp 5019 14901
all 14902
all 14903
all 14904
all 14905
spec 3328 599 4433
spec 14906 282 14907
spec 14832 5 14908
spec 14750 1 14909
spec 14645 142 14910
spec 14567 127 14911
mp 2542 14912 4433
mp 2555 14913 4433
mp 3393 14914 4433
mp 14518 14915 4433
mp 14354 14507 14916
spec 14301 17 14917
mp 14273 14918 4433
mp 14248 4433 14919
intro 14920
gen 14921
mp 3395 4433 14922
intro 14923
dne 14924
intro 14925
intro 14926
intro 14927
gen 14928
gen 14929
gen 14930
intro 14931
intro 14932
gen 14933
gen 14934
gen 14935
mp 3409 14246 14936
intro 14937
= 148 0
imp 2560 14939
= 283 0
imp 14941 14939
+ 1330 777
= 184 14943
imp 14944 89
all 14945
imp 14946 89
imp 14947 2579
all 14948
all 14949
s 1211
* 14951 5
s 14952
= 752 14953
imp 14954 89
all 14955
imp 14956 89
* 1 14953
+ 14958 127
= 17 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14957 14964
imp 14965 89
imp 14966 89
imp 14950 14967
imp 14968 89
imp 14969 89
imp 262 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
= 3261 13511
imp 14979 89
imp 14978 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14941 89
= 2601 142
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14986 14991
imp 2542 14992
imp 14993 89
imp 14985 14994
imp 14995 89
imp 14996 89
imp 14942 14997
imp 14998 89
imp 14999 89
imp 14940 15000
imp 15001 89
= 247 51
imp 15003 89
all 15004
imp 15005 89
spec 196 51 4433
= 4004 5
imp 15008 89
all 15009
imp 15010 89
imp 15011 3607
imp 4049 15012
imp 123 3607
imp 2002 15014
all 15015
spec 140 246 4433
spec 15016 599 15017
spec 15013 51 15018
mp 2542 15019 4433
mp 2560 15020 4433
mp 15006 15007 15021
intro 15022
dne 15023
intro 15024
mp 14940 4433 15025
= 0 283
= 319 13511
imp 15028 89
all 15029
imp 15030 89
spec 12891 283 12892
= 319 163
imp 15033 89
all 15034
imp 15035 89
imp 332 15036
imp 580 15037
spec 339 5 4433
spec 15038 282 15039
imp 1656 1163
imp 15041 89
imp 15042 89
imp 262 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 2632 332
imp 14604 332
all 15053
spec 3243 599 4433
mp 2542 6577 4433
mp 4480 15055 15056
spec 15054 17 15057
spec 15052 5 15058
mp 15051 15059 4433
mp 328 15040 15060
= 0 282
imp 15062 89
= 2 599
imp 15064 89
all 15065
imp 15066 89
spec 5185 282 5186
spec 112 282 4433
mp 15067 15068 15069
subst 206 0 282 4433 5267
mp 2554 4433 15071
intro 15072
mp 15063 15070 15073
mp 4386 15061 15074
mp 15031 15032 15075
= 1 13511
refl 283
law 15078
subst 15077 283 0 4433 15079
mp 15027 15076 15080
intro 15081
mp 14941 15082 4433
intro 15083
dne 15084
intro 15085
mp 14942 4433 15086
= 14212 3275
imp 15088 89
all 15089
imp 15090 89
+ 3280 14210
= 17 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15091 15097
imp 15098 89
imp 15099 89
imp 3271 15100
imp 15101 89
imp 15102 89
imp 262 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
* 64 127
= 15112 283
imp 15113 89
imp 15111 15114
imp 15115 89
spec 14983 64 4433
s 2336
+ 15118 1
= 15119 14953
imp 15120 89
all 15121
imp 15122 89
+ 14958 2336
= 17 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 15123 15129
imp 15130 89
imp 15131 89
imp 14950 15132
imp 15133 89
imp 15134 89
imp 262 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 2632 15143
+ 1592 599
= 184 15145
imp 15146 89
all 15147
imp 15148 89
imp 15149 4026
all 15150
all 15151
+ 810 142
s 15153
* 15154 5
s 15155
= 1221 15156
imp 15157 89
all 15158
imp 15159 89
* 1 15156
+ 15161 1219
= 17 15162
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
imp 15160 15167
imp 15168 89
imp 15169 89
imp 15152 15170
imp 15171 89
imp 15172 89
imp 262 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 14604 15181
all 15182
+ 2563 599
= 184 15184
imp 15185 89
all 15186
imp 15187 89
imp 15188 4572
all 15189
all 15190
+ 1330 142
s 15192
* 15193 5
s 15194
= 1221 15195
imp 15196 89
all 15197
imp 15198 89
* 1 15195
+ 15200 1219
= 17 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 15199 15206
imp 15207 89
imp 15208 89
imp 15191 15209
imp 15210 89
imp 15211 89
imp 262 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 14683 15220
all 15221
all 15222
imp 3531 15223
imp 1215 4737
all 15225
all 15226
imp 15227 1239
imp 15228 89
imp 15229 89
imp 262 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 14788 15238
all 15239
all 15240
imp 14604 15241
all 15242
spec 1256 599 4433
spec 15243 142 15244
spec 15224 1 15245
mp 1622 15246 4433
spec 15183 17 15247
spec 15144 5 15248
mp 15051 15249 4433
mp 15111 4433 15250
* 8181 142
= 15252 1
* 5 1139
* 5 142
* 17 15255
= 15256 70
refl 15254
law 15258
subst 15257 1139 282 4433 15259
* 5 127
* 1 15261
= 1 15256
= 15256 1
* 8181 1
* 5 70
= 15265 15266
spec 86 1 4433
spec 85 5 15268
spec 15267 127 15269
* 59 127
* 69 142
= 15272 3261
= 70 1460
spec 66 5 4433
spec 15274 1 15275
refl 15271
law 15277
subst 15273 59 64 15276 15278
= 1 15272
* 163 1
* 127 59
= 15281 15282
all 15283
spec 86 5 4433
spec 15284 1 15285
spec 84 127 15286
subst 15280 15271 15254 15287 15278
subst 15264 15271 15112 15279 15288
subst 15264 15112 15262 15270 15289
subst 15263 15254 15262 15290 15259
subst 15253 15262 15254 15291 15270
subst 15253 15254 283 15260 15292
mp 15113 15251 15293
intro 15294
mp 15116 15117 15295
intro 15296
mp 14985 4433 15297
= 3261 599
imp 15299 89
imp 3531 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 2555 14991
imp 2542 15306
imp 15307 89
imp 15305 15308
imp 15309 89
imp 15310 89
imp 3844 15311
imp 15312 89
imp 15313 89
imp 3517 15314
imp 15315 89
imp 9787 4601
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 14038
imp 15322 89
imp 15323 89
imp 4555 15324
imp 15325 89
imp 15326 89
imp 9773 15327
imp 15328 89
imp 15329 14037
imp 14106 14097
all 15331
imp 14482 14473
all 15333
all 15334
spec 1535 599 4433
spec 15335 282 15336
spec 15332 142 15337
spec 15330 127 15338
mp 15316 15339 4433
mp 2542 15340 4433
mp 2555 15341 4433
intro 15342
intro 15343
mp 14993 15298 15344
intro 15345
mp 14996 15087 15346
intro 15347
mp 14999 15026 15348
intro 15349
intro 15350
mp 1623 4433 4433
intro 15352
intro 15353
mp 1625 4433 15354
intro 15355
dne 15356
mp 1623 15351 15357
intro 15358
mp 1622 4433 4433
intro 15360
intro 15361
mp 1625 4433 15362
intro 15363
dne 15364
mp 1622 15359 15365
intro 15366
mp 1626 15367 4433
mp 15002 4433 15368
intro 15369
gen 15370
mp 1628 4433 15371
intro 15372
dne 15373
intro 15374
mp 1642 4433 4433
intro 15376
intro 15377
mp 1644 4433 15378
intro 15379
dne 15380
mp 1642 15375 15381
intro 15382
mp 1629 4433 4433
intro 15384
intro 15385
mp 1644 4433 15386
intro 15387
dne 15388
mp 1629 15383 15389
intro 15390
mp 1645 4433 4433
intro 15392
intro 15393
mp 1647 4433 15394
intro 15395
dne 15396
mp 1645 15391 15397
intro 15398
mp 1591 4433 4433
intro 15400
intro 15401
mp 1647 4433 15402
intro 15403
dne 15404
mp 1591 15399 15405
intro 15406
mp 1648 4433 4433
intro 15408
intro 15409
mp 1650 4433 15410
intro 15411
dne 15412
mp 1648 15407 15413
intro 15414
mp 1589 4433 4433
intro 15416
intro 15417
mp 1650 4433 15418
intro 15419
dne 15420
mp 1589 15415 15421
intro 15422
mp 1651 15423 4433
intro 15424
intro 15425
intro 15426
intro 15427
gen 15428
gen 15429
gen 15430
gen 15431
gen 15432
gen 15433
mp 3329 14938 15434
intro 15435
imp 1088 332
all 15437
imp 3241 15438
all 15439
imp 1060 332
all 15441
ind 3241
imp 266 860
all 15444
all 15445
imp 15446 1049
imp 15447 89
imp 15448 89
imp 262 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15457 1061
spec 1063 5 4433
spec 15458 1 15459
mp 1060 15460 4433
subst 3608 1 51 15461 6730
spec 107 51 4433
subst 332 51 1 15462 15463
intro 15464
gen 15465
mp 15442 15443 15466
= 184 1377
imp 15468 89
all 15469
imp 15470 89
imp 15471 1108
all 15472
all 15473
s 650
* 15475 5
s 15476
= 752 15477
imp 15478 89
all 15479
imp 15480 89
* 1 15477
+ 15482 127
= 17 15483
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 15481 15488
imp 15489 89
imp 15490 89
imp 15474 15491
imp 15492 89
imp 15493 89
imp 262 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
= 5 3261
imp 15503 89
imp 1765 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15502 15509
imp 880 1196
all 15511
all 15512
imp 15513 1077
imp 15514 89
imp 15515 89
imp 262 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
= 5 6157
imp 15525 89
imp 1360 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15524 15531
all 15532
spec 1149 17 4433
spec 15533 5 15534
spec 15510 1 15535
mp 1088 15536 4433
mp 1140 4433 4433
intro 15538
intro 15539
mp 1142 4433 15540
intro 15541
dne 15542
subst 2003 5 1139 15543 5212
spec 339 1 4433
spec 338 127 15545
imp 1765 332
spec 15547 1 4433
mp 1138 4433 4433
intro 15549
intro 15550
mp 1142 4433 15551
intro 15552
dne 15553
mp 1138 15548 15554
mp 332 15546 15555
mp 447 15556 4433
subst 332 1139 5 15544 15557
mp 328 4433 15558
intro 15559
gen 15560
mp 1145 15537 15561
intro 15562
dne 15563
intro 15564
gen 15565
intro 15566
gen 15567
mp 15440 15467 15568
intro 15569
gen 15570
mp 3244 15436 15571
intro 15572
s 6
+ 15574 1
= 15575 127
imp 15576 89
all 15577
imp 15578 89
+ 3105 2871
= 184 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 939
all 15585
all 15586
+ 3114 876
s 15588
* 15589 5
s 15590
= 752 15591
imp 15592 89
all 15593
imp 15594 89
* 1 15591
+ 15596 127
= 17 15597
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 15595 15602
imp 15603 89
imp 15604 89
imp 15587 15605
imp 15606 89
imp 15607 89
imp 262 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 3166
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15621 3232
all 15622
all 15623
imp 15579 15624
imp 3236 15625
all 15626
+ 3615 0
= 184 15628
imp 15629 89
all 15630
imp 15631 89
imp 15632 939
all 15633
all 15634
+ 3623 0
s 15636
* 15637 5
s 15638
= 752 15639
imp 15640 89
all 15641
imp 15642 89
* 1 15639
+ 15644 127
= 17 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15643 15650
imp 15651 89
imp 15652 89
imp 15635 15653
imp 15654 89
imp 15655 89
imp 262 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 3010
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 3651 3693
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 119
imp 15669 15675
all 15676
all 15677
imp 328 15678
ind 3236
imp 3206 3553
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 3231 2351
imp 15685 15686
imp 10612 6721
imp 15688 89
imp 15689 89
all 15690
imp 15691 89
imp 10612 5536
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 15697 119
imp 15692 15698
all 15699
imp 10641 1934
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 10641 1962
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 119
imp 15705 15711
all 15712
all 15713
spec 1972 436 4433
spec 15714 127 15715
spec 15700 5 15716
spec 15687 1 15717
imp 967 3553
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
+ 436 0
+ 2336 0
= 15725 1
= 1 2336
= 1509 3261
spec 66 127 4433
spec 15728 17 15729
refl 436
law 15731
subst 15727 436 2464 15730 15732
+ 2464 0
add0 2464
law 15735
= 15725 10918
refl 15724
law 15738
subst 15737 436 2464 15730 15739
subst 15726 15734 2464 15736 15740
subst 15726 2464 436 15733 15741
subst 15723 15724 436 15742 4433
mp 3656 15718 15743
mp 15674 15744 4433
intro 15745
intro 15746
gen 15747
gen 15748
intro 15749
mp 15679 15680 15750
+ 4070 810
= 184 15752
imp 15753 89
all 15754
imp 15755 89
imp 15756 939
all 15757
all 15758
+ 3615 606
s 15760
* 15761 5
s 15762
= 752 15763
imp 15764 89
all 15765
imp 15766 89
* 1 15763
+ 15768 127
= 17 15769
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
imp 15767 15774
imp 15775 89
imp 15776 89
imp 15759 15777
imp 15778 89
imp 15779 89
imp 262 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15788 5536
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
all 15794
+ 8645 1330
= 184 15796
imp 15797 89
all 15798
imp 15799 89
imp 15800 939
all 15801
all 15802
s 3106
* 15804 5
s 15805
= 752 15806
imp 15807 89
all 15808
imp 15809 89
* 1 15806
+ 15811 127
= 17 15812
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
imp 15810 15817
imp 15818 89
imp 15819 89
imp 15803 15820
imp 15821 89
imp 15822 89
imp 262 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 2076
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
spec 2085 2337 4433
spec 15839 142 15840
+ 3623 650
= 15842 0
imp 15843 1496
= 64 15588
imp 15845 89
imp 4157 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15843 89
imp 15852 4055
imp 4049 15853
imp 15854 89
imp 15851 15855
imp 15856 89
imp 15857 89
imp 15844 15858
imp 15859 89
imp 15860 89
imp 4140 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 2553 15866
imp 15867 8602
imp 15868 89
imp 15869 89
all 15870
= 15588 0
imp 15872 1496
+ 3615 1377
= 64 15874
imp 15875 89
imp 1138 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15872 89
imp 15882 1563
imp 1561 15883
imp 15884 89
imp 15881 15885
imp 15886 89
imp 15887 89
imp 15873 15888
imp 15889 89
imp 15890 89
imp 1548 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 2009 15896
imp 15897 2032
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
+ 2657 386
spec 2038 15903 4433
spec 15902 282 15904
= 127 17
= 13 127
imp 15831 11091
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
+ 8822 1592
= 184 15913
imp 15914 89
all 15915
imp 15916 89
imp 15917 939
all 15918
all 15919
s 15752
* 15921 5
s 15922
= 752 15923
imp 15924 89
all 15925
imp 15926 89
* 1 15923
+ 15928 127
= 17 15929
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 15927 15934
imp 15935 89
imp 15936 89
imp 15920 15937
imp 15938 89
imp 15939 89
imp 262 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15948 11245
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 10673 5404
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 15958 2351
imp 15953 15959
+ 9024 2563
= 184 15961
imp 15962 89
all 15963
imp 15964 89
imp 15965 939
all 15966
all 15967
s 15796
* 15969 5
s 15970
= 752 15971
imp 15972 89
all 15973
imp 15974 89
* 1 15971
+ 15976 127
= 17 15977
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 15975 15982
imp 15983 89
imp 15984 89
imp 15968 15985
imp 15986 89
imp 15987 89
imp 262 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
imp 15996 5839
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 12404 119
imp 16001 16002
all 16003
= 3330 606
imp 16005 89
all 16006
imp 16007 89
= 3330 650
imp 16009 89
all 16010
imp 16011 89
= 3707 876
imp 16013 89
all 16014
imp 16015 89
imp 8057 8057
imp 16016 16017
= 3813 17
imp 16019 89
all 16020
imp 16021 89
= 3813 5
imp 16023 89
all 16024
imp 16025 89
imp 123 16026
imp 16022 16027
all 16028
spec 140 648 4433
spec 16029 648 16030
spec 16018 599 16031
spec 107 648 4433
mp 16012 16032 16033
+ 15475 1
= 16035 606
imp 16036 89
all 16037
imp 16038 89
= 3330 15475
imp 16040 89
all 16041
imp 16042 89
= 3707 10830
imp 16044 89
all 16045
imp 16046 89
+ 10830 1
= 16048 5
imp 16049 89
all 16050
imp 16051 89
imp 16052 8057
imp 16047 16053
spec 16029 887 16030
spec 16054 599 16055
spec 117 648 4433
mp 16043 16056 16057
mp 16039 16058 4433
mp 16008 16034 16059
mp 16008 4433 16060
spec 16004 5 16061
spec 15960 17 16062
mp 15912 16063 4433
mp 11101 16064 4433
subst 2003 5 17 16065 5212
imp 8733 15876
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 15882 4617
imp 4610 16072
imp 16073 89
imp 16071 16074
imp 16075 89
imp 16076 89
imp 15873 16077
imp 16078 89
imp 16079 89
imp 4796 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 4547 16085
imp 16086 8755
imp 16087 89
imp 16088 206
= 319 650
imp 16090 89
all 16091
imp 16092 89
+ 3615 17
= 16094 0
imp 16095 1496
+ 3105 127
= 64 16097
imp 16098 89
imp 8895 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16095 89
imp 16105 4769
imp 4762 16106
imp 16107 89
imp 16104 16108
imp 16109 89
imp 16110 89
imp 16096 16111
imp 16112 89
imp 16113 89
imp 4941 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 4712 16119
imp 16120 8920
imp 16121 89
imp 16122 206
all 16123
imp 5857 16124
imp 332 16125
* 1330 127
+ 16127 17
= 16128 0
imp 16129 1496
* 1592 142
+ 16131 127
= 64 16132
imp 16133 89
imp 9097 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 16129 89
imp 16140 4914
imp 4908 16141
imp 16142 89
imp 16139 16143
imp 16144 89
imp 16145 89
imp 16130 16146
imp 16147 89
imp 16148 89
imp 5052 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 4862 16154
imp 16155 9122
imp 16156 89
imp 16157 206
all 16158
imp 5871 16159
imp 332 16160
all 16161
spec 3103 599 4433
spec 16162 282 16163
spec 16126 648 16164
spec 323 142 4433
mp 16093 16165 16166
mp 16039 16167 4433
spec 16089 1 16168
mp 15869 16169 4433
subst 3608 1 0 16170 6730
subst 7969 0 1 16171 13650
subst 15907 17 5 16066 16172
+ 3623 282
s 16174
= 16175 0
imp 16176 1496
= 64 3116
imp 16178 89
imp 4157 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16176 89
imp 16185 4055
imp 4049 16186
imp 16187 89
imp 16184 16188
imp 16189 89
imp 16190 89
imp 16177 16191
imp 16192 89
imp 16193 89
imp 4140 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 2553 16199
imp 16200 8602
imp 16201 89
= 184 15969
imp 16203 89
all 16204
imp 16205 89
imp 16206 939
all 16207
all 16208
s 15804
* 16210 5
s 16211
= 752 16212
imp 16213 89
all 16214
imp 16215 89
* 1 16212
+ 16217 127
= 17 16218
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 16216 16223
imp 16224 89
imp 16225 89
imp 16209 16226
imp 16227 89
imp 16228 89
imp 262 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 16237 7420
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
s 15913
= 184 16243
imp 16244 89
all 16245
imp 16246 89
imp 16247 939
all 16248
all 16249
s 15921
* 16251 5
s 16252
= 752 16253
imp 16254 89
all 16255
imp 16256 89
* 1 16253
+ 16258 127
= 17 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16257 16264
imp 16265 89
imp 16266 89
imp 16250 16267
imp 16268 89
imp 16269 89
imp 262 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 7500
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
= 3116 0
imp 16284 1496
= 64 15761
imp 16286 89
imp 8733 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16284 89
imp 16293 4617
imp 4610 16294
imp 16295 89
imp 16292 16296
imp 16297 89
imp 16298 89
imp 16285 16299
imp 16300 89
imp 16301 89
imp 4796 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 4547 16307
imp 16308 8755
imp 16309 89
imp 16310 11313
imp 16283 16311
imp 15953 16312
imp 15996 11353
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
s 15961
= 184 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 939
all 16324
all 16325
s 15969
* 16327 5
s 16328
= 752 16329
imp 16330 89
all 16331
imp 16332 89
* 1 16329
+ 16334 127
= 17 16335
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 16333 16340
imp 16341 89
imp 16342 89
imp 16326 16343
imp 16344 89
imp 16345 89
imp 262 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 5839
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
= 15761 0
imp 16360 1496
= 64 15804
imp 16362 89
imp 8895 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 16360 89
imp 16369 4769
imp 4762 16370
imp 16371 89
imp 16368 16372
imp 16373 89
imp 16374 89
imp 16361 16375
imp 16376 89
imp 16377 89
imp 4941 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 4712 16383
imp 16384 8920
imp 16385 89
imp 16386 11421
imp 16359 16387
imp 16318 16388
all 16389
+ 9215 4010
= 184 16391
imp 16392 89
all 16393
imp 16394 89
imp 16395 939
all 16396
all 16397
* 16243 5
s 16399
= 752 16400
imp 16401 89
all 16402
imp 16403 89
* 1 16400
+ 16405 127
= 17 16406
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
imp 16404 16411
imp 16412 89
imp 16413 89
imp 16398 16414
imp 16415 89
imp 16416 89
imp 262 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 16425 10326
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
s 16391
= 184 16431
imp 16432 89
all 16433
imp 16434 89
imp 16435 939
all 16436
all 16437
s 16243
* 16439 5
s 16440
= 752 16441
imp 16442 89
all 16443
imp 16444 89
* 1 16441
+ 16446 127
= 17 16447
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 16445 16452
imp 16453 89
imp 16454 89
imp 16438 16455
imp 16456 89
imp 16457 89
imp 262 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 16466 5931
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
= 15804 0
imp 16472 1496
= 64 15921
imp 16474 89
imp 9097 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16472 89
imp 16481 4914
imp 4908 16482
imp 16483 89
imp 16480 16484
imp 16485 89
imp 16486 89
imp 16473 16487
imp 16488 89
imp 16489 89
imp 5052 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 4862 16495
imp 16496 9122
imp 16497 89
imp 16498 3045
imp 16471 16499
imp 16430 16500
all 16501
all 16502
+ 9401 4556
= 184 16504
imp 16505 89
all 16506
imp 16507 89
imp 16508 939
all 16509
all 16510
* 16319 5
s 16512
= 752 16513
imp 16514 89
all 16515
imp 16516 89
* 1 16513
+ 16518 127
= 17 16519
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
imp 16517 16524
imp 16525 89
imp 16526 89
imp 16511 16527
imp 16528 89
imp 16529 89
imp 262 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
all 16536
imp 16537 89
imp 16538 2947
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
s 16504
= 184 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 939
all 16549
all 16550
s 16319
* 16552 5
s 16553
= 752 16554
imp 16555 89
all 16556
imp 16557 89
* 1 16554
+ 16559 127
= 17 16560
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 16558 16565
imp 16566 89
imp 16567 89
imp 16551 16568
imp 16569 89
imp 16570 89
imp 262 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
imp 16579 3010
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
= 15921 0
imp 16585 1496
= 64 15969
imp 16587 89
imp 1360 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16585 89
imp 16594 1369
imp 1329 16595
imp 16596 89
imp 16593 16597
imp 16598 89
imp 16599 89
imp 16586 16600
imp 16601 89
imp 16602 89
imp 1721 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 1903 16608
imp 16609 3042
imp 16610 89
imp 16611 3045
imp 16584 16612
imp 16543 16613
all 16614
all 16615
all 16616
+ 2698 142
spec 3052 16618 4433
spec 16617 599 16619
spec 16503 5 16620
spec 16390 127 16621
spec 16313 1 16622
mp 15912 16623 4433
+ 2698 648
s 16618
= 15842 1
+ 142 10483
+ 51 16628
= 1 16175
= 16175 1
+ 16628 51
+ 282 10495
+ 16633 51
= 16634 1
+ 51 10483
+ 142 16636
spec 12982 10483 12988
+ 10483 51
+ 142 16639
+ 10495 51
+ 282 16641
= 16642 1425
+ 10495 1
= 16644 10497
spec 15 10483 4433
spec 16645 51 16646
refl 16640
law 16648
subst 16643 16639 16636 16647 16649
+ 16633 1
+ 282 16644
= 16651 16652
+ 11772 1
= 16654 12983
all 16655
spec 23 142 4433
spec 16656 10483 16657
spec 16653 51 16658
subst 16635 16640 16637 16650 16659
subst 16635 16637 16629 16638 16660
s 16628
= 1 16634
+ 16628 0
s 16664
+ 16633 0
s 16666
= 16667 208
add0 16628
law 16669
refl 16665
law 16671
subst 16668 16664 16628 16670 16672
addS 16628 0
law 16674
subst 16635 16665 16662 16673 16675
refl 16632
law 16677
subst 16663 16632 16662 16676 16678
= 16175 208
= 16174 1
+ 10483 142
spec 16645 142 16646
= 16174 7257
= 2601 13502
spec 66 599 4433
spec 16685 282 16686
refl 16618
law 16688
subst 16684 2698 10483 16687 16689
subst 16681 16682 16628 16683 16690
refl 16626
law 16692
subst 16680 16618 16628 16691 16693
subst 16631 16662 16632 16679 16694
subst 16631 16632 16629 16661 16695
subst 16630 16626 16629 16696 16693
+ 10483 12932
+ 10495 6541
= 16699 1
+ 51 16682
+ 10495 282
+ 51 16702
= 16703 319
refl 16701
law 16705
subst 16704 16682 16628 16683 16706
+ 10495 319
+ 51 16644
= 16708 16709
* 606 777
+ 16711 8
+ 16711 1
+ 5 16713
= 16712 16714
all 16715
spec 34 10483 4433
spec 16716 51 16717
spec 16710 142 16718
subst 16700 16701 16629 16707 16719
+ 10483 648
+ 10495 650
= 16722 16644
= 650 1
= 1 11697
= 11697 1
+ 142 0
s 16727
= 11704 208
add0 142
law 16730
refl 16728
law 16732
subst 16729 16727 142 16731 16733
addS 142 0
law 16735
subst 16726 16728 648 16734 16736
refl 12921
law 16738
subst 16725 12921 648 16737 16739
subst 16724 12921 12932 12948 16740
refl 16721
law 16742
subst 16723 648 12932 16741 16743
+ 1 650
= 15842 16745
refl 16625
law 16747
subst 16746 2698 10483 16687 16748
subst 16627 16721 16698 16744 16749
subst 16627 16698 16629 16720 16750
subst 16627 16629 16626 16697 16751
subst 7776 16625 16626 16752 4433
mp 16242 16624 16753
subst 5357 16625 16626 16752 4433
mp 16202 16754 16755
subst 7221 8 17 16173 16756
mp 15906 4433 16757
intro 16758
gen 16759
mp 15871 15905 16760
intro 16761
dne 16762
mp 37 4433 16763
intro 16764
gen 16765
mp 15795 15841 16766
intro 16767
dne 16768
intro 16769
intro 16770
gen 16771
gen 16772
intro 16773
intro 16774
gen 16775
mp 15627 15751 16776
gen 16777
gen 16778
mp 3239 15573 16779
intro 16780
= 341 532
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
= 59 2337
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
= 3072 0
imp 16792 1496
= 64 16618
imp 16794 89
imp 1138 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16792 89
imp 16801 1563
imp 1561 16802
imp 16803 89
imp 16800 16804
imp 16805 89
imp 16806 89
imp 16793 16807
imp 16808 89
imp 16809 89
imp 1548 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 2009 16815
imp 16816 2032
imp 16817 89
imp 16818 206
all 16819
imp 16791 16820
spec 3064 2112 4433
spec 16821 17 16822
imp 722 201
imp 2393 16824
spec 5580 17 5581
spec 16825 1 16826
mp 510 16827 4433
imp 207 722
imp 1513 16829
spec 3068 17 4433
spec 16830 1 16831
= 341 436
imp 16833 89
all 16834
imp 16835 89
= 1509 2336
imp 16837 89
all 16838
imp 16839 89
+ 2336 5
= 1509 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 1513
imp 16840 16846
= 1364 18
imp 16848 89
all 16849
imp 16850 89
imp 16851 1368
imp 1472 16852
all 16853
spec 2191 17 4433
spec 16854 69 16855
spec 16847 1 16856
= 69 69
spec 16834 5 4433
refl 69
law 16860
mp 16858 16859 16861
intro 16862
mp 16836 16857 16863
mp 16785 16864 4433
mp 1012 16832 16865
spec 12891 1 12892
mp 332 16867 4433
mp 5182 16868 7055
intro 16869
mp 207 16866 16870
mp 136 16828 16871
mp 195 5567 16872
intro 16873
mp 16786 16823 16874
intro 16875
intro 16876
gen 16877
gen 16878
gen 16879
mp 3104 16781 16880
intro 16881
= 128 163
imp 16883 89
all 16884
imp 16885 89
= 143 161
imp 16887 89
all 16888
imp 16889 89
imp 7951 722
imp 16890 16891
= 1425 17
imp 16893 89
all 16894
imp 16895 89
imp 123 4661
imp 16896 16897
all 16898
spec 140 17 4433
spec 16899 70 16900
spec 16892 5 16901
= 143 2242
imp 16903 89
all 16904
imp 16905 89
imp 332 16906
spec 362 17 4433
spec 16907 1 16908
spec 5185 1 5186
mp 112 16910 5585
subst 206 0 1 4433 5267
mp 206 4433 16912
intro 16913
mp 5183 16911 16914
mp 332 16909 16915
mp 16886 16902 16916
= 163 1
imp 16918 7951
spec 125 70 4433
spec 16919 5 16920
mp 1005 16921 4433
mp 4348 16917 16922
intro 16923
= 163 341
refl 70
law 16926
subst 16925 1 0 4433 16927
subst 16918 10969 0 10971 16928
= 1 163
subst 16930 70 5 4433 16927
subst 2351 70 0 16929 16931
mp 1496 4433 16932
intro 16933
mp 207 16924 16934
mp 132 4433 16935
intro 16936
gen 16937
mp 1007 4433 16938
intro 16939
dne 16940
intro 16941
intro 16942
gen 16943
gen 16944
mp 3069 16882 16945
intro 16946
mp 2033 4433 6912
intro 16948
dne 16949
mp 2030 16950 4433
mp 206 4433 16951
intro 16952
imp 1806 206
= 70 127
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
imp 1360 1499
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 1315 1369
imp 1329 16965
imp 16966 89
imp 16964 16967
imp 16968 89
imp 16969 89
imp 1498 16970
imp 16971 89
imp 16972 89
imp 1721 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16978 206
all 16979
imp 1563 16980
spec 3058 5 4433
spec 16981 17 16982
mp 16959 16983 4433
spec 16954 1 16984
mp 2029 4433 4433
intro 16986
intro 16987
mp 2033 4433 16988
intro 16989
dne 16990
mp 2009 16991 4433
mp 2028 16985 16992
mp 206 4433 16993
intro 16994
mp 2030 16953 16995
intro 16996
dne 16997
intro 16998
gen 16999
intro 17000
gen 17001
gen 17002
mp 3065 16947 17003
intro 17004
imp 1495 1549
imp 1314 1549
imp 266 1196
all 17008
all 17009
imp 17010 1049
imp 17011 89
imp 17012 89
imp 262 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
= 1139 127
imp 17022 89
imp 17021 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 2268 89
imp 1315 17029
imp 1508 17030
imp 17031 89
imp 17028 17032
imp 17033 89
imp 17034 89
imp 17007 17035
imp 17036 89
imp 17037 89
imp 17006 17038
imp 17039 89
imp 1429 1549
imp 1431 1549
imp 266 1346
all 17043
all 17044
imp 17045 1049
imp 17046 89
imp 17047 89
imp 262 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17056 1701
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 1709
imp 17062 89
imp 17063 89
imp 17042 17064
imp 17065 89
imp 17066 89
imp 17041 17067
imp 17068 89
imp 17069 1314
imp 1484 17070
= 1139 599
imp 17072 89
imp 3531 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
= 2601 127
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 2555 17083
imp 2542 17084
imp 17085 89
imp 17078 17086
imp 17087 89
imp 17088 89
imp 3844 17089
imp 17090 89
imp 17091 89
imp 3517 17092
imp 17093 89
= 142 5
imp 3393 17095
imp 17094 17096
all 17097
all 17098
imp 4554 1431
= 1139 606
imp 17101 89
imp 6699 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
= 4050 127
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 4611 17112
imp 4049 17113
imp 17114 89
imp 17107 17115
imp 17116 89
imp 17117 89
imp 17100 17118
imp 17119 89
imp 17120 89
imp 6685 17121
imp 17122 89
imp 14046 1691
imp 17123 17124
all 17125
all 17126
all 17127
imp 8695 1624
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 1634 14579
imp 4610 17134
imp 17135 89
imp 17133 17136
imp 17137 89
imp 17138 89
imp 1591 17139
imp 17140 89
imp 17141 89
imp 8681 17142
imp 17143 89
imp 8733 1669
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17149 8703
imp 17150 89
imp 17151 89
imp 1653 17152
imp 17153 89
imp 17154 89
imp 4796 17155
imp 17156 89
imp 17157 1691
imp 17144 17158
all 17159
all 17160
all 17161
all 17162
spec 1698 127 4433
spec 17163 17 17164
spec 17128 5 17165
spec 17099 1 17166
spec 1694 0 17167
spec 17071 17 17168
mp 1525 17169 4433
intro 5267
mp 17006 4433 17171
mp 17007 4433 17171
imp 266 1108
all 17174
all 17175
imp 17176 306
imp 17177 89
imp 17178 89
imp 262 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
= 6332 17
imp 17188 89
imp 17187 17189
imp 17190 89
spec 17026 51 4433
spec 317 127 4433
mp 17187 4433 17193
spec 56 17 4433
mp 17188 17194 17195
intro 17196
mp 17191 17192 17197
intro 17198
mp 17028 4433 17199
intro 5072
mp 17031 17200 17201
intro 17202
mp 17034 17173 17203
intro 17204
mp 17037 17172 17205
intro 17206
mp 17040 17170 17207
mp 1496 4433 17208
intro 17209
gen 17210
mp 1992 4433 17211
intro 17212
dne 17213
intro 17214
gen 17215
intro 17216
gen 17217
gen 17218
mp 3059 17005 17219
intro 17220
= 17 150
imp 11203 3553
imp 17223 89
imp 17224 89
all 17225
= 127 148
= 1 8373
spec 12946 17 12947
refl 148
law 17230
subst 17228 148 7219 17229 17231
imp 1314 2554
imp 4505 2579
all 17234
all 17235
imp 17236 4588
imp 17237 89
imp 17238 89
imp 262 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 1499
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 3779
imp 17253 89
imp 17254 89
imp 17233 17255
imp 17256 89
imp 17257 89
imp 6546 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 2833 17263
imp 2835 1590
imp 17265 89
imp 17264 17266
imp 17267 89
imp 9666 1431
imp 2593 9669
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17274 9678
imp 17275 89
imp 17276 89
imp 17269 17277
imp 17278 89
imp 17279 89
imp 2561 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 2833 17285
imp 17286 2837
imp 17287 89
* 1377 17
= 17289 0
imp 17290 1590
* 2871 127
= 64 17292
imp 17293 89
imp 3531 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17290 89
imp 17300 2642
imp 2542 17301
imp 17302 89
imp 17299 17303
imp 17304 89
imp 17305 89
imp 17291 17306
imp 17307 89
imp 17308 89
imp 3517 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 2833 17314
imp 17315 3550
imp 17316 89
= 17292 0
imp 17318 2554
* 3479 142
= 64 17320
imp 17321 89
imp 9787 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 17318 89
imp 17328 4055
imp 4049 17329
imp 17330 89
imp 17327 17331
imp 17332 89
imp 17333 89
imp 17319 17334
imp 17335 89
imp 17336 89
imp 9773 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 2553 17342
imp 17343 9806
imp 17344 89
imp 9936 1590
imp 4040 9939
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 9948
imp 17352 89
imp 17353 89
imp 17346 17354
imp 17355 89
imp 17356 89
imp 4009 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 2553 17362
imp 17363 4474
imp 17364 89
imp 4157 1701
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 17370 4128
imp 17371 89
imp 17372 89
imp 1722 17373
imp 17374 89
imp 17375 89
imp 4140 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 2553 17381
imp 17382 8602
imp 17383 89
= 142 128
imp 17384 17385
imp 17365 17386
imp 17345 17387
= 17320 0
imp 17389 4554
* 2953 282
= 64 17391
imp 17392 89
imp 9867 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17389 89
imp 17399 4617
imp 4610 17400
imp 17401 89
imp 17398 17402
imp 17403 89
imp 17404 89
imp 17390 17405
imp 17406 89
imp 17407 89
imp 9853 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 4547 17413
imp 17414 9886
imp 17415 89
imp 10087 1314
imp 5333 10090
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 10099
imp 17423 89
imp 17424 89
imp 17417 17425
imp 17426 89
imp 17427 89
imp 5319 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 4547 17433
imp 17434 5355
imp 17435 89
imp 17157 89
all 17437
imp 17438 89
imp 4547 17439
imp 17440 8755
imp 17441 89
= 282 8
imp 17442 17443
imp 17436 17444
imp 17416 17445
all 17446
= 17391 0
imp 17448 1431
* 4824 599
= 64 17450
imp 17451 89
imp 4751 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17448 89
imp 17458 4769
imp 4762 17459
imp 17460 89
imp 17457 17461
imp 17462 89
imp 17463 89
imp 17449 17464
imp 17465 89
imp 17466 89
imp 4718 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 4712 17472
imp 17473 4787
imp 17474 89
imp 10238 1314
imp 5379 10241
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
imp 17481 10250
imp 17482 89
imp 17483 89
imp 17476 17484
imp 17485 89
imp 17486 89
imp 5365 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 4712 17492
imp 17493 5401
imp 17494 89
imp 4712 14163
imp 17496 8920
imp 17497 89
imp 17498 2810
imp 17495 17499
imp 17475 17500
all 17501
all 17502
* 4824 142
= 17504 0
imp 17505 1431
* 9735 282
= 64 17507
imp 17508 89
imp 4899 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 17505 89
imp 17515 4914
imp 4908 17516
imp 17517 89
imp 17514 17518
imp 17519 89
imp 17520 89
imp 17506 17521
imp 17522 89
imp 17523 89
imp 4868 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 4862 17529
imp 17530 4932
imp 17531 89
= 4824 0
imp 17533 1314
= 64 9735
imp 17535 89
imp 5430 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17533 89
imp 17542 4914
imp 4908 17543
imp 17544 89
imp 17541 17545
imp 17546 89
imp 17547 89
imp 17534 17548
imp 17549 89
imp 17550 89
imp 5416 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
imp 4862 17556
imp 17557 5452
imp 17558 89
imp 9097 1669
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 17564 4917
imp 17565 89
imp 17566 89
imp 1653 17567
imp 17568 89
imp 17569 89
imp 5052 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 4862 17575
imp 17576 9122
imp 17577 89
imp 17578 2810
imp 17559 17579
imp 17532 17580
all 17581
all 17582
all 17583
imp 207 17584
imp 9675 17585
imp 5010 2737
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 2706 5025
imp 5019 17592
imp 17593 89
imp 17591 17594
imp 17595 89
imp 17596 89
imp 2735 17597
imp 17598 89
imp 17599 89
imp 4979 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 4973 17605
imp 17606 5043
imp 17607 89
imp 5951 2759
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 2555 5025
imp 5019 17614
imp 17615 89
imp 17613 17616
imp 17617 89
imp 17618 89
imp 2757 17619
imp 17620 89
imp 17621 89
imp 5937 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 4973 17627
imp 17628 5970
imp 17629 89
imp 4973 14498
imp 17631 9314
imp 17632 89
imp 17633 2810
imp 17630 17634
imp 17608 17635
all 17636
all 17637
all 17638
imp 207 17639
imp 1913 17640
all 17641
spec 2859 282 4433
spec 17642 876 17643
spec 17586 5 17644
mp 11018 17645 12898
spec 12891 5 12892
= 649 4511
imp 17648 89
all 17649
imp 17650 89
+ 4516 142
= 17 17652
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 17651 17657
imp 17658 89
imp 17659 89
imp 4508 17660
imp 17661 89
imp 17662 89
imp 262 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
imp 5908 332
spec 2862 599 4433
spec 17672 5 17673
mp 17671 17674 4433
mp 328 17647 17675
mp 5176 17676 5213
intro 17677
mp 1913 17646 17678
spec 17503 127 17679
spec 17447 17 17680
spec 17388 142 17681
s 17320
+ 17683 1
= 17684 11178
imp 17685 89
all 17686
imp 17687 89
+ 11183 17320
= 17 17689
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 17688 17694
imp 17695 89
imp 17696 89
imp 11175 17697
imp 17698 89
imp 17699 89
imp 262 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
= 649 11260
imp 17709 89
all 17710
imp 17711 89
+ 11265 142
= 17 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 17712 17718
imp 17719 89
imp 17720 89
imp 11257 17721
imp 17722 89
imp 17723 89
imp 262 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 11285 119
imp 17732 17733
= 649 11368
imp 17735 89
all 17736
imp 17737 89
+ 11373 142
= 17 17739
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
imp 17738 17744
imp 17745 89
imp 17746 89
imp 11365 17747
imp 17748 89
imp 17749 89
imp 262 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 11393 119
imp 17758 17759
all 17760
spec 1881 876 4433
spec 17761 1 17762
spec 17734 1265 17763
mp 11203 17764 4433
* 2953 127
s 17766
+ 17767 1
= 17768 11260
imp 17769 89
all 17770
imp 17771 89
+ 11265 17766
= 17 17773
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
imp 17772 17778
imp 17779 89
imp 17780 89
imp 11257 17781
imp 17782 89
imp 17783 89
imp 262 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 5908 17792
spec 999 599 4433
spec 17793 5 17794
mp 17671 17795 4433
mp 17708 17765 17796
subst 9808 1 1265 17797 4433
mp 17317 17682 17798
mp 17288 17799 4433
mp 17268 17800 4433
subst 7221 7219 148 17232 17801
intro 17802
mp 3552 4433 4433
intro 17804
intro 17805
mp 17223 4433 17806
intro 17807
dne 17808
mp 3552 17803 17809
intro 17810
mp 11203 4433 4433
intro 17812
intro 17813
mp 17223 4433 17814
intro 17815
dne 17816
mp 11203 17811 17817
intro 17818
mp 17224 17819 4433
mp 17227 4433 17820
intro 17821
gen 17822
mp 17226 4433 17823
intro 17824
dne 17825
intro 17826
mp 2946 4433 4433
intro 17828
intro 17829
mp 2948 4433 17830
intro 17831
dne 17832
mp 2946 17827 17833
intro 17834
mp 2898 4433 4433
intro 17836
intro 17837
mp 2948 4433 17838
intro 17839
dne 17840
mp 2898 17835 17841
intro 17842
mp 2949 17843 4433
mp 17222 4433 17844
intro 17845
gen 17846
mp 2951 4433 17847
intro 17848
dne 17849
intro 17850
intro 17851
intro 17852
gen 17853
gen 17854
gen 17855
gen 17856
gen 17857
mp 3053 17221 17858
intro 17859
imp 1841 332
all 17861
imp 2862 17862
all 17863
imp 1828 332
all 17865
ind 2862
spec 1829 1 4433
mp 1828 17868 4433
subst 3608 1 51 17869 6730
spec 323 0 4433
subst 332 51 1 17870 17871
intro 17872
gen 17873
mp 17866 17867 17874
imp 15471 939
all 17876
all 17877
imp 17878 15491
imp 17879 89
imp 17880 89
imp 262 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
= 5 391
imp 17890 89
imp 2053 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17889 17896
spec 1865 5 4433
spec 17897 1 17898
mp 1841 17899 4433
subst 2003 5 1856 4433 5212
= 319 386
imp 17902 89
all 17903
imp 17904 89
= 319 648
imp 17906 89
all 17907
imp 17908 89
= 319 655
imp 17910 89
all 17911
imp 17912 89
imp 332 17913
imp 17909 17914
spec 339 183 4433
spec 17915 1 17916
spec 323 17 4433
mp 17905 17917 17918
imp 2053 332
spec 17920 1 4433
mp 1855 17921 4433
mp 332 17919 17922
subst 332 1856 5 17901 17923
intro 17924
mp 1857 4433 4433
intro 17926
intro 17927
mp 1859 4433 17928
intro 17929
dne 17930
mp 1857 17925 17931
intro 17932
mp 1855 4433 4433
intro 17934
intro 17935
mp 1859 4433 17936
intro 17937
dne 17938
mp 1855 17933 17939
intro 17940
mp 1860 17941 4433
mp 328 4433 17942
intro 17943
gen 17944
mp 1862 17900 17945
intro 17946
dne 17947
intro 17948
gen 17949
intro 17950
gen 17951
mp 17864 17875 17952
mp 2863 17860 17953
intro 17954
= 127 1
= 1 18
= 13 0
mp 2841 4433 4433
intro 17959
intro 17960
mp 2843 4433 17961
intro 17962
dne 17963
mp 2835 17964 4433
subst 2003 5 0 17965 5212
= 2 0
mp 2846 4433 4433
intro 17968
intro 17969
mp 2848 4433 17970
intro 17971
dne 17972
mp 2835 17973 4433
subst 3608 1 0 17974 6730
add0 0
law 17976
subst 17967 0 1 17975 17977
subst 17958 0 5 17966 17978
refl 8
law 17980
subst 17957 8 0 17979 17981
mp 2836 4433 4433
intro 17983
intro 17984
mp 2838 4433 17985
intro 17986
dne 17987
mp 2835 17988 4433
subst 17956 0 8 17982 17989
mp 2810 4433 17990
intro 17991
imp 13950 1590
imp 4040 13953
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 13959 4055
imp 4049 17999
imp 18000 89
imp 17998 18001
imp 18002 89
imp 18003 89
imp 17993 18004
imp 18005 89
imp 18006 89
imp 4009 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 6699 4601
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 18017 14038
imp 18018 89
imp 18019 89
imp 17100 18020
imp 18021 89
imp 18022 89
imp 6685 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 4157 2759
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
imp 18033 4058
imp 18034 89
imp 18035 89
imp 3380 18036
imp 18037 89
imp 18038 89
imp 4140 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
= 127 25
imp 18044 18045
imp 18028 18046
imp 18012 18047
= 3623 0
imp 18049 2554
= 64 3114
imp 18051 89
imp 4599 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18049 89
imp 18058 4617
imp 4610 18059
imp 18060 89
imp 18057 18061
imp 18062 89
imp 18063 89
imp 18050 18064
imp 18065 89
imp 18066 89
imp 4553 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 4719 1314
imp 5333 4753
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 14098
imp 18079 89
imp 18080 89
imp 18073 18081
imp 18082 89
imp 18083 89
imp 5319 18084
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
imp 8733 4601
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
imp 18094 4620
imp 18095 89
imp 18096 89
imp 5853 18097
imp 18098 89
imp 18099 89
imp 4796 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
= 142 8
imp 18105 18106
imp 18089 18107
imp 18072 18108
all 18109
= 3114 0
imp 18111 1431
= 64 3615
imp 18113 89
imp 4751 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18111 89
imp 18120 4769
imp 4762 18121
imp 18122 89
imp 18119 18123
imp 18124 89
imp 18125 89
imp 18112 18126
imp 18127 89
imp 18128 89
imp 4718 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 5985 1314
imp 5379 8998
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 9004 4769
imp 4762 18141
imp 18142 89
imp 18140 18143
imp 18144 89
imp 18145 89
imp 18135 18146
imp 18147 89
imp 18148 89
imp 5365 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 8895 4753
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 18159 4772
imp 18160 89
imp 18161 89
imp 14090 18162
imp 18163 89
imp 18164 89
imp 4941 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 18170 2810
imp 18154 18171
imp 18134 18172
all 18173
all 18174
= 6274 0
imp 18176 1431
* 1330 282
= 64 18178
imp 18179 89
imp 4899 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18176 89
imp 18186 4914
imp 4908 18187
imp 18188 89
imp 18185 18189
imp 18190 89
imp 18191 89
imp 18177 18192
imp 18193 89
imp 18194 89
imp 4868 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 9172 1314
imp 5430 9189
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 9195 4914
imp 4908 18207
imp 18208 89
imp 18206 18209
imp 18210 89
imp 18211 89
imp 18201 18212
imp 18213 89
imp 18214 89
imp 5416 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 17575 2810
imp 18220 18221
imp 18200 18222
all 18223
all 18224
all 18225
imp 207 18226
imp 2555 18227
imp 2553 18228
imp 14498 2810
imp 17627 18230
imp 17605 18231
all 18232
all 18233
all 18234
imp 207 18235
imp 1913 18236
imp 4547 18237
all 18238
spec 2821 282 4433
spec 18239 142 18240
spec 18229 127 18241
mp 2833 18242 4433
mp 1634 18243 4433
mp 1468 18244 4433
spec 18175 17 18245
spec 18110 5 18246
spec 18048 1 18247
mp 2834 4433 4433
intro 18249
intro 18250
mp 2838 4433 18251
intro 18252
dne 18253
mp 2833 18254 4433
mp 2756 18248 18255
mp 2840 4433 4433
intro 18257
intro 18258
mp 2843 4433 18259
intro 18260
dne 18261
mp 2833 18262 4433
mp 2778 18256 18263
mp 2845 4433 4433
intro 18265
intro 18266
mp 2848 4433 18267
intro 18268
dne 18269
mp 2833 18270 4433
mp 2809 18264 18271
mp 2810 4433 18272
intro 18273
mp 2835 17992 18274
intro 18275
dne 18276
intro 18277
intro 18278
intro 18279
gen 18280
gen 18281
gen 18282
intro 18283
intro 18284
gen 18285
gen 18286
gen 18287
mp 2860 17955 18288
intro 18289
= 127 18
imp 4120 2759
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 18296 4058
imp 18297 89
imp 18298 89
imp 2757 18299
imp 18300 89
imp 18301 89
imp 4106 18302
imp 18303 89
imp 18304 89
all 18305
= 142 2654
imp 18111 1496
imp 8895 18114
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 18123
imp 18314 89
imp 18315 89
imp 18308 18316
imp 18317 89
imp 18318 89
imp 4941 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
= 1 12343
imp 18324 18325
imp 4008 2655
imp 13950 2655
imp 2664 4026
all 18329
all 18330
imp 18331 2685
imp 18332 89
imp 18333 89
imp 262 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
= 2697 3623
imp 18343 89
imp 18342 18344
imp 18345 89
imp 18346 89
all 18347
imp 18348 89
= 4050 69
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 13959 18354
imp 4049 18355
imp 18356 89
imp 18349 18357
imp 18358 89
imp 18359 89
imp 18328 18360
imp 18361 89
imp 18362 89
imp 18327 18363
imp 18364 89
= 12343 0
imp 4552 18366
imp 18049 18366
+ 1330 810
= 184 18369
imp 18370 89
all 18371
imp 18372 89
imp 18373 4572
all 18374
all 18375
+ 777 606
s 18377
* 18378 5
s 18379
= 752 18380
imp 18381 89
all 18382
imp 18383 89
* 1 18380
+ 18385 127
= 17 18386
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
imp 18384 18391
imp 18392 89
imp 18393 89
imp 18376 18394
imp 18395 89
imp 18396 89
imp 262 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
imp 18402 89
all 18403
imp 18404 89
imp 18405 18052
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 18410 18061
imp 18411 89
imp 18412 89
imp 18368 18413
imp 18414 89
imp 18415 89
imp 18367 18416
imp 18417 89
= 3615 0
imp 18419 1496
= 64 3105
imp 18421 89
imp 9097 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18419 89
imp 18428 4914
imp 4908 18429
imp 18430 89
imp 18427 18431
imp 18432 89
imp 18433 89
imp 18420 18434
imp 18435 89
imp 18436 89
imp 5052 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
= 1 12346
imp 18442 18443
all 18444
imp 18418 18445
= 3105 0
imp 18447 1496
= 64 4070
imp 18449 89
imp 9289 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
imp 18447 89
imp 18456 5025
imp 5019 18457
imp 18458 89
imp 18455 18459
imp 18460 89
imp 18461 89
imp 18448 18462
imp 18463 89
imp 18464 89
imp 9273 18465
imp 18466 89
imp 18467 89
all 18468
imp 18469 89
imp 18470 2003
all 18471
imp 18321 18472
all 18473
imp 9097 1499
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 1315 4914
imp 4908 18480
imp 18481 89
imp 18479 18482
imp 18483 89
imp 18484 89
imp 1498 18485
imp 18486 89
imp 18487 89
imp 5052 18488
imp 18489 89
imp 9475 1669
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
imp 1634 6066
imp 6060 18496
imp 18497 89
imp 18495 18498
imp 18499 89
imp 18500 89
imp 1653 18501
imp 18502 89
imp 18503 89
imp 9459 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18509 2003
all 18510
imp 18490 18511
all 18512
all 18513
spec 2095 606 4433
spec 18514 2698 18515
spec 18474 2654 18516
spec 18446 59 18517
imp 6699 14521
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 14534
imp 18524 89
imp 18525 89
imp 17100 18526
imp 18527 89
imp 18528 89
imp 6685 18529
imp 18530 89
imp 4719 1590
imp 5741 14569
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 14582
imp 18538 89
imp 18539 89
imp 18532 18540
imp 18541 89
imp 18542 89
imp 5727 18543
imp 18544 89
imp 8695 4601
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
imp 18550 4620
imp 18551 89
imp 18552 89
imp 17100 18553
imp 18554 89
imp 18555 89
imp 8681 18556
imp 18557 89
* 1 163
= 18559 3114
imp 18560 89
imp 18405 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
= 4612 163
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
imp 18058 18571
imp 4610 18572
imp 18573 89
imp 18566 18574
imp 18575 89
imp 18576 89
imp 18368 18577
imp 18578 89
imp 18579 89
imp 18367 18580
imp 18581 89
imp 18558 18582
imp 18545 18583
imp 4611 18584
imp 4763 18585
imp 4712 18586
imp 5985 2554
= 1460 810
imp 18589 89
imp 5784 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
= 4764 17
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
imp 9004 18600
imp 4762 18601
imp 18602 89
imp 18595 18603
imp 18604 89
imp 18605 89
imp 18588 18606
imp 18607 89
imp 18608 89
imp 5769 18609
imp 18610 89
imp 11223 4753
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 4772
imp 18617 89
imp 18618 89
imp 18532 18619
imp 18620 89
imp 18621 89
imp 11209 18622
imp 18623 89
= 12346 0
imp 4717 18625
imp 18111 18625
+ 1592 1330
= 184 18628
imp 18629 89
all 18630
imp 18631 89
imp 18632 4737
all 18633
all 18634
s 2660
* 18636 5
s 18637
= 752 18638
imp 18639 89
all 18640
imp 18641 89
* 1 18638
+ 18643 127
= 17 18644
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
imp 18642 18649
imp 18650 89
imp 18651 89
imp 18635 18652
imp 18653 89
imp 18654 89
imp 262 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
= 2697 3615
imp 18664 89
imp 18663 18665
imp 18666 89
imp 18667 89
all 18668
imp 18669 89
= 4764 69
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
imp 18120 18675
imp 4762 18676
imp 18677 89
imp 18670 18678
imp 18679 89
imp 18680 89
imp 18627 18681
imp 18682 89
imp 18683 89
imp 18626 18684
imp 18685 89
imp 18624 18686
imp 18611 18687
imp 4763 18688
imp 9004 18689
imp 4862 18690
all 18691
imp 4867 4554
imp 9172 4554
imp 4670 4885
all 18695
all 18696
imp 18697 5897
imp 18698 89
imp 18699 89
imp 262 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
= 1460 1330
imp 18709 89
imp 18708 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
= 4909 17
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
imp 9195 18720
imp 4908 18721
imp 18722 89
imp 18715 18723
imp 18724 89
imp 18725 89
imp 18694 18726
imp 18727 89
imp 18728 89
imp 18693 18729
imp 18730 89
imp 5430 8998
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 18736 9007
imp 18737 89
imp 18738 89
imp 18135 18739
imp 18740 89
imp 18741 89
imp 5416 18742
imp 18743 89
= 13766 0
imp 4867 18745
imp 18419 18745
+ 2563 777
= 184 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 4885
all 18753
all 18754
+ 1330 599
s 18756
* 18757 5
s 18758
= 752 18759
imp 18760 89
all 18761
imp 18762 89
* 1 18759
+ 18764 127
= 17 18765
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 18763 18770
imp 18771 89
imp 18772 89
imp 18755 18773
imp 18774 89
imp 18775 89
imp 262 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
= 2697 3105
imp 18785 89
imp 18784 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
= 4909 69
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
imp 18428 18796
imp 4908 18797
imp 18798 89
imp 18791 18799
imp 18800 89
imp 18801 89
imp 18747 18802
imp 18803 89
imp 18804 89
imp 18746 18805
imp 18806 89
imp 18744 18807
imp 18731 18808
imp 9004 18809
imp 9195 18810
imp 4973 18811
all 18812
all 18813
= 1330 0
imp 18815 89
imp 18815 1431
= 1460 1592
imp 18818 89
imp 5010 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
= 5020 17
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
imp 18816 18829
imp 5019 18830
imp 18831 89
imp 18824 18832
imp 18833 89
imp 18834 89
imp 18817 18835
imp 18836 89
imp 18837 89
imp 4979 18838
imp 18839 89
imp 5951 9189
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 9198
imp 18846 89
imp 18847 89
imp 18201 18848
imp 18849 89
imp 18850 89
imp 5937 18851
imp 18852 89
imp 4978 2655
imp 18447 2655
imp 2664 4996
all 18856
all 18857
imp 18858 2685
imp 18859 89
imp 18860 89
imp 262 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
= 2697 4070
imp 18870 89
imp 18869 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
= 5020 69
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
imp 18456 18881
imp 5019 18882
imp 18883 89
imp 18876 18884
imp 18885 89
imp 18886 89
imp 18855 18887
imp 18888 89
imp 18889 89
imp 18854 18890
imp 18891 89
imp 18853 18892
imp 18840 18893
imp 9195 18894
imp 18816 18895
imp 6014 18896
all 18897
all 18898
all 18899
= 1592 0
imp 18901 89
imp 18901 1431
= 1460 2563
imp 18904 89
imp 6051 18905
imp 18906 89
imp 18907 89
all 18908
imp 18909 89
= 6061 17
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 18902 18915
imp 6060 18916
imp 18917 89
imp 18910 18918
imp 18919 89
imp 18920 89
imp 18903 18921
imp 18922 89
imp 18923 89
imp 6020 18924
imp 18925 89
imp 6107 1669
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 18498
imp 18932 89
imp 18933 89
imp 1754 18934
imp 18935 89
imp 18936 89
imp 6093 18937
imp 18938 89
imp 6019 2655
= 16131 0
imp 18941 2655
imp 2664 6037
all 18943
all 18944
imp 18945 2685
imp 18946 89
imp 18947 89
imp 262 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
* 2563 282
= 2697 18957
imp 18958 89
imp 18956 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18941 89
= 6061 69
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 18965 18970
imp 6060 18971
imp 18972 89
imp 18964 18973
imp 18974 89
imp 18975 89
imp 18942 18976
imp 18977 89
imp 18978 89
imp 18940 18979
imp 18980 89
imp 18939 18981
imp 18926 18982
imp 1634 18983
imp 18902 18984
imp 12585 18985
all 18986
all 18987
all 18988
all 18989
= 59 4721
imp 18991 89
all 18992
imp 18993 89
= 1 4556
imp 1745 18995
imp 18994 18996
all 18997
imp 18998 89
imp 12631 18999
imp 19000 89
imp 12622 2595
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
= 12632 17
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 2555 19011
imp 12631 19012
imp 19013 89
imp 19006 19014
imp 19015 89
imp 19016 89
imp 2562 19017
imp 19018 89
imp 19019 89
imp 12591 19020
imp 19021 89
imp 12713 1669
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 1634 12637
imp 12631 19028
imp 19029 89
imp 19027 19030
imp 19031 89
imp 19032 89
imp 1754 19033
imp 19034 89
imp 19035 89
imp 12699 19036
imp 19037 89
imp 12590 2655
imp 2664 12608
all 19040
all 19041
imp 19042 2685
imp 19043 89
imp 19044 89
imp 262 19045
imp 19046 89
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
imp 19053 2700
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
= 12632 69
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
imp 2706 19063
imp 12631 19064
imp 19065 89
imp 19058 19066
imp 19067 89
imp 19068 89
imp 2659 19069
imp 19070 89
imp 19071 89
imp 19039 19072
imp 19073 89
imp 19038 19074
imp 19022 19075
imp 1634 19076
imp 2555 19077
imp 19001 19078
all 19079
all 19080
all 19081
all 19082
all 19083
spec 2733 606 4433
spec 19084 599 19085
spec 18990 282 19086
spec 18900 127 19087
spec 18814 17 19088
spec 18692 5 19089
spec 18587 1 19090
mp 4547 19091 4433
mp 4611 19092 4433
mp 2555 19093 4433
mp 18531 19094 4433
mp 18304 19095 4433
mp 18365 18518 19096
spec 18326 142 19097
mp 18072 19098 4433
mp 18307 4433 19099
intro 19100
gen 19101
mp 18306 4433 19102
intro 19103
dne 19104
mp 18291 4433 19105
intro 19106
gen 19107
mp 2777 4433 19108
intro 19109
dne 19110
intro 19111
intro 19112
intro 19113
gen 19114
gen 19115
gen 19116
intro 19117
intro 19118
intro 19119
gen 19120
gen 19121
gen 19122
mp 2822 18290 19123
intro 19124
imp 4008 18366
imp 13950 18366
imp 18373 4026
all 19128
all 19129
imp 19130 18394
imp 19131 89
imp 19132 89
imp 262 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
imp 19138 89
all 19139
imp 19140 89
* 1 436
= 19142 3623
imp 19143 89
imp 19141 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
= 4050 436
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 13959 19154
imp 4049 19155
imp 19156 89
imp 19149 19157
imp 19158 89
imp 19159 89
imp 19127 19160
imp 19161 89
imp 19162 89
imp 19126 19163
imp 19164 89
imp 6699 2595
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 2555 14531
imp 4049 19171
imp 19172 89
imp 19170 19173
imp 19174 89
imp 19175 89
imp 2562 19176
imp 19177 89
imp 19178 89
imp 6685 19179
imp 19180 89
imp 4552 18625
imp 18049 18625
imp 18632 4572
all 19184
all 19185
imp 19186 18652
imp 19187 89
imp 19188 89
imp 262 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
* 1 2336
= 19198 3114
imp 19199 89
imp 19197 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
= 4612 2336
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
imp 18058 19210
imp 4610 19211
imp 19212 89
imp 19205 19213
imp 19214 89
imp 19215 89
imp 19183 19216
imp 19217 89
imp 19218 89
imp 19182 19219
imp 19220 89
= 4713 5
imp 19222 89
all 19223
imp 19224 89
imp 19225 3607
imp 4762 19226
spec 15016 777 15017
spec 19227 51 19228
mp 4610 4433 4433
intro 19230
intro 19231
mp 4711 4433 19232
intro 19233
dne 19234
mp 4610 19229 19235
mp 4552 19236 4433
mp 15006 15007 19237
intro 19238
dne 19239
intro 19240
mp 19182 4433 19241
= 0 3623
= 319 3114
imp 19244 89
all 19245
imp 19246 89
spec 12891 3623 12892
= 319 5991
imp 19249 89
all 19250
imp 19251 89
imp 332 19252
imp 4793 19253
spec 339 606 4433
spec 19254 599 19255
= 0 606
imp 19257 89
= 2 777
imp 19259 89
all 19260
imp 19261 89
spec 5185 606 5186
spec 112 606 4433
mp 19262 19263 19264
subst 206 0 606 4433 5267
mp 4719 4433 19266
intro 19267
mp 19258 19265 19268
mp 4641 19256 19269
= 0 599
imp 19271 89
= 2 606
imp 19273 89
all 19274
imp 19275 89
spec 5185 599 5186
spec 112 599 4433
mp 19276 19277 19278
subst 206 0 599 4433 5267
mp 4554 4433 19280
intro 19281
mp 19272 19279 19282
mp 4480 19270 19283
mp 19247 19248 19284
= 1 3114
refl 3623
law 19287
subst 19286 3623 0 4433 19288
mp 19243 19285 19289
intro 19290
mp 18049 19291 4433
intro 19292
dne 19293
intro 19294
mp 19183 4433 19295
= 15119 18380
imp 19297 89
all 19298
imp 19299 89
+ 18385 2336
= 17 19301
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
imp 19300 19306
imp 19307 89
imp 19308 89
imp 19130 19309
imp 19310 89
imp 19311 89
imp 262 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
* 59 436
= 19321 3623
imp 19322 89
imp 19320 19323
imp 19324 89
spec 19203 59 4433
= 1221 18638
imp 19327 89
all 19328
imp 19329 89
+ 18643 1219
= 17 19331
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
imp 19330 19336
imp 19337 89
imp 19338 89
imp 19186 19339
imp 19340 89
imp 19341 89
imp 262 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 5741 19350
imp 15188 4737
all 19352
all 19353
s 5644
+ 19355 1
= 19356 15195
imp 19357 89
all 19358
imp 19359 89
+ 15200 5644
= 17 19361
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
imp 19360 19366
imp 19367 89
imp 19368 89
imp 19354 19369
imp 19370 89
imp 19371 89
imp 262 19372
imp 19373 89
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 14788 19380
all 19381
= 649 2873
imp 19383 89
all 19384
imp 19385 89
+ 2878 142
= 17 19387
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
imp 19386 19392
imp 19393 89
imp 19394 89
imp 4029 19395
imp 19396 89
imp 19397 89
imp 262 19398
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
+ 4010 599
= 184 19407
imp 19408 89
all 19409
imp 19410 89
imp 19411 4885
all 19412
all 19413
+ 1592 142
s 19415
* 19416 5
s 19417
= 1221 19418
imp 19419 89
all 19420
imp 19421 89
* 1 19418
+ 19423 1219
= 17 19424
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
imp 19422 19429
imp 19430 89
imp 19431 89
imp 19414 19432
imp 19433 89
imp 19434 89
imp 262 19435
imp 19436 89
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
imp 14867 19443
all 19444
all 19445
imp 4599 19446
imp 770 4996
all 19448
all 19449
imp 19450 864
imp 19451 89
imp 19452 89
imp 262 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 1215 4996
all 19462
all 19463
imp 19464 1239
imp 19465 89
imp 19466 89
imp 262 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19461 19475
all 19476
all 19477
imp 14788 19478
all 19479
spec 1256 777 4433
spec 19480 282 19481
spec 19447 5 19482
mp 19406 19483 4433
spec 19382 142 19484
spec 19351 1 19485
mp 6699 19486 4433
mp 19320 4433 19487
* 69 2336
= 19489 1
* 15261 1460
* 2459 15261
= 19492 1
* 606 1460
* 777 15261
= 19495 4050
refl 19494
law 19497
subst 19496 1460 599 4433 19498
= 19492 15262
refl 19491
law 19501
subst 19500 15261 606 4433 19502
subst 19493 19494 3623 19499 19503
* 5 2464
* 1 19505
= 1 19492
* 1 2464
* 5 19508
* 5 14210
* 17 19510
= 19511 1
* 64 2464
spec 15267 2464 15269
* 59 2464
* 69 14210
* 1 14210
= 19516 19517
refl 19515
law 19519
subst 19518 59 64 15276 19520
= 1 19516
spec 84 2464 15286
subst 19522 19515 19509 19523 19520
subst 19512 19515 19513 19521 19524
subst 19512 19513 19506 19514 19525
* 127 1460
* 5 19527
* 142 15261
* 17 19529
= 19530 70
= 19529 1
* 5 2336
= 19533 59
refl 19142
law 19535
subst 19534 436 2464 15730 19536
* 1139 17
* 15255 1
* 5 1509
= 19539 19540
spec 85 127 15268
spec 19541 17 19542
* 341 17
* 2242 127
= 19545 1139
spec 15728 1 15729
refl 19544
law 19548
subst 19546 341 1139 19547 19549
= 1 19545
* 2242 1
* 142 59
= 19552 19553
* 2210 1
* 282 59
= 19555 19556
all 19557
spec 86 127 4433
spec 19558 1 19559
spec 19554 17 19560
subst 19551 19544 19527 19561 19549
subst 19532 19544 19538 19550 19562
subst 19532 19538 19142 19543 19563
subst 19532 19142 19508 19537 19564
refl 19528
law 19566
subst 19531 19527 19508 19565 19567
* 2459 1
* 17 1509
= 19569 19570
spec 15284 127 15285
spec 19571 1460 19572
subst 19493 19528 19509 19568 19573
subst 19493 19509 19506 19526 19574
subst 19507 19491 19506 19575 19502
* 64 436
* 8181 2336
= 19578 15265
refl 19577
law 19580
subst 19579 436 2464 15730 19581
= 19489 19198
refl 19321
law 19584
subst 19583 59 64 15276 19585
subst 19490 19577 19513 19582 19586
subst 19490 19513 19506 19514 19587
subst 19490 19506 19491 19576 19588
subst 19490 19491 3623 19504 19589
mp 19322 19488 19590
intro 19591
mp 19325 19326 19592
intro 19593
mp 19205 4433 19594
= 4612 142
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
= 4764 282
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
= 4764 2210
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
imp 4769 19610
imp 19605 19611
imp 4862 19612
imp 4914 18796
imp 18720 19614
imp 4973 19615
all 19616
spec 2537 777 4433
spec 19617 127 19618
spec 19613 17 19619
mp 4712 19620 4433
= 3261 777
imp 19622 89
imp 4599 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 4763 19600
imp 4610 19629
imp 19630 89
imp 19628 19631
imp 19632 89
imp 19633 89
imp 7796 19634
imp 19635 89
imp 19636 89
imp 4553 19637
imp 19638 89
imp 5985 4554
imp 7478 8998
imp 19641 89
imp 19642 89
all 19643
imp 19644 89
imp 19645 18143
imp 19646 89
imp 19647 89
imp 19640 19648
imp 19649 89
imp 19650 89
imp 7463 19651
imp 19652 89
imp 19653 18142
imp 9172 1496
imp 9097 9189
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 19660 18209
imp 19661 89
imp 19662 89
imp 19655 19663
imp 19664 89
imp 19665 89
imp 5052 19666
imp 19667 89
imp 19668 18208
all 19669
imp 9289 1499
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
imp 1315 5025
imp 5019 19676
imp 19677 89
imp 19675 19678
imp 19679 89
imp 19680 89
imp 1498 19681
imp 19682 89
imp 19683 89
imp 9273 19684
imp 19685 89
imp 19686 19677
all 19687
all 19688
spec 1535 777 4433
spec 19689 606 19690
spec 19670 282 19691
spec 19654 127 19692
mp 19639 19693 4433
mp 4610 19694 19235
mp 4763 19695 4433
mp 19600 19621 19696
imp 5741 17102
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
imp 4611 14579
imp 4610 19703
imp 19704 89
imp 19702 19705
imp 19706 89
imp 19707 89
imp 7783 19708
imp 19709 89
imp 19710 89
imp 5727 19711
imp 19712 89
imp 5784 4753
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 19718 4772
imp 19719 89
imp 19720 89
imp 7796 19721
imp 19722 89
imp 19723 89
imp 5769 19724
imp 19725 89
imp 19726 4771
imp 9097 8998
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
imp 19732 9007
imp 19733 89
imp 19734 89
imp 7825 19735
imp 19736 89
imp 19737 89
imp 5052 19738
imp 19739 89
imp 19740 9006
all 19741
spec 19689 599 19690
spec 19742 142 19743
spec 19727 17 19744
mp 19713 19745 4433
mp 4610 19746 19235
mp 4611 19747 4433
mp 14579 19697 19748
intro 19749
intro 19750
mp 19212 19595 19751
intro 19752
mp 19215 19296 19753
intro 19754
mp 19218 19242 19755
intro 19756
intro 19757
mp 2594 4433 4433
intro 19759
intro 19760
mp 19166 4433 19761
intro 19762
dne 19763
mp 2594 19758 19764
intro 19765
mp 6699 4433 4433
intro 19767
intro 19768
mp 19166 4433 19769
intro 19770
dne 19771
mp 6699 19766 19772
intro 19773
mp 19167 19774 4433
mp 19221 4433 19775
intro 19776
gen 19777
mp 19169 4433 19778
intro 19779
dne 19780
intro 19781
mp 19172 4433 4433
intro 19783
intro 19784
mp 19174 4433 19785
intro 19786
dne 19787
mp 19172 19782 19788
intro 19789
mp 19170 4433 4433
intro 19791
intro 19792
mp 19174 4433 19793
intro 19794
dne 19795
mp 19170 19790 19796
intro 19797
mp 19175 4433 4433
intro 19799
intro 19800
mp 19177 4433 19801
intro 19802
dne 19803
mp 19175 19798 19804
intro 19805
mp 2562 4433 4433
intro 19807
intro 19808
mp 19177 4433 19809
intro 19810
dne 19811
mp 2562 19806 19812
intro 19813
mp 19178 4433 4433
intro 19815
intro 19816
mp 19180 4433 19817
intro 19818
dne 19819
mp 19178 19814 19820
intro 19821
mp 6685 4433 4433
intro 19823
intro 19824
mp 19180 4433 19825
intro 19826
dne 19827
mp 6685 19822 19828
intro 19829
mp 19181 19830 4433
intro 19831
mp 2596 4433 19761
intro 19833
dne 19834
mp 2594 19832 19835
intro 19836
mp 2593 4433 4433
intro 19838
intro 19839
mp 2596 4433 19840
intro 19841
dne 19842
mp 2593 19837 19843
intro 19844
mp 2597 19845 4433
mp 19165 4433 19846
intro 19847
gen 19848
mp 2599 4433 19849
intro 19850
dne 19851
intro 19852
mp 2608 4433 4433
intro 19854
intro 19855
mp 2610 4433 19856
intro 19857
dne 19858
mp 2608 19853 19859
intro 19860
mp 2600 4433 4433
intro 19862
intro 19863
mp 2610 4433 19864
intro 19865
dne 19866
mp 2600 19861 19867
intro 19868
mp 2611 4433 4433
intro 19870
intro 19871
mp 2613 4433 19872
intro 19873
dne 19874
mp 2611 19869 19875
intro 19876
mp 2613 4433 19809
intro 19878
dne 19879
mp 2562 19877 19880
intro 19881
mp 2614 4433 4433
intro 19883
intro 19884
mp 2616 4433 19885
intro 19886
dne 19887
mp 2614 19882 19888
intro 19889
mp 2561 4433 4433
intro 19891
intro 19892
mp 2616 4433 19893
intro 19894
dne 19895
mp 2561 19890 19896
intro 19897
mp 2617 19898 4433
intro 19899
intro 19900
intro 19901
intro 19902
intro 19903
gen 19904
gen 19905
gen 19906
gen 19907
gen 19908
gen 19909
gen 19910
mp 2734 19125 19911
intro 19912
imp 349 1012
imp 1012 349
imp 19915 89
imp 19914 19916
imp 584 2503
all 19918
imp 455 1061
imp 371 19920
all 19921
= 59 161
imp 19923 89
all 19924
imp 19925 89
imp 19926 371
imp 371 19926
imp 19928 89
imp 19927 19929
imp 19930 89
imp 19922 19931
all 19932
spec 2529 5 4433
spec 19933 1 19934
spec 2527 17 19935
mp 1900 4433 4433
intro 19937
intro 19938
mp 1902 4433 19939
intro 19940
dne 19941
spec 1899 1 19942
mp 584 19943 4433
mp 1745 19944 4433
subst 584 1 127 19945 4433
mp 2268 4433 19946
intro 19947
dne 19948
intro 19949
intro 19950
gen 19951
mp 19919 19936 19952
mp 19914 4433 4433
intro 19954
intro 19955
mp 19917 19953 19956
intro 19957
dne 19958
mp 349 19959 4433
mp 1012 4433 19960
intro 19961
intro 19962
intro 19963
intro 19964
gen 19965
gen 19966
gen 19967
mp 2538 19913 19968
intro 19969
imp 2468 371
imp 371 2468
imp 19972 89
imp 19971 19973
= 59 14210
imp 19975 89
all 19976
imp 19977 89
imp 19978 503
imp 503 19978
imp 19980 89
imp 19979 19981
imp 19982 89
imp 19922 19983
imp 19926 584
imp 584 19926
imp 19986 89
imp 19985 19987
imp 19988 89
imp 2505 19989
all 19990
spec 2517 5 4433
spec 19991 17 19992
spec 19984 1 19993
mp 2521 19994 4433
mp 19971 4433 4433
intro 19996
intro 19997
mp 19974 19995 19998
intro 19999
dne 20000
subst 1008 69 8181 8187 4433
mp 2468 20001 20002
intro 20003
mp 2522 4433 20004
= 1 436
subst 20006 69 8181 8187 16861
= 70 163
imp 20008 89
all 20009
imp 20010 89
imp 16958 20011
spec 352 1 4433
spec 351 5 20013
spec 20012 17 20014
mp 371 20015 4433
subst 1008 8181 69 20007 20016
intro 20017
mp 2523 20005 20018
intro 20019
intro 20020
gen 20021
gen 20022
gen 20023
mp 2530 19970 20024
intro 20025
= 59 163
imp 20027 89
all 20028
imp 20029 89
imp 503 2490
imp 371 20031
all 20032
imp 20033 89
imp 2486 20034
imp 20035 89
imp 20036 89
imp 97 20037
imp 20038 89
= 55 127
imp 20040 89
all 20041
imp 20042 89
imp 584 2490
imp 503 20044
all 20045
imp 20046 89
imp 20043 20047
imp 20048 89
imp 20049 89
imp 2486 20050
imp 20051 89
= 59 2336
imp 20053 89
all 20054
imp 20055 89
* 142 51
= 59 20057
imp 20058 89
all 20059
imp 20060 89
imp 20056 20061
imp 19926 20062
imp 20052 20063
= 55 142
imp 20065 89
all 20066
imp 20067 89
imp 455 2490
imp 584 20069
all 20070
imp 20071 89
imp 20068 20072
imp 20073 89
imp 20074 89
imp 20043 20075
imp 20076 89
= 59 8293
imp 20078 89
all 20079
imp 20080 89
imp 2463 20081
imp 2468 20082
imp 20077 20083
all 20084
imp 2444 584
imp 455 20086
all 20087
imp 20088 89
imp 2436 20089
imp 20090 89
imp 20091 89
imp 2440 20092
imp 20093 89
imp 2458 2468
imp 2463 20095
imp 20094 20096
all 20097
all 20098
spec 2475 1 4433
spec 2474 5 20100
spec 20099 51 20101
spec 20085 17 20102
spec 20064 1 20103
spec 2501 1 4433
spec 2500 5 20105
mp 2505 20106 4433
mp 20039 20104 20107
= 1460 70
spec 20028 17 4433
spec 8185 1 8186
subst 16930 70 1460 20111 16927
mp 20109 20110 20112
intro 20113
mp 20030 20108 20114
mp 2509 20115 4433
subst 1008 8293 17 8304 20116
intro 20117
mp 2510 4433 20118
= 70 142
imp 20120 89
all 20121
imp 20122 89
= 70 2242
imp 20124 89
all 20125
imp 20126 89
imp 20123 20127
spec 351 17 20013
spec 20128 5 20129
mp 503 20130 4433
intro 20131
mp 2511 20119 20132
intro 20133
intro 20134
gen 20135
gen 20136
gen 20137
mp 2518 20026 20138
intro 20139
spec 97 5 4433
mp 2486 4433 20141
mp 97 4433 7013
spec 2478 1 4433
spec 2477 51 20144
spec 19918 1 4433
mp 503 20146 4433
mp 371 20147 4433
mp 1061 20145 20148
intro 20149
intro 20150
gen 20151
mp 2493 20143 20152
intro 20153
mp 2496 20142 20154
intro 20155
intro 20156
gen 20157
gen 20158
mp 2502 20140 20159
intro 20160
spec 92 5 4433
subst 1012 5 1 4433 20162
intro 20163
gen 20164
gen 20165
mp 2479 20161 20166
intro 20167
= 59 14005
imp 20169 89
all 20170
imp 20171 89
= 59 884
imp 20173 89
all 20174
imp 20175 89
= 59 14008
imp 20177 89
all 20178
imp 20179 89
= 59 3357
imp 20181 89
all 20182
imp 20183 89
imp 20184 371
imp 20180 20185
all 20186
imp 20187 89
imp 20176 20188
imp 20189 89
imp 20190 89
imp 20172 20191
imp 20192 89
imp 20193 89
all 20194
* 282 777
= 59 20196
imp 20197 89
all 20198
imp 20199 89
imp 20200 2162
all 20201
imp 20202 89
imp 371 20203
imp 20204 89
imp 20205 89
imp 20180 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
spec 2427 15255 4433
spec 20211 15261 20212
= 70 14210
imp 20214 89
all 20215
imp 20216 89
= 341 884
imp 20218 89
all 20219
imp 20220 89
= 341 14005
imp 20222 89
all 20223
imp 20224 89
mp 20190 4433 4433
intro 20226
intro 20227
mp 20192 4433 20228
intro 20229
dne 20230
mp 20187 4433 4433
intro 20232
intro 20233
mp 20189 20231 20234
intro 20235
dne 20236
spec 20186 17 20237
= 2454 2454
spec 20223 282 4433
refl 2454
law 20241
mp 20239 20240 20242
intro 20243
mp 20225 20238 20244
= 2459 2459
spec 20219 142 4433
refl 2459
law 20248
mp 20246 20247 20249
intro 20250
mp 20221 20245 20251
* 142 282
= 341 20253
imp 20254 89
all 20255
imp 20256 89
= 70 20253
imp 20258 89
all 20259
imp 20260 89
imp 1012 1513
imp 2268 20262
imp 1008 1368
imp 1472 20264
all 20265
spec 1016 17 4433
spec 20266 5 20267
spec 20263 14210 20268
= 341 3357
imp 20270 89
all 20271
imp 20272 89
= 341 14008
imp 20274 89
all 20275
imp 20276 89
= 59 14251
imp 20278 89
all 20279
imp 20280 89
imp 20281 503
imp 20200 20282
= 70 3357
imp 20284 89
all 20285
imp 20286 89
all 20283
imp 20288 89
imp 20287 20289
= 70 14008
imp 20291 89
all 20292
imp 20293 89
imp 20290 89
imp 20295 89
imp 20294 20296
mp 20295 4433 4433
intro 20298
intro 20299
mp 20297 4433 20300
intro 20301
dne 20302
mp 20288 4433 4433
intro 20304
intro 20305
mp 20290 20303 20306
intro 20307
dne 20308
spec 20283 17 20309
mp 20277 20310 4433
mp 20273 20311 4433
mp 345 20269 20312
= 59 10483
imp 20314 89
all 20315
imp 20316 89
* 5629 1
= 20318 2210
imp 20319 89
all 20320
imp 20321 89
imp 1008 20322
* 5694 1
= 20324 5598
imp 20325 89
all 20326
imp 20327 89
imp 1008 20328
all 20329
spec 2431 127 4433
spec 20330 1 20331
spec 20323 142 20332
imp 2826 2444
imp 2546 20334
= 1364 599
imp 20336 89
all 20337
imp 20338 89
all 20335
imp 20340 89
imp 20339 20341
= 1364 606
imp 20343 89
all 20344
imp 20345 89
imp 20342 89
imp 20347 89
imp 20346 20348
mp 20347 4433 4433
intro 20350
intro 20351
mp 20349 4433 20352
intro 20353
dne 20354
mp 20340 4433 4433
intro 20356
intro 20357
mp 20342 20355 20358
intro 20359
dne 20360
spec 20335 1 20361
= 19552 14008
imp 20363 89
all 20364
imp 20365 89
imp 20322 1008
imp 1634 20367
imp 20328 1008
imp 2555 20369
all 20370
spec 1324 127 4433
spec 20371 1 20372
spec 20368 599 20373
mp 1468 20374 4433
= 1 2242
refl 341
law 20377
subst 20376 341 5 4433 20378
mp 20294 4433 4433
intro 20380
intro 20381
mp 20297 4433 20382
intro 20383
dne 20384
subst 20200 5 341 20379 20385
mp 20366 20375 20386
mp 2826 20362 20387
= 19552 3357
imp 20389 89
all 20390
imp 20391 89
spec 20368 282 20373
mp 1468 20393 4433
mp 20287 4433 4433
intro 20395
intro 20396
mp 20290 20303 20397
intro 20398
dne 20399
subst 20281 5 341 20379 20400
mp 20392 20394 20401
mp 2444 20388 20402
mp 455 20333 20403
subst 20317 341 5 4433 20404
mp 20261 20313 20405
mp 20257 4433 20406
intro 20407
gen 20408
mp 1011 20252 20409
intro 20410
dne 20411
mp 20217 4433 20412
intro 20413
gen 20414
mp 20195 20213 20415
intro 20416
dne 20417
mp 2468 4433 20418
intro 20419
= 1 2464
= 1139 0
spec 49 17 4433
subst 20422 0 5 5213 20423
refl 8181
law 20425
subst 20421 8181 0 20424 20426
spec 102 1 4433
subst 1008 0 8181 20427 20428
mp 2468 4433 20429
intro 20430
mp 1913 20420 20431
intro 20432
dne 20433
intro 20434
intro 20435
intro 20436
gen 20437
gen 20438
gen 20439
gen 20440
gen 20441
mp 2476 20168 20442
intro 20443
* 2336 1
= 20445 161
imp 20446 89
all 20447
imp 20448 89
spec 20447 1 4433
* 2336 5
= 20451 1
* 127 70
* 142 163
= 20454 1509
refl 20453
law 20456
subst 20455 70 5 4433 20457
= 1 20454
= 20454 1
subst 20455 70 1460 20111 20457
subst 20460 19527 19508 19565 20461
subst 20459 20453 19508 20462 20457
* 2464 1
* 14210 5
= 20465 1
* 17 1139
* 127 15255
= 20468 1
* 1460 127
* 15261 1
* 5 341
= 20471 20472
spec 85 17 15268
spec 20473 127 20474
* 70 127
* 163 142
= 20477 3261
refl 20476
law 20479
subst 20478 70 1460 20111 20480
= 1 20477
all 19554
spec 86 17 4433
spec 20483 1 20484
spec 15283 127 20485
subst 20482 20476 20467 20486 20480
subst 20469 20476 20470 20481 20487
subst 20469 20470 19508 20475 20488
* 17 341
* 127 2242
= 20491 341
refl 20490
law 20493
subst 20492 341 1139 19547 20494
* 14210 1
* 127 1509
= 20496 20497
spec 20483 127 20484
spec 20498 1 20499
subst 20466 20490 20467 20495 20500
subst 20466 20467 19508 20489 20501
= 20451 64
refl 1316
law 20504
subst 20503 436 2464 15730 20505
subst 20452 20464 19508 20502 20506
subst 20452 19508 20453 20463 20507
subst 20452 20453 163 20458 20508
mp 1317 20450 20509
intro 20510
mp 20449 4433 20511
intro 20512
gen 20513
mp 1007 4433 20514
intro 20515
dne 20516
intro 20517
gen 20518
gen 20519
gen 20520
mp 2432 20444 20521
intro 20522
imp 455 2162
all 20524
imp 20525 89
imp 371 20526
imp 20527 89
imp 20528 89
imp 584 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 7972 20534
= 25 142
imp 20536 89
all 20537
imp 20538 89
imp 20539 2422
all 20540
spec 2425 5 4433
spec 20541 5 20542
spec 20535 1 20543
mp 6430 20544 6470
gen 20545
gen 20546
mp 2428 20523 20547
intro 20548
= 25 386
imp 20550 89
all 20551
imp 20552 89
imp 20553 2422
all 20554
all 20555
imp 2425 20556
all 20557
= 25 0
imp 20559 89
all 20560
imp 20561 89
imp 20562 2422
all 20563
all 20564
ind 2425
imp 503 2102
all 20567
imp 20568 89
imp 92 20569
imp 20570 89
imp 20571 89
imp 371 20572
imp 20573 89
spec 2420 1 4433
= 70 17
imp 20576 89
all 20577
imp 20578 89
imp 503 503
imp 371 20580
all 20581
imp 20582 89
imp 20579 20583
imp 20584 89
imp 20585 89
imp 1008 20586
imp 20587 89
spec 2100 5 4433
mp 20562 20589 4433
subst 2003 5 0 20590 5212
spec 2110 1 4433
subst 20588 0 5 20591 20592
mp 20574 20575 20593
intro 20594
intro 20595
gen 20596
gen 20597
mp 20565 20566 20598
imp 1314 3608
= 2127 17
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
imp 510 20605
imp 20606 89
imp 580 20607
imp 20608 89
imp 20600 20609
imp 20610 89
imp 20611 89
all 20612
spec 2160 1 4433
spec 2159 5 20614
imp 2413 89
all 20616
imp 20617 89
imp 2294 89
all 20619
= 25 282
imp 20621 89
all 20622
imp 20623 89
imp 20624 2422
= 25 599
imp 20626 89
all 20627
imp 20628 89
imp 20629 2422
all 20630
spec 20631 1 4433
spec 20625 17 20632
= 7 648
imp 20634 89
all 20635
imp 20636 89
spec 355 1 4433
spec 354 127 20638
= 128 648
imp 20640 89
all 20641
imp 20642 89
spec 16825 386 16826
mp 20608 4433 4433
intro 20645
intro 20646
mp 20610 4433 20647
intro 20648
dne 20649
= 0 17
imp 20651 89
spec 5185 17 5186
spec 112 17 4433
mp 6740 20653 20654
subst 206 0 17 4433 5267
mp 1314 4433 20656
intro 20657
mp 20652 20655 20658
mp 580 20650 20659
mp 20606 20660 8343
intro 20661
dne 20662
mp 510 20644 20663
mp 20643 20664 4433
mp 20637 20639 20665
mp 451 20633 20666
imp 2444 2278
all 20668
imp 20669 89
imp 584 20670
imp 20671 89
imp 20672 89
imp 455 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
spec 20676 1 4433
= 17 127
imp 1590 20680
+ 1364 127
= 20682 142
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
imp 2335 20687
imp 20688 89
imp 8525 20689
imp 20690 89
imp 20681 20691
imp 20692 89
imp 2444 371
imp 584 20694
all 20695
imp 20696 89
imp 455 20697
imp 20698 89
imp 20699 89
imp 503 20700
imp 20701 89
imp 20702 20675
imp 20693 20703
= 5 142
imp 2554 20705
+ 1635 17
= 20707 282
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
imp 770 20712
imp 20713 89
imp 4386 20714
imp 20715 89
imp 20706 20716
imp 20717 89
imp 2826 371
imp 503 20719
all 20720
imp 20721 89
imp 2444 20722
imp 20723 89
imp 20724 89
imp 371 20725
imp 20726 89
imp 2826 20694
all 20728
imp 20729 89
imp 455 20730
imp 20731 89
imp 20732 89
imp 2444 20733
imp 20734 89
imp 20727 20735
imp 20718 20736
all 20737
imp 4554 2388
= 7743 127
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
imp 1092 20744
imp 20745 89
imp 4480 20746
imp 20747 89
imp 20739 20748
imp 20749 89
imp 2546 371
imp 503 20751
all 20752
imp 20753 89
imp 2826 20754
imp 20755 89
imp 20756 89
imp 371 20757
imp 20758 89
imp 2546 2171
all 20760
imp 20761 89
imp 503 20762
imp 20763 89
imp 20764 89
imp 2826 20765
imp 20766 89
imp 20759 20767
imp 20750 20768
all 20769
all 20770
spec 2418 127 4433
spec 20771 17 20772
spec 20738 5 20773
spec 20704 1 20774
mp 2405 20775 4433
mp 2294 20776 4433
mp 2413 20679 20777
intro 20778
mp 20678 4433 20779
intro 20780
gen 20781
mp 20620 20667 20782
intro 20783
dne 20784
mp 20618 4433 20785
intro 20786
gen 20787
mp 20613 20615 20788
intro 20789
dne 20790
mp 2422 4433 20791
intro 20792
subst 20588 0 5 5213 20592
mp 20574 20575 20794
intro 20795
mp 2422 4433 20796
intro 20797
mp 1913 20793 20798
intro 20799
dne 20800
intro 20801
gen 20802
gen 20803
intro 20804
gen 20805
mp 20558 20599 20806
mp 2426 20549 20807
intro 20808
imp 455 20694
all 20810
imp 20811 89
imp 455 20812
imp 20813 89
imp 20814 89
imp 584 20815
imp 20816 89
imp 20817 20675
imp 2444 2162
all 20819
imp 20820 89
imp 371 20821
imp 20822 89
imp 20823 89
imp 455 20824
imp 20825 89
imp 503 20694
all 20827
imp 20828 89
imp 455 20829
imp 20830 89
imp 20831 89
imp 371 20832
imp 20833 89
imp 20826 20834
all 20835
spec 2182 17 4433
spec 20836 127 20837
spec 20818 1 20838
+ 142 1364
= 2220 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
+ 142 5598
+ 282 1635
= 20848 20849
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20702 20817
imp 20856 20857
+ 282 6184
+ 127 2601
= 20859 20860
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
all 20865
imp 20866 89
imp 455 20719
all 20868
imp 20869 89
imp 2444 20870
imp 20871 89
imp 20872 89
imp 584 20873
imp 20874 89
imp 20875 20727
imp 20867 20876
all 20877
+ 142 5872
+ 127 4050
= 20879 20880
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
imp 584 20751
all 20888
imp 20889 89
imp 2826 20890
imp 20891 89
imp 20892 89
imp 503 20893
imp 20894 89
imp 20895 20759
imp 20887 20896
all 20897
all 20898
spec 2299 127 4433
spec 20899 5 20900
spec 20878 17 20901
spec 20858 1 20902
imp 1590 1746
= 8538 142
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
imp 2345 20909
imp 20910 89
imp 8525 20911
imp 20912 89
imp 20904 20913
imp 20914 89
+ 17 5598
= 20916 20849
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 20915 20923
+ 599 341
= 2198 20925
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
imp 8489 20932
all 20933
spec 2386 17 4433
spec 20934 127 20935
spec 20924 5 20936
mp 2405 20937 4433
mp 20847 20903 20938
mp 2294 20939 4433
mp 2286 20839 20940
intro 20941
intro 20942
gen 20943
gen 20944
gen 20945
gen 20946
mp 2419 20809 20947
intro 20948
imp 2304 4223
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
imp 580 20954
imp 20955 89
imp 4246 20956
imp 20957 89
imp 20958 89
all 20959
imp 4403 89
all 20961
imp 20962 89
spec 2330 17 4433
spec 20963 5 20964
+ 282 1509
= 2243 20966
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
all 20971
imp 20972 89
spec 20971 1 4433
+ 5 70
+ 127 10969
= 20975 20976
spec 2378 0 4433
= 2198 1
+ 163 17
= 20980 1
* 127 0
+ 142 20982
= 1 20983
= 20983 1
add0 127
law 20986
= 20983 143
refl 20976
law 20989
subst 20988 10969 0 10971 20990
subst 20985 13646 127 20987 20991
subst 20984 20976 127 20992 20990
= 5 127
imp 1314 20994
+ 341 17
= 20996 142
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
imp 827 21001
imp 21002 89
imp 580 21003
imp 21004 89
imp 20995 21005
imp 21006 89
= 162 282
imp 21008 89
imp 2345 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
imp 447 21014
imp 21015 89
imp 1722 21016
imp 21017 89
imp 8519 4222
imp 21018 21019
spec 8552 1 8581
spec 21020 5 21021
mp 20958 21022 4433
mp 21007 21023 4433
subst 20981 127 20976 20993 21024
+ 1460 5
= 1 20980
= 20980 42
refl 2145
law 21029
subst 21028 70 1460 20111 21030
subst 21027 2145 21026 21031 21030
+ 5 1460
spec 6366 1460 6367
= 2198 25
refl 20975
law 21036
subst 21035 70 1460 20111 21037
subst 20979 21033 21026 21034 21038
subst 20979 21026 2145 21032 21039
subst 20979 2145 20976 21025 21040
mp 20977 20978 21041
intro 21042
mp 2380 20974 21043
intro 21044
mp 20973 4433 21045
intro 21046
gen 21047
mp 20960 20965 21048
intro 21049
dne 21050
intro 21051
gen 21052
gen 21053
gen 21054
mp 2387 20949 21055
intro 21056
imp 8519 2309
imp 8506 21058
imp 447 21059
imp 8549 2350
imp 8536 21061
imp 8525 21062
all 21063
imp 8575 6490
imp 8563 21065
imp 580 21066
all 21067
all 21068
spec 2368 127 4433
spec 21069 17 21070
spec 21064 5 21071
spec 21060 1 21072
mp 580 21073 20659
mp 2316 21074 4433
mp 2138 21075 4433
mp 2115 21076 8335
intro 21077
dne 21078
mp 2113 4433 21079
intro 21080
mp 2126 4433 4433
intro 21082
intro 21083
mp 2137 4433 21084
intro 21085
dne 21086
mp 1314 21087 4433
spec 3 1 4433
= 436 1
spec 49 5 4433
= 436 1460
subst 21092 17 0 4433 16861
subst 21090 7074 0 21091 21093
subst 8197 69 0 21094 8199
subst 8180 2 1 21089 21095
subst 8180 1 127 21088 21096
mp 2113 4433 21097
intro 21098
mp 1315 21081 21099
intro 21100
dne 21101
intro 21102
intro 21103
gen 21104
gen 21105
gen 21106
gen 21107
mp 2375 21057 21108
intro 21109
mp 2313 4433 4433
intro 21111
intro 21112
mp 2315 4433 21113
intro 21114
dne 21115
mp 580 21116 4433
= 532 142
imp 21118 89
imp 2393 21119
imp 21120 89
= 2394 282
imp 21122 89
all 21123
imp 21124 89
imp 21125 89
imp 2393 21126
imp 21127 89
imp 2335 21123
imp 21129 89
= 12276 599
imp 21131 89
imp 7094 21132
imp 21133 89
imp 2388 89
imp 17956 21135
= 16841 282
imp 21137 89
imp 598 21138
imp 21139 89
= 752 599
imp 21141 89
all 21142
imp 21143 89
+ 2657 17
= 21145 599
imp 21146 89
imp 21144 21147
imp 21148 89
= 5542 599
imp 21150 89
imp 7094 21151
imp 21152 89
imp 17095 2352
imp 21154 89
imp 21153 21155
imp 21149 21156
= 649 606
imp 21158 89
all 21159
imp 21160 89
+ 2698 127
= 21162 606
imp 21163 89
imp 21161 21164
imp 21165 89
= 5599 606
imp 21167 89
imp 5597 21168
imp 21169 89
= 282 5
imp 17956 89
imp 21171 21172
imp 21173 89
imp 21170 21174
imp 21166 21175
all 21176
= 13488 777
imp 21178 89
imp 12459 21179
imp 21180 89
= 6294 777
imp 21182 89
imp 5857 21183
imp 21184 89
= 599 5
imp 21186 2352
imp 21187 89
imp 21185 21188
imp 21181 21189
all 21190
all 21191
= 752 810
imp 21193 89
all 21194
imp 21195 89
= 6264 810
imp 21197 89
imp 21196 21198
imp 21199 89
= 5873 810
imp 21201 89
imp 5871 21202
imp 21203 89
imp 21204 2354
imp 21200 21205
all 21206
all 21207
all 21208
= 2337 1330
imp 21210 89
imp 2335 21211
imp 21212 89
= 2346 1330
imp 21214 89
imp 2345 21215
imp 21216 89
imp 21217 2354
imp 21213 21218
all 21219
all 21220
all 21221
all 21222
spec 2361 282 4433
spec 21223 142 21224
spec 21209 127 21225
spec 21192 5 21226
spec 21177 1 21227
spec 21157 17 21228
mp 21140 21229 4433
mp 21130 21230 4433
mp 2388 4433 4433
intro 21232
intro 21233
mp 21136 21231 21234
intro 21235
dne 21236
subst 21134 5 17 21237 4433
intro 21238
mp 2335 4433 4433
mp 21122 21240 4433
intro 21241
mp 21130 21239 21242
mp 2341 4433 21243
intro 21244
gen 21245
mp 21124 4433 21246
intro 21247
dne 21248
intro 21249
mp 21125 4433 4433
intro 21251
intro 21252
mp 21127 4433 21253
intro 21254
dne 21255
mp 21125 21250 21256
intro 21257
mp 2393 4433 4433
intro 21259
intro 21260
mp 21127 4433 21261
intro 21262
dne 21263
mp 2393 21258 21264
intro 21265
imp 1431 20705
imp 447 21128
imp 21268 89
imp 21267 21269
mp 21268 4433 4433
intro 21271
intro 21272
mp 21270 4433 21273
intro 21274
dne 21275
mp 447 21276 4433
mp 21128 21266 21277
intro 21278
mp 2306 4433 4433
intro 21280
intro 21281
mp 2308 4433 21282
intro 21283
dne 21284
mp 2306 21279 21285
intro 21286
mp 2304 4433 4433
intro 21288
intro 21289
mp 2308 4433 21290
intro 21291
dne 21292
mp 2304 21287 21293
intro 21294
mp 2309 21295 4433
mp 21121 4433 21296
intro 21297
gen 21298
mp 2311 21117 21299
intro 21300
dne 21301
intro 21302
intro 21303
intro 21304
gen 21305
gen 21306
gen 21307
gen 21308
mp 2369 21110 21309
intro 21310
imp 6325 332
imp 17909 21312
spec 5252 183 5253
spec 21313 142 21314
imp 112 323
spec 190 0 4433
spec 21316 17 21317
mp 6740 21318 20654
mp 17905 21315 21319
intro 21240
intro 21321
mp 2340 4433 21322
intro 21323
dne 21324
mp 2335 21320 21325
mp 8525 12174 21326
= 142 17
imp 1691 89
imp 21328 21329
imp 21330 89
= 649 6
imp 21332 89
all 21333
imp 21334 89
* 208 142
+ 21336 127
= 21337 599
imp 21338 89
imp 21335 21339
imp 21340 89
* 208 17
+ 21342 5
= 21343 599
imp 21344 89
imp 188 21345
imp 21346 89
= 128 282
imp 21348 89
all 21349
imp 21350 89
= 1425 127
imp 21352 89
all 21353
imp 21354 89
= 1584 5
imp 21356 89
all 21357
imp 21358 89
= 8 599
imp 21360 89
all 21361
imp 21362 89
imp 21363 11067
imp 21359 21364
spec 229 142 4433
spec 21365 17 21366
= 752 183
imp 21368 89
all 21369
imp 21370 89
* 6 127
+ 21372 17
= 21373 606
+ 58 142
= 21375 606
imp 21376 451
imp 21374 21377
imp 21371 21378
= 649 386
imp 21380 89
all 21381
imp 21382 89
+ 924 127
= 21384 777
+ 1856 282
= 21386 777
imp 21387 219
imp 21385 21388
imp 21383 21389
all 21390
= 3330 648
imp 21392 89
all 21393
imp 21394 89
+ 10452 142
= 21396 810
= 674 810
imp 21398 219
imp 21397 21399
imp 21395 21400
all 21401
all 21402
= 656 1330
= 659 1330
imp 21405 219
imp 21404 21406
imp 654 21407
all 21408
all 21409
all 21410
= 656 1592
= 659 1592
imp 21413 219
imp 21412 21414
imp 654 21415
all 21416
all 21417
all 21418
all 21419
spec 668 599 4433
spec 21420 1 21421
spec 21411 5 21422
spec 21403 127 21423
spec 21391 17 21424
spec 21379 142 21425
mp 188 21426 4433
mp 21344 21427 4433
mp 21338 21428 4433
mp 21355 21367 21429
= 3330 183
imp 21431 89
all 21432
imp 21433 89
* 6 282
+ 21435 142
= 21436 606
+ 58 17
= 21438 606
imp 21439 21363
imp 21437 21440
imp 21434 21441
= 3707 386
imp 21443 89
all 21444
imp 21445 89
+ 924 282
= 21447 777
+ 1856 127
= 21449 777
imp 21450 219
imp 21448 21451
imp 21446 21452
all 21453
= 3813 648
imp 21455 89
all 21456
imp 21457 89
+ 10452 599
= 21459 810
imp 21460 21399
imp 21458 21461
all 21462
all 21463
spec 21411 127 21422
spec 21464 5 21465
spec 21454 142 21466
spec 21442 17 21467
mp 21335 21468 4433
mp 21338 21469 4433
mp 21344 21470 4433
mp 21351 21430 21471
mp 21328 4433 21472
+ 21336 5
= 21337 21474
= 3791 42
imp 21476 21328
= 7257 13
imp 21478 21171
all 21479
spec 46 127 4433
spec 21480 5 21481
spec 21477 21336 21482
= 21436 1
= 606 1
= 21373 21438
refl 142
law 21487
subst 2899 142 17 21472 21488
refl 21343
law 21490
subst 21486 17 142 21489 21491
= 1 21373
subst 21493 21343 599 4433 21491
subst 21485 21343 21474 21492 21494
subst 21484 599 21474 21495 4433
mp 21475 21483 21496
mp 1691 21473 21497
intro 21498
intro 21499
mp 21344 4433 4433
intro 21501
intro 21502
mp 21346 4433 21503
intro 21504
dne 21505
mp 21344 21500 21506
intro 21507
mp 188 4433 4433
intro 21509
intro 21510
mp 21346 4433 21511
intro 21512
dne 21513
mp 188 21508 21514
intro 21515
+ 1139 17
= 21517 606
imp 21518 89
imp 5577 21519
imp 21520 89
subst 21521 282 208 4433 4433
mp 21347 21516 21522
intro 21523
mp 21338 4433 4433
intro 21525
intro 21526
mp 21340 4433 21527
intro 21528
dne 21529
mp 21338 21524 21530
intro 21531
mp 21335 4433 4433
intro 21533
intro 21534
mp 21340 4433 21535
intro 21536
dne 21537
mp 21335 21532 21538
intro 21539
+ 6157 142
= 21541 606
imp 21542 89
imp 8047 21543
imp 21544 89
subst 21545 282 208 4433 4433
mp 21341 21540 21546
mp 21331 4433 21547
intro 21548
gen 21549
mp 12173 21327 21550
intro 21551
dne 21552
intro 21553
intro 21554
gen 21555
gen 21556
gen 21557
gen 21558
gen 21559
gen 21560
mp 2362 21311 21561
intro 21562
imp 5619 89
all 21564
imp 21565 89
imp 332 21566
spec 2124 5 4433
spec 21567 1 21568
mp 332 21569 16915
imp 20960 89
imp 8021 89
all 21572
imp 21573 89
spec 21572 5 4433
imp 2309 8506
imp 2350 8536
all 21577
imp 6490 8563
all 21579
all 21580
spec 2320 127 4433
spec 21581 17 21582
spec 21578 5 21583
spec 21576 1 21584
mp 2116 21585 4433
mp 2316 21575 21586
intro 21587
mp 21574 4433 21588
intro 21589
gen 21590
mp 2118 4433 21591
intro 21592
dne 21593
mp 21571 4433 21594
intro 21595
gen 21596
mp 2121 21570 21597
intro 21598
dne 21599
mp 2329 4433 21600
intro 21601
imp 206 1549
* 5 0
+ 21604 1
= 21605 17
imp 21606 89
imp 466 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 332 21612
imp 21613 89
imp 21603 21614
imp 21615 89
spec 2327 0 4433
mp 21603 4433 17171
dne 16870
intro 21619
mp 21613 21618 21620
intro 21621
mp 21616 21617 21622
intro 21623
mp 2329 4433 21624
intro 21625
mp 207 21602 21626
intro 21627
dne 21628
gen 21629
gen 21630
mp 2331 21563 21631
intro 21632
spec 12891 17 12892
= 319 183
imp 21635 89
all 21636
imp 21637 89
imp 201 332
imp 21638 21639
spec 5252 208 5253
spec 21640 17 21641
spec 21316 1 21317
mp 112 21643 5585
mp 323 21642 21644
mp 510 21645 8346
mp 580 21634 21646
subst 1746 17 0 4433 6152
mp 20651 21647 21648
intro 21649
dne 21650
intro 21651
mp 1498 4433 21652
spec 2310 1 4433
mp 2116 21654 4433
intro 21655
intro 21656
mp 2313 21653 21657
intro 21658
intro 21659
gen 21660
gen 21661
gen 21662
gen 21663
mp 2321 21633 21664
intro 21665
+ 127 69
+ 0 70
= 21667 21668
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
spec 2208 1 4433
spec 2207 5 21676
+ 142 69
= 21678 21668
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
all 21683
imp 21684 89
+ 142 70
= 21667 21686
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
+ 142 163
+ 282 341
= 21694 21695
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
+ 282 163
+ 17 341
= 21703 21704
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
= 21694 21704
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21711 21718
imp 21702 21719
+ 282 2242
= 21721 2253
imp 21722 89
all 21723
imp 21724 89
imp 21725 89
all 21726
imp 21727 89
= 21721 2244
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
imp 2251 21735
imp 21728 21736
all 21737
spec 2240 1 4433
spec 2239 5 21739
spec 21738 17 21740
spec 21720 0 21741
+ 127 70
= 21678 21743
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
all 21748
imp 21749 89
= 2198 21695
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
imp 21711 21757
spec 2263 1 4433
spec 2262 17 21759
spec 21758 5 21760
= 70 282
imp 21762 89
all 21763
imp 21764 89
+ 282 5598
+ 17 1635
= 21766 21767
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
all 21772
imp 21773 89
imp 21774 21711
imp 21765 21775
= 341 599
imp 21777 89
all 21778
imp 21779 89
+ 127 6184
+ 17 2601
= 21781 21782
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
imp 21789 2251
imp 21780 21790
all 21791
spec 2273 1 4433
spec 2272 127 21793
spec 21792 17 21794
spec 21776 5 21795
mp 2283 4433 4433
intro 21797
intro 21798
mp 2285 4433 21799
intro 21800
dne 21801
mp 584 4433 4433
intro 21803
intro 21804
mp 2282 21802 21805
intro 21806
dne 21807
mp 584 21796 21808
mp 2219 21809 4433
mp 21750 21761 21810
mp 21693 21742 21811
spec 2276 1 4433
spec 2275 17 21813
mp 503 4433 4433
intro 21815
intro 21816
mp 2285 4433 21817
intro 21818
dne 21819
mp 503 21814 21820
mp 21685 21812 21821
mp 21675 21677 21822
mp 371 4433 21823
mp 584 4433 21808
imp 2444 503
imp 455 21826
all 21827
imp 21828 89
imp 21765 21829
imp 21830 89
imp 21831 89
imp 20123 21832
mp 21831 4433 4433
intro 21834
intro 21835
mp 21833 4433 21836
intro 21837
dne 21838
mp 21828 4433 4433
intro 21840
intro 21841
mp 21830 21839 21842
intro 21843
dne 21844
spec 21827 1 21845
+ 282 69
= 21847 21668
imp 21848 89
all 21849
imp 21850 89
imp 21851 89
all 21852
imp 21853 89
spec 2207 127 21676
= 21847 21686
imp 21856 89
all 21857
imp 21858 89
imp 21859 89
all 21860
imp 21861 89
+ 599 163
= 21863 21695
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
= 21863 21704
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21711 21877
imp 21870 21878
+ 606 2242
= 21880 2253
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
= 21880 2244
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 2251 21894
imp 21887 21895
all 21896
spec 2239 127 21739
spec 21897 17 21898
spec 21879 0 21899
+ 282 70
= 21678 21901
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
spec 21758 127 21760
= 70 599
imp 21910 89
all 21911
imp 21912 89
= 20859 21782
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
imp 21920 21711
imp 21913 21921
= 341 606
imp 21923 89
all 21924
imp 21925 89
+ 127 5872
+ 17 4050
= 21927 21928
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
all 21933
imp 21934 89
imp 21935 2251
imp 21926 21936
all 21937
spec 2272 142 21793
spec 21938 17 21939
spec 21922 127 21940
mp 455 21941 4433
+ 142 1635
= 21766 21943
imp 21944 89
all 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
+ 599 6184
= 21951 21782
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
+ 17 6184
+ 599 2601
= 21959 21960
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
imp 21958 21967
+ 17 5872
= 21969 20880
imp 21970 89
all 21971
imp 21972 89
imp 21973 89
all 21974
imp 21975 89
imp 21935 21976
all 21977
spec 2263 142 4433
spec 21978 127 21979
spec 21968 17 21980
mp 21950 21981 4433
mp 20856 21942 21982
mp 21908 21909 21983
mp 21862 21900 21984
mp 503 21814 4433
mp 21685 21985 21986
mp 21854 21855 21987
mp 584 21846 21988
mp 455 21989 4433
intro 21990
intro 21991
gen 21992
mp 2288 21825 21993
intro 21994
mp 2291 21824 21995
intro 21996
intro 21997
intro 21998
gen 21999
gen 22000
gen 22001
gen 22002
mp 2300 21666 22003
intro 22004
+ 0 1509
= 2243 22006
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
+ 17 20982
= 22014 2199
imp 22015 89
all 22016
imp 22017 89
spec 22011 0 4433
+ 5 10969
= 22020 21668
spec 22016 1 4433
= 22014 1
+ 0 163
= 1 22024
= 22024 1
+ 0 1460
spec 3 1460 4433
= 22024 2
refl 21668
law 22030
subst 22029 70 1460 20111 22031
subst 22026 22027 1460 22028 22032
subst 22025 21668 1460 22033 22031
subst 16918 1460 21668 22034 20111
subst 2351 70 21668 22035 16931
= 22014 25
refl 22020
law 22038
subst 22037 10969 0 10971 22039
subst 22023 6372 5 6378 22040
subst 22023 5 21668 22036 22041
mp 22021 22022 22042
intro 22043
mp 22018 22019 22044
intro 22045
mp 22013 4433 22046
intro 22047
gen 22048
mp 1007 4433 22049
intro 22050
dne 22051
intro 22052
gen 22053
gen 22054
mp 2277 22005 22055
intro 22056
+ 127 1635
= 20848 22058
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
+ 142 2601
= 20859 22066
imp 22067 89
all 22068
imp 22069 89
imp 22070 89
all 22071
imp 22072 89
+ 599 5872
+ 282 4050
= 22074 22075
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
all 22080
imp 22081 89
* 606 436
+ 282 22083
= 22084 22066
imp 22085 89
all 22086
imp 22087 89
spec 22080 69 4433
* 599 69
+ 142 22090
* 599 70
+ 127 22092
= 22091 22093
spec 22086 70 4433
= 22084 1
* 5694 5
+ 142 22097
* 5705 17
+ 282 22099
= 22100 1
+ 282 5694
= 22102 1
= 20848 1
+ 127 20324
* 5705 5
+ 142 22106
= 22107 1
* 1 13511
+ 22109 127
* 606 163
+ 142 22111
= 1 22112
= 22112 1
+ 127 22109
spec 12992 22109 12993
= 22112 143
= 22111 1
* 599 1460
* 606 15261
= 22120 1
* 1 5694
* 5 5705
= 22123 59
spec 16685 17 16686
refl 22122
law 22126
subst 22124 5694 13511 22125 22127
* 6165 17
* 845 1
* 5 2601
= 22130 22131
spec 85 599 15268
spec 22132 17 22133
* 1635 17
* 6184 127
= 22136 1139
spec 16685 1 16686
refl 22135
law 22139
subst 22137 1635 6165 22138 22140
= 1 22136
* 6184 1
* 606 59
= 22143 22144
* 5872 1
* 777 59
= 22146 22147
all 22148
spec 86 599 4433
spec 22149 1 22150
spec 22145 17 22151
subst 22142 22135 22119 22152 22140
subst 22121 22135 22129 22141 22153
subst 22121 22129 22122 22134 22154
subst 22121 22122 22109 22128 22155
= 22111 2601
refl 22092
law 22158
subst 22157 70 1460 20111 22159
subst 22118 22119 22109 22156 22160
refl 22093
law 22162
subst 22117 22092 22109 22161 22163
subst 22114 22115 22110 22116 22164
subst 22113 22093 22110 22165 22163
= 22107 143
= 22106 1
* 13511 1
* 13524 5
= 22170 1
* 17 6165
* 127 845
= 22173 1
* 1460 599
spec 20473 599 20474
* 70 599
* 163 606
= 22178 13502
refl 22177
law 22180
subst 22179 70 1460 20111 22181
= 1 22178
spec 15283 599 20485
subst 22183 22177 22172 22184 22181
subst 22174 22177 22175 22182 22185
subst 22174 22175 22109 22176 22186
* 17 1635
* 127 6184
= 22189 341
refl 22188
law 22191
subst 22190 1635 6165 22138 22192
* 13524 1
* 127 2601
= 22194 22195
spec 20483 599 20484
spec 22196 1 22197
subst 22171 22188 22172 22193 22198
subst 22171 22172 22109 22187 22199
= 22106 64
refl 20324
law 22202
subst 22201 5694 13511 22125 22203
subst 22168 22169 22109 22200 22204
refl 22105
law 22206
subst 22167 20324 22109 22205 22207
subst 22108 22115 22110 22116 22208
subst 22108 22110 22093 22166 22209
+ 142 64
= 20848 22211
= 1 5705
refl 5694
law 22214
subst 22213 5694 282 4433 22215
refl 2212
law 22217
subst 22212 282 5694 22216 22218
subst 22104 22105 22093 22210 22219
subst 22103 2212 22093 22220 4433
+ 282 1460
= 22100 22222
refl 22098
law 22224
subst 22223 5694 282 4433 22225
subst 22101 2211 22093 22221 22226
* 5 13511
+ 22228 142
= 1 22100
+ 142 22228
spec 12946 22228 12947
= 22100 1425
= 22099 1
* 13511 5
* 13524 17
= 22236 1
* 17 1018
* 17 606
* 127 22239
= 22240 1
* 8181 599
= 20464 20490
spec 15284 17 15285
spec 22243 599 22244
* 69 599
* 436 606
= 22247 13502
refl 22246
law 22249
subst 22248 69 8181 8187 22250
= 1 22247
= 1316 20453
spec 20483 5 20484
spec 22253 599 22254
subst 22252 22246 22238 22255 22250
subst 22241 22246 22242 22251 22256
subst 22241 22242 22228 22245 22257
* 17 5598
* 127 5650
= 22260 341
spec 16685 5 16686
refl 22259
law 22263
subst 22261 5598 1018 22262 22264
spec 22196 5 22197
subst 22237 22259 22238 22265 22266
subst 22237 22238 22228 22258 22267
= 22099 1460
refl 22097
law 22270
subst 22269 5694 13511 22125 22271
subst 22234 22235 22228 22268 22272
subst 22233 22097 22228 22273 22225
subst 22101 22231 22229 22232 22274
subst 22230 22098 22229 22275 22225
= 22084 1425
= 22083 1
* 599 8181
* 606 2464
= 22280 1
* 5 5694
* 17 5705
= 22283 70
refl 22282
law 22285
subst 22284 5694 13511 22125 22286
* 1018 17
* 22239 1
* 17 2601
= 22289 22290
spec 15284 599 15285
spec 22291 17 22292
* 5598 17
* 5650 127
= 22295 1139
refl 22294
law 22297
subst 22296 5598 1018 22262 22298
= 1 22295
* 5650 1
* 606 70
= 22301 22302
spec 22149 5 22150
spec 22303 17 22304
subst 22300 22294 22279 22305 22298
subst 22281 22294 22288 22299 22306
subst 22281 22288 22282 22293 22307
subst 22281 22282 22228 22287 22308
= 22083 2601
refl 22090
law 22311
subst 22310 69 8181 8187 22312
subst 22278 22279 22228 22309 22313
refl 22091
law 22315
subst 22277 22090 22228 22314 22316
subst 22096 22231 22229 22232 22317
subst 22096 22229 22098 22276 22318
subst 22096 22098 22093 22227 22319
mp 22094 22095 22320
intro 22321
mp 22088 22089 22322
intro 22323
mp 22082 4433 22324
intro 22325
gen 22326
mp 2215 4433 22327
intro 22328
dne 22329
mp 22073 4433 22330
intro 22331
gen 22332
mp 2218 4433 22333
intro 22334
dne 22335
mp 22065 4433 22336
intro 22337
gen 22338
mp 2267 4433 22339
intro 22340
dne 22341
intro 22342
intro 22343
gen 22344
gen 22345
gen 22346
gen 22347
mp 2274 22057 22348
intro 22349
spec 20854 1 4433
= 2244 2243
spec 20842 5 4433
+ 142 5629
= 1 22354
refl 2243
law 22356
subst 22355 2243 2244 4433 22357
mp 22352 22353 22358
intro 22359
mp 20844 22351 22360
intro 22361
mp 20856 4433 22362
intro 22363
gen 22364
mp 2247 4433 22365
intro 22366
dne 22367
mp 20847 4433 22368
intro 22369
gen 22370
mp 2250 4433 22371
intro 22372
dne 22373
intro 22374
gen 22375
gen 22376
gen 22377
mp 2264 22350 22378
intro 22379
= 21766 22058
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
= 21951 22066
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
+ 606 5872
= 22395 22075
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
+ 777 5991
+ 599 4612
= 22403 22404
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
all 22409
imp 22410 89
* 777 148
+ 606 22412
= 22413 22075
imp 22414 89
all 22415
imp 22416 89
spec 22409 150 4433
* 606 150
+ 599 22419
* 606 25
+ 142 22421
= 22420 22422
spec 22415 25 4433
= 22413 1
+ 599 5705
+ 22426 6184
+ 606 6218
* 777 17
+ 22428 22429
= 22430 1
+ 282 5650
+ 22432 6184
+ 599 5662
+ 22434 22429
= 22435 1
+ 20859 5650
+ 599 22429
+ 22438 5662
= 22439 1
+ 22066 5650
+ 282 5872
+ 22442 5662
= 22443 1
+ 22239 142
+ 13502 22445
* 777 150
+ 282 22447
= 1 22448
= 22448 1
+ 13502 22239
+ 142 22451
* 127 777
+ 1093 22453
+ 282 22454
= 22455 1
+ 142 22239
+ 13502 22457
+ 282 22453
+ 1093 22459
+ 1093 1
= 22460 22461
spec 12946 22239 12947
refl 22458
law 22464
subst 22462 22457 22445 22463 22465
+ 282 22461
+ 1093 1425
= 22467 22468
spec 12986 13502 12987
spec 22469 22239 22470
subst 22456 22458 22446 22466 22471
= 22448 1425
= 22447 1
* 606 42
* 777 7126
= 22476 1
+ 2601 5650
+ 5872 5662
= 22479 1
+ 13502 5650
+ 1093 5662
= 22482 22461
= 4050 14686
spec 66 606 4433
spec 22484 17 22485
refl 22481
law 22487
subst 22483 5650 22239 22486 22488
+ 1 5662
= 22479 22490
spec 22484 1 22485
refl 22478
law 22493
subst 22491 2601 13502 22492 22494
subst 22480 22481 22451 22489 22495
* 777 8
+ 5872 4050
= 22497 22498
* 810 8
+ 5991 4612
= 22500 22501
all 22502
spec 74 606 4433
spec 22503 1 22504
spec 22499 17 22505
subst 22477 22478 22451 22496 22506
= 22447 4050
spec 8290 1 8291
refl 22421
law 22510
subst 22508 25 42 22509 22511
subst 22474 22475 22451 22507 22512
refl 22422
law 22514
subst 22473 22421 22451 22513 22515
subst 22450 22452 22446 22472 22516
subst 22449 22422 22446 22517 22515
+ 13502 142
+ 22519 22239
+ 1093 282
+ 22521 22453
= 22522 1
+ 22521 1
= 22524 22468
* 17 810
+ 22526 5
+ 22527 1
+ 22526 8
= 22528 22529
all 22530
spec 23 13502 4433
spec 22531 142 22532
spec 22525 22239 22533
subst 22523 22458 22446 22466 22534
+ 22519 5650
+ 22521 5662
= 22537 22524
refl 22536
law 22539
subst 22538 5650 22239 22486 22540
= 22443 22490
= 22442 1
+ 142 13502
spec 12946 13502 12947
= 22442 1425
refl 22066
law 22547
subst 22546 2601 13502 22492 22548
subst 22543 22544 22519 22545 22549
refl 22441
law 22551
subst 22542 22066 22519 22550 22552
subst 22444 22536 22520 22541 22553
subst 22444 22520 22446 22535 22554
subst 22444 22446 22422 22518 22555
= 22439 22490
refl 22437
law 22558
subst 22557 20859 22066 4433 22559
subst 22440 22441 22422 22556 22560
+ 22239 282
+ 845 22562
= 1 22439
+ 845 282
+ 22565 22239
* 17 777
+ 22567 599
+ 22568 22453
= 22569 1
+ 282 22239
+ 845 22571
+ 599 22453
+ 22567 22573
+ 22567 1
= 22574 22575
spec 11698 22239 11699
refl 22572
law 22578
subst 22576 22571 22562 22577 22579
+ 22568 1
+ 22567 1584
= 22581 22582
* 127 810
+ 22584 5
+ 22585 1
+ 22584 8
= 22586 22587
all 22588
spec 23 845 4433
spec 22589 282 22590
spec 22583 22239 22591
subst 22570 22572 22563 22580 22592
+ 22565 5650
+ 22568 5662
= 22595 22581
refl 22594
law 22597
subst 22596 5650 22239 22486 22598
= 22438 1
+ 282 845
spec 11698 845 11699
= 22438 1584
spec 22484 5 22485
refl 20859
law 22605
subst 22603 6184 845 22604 22606
subst 22600 22601 22565 22602 22607
subst 22557 20859 22565 22608 22559
subst 22440 22594 22566 22599 22609
subst 22440 22566 22563 22593 22610
subst 22564 22437 22563 22611 22559
+ 22562 845
+ 22453 599
+ 22614 22567
= 22615 1
+ 22239 22565
+ 22453 22575
+ 22453 1
+ 22567 22619
= 22618 22620
* 142 810
+ 22622 8
+ 22622 1
+ 5 22624
= 22623 22625
all 22626
spec 34 22239 4433
spec 22627 845 22628
spec 22621 282 22629
+ 22239 22601
+ 599 22567
+ 22453 22632
= 22633 22619
refl 22631
law 22635
subst 22634 22601 22565 22602 22636
+ 22614 1
+ 22453 1584
= 22638 22639
+ 22622 5
+ 22641 1
= 22642 22623
all 22643
spec 23 22239 4433
spec 22644 282 22645
spec 22640 845 22646
subst 22616 22631 22617 22637 22647
subst 22616 22617 22563 22630 22648
+ 22562 6184
+ 22614 22429
= 22651 22638
refl 22650
law 22653
subst 22652 6184 845 22604 22654
+ 1 22429
= 22435 22656
= 22434 1
= 22434 1584
refl 22432
law 22660
subst 22659 5650 22239 22486 22661
subst 22658 22571 22562 22577 22662
refl 22433
law 22664
subst 22657 22432 22562 22663 22665
subst 22436 22650 22613 22655 22666
subst 22436 22613 22563 22649 22667
subst 22436 22563 22437 22612 22668
subst 22436 22437 22422 22561 22669
= 22430 22656
refl 22427
law 22672
subst 22671 22426 22432 4433 22673
subst 22431 22433 22422 22670 22674
+ 13524 599
+ 845 22676
= 1 22430
+ 22676 845
+ 13695 606
+ 22680 22567
= 22681 1
+ 845 599
+ 13524 22683
+ 13695 22575
+ 22567 13697
= 22685 22686
* 282 810
+ 22688 8
+ 22688 1
+ 5 22690
= 22689 22691
all 22692
spec 34 13524 4433
spec 22693 845 22694
spec 22687 599 22695
+ 599 845
+ 13524 22697
+ 606 22567
+ 13695 22699
= 22700 13697
spec 10512 845 10513
refl 22698
law 22703
subst 22701 22697 22683 22702 22704
+ 22680 1
+ 13695 2556
= 22706 22707
+ 22688 5
+ 22709 1
= 22710 22689
all 22711
spec 23 13524 4433
spec 22712 599 22713
spec 22708 845 22714
subst 22682 22698 22684 22705 22715
subst 22682 22684 22677 22696 22716
+ 22676 6184
+ 22680 22429
= 22719 22706
refl 22718
law 22721
subst 22720 6184 845 22604 22722
= 22428 1
+ 599 13524
spec 10512 13524 10513
= 22428 2556
spec 22484 127 22485
refl 22426
law 22729
subst 22727 5705 13524 22728 22730
subst 22724 22725 22676 22726 22731
subst 22671 22426 22676 22732 22673
subst 22431 22718 22679 22723 22733
subst 22431 22679 22677 22717 22734
subst 22678 22427 22677 22735 22673
+ 845 13524
+ 599 22737
+ 22567 13695
+ 606 22739
= 22740 1
+ 845 22725
+ 606 13695
+ 22567 22743
= 22744 22575
refl 22742
law 22746
subst 22745 22725 22676 22726 22747
+ 606 22575
+ 22567 2556
= 22749 22750
spec 13549 845 13550
spec 22751 13524 22752
subst 22741 22742 22677 22748 22753
= 22413 2556
= 22412 1
* 606 7126
* 777 7219
= 22758 1
+ 6184 5705
+ 22429 6218
= 22761 1
+ 845 5705
+ 22567 6218
= 22764 22575
refl 22763
law 22766
subst 22765 5705 13524 22728 22767
+ 1 6218
= 22761 22769
refl 22760
law 22771
subst 22770 6184 845 22604 22772
subst 22762 22763 22737 22768 22773
* 777 25
+ 22429 4050
= 22775 22776
spec 22503 5 22504
spec 22777 127 22778
subst 22759 22760 22737 22774 22779
= 22412 4050
spec 12992 5 12993
refl 22419
law 22783
subst 22781 150 7126 22782 22784
subst 22756 22757 22737 22780 22785
refl 22420
law 22787
subst 22755 22419 22737 22786 22788
subst 22425 22738 22677 22754 22789
subst 22425 22677 22427 22736 22790
subst 22425 22427 22422 22675 22791
mp 22423 22424 22792
intro 22793
mp 22417 22418 22794
intro 22795
mp 22411 4433 22796
intro 22797
gen 22798
mp 22069 4433 22799
intro 22800
dne 22801
mp 22402 4433 22802
intro 22803
gen 22804
mp 22072 4433 22805
intro 22806
dne 22807
mp 22394 4433 22808
intro 22809
gen 22810
mp 2215 4433 22811
intro 22812
dne 22813
mp 22387 4433 22814
intro 22815
gen 22816
mp 2218 4433 22817
intro 22818
dne 22819
intro 22820
intro 22821
gen 22822
gen 22823
gen 22824
gen 22825
mp 2241 22380 22826
intro 22827
+ 127 161
= 1509 22829
imp 22830 89
all 22831
imp 22832 89
= 1509 161
imp 22834 89
all 22835
imp 22836 89
= 1364 6266
imp 22838 89
all 22839
imp 22840 89
= 1364 142
imp 22842 89
all 22843
imp 22844 89
imp 22841 22845
imp 1368 22846
= 1635 18
imp 22848 89
all 22849
imp 22850 89
= 1635 17
imp 22852 89
all 22853
imp 22854 89
imp 22851 22855
imp 1678 22856
all 22857
spec 2196 127 4433
spec 22858 17 22859
spec 22847 163 22860
= 163 163
spec 22835 5 4433
refl 163
law 22864
mp 22862 22863 22865
intro 22866
mp 22837 22861 22867
= 341 2198
spec 22831 1 4433
= 1 22829
refl 2198
law 22872
subst 22871 2198 2199 4433 22873
+ 0 2242
= 1 22875
= 22875 1
+ 0 1139
spec 3 1139 4433
= 22875 2
refl 2199
law 22881
subst 22880 341 1139 19547 22882
subst 22877 22878 1139 22879 22883
subst 22876 2199 1139 22884 22882
subst 6667 1139 2199 22885 19547
subst 6667 2199 2198 22874 22886
mp 22869 22870 22887
intro 22888
mp 22833 22868 22889
mp 2268 4433 22890
intro 22891
gen 22892
mp 2202 4433 22893
intro 22894
dne 22895
mp 345 4433 22896
intro 22897
gen 22898
mp 2205 4433 22899
intro 22900
dne 22901
intro 22902
gen 22903
gen 22904
mp 2209 22828 22905
intro 22906
= 341 6154
imp 22908 89
all 22909
imp 22910 89
= 1509 17
imp 22912 89
all 22913
imp 22914 89
= 1509 18
imp 22916 89
all 22917
imp 22918 89
imp 22919 1513
imp 22915 22920
spec 16854 1 16855
spec 22921 5 22922
mp 1012 22923 4433
subst 1513 8 13 11722 4433
mp 22911 22924 22925
intro 22926
intro 22927
gen 22928
gen 22929
gen 22930
mp 2197 22907 22931
intro 22932
= 1509 2654
imp 22934 89
all 22935
= 1364 127
imp 22937 89
all 22938
imp 22939 89
+ 12343 1
= 22941 142
imp 22942 89
all 22943
imp 22944 89
spec 102 142 4433
subst 1678 0 17 21648 22946
intro 22947
= 128 0
imp 22949 89
all 22950
imp 22951 89
spec 2100 17 4433
+ 12924 1
+ 0 142
= 22954 22955
imp 22956 89
all 22957
imp 22958 89
+ 0 5
= 13728 22960
imp 22961 89
all 22962
imp 22963 89
= 143 0
imp 22965 89
all 22966
imp 22967 89
imp 22964 22968
= 12955 18
imp 22970 89
all 22971
imp 22972 89
imp 22973 16896
all 22974
spec 181 17 4433
spec 22975 0 22976
spec 22969 127 22977
= 22941 22955
imp 22979 89
all 22980
imp 22981 89
= 22954 12343
imp 22983 89
all 22984
imp 22985 89
= 12952 12346
imp 22987 89
all 22988
imp 22989 89
+ 12346 1
= 22991 5
imp 22992 89
all 22993
imp 22994 89
= 12952 5
imp 22996 89
all 22997
imp 22998 89
imp 22995 22999
imp 22990 23000
+ 0 127
+ 282 599
+ 23003 1
= 23004 17
imp 23005 89
all 23006
imp 23007 89
= 23004 5
imp 23009 89
all 23010
imp 23011 89
imp 123 23012
imp 23008 23013
all 23014
+ 17 127
spec 140 23016 4433
spec 23015 2654 23017
spec 23001 23002 23018
= 23016 2654
= 12924 1
imp 23021 22999
spec 125 23016 4433
spec 23022 2654 23023
spec 12992 17 12993
refl 2654
law 23026
subst 18325 2654 23016 23025 23027
mp 23020 23024 23028
mp 22986 23019 23029
= 143 22955
imp 23031 89
all 23032
imp 23033 89
= 22991 282
imp 23035 89
all 23036
imp 23037 89
imp 4661 22995
imp 23038 23039
+ 599 282
+ 23041 1
= 23042 17
imp 23043 89
all 23044
imp 23045 89
= 23042 5
imp 23047 89
all 23048
imp 23049 89
imp 123 23050
imp 23046 23051
all 23052
spec 140 2654 4433
spec 23053 127 23054
spec 23040 23002 23055
mp 22945 23056 4433
= 127 23002
imp 7221 4661
spec 125 127 4433
spec 23059 23002 23060
= 1 22955
spec 3 127 4433
refl 23002
law 23064
subst 23062 23002 127 23063 23065
mp 23058 23061 23066
mp 23034 23057 23067
mp 22982 23030 23068
mp 22959 22978 23069
mp 22952 22953 23070
mp 1314 22948 23071
intro 23072
= 5542 142
imp 23074 89
all 23075
imp 23076 89
= 22941 2210
imp 23078 89
all 23079
imp 23080 89
= 22991 5694
imp 23082 89
all 23083
imp 23084 89
= 6236 5
imp 23086 89
all 23087
imp 23088 89
imp 23089 22995
imp 23085 23090
spec 23053 1509 23054
spec 23091 127 23092
= 2654 1509
= 12343 1
imp 23095 22995
spec 125 2654 4433
spec 23096 1509 23097
= 1 2210
refl 1509
law 23100
subst 23099 1509 2654 4433 23101
mp 23094 23098 23102
mp 23081 23093 23103
= 5630 142
imp 23105 89
all 23106
imp 23107 89
= 5542 5629
imp 23109 89
all 23110
imp 23111 89
= 6236 5644
imp 23113 89
all 23114
imp 23115 89
imp 6659 23089
imp 23116 23117
= 6249 17
imp 23119 89
all 23120
imp 23121 89
imp 123 6253
imp 23122 23123
all 23124
spec 140 1509 4433
spec 23125 2242 23126
spec 23118 127 23127
= 1584 599
imp 23129 89
all 23130
imp 23131 89
= 6236 5598
imp 23133 89
all 23134
imp 23135 89
imp 123 23136
imp 23132 23137
= 2556 606
imp 23139 89
all 23140
imp 23141 89
= 5651 6184
imp 23143 89
all 23144
imp 23145 89
imp 123 23146
imp 23142 23147
all 23148
= 4004 127
imp 23150 89
all 23151
imp 23152 89
+ 22429 1
= 23154 163
imp 23155 89
all 23156
imp 23157 89
imp 123 23158
imp 23153 23159
all 23160
all 23161
spec 172 142 4433
spec 23162 142 23163
spec 23149 1 23164
spec 23138 5 23165
spec 107 142 4433
mp 7986 23166 23167
imp 375 367
spec 221 5 4433
spec 23169 1 23170
mp 215 23171 4433
mp 219 23168 23172
mp 23112 23128 23173
= 2242 127
= 5629 1
imp 23176 6659
spec 125 2242 4433
spec 23177 127 23178
mp 23175 23179 4433
mp 23108 23174 23180
mp 23077 23104 23181
mp 22945 23073 23182
mp 22940 4433 23183
intro 23184
= 1635 142
imp 23186 89
all 23187
imp 23188 89
spec 23187 1 4433
= 20840 12343
+ 1 5598
= 23192 3791
= 5598 142
imp 23193 23194
+ 1 5650
= 23196 13
= 5650 5
imp 23197 23198
all 23199
spec 46 1364 4433
spec 23200 127 23201
spec 23195 142 23202
= 21766 1
+ 5629 1364
+ 5644 5598
= 23206 1
* 282 25
* 599 150
= 23209 1
= 23209 1635
refl 23208
law 23212
subst 23211 25 5 4433 23213
subst 23210 2210 12343 4433 23214
= 1 23209
* 599 128
+ 5644 1635
= 23217 23218
spec 6187 17 6188
spec 23219 1 23220
subst 23216 23208 23205 23221 23213
subst 23207 23208 12343 23215 23222
= 21766 23192
= 1 5644
refl 5629
law 23226
subst 23225 5629 142 4433 23227
refl 20840
law 23229
subst 23224 142 5629 23228 23230
subst 23204 23205 12343 23223 23231
mp 23191 23203 23232
mp 22937 23190 23233
intro 23234
mp 23189 4433 23235
intro 23236
gen 23237
mp 122 4433 23238
intro 23239
dne 23240
mp 22940 4433 23241
intro 23242
mp 215 23185 23243
intro 23244
dne 23245
mp 22940 4433 23246
intro 23247
gen 23248
mp 22936 4433 23249
intro 23250
dne 23251
mp 22915 4433 23252
intro 23253
gen 23254
mp 344 4433 23255
intro 23256
dne 23257
intro 23258
intro 23259
gen 23260
gen 23261
gen 23262
mp 2192 22933 23263
intro 23264
mp 2167 4433 4433
intro 23266
intro 23267
mp 2169 4433 23268
intro 23269
dne 23270
mp 371 4433 4433
intro 23272
intro 23273
mp 2166 23271 23274
intro 23275
dne 23276
mp 371 4433 23277
mp 2169 4433 21817
intro 23279
dne 23280
mp 503 4433 23281
imp 584 503
imp 455 23283
all 23284
imp 23285 89
imp 16958 23286
imp 23287 89
imp 23288 89
imp 20123 23289
mp 23288 4433 4433
intro 23291
intro 23292
mp 23290 4433 23293
intro 23294
dne 23295
mp 23285 4433 4433
intro 23297
intro 23298
mp 23287 23296 23299
intro 23300
dne 23301
spec 23284 1 23302
mp 584 23303 4433
mp 503 23304 4433
intro 23305
intro 23306
gen 23307
mp 2173 23282 23308
intro 23309
mp 2176 23278 23310
intro 23311
intro 23312
gen 23313
gen 23314
gen 23315
mp 2183 23265 23316
intro 23317
imp 8477 89
imp 8519 89
all 23320
imp 23321 89
spec 23320 1 4433
imp 2309 8519
imp 2350 8549
all 23325
imp 6490 8575
all 23327
all 23328
spec 2142 127 4433
spec 23329 17 23330
spec 23326 5 23331
spec 23324 1 23332
mp 2116 23333 4433
mp 2138 23323 23334
intro 23335
mp 23322 4433 23336
intro 23337
gen 23338
mp 2118 4433 23339
intro 23340
dne 23341
mp 23319 4433 23342
intro 23343
gen 23344
mp 2121 21570 23345
intro 23346
dne 23347
mp 2159 4433 23348
intro 23349
imp 206 6750
+ 59 17
= 23352 17
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
imp 201 23357
imp 23358 89
imp 332 23359
imp 23360 89
imp 23351 23361
imp 23362 89
spec 2157 5 4433
intro 5212
mp 23351 4433 23365
mp 23360 23366 21620
intro 23367
mp 23363 23364 23368
intro 23369
mp 2159 4433 23370
intro 23371
mp 207 23350 23372
intro 23373
dne 23374
gen 23375
gen 23376
mp 2161 23318 23377
intro 23378
mp 2126 4433 21652
mp 510 4433 8346
spec 2129 5 4433
mp 2113 23382 8338
intro 23383
mp 2131 23381 23384
intro 23385
intro 23386
mp 2135 23380 23387
intro 23388
intro 23389
gen 23390
gen 23391
gen 23392
gen 23393
mp 2143 23379 23394
intro 23395
spec 425 1 4433
mp 332 23397 4433
imp 20954 89
all 23399
imp 23400 89
imp 4399 89
all 23402
imp 23403 89
subst 2003 5 208 4433 5212
+ 1856 5
= 23406 142
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
imp 5513 23411
imp 23412 89
imp 23413 89
all 23414
spec 403 1 4433
spec 402 17 23416
+ 10452 1
= 23418 282
imp 23419 89
imp 20637 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
= 7 650
imp 23429 89
all 23430
imp 23431 89
+ 655 1
= 23433 599
imp 23434 89
imp 23432 23435
imp 23436 89
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
all 23441
imp 23442 89
spec 23441 1 4433
imp 673 23408
imp 23445 89
spec 23423 5 4433
mp 673 4433 4433
mp 23407 23448 4433
intro 23449
mp 23446 23447 23450
intro 23451
mp 23425 23444 23452
intro 23453
mp 23443 4433 23454
intro 23455
gen 23456
mp 23409 4433 23457
intro 23458
dne 23459
intro 23460
mp 23410 4433 4433
intro 23462
intro 23463
mp 23412 4433 23464
intro 23465
dne 23466
mp 23410 23461 23467
intro 23468
mp 5513 4433 4433
intro 23470
intro 23471
mp 23412 4433 23472
intro 23473
dne 23474
mp 5513 23469 23475
intro 23476
mp 23413 23477 4433
mp 23428 4433 23478
intro 23479
gen 23480
mp 23415 23417 23481
intro 23482
dne 23483
subst 23404 208 5 23405 23484
mp 23401 4433 23485
intro 23486
gen 23487
mp 211 23398 23488
intro 23489
dne 23490
intro 23491
gen 23492
gen 23493
mp 2125 23396 23494
intro 23495
mp 102 4433 20428
spec 92 1 4433
mp 92 4433 23498
gen 17201
mp 2104 23499 23500
intro 23501
mp 2107 23497 23502
intro 23503
gen 23504
mp 2111 23496 23505
intro 23506
spec 229 1 4433
spec 228 0 23508
mp 2099 23509 4433
mp 112 23510 5585
intro 23511
gen 23512
mp 2101 23507 23513
intro 23514
imp 2632 2595
imp 23516 89
imp 23517 89
all 23518
imp 23519 89
imp 23520 2609
imp 23521 89
imp 23522 89
imp 2757 23523
imp 23524 89
imp 23525 89
imp 2618 23526
imp 23527 89
= 17 142
imp 3857 23529
imp 23528 23530
imp 14106 17095
imp 18545 23532
all 23533
all 23534
imp 5985 1431
imp 4751 14648
imp 23537 89
imp 23538 89
all 23539
imp 23540 89
imp 23541 14661
imp 23542 89
imp 23543 89
imp 23536 23544
imp 23545 89
imp 23546 89
imp 4718 23547
imp 23548 89
imp 8895 8998
imp 23550 89
imp 23551 89
all 23552
imp 23553 89
imp 23554 18143
imp 23555 89
imp 23556 89
imp 7825 23557
imp 23558 89
imp 23559 89
imp 4941 23560
imp 23561 89
imp 23562 1691
imp 23549 23563
all 23564
all 23565
all 23566
imp 4899 1624
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 1634 14763
imp 4908 23573
imp 23574 89
imp 23572 23575
imp 23576 89
imp 23577 89
imp 1591 23578
imp 23579 89
imp 23580 89
imp 4868 23581
imp 23582 89
imp 17572 1691
imp 23583 23584
all 23585
all 23586
all 23587
all 23588
spec 1698 282 4433
spec 23589 142 23590
spec 23567 5 23591
spec 23535 1 23592
spec 17126 127 23593
spec 23531 17 23594
mp 1690 23595 4433
mp 1651 23596 4433
mp 20994 4433 23597
intro 23598
gen 23599
mp 2088 4433 23600
intro 23601
dne 23602
intro 23603
gen 23604
intro 23605
gen 23606
gen 23607
gen 23608
gen 23609
mp 2096 23515 23610
intro 23611
imp 1855 89
all 23613
spec 1003 5 4433
imp 1967 89
all 23616
imp 23617 89
imp 1752 1993
imp 23619 1809
imp 23620 89
imp 23621 89
all 23622
spec 2038 1 4433
spec 2037 5 23624
imp 2898 3693
imp 23626 89
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
spec 23631 1 4433
imp 2042 1280
imp 23635 89
imp 23636 89
imp 262 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23645 23622
imp 23646 89
spec 1965 5 4433
mp 23645 4433 4433
mp 23621 23649 4433
intro 23650
mp 23647 23648 23651
intro 23652
mp 1967 23634 23653
intro 23654
mp 23633 4433 23655
intro 23656
gen 23657
mp 23623 23625 23658
intro 23659
dne 23660
mp 23618 4433 23661
intro 23662
gen 23663
mp 23614 23615 23664
intro 23665
dne 23666
gen 23667
gen 23668
mp 2086 23612 23669
intro 23670
imp 3614 89
imp 4292 1549
imp 15457 1499
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 1315 3054
imp 2002 23679
imp 23680 89
imp 23678 23681
imp 23682 89
imp 23683 89
imp 17007 23684
imp 23685 89
imp 23686 89
imp 23673 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 3614 23692
imp 23672 1549
imp 23694 89
imp 23693 23695
imp 23696 89
spec 2035 0 4433
mp 3614 4433 4433
intro 23699
dne 23700
intro 23701
mp 23693 4433 23702
mp 23694 23703 17171
intro 23704
mp 23697 23698 23705
intro 23706
mp 2037 4433 23707
intro 23708
imp 2028 89
all 23710
spec 1997 1 4433
spec 1996 5 23712
imp 1811 89
all 23714
imp 23715 89
spec 23714 1 4433
mp 2029 4433 5072
mp 2009 4433 4433
intro 23719
dne 23720
intro 23721
mp 2031 23718 23722
intro 23723
mp 2034 23717 23724
intro 23725
mp 23716 4433 23726
intro 23727
gen 23728
mp 23711 23713 23729
intro 23730
dne 23731
mp 2037 4433 23732
intro 23733
mp 23672 23709 23734
intro 23735
dne 23736
gen 23737
gen 23738
mp 2039 23671 23739
intro 23740
imp 16978 89
all 23742
imp 23743 89
spec 1997 5 4433
spec 23744 1 23745
imp 1738 89
all 23747
imp 23748 89
imp 2089 89
all 23750
imp 23751 89
spec 23750 5 4433
spec 1718 1 4433
mp 1525 23754 4433
intro 23755
mp 1720 23753 23756
intro 23757
mp 23752 4433 23758
intro 23759
gen 23760
mp 1992 4433 23761
intro 23762
dne 23763
mp 23749 4433 23764
intro 23765
gen 23766
mp 1995 23746 23767
intro 23768
dne 23769
gen 23770
gen 23771
mp 1998 23741 23772
intro 23773
imp 466 23744
all 23775
all 23776
imp 5513 23744
imp 1667 1499
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 1315 1679
imp 1633 23784
imp 23785 89
imp 23783 23786
imp 23787 89
imp 23788 89
imp 1498 23789
imp 23790 89
imp 23791 89
imp 1652 23792
imp 23793 89
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
all 23798
imp 23799 89
imp 466 23800
all 23801
spec 23802 208 4433
spec 23778 1 23803
mp 5509 23804 5553
gen 23805
intro 23806
all 23778
imp 23776 23808
all 23809
imp 5563 1996
all 23811
ind 23776
mp 23812 23813 5591
imp 1547 89
imp 1496 1549
imp 17021 1907
imp 23817 89
imp 23818 89
all 23819
imp 23820 89
imp 23821 2061
imp 23822 89
imp 23823 89
imp 23816 23824
imp 23825 89
imp 23826 89
imp 17006 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
spec 23742 0 4433
imp 1547 1549
imp 17176 1049
imp 23835 89
imp 23836 89
imp 262 23837
imp 23838 89
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
all 23843
imp 23844 89
= 64 5
imp 23846 89
imp 23845 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 207 1563
imp 1561 23853
imp 23854 89
imp 23852 23855
imp 23856 89
imp 23857 89
imp 21603 23858
imp 23859 89
imp 23860 89
imp 23834 23861
imp 23862 89
spec 23830 1 4433
mp 23834 4433 17171
imp 15446 306
imp 23866 89
imp 23867 89
imp 262 23868
imp 23869 89
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
all 23874
imp 23875 89
imp 56 89
imp 23876 23877
imp 23878 89
spec 23850 51 4433
spec 317 17 4433
mp 23876 4433 23881
mp 56 23882 14209
intro 23883
mp 23879 23880 23884
intro 23885
mp 23852 4433 23886
mp 23854 23887 17201
intro 23888
mp 23857 21618 23889
intro 23890
mp 23860 23865 23891
intro 23892
mp 23863 23864 23893
intro 23894
mp 23832 23833 23895
intro 23896
mp 23744 4433 23897
intro 23898
imp 1667 1701
imp 23900 89
imp 23901 89
all 23902
imp 23903 89
imp 1468 1679
imp 1633 23905
imp 23906 89
imp 23904 23907
imp 23908 89
imp 23909 89
imp 1722 23910
imp 23911 89
imp 23912 89
imp 1652 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
all 23919
imp 23920 89
imp 3790 89
all 23922
imp 23923 89
imp 510 23924
spec 23925 1 4433
+ 249 1
= 23927 17
imp 23928 89
all 23929
imp 23930 89
= 7 249
imp 23932 89
all 23933
imp 23934 89
= 6334 5
imp 23936 89
all 23937
imp 23938 89
imp 23939 201
imp 6342 23940
s 55
spec 5580 23942 5581
spec 23941 5 23943
= 208 23942
= 6 1
imp 23946 201
spec 125 208 4433
spec 23947 23942 23948
= 1 249
= 249 1
spec 15 1 4433
spec 14 51 23952
= 1 6365
= 6365 1
s 10918
= 6373 208
refl 23956
law 23958
subst 23957 10918 1 10927 23959
addS 1 0
law 23961
subst 23955 23956 208 23960 23962
refl 3469
law 23964
subst 23954 3469 208 23963 23965
= 249 208
refl 23942
law 23968
subst 23967 55 1 14209 23969
subst 23951 208 3469 23966 23970
subst 23951 3469 319 23953 23971
subst 23950 23942 319 23972 23969
subst 23946 3469 319 23953 23966
subst 23946 319 23942 23973 23974
mp 23945 23949 23975
mp 23935 23944 23976
= 23927 2242
imp 23978 89
all 23979
imp 23980 89
= 6334 5629
imp 23982 89
all 23983
imp 23984 89
imp 6649 23939
imp 23985 23986
= 6349 17
imp 23988 89
all 23989
imp 23990 89
imp 123 6353
imp 23991 23992
all 23993
spec 140 23942 4433
spec 23994 341 23995
spec 23987 5 23996
= 6334 2210
imp 23998 89
all 23999
imp 24000 89
imp 123 24001
imp 328 24002
imp 1329 24003
= 6334 5598
imp 24005 89
all 24006
imp 24007 89
imp 123 24008
imp 328 24009
imp 1633 24010
all 24011
spec 6454 127 6455
spec 24012 1 24013
spec 24004 1 24014
imp 1495 89
imp 4661 89
imp 24017 2345
spec 646 127 4433
spec 24018 51 24019
mp 24016 24020 4433
mp 1508 24015 24021
subst 6671 0 1 7055 6733
subst 2351 341 0 24023 20379
mp 1496 4433 24024
intro 24025
mp 206 24026 16912
intro 24027
mp 5183 16911 24028
mp 332 24022 24029
spec 107 1 4433
mp 107 24030 24031
mp 23981 23997 24032
spec 6668 5 6669
mp 1009 24034 4433
mp 5413 24033 24035
mp 23931 23977 24036
mp 466 23926 24037
imp 2809 89
all 24039
imp 24040 89
imp 18044 89
all 24042
imp 24043 89
imp 18105 89
all 24045
imp 24046 89
= 386 0
imp 4008 24048
imp 2554 24048
= 184 3479
imp 24051 89
all 24052
imp 24053 89
imp 24054 4026
all 24055
all 24056
s 1377
* 24058 5
s 24059
= 752 24060
imp 24061 89
all 24062
imp 24063 89
* 1 24060
+ 24065 127
= 17 24066
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
imp 24064 24071
imp 24072 89
imp 24073 89
imp 24057 24074
imp 24075 89
imp 24076 89
imp 262 24077
imp 24078 89
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
imp 24085 2759
imp 24086 89
imp 24087 89
all 24088
imp 24089 89
imp 24090 4058
imp 24091 89
imp 24092 89
imp 24050 24093
imp 24094 89
imp 24095 89
imp 24049 24096
imp 24097 89
imp 24098 89
all 24099
imp 24100 89
spec 24045 183 4433
= 183 0
imp 2560 24103
imp 1590 24103
imp 10826 2579
all 24106
all 24107
imp 24108 10846
imp 24109 89
imp 24110 89
imp 262 24111
imp 24112 89
imp 24113 89
all 24114
imp 24115 89
imp 24116 89
all 24117
imp 24118 89
= 1460 282
imp 24120 89
imp 24119 24121
imp 24122 89
imp 24123 89
all 24124
imp 24125 89
imp 1634 2606
imp 2542 24127
imp 24128 89
imp 24126 24129
imp 24130 89
imp 24131 89
imp 24105 24132
imp 24133 89
imp 24134 89
imp 24104 24135
imp 24136 89
spec 24099 5 4433
mp 2560 4433 4433
intro 24139
dne 24140
intro 24141
mp 24104 4433 24142
mp 1590 4433 4433
intro 24144
dne 24145
intro 24146
mp 24105 4433 24147
imp 15471 1608
all 24149
all 24150
s 22584
+ 24152 1
= 24153 15477
imp 24154 89
all 24155
imp 24156 89
+ 15482 22584
= 17 24158
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
imp 24157 24163
imp 24164 89
imp 24165 89
imp 24151 24166
imp 24167 89
imp 24168 89
imp 262 24169
imp 24170 89
imp 24171 89
all 24172
imp 24173 89
imp 24174 89
all 24175
imp 24176 89
* 6165 5
= 24178 142
imp 24179 89
imp 24177 24180
imp 24181 89
spec 24124 6165 4433
* 127 1330
s 24184
+ 24185 1
= 24186 10832
imp 24187 89
all 24188
imp 24189 89
+ 10837 24184
= 17 24191
imp 24192 89
all 24193
imp 24194 89
imp 24195 89
imp 24190 24196
imp 24197 89
imp 24198 89
imp 24108 24199
imp 24200 89
imp 24201 89
imp 262 24202
imp 24203 89
imp 24204 89
all 24205
imp 24206 89
imp 24207 89
all 24208
imp 24209 89
imp 2632 24210
imp 880 4026
all 24212
all 24213
* 127 1592
s 24215
+ 24216 1
= 24217 889
imp 24218 89
all 24219
imp 24220 89
+ 894 24215
= 17 24222
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
imp 24221 24227
imp 24228 89
imp 24229 89
imp 24214 24230
imp 24231 89
imp 24232 89
imp 262 24233
imp 24234 89
imp 24235 89
all 24236
imp 24237 89
imp 24238 89
all 24239
imp 24240 89
imp 14604 24241
all 24242
spec 917 599 4433
spec 24243 17 24244
spec 24211 1 24245
mp 1667 24246 4433
mp 24177 4433 24247
* 845 17
= 24249 1
* 599 64
* 606 8181
= 24252 1
= 24252 2601
refl 24251
law 24255
subst 24254 64 127 4433 24256
subst 24253 5644 142 4433 24257
* 1 1018
= 1 24252
* 1 5598
* 5 5650
= 24262 59
refl 24261
law 24264
subst 24263 5598 1018 22262 24265
spec 22132 5 22133
* 1635 5
* 6184 17
= 24269 1460
refl 24268
law 24271
subst 24270 1635 6165 22138 24272
= 1 24269
spec 22145 5 22151
subst 24274 24268 24251 24275 24272
subst 24253 24268 24178 24273 24276
subst 24253 24178 24261 24267 24277
subst 24253 24261 24259 24266 24278
subst 24260 24251 24259 24279 24256
subst 24250 24261 24259 24266 24267
subst 24250 24259 24251 24280 24281
subst 24250 24251 142 24258 24282
mp 24179 24248 24283
intro 24284
mp 24182 24183 24285
intro 24286
mp 24126 4433 24287
= 2601 0
subst 1897 127 0 4433 11648
mul0 599
law 24291
subst 24289 0 127 24290 24292
= 1 5660
refl 5644
law 24295
subst 24294 5644 142 4433 24296
subst 11067 5644 0 24293 24297
mp 1590 4433 24298
intro 24299
mp 1468 6459 24300
intro 24301
intro 24302
mp 24128 24288 24303
intro 24304
mp 24131 24148 24305
intro 24306
mp 24134 24143 24307
intro 24308
mp 24137 24138 24309
intro 24310
mp 24101 24102 24311
intro 24312
intro 24313
mp 1361 4433 4433
intro 24315
intro 24316
mp 23779 4433 24317
intro 24318
dne 24319
mp 1361 24314 24320
intro 24321
mp 1667 4433 4433
intro 24323
intro 24324
mp 23779 4433 24325
intro 24326
dne 24327
mp 1667 24322 24328
intro 24329
mp 23780 24330 4433
mp 24047 4433 24331
intro 24332
gen 24333
mp 23782 4433 24334
intro 24335
dne 24336
intro 24337
mp 23785 4433 4433
intro 24339
intro 24340
mp 23787 4433 24341
intro 24342
dne 24343
mp 23785 24338 24344
intro 24345
mp 23783 4433 4433
intro 24347
intro 24348
mp 23787 4433 24349
intro 24350
dne 24351
mp 23783 24346 24352
intro 24353
mp 23788 4433 4433
intro 24355
intro 24356
mp 23790 4433 24357
intro 24358
dne 24359
mp 23788 24354 24360
intro 24361
mp 1498 4433 4433
intro 24363
intro 24364
mp 23790 4433 24365
intro 24366
dne 24367
mp 1498 24362 24368
intro 24369
mp 23791 4433 4433
intro 24371
intro 24372
mp 23793 4433 24373
intro 24374
dne 24375
mp 23791 24370 24376
intro 24377
mp 1652 4433 4433
intro 24379
intro 24380
mp 23793 4433 24381
intro 24382
dne 24383
mp 1652 24378 24384
intro 24385
mp 23794 24386 4433
mp 24044 4433 24387
intro 24388
gen 24389
mp 23796 4433 24390
intro 24391
dne 24392
mp 24041 4433 24393
intro 24394
gen 24395
mp 23799 24038 24396
intro 24397
dne 24398
mp 23921 4433 24399
intro 24400
gen 24401
mp 1011 4433 24402
intro 24403
dne 24404
mp 23744 4433 24405
intro 24406
mp 1563 23899 24407
intro 24408
dne 24409
mp 23744 4433 24410
intro 24411
mp 206 4433 4433
intro 24413
dne 24414
intro 24415
intro 24416
mp 23854 23887 24417
intro 24418
mp 23857 21618 24419
intro 24420
mp 23860 23865 24421
intro 24422
mp 23863 23864 24423
intro 24424
mp 23832 23833 24425
intro 24426
mp 23744 4433 24427
intro 24428
mp 207 24412 24429
intro 24430
dne 24431
mp 23744 4433 24432
intro 24433
imp 722 3607
imp 1508 24435
spec 15016 17 15017
spec 24436 51 24437
mp 1561 24438 4433
mp 1547 24439 4433
mp 15006 15007 24440
intro 24441
dne 24442
intro 24443
intro 24444
mp 23854 23887 24445
intro 24446
mp 23857 21618 24447
intro 24448
mp 23860 23865 24449
intro 24450
mp 23863 23864 24451
intro 24452
mp 23832 23833 24453
intro 24454
mp 23744 4433 24455
intro 24456
mp 23815 24434 24457
intro 24458
dne 24459
intro 24460
imp 2304 23924
spec 24462 1 4433
mp 510 24463 6782
intro 24464
gen 24465
mp 23802 24461 24466
intro 24467
gen 24468
intro 24469
gen 24470
mp 23810 23814 24471
mp 23777 23807 24472
gen 24473
mp 1998 23774 24474
intro 24475
* 648 17
+ 24477 1
= 24478 163
imp 24479 89
all 24480
imp 24481 89
= 1979 24477
imp 24483 89
all 24484
imp 24485 89
* 650 127
= 1221 24487
imp 24488 89
all 24489
imp 24490 89
+ 24487 1
= 24492 5
imp 24493 89
all 24494
imp 24495 89
= 1221 5
imp 24497 89
all 24498
imp 24499 89
imp 24496 24500
imp 24491 24501
s 7777
+ 24503 1
= 24504 17
imp 24505 89
all 24506
imp 24507 89
= 24504 5
imp 24509 89
all 24510
imp 24511 89
imp 123 24512
imp 24508 24513
all 24514
s 163
spec 140 24516 4433
spec 24515 10452 24517
spec 24502 70 24518
+ 161 51
+ 24520 1
= 24521 24477
imp 24522 89
all 24523
imp 24524 89
= 1979 24520
imp 24526 89
all 24527
imp 24528 89
+ 1219 51
= 1221 24530
imp 24531 89
all 24532
imp 24533 89
+ 24530 1
= 24535 5
imp 24536 89
all 24537
imp 24538 89
imp 24539 24500
imp 24534 24540
+ 163 51
spec 24515 24542 24517
spec 24541 10452 24543
= 24516 24542
= 1978 1
imp 24546 24500
spec 125 24516 4433
spec 24547 24542 24548
+ 51 15261
= 1 24520
= 24520 1
+ 15261 51
+ 2459 1
+ 1 2459
= 24554 24555
spec 15 15261 4433
spec 24556 51 24557
= 24520 3469
spec 15728 5 15729
refl 24542
law 24561
subst 24559 163 15261 24560 24562
subst 24552 24553 24550 24558 24563
subst 24551 24542 24550 24564 24562
s 15261
+ 2459 51
= 1 24567
= 24567 1
+ 15261 0
s 24570
+ 2459 0
s 24572
= 24573 208
add0 15261
law 24575
refl 24571
law 24577
subst 24574 24570 15261 24576 24578
addS 15261 0
law 24580
subst 24569 24571 24566 24579 24581
refl 24553
law 24583
subst 24568 24553 24566 24582 24584
= 1978 208
refl 24516
law 24587
subst 24586 163 15261 24560 24588
subst 24546 24566 24553 24585 24589
subst 24546 24553 24550 24558 24590
subst 24546 24550 24542 24565 24591
mp 24545 24549 24592
mp 24529 24544 24593
+ 161 17
+ 24595 1
= 24596 24477
imp 24597 89
all 24598
imp 24599 89
= 24521 24595
imp 24601 89
all 24602
imp 24603 89
+ 1219 127
= 24535 24605
imp 24606 89
all 24607
imp 24608 89
+ 24605 1
= 24610 5
imp 24611 89
all 24612
imp 24613 89
imp 24614 24539
imp 24609 24615
+ 7777 51
+ 24617 1
= 24618 17
imp 24619 89
all 24620
imp 24621 89
= 24618 5
imp 24623 89
all 24624
imp 24625 89
imp 123 24626
imp 24622 24627
all 24628
+ 163 5
spec 140 24542 4433
spec 24629 24630 24631
spec 24616 10452 24632
= 162 161
imp 24634 89
all 24635
imp 24636 89
= 7954 1219
imp 24638 89
all 24639
imp 24640 89
+ 1219 5
= 24535 24642
imp 24643 89
all 24644
imp 24645 89
imp 332 24646
imp 24641 24647
+ 7777 1
= 24649 7777
imp 24650 89
all 24651
imp 24652 89
+ 7777 17
+ 24654 1
= 24655 7778
imp 24656 89
all 24657
imp 24658 89
imp 123 24659
imp 24653 24660
all 24661
= 7784 127
imp 24663 89
all 24664
imp 24665 89
+ 7780 1
= 24667 150
imp 24668 89
all 24669
imp 24670 89
imp 123 24671
imp 24666 24672
all 24673
all 24674
spec 159 163 4433
spec 24675 163 24676
spec 24662 51 24677
spec 24648 5 24678
spec 107 163 4433
mp 24637 24679 24680
mp 328 24681 4433
mp 24604 24633 24682
= 24630 10452
= 24595 1
imp 24685 24614
spec 125 24630 4433
spec 24686 10452 24687
+ 5 15261
= 1 24477
= 24477 1
* 12970 5
* 12932 17
= 24693 1
+ 248 163
+ 6332 161
= 24696 1
+ 5 163
+ 17 161
= 24699 25
refl 24698
law 24701
subst 24700 163 15261 24560 24702
+ 1 161
= 24696 24704
refl 24695
law 24706
subst 24705 248 5 6389 24707
subst 24697 24698 24689 24703 24708
* 12932 1
+ 55 1509
= 24710 24711
spec 6609 127 6610
spec 24712 5 24713
subst 24694 24695 24689 24709 24714
= 24477 1460
= 1 12921
= 12921 1
= 16728 208
refl 13647
law 24720
subst 24719 13646 127 20987 24721
addS 127 0
law 24723
subst 24718 13647 386 24722 24724
refl 12762
law 24726
subst 24717 12762 386 24725 24727
subst 8175 12762 12970 12994 24728
refl 10452
law 24730
subst 24716 386 12970 24729 24731
subst 24691 24692 24689 24715 24732
subst 24690 10452 24689 24733 24731
+ 15261 5
spec 24556 5 24557
= 24595 42
refl 24630
law 24738
subst 24737 163 15261 24560 24739
subst 24685 24735 24689 24736 24740
subst 24685 24689 10452 24734 24741
mp 24684 24688 24742
mp 24600 24683 24743
mp 24525 24594 24744
mp 24486 24519 24745
= 24492 2242
imp 24747 89
all 24748
imp 24749 89
imp 136 24750
imp 8427 24751
* 876 17
+ 24753 1
= 24754 2210
imp 24755 89
all 24756
imp 24757 89
imp 123 24758
imp 8437 24759
all 24760
+ 17289 1
= 24762 163
imp 24763 89
all 24764
imp 24765 89
imp 123 24766
imp 8450 24767
all 24768
all 24769
spec 172 386 4433
spec 24770 17 24771
spec 24761 5 24772
spec 24752 1 24773
mp 1977 24774 4433
mp 123 24775 4433
mp 24482 24746 24776
intro 24777
intro 24778
intro 24779
gen 24780
gen 24781
gen 24782
gen 24783
mp 1990 24476 24784
intro 24785
imp 2898 3010
imp 24787 89
imp 24788 89
all 24789
imp 10754 7221
imp 17268 24791
imp 17384 119
imp 8607 24793
all 24794
spec 1816 1 4433
spec 1815 142 24796
spec 24795 127 24797
spec 24792 17 24798
imp 17247 1907
imp 24800 89
imp 24801 89
all 24802
imp 24803 89
imp 24804 3151
imp 24805 89
imp 24806 89
imp 5770 24807
imp 24808 89
imp 24809 89
imp 6546 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
imp 2833 24815
imp 24816 17266
imp 24817 89
imp 2870 19395
imp 24819 89
imp 24820 89
imp 262 24821
imp 24822 89
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
= 3330 4511
imp 24830 89
all 24831
imp 24832 89
+ 4516 282
= 17 24834
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
imp 24833 24839
imp 24840 89
imp 24841 89
imp 4508 24842
imp 24843 89
imp 24844 89
imp 262 24845
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
imp 5318 2351
imp 24853 24854
= 649 4676
imp 24856 89
all 24857
imp 24858 89
+ 4681 142
= 17 24860
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
imp 24859 24865
imp 24866 89
imp 24867 89
imp 4673 24868
imp 24869 89
imp 24870 89
imp 262 24871
imp 24872 89
imp 24873 89
all 24874
imp 24875 89
imp 24876 89
all 24877
imp 24878 89
imp 5908 119
imp 24879 24880
all 24881
spec 1881 282 4433
spec 24882 5 24883
spec 24855 1 24884
mp 24829 24885 4433
mp 2898 24886 4433
subst 24818 5 1 24887 4433
mp 2946 24799 24888
mp 3009 24889 4433
intro 24890
mp 3009 4433 4433
intro 24892
intro 24893
mp 24787 4433 24894
intro 24895
dne 24896
mp 3009 24891 24897
intro 24898
mp 24787 4433 17838
intro 24900
dne 24901
mp 2898 24899 24902
intro 24903
mp 24788 24904 4433
mp 15906 4433 24905
intro 24906
gen 24907
mp 24790 4433 24908
intro 24909
dne 24910
intro 24911
mp 1933 4433 4433
intro 24913
intro 24914
mp 1935 4433 24915
intro 24916
dne 24917
mp 1933 24912 24918
intro 24919
mp 1896 4433 4433
intro 24921
intro 24922
mp 1935 4433 24923
intro 24924
dne 24925
mp 1896 24920 24926
intro 24927
mp 1936 24928 4433
mp 37 4433 24929
intro 24930
gen 24931
mp 1938 4433 24932
intro 24933
dne 24934
intro 24935
intro 24936
gen 24937
gen 24938
gen 24939
gen 24940
mp 1973 24786 24941
intro 24942
= 649 15477
imp 24944 89
all 24945
imp 24946 89
+ 15482 142
= 17 24948
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
imp 24947 24953
imp 24954 89
imp 24955 89
imp 17878 24956
imp 24957 89
imp 24958 89
imp 262 24959
imp 24960 89
imp 24961 89
all 24962
imp 24963 89
imp 24964 89
all 24965
imp 24966 89
imp 17889 119
imp 24967 24968
all 24969
all 24970
imp 1881 24971
all 24972
all 6873
ind 1881
spec 1829 5 4433
mp 6870 24976 4433
subst 2351 51 1 17870 24977
intro 24978
intro 24979
gen 24980
gen 24981
mp 24974 24975 24982
= 17 391
imp 24984 89
imp 2053 24985
imp 24986 89
imp 24987 89
all 24988
= 5 658
imp 24990 89
imp 1896 24991
imp 24992 89
imp 24993 89
all 24994
imp 24995 89
imp 10857 24996
spec 1865 17 4433
spec 24997 5 24998
mp 24967 24999 4433
= 17 658
imp 25001 89
imp 1896 25002
imp 25003 89
imp 25004 89
all 25005
= 649 10832
imp 25007 89
all 25008
imp 25009 89
+ 10837 142
= 17 25011
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
imp 25010 25016
imp 25017 89
imp 25018 89
imp 10829 25019
imp 25020 89
imp 25021 89
imp 262 25022
imp 25023 89
imp 25024 89
all 25025
imp 25026 89
imp 25027 89
all 25028
imp 25029 89
imp 24054 939
all 25031
all 25032
imp 25033 24074
imp 25034 89
imp 25035 89
imp 262 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
all 25042
imp 25043 89
* 650 1
= 5 25045
imp 25046 89
imp 2898 25047
imp 25048 89
imp 25049 89
all 25050
imp 25051 89
imp 25044 25052
spec 1865 127 4433
spec 25053 5 25054
mp 25030 25055 4433
* 650 17
= 25057 1
mp 25001 4433 4433
intro 25059
intro 25060
mp 25003 4433 25061
intro 25062
dne 25063
subst 1746 17 658 25064 6152
= 25057 25045
= 3330 2873
imp 25067 89
all 25068
imp 25069 89
+ 2878 282
= 17 25071
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
imp 25070 25076
imp 25077 89
imp 25078 89
imp 2870 25079
imp 25080 89
imp 25081 89
imp 262 25082
imp 25083 89
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
all 25088
imp 25089 89
imp 2898 2351
imp 25090 25091
imp 5318 119
imp 17671 25093
all 25094
spec 25095 5 4433
spec 25092 1 25096
= 127 655
imp 25098 89
imp 3771 25099
intro 10759
intro 25101
mp 25100 4433 25102
intro 25103
dne 25104
mp 3771 25097 25105
mp 25003 4433 24923
intro 25107
dne 25108
mp 1896 25106 25109
refl 655
law 25111
subst 25066 5 1 25110 25112
subst 25058 658 17 25065 25113
mp 25098 4433 4433
intro 25115
intro 25116
mp 25100 4433 25117
intro 25118
dne 25119
subst 7221 655 17 25114 25120
mp 15906 4433 25121
intro 25122
gen 25123
mp 25006 25056 25124
intro 25125
dne 25126
mp 37 4433 25127
intro 25128
gen 25129
mp 24989 25000 25130
intro 25131
dne 25132
intro 25133
intro 25134
gen 25135
gen 25136
intro 25137
gen 25138
mp 24973 24983 25139
mp 1882 24943 25140
intro 25141
imp 24989 89
= 127 658
imp 25144 89
imp 1896 25145
imp 25146 89
imp 25147 89
all 25148
imp 25149 89
s 25057
= 7 25151
imp 25152 89
all 25153
imp 25154 89
* 1 25151
+ 25156 5
= 127 25157
imp 25158 89
all 25159
imp 25160 89
imp 25161 89
imp 25155 25162
imp 25163 89
imp 25164 89
all 25165
= 282 274
imp 25167 89
all 25168
imp 25169 89
imp 25170 89
imp 272 25171
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
all 25176
spec 423 5 4433
spec 25177 1 25178
spec 421 127 25179
= 142 25045
imp 25181 89
imp 2898 25182
imp 25183 89
imp 25184 89
all 25185
imp 25186 89
spec 25185 1 4433
= 142 255
imp 25189 89
all 25190
imp 25191 89
imp 25192 89
imp 253 25193
imp 25194 89
= 599 274
imp 25196 89
all 25197
imp 25198 89
imp 25199 89
imp 272 25200
imp 25201 89
= 599 931
imp 25203 89
all 25204
imp 25205 89
imp 25206 89
imp 930 25207
imp 25208 89
imp 25202 25209
imp 1261 25210
all 25211
all 25212
= 184 1266
imp 25214 89
all 25215
imp 25216 89
+ 1271 17
= 142 25218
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
imp 25195 25229
imp 25230 89
imp 25231 89
all 25232
imp 25233 89
spec 1894 17 4433
= 247 6333
imp 25236 89
all 25237
imp 25238 89
* 1 6333
+ 25240 51
= 127 25241
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
imp 25239 25246
imp 25247 89
* 286 142
s 25249
= 926 25250
imp 25251 89
all 25252
imp 25253 89
* 1 25250
+ 25255 924
= 282 25256
imp 25257 89
all 25258
imp 25259 89
imp 25260 89
imp 25254 25261
imp 25262 89
imp 834 25263
imp 1092 25264
all 25265
all 25266
imp 25267 25165
imp 25268 89
imp 25269 89
imp 25248 25270
imp 25271 89
spec 25232 5 4433
mp 25248 4433 4433
= 752 2871
imp 25275 89
all 25276
imp 25277 89
= 7 471
imp 25279 89
all 25280
imp 25281 89
* 1 471
+ 25283 5
= 599 25284
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
imp 25282 25289
imp 25290 89
+ 10453 1
s 386
* 25293 282
s 25294
= 25292 25295
imp 25296 89
all 25297
imp 25298 89
* 1 25295
+ 25300 10452
= 599 25301
imp 25302 89
all 25303
imp 25304 89
imp 25305 89
imp 25299 25306
imp 25307 89
imp 25291 25308
imp 25278 25309
* 286 599
s 25311
= 926 25312
imp 25313 89
all 25314
imp 25315 89
* 1 25312
+ 25317 924
= 606 25318
imp 25319 89
all 25320
imp 25321 89
imp 25322 89
imp 25316 25323
imp 25324 89
imp 615 25325
imp 24054 25326
all 25327
spec 25328 5 4433
spec 25310 1 25329
= 2556 1377
imp 25331 89
all 25332
imp 25333 89
imp 15011 5577
imp 12459 25335
spec 6328 599 6329
spec 25336 876 25337
mp 1092 25338 4433
spec 117 599 4433
mp 25334 25339 25340
mp 15471 25330 25341
mp 834 25342 4433
intro 25343
intro 25344
gen 25345
gen 25346
mp 25267 4433 25347
mp 25164 25348 4433
intro 25349
mp 25269 25274 25350
intro 25351
mp 25272 25273 25352
intro 25353
mp 25234 25235 25354
intro 25355
mp 1896 4433 25356
+ 1113 1
* 15475 17
s 25359
= 25358 25360
imp 25361 89
all 25362
imp 25363 89
* 1 25360
+ 25365 1112
= 127 25366
imp 25367 89
all 25368
imp 25369 89
imp 25370 89
imp 25364 25371
imp 25372 89
= 649 25360
imp 25374 89
all 25375
imp 25376 89
+ 25365 142
= 127 25378
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
imp 25377 25383
imp 25384 89
* 10830 127
s 25386
= 3330 25387
imp 25388 89
all 25389
imp 25390 89
* 1 25387
+ 25392 282
= 142 25393
imp 25394 89
all 25395
imp 25396 89
imp 25397 89
imp 25391 25398
imp 25399 89
= 7 25387
imp 25401 89
all 25402
imp 25403 89
+ 25392 5
= 142 25405
imp 25406 89
all 25407
imp 25408 89
imp 25409 89
imp 25404 25410
imp 25411 89
imp 25412 7221
imp 25400 25413
* 24058 142
s 25415
= 184 25416
imp 25417 89
all 25418
imp 25419 89
* 1 25416
+ 25421 17
= 282 25422
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 25420 25427
imp 25428 89
= 7 25416
imp 25430 89
all 25431
imp 25432 89
+ 25421 5
= 282 25434
imp 25435 89
all 25436
imp 25437 89
imp 25438 89
imp 25433 25439
imp 25440 89
imp 25441 119
imp 25429 25442
all 25443
= 184 471
imp 25445 89
all 25446
imp 25447 89
+ 25283 17
= 599 25449
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
imp 25448 25454
imp 25455 89
imp 25291 119
imp 25456 25457
all 25458
all 25459
= 606 549
imp 25461 89
all 25462
imp 25463 89
imp 25464 89
imp 547 25465
imp 25466 89
= 606 704
imp 25468 89
all 25469
imp 25470 89
imp 25471 89
imp 703 25472
imp 25473 89
imp 25474 119
imp 25467 25475
all 25476
all 25477
all 25478
spec 717 17 4433
spec 25479 5 25480
spec 25460 648 25481
spec 25444 127 25482
spec 25414 658 25483
mp 25385 25484 4433
* 876 127
s 25486
= 7 25487
imp 25488 89
all 25489
imp 25490 89
* 1 25487
+ 25492 5
= 142 25493
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
imp 25491 25498
imp 25499 89
+ 1266 1
= 25501 25387
imp 25502 89
all 25503
imp 25504 89
+ 25392 1265
= 142 25506
imp 25507 89
all 25508
imp 25509 89
imp 25510 89
imp 25505 25511
imp 25512 89
imp 25500 25513
imp 16016 25514
imp 15471 25264
all 25516
spec 25517 142 4433
spec 25515 1 25518
mp 16012 25519 16033
mp 25164 25520 4433
mp 25373 25485 25521
mp 25144 25357 25522
intro 25523
mp 25147 25188 25524
intro 25525
mp 25187 4433 25526
intro 25527
gen 25528
mp 25166 25180 25529
intro 25530
dne 25531
intro 25532
mp 1076 4433 4433
intro 25534
intro 25535
mp 1831 4433 25536
intro 25537
dne 25538
mp 1076 25533 25539
intro 25540
mp 970 4433 4433
intro 25542
intro 25543
mp 1831 4433 25544
intro 25545
dne 25546
mp 970 25541 25547
intro 25548
mp 1832 4433 4433
intro 25550
intro 25551
mp 1834 4433 25552
intro 25553
dne 25554
mp 1832 25549 25555
intro 25556
mp 262 4433 4433
intro 25558
intro 25559
mp 1834 4433 25560
intro 25561
dne 25562
mp 262 25557 25563
intro 25564
mp 1835 25565 4433
mp 25150 4433 25566
intro 25567
gen 25568
mp 1837 4433 25569
intro 25570
dne 25571
mp 25143 4433 25572
intro 25573
gen 25574
mp 1840 4433 25575
intro 25576
dne 25577
intro 25578
gen 25579
gen 25580
mp 1866 25142 25581
intro 25582
= 5 51
= 17 51
= 649 6333
imp 25586 89
all 25587
imp 25588 89
+ 25240 142
= 127 25590
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 25589 25595
imp 25596 89
= 7 6333
imp 25598 89
all 25599
imp 25600 89
+ 25240 5
= 127 25602
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
imp 25601 25607
imp 25608 89
imp 25609 17956
imp 25597 25610
= 184 6344
imp 25612 89
all 25613
imp 25614 89
* 1 6344
+ 25616 17
= 142 25617
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
imp 25615 25622
imp 25623 89
= 7 6344
imp 25625 89
all 25626
imp 25627 89
+ 25616 5
= 142 25629
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
imp 25628 25634
imp 25635 89
imp 25636 119
imp 25624 25637
all 25638
= 599 549
imp 25640 89
all 25641
imp 25642 89
imp 25643 89
imp 547 25644
imp 25645 89
= 599 704
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
imp 703 25651
imp 25652 89
imp 25653 119
imp 25646 25654
all 25655
all 25656
all 25657
spec 717 5 4433
spec 25658 1 25659
spec 715 0 25660
spec 25639 17 25661
spec 25611 51 25662
mp 1048 25663 4433
mp 262 25664 4433
intro 25665
mp 1048 4433 4433
intro 25667
intro 25668
mp 1818 4433 25669
intro 25670
dne 25671
mp 1048 25666 25672
intro 25673
mp 942 4433 4433
intro 25675
intro 25676
mp 1818 4433 25677
intro 25678
dne 25679
mp 942 25674 25680
intro 25681
mp 1819 4433 4433
intro 25683
intro 25684
mp 1821 4433 25685
intro 25686
dne 25687
mp 1819 25682 25688
intro 25689
mp 1821 4433 25560
intro 25691
dne 25692
mp 262 25690 25693
intro 25694
mp 1822 25695 4433
mp 25585 4433 25696
intro 25697
gen 25698
mp 1824 4433 25699
intro 25700
dne 25701
mp 25584 4433 25702
intro 25703
gen 25704
mp 1827 4433 25705
intro 25706
dne 25707
intro 25708
gen 25709
mp 1830 25583 25710
intro 25711
mp 1808 4433 4433
intro 25713
intro 25714
mp 1810 4433 25715
intro 25716
dne 25717
mp 1786 25718 4433
subst 3608 1 0 25719 6730
mp 1787 4433 4433
intro 25721
intro 25722
mp 1789 4433 25723
intro 25724
dne 25725
mp 1786 25726 4433
subst 2351 0 1 25720 25727
mp 119 4433 25728
intro 25729
imp 1404 2759
imp 25731 89
imp 25732 89
all 25733
imp 25734 89
imp 2555 1369
imp 1329 25736
imp 25737 89
imp 25735 25738
imp 25739 89
imp 25740 89
imp 2562 25741
imp 25742 89
imp 25743 89
imp 1904 25744
imp 25745 89
imp 25746 89
all 25747
imp 25748 89
imp 1360 2759
imp 25750 89
imp 25751 89
all 25752
imp 25753 89
imp 25754 25738
imp 25755 89
imp 25756 89
imp 3380 25757
imp 25758 89
imp 25759 89
imp 1721 25760
imp 25761 89
imp 25762 89
all 25763
imp 25764 89
imp 25765 2351
imp 25749 25766
imp 3671 4601
imp 25768 89
imp 25769 89
all 25770
imp 25771 89
imp 4611 1679
imp 1633 25773
imp 25774 89
imp 25772 25775
imp 25776 89
imp 25777 89
imp 14519 25778
imp 25779 89
imp 25780 89
imp 3657 25781
imp 25782 89
imp 25783 89
all 25784
imp 25785 89
imp 1667 4601
imp 25787 89
imp 25788 89
all 25789
imp 25790 89
imp 25791 25775
imp 25792 89
imp 25793 89
imp 5853 25794
imp 25795 89
imp 25796 89
imp 1652 25797
imp 25798 89
imp 25799 89
all 25800
imp 25801 89
imp 25802 119
imp 25786 25803
all 25804
imp 2793 1701
imp 25806 89
imp 25807 89
all 25808
imp 25809 89
imp 25810 3908
imp 25811 89
imp 25812 89
imp 1722 25813
imp 25814 89
imp 25815 89
imp 2779 25816
imp 25817 89
imp 25818 89
all 25819
imp 25820 89
imp 25821 119
imp 3919 25822
all 25823
all 25824
spec 1743 17 4433
spec 25825 127 25826
spec 25805 5 25827
spec 25767 1 25828
mp 1785 4433 4433
intro 25830
intro 25831
mp 1789 4433 25832
intro 25833
dne 25834
mp 1752 25835 4433
mp 1784 25829 25836
mp 1807 4433 4433
intro 25838
intro 25839
mp 1810 4433 25840
intro 25841
dne 25842
mp 1752 25843 4433
mp 1806 25837 25844
mp 119 4433 25845
intro 25846
mp 1786 25730 25847
intro 25848
dne 25849
intro 25850
intro 25851
gen 25852
gen 25853
gen 25854
gen 25855
mp 1817 25712 25856
intro 25857
imp 3671 1669
imp 25859 89
imp 25860 89
all 25861
imp 25862 89
imp 25863 1682
imp 25864 89
imp 25865 89
imp 1754 25866
imp 25867 89
imp 25868 89
imp 3657 25869
imp 25870 89
imp 25871 89
all 25872
imp 1622 24121
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
imp 22855 89
imp 1634 25879
imp 1633 25880
imp 25881 89
imp 25878 25882
imp 25883 89
imp 25884 89
imp 1591 25885
imp 25886 89
imp 25887 89
imp 1589 25888
imp 25889 89
imp 2593 2759
imp 25891 89
imp 25892 89
all 25893
imp 25894 89
imp 25895 2767
imp 25896 89
imp 25897 89
imp 2562 25898
imp 25899 89
imp 25900 89
imp 2561 25901
imp 25902 89
= 142 127
imp 25903 25904
imp 17094 25905
= 3261 606
imp 25907 89
imp 9787 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
= 4050 142
imp 25914 89
all 25915
imp 25916 89
imp 25917 89
imp 4611 25918
imp 4049 25919
imp 25920 89
imp 25913 25921
imp 25922 89
imp 25923 89
imp 4555 25924
imp 25925 89
imp 25926 89
imp 9773 25927
imp 25928 89
imp 14046 21171
imp 25929 25930
all 25931
imp 9867 14569
imp 25933 89
imp 25934 89
all 25935
imp 25936 89
imp 25937 14582
imp 25938 89
imp 25939 89
imp 8802 25940
imp 25941 89
imp 25942 89
imp 9853 25943
imp 25944 89
imp 14106 21186
imp 25945 25946
all 25947
all 25948
spec 23567 127 23591
spec 25949 5 25950
spec 25932 17 25951
spec 25906 1 25952
mp 25890 25953 4433
mp 25871 25954 4433
mp 15906 4433 25955
intro 25956
gen 25957
mp 25873 4433 25958
intro 25959
dne 25960
mp 37 4433 25961
intro 25962
gen 25963
mp 1719 4433 25964
intro 25965
dne 25966
intro 25967
intro 25968
gen 25969
gen 25970
gen 25971
gen 25972
mp 1744 25858 25973
intro 25974
imp 1588 89
= 8 282
imp 25977 89
all 25978
imp 25979 89
imp 25980 7221
imp 4661 25981
spec 229 127 4433
spec 25982 5 25983
imp 1622 2444
all 25985
imp 25986 1410
imp 1410 25986
imp 25988 89
imp 25987 25989
imp 1667 1668
all 25991
imp 2632 2758
all 25993
imp 3531 2826
all 25995
imp 25996 21355
imp 21355 25996
imp 25998 89
imp 25997 25999
imp 26000 89
imp 2642 26001
imp 25994 26002
imp 2555 26003
imp 2542 26004
imp 4157 4600
all 26006
imp 9787 2546
all 26008
= 1584 17
imp 26010 89
all 26011
imp 26012 89
imp 26009 26013
imp 26013 26009
imp 26015 89
imp 26014 26016
imp 26017 89
imp 4055 26018
imp 26007 26019
imp 4611 26020
imp 4049 26021
all 26022
imp 8733 1361
all 26024
imp 9867 584
all 26026
= 2556 17
imp 26028 89
all 26029
imp 26030 89
imp 26027 26031
imp 26031 26027
imp 26033 89
imp 26032 26034
imp 26035 89
imp 4617 26036
imp 26025 26037
imp 1315 26038
imp 4610 26039
all 26040
all 26041
imp 8895 1361
all 26043
imp 4751 584
all 26045
imp 26046 1410
imp 1410 26046
imp 26048 89
imp 26047 26049
imp 26050 89
imp 4769 26051
imp 26044 26052
imp 1315 26053
imp 4762 26054
all 26055
all 26056
all 26057
spec 1423 282 4433
spec 26058 127 26059
spec 26042 142 26060
spec 26023 5 26061
spec 26005 1 26062
= 2556 5
imp 26064 89
all 26065
imp 26066 89
imp 26067 89
imp 26068 5597
spec 646 282 4433
spec 26069 51 26070
mp 25976 26071 4433
mp 1633 26063 26072
mp 1634 26073 4433
imp 2775 25994
imp 14046 26007
all 26076
imp 8733 1499
imp 26078 89
imp 26079 89
all 26080
imp 26081 89
imp 1315 4617
imp 4610 26083
imp 26084 89
imp 26082 26085
imp 26086 89
imp 26087 89
imp 1498 26088
imp 26089 89
imp 26090 89
imp 4796 26091
imp 26092 89
imp 26093 26025
all 26094
all 26095
spec 1530 282 4433
spec 26096 142 26097
spec 26077 5 26098
spec 26075 1 26099
mp 1690 26100 4433
mp 25992 26074 26101
imp 2775 2766
imp 14046 14037
all 26104
imp 26093 26084
all 26106
all 26107
spec 1535 282 4433
spec 26108 142 26109
spec 26105 5 26110
spec 26103 1 26111
mp 1690 26112 4433
mp 1633 26113 26072
mp 1634 26114 4433
mp 1679 26102 26115
mp 25987 4433 4433
intro 26117
intro 26118
mp 25990 26116 26119
intro 26120
dne 26121
imp 3857 25996
imp 4157 2546
all 26124
imp 14046 26125
all 26126
imp 8733 584
all 26128
imp 26093 26129
all 26130
all 26131
spec 1542 282 4433
spec 26132 142 26133
spec 26127 127 26134
spec 26123 17 26135
mp 1651 26136 4433
mp 25986 26122 26137
mp 1410 25984 26138
imp 1667 2444
all 26140
imp 26141 20539
imp 20539 26141
imp 26143 89
imp 26142 26144
imp 1622 1623
all 26146
imp 3531 2758
all 26148
imp 2632 2826
all 26150
imp 26151 21351
imp 21351 26151
imp 26153 89
imp 26152 26154
imp 26155 89
imp 2642 26156
imp 26149 26157
imp 2555 26158
imp 2542 26159
imp 6699 2546
all 26161
imp 26162 1410
imp 1410 26162
imp 26164 89
imp 26163 26165
imp 26166 89
imp 4055 26167
imp 26007 26168
imp 4611 26169
imp 4049 26170
all 26171
imp 5741 584
all 26173
imp 26174 16896
imp 16896 26174
imp 26176 89
imp 26175 26177
imp 26178 89
imp 4617 26179
imp 26025 26180
imp 1315 26181
imp 4610 26182
all 26183
all 26184
spec 26058 5 26059
spec 26185 142 26186
spec 26172 127 26187
spec 26160 17 26188
mp 1633 26189 26072
mp 1634 26190 4433
imp 3857 26149
spec 26077 127 26098
spec 26192 17 26193
mp 1651 26194 4433
mp 26147 26191 26195
imp 3857 2766
spec 26105 127 26110
spec 26197 17 26198
mp 1651 26199 4433
mp 1633 26200 26072
mp 1634 26201 4433
mp 1640 26196 26202
mp 26142 4433 4433
intro 26204
intro 26205
mp 26145 26203 26206
intro 26207
dne 26208
imp 2775 26151
spec 26127 5 26134
spec 26210 1 26211
mp 1690 26212 4433
mp 26141 26209 26213
mp 20539 26139 26214
mp 1691 4433 26215
intro 26216
imp 1667 1552
imp 26218 89
imp 26219 89
all 26220
imp 26221 89
imp 1562 1679
imp 1633 26223
imp 26224 89
imp 26222 26225
imp 26226 89
imp 26227 89
imp 1550 26228
imp 26229 89
imp 26230 89
imp 1652 26231
imp 26232 89
imp 1549 1314
imp 2632 1552
imp 26235 89
imp 26236 89
all 26237
imp 26238 89
imp 1562 2642
imp 2542 26240
imp 26241 89
imp 26239 26242
imp 26243 89
imp 26244 89
imp 26234 26245
imp 26246 89
imp 26247 89
imp 2618 26248
imp 26249 89
imp 26250 1314
imp 4157 1552
imp 26252 89
imp 26253 89
all 26254
imp 26255 89
imp 1562 4055
imp 4049 26257
imp 26258 89
imp 26256 26259
imp 26260 89
imp 26261 89
imp 1550 26262
imp 26263 89
imp 26264 89
imp 4140 26265
imp 26266 89
imp 26267 1496
all 26268
spec 1577 282 4433
spec 26269 5 26270
spec 26251 1 26271
imp 206 1314
= 1460 5
imp 26274 89
imp 2632 26275
imp 26276 89
imp 26277 89
all 26278
imp 26279 89
imp 207 2606
imp 2542 26281
imp 26282 89
imp 26280 26283
imp 26284 89
imp 26285 89
imp 26273 26286
imp 26287 89
imp 26288 89
imp 2618 26289
imp 26290 89
subst 26291 142 0 4433 4433
mp 26233 26272 26292
subst 2003 5 0 26293 5212
imp 1549 1431
imp 20422 89
imp 1622 26296
imp 26297 89
imp 26298 89
all 26299
imp 26300 89
imp 1562 1640
imp 1633 26302
imp 26303 89
imp 26301 26304
imp 26305 89
imp 26306 89
imp 26295 26307
imp 26308 89
imp 26309 89
imp 1589 26310
imp 26311 89
imp 1549 1590
imp 3531 1552
imp 26314 89
imp 26315 89
all 26316
imp 26317 89
imp 26318 26242
imp 26319 89
imp 26320 89
imp 26313 26321
imp 26322 89
imp 26323 89
imp 3517 26324
imp 26325 89
imp 26326 1590
spec 26269 127 26270
spec 26327 17 26328
imp 206 1590
= 3261 5
imp 26331 89
imp 3531 26332
imp 26333 89
imp 26334 89
all 26335
imp 26336 89
imp 207 14991
imp 2542 26338
imp 26339 89
imp 26337 26340
imp 26341 89
imp 26342 89
imp 26330 26343
imp 26344 89
imp 26345 89
imp 3517 26346
imp 26347 89
subst 26348 142 0 4433 4433
mp 26312 26329 26349
subst 7221 0 5 26294 26350
mp 1691 4433 26351
intro 26352
mp 1634 26217 26353
intro 26354
dne 26355
mp 1691 4433 26356
intro 26357
imp 2775 2618
imp 14046 4140
all 26360
imp 26093 4796
all 26362
all 26363
spec 1582 282 4433
spec 26364 142 26365
spec 26361 5 26366
spec 26359 1 26367
mp 1690 26368 4433
mp 1588 26369 4433
subst 2003 5 0 26370 5212
imp 3857 3517
spec 26361 127 26366
spec 26372 17 26373
mp 1651 26374 4433
mp 1588 26375 4433
subst 7221 0 5 26371 26376
mp 1691 4433 26377
intro 26378
mp 25976 26358 26379
intro 26380
dne 26381
intro 26382
intro 26383
gen 26384
gen 26385
gen 26386
gen 26387
gen 26388
gen 26389
mp 1699 25975 26390
intro 26391
mp 1495 4433 4433
intro 26393
mp 1516 4433 4433
intro 26395
intro 26396
mp 1518 4433 26397
intro 26398
dne 26399
mp 1516 26394 26400
intro 26401
mp 1504 4433 4433
intro 26403
intro 26404
mp 1518 4433 26405
intro 26406
dne 26407
mp 1504 26402 26408
intro 26409
mp 1519 4433 4433
intro 26411
intro 26412
mp 1521 4433 26413
intro 26414
dne 26415
mp 1519 26410 26416
intro 26417
mp 1521 4433 24365
intro 26419
dne 26420
mp 1498 26418 26421
intro 26422
mp 1522 4433 4433
intro 26424
intro 26425
mp 1524 4433 26426
intro 26427
dne 26428
mp 1522 26423 26429
intro 26430
mp 1497 4433 4433
intro 26432
intro 26433
mp 1524 4433 26434
intro 26435
dne 26436
mp 1497 26431 26437
intro 26438
mp 1525 26439 4433
intro 26440
intro 26441
gen 26442
gen 26443
gen 26444
gen 26445
mp 1583 26392 26446
intro 26447
mp 1549 4433 5267
intro 26449
mp 1565 4433 4433
intro 26451
intro 26452
mp 1567 4433 26453
intro 26454
dne 26455
mp 1565 26450 26456
intro 26457
mp 1557 4433 4433
intro 26459
intro 26460
mp 1567 4433 26461
intro 26462
dne 26463
mp 1557 26458 26464
intro 26465
mp 1568 4433 4433
intro 26467
intro 26468
mp 1570 4433 26469
intro 26470
dne 26471
mp 1568 26466 26472
intro 26473
mp 1550 4433 4433
intro 26475
intro 26476
mp 1570 4433 26477
intro 26478
dne 26479
mp 1550 26474 26480
intro 26481
mp 1571 4433 4433
intro 26483
intro 26484
mp 1573 4433 26485
intro 26486
dne 26487
mp 1571 26482 26488
intro 26489
mp 1548 4433 4433
intro 26491
intro 26492
mp 1573 4433 26493
intro 26494
dne 26495
mp 1548 26490 26496
intro 26497
mp 1574 26498 4433
intro 26499
gen 26500
gen 26501
gen 26502
mp 1578 26448 26503
intro 26504
spec 582 5 4433
imp 1459 1461
imp 1651 26507
imp 3531 2595
imp 26509 89
imp 26510 89
all 26511
imp 26512 89
imp 26513 2609
imp 26514 89
imp 26515 89
imp 3844 26516
imp 26517 89
imp 26518 89
imp 3517 26519
imp 26520 89
imp 1622 1668
imp 26521 26522
all 26523
imp 2793 2758
imp 14542 26525
all 26526
all 26527
imp 5333 1462
imp 26529 89
imp 26530 89
all 26531
imp 26532 89
= 4612 17
imp 26534 89
all 26535
imp 26536 89
imp 26537 89
imp 1468 26538
imp 4610 26539
imp 26540 89
imp 26533 26541
imp 26542 89
imp 26543 89
imp 1432 26544
imp 26545 89
imp 26546 89
imp 5319 26547
imp 26548 89
imp 4157 1361
imp 26549 26550
all 26551
all 26552
all 26553
spec 1490 142 4433
spec 26554 127 26555
spec 26528 17 26556
spec 26524 5 26557
spec 26508 1 26558
mp 1484 26559 4433
mp 1305 26560 4433
mp 1361 26506 26561
intro 26562
intro 26563
gen 26564
intro 26565
gen 26566
gen 26567
gen 26568
gen 26569
mp 1543 26505 26570
intro 26571
mp 1508 4433 4433
mp 1315 26573 4433
intro 26574
mp 1516 26575 26400
intro 26576
mp 1504 26577 26408
intro 26578
mp 1519 26579 26416
intro 26580
mp 1498 26581 26421
intro 26582
mp 1522 26583 26429
intro 26584
mp 1497 26585 26437
intro 26586
mp 1525 26587 4433
intro 26588
intro 26589
intro 26590
gen 26591
gen 26592
gen 26593
gen 26594
mp 1536 26572 26595
intro 26596
intro 26561
gen 26598
intro 26599
gen 26600
gen 26601
gen 26602
gen 26603
mp 1531 26597 26604
intro 26605
= 8181 142
imp 1435 1280
imp 26608 89
imp 26609 89
imp 262 26610
imp 26611 89
imp 26612 89
all 26613
imp 26614 89
imp 26615 89
all 26616
imp 26617 89
imp 1611 3760
imp 26619 89
imp 26620 89
imp 262 26621
imp 26622 89
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
all 26627
imp 26628 89
imp 1622 119
imp 26629 26630
imp 3520 19395
imp 26632 89
imp 26633 89
imp 262 26634
imp 26635 89
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
all 26640
imp 26641 89
imp 3531 119
imp 26642 26643
all 26644
imp 4146 1163
imp 26646 89
imp 26647 89
imp 262 26648
imp 26649 89
imp 26650 89
all 26651
imp 26652 89
imp 26653 89
all 26654
imp 26655 89
imp 4157 119
imp 26656 26657
all 26658
all 26659
spec 1179 282 4433
spec 26660 127 26661
spec 26645 1 26662
spec 26631 5 26663
mp 1459 26664 4433
mp 26618 26665 4433
subst 1623 1 5 26666 4433
intro 26667
mp 1461 4433 4433
intro 26669
intro 26670
mp 1463 4433 26671
intro 26672
dne 26673
mp 1461 26668 26674
intro 26675
mp 1459 4433 4433
intro 26677
intro 26678
mp 1463 4433 26679
intro 26680
dne 26681
mp 1459 26676 26682
intro 26683
mp 1464 26684 4433
mp 26607 4433 26685
intro 26686
gen 26687
mp 1466 4433 26688
intro 26689
dne 26690
intro 26691
mp 1475 4433 4433
intro 26693
intro 26694
mp 1477 4433 26695
intro 26696
dne 26697
mp 1475 26692 26698
intro 26699
mp 1467 4433 4433
intro 26701
intro 26702
mp 1477 4433 26703
intro 26704
dne 26705
mp 1467 26700 26706
intro 26707
mp 1478 4433 4433
intro 26709
intro 26710
mp 1480 4433 26711
intro 26712
dne 26713
mp 1478 26708 26714
intro 26715
mp 1432 4433 4433
intro 26717
intro 26718
mp 1480 4433 26719
intro 26720
dne 26721
mp 1432 26716 26722
intro 26723
mp 1481 4433 4433
intro 26725
intro 26726
mp 1483 4433 26727
intro 26728
dne 26729
mp 1481 26724 26730
intro 26731
mp 1430 4433 4433
intro 26733
intro 26734
mp 1483 4433 26735
intro 26736
dne 26737
mp 1430 26732 26738
intro 26739
mp 1484 26740 4433
intro 26741
intro 26742
gen 26743
gen 26744
gen 26745
gen 26746
gen 26747
mp 1491 26606 26748
intro 26749
imp 1360 89
all 26751
imp 770 1608
all 26753
all 26754
imp 26755 864
imp 26756 89
imp 26757 89
imp 262 26758
imp 26759 89
imp 26760 89
all 26761
imp 26762 89
imp 26763 89
all 26764
imp 26765 89
imp 26766 89
all 26767
imp 26768 89
spec 922 142 4433
spec 26769 5 26770
imp 2921 89
all 26772
imp 770 2579
all 26774
all 26775
imp 26776 864
imp 26777 89
imp 26778 89
imp 262 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
imp 26784 89
all 26785
imp 26786 89
imp 26787 89
all 26788
imp 26789 89
spec 922 282 4433
spec 26790 142 26791
= 22289 282
imp 26793 89
all 26794
imp 26795 89
= 22289 2464
imp 26797 89
all 26798
imp 26799 89
* 22453 1
= 26801 163
imp 26802 89
all 26803
imp 26804 89
imp 26805 4054
imp 1315 26806
* 161 1
= 26808 2242
imp 26809 89
all 26810
imp 26811 89
imp 26812 1008
imp 1468 26813
all 26814
spec 1324 5 4433
spec 26815 599 26816
spec 26807 17 26817
subst 20421 8181 142 4433 20426
subst 11067 8181 0 20424 26819
mp 1590 4433 26820
intro 26821
mp 1913 26818 26822
= 26801 5
imp 26824 89
all 26825
imp 26826 89
subst 26827 142 8181 26819 4433
mp 26800 26823 26828
mp 17082 4433 26829
intro 26830
= 22289 5
imp 26832 89
all 26833
imp 26834 89
= 26801 17
imp 26836 89
all 26837
imp 26838 89
imp 1008 26827
imp 26839 26840
* 22622 1
= 26842 17
imp 26843 89
all 26844
imp 26845 89
= 26842 5
imp 26847 89
all 26848
imp 26849 89
imp 1008 26850
imp 26846 26851
all 26852
spec 1016 1018 4433
spec 26853 1 26854
spec 26841 142 26855
imp 10826 1608
all 26857
all 26858
s 22622
+ 26860 1
= 26861 10832
imp 26862 89
all 26863
imp 26864 89
+ 10837 22622
= 17 26866
imp 26867 89
all 26868
imp 26869 89
imp 26870 89
imp 26865 26871
imp 26872 89
imp 26873 89
imp 26859 26874
imp 26875 89
imp 26876 89
imp 262 26877
imp 26878 89
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
all 26883
imp 26884 89
= 649 599
imp 26886 89
all 26887
imp 26888 89
imp 24054 2579
all 26890
all 26891
* 282 1330
s 26893
+ 26894 1
= 26895 24060
imp 26896 89
all 26897
imp 26898 89
+ 24065 26893
= 17 26900
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
imp 26899 26905
imp 26906 89
imp 26907 89
imp 26892 26908
imp 26909 89
imp 26910 89
imp 262 26911
imp 26912 89
imp 26913 89
all 26914
imp 26915 89
imp 26916 89
all 26917
imp 26918 89
imp 17247 26827
imp 26919 26920
imp 16008 26921
= 3707 777
imp 26923 89
all 26924
imp 26925 89
imp 2957 4026
all 26927
all 26928
= 649 2963
imp 26930 89
all 26931
imp 26932 89
+ 2968 142
= 17 26934
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
imp 26933 26939
imp 26940 89
imp 26941 89
imp 26929 26942
imp 26943 89
imp 26944 89
imp 262 26945
imp 26946 89
imp 26947 89
all 26948
imp 26949 89
imp 26950 89
all 26951
imp 26952 89
imp 4670 4026
all 26954
all 26955
imp 26956 5897
imp 26957 89
imp 26958 89
imp 262 26959
imp 26960 89
imp 26961 89
all 26962
imp 26963 89
imp 26964 89
all 26965
imp 26966 89
imp 26967 1008
imp 26953 26968
imp 26926 26969
all 26970
imp 11172 4572
all 26972
all 26973
= 649 11178
imp 26975 89
all 26976
imp 26977 89
+ 11183 142
= 17 26979
imp 26980 89
all 26981
imp 26982 89
imp 26983 89
imp 26978 26984
imp 26985 89
imp 26986 89
imp 26974 26987
imp 26988 89
imp 26989 89
imp 262 26990
imp 26991 89
imp 26992 89
all 26993
imp 26994 89
imp 26995 89
all 26996
imp 26997 89
imp 8733 1008
imp 26998 26999
imp 8450 27000
all 27001
all 27002
imp 5368 1280
imp 27004 89
imp 27005 89
imp 262 27006
imp 27007 89
imp 27008 89
all 27009
imp 27010 89
imp 27011 89
all 27012
imp 27013 89
imp 8895 1008
imp 27014 27015
imp 147 27016
all 27017
all 27018
all 27019
spec 1312 599 4433
spec 27020 386 27021
spec 27003 282 27022
spec 26971 1018 27023
spec 26922 1 27024
= 1584 142
imp 27026 89
all 27027
imp 27028 89
imp 27029 89
spec 26069 127 26070
mp 27030 27031 4433
mp 26889 27025 27032
imp 3660 1280
imp 27034 89
imp 27035 89
imp 262 27036
imp 27037 89
imp 27038 89
all 27039
imp 27040 89
imp 27041 89
all 27042
imp 27043 89
= 24186 24060
imp 27045 89
all 27046
imp 27047 89
+ 24065 24184
= 17 27049
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 27048 27054
imp 27055 89
imp 27056 89
imp 26892 27057
imp 27058 89
imp 27059 89
imp 262 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
imp 27065 89
all 27066
imp 27067 89
imp 2593 27068
spec 24243 127 24244
spec 27069 5 27070
mp 27044 27071 4433
mp 26885 27033 27072
mp 2921 27073 4433
mp 26835 26856 27074
imp 17247 2444
spec 27076 1 4433
mp 2921 27077 4433
mp 455 27075 27078
mp 26796 26831 27079
intro 27080
imp 2593 1623
spec 27082 5 4433
mp 27044 27083 4433
mp 26607 27081 27084
mp 89 4433 27085
intro 27086
gen 27087
mp 26773 26792 27088
intro 27089
dne 27090
mp 89 4433 27091
intro 27092
gen 27093
mp 26752 26771 27094
intro 27095
dne 27096
intro 27097
dne 27098
intro 27099
mp 1411 4433 27100
imp 3671 89
all 27102
spec 26790 17 26791
imp 1008 1513
imp 22915 27105
all 27106
spec 1016 5 4433
spec 27107 1 27108
spec 1014 142 27109
imp 2910 19395
imp 27111 89
imp 27112 89
imp 262 27113
imp 27114 89
imp 27115 89
all 27116
imp 27117 89
imp 27118 89
all 27119
imp 27120 89
= 2556 282
imp 27122 89
all 27123
imp 27124 89
imp 17236 24842
imp 27126 89
imp 27127 89
imp 262 27128
imp 27129 89
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
imp 2593 1012
imp 27136 27137
imp 27125 27138
= 4004 599
imp 27140 89
all 27141
imp 27142 89
imp 26956 24868
imp 27144 89
imp 27145 89
imp 262 27146
imp 27147 89
imp 27148 89
all 27149
imp 27150 89
imp 27151 89
all 27152
imp 27153 89
imp 4040 1008
imp 27154 27155
imp 27143 27156
all 27157
= 4548 127
imp 27159 89
all 27160
imp 27161 89
imp 4820 4572
all 27163
all 27164
= 649 4826
imp 27166 89
all 27167
imp 27168 89
+ 4831 142
= 17 27170
imp 27171 89
all 27172
imp 27173 89
imp 27174 89
imp 27169 27175
imp 27176 89
imp 27177 89
imp 27165 27178
imp 27179 89
imp 27180 89
imp 262 27181
imp 27182 89
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
all 27187
imp 27188 89
imp 27189 26999
imp 27162 27190
all 27191
all 27192
spec 27020 282 27021
spec 27193 127 27194
spec 27158 5 27195
spec 27139 1 27196
mp 27029 27197 4433
mp 27121 27198 4433
mp 3671 27199 4433
mp 1008 27110 27200
spec 453 17 4433
spec 27082 1 4433
mp 3671 27203 4433
mp 1461 27202 27204
intro 27205
mp 455 27201 27206
mp 21765 4433 27207
intro 27208
gen 27209
mp 27103 27104 27210
intro 27211
dne 27212
intro 27213
gen 27214
intro 27215
mp 1412 27101 27216
intro 27217
intro 27218
intro 27219
intro 27220
intro 27221
gen 27222
gen 27223
gen 27224
gen 27225
gen 27226
mp 1424 26750 27227
intro 27228
spec 343 1 4433
= 142 208
imp 27231 89
all 27232
spec 213 127 4433
mp 1468 27234 4433
= 163 17
* 163 208
= 27237 235
* 161 208
* 127 208
= 27239 27240
= 161 127
imp 27241 27242
* 1219 208
= 27244 236
= 1219 5
imp 27245 27246
all 27247
spec 244 163 4433
spec 27248 17 27249
spec 27243 1 27250
= 26808 341
* 161 282
= 27253 1
* 2657 17
= 27255 1
= 1364 6157
spec 66 142 4433
spec 27257 17 27258
subst 27256 161 2459 27259 4433
= 1 27255
* 20253 17
= 27262 1
* 142 2454
= 27264 1
* 15261 142
spec 19571 142 19572
= 27253 6157
refl 20477
law 27269
subst 27268 163 15261 24560 27270
= 1 27253
* 142 70
= 26808 27273
spec 19558 5 19559
spec 27274 142 27275
subst 27272 20477 20468 27276 27270
subst 27265 20477 27266 27271 27277
subst 27265 27266 19510 27267 27278
* 142 5629
= 27280 1509
spec 27257 5 27258
refl 20491
law 27283
subst 27281 2242 15255 27282 27284
* 20253 1
* 142 1364
= 27286 27287
spec 19558 142 19559
spec 27288 5 27289
subst 27263 20491 20468 27285 27290
subst 27263 20468 19510 27279 27291
= 27255 1460
spec 27257 127 27258
refl 20451
law 27295
subst 27293 2336 14210 27294 27296
subst 27256 20465 19510 27292 27297
subst 27261 20451 19510 27298 27296
subst 27254 27266 19510 27267 27271
subst 27254 19510 20451 27299 27300
subst 27254 20451 2459 27260 27301
subst 27252 142 208 4433 27302
mp 27238 27251 27303
mp 27236 4433 27304
intro 27305
gen 27306
mp 27233 27235 27307
intro 27308
dne 27309
mp 1005 27230 27310
intro 27311
mp 345 4433 27312
intro 27313
gen 27314
mp 1319 4433 27315
intro 27316
dne 27317
intro 27318
intro 27319
gen 27320
gen 27321
gen 27322
mp 1325 27229 27323
intro 27324
spec 26790 1 26791
= 3330 1379
imp 27327 89
all 27328
imp 27329 89
+ 1384 282
= 17 27331
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
imp 27330 27336
imp 27337 89
imp 27338 89
imp 1611 27339
imp 27340 89
imp 27341 89
imp 262 27342
imp 27343 89
imp 27344 89
all 27345
imp 27346 89
imp 27347 89
all 27348
imp 27349 89
= 19356 1379
imp 27351 89
all 27352
imp 27353 89
+ 1384 5644
= 17 27355
imp 27356 89
all 27357
imp 27358 89
imp 27359 89
imp 27354 27360
imp 27361 89
imp 27362 89
imp 1611 27363
imp 27364 89
imp 27365 89
imp 262 27366
imp 27367 89
imp 27368 89
all 27369
imp 27370 89
imp 27371 89
all 27372
imp 27373 89
s 5660
+ 27375 1
= 27376 2873
imp 27377 89
all 27378
imp 27379 89
+ 2878 5660
= 17 27381
imp 27382 89
all 27383
imp 27384 89
imp 27385 89
imp 27380 27386
imp 27387 89
imp 27388 89
imp 3520 27389
imp 27390 89
imp 27391 89
imp 262 27392
imp 27393 89
imp 27394 89
all 27395
imp 27396 89
imp 27397 89
all 27398
imp 27399 89
imp 3531 6667
imp 27400 27401
imp 9776 17660
imp 27403 89
imp 27404 89
imp 262 27405
imp 27406 89
imp 27407 89
all 27408
imp 27409 89
imp 27410 89
all 27411
imp 27412 89
imp 9787 119
imp 27413 27414
all 27415
imp 8722 1163
imp 27417 89
imp 27418 89
imp 262 27419
imp 27420 89
imp 27421 89
all 27422
imp 27423 89
imp 27424 89
all 27425
imp 27426 89
imp 8733 119
imp 27427 27428
all 27429
all 27430
spec 1179 599 4433
spec 27431 142 27432
spec 27416 341 27433
spec 27402 17 27434
imp 598 2579
all 27436
all 27437
= 27376 10453
imp 27439 89
all 27440
imp 27441 89
+ 10458 5660
= 17 27443
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
imp 27442 27448
imp 27449 89
imp 27450 89
imp 27438 27451
imp 27452 89
imp 27453 89
imp 262 27454
imp 27455 89
imp 27456 89
all 27457
imp 27458 89
imp 27459 89
all 27460
imp 27461 89
+ 1592 606
= 184 27463
imp 27464 89
all 27465
imp 27466 89
imp 27467 2579
all 27468
all 27469
s 5705
+ 27471 1
+ 810 282
s 27473
* 27474 5
s 27475
= 27472 27476
imp 27477 89
all 27478
imp 27479 89
* 1 27476
+ 27481 5705
= 17 27482
imp 27483 89
all 27484
imp 27485 89
imp 27486 89
imp 27480 27487
imp 27488 89
imp 27489 89
imp 27470 27490
imp 27491 89
imp 27492 89
imp 262 27493
imp 27494 89
imp 27495 89
all 27496
imp 27497 89
imp 27498 89
all 27499
imp 27500 89
imp 2793 27501
imp 15188 4026
all 27503
all 27504
s 5662
+ 27506 1
= 27507 15195
imp 27508 89
all 27509
imp 27510 89
+ 15200 5662
= 17 27512
imp 27513 89
all 27514
imp 27515 89
imp 27516 89
imp 27511 27517
imp 27518 89
imp 27519 89
imp 27505 27520
imp 27521 89
imp 27522 89
imp 262 27523
imp 27524 89
imp 27525 89
all 27526
imp 27527 89
imp 27528 89
all 27529
imp 27530 89
imp 14604 27531
all 27532
= 3707 2873
imp 27534 89
all 27535
imp 27536 89
+ 2878 599
= 17 27538
imp 27539 89
all 27540
imp 27541 89
imp 27542 89
imp 27537 27543
imp 27544 89
imp 27545 89
imp 2910 27546
imp 27547 89
imp 27548 89
imp 262 27549
imp 27550 89
imp 27551 89
all 27552
imp 27553 89
imp 27554 89
all 27555
imp 27556 89
imp 19411 4572
all 27558
all 27559
imp 27560 19432
imp 27561 89
imp 27562 89
imp 262 27563
imp 27564 89
imp 27565 89
all 27566
imp 27567 89
imp 27568 89
all 27569
imp 27570 89
imp 14683 27571
all 27572
all 27573
imp 17247 27574
spec 15243 282 15244
spec 27575 127 27576
mp 27557 27577 4433
spec 27533 5 27578
spec 27502 1 27579
mp 26766 27580 4433
subst 27462 562 142 4433 27581
mp 27374 27435 27582
mp 27350 27583 4433
= 341 341
= 1509 2242
imp 27586 89
spec 27587 1 4433
mp 27585 27588 20378
intro 27589
subst 1368 341 17 27584 27590
mp 2268 4433 27591
intro 27592
gen 27593
mp 26768 27326 27594
intro 27595
dne 27596
mp 345 4433 27597
intro 27598
gen 27599
mp 146 4433 27600
intro 27601
dne 27602
intro 27603
intro 27604
intro 27605
gen 27606
gen 27607
gen 27608
gen 27609
gen 27610
mp 1313 27325 27611
intro 27612
+ 777 876
= 184 27614
imp 27615 89
all 27616
imp 27617 89
imp 27618 1196
all 27619
all 27620
+ 599 648
s 27622
* 27623 5
s 27624
= 1221 27625
imp 27626 89
all 27627
imp 27628 89
* 1 27625
+ 27630 1219
= 17 27631
imp 27632 89
all 27633
imp 27634 89
imp 27635 89
imp 27629 27636
imp 27637 89
imp 27638 89
imp 27621 27639
imp 27640 89
imp 27641 89
imp 262 27642
imp 27643 89
imp 27644 89
all 27645
imp 27646 89
imp 27647 89
all 27648
imp 27649 89
imp 15524 27650
all 27651
imp 1252 27652
all 27653
= 184 10519
imp 27655 89
all 27656
imp 27657 89
imp 27658 1108
all 27659
all 27660
* 11704 5
s 27662
= 15119 27663
imp 27664 89
all 27665
imp 27666 89
* 1 27663
+ 27668 2336
= 17 27669
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
imp 27667 27674
imp 27675 89
imp 27676 89
imp 27661 27677
imp 27678 89
imp 27679 89
imp 262 27680
imp 27681 89
imp 27682 89
all 27683
imp 27684 89
imp 27685 89
all 27686
imp 27687 89
imp 23845 27688
all 27689
ind 1252
+ 777 0
= 184 27692
imp 27693 89
all 27694
imp 27695 89
imp 27696 1196
all 27697
all 27698
* 10518 5
s 27700
= 752 27701
imp 27702 89
all 27703
imp 27704 89
* 1 27701
+ 27706 127
= 17 27707
imp 27708 89
all 27709
imp 27710 89
imp 27711 89
imp 27705 27712
imp 27713 89
imp 27714 89
imp 27699 27715
imp 27716 89
imp 27717 89
imp 262 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
imp 27723 89
all 27724
imp 27725 89
= 1 69
imp 17021 1061
spec 1063 127 4433
spec 27728 1 27729
mp 23845 27730 4433
subst 3608 1 51 27731 6730
spec 53 5 4433
subst 20576 51 1 27732 27733
refl 59
law 27735
subst 27727 59 5 27734 27736
imp 598 1196
all 27738
all 27739
= 3330 10453
imp 27741 89
all 27742
imp 27743 89
+ 10458 282
= 17 27745
imp 27746 89
all 27747
imp 27748 89
imp 27749 89
imp 27744 27750
imp 27751 89
imp 27752 89
imp 27740 27753
imp 27754 89
imp 27755 89
imp 262 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
imp 27761 89
all 27762
imp 27763 89
= 1 13646
refl 6374
law 27766
subst 27765 6374 17 13650 27767
subst 27764 17 6374 27768 4433
subst 27726 5 59 27737 27769
intro 27770
gen 27771
mp 27690 27691 27772
imp 15471 1346
all 27774
all 27775
imp 27776 15491
imp 27777 89
imp 27778 89
imp 262 27779
imp 27780 89
imp 27781 89
all 27782
imp 27783 89
imp 27784 89
all 27785
imp 27786 89
= 5 6165
imp 27788 89
imp 3671 27789
imp 27790 89
imp 27791 89
all 27792
imp 27793 89
imp 27787 27794
imp 880 1608
all 27796
all 27797
imp 27798 1077
imp 27799 89
imp 27800 89
imp 262 27801
imp 27802 89
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
all 27807
imp 27808 89
= 5 13502
imp 27810 89
imp 2793 27811
imp 27812 89
imp 27813 89
all 27814
imp 27815 89
imp 27809 27816
all 27817
spec 1149 142 4433
spec 27818 5 27819
spec 27795 1 27820
mp 15524 27821 4433
+ 810 1377
= 184 27823
imp 27824 89
all 27825
imp 27826 89
imp 27827 1346
all 27828
all 27829
+ 606 650
s 27831
* 27832 5
s 27833
= 24504 27834
imp 27835 89
all 27836
imp 27837 89
* 1 27834
+ 27839 7777
= 17 27840
imp 27841 89
all 27842
imp 27843 89
imp 27844 89
imp 27838 27845
imp 27846 89
imp 27847 89
imp 27830 27848
imp 27849 89
imp 27850 89
imp 262 27851
imp 27852 89
imp 27853 89
all 27854
imp 27855 89
imp 27856 89
all 27857
imp 27858 89
+ 1330 2871
= 184 27860
imp 27861 89
all 27862
imp 27863 89
imp 27864 1608
all 27865
all 27866
s 27614
* 27868 5
s 27869
= 752 27870
imp 27871 89
all 27872
imp 27873 89
* 1 27870
+ 27875 127
= 17 27876
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
imp 27874 27881
imp 27882 89
imp 27883 89
imp 27867 27884
imp 27885 89
imp 27886 89
imp 262 27887
imp 27888 89
imp 27889 89
all 27890
imp 27891 89
imp 27892 89
all 27893
imp 27894 89
* 341 282
* 2242 599
= 27897 1
* 127 6157
* 142 1018
= 27900 1509
subst 2003 5 6157 4433 5212
refl 27899
law 27903
subst 27901 6157 5 27902 27904
* 1 884
= 1 27900
= 27900 1
* 1139 282
spec 19541 282 19542
= 27897 6165
refl 27896
law 27912
subst 27911 341 1139 19547 27913
= 1 27897
spec 19554 282 19560
subst 27915 27896 27899 27916 27913
subst 27908 27896 27909 27914 27917
subst 27908 27909 27906 27910 27918
subst 27907 27899 27906 27919 27904
subst 27898 27909 27906 27910 27914
subst 27898 27906 27899 27920 27921
subst 27898 27899 163 27905 27922
imp 598 1608
all 27924
all 27925
* 5660 810
s 27927
+ 27928 1
= 27929 10453
imp 27930 89
all 27931
imp 27932 89
+ 10458 27927
= 17 27934
imp 27935 89
all 27936
imp 27937 89
imp 27938 89
imp 27933 27939
imp 27940 89
imp 27941 89
imp 27926 27942
imp 27943 89
imp 27944 89
imp 262 27945
imp 27946 89
imp 27947 89
all 27948
imp 27949 89
imp 27950 89
all 27951
imp 27952 89
+ 142 183
= 8374 1
+ 51 7219
+ 282 386
= 1 27957
= 27957 1
+ 142 4481
+ 282 12970
= 27961 1
+ 51 148
+ 51 8373
= 27964 319
refl 27963
law 27966
subst 27965 148 7219 17229 27967
spec 12982 17 12988
subst 27962 27963 27956 27968 27969
= 27957 1425
refl 27954
law 27972
subst 27971 183 4481 13660 27973
subst 27959 27960 27956 27970 27974
subst 27958 27954 27956 27975 27973
+ 7219 51
+ 127 282
+ 27978 51
= 27979 1
+ 17 12932
spec 13676 142 13682
+ 17 12921
+ 127 11697
= 27984 128
refl 27983
law 27986
subst 27985 12921 12932 12948 27987
+ 27978 1
+ 127 1425
= 27989 27990
spec 13730 142 13731
spec 27991 51 27992
subst 27980 27983 27981 27988 27993
subst 27980 27981 27956 27982 27994
s 7219
= 1 27979
+ 7219 0
s 27998
+ 27978 0
s 28000
= 28001 208
add0 7219
law 28003
refl 27999
law 28005
subst 28002 27998 7219 28004 28006
addS 7219 0
law 28008
subst 27980 27999 27996 28007 28009
refl 27977
law 28011
subst 27997 27977 27996 28010 28012
= 8374 208
refl 4199
law 28015
subst 28014 148 7219 17229 28016
subst 27955 27996 27977 28013 28017
subst 27955 27977 27956 27995 28018
subst 27955 27956 27954 27976 28019
imp 3268 1346
all 28021
all 28022
= 19356 3275
imp 28024 89
all 28025
imp 28026 89
+ 3280 5644
= 17 28028
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
imp 28027 28033
imp 28034 89
imp 28035 89
imp 28023 28036
imp 28037 89
imp 28038 89
imp 262 28039
imp 28040 89
imp 28041 89
all 28042
imp 28043 89
imp 28044 89
all 28045
imp 28046 89
imp 14947 1608
all 28048
all 28049
imp 28050 14967
imp 28051 89
imp 28052 89
imp 262 28053
imp 28054 89
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
all 28059
imp 28060 89
s 14943
= 184 28062
imp 28063 89
all 28064
imp 28065 89
imp 28066 1608
all 28067
all 28068
s 14951
* 28070 5
s 28071
= 24153 28072
imp 28073 89
all 28074
imp 28075 89
* 1 28072
+ 28077 22584
= 17 28078
imp 28079 89
all 28080
imp 28081 89
imp 28082 89
imp 28076 28083
imp 28084 89
imp 28085 89
imp 28069 28086
imp 28087 89
imp 28088 89
imp 262 28089
imp 28090 89
imp 28091 89
all 28092
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
imp 28061 28097
imp 880 2579
all 28099
all 28100
= 24186 889
imp 28102 89
all 28103
imp 28104 89
+ 894 24184
= 17 28106
imp 28107 89
all 28108
imp 28109 89
imp 28110 89
imp 28105 28111
imp 28112 89
imp 28113 89
imp 28101 28114
imp 28115 89
imp 28116 89
imp 262 28117
imp 28118 89
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
all 28123
imp 28124 89
imp 26787 28125
all 28126
spec 917 282 4433
spec 28127 148 28128
spec 28098 341 28129
= 27472 14953
imp 28131 89
all 28132
imp 28133 89
+ 14958 5705
= 17 28135
imp 28136 89
all 28137
imp 28138 89
imp 28139 89
imp 28134 28140
imp 28141 89
imp 28142 89
imp 28050 28143
imp 28144 89
imp 28145 89
imp 262 28146
imp 28147 89
imp 28148 89
all 28149
imp 28150 89
imp 28151 89
all 28152
imp 28153 89
imp 3671 28154
spec 28155 1 4433
mp 1360 28156 4433
mp 28047 28130 28157
subst 27953 4199 27954 28020 28158
subst 27895 27896 163 27923 28159
intro 28160
mp 15525 4433 4433
intro 28162
intro 28163
mp 15527 4433 28164
intro 28165
dne 28166
mp 15525 28161 28167
intro 28168
mp 1360 4433 4433
intro 28170
intro 28171
mp 15527 4433 28172
intro 28173
dne 28174
mp 1360 28169 28175
intro 28176
mp 15528 28177 4433
mp 27859 4433 28178
intro 28179
gen 28180
mp 15530 27822 28181
intro 28182
dne 28183
intro 28184
gen 28185
intro 28186
gen 28187
mp 27654 27773 28188
intro 28189
gen 28190
gen 28191
gen 28192
mp 1257 27613 28193
intro 28194
imp 15474 24956
imp 28196 89
imp 28197 89
imp 262 28198
imp 28199 89
imp 28200 89
all 28201
imp 28202 89
imp 28203 89
all 28204
imp 28205 89
imp 15502 119
imp 28206 28207
all 28208
all 28209
imp 1178 28210
all 28211
imp 15446 6859
imp 28213 89
imp 28214 89
imp 262 28215
imp 28216 89
imp 28217 89
all 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
imp 15457 119
imp 28223 28224
all 28225
all 28226
ind 1178
imp 23845 1061
spec 1063 17 4433
spec 28229 1 28230
mp 15457 28231 4433
subst 3608 1 51 28232 6730
spec 28229 5 28230
mp 28223 28234 4433
subst 2351 51 1 28233 28235
intro 28236
intro 28237
gen 28238
gen 28239
mp 28227 28228 28240
= 17 3261
imp 28242 89
imp 1765 28243
imp 28244 89
imp 28245 89
all 28246
imp 10826 1196
all 28248
all 28249
imp 28250 10846
imp 28251 89
imp 28252 89
imp 262 28253
imp 28254 89
imp 28255 89
all 28256
imp 28257 89
imp 28258 89
all 28259
imp 28260 89
imp 1404 15526
imp 28262 89
imp 28263 89
all 28264
imp 28265 89
imp 28261 28266
imp 880 1346
all 28268
all 28269
imp 28270 1077
imp 28271 89
imp 28272 89
imp 262 28273
imp 28274 89
imp 28275 89
all 28276
imp 28277 89
imp 28278 89
all 28279
imp 28280 89
imp 1667 27789
imp 28282 89
imp 28283 89
all 28284
imp 28285 89
imp 28281 28286
all 28287
spec 1149 127 4433
spec 28288 17 28289
spec 28267 5 28290
mp 28206 28291 4433
= 17 6157
imp 28293 89
imp 1404 28294
imp 28295 89
imp 28296 89
all 28297
imp 28250 25019
imp 28299 89
imp 28300 89
imp 262 28301
imp 28302 89
imp 28303 89
all 28304
imp 28305 89
imp 28306 89
all 28307
imp 28308 89
imp 24054 1346
all 28310
all 28311
imp 28312 24074
imp 28313 89
imp 28314 89
imp 262 28315
imp 28316 89
imp 28317 89
all 28318
imp 28319 89
imp 28320 89
all 28321
imp 28322 89
imp 2921 27789
imp 28324 89
imp 28325 89
all 28326
imp 28327 89
imp 28323 28328
spec 27818 127 27819
spec 28329 5 28330
mp 28309 28331 4433
= 13511 1
mp 28293 4433 4433
intro 28334
intro 28335
mp 28295 4433 28336
intro 28337
dne 28338
subst 1746 17 6157 28339 6152
= 13511 6165
imp 1376 3760
imp 28342 89
imp 28343 89
imp 262 28344
imp 28345 89
imp 28346 89
all 28347
imp 28348 89
imp 28349 89
all 28350
imp 28351 89
imp 2910 25079
imp 28353 89
imp 28354 89
imp 262 28355
imp 28356 89
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
all 28361
imp 28362 89
imp 2921 2351
imp 28363 28364
imp 17236 17660
imp 28366 89
imp 28367 89
imp 262 28368
imp 28369 89
imp 28370 89
all 28371
imp 28372 89
imp 28373 89
all 28374
imp 28375 89
imp 17247 119
imp 28376 28377
all 28378
spec 28379 5 4433
spec 28365 1 28380
= 127 283
imp 28382 89
imp 28352 28383
mp 28352 4433 4433
intro 28385
intro 28386
mp 28384 4433 28387
intro 28388
dne 28389
mp 28352 28381 28390
mp 1404 4433 4433
intro 28392
intro 28393
mp 28295 4433 28394
intro 28395
dne 28396
mp 1404 28391 28397
subst 28341 5 1 28398 15079
subst 28333 6157 17 28340 28399
mp 28382 4433 4433
intro 28401
intro 28402
mp 28384 4433 28403
intro 28404
dne 28405
subst 7221 283 17 28400 28406
mp 15906 4433 28407
intro 28408
gen 28409
mp 28298 28332 28410
intro 28411
dne 28412
mp 37 4433 28413
intro 28414
gen 28415
mp 28247 28292 28416
intro 28417
dne 28418
intro 28419
intro 28420
gen 28421
gen 28422
intro 28423
gen 28424
mp 28212 28241 28425
gen 28426
mp 1180 28195 28427
intro 28428
imp 28247 89
= 127 6157
imp 28431 89
imp 1404 28432
imp 28433 89
imp 28434 89
all 28435
imp 28436 89
= 142 6165
imp 28438 89
imp 2921 28439
imp 28440 89
imp 28441 89
all 28442
imp 28443 89
spec 28442 1 4433
= 599 1188
imp 28446 89
all 28447
imp 28448 89
imp 28449 89
imp 1187 28450
imp 28451 89
imp 25202 28452
imp 1261 28453
all 28454
all 28455
imp 28456 25226
imp 28457 89
imp 28458 89
imp 25195 28459
imp 28460 89
imp 28461 89
all 28462
imp 28463 89
spec 1402 17 4433
= 1095 25250
imp 28466 89
all 28467
imp 28468 89
+ 25255 1093
= 282 28470
imp 28471 89
all 28472
imp 28473 89
imp 28474 89
imp 28469 28475
imp 28476 89
imp 834 28477
imp 1092 28478
all 28479
all 28480
imp 28481 25165
imp 28482 89
imp 28483 89
imp 25248 28484
imp 28485 89
spec 28462 5 4433
= 1183 25295
imp 28488 89
all 28489
imp 28490 89
+ 25300 1181
= 599 28492
imp 28493 89
all 28494
imp 28495 89
imp 28496 89
imp 28491 28497
imp 28498 89
imp 25291 28499
imp 25278 28500
= 1333 25312
imp 28502 89
all 28503
imp 28504 89
+ 25317 1331
= 606 28506
imp 28507 89
all 28508
imp 28509 89
imp 28510 89
imp 28505 28511
imp 28512 89
imp 615 28513
imp 24054 28514
all 28515
spec 28516 5 4433
spec 28501 1 28517
mp 15471 28518 25341
mp 834 28519 4433
intro 28520
intro 28521
gen 28522
gen 28523
mp 28481 4433 28524
mp 25164 28525 4433
intro 28526
mp 28483 25274 28527
intro 28528
mp 28486 28487 28529
intro 28530
mp 28464 28465 28531
intro 28532
mp 1404 4433 28533
= 1020 25360
imp 28535 89
all 28536
imp 28537 89
+ 25365 1018
= 127 28539
imp 28540 89
all 28541
imp 28542 89
imp 28543 89
imp 28538 28544
imp 28545 89
spec 25414 6157 25483
mp 25385 28547 4433
= 847 25387
imp 28549 89
all 28550
imp 28551 89
+ 25392 845
= 142 28553
imp 28554 89
all 28555
imp 28556 89
imp 28557 89
imp 28552 28558
imp 28559 89
imp 25500 28560
imp 16016 28561
imp 15471 28478
all 28563
spec 28564 142 4433
spec 28562 1 28565
mp 16012 28566 16033
mp 25164 28567 4433
mp 28546 28548 28568
mp 28431 28534 28569
intro 28570
mp 28434 28445 28571
intro 28572
mp 28444 4433 28573
intro 28574
gen 28575
mp 25166 25180 28576
intro 28577
dne 28578
intro 28579
mp 1078 4433 25536
intro 28581
dne 28582
mp 1076 28580 28583
intro 28584
mp 883 4433 4433
intro 28586
intro 28587
mp 1078 4433 28588
intro 28589
dne 28590
mp 883 28585 28591
intro 28592
mp 1079 4433 4433
intro 28594
intro 28595
mp 1081 4433 28596
intro 28597
dne 28598
mp 1079 28593 28599
intro 28600
mp 1081 4433 25560
intro 28602
dne 28603
mp 262 28601 28604
intro 28605
mp 1082 28606 4433
mp 28437 4433 28607
intro 28608
gen 28609
mp 1084 4433 28610
intro 28611
dne 28612
mp 28430 4433 28613
intro 28614
gen 28615
mp 1087 4433 28616
intro 28617
dne 28618
intro 28619
gen 28620
gen 28621
gen 28622
mp 1150 28429 28623
intro 28624
mp 1050 4433 25669
intro 28626
dne 28627
mp 1048 25666 28628
intro 28629
mp 1036 4433 4433
intro 28631
intro 28632
mp 1050 4433 28633
intro 28634
dne 28635
mp 1036 28630 28636
intro 28637
mp 1051 4433 4433
intro 28639
intro 28640
mp 1053 4433 28641
intro 28642
dne 28643
mp 1051 28638 28644
intro 28645
mp 1053 4433 25560
intro 28647
dne 28648
mp 262 28646 28649
intro 28650
mp 1054 28651 4433
mp 25585 4433 28652
intro 28653
gen 28654
mp 1056 4433 28655
intro 28656
dne 28657
mp 25584 4433 28658
intro 28659
gen 28660
mp 1059 4433 28661
intro 28662
dne 28663
intro 28664
gen 28665
gen 28666
mp 1064 28625 28667
intro 28668
= 19553 17
spec 22938 59 4433
* 282 69
= 28672 1
* 5629 5
= 28674 1
= 28674 64
refl 19552
law 28677
subst 28676 2242 127 4433 28678
subst 28675 341 17 4433 28679
= 1 28674
* 282 70
= 20318 28682
* 5598 1
* 599 59
= 28684 28685
all 28686
spec 86 142 4433
spec 28687 5 28688
spec 28683 1 28689
subst 28681 19552 19553 28690 28678
subst 28673 19552 17 28680 28691
mp 28670 28671 28692
intro 28693
mp 22940 4433 28694
intro 28695
gen 28696
mp 344 4433 28697
intro 28698
dne 28699
mp 22915 4433 28700
intro 28701
gen 28702
mp 344 4433 28703
intro 28704
dne 28705
intro 28706
intro 28707
gen 28708
gen 28709
gen 28710
mp 1017 28669 28711
intro 28712
imp 1841 89
all 28714
imp 28715 89
imp 1003 28716
all 28717
imp 1828 89
all 28719
imp 28720 89
ind 1003
spec 28719 51 4433
mp 953 28723 4433
intro 28724
mp 28721 28722 28725
imp 17889 89
all 28727
imp 28728 89
spec 28727 58 4433
s 24487
+ 28731 1
= 28732 15477
imp 28733 89
all 28734
imp 28735 89
+ 15482 24487
= 17 28737
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
imp 28736 28742
imp 28743 89
imp 28744 89
imp 17878 28745
imp 28746 89
imp 28747 89
imp 262 28748
imp 28749 89
imp 28750 89
all 28751
imp 28752 89
imp 28753 89
all 28754
imp 28755 89
imp 1855 28756
spec 999 5 4433
spec 28757 1 28758
mp 967 28759 4433
mp 997 28730 28760
intro 28761
mp 28729 4433 28762
intro 28763
gen 28764
mp 1002 4433 28765
intro 28766
dne 28767
intro 28768
gen 28769
mp 28718 28726 28770
mp 1004 28713 28771
intro 28772
* 650 142
s 28774
+ 28775 1
= 28776 15477
imp 28777 89
all 28778
imp 28779 89
+ 15482 28774
= 17 28781
imp 28782 89
all 28783
imp 28784 89
imp 28785 89
imp 28780 28786
imp 28787 89
imp 28788 89
imp 17878 28789
imp 28790 89
imp 28791 89
imp 262 28792
imp 28793 89
imp 28794 89
all 28795
imp 28796 89
imp 28797 89
all 28798
imp 28799 89
* 876 282
s 28801
+ 28802 1
= 28803 10832
imp 28804 89
all 28805
imp 28806 89
+ 10837 28801
= 17 28808
imp 28809 89
all 28810
imp 28811 89
imp 28812 89
imp 28807 28813
imp 28814 89
imp 28815 89
imp 10829 28816
imp 28817 89
imp 28818 89
imp 262 28819
imp 28820 89
imp 28821 89
all 28822
imp 28823 89
imp 28824 89
all 28825
imp 28826 89
= 7 468
imp 28828 89
all 28829
imp 28830 89
* 1 468
+ 28832 5
= 599 28833
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
imp 28831 28838
imp 28839 89
imp 28840 281
imp 10826 28841
all 28842
all 28843
imp 28844 89
imp 28815 28845
imp 28846 89
imp 28847 89
all 28848
imp 28849 89
imp 28850 89
all 28851
imp 615 281
imp 24054 28853
all 28854
all 28855
imp 28856 89
imp 24073 28857
imp 28858 89
imp 28859 89
all 28860
imp 28861 89
imp 28862 89
all 28863
imp 28864 89
* 386 17
= 810 779
imp 28867 89
all 28868
imp 28869 89
imp 28870 89
imp 776 28871
imp 28872 89
imp 28873 281
imp 770 28874
all 28875
all 28876
imp 28877 89
imp 766 28878
imp 28879 89
imp 28880 89
all 28881
imp 28882 89
imp 28883 89
all 28884
imp 28885 89
all 28886
all 28887
spec 802 5 4433
spec 28888 1 28889
spec 800 386 28890
spec 28865 28866 28891
* 1377 599
s 28893
+ 28894 1
= 28895 24060
imp 28896 89
all 28897
imp 28898 89
+ 24065 28893
= 17 28900
imp 28901 89
all 28902
imp 28903 89
imp 28904 89
imp 28899 28905
imp 28906 89
imp 28907 89
imp 25033 28908
imp 28909 89
imp 28910 89
imp 262 28911
imp 28912 89
imp 28913 89
all 28914
imp 28915 89
imp 28916 89
all 28917
imp 28918 89
* 2871 606
s 28920
+ 28921 1
= 28922 2963
imp 28923 89
all 28924
imp 28925 89
+ 2968 28920
= 17 28927
imp 28928 89
all 28929
imp 28930 89
imp 28931 89
imp 28926 28932
imp 28933 89
imp 28934 89
imp 2960 28935
imp 28936 89
imp 28937 89
imp 262 28938
imp 28939 89
imp 28940 89
all 28941
imp 28942 89
imp 28943 89
all 28944
imp 28945 89
= 127 255
imp 28947 89
all 28948
imp 28949 89
imp 28950 89
imp 253 28951
imp 28952 89
= 282 931
imp 28954 89
all 28955
imp 28956 89
imp 28957 89
imp 930 28958
imp 28959 89
imp 25173 28960
imp 24054 28961
all 28962
all 28963
= 127 28900
imp 28965 89
all 28966
imp 28967 89
imp 28968 89
imp 28899 28969
imp 28970 89
imp 28971 89
imp 28964 28972
imp 28973 89
imp 28974 89
imp 28953 28975
imp 28976 89
imp 28977 89
all 28978
imp 28979 89
spec 28944 5 4433
spec 28978 1 4433
= 247 6344
imp 28983 89
all 28984
imp 28985 89
+ 25616 51
= 142 28987
imp 28988 89
all 28989
imp 28990 89
imp 28991 89
imp 28986 28992
imp 28993 89
= 319 876
imp 28995 89
all 28996
imp 28997 89
= 7 6411
imp 28999 89
all 29000
imp 29001 89
* 1 6411
+ 29003 5
= 282 29004
imp 29005 89
all 29006
imp 29007 89
imp 29008 89
imp 29002 29009
imp 29010 89
imp 29011 25609
imp 12890 29012
spec 28843 0 4433
spec 29013 51 29014
spec 323 282 4433
mp 28998 29015 29016
mp 28994 29017 4433
mp 262 4433 29018
= 5 606
imp 29020 89
* 286 282
s 29022
= 926 29023
imp 29024 89
all 29025
imp 29026 89
* 1 29023
+ 29028 924
= 599 29029
imp 29030 89
all 29031
imp 29032 89
imp 29033 89
imp 29027 29034
imp 29035 89
+ 286 1
= 29037 2871
imp 29038 89
all 29039
imp 29040 89
+ 25293 1
= 29042 3479
imp 29043 89
all 29044
imp 29045 89
* 25293 599
s 29047
= 7 29048
imp 29049 89
all 29050
imp 29051 89
* 1 29048
+ 29053 5
= 606 29054
imp 29055 89
all 29056
imp 29057 89
imp 29058 89
imp 29052 29059
imp 29060 89
* 25293 142
s 29062
= 7 29063
imp 29064 89
all 29065
imp 29066 89
* 1 29063
+ 29068 5
= 282 29069
imp 29070 89
all 29071
imp 29072 89
imp 29073 89
imp 29067 29074
imp 29075 89
imp 29061 29076
imp 29046 29077
imp 786 28840
imp 2957 29079
all 29080
spec 29081 6 4433
spec 29078 58 29082
= 29042 6
imp 29084 89
all 29085
imp 29086 89
imp 5577 29087
spec 190 6 4433
spec 29088 606 29089
mp 1261 29090 4433
mp 29041 29083 29091
* 386 599
s 29093
= 7 29094
imp 29095 89
all 29096
imp 29097 89
* 1 29094
+ 29099 5
= 606 29100
imp 29101 89
all 29102
imp 29103 89
imp 29104 89
imp 29098 29105
imp 29106 89
= 25292 29048
imp 29108 89
all 29109
imp 29110 89
+ 29053 10452
= 606 29112
imp 29113 89
all 29114
imp 29115 89
imp 29116 89
imp 29111 29117
imp 29118 89
imp 29107 29119
imp 21196 29120
* 286 606
s 29122
= 926 29123
imp 29124 89
all 29125
imp 29126 89
* 1 29123
+ 29128 924
= 777 29129
imp 29130 89
all 29131
imp 29132 89
imp 29133 89
imp 29127 29134
imp 29135 89
imp 786 29136
imp 2867 29137
all 29138
spec 29139 5 4433
spec 29121 1 29140
mp 1261 29141 4433
all 29081
imp 11172 820
all 29144
all 29145
= 752 3479
imp 29147 89
all 29148
imp 29149 89
imp 711 29107
imp 29150 29151
imp 29146 29152
* 183 810
s 29154
= 7 29155
imp 29156 89
all 29157
imp 29158 89
* 1 29155
+ 29160 5
= 1330 29161
imp 29162 89
all 29163
imp 29164 89
imp 29165 89
imp 29159 29166
imp 29167 89
imp 29168 786
imp 11254 29169
all 29170
all 29171
imp 28840 786
imp 2957 29173
imp 29172 29174
all 29175
* 183 1330
s 29177
= 7 29178
imp 29179 89
all 29180
imp 29181 89
* 1 29178
+ 29183 5
= 1592 29184
imp 29185 89
all 29186
imp 29187 89
imp 29188 89
imp 29182 29189
imp 29190 89
imp 29191 819
imp 598 29192
all 29193
all 29194
imp 615 819
imp 827 29196
imp 29195 29197
all 29198
all 29199
* 183 1592
s 29201
= 7 29202
imp 29203 89
all 29204
imp 29205 89
* 1 29202
+ 29207 5
= 2563 29208
imp 29209 89
all 29210
imp 29211 89
imp 29212 89
imp 29206 29213
imp 29214 89
= 1330 608
imp 29216 89
all 29217
imp 29218 89
imp 29219 89
imp 605 29220
imp 29221 89
imp 29215 29222
imp 598 29223
all 29224
all 29225
= 777 730
imp 29227 89
all 29228
imp 29229 89
imp 29230 89
imp 728 29231
imp 29232 89
imp 29233 29168
imp 827 29234
imp 29226 29235
all 29236
all 29237
all 29238
* 183 2563
s 29240
= 7 29241
imp 29242 89
all 29243
imp 29244 89
* 1 29241
+ 29246 5
= 4010 29247
imp 29248 89
all 29249
imp 29250 89
imp 29251 89
imp 29245 29252
imp 29253 89
imp 29254 615
imp 598 29255
all 29256
all 29257
imp 834 29191
imp 827 29259
imp 29258 29260
all 29261
all 29262
all 29263
all 29264
= 4556 812
imp 29266 89
all 29267
imp 29268 89
imp 29269 89
imp 809 29270
imp 29271 89
imp 29272 615
imp 598 29273
all 29274
all 29275
= 2563 608
imp 29277 89
all 29278
imp 29279 89
imp 29280 89
imp 605 29281
imp 29282 89
imp 834 29283
imp 827 29284
imp 29276 29285
all 29286
all 29287
all 29288
all 29289
all 29290
spec 843 282 4433
spec 29291 142 29292
spec 29265 127 29293
spec 29239 17 29294
spec 29200 1377 29295
spec 29176 5 29296
spec 29153 1 29297
mp 29143 29298 4433
mp 10826 29299 4433
mp 281 29300 4433
mp 28840 29142 29301
mp 29036 29092 29302
intro 29303
imp 2352 5577
imp 136 29305
spec 225 5 4433
spec 29306 606 29307
spec 6778 606 6779
mp 10826 29309 4433
mp 5227 29308 29310
mp 29021 29311 4433
mp 1261 29304 29312
mp 938 4433 29313
intro 29314
* 6 17
s 29316
+ 29317 1
* 15574 142
s 29319
= 29318 29320
imp 29321 89
all 29322
imp 29323 89
* 1 29320
+ 29325 29316
= 282 29326
imp 29327 89
all 29328
imp 29329 89
imp 29330 89
imp 29324 29331
imp 29332 89
subst 2003 5 606 4433 5212
+ 4511 1
* 11176 142
s 29336
= 29335 29337
imp 29338 89
all 29339
imp 29340 89
* 1 29337
+ 29342 4510
= 282 29343
imp 29344 89
all 29345
imp 29346 89
imp 29347 89
imp 29341 29348
imp 29349 89
s 17292
= 7 29351
imp 29352 89
all 29353
imp 29354 89
* 1 29351
+ 29356 5
= 142 29357
imp 29358 89
all 29359
imp 29360 89
imp 29361 89
imp 29355 29362
imp 29363 89
= 3813 29351
imp 29365 89
all 29366
imp 29367 89
+ 29356 606
= 142 29369
imp 29370 89
all 29371
imp 29372 89
imp 29373 89
imp 29368 29374
imp 29375 89
= 4509 17683
imp 29377 89
all 29378
imp 29379 89
* 1 17683
+ 29381 777
= 282 29382
imp 29383 89
all 29384
imp 29385 89
imp 29386 89
imp 29380 29387
imp 29388 89
= 7 17683
imp 29390 89
all 29391
imp 29392 89
+ 29381 5
= 282 29394
imp 29395 89
all 29396
imp 29397 89
imp 29398 89
imp 29393 29399
imp 29400 89
imp 29401 21485
imp 29389 29402
s 17391
= 184 29404
imp 29405 89
all 29406
imp 29407 89
* 1 29404
+ 29409 17
= 599 29410
imp 29411 89
all 29412
imp 29413 89
imp 29414 89
imp 29408 29415
imp 29416 89
= 7 29404
imp 29418 89
all 29419
imp 29420 89
+ 29409 5
= 599 29422
imp 29423 89
all 29424
imp 29425 89
imp 29426 89
imp 29421 29427
imp 29428 89
imp 29429 119
imp 29417 29430
all 29431
= 184 29094
imp 29433 89
all 29434
imp 29435 89
+ 29099 17
= 606 29437
imp 29438 89
all 29439
imp 29440 89
imp 29441 89
imp 29436 29442
imp 29443 89
imp 29107 119
imp 29444 29445
all 29446
all 29447
= 777 549
imp 29449 89
all 29450
imp 29451 89
imp 29452 89
imp 547 29453
imp 29454 89
= 777 704
imp 29456 89
all 29457
imp 29458 89
imp 29459 89
imp 703 29460
imp 29461 89
imp 29462 119
imp 29455 29463
all 29464
all 29465
all 29466
spec 717 127 4433
spec 29467 17 29468
spec 29448 606 29469
spec 29432 599 29470
spec 29403 1 29471
* 2871 282
s 29473
= 3813 29474
imp 29475 89
all 29476
imp 29477 89
* 1 29474
+ 29479 606
= 599 29480
imp 29481 89
all 29482
imp 29483 89
imp 29484 89
imp 29478 29485
imp 29486 89
= 4509 2871
imp 29488 89
all 29489
imp 29490 89
= 4674 3479
imp 29492 89
all 29493
imp 29494 89
* 3479 599
s 29496
= 7 29497
imp 29498 89
all 29499
imp 29500 89
* 1 29497
+ 29502 5
= 606 29503
imp 29504 89
all 29505
imp 29506 89
imp 29507 89
imp 29501 29508
imp 29509 89
imp 29510 29401
imp 29495 29511
spec 29081 606 4433
spec 29512 599 29513
spec 107 1377 4433
mp 29491 29514 29515
mp 29487 29516 4433
mp 29376 29472 29517
= 184 512
imp 29519 89
all 29520
imp 29521 89
* 1 512
+ 29523 17
= 282 29524
imp 29525 89
all 29526
imp 29527 89
imp 29528 89
imp 29522 29529
imp 29530 89
subst 29531 5 606 4433 4433
mp 29364 29518 29532
subst 29350 599 1 29533 4433
subst 29333 606 5 29334 29534
mp 938 4433 29535
intro 29536
mp 29021 29315 29537
intro 29538
dne 29539
intro 29540
intro 29541
gen 29542
gen 29543
mp 10829 4433 29544
mp 28815 29545 4433
intro 29546
mp 28818 29019 29547
intro 29548
mp 28821 28982 29549
intro 29550
mp 28980 28981 29551
intro 29552
intro 29553
mp 28844 4433 4433
intro 29555
intro 29556
mp 28846 4433 29557
intro 29558
dne 29559
mp 28844 29554 29560
intro 29561
mp 28815 4433 4433
intro 29563
intro 29564
mp 28846 4433 29565
intro 29566
dne 29567
mp 28815 29562 29568
intro 29569
mp 28847 29570 4433
mp 28946 4433 29571
intro 29572
gen 29573
mp 28849 4433 29574
intro 29575
dne 29576
mp 28919 4433 29577
intro 29578
gen 29579
mp 28852 28892 29580
intro 29581
dne 29582
intro 29583
mp 766 4433 4433
intro 29585
intro 29586
mp 957 4433 29587
intro 29588
dne 29589
mp 766 29584 29590
intro 29591
mp 956 4433 4433
intro 29593
intro 29594
mp 957 4433 29595
intro 29596
dne 29597
mp 956 29592 29598
intro 29599
mp 958 4433 4433
intro 29601
intro 29602
mp 960 4433 29603
intro 29604
dne 29605
mp 958 29600 29606
intro 29607
mp 960 4433 25560
intro 29609
dne 29610
mp 262 29608 29611
intro 29612
mp 961 29613 4433
mp 28827 4433 29614
intro 29615
gen 29616
mp 963 4433 29617
intro 29618
dne 29619
mp 28800 4433 29620
intro 29621
gen 29622
mp 966 4433 29623
intro 29624
dne 29625
intro 29626
gen 29627
gen 29628
mp 1000 28773 29629
intro 29630
= 51 255
imp 29632 89
all 29633
imp 29634 89
imp 29635 89
imp 253 29636
imp 29637 89
= 51 274
imp 29639 89
all 29640
imp 29641 89
imp 29642 89
imp 272 29643
imp 29644 89
= 51 931
imp 29646 89
all 29647
imp 29648 89
imp 29649 89
imp 930 29650
imp 29651 89
imp 29645 29652
imp 266 29653
all 29654
all 29655
imp 29638 89
imp 29656 29657
imp 29658 89
imp 29659 89
imp 29638 29660
imp 29661 89
imp 29662 89
all 29663
imp 29664 89
spec 951 51 4433
s 13593
= 247 29667
imp 29668 89
all 29669
imp 29670 89
* 1 29667
+ 29672 51
= 51 29673
imp 29674 89
all 29675
imp 29676 89
imp 29677 89
imp 29671 29678
imp 29679 89
* 183 51
s 29681
= 7 29682
imp 29683 89
all 29684
imp 29685 89
* 1 29682
+ 29687 5
= 51 29688
imp 29689 89
all 29690
imp 29691 89
imp 29692 89
imp 29686 29693
imp 29694 89
* 286 51
s 29696
= 926 29697
imp 29698 89
all 29699
imp 29700 89
* 1 29697
+ 29702 924
= 51 29703
imp 29704 89
all 29705
imp 29706 89
imp 29707 89
imp 29701 29708
imp 29709 89
imp 29695 29710
imp 266 29711
all 29712
all 29713
imp 29680 89
imp 29714 29715
imp 29716 89
imp 29717 89
imp 29680 29718
imp 29719 89
spec 29663 51 4433
+ 246 0
= 29722 29667
spec 29669 0 4433
= 29722 1
+ 51 51
= 1 29667
= 29667 1
= 1 29726
= 29726 1
+ 51 0
s 29731
= 29732 208
refl 29732
law 29734
subst 29733 29731 51 5215 29735
addS 51 0
law 29737
subst 29730 29732 246 29736 29738
refl 29726
law 29740
subst 29729 29726 246 29739 29741
= 29667 208
refl 29667
law 29744
subst 29743 13593 51 13608 29745
subst 29728 246 29726 29742 29746
subst 29727 29667 29726 29747 29745
+ 29726 0
add0 29726
law 29750
= 29722 10918
refl 29722
law 29753
subst 29752 246 29726 29742 29754
subst 29725 29749 29726 29751 29755
subst 29725 29726 29667 29748 29756
mp 29723 29724 29757
intro 29758
mp 29671 4433 29759
* 0 29667
+ 29761 51
= 51 29762
spec 29675 0 4433
= 1 29762
= 29762 1
+ 0 51
spec 3 51 4433
= 29762 3469
= 29761 1
* 0 29726
spec 49 29726 4433
= 29761 48
refl 29761
law 29774
subst 29773 29667 29726 29747 29775
subst 29770 29771 0 29772 29776
refl 29762
law 29778
subst 29769 29761 0 29777 29779
subst 29766 29767 51 29768 29780
subst 29765 29762 51 29781 29779
mp 29763 29764 29782
intro 29783
mp 29677 29760 29784
intro 29785
mp 29680 4433 29786
= 184 17
imp 29788 89
all 29789
imp 29790 89
spec 196 5 4433
= 752 0
imp 29793 89
all 29794
imp 29795 89
imp 112 5577
imp 29796 29797
spec 6328 0 6329
spec 29798 5 29799
mp 266 29800 4433
mp 5181 29801 5188
mp 29791 29792 29802
intro 29803
dne 29804
intro 29805
intro 29806
gen 29807
gen 29808
mp 29714 4433 29809
mp 29680 29810 29786
intro 29811
mp 29717 29787 29812
intro 29813
mp 29720 29721 29814
intro 29815
mp 29665 29666 29816
intro 29817
mp 953 29631 29818
intro 29819
imp 1088 89
all 29821
imp 29822 89
imp 921 29823
all 29824
imp 1060 89
all 29826
imp 29827 89
ind 921
spec 29826 51 4433
mp 317 29830 14241
intro 29831
mp 29828 29829 29832
imp 15502 89
all 29834
imp 29835 89
spec 29834 1460 4433
s 14005
+ 29838 1
= 29839 15477
imp 29840 89
all 29841
imp 29842 89
+ 15482 14005
= 17 29844
imp 29845 89
all 29846
imp 29847 89
imp 29848 89
imp 29843 29849
imp 29850 89
imp 29851 89
imp 15474 29852
imp 29853 89
imp 29854 89
imp 262 29855
imp 29856 89
imp 29857 89
all 29858
imp 29859 89
imp 29860 89
all 29861
imp 29862 89
imp 1138 29863
s 13524
+ 29865 1
= 29866 889
imp 29867 89
all 29868
imp 29869 89
+ 894 13524
= 17 29871
imp 29872 89
all 29873
imp 29874 89
imp 29875 89
imp 29870 29876
imp 29877 89
imp 29878 89
imp 15513 29879
imp 29880 89
imp 29881 89
imp 262 29882
imp 29883 89
imp 29884 89
all 29885
imp 29886 89
imp 29887 89
all 29888
imp 29889 89
imp 1210 29890
all 29891
spec 917 17 4433
spec 29892 5 29893
spec 29864 1 29894
mp 875 29895 4433
mp 914 29837 29896
intro 29897
mp 29836 4433 29898
intro 29899
gen 29900
mp 920 4433 29901
intro 29902
dne 29903
intro 29904
gen 29905
mp 29825 29833 29906
gen 29907
mp 923 29820 29908
intro 29909
s 3357
+ 29911 1
= 29912 15477
imp 29913 89
all 29914
imp 29915 89
+ 15482 3357
= 17 29917
imp 29918 89
all 29919
imp 29920 89
imp 29921 89
imp 29916 29922
imp 29923 89
imp 29924 89
imp 15474 29925
imp 29926 89
imp 29927 89
imp 262 29928
imp 29929 89
imp 29930 89
all 29931
imp 29932 89
imp 29933 89
all 29934
imp 29935 89
s 14251
+ 29937 1
= 29938 10832
imp 29939 89
all 29940
imp 29941 89
+ 10837 14251
= 17 29943
imp 29944 89
all 29945
imp 29946 89
imp 29947 89
imp 29942 29948
imp 29949 89
imp 29950 89
imp 28250 29951
imp 29952 89
imp 29953 89
imp 262 29954
imp 29955 89
imp 29956 89
all 29957
imp 29958 89
imp 29959 89
all 29960
imp 29961 89
imp 29950 28845
imp 29963 89
imp 29964 89
all 29965
imp 29966 89
imp 29967 89
all 29968
spec 28865 2459 28891
s 14276
+ 29971 1
= 29972 24060
imp 29973 89
all 29974
imp 29975 89
+ 24065 14276
= 17 29977
imp 29978 89
all 29979
imp 29980 89
imp 29981 89
imp 29976 29982
imp 29983 89
imp 29984 89
imp 28312 29985
imp 29986 89
imp 29987 89
imp 262 29988
imp 29989 89
imp 29990 89
all 29991
imp 29992 89
imp 29993 89
all 29994
imp 29995 89
imp 2957 1608
all 29997
all 29998
s 14410
+ 30000 1
= 30001 2963
imp 30002 89
all 30003
imp 30004 89
+ 2968 14410
= 17 30006
imp 30007 89
all 30008
imp 30009 89
imp 30010 89
imp 30005 30011
imp 30012 89
imp 30013 89
imp 29999 30014
imp 30015 89
imp 30016 89
imp 262 30017
imp 30018 89
imp 30019 89
all 30020
imp 30021 89
imp 30022 89
all 30023
imp 30024 89
= 282 1338
imp 30026 89
all 30027
imp 30028 89
imp 30029 89
imp 1337 30030
imp 30031 89
imp 25173 30032
imp 24054 30033
all 30034
all 30035
= 127 29977
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
imp 29976 30041
imp 30042 89
imp 30043 89
imp 30036 30044
imp 30045 89
imp 30046 89
imp 28953 30047
imp 30048 89
imp 30049 89
all 30050
imp 30051 89
spec 30023 5 4433
spec 30050 1 4433
= 1183 29023
imp 30055 89
all 30056
imp 30057 89
+ 29028 1181
= 599 30059
imp 30060 89
all 30061
imp 30062 89
imp 30063 89
imp 30058 30064
imp 30065 89
spec 29078 14686 29082
mp 29041 30067 29091
= 1333 29048
imp 30069 89
all 30070
imp 30071 89
+ 29053 1331
= 606 30073
imp 30074 89
all 30075
imp 30076 89
imp 30077 89
imp 30072 30078
imp 30079 89
imp 29107 30080
imp 21196 30081
= 1595 29123
imp 30083 89
all 30084
imp 30085 89
+ 29128 1593
= 777 30087
imp 30088 89
all 30089
imp 30090 89
imp 30091 89
imp 30086 30092
imp 30093 89
imp 786 30094
imp 2867 30095
all 30096
spec 30097 5 4433
spec 30082 1 30098
mp 1261 30099 4433
mp 28840 30100 29301
mp 30066 30068 30101
intro 30102
mp 1261 30103 29312
mp 1195 4433 30104
intro 30105
* 17 1330
s 30107
+ 30108 1
= 30109 29320
imp 30110 89
all 30111
imp 30112 89
+ 29325 30107
= 282 30114
imp 30115 89
all 30116
imp 30117 89
imp 30118 89
imp 30113 30119
imp 30120 89
= 1333 29337
imp 30122 89
all 30123
imp 30124 89
+ 29342 1331
= 282 30126
imp 30127 89
all 30128
imp 30129 89
imp 30130 89
imp 30125 30131
imp 30132 89
subst 30133 599 1 29533 4433
subst 30121 606 5 29334 30134
mp 1195 4433 30135
intro 30136
mp 29021 30106 30137
intro 30138
dne 30139
intro 30140
intro 30141
gen 30142
gen 30143
mp 28250 4433 30144
mp 29950 30145 4433
intro 30146
mp 29953 29019 30147
intro 30148
mp 29956 30054 30149
intro 30150
mp 30052 30053 30151
intro 30152
intro 30153
mp 29963 4433 29557
intro 30155
dne 30156
mp 28844 30154 30157
intro 30158
mp 29950 4433 4433
intro 30160
intro 30161
mp 29963 4433 30162
intro 30163
dne 30164
mp 29950 30159 30165
intro 30166
mp 29964 30167 4433
mp 30025 4433 30168
intro 30169
gen 30170
mp 29966 4433 30171
intro 30172
dne 30173
mp 29996 4433 30174
intro 30175
gen 30176
mp 29969 29970 30177
intro 30178
dne 30179
intro 30180
mp 865 4433 29587
intro 30182
dne 30183
mp 766 30181 30184
intro 30185
mp 863 4433 4433
intro 30187
intro 30188
mp 865 4433 30189
intro 30190
dne 30191
mp 863 30186 30192
intro 30193
mp 866 4433 4433
intro 30195
intro 30196
mp 868 4433 30197
intro 30198
dne 30199
mp 866 30194 30200
intro 30201
mp 868 4433 25560
intro 30203
dne 30204
mp 262 30202 30205
intro 30206
mp 869 30207 4433
mp 29962 4433 30208
intro 30209
gen 30210
mp 871 4433 30211
intro 30212
dne 30213
mp 29936 4433 30214
intro 30215
gen 30216
mp 874 4433 30217
intro 30218
dne 30219
intro 30220
gen 30221
gen 30222
gen 30223
mp 918 29910 30224
intro 30225
s 13507
= 7 30227
imp 30228 89
all 30229
imp 30230 89
* 1 30227
+ 30232 5
= 777 30233
imp 30234 89
all 30235
imp 30236 89
imp 30237 89
imp 30231 30238
imp 30239 89
imp 30240 89
all 30241
imp 819 89
all 30243
imp 30244 89
= 1330 274
imp 30246 89
all 30247
imp 30248 89
imp 30249 89
imp 272 30250
imp 30251 89
imp 30252 89
all 30253
imp 30254 89
all 30255
spec 423 599 4433
spec 30256 282 30257
spec 30245 5 30258
= 184 30227
imp 30260 89
all 30261
imp 30262 89
+ 30232 17
= 777 30264
imp 30265 89
all 30266
imp 30267 89
imp 30268 89
imp 30263 30269
imp 30270 89
* 648 777
s 30272
= 7 30273
imp 30274 89
all 30275
imp 30276 89
* 1 30273
+ 30278 5
= 810 30279
imp 30280 89
all 30281
imp 30282 89
imp 30283 89
imp 30277 30284
imp 30285 89
* 648 599
s 30287
= 184 30288
imp 30289 89
all 30290
imp 30291 89
* 1 30288
+ 30293 17
= 606 30294
imp 30295 89
all 30296
imp 30297 89
imp 30298 89
imp 30292 30299
imp 30300 89
= 7 30288
imp 30302 89
all 30303
imp 30304 89
+ 30293 5
= 606 30306
imp 30307 89
all 30308
imp 30309 89
imp 30310 89
imp 30305 30311
imp 30312 89
imp 30313 119
imp 30301 30314
* 650 606
s 30316
= 184 30317
imp 30318 89
all 30319
imp 30320 89
* 1 30317
+ 30322 17
= 777 30323
imp 30324 89
all 30325
imp 30326 89
imp 30327 89
imp 30321 30328
imp 30329 89
= 7 30317
imp 30331 89
all 30332
imp 30333 89
+ 30322 5
= 777 30335
imp 30336 89
all 30337
imp 30338 89
imp 30339 89
imp 30334 30340
imp 30341 89
imp 30342 119
imp 30330 30343
all 30344
* 386 777
s 30346
= 184 30347
imp 30348 89
all 30349
imp 30350 89
* 1 30347
+ 30352 17
= 810 30353
imp 30354 89
all 30355
imp 30356 89
imp 30357 89
imp 30351 30358
imp 30359 89
= 7 30347
imp 30361 89
all 30362
imp 30363 89
+ 30352 5
= 810 30365
imp 30366 89
all 30367
imp 30368 89
imp 30369 89
imp 30364 30370
imp 30371 89
imp 30372 119
imp 30360 30373
all 30374
all 30375
= 1330 549
imp 30377 89
all 30378
imp 30379 89
imp 30380 89
imp 547 30381
imp 30382 89
= 1330 704
imp 30384 89
all 30385
imp 30386 89
imp 30387 89
imp 703 30388
imp 30389 89
imp 30390 119
imp 30383 30391
all 30392
all 30393
all 30394
spec 717 282 4433
spec 30395 142 30396
spec 30376 17 30397
spec 30345 1 30398
spec 30315 5 30399
= 752 142
imp 30401 89
all 30402
imp 30403 89
= 649 282
imp 30405 89
all 30406
imp 30407 89
imp 30286 30313
imp 30408 30409
imp 770 29169
all 30411
spec 30412 17 4433
spec 30410 1 30413
mp 30404 30414 4433
mp 30240 30415 4433
mp 25291 30400 30416
mp 25456 30417 4433
subst 30286 1 5 30418 4433
mp 30271 4433 30419
intro 30420
gen 30421
mp 30242 30259 30422
intro 30423
dne 30424
intro 30425
intro 30426
intro 30427
gen 30428
gen 30429
gen 30430
gen 30431
gen 30432
gen 30433
gen 30434
mp 844 30226 30435
intro 30436
imp 451 371
imp 332 30438
all 30439
+ 282 17
+ 30441 1
= 30442 5
imp 30443 89
all 30444
imp 30445 89
imp 30446 89
imp 30440 30447
imp 30448 89
imp 30449 89
imp 332 30450
imp 30451 89
imp 30452 89
all 30453
+ 599 127
+ 30455 1
= 30456 5
imp 30457 89
all 30458
imp 30459 89
imp 30460 89
imp 374 30461
imp 30462 89
imp 30463 89
imp 332 30464
imp 30465 89
imp 30466 89
all 30467
imp 30468 89
spec 384 128 4433
spec 30469 5 30470
imp 819 281
imp 1092 30472
all 30473
all 30474
imp 30475 89
imp 1162 30476
imp 30477 89
imp 30478 89
all 30479
imp 30480 89
imp 30481 89
all 30482
imp 30483 89
imp 786 737
imp 770 30485
all 30486
all 30487
imp 30488 89
all 30489
imp 25980 371
imp 332 30491
all 30492
imp 819 737
imp 1092 30494
all 30495
all 30496
imp 30497 89
all 30498
imp 30499 89
imp 21359 30500
imp 30493 30501
imp 332 30502
imp 29168 737
imp 598 30504
all 30505
all 30506
imp 30507 89
all 30508
imp 30509 89
imp 26067 30510
imp 374 30511
imp 332 30512
all 30513
= 1592 608
imp 30515 89
all 30516
imp 30517 89
imp 30518 89
imp 605 30519
imp 30520 89
imp 30521 737
imp 598 30522
all 30523
all 30524
imp 30525 89
all 30526
imp 30527 89
imp 15011 30528
imp 374 30529
imp 332 30530
all 30531
all 30532
spec 750 142 4433
spec 30533 127 30534
spec 30514 17 30535
spec 30503 1 30536
mp 332 30537 4433
mp 30440 30538 4433
= 1425 30441
imp 30540 89
all 30541
imp 30542 89
= 1584 30455
imp 30544 89
all 30545
imp 30546 89
imp 30460 21359
imp 30547 30548
imp 123 26067
imp 26031 30550
all 30551
spec 140 142 4433
spec 30552 6266 30553
spec 30549 1 30554
= 6266 6266
spec 30541 5 4433
refl 6266
law 30558
mp 30556 30557 30559
intro 30560
mp 30543 30555 30561
mp 30446 30562 4433
mp 4661 30539 30563
imp 29168 281
imp 1261 30565
all 30566
all 30567
imp 30568 89
imp 3342 30569
imp 30570 89
imp 30571 89
all 30572
imp 30573 89
imp 30574 89
all 30575
imp 30576 89
= 649 28731
imp 30578 89
all 30579
imp 30580 89
* 1 28731
+ 30582 142
= 5 30583
imp 30584 89
all 30585
imp 30586 89
imp 30587 89
imp 30581 30588
imp 30589 89
= 142 28833
imp 30591 89
all 30592
imp 30593 89
imp 30594 89
imp 28831 30595
imp 30596 89
= 127 28833
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
imp 28831 30602
imp 30603 89
imp 30597 30604
imp 1092 30605
all 30606
all 30607
imp 30608 89
imp 30590 30609
imp 30610 89
imp 30611 89
all 30612
imp 25980 503
imp 332 30614
all 30615
imp 21363 584
imp 332 30617
all 30618
* 876 142
s 30620
= 184 30621
imp 30622 89
all 30623
imp 30624 89
* 1 30621
+ 30626 17
= 5 30627
imp 30628 89
all 30629
imp 30630 89
imp 30631 89
imp 30625 30632
imp 30633 89
= 282 608
imp 30635 89
all 30636
imp 30637 89
imp 30638 89
imp 605 30639
imp 30640 89
imp 30641 622
imp 1261 30642
all 30643
all 30644
imp 30645 89
imp 30634 30646
imp 30647 89
imp 30648 89
all 30649
imp 30650 89
imp 367 30651
imp 30619 30652
imp 580 30653
imp 367 455
imp 332 30655
all 30656
= 5 25449
imp 30658 89
all 30659
imp 30660 89
imp 30661 89
imp 25448 30662
imp 30663 89
= 599 779
imp 30665 89
all 30666
imp 30667 89
imp 30668 89
imp 776 30669
imp 30670 89
= 127 779
imp 30672 89
all 30673
imp 30674 89
imp 30675 89
imp 776 30676
imp 30677 89
imp 30671 30678
imp 598 30679
all 30680
all 30681
imp 30682 89
imp 30664 30683
imp 30684 89
imp 30685 89
all 30686
imp 30687 89
imp 451 30688
imp 30657 30689
imp 447 30690
all 30691
spec 638 1 4433
spec 637 5 30693
spec 30692 127 30694
spec 30654 17 30695
mp 328 30696 4433
mp 30616 30697 4433
= 30456 17
imp 30699 89
all 30700
imp 30701 89
= 128 30455
imp 30703 89
all 30704
imp 30705 89
+ 606 142
= 143 30707
imp 30708 89
all 30709
imp 30710 89
+ 30707 1
= 30712 5
imp 30713 89
all 30714
imp 30715 89
imp 30716 722
imp 30711 30717
spec 16899 30441 16900
spec 30718 5 30719
= 14299 30441
spec 30704 282 4433
spec 8290 282 8291
mp 30721 30722 30723
intro 30724
mp 30706 30720 30725
mp 30702 30726 4433
mp 132 30698 30727
imp 29191 281
imp 1373 30729
all 30730
all 30731
imp 30732 89
imp 4367 30733
imp 30734 89
imp 30735 89
all 30736
imp 30737 89
imp 30738 89
all 30739
imp 30740 89
spec 30739 1 4433
imp 819 30604
imp 1092 30743
all 30744
all 30745
imp 30746 89
imp 30590 30747
imp 30748 89
spec 30572 17 4433
mp 30590 4433 4433
= 282 29100
imp 30752 89
all 30753
imp 30754 89
imp 30755 89
imp 29098 30756
imp 30757 89
= 142 29100
imp 30759 89
all 30760
imp 30761 89
imp 30762 89
imp 29098 30763
imp 30764 89
imp 30758 30765
imp 12459 30766
= 282 779
imp 30768 89
all 30769
imp 30770 89
imp 30771 89
imp 776 30772
imp 30773 89
imp 30671 30774
imp 1373 30775
all 30776
spec 30777 5 4433
spec 30767 1 30778
mp 1092 30779 4433
* 386 810
s 30781
= 7 30782
imp 30783 89
all 30784
imp 30785 89
* 1 30782
+ 30787 5
= 1330 30788
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
imp 30786 30793
imp 30794 89
imp 30795 30758
imp 12459 30796
imp 29191 30671
imp 1373 30798
all 30799
spec 30800 5 4433
spec 30797 1 30801
mp 1092 30802 4433
mp 819 30803 4433
mp 30597 30780 30804
intro 30805
intro 30806
gen 30807
gen 30808
mp 30746 30751 30809
intro 30810
mp 30749 30750 30811
intro 30812
mp 30574 30742 30813
intro 30814
intro 30815
mp 30608 4433 4433
intro 30817
intro 30818
mp 30610 4433 30819
intro 30820
dne 30821
mp 30608 30816 30822
intro 30823
intro 30751
intro 30825
mp 30610 4433 30826
intro 30827
dne 30828
mp 30590 30824 30829
intro 30830
mp 30611 30831 4433
mp 30741 4433 30832
intro 30833
gen 30834
mp 30613 30728 30835
intro 30836
dne 30837
mp 30577 4433 30838
intro 30839
gen 30840
mp 30490 30564 30841
intro 30842
dne 30843
intro 30844
mp 30446 4433 4433
intro 30846
intro 30847
mp 30448 4433 30848
intro 30849
dne 30850
mp 30446 30845 30851
intro 30852
mp 30440 4433 4433
intro 30854
intro 30855
mp 30448 4433 30856
intro 30857
dne 30858
mp 30440 30853 30859
intro 30860
mp 30449 4433 4433
intro 30862
intro 30863
mp 30451 4433 30864
intro 30865
dne 30866
mp 30449 30861 30867
intro 30868
mp 332 4433 4433
intro 30870
intro 30871
mp 30451 4433 30872
intro 30873
dne 30874
mp 332 30869 30875
intro 30876
mp 30452 30877 4433
mp 30484 4433 30878
intro 30879
gen 30880
mp 30454 30471 30881
intro 30882
dne 30883
gen 30884
gen 30885
gen 30886
gen 30887
mp 803 30437 30888
intro 30889
imp 786 30604
imp 2393 30891
all 30892
all 30893
imp 30894 89
all 30895
imp 30896 89
imp 367 30897
all 30898
spec 30898 5 4433
mp 6430 30900 6470
intro 30901
= 184 648
imp 30903 89
all 30904
imp 30905 89
imp 30906 30891
all 30907
all 30908
imp 30909 89
all 30910
imp 30911 89
imp 510 30912
imp 30898 30913
all 30914
imp 266 738
all 30916
all 30917
imp 30918 89
all 30919
imp 30920 89
imp 5181 30921
ind 30898
= 0 274
imp 30924 89
all 30925
imp 30926 89
imp 30927 89
imp 272 30928
imp 30929 89
imp 28840 30930
imp 266 30931
all 30932
all 30933
spec 30919 0 4433
mp 30934 30935 29809
intro 30936
intro 30937
mp 30922 30923 30938
mp 367 4433 4433
= 184 650
imp 30941 89
all 30942
imp 30943 89
imp 819 622
imp 30944 30945
all 30946
all 30947
imp 30948 89
all 30949
imp 30950 89
imp 29107 89
all 30952
imp 786 89
all 30954
imp 30955 89
= 810 274
imp 30957 89
all 30958
imp 30959 89
imp 30960 89
imp 272 30961
imp 30962 89
imp 30963 89
all 30964
imp 30965 89
all 30966
spec 423 282 4433
spec 30967 142 30968
spec 30956 5 30969
imp 29168 30678
imp 880 30971
all 30972
all 30973
imp 30974 89
all 30975
imp 30976 89
* 648 282
s 30978
= 184 30979
imp 30980 89
all 30981
imp 30982 89
* 1 30979
+ 30984 17
= 5 30985
imp 30986 89
all 30987
imp 30988 89
imp 30989 89
imp 30983 30990
imp 30991 89
imp 30774 30678
imp 770 30993
all 30994
all 30995
imp 30996 89
imp 30992 30997
imp 30998 89
imp 30999 89
all 31000
imp 25980 2444
imp 332 31002
all 31003
* 650 599
s 31005
= 184 31006
imp 31007 89
all 31008
imp 31009 89
* 1 31006
+ 31011 17
= 5 31012
imp 31013 89
all 31014
imp 31015 89
imp 31016 89
imp 31010 31017
imp 31018 89
= 599 812
imp 31020 89
all 31021
imp 31022 89
imp 31023 89
imp 809 31024
imp 31025 89
= 127 812
imp 31027 89
all 31028
imp 31029 89
imp 31030 89
imp 809 31031
imp 31032 89
imp 31026 31033
imp 1092 31034
all 31035
all 31036
imp 31037 89
imp 31019 31038
imp 31039 89
imp 31040 89
all 31041
imp 31042 89
imp 25980 31043
imp 31004 31044
imp 8525 31045
imp 367 2826
imp 332 31047
all 31048
= 5 30264
imp 31050 89
all 31051
imp 31052 89
imp 31053 89
imp 30263 31054
imp 31055 89
= 606 29161
imp 31057 89
all 31058
imp 31059 89
imp 31060 89
imp 29159 31061
imp 31062 89
= 127 29161
imp 31064 89
all 31065
imp 31066 89
imp 31067 89
imp 29159 31068
imp 31069 89
imp 31063 31070
imp 598 31071
all 31072
all 31073
imp 31074 89
imp 31056 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
imp 21363 31080
imp 31049 31081
imp 4386 31082
all 31083
= 777 608
imp 31085 89
all 31086
imp 31087 89
imp 31088 89
imp 605 31089
imp 31090 89
imp 31091 622
imp 598 31092
all 31093
all 31094
imp 31095 89
imp 594 31096
imp 31097 89
imp 31098 89
all 31099
imp 31100 89
imp 367 31101
imp 587 31102
imp 580 31103
all 31104
all 31105
spec 638 5 4433
spec 31106 127 31107
spec 31084 17 31108
spec 31046 1 31109
mp 447 31110 4433
imp 5228 89
all 31112
imp 31113 89
imp 31114 2444
imp 332 31115
spec 31116 1 4433
mp 332 31117 4433
= 143 599
imp 31119 89
all 31120
imp 31121 89
imp 4661 123
imp 20624 31123
spec 140 1 4433
spec 139 127 31125
spec 31124 282 31126
mp 451 31127 4433
mp 31122 31128 4433
mp 21363 31118 31129
intro 31130
intro 31131
gen 31132
mp 458 31111 31133
= 2556 142
imp 31135 89
all 31136
imp 31137 89
imp 15011 123
imp 5227 31139
spec 139 599 31125
spec 31140 127 31141
* 648 606
s 31143
= 7 31144
imp 31145 89
all 31146
imp 31147 89
* 1 31144
+ 31149 5
= 777 31150
imp 31151 89
all 31152
imp 31153 89
imp 31154 89
imp 31148 31155
imp 31156 89
imp 6560 89
all 31158
imp 31159 89
imp 31157 31160
= 8 810
imp 31162 89
all 31163
imp 31164 89
imp 819 31165
all 31166
= 8 1330
imp 31168 89
all 31169
imp 31170 89
imp 30252 31171
all 31172
all 31173
spec 643 599 4433
spec 31174 282 31175
spec 31167 17 31176
spec 31161 1 31177
mp 29107 31178 4433
mp 31114 31142 31179
mp 31138 31180 4433
mp 451 31134 31181
imp 29191 31033
imp 15471 31183
all 31184
all 31185
imp 31186 89
all 31187
imp 31188 89
spec 31187 1 4433
imp 7750 89
= 752 606
imp 31192 89
all 31193
imp 31194 89
= 599 30365
imp 31196 89
all 31197
imp 31198 89
imp 31199 89
imp 30364 31200
imp 31201 89
= 142 30365
imp 31203 89
all 31204
imp 31205 89
imp 31206 89
imp 30364 31207
imp 31208 89
imp 31202 31209
imp 31195 31210
= 282 29161
imp 31212 89
all 31213
imp 31214 89
imp 31215 89
imp 29159 31216
imp 31217 89
imp 31063 31218
imp 1261 31219
all 31220
spec 31221 5 4433
spec 31211 1 31222
mp 770 31223 4433
* 386 1330
s 31225
= 7 31226
imp 31227 89
all 31228
imp 31229 89
* 1 31226
+ 31231 5
= 1592 31232
imp 31233 89
all 31234
imp 31235 89
imp 31236 89
imp 31230 31237
imp 31238 89
imp 31239 31202
imp 31195 31240
imp 29215 31063
imp 1261 31242
all 31243
spec 31244 5 4433
spec 31241 1 31245
mp 770 31246 4433
mp 29168 31247 4433
mp 30774 31224 31248
intro 31249
spec 29306 282 29307
spec 6778 282 6779
mp 880 31252 4433
mp 20629 31251 31253
mp 31191 31254 4433
mp 770 31250 31255
mp 30678 4433 31256
intro 31257
* 6 777
s 31259
= 184 31260
imp 31261 89
all 31262
imp 31263 89
* 1 31260
+ 31265 17
= 142 31266
imp 31267 89
all 31268
imp 31269 89
imp 31270 89
imp 31264 31271
imp 31272 89
subst 2003 5 282 4433 5212
* 876 810
s 31275
= 7 31276
imp 31277 89
all 31278
imp 31279 89
* 1 31276
+ 31281 5
= 1330 31282
imp 31283 89
all 31284
imp 31285 89
imp 31286 89
imp 31280 31287
imp 31288 89
* 1377 777
s 31290
= 7 31291
imp 31292 89
all 31293
imp 31294 89
* 1 31291
+ 31296 5
= 142 31297
imp 31298 89
all 31299
imp 31300 89
imp 31301 89
imp 31295 31302
imp 31303 89
= 649 31276
imp 31305 89
all 31306
imp 31307 89
+ 31281 142
= 1330 31309
imp 31310 89
all 31311
imp 31312 89
imp 31313 89
imp 31308 31314
imp 31315 89
* 1377 1330
s 31317
= 3330 31318
imp 31319 89
all 31320
imp 31321 89
* 1 31318
+ 31323 282
= 1592 31324
imp 31325 89
all 31326
imp 31327 89
imp 31328 89
imp 31322 31329
imp 31330 89
= 7 31318
imp 31332 89
all 31333
imp 31334 89
+ 31323 5
= 1592 31336
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
imp 31335 31341
imp 31342 89
imp 31343 7221
imp 31331 31344
* 2871 1592
s 31346
= 184 31347
imp 31348 89
all 31349
imp 31350 89
* 1 31347
+ 31352 17
= 2563 31353
imp 31354 89
all 31355
imp 31356 89
imp 31357 89
imp 31351 31358
imp 31359 89
= 7 31347
imp 31361 89
all 31362
imp 31363 89
+ 31352 5
= 2563 31365
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
imp 31364 31370
imp 31371 89
imp 31372 119
imp 31360 31373
all 31374
* 386 2563
s 31376
= 184 31377
imp 31378 89
all 31379
imp 31380 89
* 1 31377
+ 31382 17
= 4010 31383
imp 31384 89
all 31385
imp 31386 89
imp 31387 89
imp 31381 31388
imp 31389 89
= 7 31377
imp 31391 89
all 31392
imp 31393 89
+ 31382 5
= 4010 31395
imp 31396 89
all 31397
imp 31398 89
imp 31399 89
imp 31394 31400
imp 31401 89
imp 31402 119
imp 31390 31403
all 31404
all 31405
= 4556 549
imp 31407 89
all 31408
imp 31409 89
imp 31410 89
imp 547 31411
imp 31412 89
= 4556 704
imp 31414 89
all 31415
imp 31416 89
imp 31417 89
imp 703 31418
imp 31419 89
imp 31420 119
imp 31413 31421
all 31422
all 31423
all 31424
spec 717 810 4433
spec 31425 777 31426
spec 31406 282 31427
spec 31375 127 31428
spec 31345 1 31429
mp 31316 31430 4433
mp 31289 31431 4433
subst 31304 127 1 31432 4433
intro 31433
* 6 1330
s 31435
= 184 31436
imp 31437 89
all 31438
imp 31439 89
* 1 31436
+ 31441 17
= 1592 31442
imp 31443 89
all 31444
imp 31445 89
imp 31446 89
imp 31440 31447
imp 31448 89
subst 2827 282 5 31274 5205
subst 31449 5 282 31450 4433
mp 31289 31434 31451
subst 31273 282 5 31274 31452
mp 30678 4433 31453
intro 31454
mp 31191 31258 31455
intro 31456
dne 31457
intro 31458
intro 31459
gen 31460
gen 31461
mp 30974 31190 31462
intro 31463
intro 31464
mp 30996 4433 4433
intro 31466
intro 31467
mp 30998 4433 31468
intro 31469
dne 31470
mp 30996 31465 31471
intro 31472
mp 30992 4433 4433
intro 31474
intro 31475
mp 30998 4433 31476
intro 31477
dne 31478
mp 30992 31473 31479
intro 31480
mp 30999 31481 4433
mp 31189 4433 31482
intro 31483
gen 31484
mp 31001 31182 31485
intro 31486
dne 31487
mp 30977 4433 31488
intro 31489
gen 31490
mp 30953 30970 31491
intro 31492
dne 31493
mp 30951 4433 31494
intro 31495
gen 31496
mp 30896 30940 31497
intro 31498
dne 31499
intro 31500
= 25 183
imp 31502 89
all 31503
imp 31504 89
imp 201 123
imp 31505 31506
spec 139 208 31125
spec 31507 17 31508
spec 117 1 4433
mp 117 31509 31510
mp 510 31511 4433
mp 367 31501 31512
intro 31513
intro 31514
gen 31515
mp 30915 30939 31516
mp 30899 30902 31517
intro 31518
intro 31519
intro 31520
gen 31521
gen 31522
gen 31523
gen 31524
mp 751 30890 31525
intro 31526
+ 557 5
= 31528 282
imp 31529 89
all 31530
imp 31531 89
imp 31532 89
imp 703 31533
imp 31534 89
+ 557 17
= 31536 282
imp 31537 89
all 31538
imp 31539 89
imp 31540 89
imp 547 31541
imp 31542 89
= 752 30979
imp 31544 89
all 31545
imp 31546 89
* 30979 1
+ 31548 127
= 31549 599
imp 31550 89
all 31551
imp 31552 89
imp 31553 89
imp 31547 31554
imp 31555 89
= 7 30979
imp 31557 89
all 31558
imp 31559 89
+ 31548 5
= 31561 599
imp 31562 89
all 31563
imp 31564 89
imp 31565 89
imp 31560 31566
imp 31567 89
imp 31568 2351
imp 31556 31569
* 31006 1
+ 31571 17
= 31572 606
imp 31573 89
all 31574
imp 31575 89
imp 31576 89
imp 31010 31577
imp 31578 89
= 7 31006
imp 31580 89
all 31581
imp 31582 89
+ 31571 5
= 31584 606
imp 31585 89
all 31586
imp 31587 89
imp 31588 89
imp 31583 31589
imp 31590 89
imp 31591 119
imp 31579 31592
all 31593
= 674 777
imp 31595 89
all 31596
imp 31597 89
imp 31598 89
imp 673 31599
imp 31600 89
= 392 777
imp 31602 89
all 31603
imp 31604 89
imp 31605 89
imp 390 31606
imp 31607 89
imp 31608 119
imp 31601 31609
all 31610
all 31611
spec 693 142 4433
spec 31612 267 31613
spec 31594 5 31614
spec 31570 1 31615
+ 30984 5
= 599 31617
imp 31618 89
all 31619
imp 31620 89
imp 31621 89
imp 31560 31622
imp 31623 89
imp 31624 31568
* 601 1
+ 31626 5
= 31627 606
imp 31628 89
all 31629
imp 31630 89
imp 31631 89
imp 605 31632
imp 31633 89
imp 615 31634
all 31635
= 777 274
imp 31637 89
all 31638
imp 31639 89
imp 31640 89
imp 272 31641
imp 31642 89
= 406 777
imp 31644 89
all 31645
imp 31646 89
imp 31647 89
imp 272 31648
imp 31649 89
imp 31643 31650
all 31651
all 31652
spec 698 142 4433
spec 31653 127 31654
spec 31636 17 31655
spec 31625 5 31656
mp 556 31657 4433
mp 31543 31616 31658
spec 31625 1 31656
mp 711 31660 4433
mp 31535 31659 31661
intro 31662
intro 31663
gen 31664
gen 31665
gen 31666
gen 31667
gen 31668
mp 718 31527 31669
intro 31670
mp 272 4433 4433
intro 31672
intro 31673
mp 280 4433 31674
intro 31675
dne 31676
mp 272 4433 31677
mp 278 4433 4433
intro 31679
intro 31680
mp 280 4433 31681
intro 31682
dne 31683
spec 31538 1 4433
* 515 5
+ 31686 17
= 31687 1
subst 2899 142 274 4433 21488
= 31687 42
= 557 548
spec 66 268 4433
spec 31691 1 31692
refl 406
law 31694
subst 31690 405 273 31693 31695
subst 31688 274 142 31689 31696
mp 407 31685 31697
intro 31698
mp 31540 4433 31699
intro 31700
gen 31701
mp 277 31684 31702
intro 31703
dne 31704
mp 410 31678 31705
intro 31706
intro 31707
gen 31708
gen 31709
gen 31710
gen 31711
mp 699 31671 31712
intro 31713
imp 660 89
all 31715
+ 655 17
= 656 31717
= 3791 3397
imp 31719 25904
spec 21480 17 21481
spec 31720 655 31721
+ 25057 142
= 31723 1
+ 25045 127
+ 25057 127
= 31725 31726
= 752 650
imp 31728 89
all 31729
imp 31730 89
= 649 876
imp 31732 89
all 31733
imp 31734 89
+ 1112 127
= 31736 599
+ 25045 142
= 31738 599
imp 31739 219
imp 31737 31740
imp 31735 31741
= 3330 1377
imp 31743 89
all 31744
imp 31745 89
+ 1265 142
= 31747 606
* 876 1
+ 31749 282
= 31750 606
imp 31751 219
imp 31748 31752
imp 31746 31753
all 31754
= 3707 2871
imp 31756 89
all 31757
imp 31758 89
+ 1378 282
= 31760 777
* 1377 1
+ 31762 17
= 31763 777
imp 31764 219
imp 31761 31765
imp 31759 31766
all 31767
all 31768
= 649 3479
imp 31770 89
all 31771
imp 31772 89
+ 2872 127
= 31774 810
* 2871 1
+ 31776 17
= 31777 810
imp 31778 219
imp 31775 31779
imp 31773 31780
all 31781
all 31782
all 31783
all 21411
spec 668 282 4433
spec 31785 142 31786
spec 31784 17 31787
spec 31769 127 31788
spec 31755 1 31789
spec 31742 5 31790
mp 31731 31791 4433
mp 660 31792 4433
mp 657 31793 4433
mp 123 7022 31794
= 3330 876
imp 31796 89
all 31797
imp 31798 89
= 31723 599
= 31725 599
imp 31801 367
imp 31800 31802
imp 31799 31803
= 3707 1377
imp 31805 89
all 31806
imp 31807 89
+ 1265 282
= 31809 606
+ 31749 142
= 31811 606
imp 31812 219
imp 31810 31813
imp 31808 31814
all 31815
= 3813 2871
imp 31817 89
all 31818
imp 31819 89
+ 1378 599
= 31821 777
imp 31822 31765
imp 31820 31823
all 31824
all 31825
spec 31784 127 31787
spec 31826 17 31827
spec 31816 5 31828
spec 31804 1 31829
mp 654 31830 4433
mp 657 31831 4433
mp 660 31832 4433
mp 219 31795 31833
subst 2003 5 1 31834 5212
subst 3608 1 5 31835 6730
refl 31717
law 31837
subst 31727 5 1 31836 31838
= 1 31736
refl 659
law 31841
subst 31840 659 282 4433 31842
subst 5209 659 31717 31839 31843
subst 31724 282 31717 31844 4433
mp 31718 31722 31845
mp 15906 4433 31846
intro 31847
gen 31848
mp 31716 4433 31849
intro 31850
dne 31851
mp 37 4433 31852
intro 31853
gen 31854
mp 677 4433 31855
intro 31856
dne 31857
intro 31858
mp 685 4433 4433
intro 31860
intro 31861
mp 687 4433 31862
intro 31863
dne 31864
mp 685 31859 31865
intro 31866
mp 390 4433 4433
intro 31868
intro 31869
mp 687 4433 31870
intro 31871
dne 31872
mp 390 31867 31873
intro 31874
mp 688 31875 4433
intro 31876
mp 678 4433 4433
intro 31878
intro 31879
mp 680 4433 31880
intro 31881
dne 31882
mp 678 31877 31883
intro 31884
intro 23448
intro 31886
mp 680 4433 31887
intro 31888
dne 31889
mp 673 31885 31890
intro 31891
mp 681 31892 4433
intro 31893
intro 31894
gen 31895
gen 31896
gen 31897
gen 31898
mp 694 31714 31899
intro 31900
s 31723
+ 31902 1
= 31903 31723
imp 31904 89
all 31905
imp 31906 89
spec 196 656 4433
+ 31736 1
= 31909 31723
imp 31910 89
all 31911
imp 31912 89
= 31903 31736
imp 31914 89
all 31915
imp 31916 89
+ 25486 282
s 31918
+ 31919 1
+ 24753 142
= 31920 31921
imp 31922 89
all 31923
imp 31924 89
+ 31921 1
= 31926 5
imp 31927 89
all 31928
imp 31929 89
= 31920 5
imp 31931 89
all 31932
imp 31933 89
imp 31930 31934
imp 31925 31935
* 1377 142
+ 31937 599
s 31938
+ 31939 1
= 31940 17
imp 31941 89
all 31942
imp 31943 89
= 31940 5
imp 31945 89
all 31946
imp 31947 89
imp 123 31948
imp 31944 31949
all 31950
s 656
spec 140 31952 4433
spec 31951 659 31953
spec 31936 656 31954
+ 25057 650
+ 31956 1
= 31957 31736
imp 31958 89
all 31959
imp 31960 89
= 31903 31956
imp 31962 89
all 31963
imp 31964 89
+ 25486 876
= 31920 31966
imp 31967 89
all 31968
imp 31969 89
+ 31966 1
= 31971 5
imp 31972 89
all 31973
imp 31974 89
imp 31975 31934
imp 31970 31976
+ 655 648
spec 31951 31978 31953
spec 31977 659 31979
+ 25057 648
+ 31981 1
= 31982 31956
imp 31983 89
all 31984
imp 31985 89
= 31903 31981
imp 31987 89
all 31988
imp 31989 89
+ 25486 650
= 31920 31991
imp 31992 89
all 31993
imp 31994 89
+ 31991 1
= 31996 5
imp 31997 89
all 31998
imp 31999 89
imp 32000 31934
imp 31995 32001
+ 655 386
spec 31951 32003 31953
spec 32002 31978 32004
= 31952 32003
= 31902 1
imp 32007 31934
spec 125 31952 4433
spec 32008 32003 32009
= 1 31981
addS 655 127
law 32012
refl 32003
law 32014
subst 32011 32003 31952 32013 32015
mp 32006 32010 32016
mp 31990 32005 32017
+ 25057 1
= 32019 25057
imp 32020 89
all 32021
imp 32022 89
+ 25486 1
= 32024 25486
imp 32025 89
all 32026
imp 32027 89
+ 25486 5
= 31996 32029
imp 32030 89
all 32031
imp 32032 89
imp 8047 32033
imp 32028 32034
+ 31937 1
= 32036 31937
imp 32037 89
all 32038
imp 32039 89
+ 31937 17
+ 32041 1
+ 31937 5
= 32042 32043
imp 32044 89
all 32045
imp 32046 89
imp 123 32047
imp 32040 32048
all 32049
+ 29473 1
= 32051 127
imp 32052 89
all 32053
imp 32054 89
+ 29473 17
+ 32056 1
= 32057 150
imp 32058 89
all 32059
imp 32060 89
imp 123 32061
imp 32055 32062
all 32063
all 32064
spec 159 655 4433
spec 32065 655 32066
spec 32050 386 32067
spec 32035 648 32068
spec 107 655 4433
mp 32023 32069 32070
mp 654 32071 4433
mp 31986 32018 32072
mp 31965 31980 32073
+ 1112 1
= 32075 31736
imp 32076 89
all 32077
imp 32078 89
= 31957 1112
imp 32080 89
all 32081
imp 32082 89
= 31971 24753
imp 32084 89
all 32085
imp 32086 89
= 24754 5
imp 32088 89
all 32089
imp 32090 89
imp 32091 31975
imp 32087 32092
+ 31937 1377
+ 32094 1
= 32095 17
imp 32096 89
all 32097
imp 32098 89
= 32095 5
imp 32100 89
all 32101
imp 32102 89
imp 123 32103
imp 32099 32104
all 32105
spec 140 31978 4433
spec 32106 658 32107
spec 32093 659 32108
* 650 183
+ 32110 1
= 32111 1112
imp 32112 89
all 32113
imp 32114 89
= 31957 32110
imp 32116 89
all 32117
imp 32118 89
* 876 386
= 31971 32120
imp 32121 89
all 32122
imp 32123 89
+ 32120 1
= 32125 5
imp 32126 89
all 32127
imp 32128 89
imp 32129 31975
imp 32124 32130
* 648 6
spec 32106 32132 32107
spec 32131 658 32133
= 31978 32132
= 31956 1
imp 32136 31975
spec 125 31978 4433
spec 32137 32132 32138
= 1 32110
mulS 648 5
law 32141
refl 32132
law 32143
subst 32140 32132 31978 32142 32144
mp 32135 32139 32145
mp 32119 32134 32146
= 32125 1265
imp 32148 89
all 32149
imp 32150 89
imp 5577 32151
imp 16016 32152
= 3813 1377
imp 32154 89
all 32155
imp 32156 89
= 24762 1378
imp 32158 89
all 32159
imp 32160 89
imp 123 32161
imp 32157 32162
all 32163
= 4509 127
imp 32165 89
all 32166
imp 32167 89
* 2871 17
+ 32169 1
= 32170 163
imp 32171 89
all 32172
imp 32173 89
imp 123 32174
imp 32168 32175
all 32176
all 32177
spec 172 648 4433
spec 32178 648 32179
spec 32164 6 32180
spec 32153 1 32181
mp 16012 32182 16033
mp 201 32183 4433
mp 32115 32147 32184
mp 32083 32109 32185
= 659 659
spec 32077 17 4433
mp 32187 32188 31842
intro 32189
mp 32079 32186 32190
mp 31961 32074 32191
mp 31917 31955 32192
= 659 656
= 31736 1
imp 32195 31930
spec 125 659 4433
spec 32196 656 32197
= 1 31723
refl 656
law 32200
subst 32199 656 282 4433 32201
subst 32195 282 656 32202 4433
mp 32194 32198 32203
mp 31913 32193 32204
mp 31907 31908 32205
intro 32206
mp 201 32207 8120
intro 32208
dne 32209
intro 32210
intro 32211
intro 32212
gen 32213
gen 32214
gen 32215
gen 32216
gen 32217
gen 32218
mp 669 31901 32219
intro 32220
imp 3608 89
spec 225 1 4433
spec 224 5 32223
mp 219 32224 23172
spec 6751 1 6752
subst 3608 1 5 4433 6730
mp 119 32226 32227
mp 123 4433 32228
intro 32229
mp 32222 32225 32230
intro 32231
gen 32232
gen 32233
mp 647 32221 32234
intro 32235
+ 5 273
= 32237 142
spec 20622 273 4433
* 5 515
+ 17 32240
= 32241 1
spec 6366 273 6367
subst 32242 274 142 31689 32243
mp 32238 32239 32244
intro 32245
mp 20624 4433 32246
intro 32247
gen 32248
mp 277 31684 32249
intro 32250
dne 32251
intro 32252
gen 32253
gen 32254
gen 32255
gen 32256
mp 644 32236 32257
intro 32258
s 21435
* 32260 1
* 30979 17
s 32262
= 32261 32263
imp 32264 89
all 32265
imp 32266 89
imp 2304 32267
all 32268
imp 32269 89
all 32270
imp 219 455
imp 332 32272
all 32273
* 6 599
s 32275
* 32276 1
* 29094 17
s 32278
= 32277 32279
imp 32280 89
all 32281
imp 32282 89
imp 510 32283
all 32284
imp 32285 89
all 32286
imp 32287 89
imp 32274 32288
imp 447 32289
spec 529 17 4433
spec 32290 5 32291
mp 580 32292 4433
mp 587 32293 4433
+ 30984 127
= 5 32295
imp 32296 89
all 32297
imp 32298 89
imp 32299 89
imp 31547 32300
imp 32301 89
imp 786 30678
imp 770 32303
all 32304
all 32305
imp 32306 89
imp 32302 32307
imp 32308 89
imp 32309 89
all 32310
imp 32311 89
s 31686
* 514 282
+ 32314 17
* 32313 32315
+ 282 32316
= 32317 549
imp 32318 89
all 32319
imp 32320 89
imp 32321 89
imp 547 32322
imp 32323 89
* 31006 127
s 32325
* 31005 606
+ 32327 142
* 32326 32328
+ 606 32329
= 32330 608
imp 32331 89
all 32332
imp 32333 89
imp 32334 89
imp 605 32335
imp 32336 89
imp 615 32337
imp 598 32338
all 32339
all 32340
imp 32341 89
imp 32324 32342
imp 32343 89
s 405
* 267 142
+ 32346 5
* 32345 32347
+ 142 32348
spec 32310 32349 4433
= 25 514
imp 32351 89
all 32352
imp 32353 89
imp 136 6777
spec 190 5 4433
spec 32355 267 32356
= 143 514
imp 32358 89
all 32359
imp 32360 89
imp 4661 136
imp 21351 32362
imp 123 722
imp 1410 32364
all 32365
spec 140 5 4433
spec 32366 127 32367
spec 32363 267 32368
mp 20539 32369 4433
+ 6410 1
= 32371 514
imp 32372 89
all 32373
imp 32374 89
= 143 6410
imp 32376 89
all 32377
imp 32378 89
* 51 282
= 1425 32380
imp 32381 89
all 32382
imp 32383 89
+ 32380 1
= 32385 5
imp 32386 89
all 32387
imp 32388 89
imp 32389 4661
imp 32384 32390
imp 123 21359
imp 26013 32392
all 32393
spec 140 127 4433
spec 32394 6343 32395
spec 32391 267 32396
= 127 6343
spec 23059 6343 23060
= 1 6410
spec 56 127 4433
refl 6343
law 32402
subst 32400 6343 127 32401 32403
mp 32398 32399 32404
mp 32379 32397 32405
= 32385 655
imp 32407 89
all 32408
imp 32409 89
imp 4661 32410
imp 17909 32411
+ 6332 1
= 32413 1112
imp 32414 89
all 32415
imp 32416 89
imp 123 32417
imp 16093 32418
all 32419
= 32413 163
imp 32421 89
all 32422
imp 32423 89
imp 123 32424
imp 580 32425
all 32426
all 32427
spec 172 51 4433
spec 32428 183 32429
spec 32420 127 32430
spec 32412 127 32431
mp 17905 32432 17918
spec 107 127 4433
mp 7976 32433 32434
mp 32375 32406 32435
mp 32361 32370 32436
mp 32354 32357 32437
mp 547 4433 32438
* 1 32347
+ 32440 142
* 32441 268
+ 32442 5
= 32349 32443
spec 32319 32441 4433
s 557
* 32446 32315
+ 282 32447
* 1 32315
+ 32449 282
* 32450 515
+ 32451 17
= 32448 32452
s 31548
* 30978 599
+ 32455 5
* 32454 32456
+ 599 32457
* 1 32456
+ 32459 599
* 32460 30979
+ 32461 5
= 32458 32462
all 32463
s 31571
* 31005 17
+ 32466 5
* 32465 32467
+ 17 32468
* 1 32467
+ 32470 17
* 32471 31006
+ 32472 5
= 32469 32473
all 32474
all 32475
spec 542 267 4433
spec 32476 142 32477
spec 32464 5 32478
spec 32453 1 32479
mp 32444 32445 32480
intro 32481
mp 32321 32439 32482
intro 32483
mp 32324 4433 32484
= 31626 32329
imp 32486 89
all 32487
imp 32488 89
* 30227 1
= 32490 5
imp 32491 89
all 32492
imp 32493 89
+ 777 5
= 32495 30264
imp 32496 89
all 32497
imp 32498 89
imp 32499 89
imp 30263 32500
imp 32501 89
imp 32494 32502
imp 30271 32503
+ 32455 127
* 32263 32505
= 184 30273
imp 32507 89
all 32508
imp 32509 89
+ 30278 17
= 810 32511
imp 32512 89
all 32513
imp 32514 89
imp 32515 89
imp 32510 32516
imp 32517 89
* 30273 1
= 32519 5
imp 32520 89
all 32521
imp 32522 89
+ 810 5
= 32524 32511
imp 32525 89
all 32526
imp 32527 89
imp 32528 89
imp 32510 32529
imp 32530 89
imp 32523 32531
imp 32518 32532
all 32533
= 184 30782
imp 32535 89
all 32536
imp 32537 89
+ 30787 17
= 1330 32539
imp 32540 89
all 32541
imp 32542 89
imp 32543 89
imp 32538 32544
imp 32545 89
* 30782 1
= 32547 5
imp 32548 89
all 32549
imp 32550 89
+ 1330 5
= 32552 32539
imp 32553 89
all 32554
imp 32555 89
imp 32556 89
imp 32538 32557
imp 32558 89
imp 32551 32559
imp 32546 32560
all 32561
all 32562
= 1592 549
imp 32564 89
all 32565
imp 32566 89
imp 32567 89
imp 547 32568
imp 32569 89
+ 1592 5
= 32571 549
imp 32572 89
all 32573
imp 32574 89
imp 32575 89
imp 547 32576
imp 32577 89
imp 561 32578
imp 32570 32579
all 32580
all 32581
all 32582
spec 575 599 4433
spec 32583 282 32584
spec 32563 5 32585
spec 32534 1 32586
spec 32504 32506 32587
mp 615 32588 4433
= 31626 32326
imp 32590 89
all 32591
imp 32592 89
* 876 606
s 32594
* 32595 142
s 32596
= 32490 32597
imp 32598 89
all 32599
imp 32600 89
* 32597 5
= 32490 32602
imp 32603 89
all 32604
imp 32605 89
imp 32601 32606
= 32519 17
imp 32608 89
all 32609
imp 32610 89
= 32519 69
imp 32612 89
all 32613
imp 32614 89
imp 32611 32615
all 32616
spec 352 32260 4433
spec 32617 32263 32618
spec 32607 32505 32619
* 6 606
s 32621
* 32622 1
= 32623 32597
imp 32624 89
all 32625
imp 32626 89
imp 7094 32627
spec 32628 5 4433
mp 598 32629 4433
mp 32593 32620 32630
mp 32489 32589 32631
intro 32632
intro 32633
gen 32634
gen 32635
mp 32341 32485 32636
intro 32637
mp 32344 32350 32638
intro 32639
mp 32312 4433 32640
intro 32641
gen 32642
mp 32271 32294 32643
intro 32644
dne 32645
intro 32646
intro 32647
intro 32648
gen 32649
gen 32650
gen 32651
gen 32652
mp 639 32259 32653
intro 32654
mp 547 4433 4433
intro 32656
intro 32657
mp 555 4433 32658
intro 32659
dne 32660
mp 547 4433 32661
mp 553 4433 4433
intro 32663
intro 32664
mp 555 4433 32665
intro 32666
dne 32667
= 13766 32295
imp 32669 89
all 32670
imp 32671 89
= 31548 17
imp 32673 89
all 32674
+ 31011 142
= 13768 32676
imp 32677 89
all 32678
imp 32679 89
* 8 30979
+ 32681 127
= 13766 32682
spec 32678 8 4433
* 18 31006
+ 32685 142
= 3397 32686
* 5 30979
+ 32688 127
subst 2547 599 32689 4433 6584
* 17 31006
+ 32691 142
+ 32692 1
= 32693 32686
* 31006 5
= 1 32695
refl 31548
law 32697
subst 32696 31548 17 4433 32698
subst 1746 17 31548 32699 6152
+ 32692 32695
= 32701 1
* 1 20253
* 5 20253
+ 283 127
+ 32704 32705
+ 5 32706
+ 6157 32707
+ 32703 32708
+ 1 32709
= 1 32686
= 32686 1
+ 32704 283
+ 5 32713
+ 6157 32714
+ 32703 32715
+ 1 32716
+ 32717 127
* 5 10483
* 17 10483
+ 32720 13511
+ 17 32721
+ 1018 32722
+ 32719 32723
+ 5 32724
+ 32725 142
= 32726 1
+ 32716 127
+ 1 32728
+ 32724 142
+ 5 32730
= 32731 8
= 32730 1
+ 32715 127
+ 32703 32734
+ 32723 142
+ 32719 32736
+ 32719 1
= 32737 32738
= 32736 1
+ 32714 127
+ 6157 32741
+ 32722 142
+ 1018 32743
= 32744 6163
= 32743 1
+ 32713 127
+ 5 32747
+ 32721 142
+ 17 32749
= 32750 25
+ 32721 1
+ 13511 1
+ 32720 32753
= 32752 32754
* 127 10495
+ 32756 5
+ 32757 1
+ 32756 8
= 32758 32759
all 32760
spec 23 32704 4433
spec 32761 283 32762
spec 32755 127 32763
refl 32748
law 32765
subst 32751 32747 32706 32764 32766
+ 32722 1
+ 17 32752
= 32768 32769
spec 11749 32713 11750
spec 32770 127 32771
subst 32746 32748 32707 32767 32772
refl 32742
law 32774
subst 32745 32741 32707 32773 32775
+ 32723 1
+ 1018 32768
= 32777 32778
+ 22239 5
+ 32780 1
+ 22239 8
= 32781 32782
all 32783
spec 23 6157 4433
spec 32784 32714 32785
spec 32779 127 32786
subst 32740 32742 32708 32776 32787
refl 32735
law 32789
subst 32739 32734 32708 32788 32790
+ 32724 1
+ 32719 32777
= 32792 32793
* 17 10495
+ 32795 5
+ 32796 1
+ 32795 8
= 32797 32798
all 32799
spec 23 32703 4433
spec 32800 32715 32801
spec 32794 127 32802
subst 32733 32735 32709 32791 32803
refl 32729
law 32805
subst 32732 32728 32709 32804 32806
+ 32725 1
+ 5 32792
= 32808 32809
spec 22 32716 11688
spec 32810 127 32811
subst 32727 32729 32710 32807 32812
= 32686 3791
= 32685 1
+ 20253 282
+ 51 32816
* 13 32817
+ 10483 599
+ 51 32819
* 6154 32820
= 32821 1
+ 32703 6157
+ 1 32823
+ 32824 32714
+ 32719 1018
+ 5 32826
+ 32827 32722
= 32828 1
+ 32823 32714
+ 1 32830
+ 32826 32722
+ 5 32832
= 32833 8
+ 32826 1
+ 32719 6163
= 32835 32836
spec 32800 6157 32801
spec 32837 32714 32838
refl 32831
law 32840
subst 32834 32830 32716 32839 32841
+ 32827 1
+ 5 32835
= 32843 32844
spec 22 32823 11688
spec 32845 32714 32846
subst 32829 32831 32717 32842 32847
* 1 32817
* 5 32817
+ 32849 32850
* 5 32820
* 17 32820
+ 32852 32853
= 32854 1
+ 32824 32850
+ 32827 32853
= 32857 32843
= 32853 1
* 5 51
* 5 32816
+ 32860 32861
* 17 32819
+ 8293 32863
= 32864 1
+ 5 32861
+ 17 32863
= 32867 25
+ 10483 1
* 17 32869
+ 32720 70
= 32870 32871
* 127 8
+ 163 341
= 32873 32874
all 32875
spec 74 5 4433
spec 32876 20253 32877
spec 32872 282 32878
refl 32866
law 32880
subst 32868 32861 32713 32879 32881
+ 1 32863
= 32864 32883
refl 32862
law 32885
subst 32884 32860 5 27733 32886
subst 32865 32866 32714 32882 32887
* 17 319
+ 8293 70
= 32889 32890
spec 32876 51 32877
spec 32891 32816 32892
subst 32859 32862 32714 32888 32893
refl 32856
law 32895
subst 32858 32850 32714 32894 32896
+ 1 32853
= 32854 32898
= 32852 1
* 1 32816
+ 52 32901
* 5 32819
+ 32860 32903
= 32904 1
+ 1 32901
+ 5 32903
= 32907 8
* 5 32869
+ 32719 59
= 32909 32910
spec 74 1 4433
spec 73 20253 32912
spec 32911 282 32913
refl 32906
law 32915
subst 32908 32901 32823 32914 32916
+ 1 32903
= 32904 32918
spec 53 1 4433
refl 32902
law 32921
subst 32919 52 1 32920 32922
subst 32905 32906 32824 32917 32923
* 5 319
+ 32860 59
= 32925 32926
spec 73 51 32912
spec 32927 32816 32928
subst 32900 32902 32824 32924 32929
refl 32851
law 32931
subst 32899 32849 32824 32930 32932
subst 32855 32856 32825 32897 32933
* 6154 1
+ 59 70
= 32935 32936
spec 80 1 4433
spec 79 5 32938
spec 32937 32817 32939
subst 32822 32851 32825 32934 32940
subst 32822 32825 32717 32848 32941
* 13 30979
* 6154 31006
= 32944 32935
= 31006 1
+ 32816 51
+ 32819 51
= 32948 1
+ 20253 6541
+ 10483 319
+ 51 32869
= 32951 32952
+ 10495 8
+ 5 16644
= 32954 32955
all 32956
spec 34 20253 4433
spec 32957 51 32958
spec 32953 282 32959
+ 20253 11697
+ 10483 4141
= 32962 32869
refl 32961
law 32964
subst 32963 11697 6541 11700 32965
+ 32819 1
+ 10483 1584
= 32967 32968
+ 10495 5
+ 32970 1
= 32971 32954
all 32972
spec 23 20253 4433
spec 32973 282 32974
spec 32969 51 32975
subst 32949 32961 32950 32966 32976
subst 32949 32950 32817 32960 32977
s 32816
= 1 32948
+ 32816 0
s 32981
+ 32819 0
s 32983
= 32984 208
add0 32816
law 32986
refl 32982
law 32988
subst 32985 32981 32816 32987 32989
addS 32816 0
law 32991
subst 32949 32982 32979 32990 32992
refl 32947
law 32994
subst 32980 32947 32979 32993 32995
= 31006 208
= 31005 1
* 12932 282
* 6541 599
= 33000 1
+ 282 20253
spec 11698 20253 11699
+ 32380 20253
+ 13594 10483
+ 1 10483
= 33005 33006
spec 56 282 4433
refl 33004
law 33009
subst 33007 32380 282 33008 33010
* 6541 1
+ 55 1364
= 33012 33013
spec 6609 142 6610
spec 33014 282 33015
subst 33001 33004 33002 33011 33016
subst 33001 33002 32816 33003 33017
= 31005 6165
refl 30978
law 33020
subst 33019 648 12932 16741 33021
subst 32998 32999 32816 33018 33022
refl 30979
law 33024
subst 32997 30978 32816 33023 33025
subst 32946 32979 32947 32996 33026
subst 32946 32947 32817 32978 33027
refl 32943
law 33029
subst 32945 30979 32817 33028 33030
= 32685 31011
refl 32681
law 33033
subst 33032 8 13 11722 33034
subst 32815 32943 32818 33031 33035
subst 32815 32818 32717 32942 33036
refl 32682
law 33038
subst 32814 32681 32717 33037 33039
subst 32712 32718 32710 32813 33040
subst 32711 32682 32710 33041 33039
+ 32707 32824
+ 13511 142
+ 32720 33044
+ 17 33045
+ 33046 32827
= 33047 1
+ 6157 32706
+ 32703 33049
+ 1 33050
+ 5 33051
+ 1018 33045
+ 32719 33053
+ 5 33054
+ 17 33055
= 33056 1
+ 5 33050
+ 1 33058
+ 17 33054
+ 5 33060
= 33061 8
= 33060 1
+ 5 33049
+ 32703 33064
+ 17 33053
+ 32719 33066
= 33067 32738
+ 17 6163
+ 1018 25
= 33069 33070
spec 11679 6157 11680
spec 33071 32706 33072
refl 33065
law 33074
subst 33068 33064 32708 33073 33075
+ 17 32738
+ 32719 25
= 33077 33078
spec 11679 32703 11680
spec 33079 33049 33080
subst 33063 33065 32709 33076 33081
refl 33059
law 33083
subst 33062 33058 32709 33082 33084
spec 32 33050 11769
subst 33057 33059 32710 33085 33086
+ 32706 32824
+ 5 33088
+ 33045 32827
+ 17 33090
= 33091 25
= 33090 1
+ 6157 32705
+ 32703 33094
+ 1 33095
+ 32704 33096
+ 1018 33044
+ 32719 33098
+ 5 33099
+ 32720 33100
= 33101 1
+ 32704 33095
+ 1 33103
+ 32720 33099
+ 5 33105
= 33106 8
= 33105 1
+ 32704 33094
+ 32703 33109
+ 32720 33098
+ 32719 33111
= 33112 32738
+ 32720 6163
+ 32720 1
+ 1018 33115
= 33114 33116
+ 32756 1
+ 5 33118
= 32759 33119
all 33120
spec 34 32704 4433
spec 33121 6157 33122
spec 33117 32705 33123
refl 33110
law 33125
subst 33113 33109 33049 33124 33126
+ 32720 32738
+ 32719 33115
= 33128 33129
spec 33121 32703 33122
spec 33130 33094 33131
subst 33108 33110 33050 33127 33132
refl 33104
law 33134
subst 33107 33103 33050 33133 33135
+ 32720 8
+ 5 33115
= 33137 33138
spec 33121 1 33122
spec 33139 33095 33140
subst 33102 33104 33051 33136 33141
+ 32705 32824
+ 32704 33143
+ 33044 32827
+ 32720 33145
= 33146 33115
= 33145 1
+ 6157 127
+ 32703 33149
+ 1 33150
+ 283 33151
+ 1018 142
+ 32719 33153
+ 5 33154
+ 13511 33155
= 33156 1
+ 283 33150
+ 1 33158
+ 13511 33154
+ 5 33160
= 33161 8
= 33160 1
+ 283 33149
+ 32703 33164
+ 13511 33153
+ 32719 33166
= 33167 32738
+ 13511 6163
+ 1018 32753
= 33169 33170
+ 13524 8
+ 5 13692
= 33172 33173
all 33174
spec 34 283 4433
spec 33175 6157 33176
spec 33171 127 33177
refl 33165
law 33179
subst 33168 33164 33094 33178 33180
+ 13511 32738
+ 32719 32753
= 33182 33183
spec 33175 32703 33176
spec 33184 33149 33185
subst 33163 33165 33095 33181 33186
refl 33159
law 33188
subst 33162 33158 33095 33187 33189
+ 13511 8
+ 5 32753
= 33191 33192
spec 33175 1 33176
spec 33193 33150 33194
subst 33157 33159 33096 33190 33195
+ 127 32824
+ 283 33197
+ 142 32827
+ 13511 33199
= 33200 32753
= 33199 1
+ 127 32823
+ 1 33203
+ 142 32826
+ 5 33205
= 33206 8
= 33205 1
+ 127 6157
+ 32703 33209
+ 142 1018
+ 32719 33211
= 33212 32738
spec 12992 6157 12993
refl 33210
law 33215
subst 33213 33209 33149 33214 33216
+ 142 32738
+ 32719 143
= 33218 33219
spec 12939 32703 12940
spec 33220 6157 33221
subst 33208 33210 33150 33217 33222
refl 33204
law 33224
subst 33207 33203 33150 33223 33225
spec 12939 1 12940
spec 13679 32823 33227
subst 33202 33204 33151 33226 33228
refl 33198
law 33230
subst 33201 33197 33151 33229 33231
+ 33044 1
+ 13511 143
= 33233 33234
+ 13524 5
+ 33236 1
= 33237 33172
all 33238
spec 23 283 4433
spec 33239 127 33240
spec 33235 32824 33241
subst 33148 33198 33152 33232 33242
subst 33148 33152 33096 33196 33243
refl 33144
law 33245
subst 33147 33143 33096 33244 33246
+ 33045 1
+ 32720 33233
= 33248 33249
spec 32761 32705 32762
spec 33250 32824 33251
subst 33093 33144 33097 33247 33252
subst 33093 33097 33051 33142 33253
refl 33089
law 33255
subst 33092 33088 33051 33254 33256
+ 33046 1
+ 17 33248
= 33258 33259
spec 11749 32706 11750
spec 33260 32824 33261
subst 33048 33089 33052 33257 33262
subst 33048 33052 32710 33087 33263
+ 32707 31548
+ 33046 32695
= 33266 33258
= 32695 1
* 32817 1
* 32820 5
= 33270 1
* 32816 1
+ 55 33272
* 32819 5
+ 248 33274
= 33275 1
+ 1 33272
+ 5 33274
= 33278 8
= 33274 1
+ 27286 1364
* 10483 5
+ 33282 5598
= 33283 1
+ 32703 1364
+ 32719 5598
= 33286 32738
refl 33285
law 33288
subst 33287 1364 6157 6174 33289
= 33283 23192
= 33282 1
* 142 6157
* 282 1018
= 33294 1
* 3261 282
* 283 1
* 5 1364
= 33297 33298
spec 85 142 15268
spec 33299 282 33300
* 1509 282
* 2210 599
= 33303 6165
spec 27257 1 27258
refl 33302
law 33306
subst 33304 1509 3261 33305 33307
= 1 33303
spec 28687 1 28688
spec 19557 282 33310
subst 33309 33302 33293 33311 33307
subst 33295 33302 33296 33308 33312
subst 33295 33296 32703 33301 33313
* 282 5598
= 33315 1364
refl 27287
law 33317
subst 33316 1364 6157 6174 33318
* 10483 1
* 282 1635
= 33320 33321
spec 28687 282 28688
spec 33322 1 33323
subst 33292 27287 33293 33319 33324
subst 33292 33293 32703 33314 33325
refl 33281
law 33327
subst 33291 27286 32703 33326 33328
subst 33284 33285 32823 33290 33329
* 32819 1
+ 33320 1635
= 33331 33332
* 32970 1
* 10495 1
+ 33335 59
= 33334 33336
all 33337
spec 80 20253 4433
spec 33338 282 33339
spec 33333 1 33340
subst 33280 33281 32823 33330 33341
refl 33277
law 33343
subst 33279 33272 32823 33342 33344
+ 1 33274
= 33275 33346
refl 33273
law 33348
subst 33347 55 1 14209 33349
subst 33276 33277 32824 33345 33350
* 32820 1
+ 55 33331
= 33352 33353
spec 6609 32816 6610
spec 33354 1 33355
subst 33271 33273 32824 33351 33356
= 32695 64
subst 33358 30979 32817 33028 32698
subst 33268 33269 32824 33357 33359
refl 33265
law 33361
subst 33267 31548 32824 33360 33362
+ 1 32695
= 32701 33364
= 32692 1
= 32692 3791
= 32691 1
= 32691 70
refl 32688
law 33370
subst 33369 30979 32817 33028 33371
subst 33368 32850 32714 32894 33372
refl 32689
law 33374
subst 33367 32688 32714 33373 33375
subst 33366 32741 32707 32773 33376
+ 32689 31548
refl 33378
law 33379
subst 33365 32689 32707 33377 33380
subst 32702 33265 33043 33363 33381
subst 32702 33043 32710 33264 33382
subst 32702 32710 32682 33042 33383
subst 32694 31548 17 32700 33384
subst 32687 32689 599 32690 33385
mp 32683 32684 33386
intro 33387
mp 32680 4433 33388
intro 33389
gen 33390
mp 32675 4433 33391
intro 33392
dne 33393
mp 32672 4433 33394
intro 33395
gen 33396
mp 552 32668 33397
intro 33398
dne 33399
mp 566 32662 33400
intro 33401
intro 33402
intro 33403
gen 33404
gen 33405
gen 33406
gen 33407
gen 33408
mp 576 32655 33409
intro 33410
* 753 2337
+ 127 33412
= 33413 1
* 127 127
* 17 33415
* 1 33416
+ 17 2464
+ 5 33418
+ 33417 33419
+ 19508 33420
+ 15262 33421
+ 64 33422
* 5 2337
+ 33424 127
* 33425 648
+ 33426 17
= 1 33427
= 33427 1
+ 33417 33418
+ 19508 33430
+ 15262 33431
+ 64 33432
+ 33433 5
* 5 2459
* 142 142
* 127 33436
* 5 33437
+ 127 14210
+ 33438 33439
+ 19510 33440
+ 33435 33441
+ 8181 33442
+ 33443 17
= 33444 1
+ 33432 5
+ 64 33446
+ 33442 17
+ 8181 33448
= 33449 8192
= 33448 1
+ 33431 5
+ 15262 33452
+ 33441 17
+ 33435 33454
+ 33435 1
= 33455 33456
= 33454 1
+ 33430 5
+ 19508 33459
+ 33440 17
+ 19510 33461
+ 19510 1
= 33462 33463
= 33461 1
+ 33418 5
+ 33417 33466
+ 33439 17
+ 33438 33468
+ 33438 1
= 33469 33470
= 33468 1
+ 5 2464
+ 17 33473
+ 127 25
+ 17 128
= 33475 33476
spec 13680 5 13681
spec 33477 2464 33478
+ 2464 5
+ 17 33480
+ 14210 17
+ 127 33482
= 33483 128
+ 14210 1
+ 1 14210
= 33485 33486
spec 15 2464 4433
spec 33487 5 33488
refl 33481
law 33490
subst 33484 33480 33473 33489 33491
+ 33439 1
+ 127 33485
= 33493 33494
spec 13730 2464 13731
spec 33495 5 33496
subst 33472 33481 33474 33492 33497
subst 33472 33474 33419 33479 33498
refl 33467
law 33500
subst 33471 33466 33419 33499 33501
+ 33440 1
+ 33438 33493
= 33503 33504
* 282 282
* 142 33506
* 17 33507
+ 33508 5
+ 33509 1
+ 33508 8
= 33510 33511
all 33512
spec 23 33417 4433
spec 33513 33418 33514
spec 33505 5 33515
subst 33465 33467 33420 33502 33516
refl 33460
law 33518
subst 33464 33459 33420 33517 33519
+ 33441 1
+ 19510 33503
= 33521 33522
* 17 20253
+ 33524 5
+ 33525 1
+ 33524 8
= 33526 33527
all 33528
spec 23 19508 4433
spec 33529 33430 33530
spec 33523 5 33531
subst 33458 33460 33421 33520 33532
refl 33453
law 33534
subst 33457 33452 33421 33533 33535
+ 33442 1
+ 33435 33521
= 33537 33538
* 17 884
+ 33540 5
+ 33541 1
+ 33540 8
= 33542 33543
all 33544
spec 23 15262 4433
spec 33545 33431 33546
spec 33539 5 33547
subst 33451 33453 33422 33536 33548
refl 33447
law 33550
subst 33450 33446 33422 33549 33551
+ 33443 1
+ 8181 33537
= 33553 33554
+ 33480 1
+ 2464 8
= 33556 33557
all 33558
spec 23 64 4433
spec 33559 33432 33560
spec 33555 5 33561
subst 33445 33447 33423 33552 33562
= 33427 42
= 33426 1
+ 19508 17
+ 64 33566
* 33567 12970
+ 19510 127
+ 8181 33569
* 33570 12932
= 33571 1
+ 64 15262
+ 33573 33431
+ 8181 33435
+ 33575 1
+ 8181 33456
= 33576 33577
spec 33559 15262 33560
spec 33578 33431 33579
* 64 12970
* 33566 12970
+ 33581 33582
* 8181 12932
* 33569 12932
+ 33584 33585
= 33586 1
+ 33573 33582
+ 33575 33585
= 33589 33576
= 33585 1
+ 19508 33417
+ 33592 33418
+ 19510 33438
+ 33594 1
+ 19510 33470
= 33595 33596
spec 33529 33417 33530
spec 33597 33418 33598
* 19508 12970
* 17 12970
+ 33600 33601
* 19510 12932
* 127 12932
+ 33603 33604
= 33605 1
+ 33592 33601
+ 33594 33604
= 33608 33595
= 33604 1
+ 8293 2464
+ 8295 14210
= 33612 33486
refl 33611
law 33614
subst 33613 8293 17 8304 33615
spec 8311 127 8317
subst 33610 33611 33418 33616 33617
refl 33607
law 33619
subst 33609 33601 33418 33618 33620
+ 1 33604
= 33605 33622
= 33603 1
* 19508 51
* 19508 127
+ 33625 33626
* 19510 51
* 19510 142
+ 33628 33629
= 33630 1
+ 19508 33626
+ 19510 33629
= 33633 33463
= 33629 1
* 2464 127
* 1 33636
* 14210 142
* 5 33638
= 33639 59
spec 20498 127 20499
refl 33637
law 33642
subst 33640 33636 33416 33641 33643
* 19510 1
* 5 20496
= 33645 33646
spec 85 2464 15268
spec 33647 127 33648
subst 33635 33637 33417 33644 33649
refl 33632
law 33651
subst 33634 33626 33417 33650 33652
+ 1 33629
= 33630 33654
spec 53 19508 4433
refl 33627
law 33657
subst 33655 33625 19508 33656 33658
subst 33631 33632 33592 33653 33659
* 19510 319
+ 33628 33645
= 33661 33662
* 33524 8
* 33524 5
* 33524 1
+ 33665 33666
= 33664 33667
all 33668
spec 74 19508 4433
spec 33669 51 33670
spec 33663 127 33671
subst 33624 33627 33592 33660 33672
refl 33602
law 33674
subst 33623 33600 33592 33673 33675
subst 33606 33607 33593 33621 33676
* 33569 1
+ 33645 341
= 33678 33679
* 33525 1
+ 33666 59
= 33681 33682
all 33683
spec 80 19508 4433
spec 33684 17 33685
spec 33680 12970 33686
subst 33591 33602 33593 33677 33687
subst 33591 33593 33431 33599 33688
refl 33588
law 33690
subst 33590 33582 33431 33689 33691
+ 1 33585
= 33586 33693
= 33584 1
* 64 51
+ 33696 15112
* 8181 51
+ 33698 15252
= 33699 1
+ 64 15112
+ 8181 15252
= 33702 8192
refl 33701
law 33704
subst 33703 15112 15262 15270 33705
+ 1 15252
= 33699 33707
spec 53 64 4433
refl 33697
law 33710
subst 33708 33696 64 33709 33711
subst 33700 33701 33573 33706 33712
* 8181 319
+ 33698 15265
= 33714 33715
* 2464 8
* 2464 5
+ 33718 20464
= 33717 33719
all 33720
spec 74 64 4433
spec 33721 51 33722
spec 33716 127 33723
subst 33695 33697 33573 33713 33724
refl 33583
law 33726
subst 33694 33581 33573 33725 33727
subst 33587 33588 33574 33692 33728
* 33570 1
+ 15265 33678
= 33730 33731
* 33480 1
+ 20464 59
= 33733 33734
all 33735
spec 80 64 4433
spec 33736 33566 33737
spec 33732 12970 33738
subst 33572 33583 33574 33729 33739
subst 33572 33574 33433 33580 33740
* 33567 386
* 33570 648
= 33743 33730
refl 33742
law 33745
subst 33744 386 12970 24729 33746
* 1 648
= 33426 33748
= 33425 1
+ 64 19508
+ 33751 17
+ 8181 19510
+ 33753 1
+ 8181 33463
= 33754 33755
spec 33559 19508 33560
spec 33756 17 33757
= 33425 3397
= 33424 1
* 1 33473
* 5 25
+ 8181 59
= 33762 33763
spec 73 5 32912
spec 33764 2464 33765
= 33424 59
= 2337 1
= 2337 42
refl 532
law 33770
subst 33769 436 2464 15730 33771
subst 33768 33480 33473 33489 33772
refl 535
law 33774
subst 33767 532 33473 33773 33775
subst 33760 33761 33751 33766 33776
refl 536
law 33778
subst 33759 535 33751 33777 33779
subst 33750 33752 33567 33758 33780
refl 537
law 33782
subst 33749 536 33567 33781 33783
subst 33565 33742 33568 33747 33784
subst 33565 33568 33433 33741 33785
refl 538
law 33787
subst 33564 537 33433 33786 33788
subst 33429 33434 33423 33563 33789
subst 33428 538 33423 33790 33788
+ 33417 33473
+ 19508 33792
+ 15262 33793
+ 64 33794
+ 17 33795
+ 17 14210
+ 33438 33797
+ 19510 33798
+ 33435 33799
+ 8181 33800
+ 127 33801
= 33802 1
+ 17 33794
+ 64 33804
+ 127 33800
+ 8181 33806
= 33807 8192
= 33806 1
+ 17 33793
+ 15262 33810
+ 127 33799
+ 33435 33812
= 33813 33456
= 33812 1
+ 17 33792
+ 19508 33816
+ 127 33798
+ 19510 33818
= 33819 33463
= 33818 1
+ 33417 33474
+ 127 33797
+ 33438 33823
= 33824 33470
refl 33822
law 33826
subst 33825 33474 33419 33479 33827
+ 127 33470
+ 33438 128
= 33829 33830
spec 13680 33417 13681
spec 33831 33473 33832
subst 33821 33822 33420 33828 33833
refl 33817
law 33835
subst 33820 33816 33420 33834 33836
+ 127 33463
+ 19510 128
= 33838 33839
spec 13680 19508 13681
spec 33840 33792 33841
subst 33815 33817 33421 33837 33842
refl 33811
law 33844
subst 33814 33810 33421 33843 33845
+ 127 33456
+ 33435 128
= 33847 33848
spec 13680 15262 13681
spec 33849 33793 33850
subst 33809 33811 33422 33846 33851
refl 33805
law 33853
subst 33808 33804 33422 33852 33854
+ 127 8192
+ 8181 128
= 33856 33857
spec 13680 64 13681
spec 33858 33794 33859
subst 33803 33805 33423 33855 33860
= 33413 128
= 33412 1
+ 1 1139
+ 51 33864
* 33865 33473
+ 5 15255
+ 51 33867
* 33868 33797
= 33869 1
+ 15262 33592
+ 64 33871
+ 33473 33872
+ 33435 33594
+ 8181 33874
+ 33797 33875
= 33876 1
+ 33417 2464
+ 19508 33878
+ 15262 33879
+ 64 33880
+ 5 33881
+ 33438 14210
+ 19510 33883
+ 33435 33884
+ 8181 33885
+ 17 33886
= 33887 1
+ 5 33880
+ 64 33889
+ 17 33885
+ 8181 33891
= 33892 8192
= 33891 1
+ 5 33879
+ 15262 33895
+ 17 33884
+ 33435 33897
= 33898 33456
= 33897 1
+ 5 33878
+ 19508 33901
+ 17 33883
+ 19510 33903
= 33904 33463
+ 17 33470
+ 33438 25
= 33906 33907
spec 11679 33417 11680
spec 33908 2464 33909
refl 33902
law 33911
subst 33905 33901 33792 33910 33912
+ 17 33463
+ 19510 25
= 33914 33915
spec 11679 19508 11680
spec 33916 33878 33917
subst 33900 33902 33793 33913 33918
refl 33896
law 33920
subst 33899 33895 33793 33919 33921
+ 17 33456
+ 33435 25
= 33923 33924
spec 11679 15262 11680
spec 33925 33879 33926
subst 33894 33896 33794 33922 33927
refl 33890
law 33929
subst 33893 33889 33794 33928 33930
+ 17 8192
+ 8181 25
= 33932 33933
spec 11679 64 11680
spec 33934 33880 33935
subst 33888 33890 33795 33931 33936
+ 2464 33872
+ 5 33938
+ 14210 33875
+ 17 33940
= 33941 25
= 33940 1
+ 2464 33871
+ 64 33944
+ 14210 33874
+ 8181 33946
= 33947 8192
= 33946 1
+ 2464 33592
+ 15262 33950
+ 14210 33594
+ 33435 33952
= 33953 33456
= 33952 1
+ 2464 33417
+ 19508 33956
+ 14210 33438
+ 19510 33958
= 33959 33463
spec 33487 33417 33488
refl 33957
law 33962
subst 33960 33956 33878 33961 33963
+ 14210 33463
+ 19510 33485
= 33965 33966
+ 20253 8
+ 20253 1
+ 5 33969
= 33968 33970
all 33971
spec 34 2464 4433
spec 33972 19508 33973
spec 33967 33417 33974
subst 33955 33957 33879 33964 33975
refl 33951
law 33977
subst 33954 33950 33879 33976 33978
+ 14210 33456
+ 33435 33485
= 33980 33981
spec 33972 15262 33973
spec 33982 33592 33983
subst 33949 33951 33880 33979 33984
refl 33945
law 33986
subst 33948 33944 33880 33985 33987
+ 14210 8192
+ 8181 33485
= 33989 33990
spec 33972 64 33973
spec 33991 33871 33992
subst 33943 33945 33881 33988 33993
refl 33939
law 33995
subst 33942 33938 33881 33994 33996
+ 33797 1
+ 17 33485
= 33998 33999
spec 11749 2464 11750
spec 34000 33872 34001
subst 33877 33939 33882 33997 34002
subst 33877 33882 33795 33937 34003
* 51 33473
* 33864 33473
+ 34005 34006
* 51 33797
* 33867 33797
+ 34008 34009
= 34010 1
+ 33473 34006
+ 33797 34009
= 34013 33998
= 34009 1
+ 15262 33417
+ 33751 34016
+ 33435 33438
+ 33753 34018
= 34019 1
+ 19508 34016
+ 64 34021
+ 19510 34018
+ 8181 34023
= 34024 8192
+ 19510 33456
+ 33435 33463
= 34026 34027
+ 33524 1
+ 5 34029
= 33527 34030
all 34031
spec 34 19508 4433
spec 34032 15262 34033
spec 34028 33417 34034
refl 34022
law 34036
subst 34025 34021 33871 34035 34037
spec 33756 34016 33757
subst 34020 34022 33872 34038 34039
* 1139 33473
+ 33761 34041
* 5 33797
* 15255 33797
+ 34043 34044
= 34045 1
+ 33751 34041
+ 33753 34044
= 34048 33754
= 34044 1
* 1139 5
* 1139 2464
+ 34051 34052
* 15255 17
* 15255 14210
+ 34054 34055
= 34056 1
+ 15262 34052
+ 33435 34055
= 34059 33456
= 34055 1
* 127 2464
* 1 34062
* 142 14210
* 5 34064
= 34065 59
= 34064 1
* 436 127
* 2336 142
= 34069 3261
refl 34068
law 34071
subst 34070 436 2464 15730 34072
= 1 34069
* 142 341
= 20445 34075
spec 19558 17 19559
spec 34076 127 34077
subst 34074 34068 34062 34078 34072
subst 34067 34068 33636 34073 34079
subst 34067 33636 33416 33641 34080
refl 34063
law 34082
subst 34066 34062 33416 34081 34083
spec 19541 2464 19542
subst 34061 34063 33417 34084 34085
refl 34058
law 34087
subst 34060 34052 33417 34086 34088
+ 1 34055
= 34056 34090
= 34054 1
* 5 161
= 34093 59
refl 18559
law 34095
subst 34094 163 15261 24560 34096
spec 19541 5 19542
subst 34092 18559 15262 34097 34098
refl 34053
law 34100
subst 34091 34051 15262 34099 34101
subst 34057 34058 34016 34089 34102
* 15255 25
+ 34054 19539
= 34104 34105
* 2454 8
* 2454 5
* 2454 1
+ 34108 34109
= 34107 34110
all 34111
spec 74 1139 4433
spec 34112 5 34113
spec 34106 2464 34114
subst 34050 34053 34016 34103 34115
refl 34047
law 34117
subst 34049 34041 34016 34116 34118
+ 1 34044
= 34045 34120
refl 34042
law 34122
subst 34121 33761 33751 33766 34123
subst 34046 34047 34017 34119 34124
* 33867 1
+ 59 19539
= 34126 34127
spec 79 1139 32938
spec 34128 33473 34129
subst 34015 34042 34017 34125 34130
subst 34015 34017 33872 34040 34131
refl 34012
law 34133
subst 34014 34006 33872 34132 34134
+ 1 34009
= 34010 34136
= 34008 1
* 51 2464
+ 248 34139
* 51 14210
+ 6332 34141
= 34142 1
+ 5 34139
+ 17 34141
= 34145 25
spec 56 2464 4433
refl 34144
law 34148
subst 34146 34139 2464 34147 34149
+ 1 34141
= 34142 34151
refl 34140
law 34153
subst 34152 248 5 6389 34154
subst 34143 34144 33473 34150 34155
* 51 25
+ 6332 55
= 34157 34158
spec 13619 5 13620
spec 34159 2464 34160
subst 34138 34140 33473 34156 34161
refl 34007
law 34163
subst 34137 34005 33473 34162 34164
subst 34011 34012 33873 34135 34165
* 33868 1
+ 55 34126
= 34167 34168
spec 6609 33864 6610
spec 34169 33473 34170
subst 33870 34007 33873 34166 34171
subst 33870 33873 33795 34004 34172
* 33865 532
* 33868 2337
= 34175 34167
refl 34174
law 34177
subst 34176 532 33473 33773 34178
* 1 2337
= 33412 34180
= 753 1
+ 33864 51
+ 33867 51
= 34184 1
+ 51 1139
+ 1 34186
spec 11664 1139 11666
+ 1139 51
+ 1 34189
+ 15255 51
+ 5 34191
= 34192 8
+ 15255 1
+ 1 15255
= 34194 34195
spec 15 1139 4433
spec 34196 51 34197
refl 34190
law 34199
subst 34193 34189 34186 34198 34200
+ 33867 1
+ 5 34194
= 34202 34203
spec 22 1139 11688
spec 34204 51 34205
subst 34185 34190 34187 34201 34206
subst 34185 34187 33865 34188 34207
s 33864
= 1 34184
+ 33864 0
s 34211
+ 33867 0
s 34213
= 34214 208
add0 33864
law 34216
refl 34212
law 34218
subst 34215 34211 33864 34217 34219
addS 33864 0
law 34221
subst 34185 34212 34209 34220 34222
refl 34183
law 34224
subst 34210 34183 34209 34223 34225
= 753 208
= 655 1
* 12932 5
= 34229 1
+ 248 2242
= 34231 1
+ 1 341
+ 5 2242
= 34234 8
refl 34233
law 34236
subst 34235 341 1139 19547 34237
+ 1 2242
= 34231 34239
refl 13629
law 34241
subst 34240 55 1 14209 34242
subst 34232 34233 33864 34238 34243
spec 24712 1 24713
subst 34230 13629 33864 34244 34245
= 655 64
refl 391
law 34248
subst 34247 386 12970 24729 34249
subst 34228 13628 33864 34246 34250
refl 531
law 34252
subst 34227 391 33864 34251 34253
subst 34182 34209 34183 34226 34254
subst 34182 34183 33865 34208 34255
refl 533
law 34257
subst 34181 531 33865 34256 34258
subst 33863 34174 33866 34179 34259
subst 33863 33866 33795 34173 34260
refl 534
law 34262
subst 33862 533 33795 34261 34263
subst 33414 33796 33423 33861 34264
subst 33414 33423 538 33791 34265
gen 34266
gen 34267
gen 34268
gen 34269
mp 543 33411 34270
intro 34271
imp 510 32267
all 34273
imp 34274 89
all 34275
imp 34276 89
imp 219 34277
all 34278
spec 34278 1 4433
mp 107 34280 24031
intro 34281
imp 390 32267
all 34283
imp 34284 89
all 34285
imp 34286 89
imp 466 34287
imp 34278 34288
all 34289
imp 5563 521
all 34291
imp 34292 89
all 34293
imp 34294 89
imp 112 34295
ind 34278
s 21372
* 34298 1
* 268 0
s 34300
= 34299 34301
imp 34302 89
all 34303
imp 34304 89
imp 5563 34305
all 34306
spec 34293 0 4433
mp 34307 34308 5591
intro 34309
intro 34310
mp 34296 34297 34311
spec 31507 5 31508
mp 117 34313 31510
mp 466 34314 4433
mp 219 4433 34315
* 31006 17
s 34317
= 32277 34318
imp 34319 89
all 34320
imp 34321 89
imp 20637 34322
all 34323
imp 34324 89
all 34325
imp 34326 89
* 471 5
= 34328 32454
imp 34329 89
all 34330
imp 34331 89
imp 34332 89
all 34333
* 601 5
= 34335 32465
imp 34336 89
all 34337
imp 34338 89
imp 34339 89
all 34340
imp 34341 89
imp 2304 34342
imp 7976 34343
imp 31004 34344
imp 8525 34345
imp 21363 2826
imp 332 34347
all 34348
* 772 5
s 32490
= 34350 34351
imp 34352 89
all 34353
imp 34354 89
imp 34355 89
all 34356
imp 34357 89
imp 466 34358
imp 20624 34359
imp 34349 34360
imp 4386 34361
all 34362
imp 451 2546
imp 332 34364
all 34365
* 805 5
* 30347 1
s 34368
= 34367 34369
imp 34370 89
all 34371
imp 34372 89
imp 34373 89
all 34374
imp 34375 89
imp 466 34376
imp 462 34377
imp 34366 34378
imp 4480 34379
all 34380
all 34381
spec 487 127 4433
spec 34382 17 34383
spec 34363 17 34384
spec 34346 5 34385
mp 447 34386 4433
mp 458 34387 4433
mp 7972 34388 8010
mp 827 34389 4433
* 32595 17
s 34391
= 32623 34392
imp 34393 89
all 34394
imp 34395 89
imp 23432 34396
all 34397
imp 34398 89
all 34399
imp 34400 89
= 7 876
imp 34402 89
all 34403
imp 34404 89
* 31260 1
* 31291 17
s 34407
= 34406 34408
imp 34409 89
all 34410
imp 34411 89
imp 34405 34412
all 34413
imp 34414 89
all 34415
imp 34416 89
* 142 34392
+ 34418 17
* 32595 34419
s 34420
= 32623 34421
imp 34422 89
all 34423
imp 34424 89
imp 23432 34425
all 34426
* 17 32454
+ 34428 1
spec 34415 34429 4433
* 805 1
= 34431 5
imp 34432 89
all 34433
imp 34434 89
s 32695
* 32326 34436
* 127 34436
+ 34438 5
* 31006 34439
s 34440
= 1 34421
* 32595 1
s 34443
* 142 34444
+ 34445 1
* 32595 34446
s 34447
* 32597 34444
= 34448 34449
* 31291 1
s 34451
* 5 34452
+ 34453 1
* 31291 34454
s 34455
* 31291 5
s 34457
* 34458 34452
= 34456 34459
all 34460
spec 498 31006 4433
spec 34461 127 34462
spec 34450 5 34463
refl 34441
law 34465
subst 34442 34441 34437 34464 34466
imp 1897 89
* 32597 34392
= 32623 34469
imp 34470 89
all 34471
imp 34472 89
* 31291 282
s 34474
= 34431 34475
imp 34476 89
all 34477
imp 34478 89
* 34475 5
= 34431 34480
imp 34481 89
all 34482
imp 34483 89
imp 34479 34484
= 32547 17
imp 34486 89
all 34487
imp 34488 89
= 32547 69
imp 34490 89
all 34491
imp 34492 89
imp 34489 34493
all 34494
* 208 599
s 34496
spec 352 34497 4433
spec 34495 32326 34498
spec 34485 34436 34499
= 34406 34475
imp 34501 89
all 34502
imp 34503 89
imp 7094 34504
spec 34505 1 4433
spec 224 142 32223
spec 354 142 20638
mp 23432 34508 4433
mp 25980 34507 34509
mp 34468 34510 4433
mp 2345 34506 34511
mp 32627 34500 34512
mp 34473 4433 34513
intro 34514
* 31291 127
s 34516
* 34475 34517
= 34406 34518
imp 34519 89
all 34520
imp 34521 89
subst 3608 1 142 4433 6730
* 876 777
s 34524
* 34525 1
= 34526 5
imp 34527 89
all 34528
imp 34529 89
* 34436 32326
= 1 34469
* 32597 1
* 1 32597
= 34533 34534
spec 66 32326 4433
spec 34535 34436 34536
refl 34437
law 34538
subst 34532 34437 34531 34537 34539
* 30317 1
= 34541 34392
imp 34542 89
all 34543
imp 34544 89
= 34526 34517
imp 34546 89
all 34547
imp 34548 89
* 34517 5
= 34526 34550
imp 34551 89
all 34552
imp 34553 89
imp 34549 34554
* 1377 810
s 34556
* 34557 1
= 34558 17
imp 34559 89
all 34560
imp 34561 89
= 34558 69
imp 34563 89
all 34564
imp 34565 89
imp 34562 34566
all 34567
spec 352 30288 4433
spec 34568 34436 34569
spec 34555 32326 34570
* 30288 17
= 34572 34436
spec 34543 17 4433
mp 34573 34574 4433
intro 34575
mp 34545 34571 34576
subst 34530 34531 34437 34540 34577
subst 34522 142 1 34523 34578
mp 34473 4433 34579
intro 34580
mp 34468 34515 34581
intro 34582
dne 34583
subst 34435 34437 34441 34467 34584
intro 34585
gen 34586
mp 34427 34430 34587
intro 34588
mp 34417 4433 34589
intro 34590
gen 34591
mp 34331 4433 34592
intro 34593
dne 34594
mp 34401 4433 34595
intro 34596
gen 34597
mp 34334 34390 34598
intro 34599
dne 34600
mp 34327 4433 34601
intro 34602
gen 34603
mp 34276 34316 34604
intro 34605
dne 34606
intro 34607
intro 34608
gen 34609
mp 34290 34312 34610
mp 34279 34282 34611
intro 34612
intro 34613
gen 34614
gen 34615
mp 530 34272 34616
intro 34617
* 17 24516
+ 34619 5
* 127 34620
s 34621
= 34622 1
* 17 17
* 5 34624
* 1 34625
+ 1460 8181
+ 34626 34627
+ 51 34628
s 436
* 34630 24516
= 1 34631
= 34631 1
+ 51 8181
+ 51 1460
* 34634 34635
+ 51 2464
* 34637 24550
= 34638 1
+ 34626 8181
+ 34635 34640
* 5 33416
+ 34642 2464
+ 24550 34643
= 34644 1
+ 1460 34640
+ 51 34646
+ 15261 34643
+ 51 34648
= 34649 319
+ 34642 1
+ 15261 34651
+ 15261 1
+ 34642 34653
= 34652 34654
+ 2459 8
+ 5 24554
= 34656 34657
all 34658
spec 34 1460 4433
spec 34659 34626 34660
spec 34655 8181 34661
refl 34647
law 34663
subst 34650 34646 34628 34662 34664
+ 24550 1
+ 51 34653
= 34666 34667
spec 13562 1460 13563
spec 34668 34640 34669
subst 34645 34647 34629 34665 34670
* 51 34635
* 8181 34635
+ 34672 34673
* 51 24550
* 2464 24550
+ 34675 34676
= 34677 1
+ 34635 34673
+ 24550 34676
= 34680 34666
= 34676 1
+ 8181 34626
spec 8194 34626 8195
* 8181 1460
+ 33698 34685
* 2464 51
* 2464 15261
+ 34687 34688
= 34689 1
+ 8181 34685
+ 2464 34688
= 34692 5096
= 34688 1
* 1 34624
* 5 34695
* 5 33415
* 17 34697
= 34698 1
* 64 34624
spec 15267 34624 15269
* 59 34624
* 69 33415
* 1 33415
= 34703 34704
refl 34702
law 34706
subst 34705 59 64 15276 34707
= 1 34703
spec 84 34624 15286
subst 34709 34702 34696 34710 34707
subst 34699 34702 34700 34708 34711
subst 34699 34700 34626 34701 34712
* 17 1460
* 5 34714
* 127 15261
* 17 34716
= 34717 70
= 34716 1
* 1460 17
spec 20473 17 20474
* 70 17
* 163 127
= 34723 1139
refl 34722
law 34725
subst 34724 70 1460 20111 34726
= 1 34723
spec 15283 17 20485
subst 34728 34722 34714 34729 34726
subst 34719 34722 34720 34727 34730
subst 34719 34720 34695 34721 34731
refl 34715
law 34733
subst 34718 34714 34695 34732 34734
spec 22243 1460 22244
subst 34694 34715 34696 34735 34736
subst 34694 34696 34626 34713 34737
refl 34691
law 34739
subst 34693 34685 34626 34738 34740
+ 1 34688
= 34689 34742
spec 53 8181 4433
refl 34686
law 34745
subst 34743 33698 8181 34744 34746
subst 34690 34691 34683 34741 34747
* 2464 319
+ 34687 20464
= 34749 34750
* 14210 8
+ 20465 20496
= 34752 34753
all 34754
spec 74 8181 4433
spec 34755 51 34756
spec 34751 1460 34757
subst 34682 34686 34683 34748 34758
subst 34682 34683 34640 34684 34759
refl 34679
law 34761
subst 34681 34673 34640 34760 34762
+ 1 34676
= 34677 34764
= 34675 1
* 51 1460
+ 13593 34767
* 51 15261
+ 13593 34769
= 34770 1
+ 51 34767
+ 51 34769
= 34773 319
spec 56 1460 4433
refl 34772
law 34776
subst 34774 34767 1460 34775 34777
+ 1 34769
= 34770 34779
refl 34768
law 34781
subst 34780 13593 51 13608 34782
subst 34771 34772 34635 34778 34783
spec 13615 1460 13621
subst 34766 34768 34635 34784 34785
refl 34674
law 34787
subst 34765 34672 34635 34786 34788
subst 34678 34679 34641 34763 34789
* 34637 1
+ 55 20464
= 34791 34792
spec 6609 8181 6610
spec 34793 34635 34794
subst 34639 34674 34641 34790 34795
subst 34639 34641 34629 34671 34796
* 34634 489
* 34637 24516
= 34799 34791
= 24516 1
+ 1460 51
+ 1 15261
= 34653 34803
spec 15 1460 4433
spec 34804 51 34805
s 1460
= 1 24553
= 24553 1
+ 1460 0
s 34810
= 24571 208
add0 1460
law 34813
refl 34811
law 34815
subst 34812 34810 1460 34814 34816
addS 1460 0
law 34818
subst 34809 34811 34807 34817 34819
refl 34802
law 34821
subst 34808 34802 34807 34820 34822
= 24516 208
refl 489
law 34825
subst 34824 70 1460 20111 34826
subst 34801 34807 34802 34823 34827
subst 34801 34802 34635 34806 34828
refl 34798
law 34830
subst 34800 489 34635 34829 34831
* 1 24516
= 34631 34833
= 34630 1
+ 8181 51
spec 8194 51 8195
s 8181
+ 2464 51
= 1 34839
= 34839 1
+ 8181 0
s 34842
s 15734
= 34844 208
add0 8181
law 34846
refl 34843
law 34848
subst 34845 34842 8181 34847 34849
addS 8181 0
law 34851
subst 34841 34843 34838 34850 34852
refl 34836
law 34854
subst 34840 34836 34838 34853 34855
= 34630 208
refl 494
law 34858
subst 34857 69 8181 8187 34859
subst 34835 34838 34836 34856 34860
subst 34835 34836 34634 34837 34861
refl 495
law 34863
subst 34834 494 34634 34862 34864
subst 34633 34798 34636 34832 34865
subst 34633 34636 34629 34797 34866
subst 34632 495 34629 34867 34864
+ 34628 51
+ 15261 2464
+ 34642 34870
+ 34871 51
= 34872 1
+ 51 34627
+ 34626 34874
+ 34642 319
+ 51 34651
= 34876 34877
* 17 33437
+ 34879 8
+ 34879 1
+ 5 34881
= 34880 34882
all 34883
spec 34 34626 4433
spec 34884 51 34885
spec 34878 34627 34886
+ 34627 51
+ 34626 34888
+ 34870 51
+ 34642 34890
= 34891 34651
= 34890 1
+ 1460 34634
+ 15261 319
= 34895 34667
spec 34659 51 34660
spec 34896 8181 34897
+ 1460 34836
+ 15261 34839
= 34900 34653
refl 34899
law 34902
subst 34901 34836 34634 34837 34903
+ 34870 1
+ 15261 5096
= 34905 34906
+ 2459 5
+ 34908 1
= 34909 34656
all 34910
spec 23 1460 4433
spec 34911 8181 34912
spec 34907 51 34913
subst 34893 34899 34894 34904 34914
subst 34893 34894 34874 34898 34915
refl 34889
law 34917
subst 34892 34888 34874 34916 34918
+ 34871 1
+ 34642 34905
= 34920 34921
+ 34879 5
+ 34923 1
= 34924 34880
all 34925
spec 23 34626 4433
spec 34926 34627 34927
spec 34922 51 34928
subst 34873 34889 34875 34919 34929
subst 34873 34875 34629 34887 34930
s 34628
= 1 34872
+ 34628 0
s 34934
+ 34871 0
s 34936
= 34937 208
add0 34628
law 34939
refl 34935
law 34941
subst 34938 34934 34628 34940 34942
addS 34628 0
law 34944
subst 34873 34935 34932 34943 34945
refl 34869
law 34947
subst 34933 34869 34932 34946 34948
= 34622 208
= 34621 1
* 1 8181
+ 34952 5
+ 1 34953
* 17 34954
+ 19505 17
+ 5 34956
* 127 34957
= 34958 1
* 17 34953
+ 70 34960
* 127 34956
+ 163 34962
= 34963 1
+ 1460 34960
+ 15261 34962
= 34966 34653
= 34962 1
* 17 34952
+ 34969 69
* 127 19505
+ 34971 436
= 34972 1
+ 34626 69
+ 34642 436
= 34975 34651
refl 34974
law 34977
subst 34976 69 8181 8187 34978
= 34972 8302
= 34971 1
* 17 8181
* 1 34982
* 5 34062
= 34984 59
= 34062 1
* 8181 17
spec 22243 17 22244
* 69 17
= 34068 1139
refl 34989
law 34991
subst 34990 69 8181 8187 34992
= 1 34068
spec 22253 17 22254
subst 34994 34989 34982 34995 34992
subst 34986 34989 34987 34993 34996
subst 34986 34987 34625 34988 34997
refl 34983
law 34999
subst 34985 34982 34625 34998 35000
* 1460 8181
spec 20473 8181 20474
* 70 8181
* 163 2464
= 35005 19508
refl 35004
law 35007
subst 35006 70 1460 20111 35008
= 1 35005
spec 15283 8181 20485
subst 35010 35004 34969 35011 35008
subst 34981 35004 35002 35009 35012
subst 34981 35002 34983 35003 35013
subst 34981 34983 34626 35001 35014
refl 34970
law 35016
subst 34980 34969 34626 35015 35017
subst 34973 34974 34640 34979 35018
+ 19505 1
* 127 35020
+ 34971 341
= 35021 35022
spec 8315 34952 8316
spec 35023 5 35024
subst 34968 34970 34640 35019 35025
refl 34965
law 35027
subst 34967 34960 34640 35026 35028
+ 1 34962
= 34963 35030
refl 34961
law 35032
subst 35031 70 1460 20111 35033
subst 34964 34965 34646 35029 35034
spec 8315 1 8316
spec 32875 34953 35036
subst 34959 34961 34646 35035 35037
subst 34959 34646 34628 34662 35038
= 34621 341
= 34620 1
+ 34953 1
+ 34956 5
= 35043 1
+ 34952 13
+ 19505 8
+ 5 35020
= 35046 35047
* 17 14210
+ 35049 8
+ 35049 1
+ 5 35051
= 35050 35052
all 35053
spec 34 34952 4433
spec 35054 1 35055
spec 35048 5 35056
+ 34952 8
+ 19505 18
= 35059 35020
refl 35058
law 35061
subst 35060 8 13 11722 35062
+ 34956 1
+ 19505 25
= 35064 35065
+ 35049 5
+ 35067 1
= 35068 35050
all 35069
spec 23 34952 4433
spec 35070 5 35071
spec 35066 1 35072
subst 35044 35058 35045 35063 35073
subst 35044 35045 34954 35057 35074
= 34620 13
= 34619 1
* 5 34635
* 17 24550
= 35079 1
+ 5 34952
spec 6366 34952 6367
* 5 1460
+ 32860 35083
* 17 15261
+ 8293 35085
= 35086 1
+ 5 35083
+ 17 35085
= 35089 25
= 35085 1
* 64 17
spec 15267 17 15269
* 59 17
* 69 127
= 35095 1139
refl 35094
law 35097
subst 35096 59 64 15276 35098
= 1 35095
spec 84 17 15286
subst 35100 35094 35083 35101 35098
subst 35091 35094 35092 35099 35102
subst 35091 35092 34952 35093 35103
refl 35088
law 35105
subst 35090 35083 34952 35104 35106
+ 1 35085
= 35086 35108
refl 35084
law 35110
subst 35109 32860 5 27733 35111
subst 35087 35088 35081 35107 35112
spec 32891 1460 32892
subst 35080 35084 35081 35113 35114
subst 35080 35081 34953 35082 35115
= 34619 70
refl 490
law 35118
subst 35117 489 34635 34829 35119
subst 35077 35078 34953 35116 35120
refl 491
law 35122
subst 35076 490 34953 35121 35123
subst 35041 35042 34954 35075 35124
refl 492
law 35126
subst 35040 491 34954 35125 35127
subst 34951 34955 34628 35039 35128
refl 493
law 35130
subst 34950 492 34628 35129 35131
subst 34623 34932 34869 34949 35132
subst 34623 34869 34629 34931 35133
subst 34623 34629 495 34868 35134
gen 35135
gen 35136
gen 35137
mp 499 34618 35138
intro 35139
* 29094 5
* 30288 1
s 35142
= 35141 35143
imp 35144 89
all 35145
imp 35146 89
imp 35147 89
all 35148
imp 35149 89
= 58 282
imp 35151 89
all 35152
spec 31003 208 4433
spec 323 1 4433
mp 323 35154 35155
= 128 142
imp 35157 89
all 35158
imp 35159 89
spec 16825 127 16826
+ 208 5
= 35162 17
spec 508 5 4433
+ 6 17
= 35165 1
+ 51 13
+ 183 5
= 1 35168
= 35168 1
+ 4481 5
= 35171 1
+ 51 18
= 35173 319
refl 11663
law 35175
subst 35174 8 13 11722 35176
+ 4481 1
= 35178 11674
spec 13562 5 13563
spec 35179 1 35180
subst 35172 11663 35167 35177 35181
= 35168 13
refl 7
law 35184
subst 35183 6 4387 6396 35185
subst 35170 13560 35167 35182 35186
subst 35169 7 35167 35187 35185
+ 319 5
spec 13562 1 13563
spec 13561 5 35190
= 35165 42
refl 35162
law 35193
subst 35192 208 319 23974 35194
subst 35166 35189 35167 35191 35195
subst 35166 35167 7 35188 35196
subst 35166 7 17 4433 35197
mp 35163 35164 35198
intro 35199
mp 510 35161 35200
mp 35160 35201 4433
mp 2304 35156 35202
* 31144 5
s 34541
= 35204 35205
imp 35206 89
all 35207
imp 35208 89
imp 35209 89
all 35210
imp 35211 89
* 29094 1
* 29093 29093
* 29093 35214
s 35215
= 35213 35216
imp 35217 89
all 35218
= 319 29093
imp 35220 89
all 35221
imp 35222 89
spec 434 467 4433
spec 17915 282 17916
mp 17905 35225 17918
mp 4386 35226 4433
mp 35223 35224 35227
* 650 777
s 35229
* 35230 5
s 34526
= 35231 35232
imp 35233 89
all 35234
imp 35235 89
imp 35236 89
all 35237
imp 35238 89
* 648 31143
* 24477 35240
+ 35241 5
* 31144 35242
= 35243 35205
imp 35244 89
all 35245
imp 35246 89
* 386 29093
* 10452 35248
+ 35249 1
spec 35237 35250 4433
* 29094 35250
* 30288 35249
s 35253
= 35252 35254
spec 35245 35249 4433
= 35243 1
* 29094 35249
+ 35258 35213
* 31144 35241
+ 35260 35204
= 35261 1
+ 35258 35216
* 31143 31143
* 31143 35264
s 35265
+ 35260 35266
= 35267 1
* 600 35249
s 35269
+ 35258 35270
* 13507 35241
s 35272
+ 35260 35273
= 35274 1
+ 29094 600
* 35276 35249
s 35277
+ 31144 13507
* 35279 35241
s 35280
* 1 35241
s 35282
= 35281 35283
= 1 30317
= 30317 1
+ 386 183
* 35287 599
s 35288
+ 648 386
* 35290 606
s 35291
= 35292 1
+ 29093 600
s 35294
= 1 35279
+ 31144 1
+ 31143 1
s 35298
= 35297 35299
spec 11 29093 4433
spec 35300 600 35301
refl 35276
law 35303
subst 35296 35276 35295 35302 35304
= 35292 208
* 35290 1
+ 658 391
= 35307 35308
+ 650 5
* 35310 1
+ 25045 59
= 35311 35312
all 35313
spec 80 386 4433
spec 35314 183 35315
spec 35309 599 35316
refl 35289
law 35318
subst 35306 35288 35294 35317 35319
subst 35293 35295 35276 35305 35320
s 13502
= 30317 35322
+ 386 17
s 35324
= 1 35290
addS 386 17
law 35327
refl 35287
law 35329
subst 35326 35287 35325 35328 35330
= 650 208
+ 648 127
= 1 35333
refl 35324
law 35335
subst 35334 35324 142 4433 35336
refl 648
law 35338
subst 35332 142 35324 35337 35339
subst 16724 35325 35287 35331 35340
refl 30288
law 35342
subst 35323 648 35287 35341 35343
subst 35286 35289 35276 35321 35344
subst 35285 30288 35276 35345 35343
refl 35278
law 35347
subst 35284 35276 30288 35346 35348
+ 35258 35269
s 35350
+ 35260 35272
s 35352
= 35353 208
= 1 35280
* 35279 1
* 31144 1
* 13507 1
+ 35357 35358
= 35356 35359
+ 35230 5
* 35361 1
* 35230 1
+ 35363 59
= 35362 35364
all 35365
spec 80 29094 4433
spec 35366 600 35367
spec 35360 35249 35368
refl 35277
law 35370
subst 35355 35277 35350 35369 35371
refl 35351
law 35373
subst 35354 35350 35277 35372 35374
addS 35258 35269
law 35376
subst 35275 35351 35278 35375 35377
subst 35275 35278 35254 35349 35378
+ 35260 208
= 35267 35380
= 1 35272
= 35272 1
* 183 10452
* 599 35248
* 35384 35385
* 606 35240
* 1 35387
= 35388 35265
* 386 24477
= 1 35390
= 35390 1
* 386 924
* 648 28866
= 35394 658
refl 35393
law 35396
subst 35395 924 599 4433 35397
+ 19505 15261
+ 8181 35399
+ 5 35400
= 1 35394
= 35394 1
+ 5 8181
* 12970 35404
* 12932 33418
= 35406 1
+ 35404 35399
+ 33418 1
+ 17 5096
= 35409 35410
spec 11749 8181 11750
spec 35411 35399 35412
* 51 35404
* 127 35404
+ 35414 35415
* 51 33418
* 142 33418
+ 35417 35418
= 35419 1
+ 35404 35415
+ 33418 35418
= 35422 35409
= 35418 1
+ 15261 19505
spec 24556 19505 24557
* 127 8181
+ 163 35427
* 142 2464
+ 161 35429
= 35430 1
+ 15261 35427
+ 2459 35429
= 35433 24554
= 35429 1
* 5 436
* 17 2336
= 35437 70
refl 35436
law 35439
subst 35438 436 2464 15730 35440
* 15261 17
spec 19571 17 19572
* 163 17
* 161 127
= 35445 1139
refl 35444
law 35447
subst 35446 163 15261 24560 35448
= 1 35445
spec 27274 17 27275
subst 35450 35444 35427 35451 35448
subst 35435 35444 35442 35449 35452
subst 35435 35442 35436 35443 35453
subst 35435 35436 19505 35441 35454
refl 35432
law 35456
subst 35434 35427 19505 35455 35457
+ 1 35429
= 35430 35459
refl 35428
law 35461
subst 35460 163 15261 24560 35462
subst 35431 35432 35425 35458 35463
* 142 25
+ 161 1509
= 35465 35466
* 282 8
+ 2210 1364
= 35468 35469
all 35470
spec 74 127 4433
spec 35471 5 35472
spec 35467 8181 35473
subst 35424 35428 35425 35464 35474
subst 35424 35425 35399 35426 35475
refl 35421
law 35477
subst 35423 35415 35399 35476 35478
+ 1 35418
= 35419 35480
= 35417 1
* 51 8181
+ 248 35483
+ 6332 34139
= 35485 1
+ 5 35483
+ 17 34139
= 35488 25
spec 56 8181 4433
refl 35487
law 35491
subst 35489 35483 8181 35490 35492
+ 1 34139
= 35485 35494
refl 35484
law 35496
subst 35495 248 5 6389 35497
subst 35486 35487 35404 35493 35498
spec 34159 8181 34160
subst 35482 35484 35404 35499 35500
refl 35416
law 35502
subst 35481 35414 35404 35501 35503
subst 35420 35421 35408 35479 35504
spec 24712 35404 24713
subst 35407 35416 35408 35505 35506
subst 35407 35408 35401 35413 35507
* 12970 924
* 12932 28866
= 35510 24710
= 28866 1
* 4481 5
* 12970 17
= 35514 1
+ 248 69
+ 6332 436
= 35517 1
+ 5 69
+ 17 436
= 35520 25
refl 35519
law 35522
subst 35521 69 8181 8187 35523
= 35517 8302
refl 35516
law 35526
subst 35525 248 5 6389 35527
subst 35518 35519 35404 35524 35528
spec 13630 5 13631
subst 35515 35516 35404 35529 35530
= 28866 1460
refl 924
law 35533
subst 35532 183 4481 13660 35534
subst 35512 35513 35404 35531 35535
refl 35509
law 35537
subst 35511 924 35404 35536 35538
* 1 28866
= 35394 35540
subst 35541 386 12970 24729 35397
subst 35403 35509 35405 35539 35542
subst 35403 35405 35401 35508 35543
subst 35402 35393 35401 35544 35397
* 4481 24689
+ 17 2459
* 12970 35547
= 35548 1
+ 8181 19505
+ 24689 35550
+ 2464 35049
+ 35547 35552
= 35553 1
+ 15261 35550
+ 5 35555
+ 2459 35552
+ 17 35557
= 35558 25
= 35557 1
+ 8181 35425
+ 2459 35049
+ 2464 35562
= 35563 5096
refl 35561
law 35565
subst 35564 35425 35399 35426 35566
+ 2459 5096
+ 2464 24554
= 35568 35569
+ 884 8
+ 884 1
+ 5 35572
= 35571 35573
all 35574
spec 34 15261 4433
spec 35575 8181 35576
spec 35570 19505 35577
subst 35560 35561 35400 35567 35578
refl 35556
law 35580
subst 35559 35555 35400 35579 35581
+ 35547 1
+ 17 24554
= 35583 35584
spec 11749 15261 11750
spec 35585 35550 35586
subst 35554 35556 35401 35582 35587
* 51 24689
* 17 24689
+ 35589 35590
* 51 35547
* 127 35547
+ 35592 35593
= 35594 1
+ 24689 35590
+ 35547 35593
= 35597 35583
= 35593 1
+ 69 35085
* 127 2459
+ 436 35601
= 35602 1
+ 8181 35085
+ 2464 35601
= 35605 5096
= 35601 1
* 8181 127
spec 22243 127 22244
* 436 142
= 35610 3261
refl 35095
law 35612
subst 35611 69 8181 8187 35613
= 1 35610
spec 22253 127 22254
subst 35615 35095 35085 35616 35613
subst 35607 35095 35608 35614 35617
subst 35607 35608 19505 35609 35618
refl 35604
law 35620
subst 35606 35085 19505 35619 35621
+ 1 35601
= 35602 35623
refl 35600
law 35625
subst 35624 69 8181 8187 35626
subst 35603 35604 35550 35622 35627
* 127 25
+ 436 341
= 35629 35630
spec 8315 5 8316
spec 35631 15261 35632
subst 35599 35600 35550 35628 35633
refl 35596
law 35635
subst 35598 35590 35550 35634 35636
+ 1 35593
= 35594 35638
= 35592 1
+ 248 34769
* 51 2459
+ 6332 35642
= 35643 1
+ 5 34769
+ 17 35642
= 35646 25
spec 56 15261 4433
refl 35645
law 35649
subst 35647 34769 15261 35648 35650
+ 1 35642
= 35643 35652
refl 35641
law 35654
subst 35653 248 5 6389 35655
subst 35644 35645 24689 35651 35656
spec 34159 15261 34160
subst 35640 35641 24689 35657 35658
refl 35591
law 35660
subst 35639 35589 24689 35659 35661
subst 35595 35596 35551 35637 35662
spec 13630 24689 13631
subst 35549 35591 35551 35663 35664
subst 35549 35551 35401 35588 35665
* 4481 10452
* 12970 24477
= 35668 13628
refl 35667
law 35670
subst 35669 10452 24689 24733 35671
* 1 24477
= 35390 35673
refl 35384
law 35675
subst 35674 183 4481 13660 35676
subst 35392 35667 35546 35672 35677
subst 35392 35546 35401 35666 35678
subst 35392 35401 35393 35545 35679
subst 35392 35393 29093 35398 35680
subst 35391 35384 29093 35681 35676
* 31143 1
= 35683 35265
= 1 35387
= 35387 1
* 599 386
* 35687 29093
* 606 648
* 35689 31143
* 1 31143
= 35690 35691
spec 16685 386 16686
refl 35688
law 35694
subst 35692 35687 29093 35693 35695
= 1 35690
* 35689 1
* 606 658
= 35698 35699
spec 22149 386 22150
spec 35700 29093 35701
subst 35697 35688 35385 35702 35695
subst 35686 35688 35214 35696 35703
refl 35385
law 35705
subst 35685 35385 35214 35704 35706
refl 35215
law 35708
subst 35684 35214 35385 35707 35709
subst 35389 29093 35384 35682 35710
* 24477 1
* 13507 35712
* 35390 2601
= 35713 35714
* 30272 59
* 655 4050
= 35716 35717
all 35718
* 25057 59
* 1112 70
= 35720 35721
all 35722
all 35723
spec 442 183 4433
spec 35724 599 35725
spec 35719 10452 35726
spec 35715 35248 35727
subst 35383 35386 35215 35711 35728
refl 35269
law 35730
subst 35382 35269 35215 35729 35731
refl 35263
law 35733
subst 35381 35215 35269 35732 35734
subst 35268 35271 35254 35379 35735
+ 35260 1
= 35261 35737
refl 35259
law 35739
subst 35738 35213 35216 4433 35740
subst 35262 35263 35254 35736 35741
+ 35241 1
* 31144 35743
+ 35260 35357
= 35744 35745
* 35230 8
+ 35231 35363
= 35747 35748
all 35749
spec 74 29094 4433
spec 35750 35249 35751
spec 35746 1 35752
subst 35257 35259 35254 35742 35753
mp 35255 35256 35754
intro 35755
mp 35247 35251 35756
intro 35757
mp 35239 4433 35758
intro 35759
gen 35760
mp 35219 35228 35761
intro 35762
dne 35763
mp 35212 4433 35764
intro 35765
gen 35766
mp 35153 35203 35767
intro 35768
dne 35769
mp 35150 4433 35770
intro 35771
gen 35772
mp 465 4433 35773
intro 35774
dne 35775
intro 35776
intro 35777
intro 35778
intro 35779
gen 35780
gen 35781
gen 35782
gen 35783
mp 488 35140 35784
intro 35785
* 2336 69
= 35787 1
* 127 83
* 127 69
* 142 35790
= 35791 1
* 127 15266
* 161 163
= 1 35794
spec 27274 70 27275
refl 438
law 35797
subst 35795 438 35793 35796 35798
= 35791 1509
= 35790 1
* 17 163
= 1 35802
= 35802 1
= 35802 70
refl 15266
law 35806
subst 35805 70 1460 20111 35807
subst 35804 35083 34952 35104 35808
subst 35803 15266 34952 35809 35807
* 17 64
= 35427 1
= 35436 59
refl 2697
law 35814
subst 35813 69 8181 8187 35815
* 1460 5
spec 20473 5 20474
* 70 5
= 35444 1460
refl 35819
law 35821
subst 35820 70 1460 20111 35822
= 1 35444
spec 15283 5 20485
subst 35824 35819 35811 35825 35822
subst 35812 35819 35817 35823 35826
subst 35812 35817 2697 35818 35827
subst 35812 2697 34952 35816 35828
= 35790 341
refl 83
law 35831
subst 35830 59 64 15276 35832
subst 35801 35811 34952 35829 35833
subst 35801 34952 15266 35810 35834
refl 35789
law 35836
subst 35800 83 15266 35835 35837
subst 35792 35793 438 35799 35838
spec 34076 59 34077
subst 35788 35789 438 35839 35840
gen 35841
gen 35842
gen 35843
gen 35844
mp 443 35786 35845
intro 35846
* 17 34624
s 35848
= 1856 35849
imp 35850 89
all 35851
imp 35852 89
s 59
* 6 35854
= 35855 429
spec 35851 35854 4433
s 64
* 208 35858
* 1 1
* 1 35860
s 35861
= 35859 35862
* 6 5
s 35864
* 15574 35865
= 35866 1
+ 35860 35861
+ 35860 35868
+ 35860 35869
+ 1 35870
+ 1 35871
+ 1 35872
+ 51 35873
+ 51 35874
* 208 208
* 208 35876
s 35877
* 6 6
* 6 35879
s 35880
= 1 35881
= 35881 1
+ 35874 51
+ 427 428
+ 427 35885
+ 427 35886
+ 5 35887
+ 5 35888
+ 5 35889
+ 51 35890
+ 35891 51
= 35892 1
+ 35873 51
+ 51 35894
+ 35890 51
+ 51 35896
= 35897 319
= 35896 1
+ 51 35872
+ 1 35900
spec 11664 35872 11666
+ 35872 51
+ 1 35903
+ 35889 51
+ 5 35905
= 35906 8
= 35905 1
+ 51 35871
+ 1 35909
spec 11664 35871 11666
+ 35871 51
+ 1 35912
+ 35888 51
+ 5 35914
= 35915 8
= 35914 1
+ 51 35870
+ 1 35918
spec 11664 35870 11666
+ 35870 51
+ 1 35921
+ 35887 51
+ 5 35923
= 35924 8
= 35923 1
+ 51 35869
+ 35860 35927
+ 427 319
+ 427 1
+ 51 35930
= 35929 35931
+ 34624 8
+ 34624 1
+ 5 35934
= 35933 35935
all 35936
spec 34 35860 4433
spec 35937 51 35938
spec 35932 35869 35939
+ 35869 51
+ 35860 35941
+ 35886 51
+ 427 35943
= 35944 35930
= 35943 1
+ 51 35868
+ 35860 35947
spec 35932 35868 35939
+ 35868 51
+ 35860 35950
+ 35885 51
+ 427 35952
= 35953 35930
= 35952 1
+ 51 35861
+ 35860 35956
spec 35932 35861 35939
+ 35861 51
+ 35860 35959
+ 428 51
+ 427 35961
= 35962 35930
+ 428 1
+ 1 428
= 35964 35965
spec 15 35861 4433
spec 35966 51 35967
refl 35960
law 35969
subst 35963 35959 35956 35968 35970
+ 35885 1
+ 427 35964
= 35972 35973
+ 34624 5
+ 35975 1
= 35976 35933
all 35977
spec 23 35860 4433
spec 35978 35861 35979
spec 35974 51 35980
subst 35955 35960 35957 35971 35981
subst 35955 35957 35947 35958 35982
refl 35951
law 35984
subst 35954 35950 35947 35983 35985
+ 35886 1
+ 427 35972
= 35987 35988
spec 35978 35868 35979
spec 35989 51 35990
subst 35946 35951 35948 35986 35991
subst 35946 35948 35927 35949 35992
refl 35942
law 35994
subst 35945 35941 35927 35993 35995
+ 35887 1
+ 427 35987
= 35997 35998
spec 35978 35869 35979
spec 35999 51 36000
subst 35926 35942 35928 35996 36001
subst 35926 35928 35918 35940 36002
refl 35922
law 36004
subst 35925 35921 35918 36003 36005
+ 35888 1
+ 5 35997
= 36007 36008
spec 22 35870 11688
spec 36009 51 36010
subst 35917 35922 35919 36006 36011
subst 35917 35919 35909 35920 36012
refl 35913
law 36014
subst 35916 35912 35909 36013 36015
+ 35889 1
+ 5 36007
= 36017 36018
spec 22 35871 11688
spec 36019 51 36020
subst 35908 35913 35910 36016 36021
subst 35908 35910 35900 35911 36022
refl 35904
law 36024
subst 35907 35903 35900 36023 36025
+ 35890 1
+ 5 36017
= 36027 36028
spec 22 35872 11688
spec 36029 51 36030
subst 35899 35904 35901 36026 36031
subst 35899 35901 35874 35902 36032
refl 35895
law 36034
subst 35898 35894 35874 36033 36035
+ 35891 1
+ 51 36027
= 36037 36038
spec 13562 35873 13563
spec 36039 51 36040
subst 35893 35895 35875 36036 36041
s 35874
= 1 35892
+ 35874 0
s 36045
+ 35891 0
s 36047
= 36048 208
add0 35874
law 36050
refl 36046
law 36052
subst 36049 36045 35874 36051 36053
addS 35874 0
law 36055
subst 35893 36046 36043 36054 36056
refl 35884
law 36058
subst 36044 35884 36043 36057 36059
= 35881 208
= 35880 1
+ 1 35860
+ 1 36063
+ 51 36064
* 319 36065
+ 5 427
+ 5 36067
+ 51 36068
* 4387 36069
= 36070 1
+ 1 35869
+ 36065 36072
+ 5 35886
+ 36069 36074
= 36075 1
+ 36064 36072
+ 51 36077
+ 36068 36074
+ 51 36079
= 36080 319
= 36079 1
+ 36063 36072
+ 1 36083
+ 36067 36074
+ 5 36085
= 36086 8
= 36085 1
+ 35860 36072
+ 1 36089
+ 427 36074
+ 5 36091
= 36092 8
+ 427 8
+ 5 35930
= 36094 36095
spec 35937 1 35938
spec 36096 35869 36097
refl 36090
law 36099
subst 36093 36089 35871 36098 36100
+ 36067 1
= 36102 36095
spec 22 35860 11688
spec 36103 36072 36104
subst 36088 36090 35872 36101 36105
refl 36084
law 36107
subst 36087 36083 35872 36106 36108
+ 36068 1
+ 5 36102
= 36110 36111
spec 22 36063 11688
spec 36112 36072 36113
subst 36082 36084 35873 36109 36114
refl 36078
law 36116
subst 36081 36077 35873 36115 36117
+ 36069 1
+ 51 36110
= 36119 36120
spec 13562 36064 13563
spec 36121 36072 36122
subst 36076 36078 35874 36118 36123
* 51 36065
* 1 36065
+ 36125 36126
* 51 36069
* 5 36069
+ 36128 36129
= 36130 1
+ 36065 36126
+ 36069 36129
= 36133 36119
= 36129 1
* 1 36064
+ 52 36136
* 5 36068
+ 32860 36138
= 36139 1
+ 1 36136
+ 5 36138
= 36142 8
= 36138 1
* 1 36063
+ 35860 36145
* 5 36067
+ 427 36147
= 36148 35930
* 5 8
+ 427 59
= 36150 36151
spec 73 1 32912
spec 36152 35860 36153
refl 36146
law 36155
subst 36149 36145 35868 36154 36156
spec 36152 36063 36153
subst 36144 36146 35869 36157 36158
refl 36141
law 36160
subst 36143 36136 35869 36159 36161
+ 1 36138
= 36139 36163
refl 36137
law 36165
subst 36164 52 1 32920 36166
subst 36140 36141 36072 36162 36167
spec 32927 36064 32928
subst 36135 36137 36072 36168 36169
refl 36132
law 36171
subst 36134 36126 36072 36170 36172
+ 1 36129
= 36130 36174
= 36128 1
* 51 36064
+ 13593 36177
* 51 36068
+ 13593 36179
= 36180 1
+ 51 36177
+ 51 36179
= 36183 319
= 36179 1
* 51 36063
+ 55 36186
* 51 36067
+ 248 36188
= 36189 1
+ 1 36186
+ 5 36188
= 36192 8
= 36188 1
* 51 35860
+ 55 36195
* 51 427
+ 248 36197
= 36198 1
+ 1 36195
+ 5 36197
= 36201 8
spec 56 35860 4433
refl 36200
law 36204
subst 36202 36195 35860 36203 36205
+ 1 36197
= 36198 36207
refl 36196
law 36209
subst 36208 55 1 14209 36210
subst 36199 36200 36063 36206 36211
spec 13619 1 13620
spec 13618 35860 36213
subst 36194 36196 36063 36212 36214
refl 36191
law 36216
subst 36193 36186 36063 36215 36217
+ 1 36188
= 36189 36219
refl 36187
law 36221
subst 36220 55 1 14209 36222
subst 36190 36191 36064 36218 36223
spec 13618 36063 36213
subst 36185 36187 36064 36224 36225
refl 36182
law 36227
subst 36184 36177 36064 36226 36228
+ 1 36179
= 36180 36230
refl 36178
law 36232
subst 36231 13593 51 13608 36233
subst 36181 36182 36065 36229 36234
spec 13615 36064 13621
subst 36176 36178 36065 36235 36236
refl 36127
law 36238
subst 36175 36125 36065 36237 36239
subst 36131 36132 36073 36173 36240
spec 6609 1 6610
spec 6608 36065 36242
subst 36071 36127 36073 36241 36243
subst 36071 36073 35874 36124 36244
* 319 35876
* 4387 35879
= 36247 6606
= 35879 1
* 319 319
* 4387 4387
= 36251 1
+ 319 36063
spec 13561 36063 35190
* 1 319
+ 13613 36255
* 51 4387
* 5 4387
+ 36257 36258
= 36259 1
+ 319 36255
+ 4387 36258
= 36262 13560
= 36258 1
+ 52 35860
+ 32860 427
+ 1 427
= 36266 36267
refl 36265
law 36269
subst 36268 52 1 32920 36270
spec 32927 1 32928
subst 36264 36265 36063 36271 36272
refl 36261
law 36274
subst 36263 36255 36063 36273 36275
+ 1 36258
= 36259 36277
= 36257 1
+ 13593 248
= 36280 1
+ 51 55
+ 51 248
= 36283 319
refl 36282
law 36285
subst 36284 55 1 14209 36286
+ 1 248
= 36280 36288
refl 13614
law 36290
subst 36289 13593 51 13608 36291
subst 36281 36282 319 36287 36292
spec 13615 1 13621
subst 36279 13614 319 36293 36294
refl 36256
law 36296
subst 36278 13613 319 36295 36297
subst 36260 36261 36253 36276 36298
spec 6608 319 36242
subst 36252 36256 36253 36299 36300
subst 36252 36253 36065 36254 36301
* 319 208
* 4387 6
= 36304 6606
refl 36303
law 36306
subst 36305 208 319 23974 36307
* 1 6
= 35879 36309
refl 35876
law 36311
subst 36310 208 319 23974 36312
subst 36249 36303 36250 36308 36313
subst 36249 36250 36065 36302 36314
refl 36246
law 36316
subst 36248 35876 36065 36315 36317
* 1 35879
= 35880 36319
refl 35877
law 36321
subst 36320 208 319 23974 36322
subst 36062 36246 36066 36318 36323
subst 36062 36066 35874 36245 36324
refl 35878
law 36326
subst 36061 35877 35874 36325 36327
subst 35883 36043 35884 36060 36328
subst 35883 35884 35875 36042 36329
subst 35882 35878 35875 36330 36327
+ 51 319
+ 51 36063
* 36332 36333
+ 51 4387
+ 51 36067
* 36335 36336
= 36337 1
+ 1 36072
+ 51 36339
+ 36333 36340
+ 5 36074
+ 51 36342
+ 36336 36343
= 36344 1
+ 36063 36340
+ 51 36346
+ 36067 36343
+ 51 36348
= 36349 319
= 36348 1
+ 35860 36340
+ 1 36352
+ 427 36343
+ 5 36354
= 36355 8
= 36354 1
+ 35860 36339
+ 51 36358
+ 427 36342
+ 51 36360
= 36361 319
= 36360 1
spec 36096 36072 36097
subst 36363 36090 35872 36101 36364
refl 36359
law 36366
subst 36362 36358 35872 36365 36367
spec 35932 36339 35939
subst 36357 36359 35900 36368 36369
refl 36353
law 36371
subst 36356 36352 35900 36370 36372
spec 36103 36340 36104
subst 36351 36353 35901 36373 36374
subst 36351 35901 35874 35902 36375
refl 36347
law 36377
subst 36350 36346 35874 36376 36378
+ 36336 1
+ 51 36102
= 36380 36381
spec 13562 36063 13563
spec 36382 36340 36383
subst 36345 36347 35875 36379 36384
* 51 36333
* 319 36333
+ 36386 36387
* 51 36336
* 4387 36336
+ 36389 36390
= 36391 1
+ 36333 36387
+ 36336 36390
= 36394 36380
= 36390 1
+ 1 35868
+ 36333 36397
+ 5 35885
+ 36336 36399
= 36400 1
+ 36063 36397
+ 51 36402
+ 36067 36399
+ 51 36404
= 36405 319
= 36404 1
+ 35860 36397
+ 1 36408
+ 427 36399
+ 5 36410
= 36411 8
spec 36096 35868 36097
refl 36409
law 36414
subst 36412 36408 36072 36413 36415
spec 36103 36397 36104
subst 36407 36409 36339 36416 36417
refl 36403
law 36419
subst 36406 36402 36339 36418 36420
spec 36382 36397 36383
subst 36401 36403 36340 36421 36422
* 1 36333
+ 36386 36424
* 5 36336
+ 36389 36426
= 36427 1
+ 36333 36424
+ 36336 36426
= 36430 36380
= 36426 1
+ 52 36145
+ 32860 36147
= 36434 1
+ 1 36145
+ 5 36147
= 36437 8
refl 36436
law 36439
subst 36438 36145 35868 36154 36440
+ 1 36147
= 36434 36442
refl 36433
law 36444
subst 36443 52 1 32920 36445
subst 36435 36436 36397 36441 36446
spec 32927 36063 32928
subst 36432 36433 36397 36447 36448
refl 36429
law 36450
subst 36431 36424 36397 36449 36451
+ 1 36426
= 36427 36453
= 36389 1
+ 13593 36186
+ 13593 36188
= 36457 1
+ 51 36186
+ 51 36188
= 36460 319
refl 36459
law 36462
subst 36461 36186 36063 36215 36463
= 36457 36219
refl 36456
law 36466
subst 36465 13593 51 13608 36467
subst 36458 36459 36333 36464 36468
spec 13615 36063 13621
subst 36455 36456 36333 36469 36470
refl 36425
law 36472
subst 36454 36386 36333 36471 36473
subst 36428 36429 36398 36452 36474
spec 6608 36333 36242
subst 36396 36425 36398 36475 36476
subst 36396 36398 36340 36423 36477
refl 36393
law 36479
subst 36395 36387 36340 36478 36480
+ 1 36390
= 36391 36482
refl 36388
law 36484
subst 36483 36386 36333 36471 36485
subst 36392 36393 36341 36481 36486
* 36335 1
+ 55 6606
= 36488 36489
spec 6609 319 6610
spec 36490 36333 36491
subst 36338 36388 36341 36487 36492
subst 36338 36341 35875 36385 36493
* 208 1
s 36495
* 36332 36496
* 36335 35865
= 36498 36488
= 35865 1
+ 36063 51
+ 36067 51
= 36502 1
+ 51 35860
+ 1 36504
spec 11664 35860 11666
+ 35860 51
+ 1 36507
+ 427 51
+ 5 36509
= 36510 8
= 35930 36267
spec 15 35860 4433
spec 36512 51 36513
refl 36508
law 36515
subst 36511 36507 36504 36514 36516
spec 36103 51 36104
subst 36503 36508 36505 36517 36518
subst 36503 36505 36333 36506 36519
s 36063
= 1 36502
+ 36063 0
s 36523
+ 36067 0
s 36525
= 36526 208
add0 36063
law 36528
refl 36524
law 36530
subst 36527 36523 36063 36529 36531
addS 36063 0
law 36533
subst 36503 36524 36521 36532 36534
refl 36501
law 36536
subst 36522 36501 36521 36535 36537
= 35865 208
= 35864 1
* 319 1
* 4387 5
= 36542 1
+ 55 35860
+ 248 427
= 36545 36267
refl 36544
law 36547
subst 36546 55 1 14209 36548
spec 6608 1 36242
subst 36543 36544 36063 36549 36550
= 35864 64
refl 36495
law 36553
subst 36552 208 319 23974 36554
subst 36540 36541 36063 36551 36555
refl 36496
law 36557
subst 36539 36495 36063 36556 36558
subst 36500 36521 36501 36538 36559
subst 36500 36501 36333 36520 36560
refl 36497
law 36562
subst 36499 36496 36333 36561 36563
* 1 35865
= 35866 36565
s 208
= 15574 1
+ 319 51
+ 4387 51
= 36570 1
+ 51 3469
+ 51 6365
= 36573 319
refl 36572
law 36575
subst 36574 3469 319 23953 36576
spec 13561 51 35190
subst 36571 36572 36332 36577 36578
s 319
= 1 36570
+ 319 0
s 36582
+ 4387 0
s 36584
= 36585 208
add0 319
law 36587
refl 36583
law 36589
subst 36586 36582 319 36588 36590
addS 319 0
law 36592
subst 36571 36583 36580 36591 36593
refl 36569
law 36595
subst 36581 36569 36580 36594 36596
= 15574 208
refl 36567
law 36599
subst 36598 208 319 23974 36600
subst 36568 36580 36569 36597 36601
subst 36568 36569 36332 36579 36602
* 36567 36496
refl 36604
law 36605
subst 36566 36567 36332 36603 36606
subst 35867 36497 36334 36564 36607
subst 35867 36334 35875 36494 36608
subst 35867 35875 35878 36331 36609
subst 35863 208 5 23405 36610
mp 35856 35857 36611
intro 36612
mp 35853 4433 36613
intro 36614
gen 36615
mp 211 23398 36616
intro 36617
dne 36618
intro 36619
gen 36620
mp 435 35847 36621
intro 36622
spec 213 1 4433
mp 207 36624 16870
intro 36625
gen 36626
mp 426 36623 36627
intro 36628
imp 413 89
all 36630
= 31528 17
imp 36632 89
all 36633
imp 36634 89
imp 36635 89
imp 703 36636
imp 36637 89
imp 36638 89
all 36639
imp 36640 89
* 208 5
spec 403 36642 4433
spec 36641 17 36643
imp 711 89
all 36645
imp 36646 89
spec 36645 1 4433
imp 31535 711
* 468 1
+ 36650 5
= 36651 599
imp 36652 89
all 36653
imp 36654 89
imp 36655 89
imp 28831 36656
imp 36657 89
imp 36658 28840
all 36659
= 406 606
imp 36661 89
all 36662
imp 36663 89
imp 36664 89
imp 272 36665
imp 36666 89
= 606 274
imp 36668 89
all 36669
imp 36670 89
imp 36671 89
imp 272 36672
imp 36673 89
imp 36667 36674
all 36675
all 36676
spec 417 127 4433
spec 36677 17 36678
spec 36660 5 36679
spec 36649 1 36680
mp 413 36681 4433
mp 281 36648 36682
intro 36683
mp 36647 4433 36684
intro 36685
gen 36686
mp 36631 36644 36687
intro 36688
dne 36689
gen 36690
gen 36691
gen 36692
mp 424 36629 36693
intro 36694
mp 412 4433 31674
intro 36696
dne 36697
mp 272 4433 36698
mp 410 4433 4433
intro 36700
intro 36701
mp 412 4433 36702
intro 36703
dne 36704
spec 551 1 4433
= 1 31687
subst 36707 406 142 4433 31695
subst 11067 406 274 31696 36708
mp 275 36706 36709
intro 36710
mp 553 4433 36711
intro 36712
gen 36713
mp 409 36705 36714
intro 36715
dne 36716
mp 278 36699 36717
intro 36718
intro 36719
gen 36720
gen 36721
gen 36722
gen 36723
mp 418 36695 36724
intro 36725
= 392 183
imp 36727 89
all 36728
imp 36729 89
imp 36730 89
imp 390 36731
imp 36732 89
imp 36733 89
all 36734
imp 36735 89
imp 402 36736
all 36737
= 23406 0
imp 36739 89
all 36740
imp 36741 89
imp 36742 89
imp 5513 36743
imp 36744 89
imp 36745 89
all 36746
imp 36747 89
ind 402
+ 58 0
= 36750 0
imp 36751 89
all 36752
imp 36753 89
imp 36754 89
imp 323 36755
imp 36756 89
spec 36746 0 4433
mp 323 4433 35155
* 208 0
+ 36760 0
= 36761 0
spec 36752 0 4433
* 6 0
+ 36764 0
= 36765 1
mul0 208
law 36767
add0 36760
law 36769
subst 36766 36760 0 36768 36770
mp 36762 36763 36771
intro 36772
mp 36754 36759 36773
intro 36774
mp 36757 36758 36775
intro 36776
mp 36748 36749 36777
+ 658 5
= 36779 386
imp 36780 89
all 36781
imp 36782 89
imp 36783 89
imp 20637 36784
imp 36785 89
imp 36786 89
all 36787
imp 36788 89
mp 396 4433 4433
intro 36790
intro 36791
mp 398 4433 36792
intro 36793
dne 36794
+ 25045 5
= 36796 648
imp 36797 89
all 36798
imp 36799 89
imp 36800 89
imp 23432 36801
imp 36802 89
imp 36803 89
all 36804
imp 36805 89
= 6 386
imp 36807 89
= 29037 648
imp 36809 89
all 36810
imp 36811 89
+ 658 183
= 36813 386
imp 36814 89
all 36815
imp 36816 89
imp 36817 89
imp 36812 36818
imp 36819 89
spec 36804 6 4433
imp 6359 89
= 29042 5
imp 36823 89
all 36824
imp 36825 89
imp 36822 36826
imp 5577 36827
spec 225 6 4433
spec 36828 386 36829
mp 30906 36830 4433
mp 36808 36831 4433
mp 36812 4433 36832
+ 391 6
= 36834 183
spec 36815 1 4433
+ 655 183
= 36837 1
s 392
s 31717
= 36840 208
refl 36839
law 36842
subst 36841 392 17 4433 36843
addS 391 5
law 36845
subst 36838 36839 183 36844 36846
mp 36835 36836 36847
intro 36848
mp 36817 36833 36849
intro 36850
mp 36820 36821 36851
intro 36852
mp 36806 4433 36853
intro 36854
+ 658 0
= 36856 386
imp 36857 89
all 36858
imp 36859 89
imp 36860 89
imp 17909 36861
imp 36862 89
spec 36804 0 4433
spec 323 127 4433
mp 17909 4433 36865
* 386 208
+ 36867 0
= 36868 183
spec 36858 208 4433
+ 32132 0
= 36871 1
+ 391 386
= 31978 1
+ 64 1
+ 64 183
= 36875 36876
= 1 648
= 1 183
refl 6
law 36880
subst 36879 6 386 4433 36881
subst 36878 386 6 36882 8207
+ 58 6
refl 36884
law 36885
subst 36877 6 386 36883 36886
subst 36874 36834 183 36847 36887
mulS 386 1
law 36889
add0 36867
law 36891
subst 36872 36867 36873 36890 36892
subst 36872 36873 183 36888 36893
mp 36869 36870 36894
intro 36895
mp 36860 36866 36896
intro 36897
mp 36863 36864 36898
intro 36899
mp 36806 4433 36900
intro 36901
mp 36808 36855 36902
intro 36903
dne 36904
mp 36806 4433 36905
intro 36906
gen 36907
mp 395 36795 36908
intro 36909
dne 36910
intro 36911
mp 398 4433 31870
intro 36913
dne 36914
mp 390 36912 36915
mp 36789 4433 36916
intro 36917
gen 36918
mp 401 4433 36919
intro 36920
dne 36921
intro 36922
gen 36923
mp 36738 36778 36924
gen 36925
mp 404 36726 36926
intro 36927
= 8 386
imp 36929 89
all 36930
imp 36931 89
imp 36932 371
imp 332 36933
all 36934
imp 36935 375
imp 36936 89
imp 36937 89
imp 332 36938
imp 36939 89
imp 36940 89
all 36941
imp 36942 89
imp 383 36943
all 36944
imp 2099 371
imp 332 36946
all 36947
imp 36948 215
imp 36949 89
imp 36950 89
imp 332 36951
imp 36952 89
imp 36953 89
all 36954
imp 36955 89
ind 383
= 59 183
imp 36958 89
all 36959
imp 36960 89
imp 2099 36961
imp 332 36962
all 36963
imp 117 89
imp 36964 36965
imp 36966 89
imp 36967 89
imp 323 36968
imp 36969 89
spec 36954 208 4433
= 319 0
imp 36972 89
all 36973
imp 36974 89
spec 196 0 4433
spec 5252 1 5253
spec 5251 0 36977
mp 332 36978 4433
mp 2099 36979 4433
mp 36975 36976 36980
intro 36981
dne 36982
intro 36983
intro 36984
gen 36985
mp 36964 4433 36986
mp 117 36987 31510
intro 36988
mp 36967 36759 36989
intro 36990
mp 36970 36971 36991
intro 36992
mp 36956 36957 36993
= 8 648
imp 36995 89
all 36996
imp 36997 89
imp 36998 371
imp 332 36999
all 37000
imp 722 89
imp 37001 37002
imp 37003 89
imp 37004 89
imp 332 37005
imp 37006 89
imp 37007 89
all 37008
imp 37009 89
* 5 183
= 319 37011
imp 37012 89
all 37013
imp 37014 89
* 17 386
= 59 37016
imp 37017 89
all 37018
imp 37019 89
imp 36932 37020
imp 332 37021
all 37022
= 128 37011
imp 37024 89
all 37025
imp 37026 89
imp 37027 89
imp 37023 37028
imp 37029 89
imp 37030 89
imp 37015 37031
imp 37032 89
spec 37008 36309 4433
spec 338 6 15545
mp 332 37035 4433
spec 323 5 4433
mp 21638 37036 37037
mp 37015 4433 37038
imp 36879 89
spec 20012 183 20014
imp 451 503
imp 332 37042
spec 37043 1 4433
mp 332 37044 4433
spec 354 17 20638
spec 224 183 32223
mp 36932 37047 4433
mp 37040 37048 4433
mp 390 37046 37049
mp 367 37045 37050
mp 371 37041 37051
mp 37020 4433 37052
intro 37053
= 64 37011
spec 37018 5 4433
= 1460 37016
subst 3608 1 183 4433 6730
* 1 386
= 391 37059
spec 66 183 4433
spec 37060 5 37061
subst 37057 183 1 37058 37062
mp 37055 37056 37063
intro 37064
mp 37020 4433 37065
intro 37066
mp 37040 37054 37067
intro 37068
dne 37069
intro 37070
intro 37071
gen 37072
mp 37023 4433 37073
= 8 37011
imp 37075 89
all 37076
imp 37077 89
spec 16899 1 16900
spec 32365 36309 37079
mp 136 37080 4433
spec 362 1 4433
spec 361 6 37082
mp 21638 37083 37037
mp 37078 37081 37084
mp 37027 37074 37085
intro 37086
mp 37030 37039 37087
intro 37088
mp 37033 37034 37089
intro 37090
intro 37091
mp 136 4433 4433
intro 37093
intro 37094
mp 376 4433 37095
intro 37096
dne 37097
mp 136 37092 37098
intro 37099
mp 374 4433 4433
intro 37101
intro 37102
mp 376 4433 37103
intro 37104
dne 37105
mp 374 37100 37106
intro 37107
mp 377 4433 4433
intro 37109
intro 37110
mp 379 4433 37111
intro 37112
dne 37113
mp 377 37108 37114
intro 37115
mp 379 4433 30872
intro 37117
dne 37118
mp 332 37116 37119
intro 37120
mp 380 37121 4433
mp 37010 4433 37122
intro 37123
gen 37124
mp 382 4433 37125
intro 37126
dne 37127
intro 37128
gen 37129
mp 36945 36994 37130
gen 37131
mp 385 36928 37132
intro 37133
+ 8293 1
= 37135 69
imp 37136 89
all 37137
imp 37138 89
= 25 8293
imp 37140 89
all 37141
imp 37142 89
= 128 8295
imp 37144 89
all 37145
imp 37146 89
+ 8295 1
= 37148 5
imp 37149 89
all 37150
imp 37151 89
imp 37152 136
imp 37147 37153
spec 32366 32860 32367
spec 37154 59 37155
= 5 32860
spec 6751 32860 6752
= 1 8293
refl 32860
law 37160
subst 37159 32860 5 27733 37161
mp 37157 37158 37162
mp 37143 37156 37163
= 37148 163
imp 37165 89
all 37166
imp 37167 89
imp 332 37168
imp 7972 37169
all 7982
= 5630 163
imp 37172 89
all 37173
imp 37174 89
imp 123 37175
imp 21355 37176
all 37177
all 37178
spec 172 5 4433
spec 37179 5 37180
spec 37171 51 37181
spec 37170 1 37182
mp 6430 37183 6470
mp 332 37184 4433
mp 37139 37164 37185
intro 37186
gen 37187
gen 37188
mp 363 37134 37189
intro 37190
+ 6369 1
= 37192 6365
imp 37193 89
all 37194
imp 37195 89
= 13728 18
imp 37197 89
all 37198
imp 37199 89
imp 37200 1410
all 37201
spec 181 5 4433
spec 37202 1 37203
spec 179 51 37204
= 184 6365
imp 37206 89
all 37207
imp 37208 89
= 37192 183
imp 37210 89
all 37211
imp 37212 89
+ 12762 1
= 37214 386
imp 37215 89
all 37216
imp 37217 89
= 37214 5
imp 37219 89
all 37220
imp 37221 89
imp 5577 37222
imp 37218 37223
+ 12921 1
= 37225 17
imp 37226 89
all 37227
imp 37228 89
= 37225 5
imp 37230 89
all 37231
imp 37232 89
imp 123 37233
imp 37229 37234
all 37235
spec 140 6365 4433
spec 37236 6 37237
spec 37224 3469 37238
= 6365 6
imp 6371 37222
spec 125 6365 4433
spec 37241 6 37242
subst 36879 6 4387 6396 36881
subst 6371 4387 6 37244 6368
mp 37240 37243 37245
mp 37213 37239 37246
= 7 6365
imp 37248 89
all 37249
imp 37250 89
imp 201 5577
imp 21371 37252
spec 6328 208 6329
spec 37253 3469 37254
mp 188 37255 4433
= 208 3469
spec 23947 3469 23948
subst 23954 3469 319 23953 23965
subst 23946 319 3469 37259 23974
mp 37257 37258 37260
mp 37251 37256 37261
mp 37209 37247 37262
mp 37196 37205 37263
intro 37264
gen 37265
gen 37266
mp 356 37191 37267
intro 37268
= 1509 436
imp 37270 89
all 37271
imp 37272 89
* 127 64
= 37274 69
spec 37271 64 4433
* 142 8181
= 37277 1
* 341 5
* 2242 17
= 37280 1460
refl 37279
law 37282
subst 37281 341 17 4433 37283
= 1 37280
spec 19554 5 19560
subst 37285 37279 37274 37286 37283
subst 37278 37279 69 37284 37287
mp 37275 37276 37288
intro 37289
mp 37273 4433 37290
intro 37291
gen 37292
mp 344 4433 37293
intro 37294
dne 37295
intro 37296
gen 37297
gen 37298
gen 37299
mp 353 37269 37300
intro 37301
+ 13593 1
= 37303 69
imp 37304 89
all 37305
imp 37306 89
= 319 13593
imp 37308 89
all 37309
imp 37310 89
= 37303 5
imp 37312 89
all 37313
imp 37314 89
imp 37315 332
imp 37311 37316
spec 5252 13593 5253
spec 37317 59 37318
= 51 13593
imp 5192 332
spec 125 51 4433
spec 37321 13593 37322
= 1 13593
refl 13593
law 37325
subst 37324 13593 51 13608 37326
mp 37320 37323 37327
mp 37311 37319 37328
= 37303 163
imp 37330 89
all 37331
imp 37332 89
imp 332 37333
imp 580 37334
= 32413 2242
imp 37336 89
all 37337
imp 37338 89
imp 123 37339
imp 447 37340
all 37341
spec 32428 5 32429
spec 37342 51 37343
spec 37335 1 37344
mp 328 37345 4433
mp 332 37346 4433
mp 37307 37329 37347
intro 37348
intro 37349
gen 37350
gen 37351
mp 340 37302 37352
intro 37353
gen 21644
mp 324 37354 37355
intro 37356
s 15255
+ 37358 1
= 37359 288
imp 37360 89
all 37361
imp 37362 89
+ 293 15255
= 51 37364
imp 37365 89
all 37366
imp 37367 89
imp 37368 89
imp 37363 37369
imp 37370 89
imp 29645 37371
imp 266 37372
all 37373
all 37374
imp 37375 29657
imp 37376 89
imp 37377 89
imp 29638 37378
imp 37379 89
imp 37380 89
all 37381
imp 37382 89
spec 315 51 4433
+ 24566 1
= 37385 29697
imp 37386 89
all 37387
imp 37388 89
+ 29702 15261
= 51 37390
imp 37391 89
all 37392
imp 37393 89
imp 37394 89
imp 37389 37395
imp 37396 89
imp 29695 37397
imp 266 37398
all 37399
all 37400
imp 37401 29715
imp 37402 89
imp 37403 89
imp 29680 37404
imp 37405 89
spec 37381 51 4433
mp 37401 4433 29809
mp 29680 37408 29786
intro 37409
mp 37403 29787 37410
intro 37411
mp 37406 37407 37412
intro 37413
mp 37383 37384 37414
intro 37415
gen 37416
mp 318 37357 37417
intro 37418
imp 132 89
= 236 235
= 235 27240
imp 37422 20680
imp 35160 37423
= 27240 236
imp 37425 1691
imp 1410 37426
all 37427
spec 241 5 4433
spec 37428 17 37429
spec 37424 1 37430
imp 37002 451
spec 221 17 4433
spec 37432 5 37433
mp 37420 37434 4433
mp 462 37431 37435
* 127 6
= 1 37437
refl 235
law 37439
subst 37438 235 236 4433 37440
mp 37421 37436 37441
subst 2003 5 17 37442 5212
mp 37 4433 37443
intro 37444
= 27240 235
imp 37446 15906
imp 147 37447
* 142 208
= 37449 236
imp 37450 17095
imp 16896 37451
all 37452
spec 241 17 4433
spec 37453 5 37454
spec 37448 1 37455
mp 132 37456 4433
mp 237 37457 4433
mp 37 4433 37458
intro 37459
mp 37420 37445 37460
intro 37461
dne 37462
intro 37463
gen 37464
gen 37465
gen 37466
mp 245 37419 37467
intro 37468
= 36309 0
= 142 143
= 1 16727
refl 13646
law 37473
subst 37472 13646 127 20987 37474
subst 37471 0 1 7055 37475
subst 7221 128 17 4433 37476
intro 37477
= 36875 0
= 8192 0
imp 37480 206
spec 233 64 4433
spec 37481 1 37482
+ 8181 5
= 37484 1
= 1 37011
mulS 1 5
law 37487
refl 36309
law 37489
subst 37486 36309 36875 37488 37490
subst 37485 36309 0 4433 37491
mp 37479 37483 37492
mp 206 37478 37493
intro 37494
+ 37437 36309
+ 37437 0
= 37496 37497
+ 1 37011
= 37499 10918
= 37011 0
imp 37500 37501
+ 1 37016
= 37503 13
= 37016 5
imp 37504 37505
all 37506
spec 46 36309 4433
spec 37507 0 37508
spec 37502 37437 37509
* 142 183
+ 37511 37011
= 37512 1
* 128 6
* 6266 183
= 37515 1
+ 37511 0
= 1 37517
add0 37437
law 37519
refl 37497
law 37521
subst 37518 37497 37437 37520 37522
= 1 37511
refl 37437
law 37525
subst 37524 37437 4211 4433 37526
subst 8285 37437 37497 37523 37527
* 1 183
= 37515 37529
refl 37514
law 37531
subst 37530 128 17 4433 37532
subst 37516 4211 37497 37528 37533
+ 15261 127
+ 64 37535
+ 1 37536
= 1 37515
* 3397 4387
* 14247 4481
= 37540 1
+ 1 64
+ 37542 37535
+ 35404 1
+ 5 8192
= 37544 37545
spec 22 64 11688
spec 37546 37535 37547
* 1 4387
* 127 4387
+ 37549 37550
* 5 4481
* 142 4481
+ 37552 37553
= 37554 1
+ 37542 37550
+ 35404 37553
= 37557 37544
= 37553 1
+ 127 15261
spec 12992 15261 12993
+ 8295 163
+ 20057 161
= 37563 1
+ 127 163
+ 142 161
= 37566 143
refl 37565
law 37568
subst 37567 163 15261 24560 37569
= 37563 24704
spec 53 127 4433
refl 37562
law 37573
subst 37571 8295 127 37572 37574
subst 37564 37565 37560 37570 37575
* 142 319
+ 20057 1509
= 37577 37578
spec 35471 51 35472
spec 37579 5 37580
subst 37559 37562 37560 37576 37581
subst 37559 37560 37535 37561 37582
refl 37556
law 37584
subst 37558 37550 37535 37583 37585
+ 1 37553
= 37554 37587
= 37552 1
+ 52 64
+ 32860 8181
= 37591 8182
refl 37590
law 37593
subst 37592 52 1 32920 37594
spec 32927 5 32928
subst 37589 37590 37542 37595 37596
refl 37551
law 37598
subst 37588 37549 37542 37597 37599
subst 37555 37556 37543 37586 37600
* 14247 1
+ 59 1509
= 37602 37603
spec 79 127 32938
spec 37604 4387 37605
subst 37541 37551 37543 37601 37606
subst 37541 37543 37537 37548 37607
* 3397 6
* 14247 183
= 37610 37602
refl 37609
law 37612
subst 37611 6 4387 6396 37613
spec 12992 1 12993
subst 37530 128 3397 37615 37532
subst 37516 37609 37539 37614 37616
subst 37516 37539 37537 37608 37617
subst 37538 37514 37537 37618 37532
+ 37535 37542
+ 2459 142
+ 37621 35404
= 37622 1
+ 64 127
+ 1 37624
+ 15261 37625
+ 8181 142
+ 5 37627
+ 2459 37628
= 37629 1
+ 15261 37624
+ 1 37631
+ 2459 37627
+ 5 37633
= 37634 8
+ 2459 8192
+ 8181 24554
= 37636 37637
spec 35575 64 35576
spec 37638 127 37639
refl 37632
law 37641
subst 37635 37631 37536 37640 37642
spec 35575 1 35576
spec 34658 37624 37644
subst 37630 37632 37537 37643 37645
+ 127 37542
+ 15261 37647
+ 142 35404
+ 2459 37649
= 37650 24554
= 37649 1
+ 127 64
+ 1 37653
+ 142 8181
+ 5 37655
= 37656 8
spec 12992 64 12993
refl 37654
law 37659
subst 37657 37653 37624 37658 37660
spec 13679 64 33227
subst 37652 37654 37625 37661 37662
refl 37648
law 37664
subst 37651 37647 37625 37663 37665
+ 37621 1
+ 2459 143
= 37667 37668
+ 884 5
+ 37670 1
= 37671 35571
all 37672
spec 23 15261 4433
spec 37673 127 37674
spec 37669 37542 37675
subst 37623 37648 37626 37666 37676
subst 37623 37626 37537 37646 37677
+ 37535 36309
+ 37621 37011
= 37680 37667
= 37011 1
= 37011 59
subst 37683 6 4387 6396 37490
subst 37682 37549 37542 37597 37684
refl 37679
law 37686
subst 37681 36309 37542 37685 37687
= 37512 37499
= 37511 1
= 37511 1509
subst 37691 6 4387 6396 37526
subst 37690 37550 37535 37583 37692
refl 37496
law 37694
subst 37689 37437 37535 37693 37695
subst 37513 37679 37620 37688 37696
subst 37513 37620 37537 37678 37697
subst 37513 37537 37514 37619 37698
subst 37513 37514 37497 37534 37699
mp 37498 37510 37700
mp 37470 37495 37701
mp 15906 4433 37702
intro 37703
gen 37704
mp 131 4433 37705
intro 37706
dne 37707
intro 37708
intro 37709
gen 37710
gen 37711
gen 37712
mp 242 37469 37713
intro 37714
+ 5 208
= 37716 0
= 208 0
imp 37717 37718
imp 232 37719
all 37720
= 10918 0
imp 37722 1549
ind 232
mp 37723 37724 17171
= 9 0
nz 8
law 37727
s 18
= 37729 1
+ 17 6
= 1 37731
addS 5 1
law 37733
refl 37716
law 37735
subst 37732 37716 9 37734 37736
subst 37730 37716 0 4433 37737
mp 37726 37728 37738
intro 37739
dne 37740
intro 37741
intro 37742
gen 37743
mp 37721 37725 37744
gen 37745
mp 234 37715 37746
intro 37747
spec 6328 1 6329
spec 5579 5 37749
spec 29306 1 29307
mp 123 37751 4433
mp 202 37752 4433
mp 201 37750 37753
mp 219 37754 4433
mp 29791 29792 37755
intro 37756
dne 37757
intro 37758
intro 37759
gen 37760
gen 37761
mp 230 37748 37762
intro 37763
mp 207 36624 4433
spec 1975 1 4433
+ 648 5
= 37767 1
= 1 148
refl 150
law 37770
subst 37769 150 17 4433 37771
subst 1746 17 150 37772 6152
= 37767 143
+ 51 3397
+ 127 208
+ 142 6
= 1 37777
= 37777 1
+ 142 4387
= 37780 1
+ 51 6266
= 37782 319
refl 13675
law 37784
subst 37783 128 3397 37615 37785
spec 12936 1 12941
subst 37781 13675 37775 37786 37787
= 37777 143
refl 37776
law 37790
subst 37789 208 319 23974 37791
subst 37779 13674 37775 37788 37792
subst 37778 37776 37775 37793 37791
+ 12970 1
+ 12932 5
= 37796 1
+ 12932 1
= 37798 12935
spec 13562 127 13563
spec 37799 1 37800
subst 37797 13675 37775 37786 37801
= 37767 13
refl 752
law 37804
subst 37803 386 12970 24729 37805
subst 37768 37795 37775 37802 37806
subst 37768 37775 37776 37794 37807
subst 37774 208 5 23405 37808
subst 37768 150 17 37773 37809
mp 5570 37766 37810
intro 37811
mp 1977 4433 37812
intro 37813
gen 37814
mp 211 37765 37815
intro 37816
dne 37817
mp 5573 4433 37818
intro 37819
= 127 128
subst 37821 0 1 7055 27768
subst 17956 25 5 4433 37822
mp 37 4433 37823
intro 37824
dne 37825
mp 5573 4433 37826
intro 37827
mp 207 37820 37828
intro 37829
dne 37830
mp 5573 4433 37831
intro 37832
gen 37833
mp 122 4433 37834
intro 37835
dne 37836
intro 37837
intro 37838
gen 37839
gen 37840
mp 226 37764 37841
intro 37842
imp 201 89
= 8 183
imp 37845 89
all 37846
imp 37847 89
imp 37844 37848
all 37849
imp 221 37850
all 37851
imp 112 89
imp 37853 2099
all 37854
ind 221
mp 112 4433 5585
intro 37857
dne 37858
intro 37859
gen 37860
mp 37855 37856 37861
spec 190 1 4433
spec 189 17 37863
spec 37432 1 4433
imp 722 21335
spec 190 17 4433
spec 37866 1 37867
mp 136 37868 4433
subst 6325 208 5 23405 37869
mp 5573 4433 37870
intro 37871
mp 375 37865 37872
mp 367 37864 37873
subst 36998 208 5 23405 37874
mp 20553 4433 37875
intro 37876
gen 37877
mp 211 37765 37878
intro 37879
dne 37880
mp 37848 4433 37881
intro 37882
spec 112 6 4433
subst 36932 0 1 7055 37884
mp 37848 4433 37885
intro 37886
mp 207 37883 37887
intro 37888
dne 37889
intro 37890
gen 37891
intro 37892
gen 37893
mp 37852 37862 37894
mp 222 37843 37895
intro 37896
imp 37718 89
= 6 208
imp 37899 89
all 37900
imp 37901 89
imp 37898 37902
imp 213 37903
all 37904
= 0 208
imp 37906 89
all 37907
imp 37908 89
imp 1562 37909
ind 213
dne 26450
intro 37912
mp 37910 37911 37913
= 208 208
spec 37900 1 4433
refl 208
law 37917
mp 37915 37916 37918
intro 37919
intro 37920
intro 37921
gen 37922
mp 37905 37914 37923
mp 214 37897 37924
intro 37925
mp 201 37750 4433
spec 124 5 6964
subst 2003 5 1 4433 5212
mp 3608 37928 37929
mp 219 37927 37930
mp 29791 29792 37931
intro 37932
intro 37933
gen 37934
gen 37935
mp 205 37926 37936
intro 37937
nz 1
law 37939
= 37716 6372
+ 1 6
= 37942 10918
= 6 0
imp 37943 37944
= 10863 13
= 183 5
imp 37946 37947
all 37948
spec 46 208 4433
spec 37949 0 37950
spec 37945 5 37951
= 37731 1
= 1 6374
refl 6372
law 37955
subst 37954 6372 5 6378 37956
subst 35170 5 6372 37957 4433
+ 17 4387
= 37959 1
spec 11675 1 11681
subst 37960 11663 35167 35177 37961
= 37731 25
subst 37963 208 319 23974 37736
subst 37953 11662 35167 37962 37964
subst 37953 35167 7 35188 37965
subst 37953 7 6372 37958 37966
mp 37941 37952 37967
mp 37718 37940 37968
mp 89 4433 37969
intro 37970
gen 37971
mp 194 4433 37972
intro 37973
dne 37974
intro 37975
gen 37976
mp 197 37938 37977
intro 37978
spec 21369 1 4433
= 8404 208
= 1 150
refl 25
law 37983
subst 37982 25 5 4433 37984
subst 2003 5 25 37985 5212
= 8404 1
+ 51 42
s 25
= 1 8405
= 8405 1
+ 42 51
+ 7126 51
= 37993 1
+ 1 4481
spec 11664 17 11666
+ 1 6369
+ 5 12762
= 37998 8
refl 37997
law 38000
subst 37999 6369 4481 13643 38001
+ 7126 1
= 38003 11677
spec 22 17 11688
spec 38004 51 38005
subst 37994 37997 37995 38002 38006
subst 37994 37995 37988 37996 38007
s 42
= 1 37993
+ 42 0
s 38011
+ 7126 0
s 38013
= 38014 208
add0 42
law 38016
refl 38012
law 38018
subst 38015 38011 42 38017 38019
addS 42 0
law 38021
subst 37994 38012 38009 38020 38022
refl 37992
law 38024
subst 38010 37992 38009 38023 38025
= 8405 208
refl 37989
law 38028
subst 38027 25 42 22509 38029
subst 37991 38009 37992 38026 38030
subst 37991 37992 37988 38008 38031
subst 37990 37989 37988 38032 38029
+ 12970 5
= 38034 1
+ 51 150
= 38036 319
refl 11674
law 38038
subst 38037 25 42 22509 38039
= 37795 13675
spec 13562 17 13563
spec 38041 1 38042
subst 38035 11674 37988 38040 38043
= 8404 13
refl 184
law 38046
subst 38045 183 4481 13660 38047
subst 37987 35178 37988 38044 38048
subst 37987 37988 37989 38033 38049
subst 37981 25 5 37986 38050
mp 185 37980 38051
intro 38052
mp 21371 4433 38053
intro 38054
gen 38055
mp 122 4433 38056
intro 38057
dne 38058
intro 38059
gen 38060
gen 38061
mp 191 37979 38062
intro 38063
spec 145 1 4433
+ 128 5
= 38066 18
= 13728 128
= 6266 127
imp 38068 38069
= 30442 8
= 30441 5
imp 38071 38072
all 38073
spec 40 128 4433
spec 38074 17 38075
spec 38070 5 38076
+ 6266 17
= 38078 1
+ 1 7126
+ 148 5
= 1 38081
= 38081 1
+ 7219 5
= 38084 1
+ 5 3397
spec 32 127 11769
+ 17 6266
= 38088 25
refl 11677
law 38090
subst 38089 128 3397 37615 38091
+ 7219 1
+ 17 143
= 38093 38094
spec 11749 127 11750
spec 38095 1 38096
subst 38085 11677 38086 38092 38097
subst 38085 38086 38080 38087 38098
= 38081 13
refl 174
law 38101
subst 38100 150 7126 22782 38102
subst 38083 38003 38080 38099 38103
subst 38082 174 38080 38104 38102
+ 3397 5
+ 14247 17
= 38107 1
+ 1 150
+ 5 148
= 38110 8
refl 38109
law 38112
subst 38111 150 7126 22782 38113
+ 14247 1
= 38115 13678
spec 22 127 11688
spec 38116 5 38117
subst 38108 38109 38080 38114 38118
= 38078 42
refl 38066
law 38121
subst 38120 128 3397 37615 38122
subst 38079 38106 38080 38119 38123
subst 38079 38080 174 38105 38124
subst 38079 174 18 4433 38125
mp 38067 38077 38126
mp 129 38065 38127
intro 38128
mp 147 4433 38129
intro 38130
gen 38131
mp 177 4433 38132
intro 38133
dne 38134
intro 38135
gen 38136
gen 38137
gen 38138
mp 182 38064 38139
intro 38140
= 7954 161
imp 38142 89
all 38143
imp 38144 89
= 24649 1219
imp 38146 89
all 38147
imp 38148 89
+ 15261 1509
+ 1219 38150
= 38151 161
spec 38147 38150 4433
+ 2459 64
+ 7777 38154
= 38155 1139
= 1 13766
refl 562
law 38158
subst 38157 562 142 4433 38159
subst 2899 142 562 38160 21488
* 13766 5
+ 2459 38162
+ 7777 38163
* 13766 1
= 38164 38165
= 1 6266
refl 128
law 38168
subst 38167 128 17 4433 38169
subst 1746 17 128 38170 6152
= 38164 1
+ 15261 884
+ 6157 38173
+ 64 38174
* 562 128
* 13766 6266
= 1 38177
= 38177 1
* 11071 3397
* 11164 14247
= 38181 1
+ 64 15261
+ 6157 884
+ 38183 38184
+ 8181 2459
+ 1018 3357
+ 38186 38187
= 38188 1
+ 15261 38184
+ 64 38190
+ 2459 38187
+ 8181 38192
= 38193 8192
+ 2459 6163
+ 1018 24554
= 38195 38196
spec 35575 6157 35576
spec 38197 884 38198
refl 38191
law 38200
subst 38194 38190 38174 38199 38201
+ 38186 1
= 38203 37637
spec 33559 15261 33560
spec 38204 38184 38205
subst 38189 38191 38175 38202 38206
* 5 3397
* 282 3397
+ 38208 38209
* 17 14247
* 599 14247
+ 38211 38212
= 38213 1
+ 38183 38209
+ 38186 38212
= 38216 38203
= 38212 1
+ 1364 1219
+ 5598 7777
= 38220 1
+ 6157 1219
+ 1018 7777
= 38223 6163
spec 6166 127 6167
refl 38222
law 38226
subst 38224 1219 884 38225 38227
+ 1 7777
= 38220 38229
refl 38219
law 38231
subst 38230 1364 6157 6174 38232
subst 38221 38222 38184 38228 38233
spec 6182 127 6189
subst 38218 38219 38184 38234 38235
refl 38215
law 38237
subst 38217 38209 38184 38236 38238
+ 1 38212
= 38213 38240
= 38211 1
+ 59 15261
+ 69 2459
= 38244 24555
refl 38243
law 38246
subst 38245 59 64 15276 38247
spec 32876 1 32877
spec 72 127 38249
subst 38242 38243 38183 38248 38250
refl 38210
law 38252
subst 38241 38208 38183 38251 38253
subst 38214 38215 38185 38239 38254
* 11164 1
+ 70 1635
= 38256 38257
* 150 1
+ 341 59
= 38259 38260
all 38261
spec 80 5 4433
spec 38262 282 38263
spec 38258 3397 38264
subst 38182 38210 38185 38255 38265
subst 38182 38185 38175 38207 38266
* 11071 128
* 11164 6266
= 38269 38256
refl 38268
law 38271
subst 38270 128 3397 37615 38272
* 1 6266
= 38177 38274
spec 11698 5 11699
refl 38176
law 38277
subst 38275 562 11071 38276 38278
subst 38179 38268 38180 38273 38279
subst 38179 38180 38175 38267 38280
subst 38178 38176 38175 38281 38278
+ 6157 15261
+ 64 38283
+ 884 38284
+ 1018 2459
+ 8181 38286
+ 3357 38287
= 38288 1
+ 884 38283
+ 64 38290
+ 3357 38286
+ 8181 38292
= 38293 8192
= 38292 1
+ 884 15261
+ 6157 38296
+ 3357 2459
+ 1018 38298
= 38299 6163
+ 3357 1
+ 1 3357
= 38301 38302
spec 15 884 4433
spec 38303 15261 38304
refl 38297
law 38306
subst 38300 38296 38173 38305 38307
+ 3357 6163
+ 1018 38301
= 38309 38310
+ 14251 8
+ 14251 1
+ 5 38313
= 38312 38314
all 38315
spec 34 884 4433
spec 38316 6157 38317
spec 38311 15261 38318
subst 38295 38297 38174 38308 38319
refl 38291
law 38321
subst 38294 38290 38174 38320 38322
+ 3357 8192
+ 8181 38301
= 38324 38325
spec 38316 64 38317
spec 38326 38283 38327
subst 38289 38291 38175 38323 38328
* 562 1
+ 15261 38330
+ 884 38331
+ 3357 38163
= 38333 38301
= 38163 1
+ 64 6157
+ 15261 38336
+ 8181 1018
+ 2459 38338
= 38339 1
+ 15261 6157
+ 64 38341
+ 2459 1018
+ 8181 38343
= 38344 8192
spec 24556 6157 24557
refl 38342
law 38347
subst 38345 38341 38283 38346 38348
spec 37638 6157 37639
subst 38340 38342 38284 38349 38350
= 38163 24554
= 38162 1
* 11071 1
* 11164 5
= 38355 1
+ 59 1364
+ 69 5598
= 38358 1
+ 64 1364
+ 8181 5598
= 38361 8192
refl 38360
law 38363
subst 38362 1364 6157 6174 38364
= 38358 23192
refl 38357
law 38367
subst 38366 59 64 15276 38368
subst 38359 38360 38336 38365 38369
spec 38258 1 38264
subst 38356 38357 38336 38370 38371
= 38162 64
refl 38330
law 38374
subst 38373 562 11071 38276 38375
subst 38353 38354 38336 38372 38376
refl 38331
law 38378
subst 38352 38330 38336 38377 38379
subst 38335 38337 38284 38351 38380
refl 38332
law 38382
subst 38334 38331 38284 38381 38383
+ 1 38163
= 38164 38385
+ 1219 38331
refl 38387
law 38388
subst 38386 1219 884 38225 38389
subst 38172 38332 38285 38384 38390
subst 38172 38285 38175 38329 38391
subst 38172 38175 38176 38282 38392
subst 38166 128 17 38171 38393
subst 38156 562 142 38161 38394
mp 38152 38153 38395
intro 38396
mp 38149 4433 38397
intro 38398
gen 38399
mp 131 4433 38400
intro 38401
dne 38402
mp 38145 4433 38403
intro 38404
gen 38405
mp 146 4433 38406
intro 38407
dne 38408
intro 38409
intro 38410
gen 38411
gen 38412
gen 38413
gen 38414
mp 173 38141 38415
intro 38416
+ 8373 1
= 38418 148
imp 38419 89
all 38420
imp 38421 89
+ 1222 1
= 38423 8373
imp 38424 89
all 38425
imp 38426 89
+ 8373 8
= 38428 148
spec 38425 8 4433
+ 1222 18
= 38431 3397
+ 13766 1
= 38431 38433
= 38431 1
+ 5 27978
+ 1 38436
+ 562 128
+ 13766 6266
= 1 38439
= 38439 1
+ 11071 3397
+ 11164 14247
= 38443 1
+ 1 27978
+ 5 38445
spec 32 27978 11769
+ 282 3397
+ 5 38448
+ 599 14247
+ 17 38450
= 38451 25
= 38450 1
+ 1 8373
+ 5 1222
= 38455 8
spec 11698 127 11699
refl 38454
law 38458
subst 38456 8373 27978 38457 38459
+ 606 8
+ 5 2556
= 38461 38462
all 38463
spec 34 282 4433
spec 38464 1 38465
spec 12985 127 38466
subst 38453 38454 38445 38460 38467
refl 38449
law 38469
subst 38452 38448 38445 38468 38470
spec 11747 3397 11751
subst 38444 38449 38446 38471 38472
subst 38444 38446 38437 38447 38473
+ 11071 128
+ 11164 6266
= 38476 11745
refl 38475
law 38478
subst 38477 128 3397 37615 38479
+ 1 6266
= 38439 38481
refl 38438
law 38483
subst 38482 562 11071 38276 38484
subst 38441 38475 38442 38480 38485
subst 38441 38442 38437 38474 38486
subst 38440 38438 38437 38487 38484
+ 27978 13
+ 142 599
+ 38490 6154
= 38491 1
+ 127 11651
+ 142 11730
= 38494 1
+ 127 11071
+ 1 38496
+ 142 11164
+ 5 38498
= 38499 8
+ 142 25
= 38501 38094
spec 12939 5 12940
spec 38502 282 38503
refl 38497
law 38505
subst 38500 38496 38436 38504 38506
spec 13679 11071 33227
subst 38495 38497 38437 38507 38508
+ 282 13
+ 127 38510
+ 599 6154
+ 142 38512
= 38513 143
= 38512 1
+ 1 562
+ 5 13766
= 38517 8
refl 38516
law 38519
subst 38518 562 11071 38276 38520
spec 12985 5 38466
subst 38515 38516 11651 38521 38522
refl 38511
law 38524
subst 38514 38510 11651 38523 38525
+ 38490 1
+ 142 1584
= 38527 38528
spec 12957 282 12958
spec 38529 13 38530
subst 38492 38511 38493 38526 38531
subst 38492 38493 38437 38509 38532
+ 27978 8
+ 38490 18
= 38535 38527
refl 38534
law 38537
subst 38536 8 13 11722 38538
+ 1 18
= 38431 38540
refl 38428
law 38542
subst 38541 8373 27978 38457 38543
subst 38435 38534 38489 38539 38544
subst 38435 38489 38437 38533 38545
subst 38435 38437 38438 38488 38546
subst 38434 128 17 38171 38547
subst 38432 562 142 38161 38548
mp 38429 38430 38549
intro 38550
mp 38427 4433 38551
intro 38552
gen 38553
mp 131 4433 38554
intro 38555
dne 38556
mp 38422 4433 38557
intro 38558
gen 38559
mp 146 4433 38560
intro 38561
dne 38562
intro 38563
intro 38564
gen 38565
gen 38566
gen 38567
gen 38568
mp 160 38417 38569
intro 38570
= 13677 17
spec 21353 8 4433
+ 282 18
= 38574 1
= 38574 13
= 1 30441
subst 38577 6266 127 4433 30559
subst 1897 127 6266 38578 11648
+ 1 14247
+ 30441 5
= 1 38581
= 38581 1
+ 14299 5
= 38584 1
+ 5 3791
spec 32 142 11769
+ 17 562
= 38588 25
spec 12946 1 12947
refl 13678
law 38591
subst 38589 143 3791 38590 38592
+ 14299 1
+ 17 1425
= 38594 38595
spec 11749 142 11750
spec 38596 1 38597
subst 38585 13678 38586 38593 38598
subst 38585 38586 38580 38587 38599
= 38581 13
spec 12946 5 12947
refl 13728
law 38603
subst 38601 6266 14247 38602 38604
subst 38583 38115 38580 38600 38605
subst 38582 13728 38580 38606 38604
+ 142 13
+ 282 6154
= 38609 1
+ 5 30441
= 38611 8
refl 38481
law 38613
subst 38612 6266 14247 38602 38614
spec 12986 1 12987
spec 12938 5 38616
subst 38610 38481 38580 38615 38617
= 38574 1425
refl 13677
law 38620
subst 38619 8 13 11722 38621
subst 38575 38608 38580 38618 38622
subst 38575 38580 13728 38607 38623
subst 38576 6266 127 38579 38624
subst 38575 128 17 38171 38625
mp 38572 38573 38626
intro 38627
mp 21355 4433 38628
intro 38629
gen 38630
mp 131 4433 38631
intro 38632
dne 38633
mp 1410 4433 38634
intro 38635
gen 38636
mp 131 4433 38637
intro 38638
dne 38639
intro 38640
intro 38641
gen 38642
gen 38643
gen 38644
mp 141 38571 38645
intro 38646
= 6372 1
spec 121 0 4433
= 6374 1
subst 38650 5 1 4433 6378
mp 38648 38649 38651
intro 38652
intro 38653
gen 38654
gen 38655
mp 126 38647 38656
intro 38657
= 3469 208
spec 115 51 4433
= 1 6
subst 38661 208 319 23974 37918
subst 23955 319 208 38662 23953
mp 38659 38660 38663
intro 38664
gen 38665
mp 118 38658 38666
intro 38667
spec 110 1 4433
mp 3 38669 21089
intro 38670
gen 38671
mp 113 38668 38672
intro 38673
= 10918 1
spec 105 0 4433
mp 38675 38676 10927
intro 38677
gen 38678
mp 108 38674 38679
intro 38680
* 1 0
= 38682 0
spec 100 0 4433
mul0 1
law 38685
mp 38683 38684 38686
intro 38687
gen 38688
mp 103 38681 38689
intro 38690
spec 95 1 4433
mp 56 38692 14209
intro 38693
gen 38694
mp 98 38691 38695
intro 38696
spec 90 51 4433
mp 53 38698 32920
intro 38699
gen 38700
mp 93 38697 38701
intro 38702
* 69 208
* 17 236
= 38704 38705
imp 84 38706
all 38707
* 59 0
* 5 38682
= 38709 38710
ind 84
* 69 0
= 38713 1
= 10969 70
= 1 21604
refl 38682
law 38717
subst 38716 38682 0 38686 38718
refl 21604
law 38720
subst 38715 0 38682 38719 38721
= 1 10969
mul0 5
law 38724
subst 38723 21604 0 38725 38721
subst 5182 21604 38710 38722 38726
mul0 59
law 38728
subst 38714 0 38710 38727 38729
mp 38711 38712 38730
* 436 6
= 38732 1
+ 82 69
* 436 5
+ 38735 436
= 38736 1
+ 83 69
+ 35790 436
= 38739 1
+ 59 5
* 17 38741
+ 69 17
* 127 38743
= 38744 341
= 1 4211
mulS 5 1
law 38747
refl 236
law 38749
subst 38746 236 38741 38748 38750
refl 38742
law 38752
subst 38745 38741 236 38751 38753
= 1 38744
* 127 2112
+ 35790 341
= 38756 38757
spec 8315 59 8316
spec 38758 5 38759
subst 38755 38742 38738 38760 38753
subst 38740 38742 38705 38754 38761
= 38736 8302
refl 38734
law 38764
subst 38763 82 83 4433 38765
subst 38737 38738 38705 38762 38766
mulS 69 1
law 38768
subst 38733 38734 38705 38767 38769
intro 38770
gen 38771
mp 38708 38731 38772
gen 38773
gen 38774
mp 87 38703 38775
intro 38776
* 2654 5
= 38778 1
* 1 18
* 5 2654
= 38781 1
+ 1460 64
+ 15261 8181
= 38784 1
+ 70 64
+ 163 8181
= 38787 4221
spec 66 1 4433
spec 65 5 38789
refl 38786
law 38791
subst 38788 64 59 38790 38792
= 38784 8182
spec 65 17 38789
refl 38783
law 38796
subst 38794 1460 70 38795 38797
subst 38785 38786 77 38793 38798
* 5 128
+ 15261 59
= 38800 38801
spec 73 17 32912
spec 38802 5 38803
subst 38782 38783 77 38799 38804
* 2654 1
* 1 2654
= 38806 38807
spec 66 18 4433
spec 38808 1 38809
subst 38779 38780 77 38805 38810
gen 38811
gen 38812
gen 38813
mp 81 38777 38814
intro 38815
* 17 37716
+ 69 235
= 38817 38818
imp 72 38819
all 38820
* 5 10918
+ 59 21604
= 38822 38823
ind 72
* 17 6372
= 38826 1
= 69 1
+ 59 0
+ 69 0
= 38830 2112
refl 38829
law 38832
subst 38831 0 21604 38726 38833
= 1 38830
add0 59
law 38836
subst 38835 38829 59 38837 38833
subst 38828 38829 38823 38834 38838
= 38826 70
refl 38822
law 38841
subst 38840 10918 1 10927 38842
subst 38827 59 38823 38839 38843
mp 38824 38825 38844
* 127 37731
= 38846 1
* 17 9
* 127 37729
= 38849 1
+ 68 17
* 127 18
+ 38852 127
= 38853 1
+ 71 17
+ 436 163
+ 38856 127
= 38857 1
+ 70 17
+ 69 38859
+ 163 127
+ 436 38861
= 38862 2305
mulS 17 1
law 38864
subst 37438 235 38859 38865 37440
refl 38860
law 38867
subst 38863 38859 235 38866 38868
+ 38856 1
+ 436 4221
= 38870 38871
+ 16841 1
+ 2336 8
= 38873 38874
all 38875
spec 23 69 4433
spec 38876 70 38877
spec 38872 17 38878
subst 38858 38860 38818 38869 38879
= 38853 3397
refl 38851
law 38882
subst 38881 68 71 4433 38883
subst 38854 38855 38818 38880 38884
mulS 17 8
law 38886
subst 38850 38851 38818 38885 38887
= 38846 341
refl 38817
law 38890
subst 38889 37716 9 37734 38891
subst 38847 38848 38818 38888 38892
intro 38893
gen 38894
mp 38821 38845 38895
gen 38896
gen 38897
mp 75 38816 38898
intro 38899
= 236 36642
imp 65 38901
all 38902
= 38682 48
ind 65
= 21604 1
subst 7075 48 0 7073 7077
subst 38906 0 48 38907 38686
mp 38904 38905 38908
= 4211 1
= 38743 1
+ 64 5
= 1 29316
spec 62 1 4433
spec 61 5 38914
refl 36642
law 38916
subst 38913 36642 38912 38915 38917
= 38743 42
refl 38741
law 38920
subst 38919 59 64 4433 38921
subst 38911 38912 36642 38918 38922
subst 38910 38741 36642 38923 38748
intro 38924
gen 38925
mp 38903 38909 38926
gen 38927
mp 67 38900 38928
intro 38929
* 6 208
+ 236 208
= 38931 38932
imp 61 38933
all 38934
+ 38682 0
= 36760 38936
ind 61
= 36764 1
+ 21604 0
= 1 38940
add0 38682
law 38942
refl 38936
law 38944
subst 38941 38936 38682 38943 38945
subst 5182 38682 38936 38946 38719
subst 38939 0 38936 38947 36768
mp 38937 38938 38948
* 183 6
= 38950 1
+ 924 183
= 38952 1
+ 60 6
+ 69 5
+ 38955 183
= 38956 1
+ 60 5
s 38958
+ 38955 17
s 38960
= 38961 1
+ 38741 1
s 38963
+ 38743 5
s 38965
= 38966 1
+ 38741 208
+ 38743 6
= 38969 37942
refl 38968
law 38971
subst 38970 38741 236 38751 38972
= 1 38969
addS 38741 1
law 38975
subst 38974 38968 38964 38976 38972
subst 38967 38968 38932 38973 38977
= 38961 208
+ 38955 1
+ 2112 5
= 38980 38981
+ 532 1
+ 2305 5
= 38983 38984
all 38985
spec 29 59 4433
spec 38986 1 38987
spec 38982 5 38988
refl 38959
law 38990
subst 38979 38958 38963 38989 38991
subst 38962 38964 38932 38978 38992
addS 60 5
law 38994
subst 38957 38959 38932 38993 38995
= 38952 10863
subst 38997 58 60 4433 36886
subst 38953 38954 38932 38996 38998
mulS 6 1
law 39000
subst 38951 36884 38932 38999 39001
intro 39002
gen 39003
mp 38935 38949 39004
gen 39005
mp 63 38930 39006
intro 39007
* 51 208
= 39009 208
imp 56 39010
all 39011
* 51 0
= 39013 0
ind 56
mul0 51
law 39016
mp 39014 39015 39017
* 51 6
= 39019 1
+ 55 51
+ 248 51
= 39022 1
+ 55 0
s 39024
+ 248 0
s 39026
= 39027 1
subst 23967 55 1 4433 23969
= 39027 208
add0 55
law 39031
refl 39025
law 39033
subst 39030 39024 55 39032 39034
subst 39028 23942 208 39029 39035
addS 55 0
law 39037
subst 39023 39025 208 39036 39038
mulS 51 1
law 39040
subst 39020 39021 208 39039 39041
intro 39042
gen 39043
mp 39012 39018 39044
mp 57 39008 39045
intro 39046
= 32860 1
+ 38682 1
+ 21604 5
= 39050 1
= 39050 13
refl 39049
law 39053
subst 39052 38682 0 38686 39054
subst 39051 2 1 21089 39055
mulS 1 0
law 39057
subst 39048 39049 1 39056 39058
gen 39059
mp 54 39047 39060
intro 39061
* 0 208
= 39063 0
imp 49 39064
all 39065
* 0 0
= 39067 0
ind 49
mul0 0
law 39070
mp 39068 39069 39071
* 0 6
= 39073 1
+ 48 0
+ 7074 0
= 39076 1
add0 48
law 39078
subst 39077 48 0 4433 39079
mulS 0 1
law 39081
subst 39074 39075 0 39080 39082
intro 39083
gen 39084
mp 39066 39072 39085
mp 50 39062 39086
intro 39087
= 128 25
imp 39089 15906
= 143 8
imp 39091 17095
all 39092
spec 40 17 4433
spec 39093 5 39094
spec 39090 1 39095
= 150 1
= 7126 1
spec 14 5 23952
subst 39098 13 8 39099 4433
subst 39097 42 8 39100 22509
mp 36 39096 39101
intro 39102
gen 39103
gen 39104
gen 39105
mp 47 39088 39106
intro 39107
+ 17 208
= 39109 37716
imp 39110 37
imp 38 39111
all 39112
= 6372 10918
imp 39114 119
ind 38
subst 38650 10918 1 10927 4433
subst 2351 6372 1 39117 37957
intro 39118
mp 39115 39116 39119
= 37989 9
inj 25 8
law 39122
+ 127 6
= 39124 1
subst 39125 37716 9 37734 4433
= 1 39124
addS 17 1
law 39128
refl 39109
law 39130
subst 39127 39109 37989 39129 39131
subst 37991 39109 9 39126 39132
mp 39121 39123 39133
mp 36 4433 39134
intro 39135
intro 39136
gen 39137
mp 39113 39120 39138
gen 39139
gen 39140
mp 41 39108 39141
intro 39142
+ 127 18
= 39144 1
+ 2654 5
= 39146 1
+ 23016 1
= 39148 33476
spec 11749 17 11750
spec 39149 1 39150
= 39146 13
spec 8290 5 8291
refl 19
law 39154
subst 39152 18 6154 39153 39155
subst 39147 11686 31 39151 39156
= 1 39146
+ 2654 1
= 39159 33475
spec 13730 5 13731
spec 39160 1 39161
subst 39158 19 20 39162 39155
subst 39145 19 31 39157 39163
gen 39164
gen 39165
gen 39166
mp 35 39143 39167
intro 39168
+ 17 13
+ 150 17
= 1 39171
spec 13730 1 13731
spec 11748 5 39173
refl 26
law 39175
subst 39172 26 39170 39174 39176
= 39144 128
refl 20
law 39179
subst 39178 8 13 11722 39180
subst 39145 39170 26 39177 39181
subst 39147 20 26 39182 39162
gen 39183
gen 39184
gen 39185
mp 30 39169 39186
intro 39187
+ 18 208
+ 17 37716
= 39189 39190
imp 21 39191
all 39192
+ 8 0
+ 5 10918
= 39194 39195
ind 21
+ 18 0
= 39198 1
= 18 25
subst 39200 1 10918 10930 17981
add0 8
law 39202
subst 39199 8 39195 39201 39203
mp 39196 39197 39204
+ 2654 6
= 39206 1
s 19
s 39146
= 39209 1
s 20
s 39144
= 39212 1
+ 17 9
+ 127 37729
= 39215 128
refl 39214
law 39217
subst 39216 9 37716 37737 39218
= 1 39215
addS 17 8
law 39221
subst 39220 39214 39211 39222 39218
subst 39213 39214 39190 39219 39223
= 39209 208
refl 39208
law 39226
subst 39225 19 20 4433 39227
subst 39210 39211 39190 39224 39228
addS 18 1
law 39230
subst 39207 39208 39190 39229 39231
intro 39232
gen 39233
mp 39193 39205 39234
gen 39235
gen 39236
mp 24 39188 39237
intro 39238
= 37716 35162
imp 14 39240
all 39241
= 10918 2
ind 14
= 1 22960
refl 2
law 39246
subst 39245 2 1 21089 39247
subst 38648 1 2 39248 10927
mp 39243 39244 39249
s 13
= 1 35165
spec 11 1 4433
spec 10 5 39253
subst 39252 35162 39251 39254 35194
= 37729 208
refl 9
law 39257
subst 39256 8 13 4433 39258
subst 37730 39251 35162 39255 39259
subst 37953 9 35162 39260 37734
intro 39261
gen 39262
mp 39242 39250 39263
gen 39264
mp 16 39239 39265
intro 39266
+ 6 208
s 37716
= 39268 39269
imp 10 39270
all 39271
+ 208 0
= 39273 23956
ind 10
+ 6 0
= 39276 1
subst 37899 1 10918 10930 37918
add0 208
law 39279
subst 39277 208 23956 39278 39280
mp 39274 39275 39281
+ 183 6
= 39283 1
s 7
s 35168
= 39286 1
s 9
s 37729
= 39289 208
refl 39288
law 39291
subst 39290 9 37716 37737 39292
= 39286 208
refl 39285
law 39295
subst 39294 7 9 4433 39296
subst 39287 39288 39269 39293 39297
addS 6 1
law 39299
subst 39284 39285 39269 39298 39300
intro 39301
gen 39302
mp 39272 39282 39303
gen 39304
mp 12 39267 39305
intro 39306
+ 0 208
= 39308 208
imp 3 39309
all 39310
+ 0 0
= 39312 0
ind 3
mp 39313 39314 17977
+ 0 6
= 39316 1
s 2
s 22960
= 39319 208
refl 39318
law 39321
subst 39320 2 1 4433 39322
addS 0 1
law 39324
subst 39317 39318 208 39323 39325
intro 39326
gen 39327
mp 39311 39315 39328
mp 4 39307 39329"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n0 * n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 * n1)) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n4) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n5 + n1))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 * (n1 + (Nat.succ 0)))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ (n0 * (n1 + (Nat.succ 0)))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * (n1 + (Nat.succ 0)))) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 * n1)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (n0 * n1)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * n1)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n4) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n1 + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((((n1 + (Nat.succ 0)) = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = ((n5 + n6) + (Nat.succ 0)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((Nat.succ 0) + n4) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n3 + n6) = n5) → False)) → False)))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 * n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n0 * n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 * n1)) * n7))) + n2)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n4))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n4 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (n3 = (n5 + n1))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 * (n1 + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ (n0 * (n1 + (Nat.succ 0)))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * (n1 + (Nat.succ 0)))) * n8))) + n2)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 * n1))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (n0 * n1)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * n1)) * n8))) + n4)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n4))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n4 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n1 + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((((n1 + (Nat.succ 0)) = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n3 = ((n5 + n6) + (Nat.succ 0)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (((Nat.succ 0) + n4) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n1))))) → (∃ n6 : Nat, ((n3 + n6) = n5))))))))))))))))) :=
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
