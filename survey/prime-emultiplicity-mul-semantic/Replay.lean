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
= 1 0
= 3 0
imp 108 109
imp 108 9
+ 39 3
= 112 1
imp 113 9
all 114
imp 115 9
= 5 0
imp 116 117
imp 108 117
= 24 49
imp 120 9
all 121
imp 122 9
v n9
* 5 124
s 125
+ 126 3
= 127 55
imp 128 9
all 129
imp 130 9
+ 60 125
= 39 132
imp 133 9
all 134
imp 135 9
imp 136 9
imp 131 137
imp 138 9
imp 48 139
imp 123 140
all 141
all 142
v n5
s 144
* 145 5
s 146
= 74 147
imp 148 9
all 149
imp 150 9
* 3 147
+ 152 32
= 13 153
imp 154 9
all 155
imp 156 9
imp 157 9
imp 151 158
imp 159 9
imp 160 9
imp 143 161
imp 162 9
imp 163 9
imp 22 164
imp 165 9
imp 166 9
all 167
imp 168 9
imp 169 9
all 170
imp 171 9
* 3 5
= 173 1
imp 174 9
imp 172 175
imp 176 9
imp 177 9
all 178
imp 179 9
= 4 39
imp 181 9
all 182
imp 183 9
* 39 3
= 185 5
imp 186 9
all 187
imp 188 9
imp 189 9
imp 111 190
imp 184 191
imp 192 9
imp 180 193
imp 194 9
imp 195 9
imp 119 196
imp 197 9
imp 198 9
imp 118 199
imp 200 9
imp 201 9
all 202
imp 203 9
s 3
= 5 205
imp 206 9
imp 204 207
imp 208 9
imp 209 9
all 210
imp 211 9
imp 111 212
imp 213 9
imp 110 214
imp 215 9
= 3 1
imp 216 217
all 218
all 219
= 4 13
imp 221 9
all 222
imp 223 9
* 5 3
= 225 32
imp 226 9
all 227
imp 228 9
imp 217 9
= 3 13
imp 230 231
imp 229 232
all 233
imp 234 9
imp 224 235
imp 236 9
imp 117 109
imp 117 9
= 32 0
imp 240 117
= 173 39
imp 242 9
imp 172 243
imp 244 9
imp 245 9
all 246
imp 247 9
imp 240 9
imp 249 190
imp 184 250
imp 251 9
imp 248 252
imp 253 9
imp 254 9
imp 241 255
imp 256 9
imp 257 9
imp 118 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 207
imp 264 9
imp 265 9
all 266
imp 267 9
imp 239 268
imp 269 9
imp 238 270
imp 271 9
= 3 2
imp 272 273
imp 237 274
all 275
all 276
= 225 144
imp 278 9
all 279
imp 280 9
= 3 39
imp 230 282
imp 281 283
all 284
imp 285 9
imp 184 286
imp 287 9
v n8
* 5 289
s 290
+ 291 3
= 292 55
imp 293 9
all 294
imp 295 9
+ 60 290
= 39 297
imp 298 9
all 299
imp 300 9
imp 301 9
imp 296 302
imp 303 9
imp 48 304
imp 123 305
all 306
all 307
+ 75 3
= 309 147
imp 310 9
all 311
imp 312 9
+ 152 39
= 13 314
imp 315 9
all 316
imp 317 9
imp 318 9
imp 313 319
imp 320 9
imp 321 9
imp 308 322
imp 323 9
imp 324 9
imp 22 325
imp 326 9
imp 327 9
all 328
imp 329 9
imp 330 9
all 331
imp 332 9
+ 25 3
= 334 1
imp 335 9
all 336
imp 337 9
imp 338 117
v n11
* 5 340
s 341
+ 342 3
= 343 55
imp 344 9
all 345
imp 346 9
+ 60 341
= 39 348
imp 349 9
all 350
imp 351 9
imp 352 9
imp 347 353
imp 354 9
imp 48 355
imp 123 356
all 357
all 358
imp 359 161
imp 360 9
imp 361 9
imp 22 362
imp 363 9
imp 364 9
all 365
imp 366 9
imp 367 9
all 368
imp 369 9
imp 370 243
imp 371 9
imp 372 9
all 373
imp 374 9
= 4 25
imp 376 9
all 377
imp 378 9
* 25 3
= 380 5
imp 381 9
all 382
imp 383 9
imp 384 9
imp 249 385
imp 379 386
imp 387 9
imp 375 388
imp 389 9
imp 390 9
imp 241 391
imp 392 9
imp 393 9
imp 339 394
imp 395 9
imp 396 9
all 397
imp 398 9
imp 399 207
imp 400 9
imp 401 9
all 402
imp 403 9
imp 239 404
imp 405 9
imp 238 406
imp 407 9
= 3 23
imp 408 409
imp 333 410
imp 288 411
all 412
all 413
all 414
all 415
= 225 49
imp 417 9
all 418
imp 419 9
= 3 25
imp 230 421
imp 420 422
all 423
imp 424 9
imp 379 425
imp 426 9
= 39 0
= 13 0
imp 428 429
imp 428 9
+ 289 3
= 432 1
imp 433 9
all 434
imp 435 9
imp 436 117
= 25 0
imp 438 117
v n13
* 5 440
s 441
+ 442 3
= 443 55
imp 444 9
all 445
imp 446 9
+ 60 441
= 39 448
imp 449 9
all 450
imp 451 9
imp 452 9
imp 447 453
imp 454 9
imp 48 455
imp 123 456
all 457
all 458
imp 459 161
imp 460 9
imp 461 9
imp 22 462
imp 463 9
imp 464 9
all 465
imp 466 9
imp 467 9
all 468
imp 469 9
= 173 49
imp 471 9
imp 470 472
imp 473 9
imp 474 9
all 475
imp 476 9
= 4 289
imp 478 9
all 479
imp 480 9
imp 438 9
* 289 3
= 483 5
imp 484 9
all 485
imp 486 9
imp 487 9
imp 482 488
imp 481 489
imp 490 9
imp 477 491
imp 492 9
imp 493 9
imp 439 494
imp 495 9
imp 496 9
imp 437 497
imp 498 9
imp 499 9
all 500
imp 501 9
= 32 205
imp 503 9
imp 502 504
imp 505 9
imp 506 9
all 507
imp 508 9
imp 431 509
imp 510 9
imp 430 511
imp 512 9
= 144 0
imp 514 117
= 173 25
imp 516 9
imp 470 517
imp 518 9
imp 519 9
all 520
imp 521 9
imp 514 9
imp 523 488
imp 481 524
imp 525 9
imp 522 526
imp 527 9
imp 528 9
imp 515 529
imp 530 9
imp 531 9
imp 437 532
imp 533 9
imp 534 9
all 535
imp 536 9
= 13 205
imp 538 9
imp 537 539
imp 540 9
imp 541 9
all 542
imp 543 9
imp 249 544
imp 545 9
imp 241 546
imp 547 9
* 39 32
= 549 0
imp 550 109
imp 550 9
* 25 144
= 553 0
imp 554 117
* 49 25
= 173 556
imp 557 9
imp 470 558
imp 559 9
imp 560 9
all 561
imp 562 9
imp 554 9
imp 564 488
imp 481 565
imp 566 9
imp 563 567
imp 568 9
imp 569 9
imp 555 570
imp 571 9
imp 572 9
imp 437 573
imp 574 9
imp 575 9
all 576
imp 577 9
imp 578 207
imp 579 9
imp 580 9
all 581
imp 582 9
imp 552 583
imp 584 9
imp 551 585
imp 586 9
imp 429 109
imp 429 9
+ 13 5
= 205 590
imp 239 591
imp 589 592
imp 593 9
imp 238 594
imp 595 9
imp 596 9
imp 588 597
imp 598 9
imp 587 599
imp 548 600
imp 513 601
imp 427 602
all 603
all 604
all 605
all 606
all 607
all 608
imp 609 9
imp 416 610
imp 611 9
imp 612 9
imp 277 613
imp 614 9
imp 615 9
imp 220 616
imp 617 9
imp 618 9
imp 107 619
imp 620 9"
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
imp 1224 584
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 247 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 599 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 288
imp 1515 89
all 1516
imp 1517 89
+ 293 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 281 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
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
= 1058 282
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 247 599
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 599 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 262 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 282
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 207 123
imp 927 1628
all 1629
all 1630
= 48 5
imp 1632 89
all 1633
imp 1634 89
imp 1635 206
all 1636
imp 371 119
imp 927 1638
all 1639
all 1640
= 59 51
imp 1642 89
all 1643
imp 1644 89
imp 1645 980
all 1646
= 25 51
imp 1648 89
all 1649
imp 1650 89
imp 1651 1624
all 1652
all 1653
= 51 0
imp 1655 1415
= 64 51
imp 1657 89
imp 1057 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1655 89
imp 1664 1482
imp 1480 1665
imp 1666 89
imp 1663 1667
imp 1668 89
imp 1669 89
imp 1656 1670
imp 1671 89
imp 1672 89
imp 1467 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 206
all 1679
all 1680
imp 1655 206
imp 1224 1658
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1664 1433
imp 1427 1688
imp 1689 89
imp 1687 1690
imp 1691 89
imp 1692 89
imp 1656 1693
imp 1694 89
imp 1695 89
imp 1416 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 210
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1664 1706
imp 1707 89
imp 1682 1708
imp 1709 89
imp 1710 980
all 1711
all 1712
imp 1609 89
all 1714
imp 1715 89
= 1 17
imp 1716 1717
all 1718
imp 1444 1719
all 1720
all 1721
all 1722
all 1723
imp 875 332
all 1725
all 1726
imp 332 1727
all 1728
imp 206 1415
= 52 5
imp 1731 89
imp 1057 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
= 341 51
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 207 1742
imp 1480 1743
imp 1744 89
imp 1737 1745
imp 1746 89
imp 1747 89
imp 1730 1748
imp 1749 89
imp 1750 89
imp 1467 1751
imp 1752 89
imp 875 1753
imp 1480 1754
all 1755
all 1756
all 1757
= 247 17
imp 1759 89
all 1760
imp 1761 89
imp 1348 1415
imp 1279 1418
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1234 1288
imp 1248 1769
imp 1770 89
imp 1768 1771
imp 1772 89
imp 1773 89
imp 1417 1774
imp 1775 89
imp 1776 89
imp 1763 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 1717
imp 1093 1783
all 1784
all 1785
imp 1762 1786
all 1787
all 1788
= 184 51
imp 1790 89
all 1791
imp 1792 89
imp 1793 302
all 1794
all 1795
* 246 5
s 1797
= 752 1798
imp 1799 89
all 1800
imp 1801 89
* 1 1798
+ 1803 127
= 17 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1802 1809
imp 1810 89
imp 1811 89
imp 1796 1812
imp 1813 89
imp 1814 89
imp 262 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
all 1823
= 247 5
imp 1825 89
all 1826
imp 1827 89
imp 1057 1418
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1234 1482
imp 1480 1834
imp 1835 89
imp 1833 1836
imp 1837 89
imp 1838 89
imp 1417 1839
imp 1840 89
imp 1841 89
imp 1467 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 980
all 1848
imp 1828 1849
all 1850
imp 980 89
imp 1852 1717
imp 503 1853
all 1854
imp 1855 89
imp 1762 1856
imp 1857 89
imp 1415 206
imp 1415 89
imp 1350 1415
= 64 142
imp 1862 89
imp 1224 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1387 1433
imp 1427 1869
imp 1870 89
imp 1868 1871
imp 1872 89
imp 1873 89
imp 1861 1874
imp 1875 89
imp 1876 89
imp 1416 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 210
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1860 1887
imp 1888 89
imp 1859 1889
imp 1890 89
= 1 246
imp 1891 1892
imp 1858 1893
all 1894
all 1895
= 1 142
imp 1852 1897
imp 455 1898
all 1899
imp 1900 89
imp 1427 1901
imp 1902 89
imp 1586 1863
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1387 1598
imp 1552 1909
imp 1910 89
imp 1908 1911
imp 1912 89
imp 1913 89
imp 1861 1914
imp 1915 89
imp 1916 89
imp 1571 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 210
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1860 1927
imp 1928 89
imp 1859 1929
imp 1930 89
= 1 183
imp 1931 1932
imp 1093 1933
imp 1903 1934
all 1935
all 1936
all 1937
all 1938
imp 231 89
all 1940
imp 1941 89
imp 1942 206
all 1943
imp 371 371
imp 102 1945
all 1946
imp 1947 89
imp 92 1948
imp 1949 89
imp 1950 89
imp 102 1951
imp 1952 89
all 1953
+ 69 1
= 1955 127
imp 1956 89
imp 510 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 332 1965
all 1966
all 1967
= 1 127
imp 1233 1969
+ 341 5
= 1971 142
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 510 1976
imp 1977 89
imp 580 1978
imp 1979 89
imp 1970 1980
imp 1981 89
imp 1959 1982
all 1983
all 1984
all 1985
all 1986
imp 1415 1717
+ 70 5
= 1989 127
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 466 1994
imp 1995 89
imp 328 1996
imp 1997 89
imp 1988 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
all 2003
all 2004
imp 503 371
imp 584 2006
all 2007
imp 2008 89
imp 371 2009
imp 2010 89
imp 2011 89
imp 503 2012
imp 2013 89
imp 584 371
imp 503 2015
all 2016
imp 2017 89
imp 503 2018
imp 2019 89
imp 2020 89
imp 371 2021
imp 2022 89
imp 2014 2023
all 2024
all 2025
all 2026
= 341 18
imp 2028 89
all 2029
imp 2030 89
imp 2031 931
imp 345 2032
all 2033
all 2034
all 2035
imp 2031 345
imp 931 2037
all 2038
all 2039
all 2040
+ 17 163
+ 0 341
= 2042 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 927
all 2051
all 2052
* 282 5
+ 142 2054
+ 127 1283
= 2055 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
+ 127 2054
+ 17 1283
= 2064 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
= 2055 2065
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2072 2079
imp 2063 2080
all 2081
all 2082
all 2083
all 2084
* 142 5
+ 127 2086
+ 17 1428
= 2087 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
+ 17 2086
+ 127 1428
= 2096 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2095 2104
all 2105
all 2106
all 2107
= 1428 127
imp 2109 89
all 2110
imp 2111 89
imp 2095 2072
imp 2112 2113
all 2114
all 2115
all 2116
all 2117
imp 927 2050
all 2119
all 2120
imp 455 371
imp 584 2122
all 2123
imp 2124 89
imp 584 2125
imp 2126 89
imp 2127 89
imp 503 2128
imp 2129 89
imp 503 2122
all 2131
imp 2132 89
imp 584 2133
imp 2134 89
imp 2135 89
imp 371 2136
imp 2137 89
imp 2130 2138
imp 2063 2139
all 2140
all 2141
all 2142
all 2143
= 7 142
imp 2145 89
all 2146
imp 2147 89
+ 436 1
= 2149 142
imp 2150 89
imp 2148 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 580 2156
imp 2157 89
imp 1417 2158
imp 2159 89
imp 1959 2160
all 2161
all 2162
all 2163
all 2164
imp 328 1962
imp 2166 89
imp 1859 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
all 2172
all 2173
= 752 282
imp 2175 89
all 2176
imp 2177 89
* 142 127
+ 2179 17
= 2180 282
imp 2181 89
imp 2178 2182
imp 2183 89
= 7 282
imp 2185 89
all 2186
imp 2187 89
+ 2086 1
= 2189 282
imp 2190 89
imp 2188 2191
imp 2192 89
= 17 1
imp 2194 89
imp 1610 2195
imp 2196 89
imp 2193 2197
imp 2184 2198
all 2199
all 2200
all 2201
all 2202
all 2203
all 2204
imp 1982 1959
imp 2160 2206
imp 580 2207
all 2208
all 2209
all 2210
all 2211
imp 1982 1956
imp 2160 2213
all 2214
all 2215
all 2216
all 2217
+ 142 341
= 2042 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2000 2226
all 2227
all 2228
all 2229
= 5 17
imp 1350 2231
= 184 142
imp 2233 89
all 2234
imp 2235 89
+ 1428 17
= 2237 127
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
imp 447 2244
imp 2245 89
imp 2232 2246
imp 2247 89
imp 455 2015
all 2249
imp 2250 89
imp 503 2251
imp 2252 89
imp 2253 89
imp 584 2254
imp 2255 89
imp 2138 2256
imp 2248 2257
all 2258
all 2259
all 2260
all 2261
imp 2014 89
all 2263
imp 2264 89
imp 462 2265
all 2266
all 2267
all 2268
all 2265
all 2270
imp 927 1239
all 2272
all 2273
all 2274
= 341 282
imp 2276 89
all 2277
imp 2278 89
= 341 142
imp 2280 89
all 2281
imp 2282 89
= 59 599
imp 2284 89
all 2285
imp 2286 89
imp 455 584
imp 2287 2288
all 2289
imp 2290 89
imp 2283 2291
imp 2292 89
imp 2293 89
imp 2279 2294
imp 2295 89
* 17 282
= 59 2297
imp 2298 89
all 2299
imp 2300 89
* 17 142
= 59 2302
imp 2303 89
all 2304
imp 2305 89
* 17 127
= 59 2307
imp 2308 89
all 2309
imp 2310 89
imp 2306 2311
imp 2301 2312
imp 2296 2313
all 2314
all 2315
all 2316
all 2317
all 2318
imp 119 927
all 2320
all 2321
imp 371 980
imp 503 2323
all 2324
= 55 17
imp 2326 89
all 2327
imp 2328 89
imp 371 1645
imp 503 2330
all 2331
imp 2332 89
imp 97 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
imp 2325 2338
all 2339
all 2340
imp 503 980
imp 371 2342
all 2343
= 59 436
imp 2345 89
all 2346
imp 2347 89
imp 2348 503
imp 503 2348
imp 2350 89
imp 2349 2351
imp 2352 89
imp 2344 2353
all 2354
all 2355
all 2356
imp 584 980
imp 371 2358
all 2359
imp 2348 371
imp 371 2348
imp 2362 89
imp 2361 2363
imp 2364 89
imp 2360 2365
all 2366
all 2367
all 2368
imp 1852 1969
imp 584 2370
all 2371
imp 2372 89
imp 1480 2373
imp 2374 89
imp 345 89
imp 349 89
imp 1482 2377
imp 2376 2378
imp 2375 2379
all 2380
all 2381
all 2382
= 247 606
imp 2384 89
all 2385
imp 2386 89
= 59 777
imp 2388 89
all 2389
imp 2390 89
= 1 606
imp 1852 2392
imp 2391 2393
all 2394
imp 2395 89
imp 2387 2396
imp 2397 89
= 282 0
imp 2399 89
+ 606 1
= 2401 51
imp 2402 89
all 2403
imp 2404 89
imp 2405 1350
imp 2399 1350
v n12
* 5 2408
s 2409
+ 2410 1
= 2411 288
imp 2412 89
all 2413
imp 2414 89
+ 293 2409
= 142 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 281 2423
imp 1292 2424
all 2425
all 2426
imp 2427 1312
imp 2428 89
imp 2429 89
imp 262 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
= 1379 599
imp 2439 89
imp 2438 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
* 606 1
= 2446 17
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2400 2451
imp 2387 2452
imp 2453 89
imp 2445 2454
imp 2455 89
imp 2456 89
imp 2407 2457
imp 2458 89
imp 2459 89
imp 2406 2460
imp 2461 89
imp 2405 1233
imp 1509 1233
imp 1180 2424
all 2465
all 2466
imp 2467 1367
imp 2468 89
imp 2469 89
imp 262 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 1588
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 2446 5
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 1553 2488
imp 2387 2489
imp 2490 89
imp 2483 2491
imp 2492 89
imp 2493 89
imp 2464 2494
imp 2495 89
imp 2496 89
imp 2463 2497
imp 2498 89
+ 127 17
= 2500 0
imp 2405 2501
* 282 142
= 2503 0
imp 2504 2501
+ 810 777
= 184 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 2424
all 2511
all 2512
+ 606 599
s 2514
* 2515 5
s 2516
= 752 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 127
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2513 2531
imp 2532 89
imp 2533 89
imp 262 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
* 1 69
* 599 282
= 2543 2544
imp 2545 89
imp 2542 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2504 89
= 2446 69
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2552 2557
imp 2387 2558
imp 2559 89
imp 2551 2560
imp 2561 89
imp 2562 89
imp 2505 2563
imp 2564 89
imp 2565 89
imp 2502 2566
imp 2567 89
imp 2499 2568
imp 2462 2569
imp 1553 2570
imp 2400 2571
imp 2398 2572
all 2573
all 2574
all 2575
all 2576
all 2577
all 2578
all 2579
imp 2504 1350
= 64 2544
imp 2582 89
imp 2438 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2552 2488
imp 2387 2589
imp 2590 89
imp 2588 2591
imp 2592 89
imp 2593 89
imp 2581 2594
imp 2595 89
imp 2596 89
imp 2406 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2399 1233
= 64 599
imp 2604 89
imp 2478 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2400 2488
imp 2387 2611
imp 2612 89
imp 2610 2613
imp 2614 89
imp 2615 89
imp 2603 2616
imp 2617 89
imp 2618 89
imp 2463 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2405 1415
imp 1011 2424
all 2626
all 2627
imp 2628 1046
imp 2629 89
imp 2630 89
imp 262 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 1588
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 2491
imp 2645 89
imp 2646 89
imp 1572 2647
imp 2648 89
imp 2649 89
imp 2625 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
= 17 8
imp 2655 2656
imp 2624 2657
imp 2602 2658
all 2659
all 2660
all 2661
imp 207 2662
imp 1860 2663
imp 2375 2664
all 2665
all 2666
all 2667
= 59 606
imp 2669 89
all 2670
imp 2671 89
= 1 599
imp 1852 2673
imp 2672 2674
all 2675
imp 2676 89
imp 1552 2677
imp 2678 89
+ 777 1
= 2680 51
imp 2681 89
all 2682
imp 2683 89
imp 2684 1415
= 599 0
imp 2686 1415
v n13
* 5 2688
s 2689
+ 2690 1
= 2691 288
imp 2692 89
all 2693
imp 2694 89
+ 293 2689
= 142 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 281 2703
imp 1011 2704
all 2705
all 2706
imp 2707 1046
imp 2708 89
imp 2709 89
imp 262 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
= 64 606
imp 2719 89
imp 2718 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
= 247 777
imp 2726 89
all 2727
imp 2728 89
imp 2686 89
* 777 1
= 2731 5
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2730 2736
imp 2729 2737
imp 2738 89
imp 2725 2739
imp 2740 89
imp 2741 89
imp 2687 2742
imp 2743 89
imp 2744 89
imp 2685 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
= 127 208
imp 2751 89
imp 2750 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 1553 2757
imp 2758 89
imp 2464 2759
imp 2760 89
imp 2399 1415
imp 2718 2605
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2400 2736
imp 2729 2768
imp 2769 89
imp 2767 2770
imp 2771 89
imp 2772 89
imp 2762 2773
imp 2774 89
imp 2775 89
imp 2685 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
= 17 208
imp 2782 89
imp 2781 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 1387 2788
imp 2789 89
imp 1861 2790
imp 2791 89
= 2179 0
imp 2793 206
imp 2793 89
= 2544 0
imp 2796 1415
* 606 599
= 64 2798
imp 2799 89
imp 2718 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2796 89
imp 2806 2736
imp 2729 2807
imp 2808 89
imp 2805 2809
imp 2810 89
imp 2811 89
imp 2797 2812
imp 2813 89
imp 2814 89
imp 2685 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 210
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2795 2825
imp 2826 89
imp 2794 2827
imp 2828 89
imp 1233 206
= 208 18
imp 1860 2831
imp 1234 2832
imp 2833 89
imp 1859 2834
imp 2835 89
imp 2836 89
imp 2830 2837
imp 2838 89
imp 2829 2839
imp 2792 2840
imp 2761 2841
imp 2679 2842
all 2843
all 2844
all 2845
all 2846
all 2847
all 2848
imp 2849 89
imp 1939 2850
imp 2851 89
imp 2852 89
imp 1896 2853
imp 2854 89
imp 2855 89
imp 1713 2856
imp 2857 89
hyp
mp 923 2859 2859
mp 1713 2859 2859
mp 1896 2859 2859
mp 1939 2859 2859
mp 2849 2863 2859
intro 2864
mp 2852 2862 2865
intro 2866
mp 2855 2861 2867
intro 2868
mp 2858 2860 2869
intro 2870
intro 2871
mp 2794 2859 2859
intro 2873
intro 2874
mp 2828 2859 2875
intro 2876
dne 2877
= 2503 1
* 0 127
spec 49 127 2859
* 1 142
= 2503 2882
refl 2179
law 2884
subst 2883 142 0 2859 2885
subst 2879 2880 0 2881 2886
mp 2793 2878 2887
intro 2888
mp 2758 2859 2859
intro 2890
intro 2891
mp 2760 2859 2892
intro 2893
dne 2894
mp 1553 2895 2859
= 208 0
= 0 208
= 0 1
imp 2899 89
imp 332 2900
spec 204 0 2859
spec 2901 208 2902
spec 323 1 2859
mp 323 2903 2904
= 1 6
refl 208
law 2907
subst 2906 208 0 2859 2908
mp 2898 2905 2909
intro 2910
= 6 1
refl 127
law 2913
subst 1897 127 208 2859 2914
subst 2912 127 0 2859 2915
mp 2897 2911 2916
intro 2917
intro 2918
mp 2751 2859 2859
intro 2920
intro 2921
mp 2753 2859 2922
intro 2923
dne 2924
mp 2751 2919 2925
intro 2926
mp 2750 2859 2859
intro 2928
intro 2929
mp 2753 2859 2930
intro 2931
dne 2932
mp 2750 2927 2933
intro 2934
mp 2754 2935 2859
mp 1387 2859 2936
intro 2937
gen 2938
mp 2756 2896 2939
intro 2940
dne 2941
mp 1233 2942 2859
intro 2943
dne 2944
mp 1509 2859 2945
intro 2946
mp 1509 2859 2859
intro 2948
mp 1553 2947 2949
intro 2950
dne 2951
mp 1509 2889 2952
intro 2953
mp 2830 2859 2954
* 142 0
mul0 142
law 2957
= 2503 1283
subst 2959 127 0 2859 2885
subst 2879 2956 0 2958 2960
mp 2793 2878 2961
intro 2962
mp 2789 2859 2859
intro 2964
intro 2965
mp 2791 2859 2966
intro 2967
dne 2968
mp 1387 2969 2859
refl 17
law 2971
subst 1969 17 208 2859 2972
subst 2912 17 0 2859 2973
mp 2897 2911 2974
intro 2975
intro 2976
mp 2782 2859 2859
intro 2978
intro 2979
mp 2784 2859 2980
intro 2981
dne 2982
mp 2782 2977 2983
intro 2984
mp 2781 2859 2859
intro 2986
intro 2987
mp 2784 2859 2988
intro 2989
dne 2990
mp 2781 2985 2991
intro 2992
mp 2785 2993 2859
mp 1234 2859 2994
intro 2995
gen 2996
mp 2787 2970 2997
intro 2998
dne 2999
mp 1415 3000 2859
intro 3001
dne 3002
mp 1350 2859 3003
intro 3004
mp 1350 2859 2859
intro 3006
mp 1387 3005 3007
intro 3008
dne 3009
mp 1350 2963 3010
intro 3011
mp 1859 2859 3012
mp 2464 2859 2859
intro 3014
intro 3015
mp 2760 2859 3016
intro 3017
dne 3018
mp 1509 3019 2859
mp 1233 2859 3020
intro 3021
mp 1553 2895 3022
= 6 2500
+ 810 1
= 3025 51
imp 3026 89
all 3027
imp 3028 89
imp 3029 1415
v n14
* 5 3031
s 3032
+ 3033 1
= 3034 288
imp 3035 89
all 3036
imp 3037 89
+ 293 3032
= 142 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3038 3044
imp 3045 89
imp 281 3046
imp 1011 3047
all 3048
all 3049
imp 3050 1046
imp 3051 89
imp 3052 89
imp 262 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 2720
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 247 810
imp 3067 89
all 3068
imp 3069 89
* 810 1
= 3071 5
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 2730 3076
imp 3070 3077
imp 3078 89
imp 3066 3079
imp 3080 89
imp 3081 89
imp 2687 3082
imp 3083 89
imp 3084 89
imp 3030 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 2752
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 1553 3095
imp 3096 89
imp 2464 3097
mp 3096 2859 2859
intro 3099
intro 3100
mp 3098 2859 3101
intro 3102
dne 3103
mp 3098 2859 3016
intro 3105
dne 3106
mp 1509 3107 2859
mp 1233 2859 3108
intro 3109
mp 1553 3104 3110
+ 142 127
= 183 3112
+ 1249 1
= 3114 51
imp 3115 89
all 3116
imp 3117 89
imp 3118 1415
* 777 606
= 3120 0
imp 3121 1415
v n15
* 5 3123
s 3124
+ 3125 1
= 3126 288
imp 3127 89
all 3128
imp 3129 89
+ 293 3124
= 142 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3130 3136
imp 3137 89
imp 281 3138
imp 1011 3139
all 3140
all 3141
imp 3142 1046
imp 3143 89
imp 3144 89
imp 262 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
* 810 777
= 64 3154
imp 3155 89
imp 3153 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
= 247 1249
imp 3162 89
all 3163
imp 3164 89
imp 3121 89
* 1249 1
= 3167 5
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3166 3172
imp 3165 3173
imp 3174 89
imp 3161 3175
imp 3176 89
imp 3177 89
imp 3122 3178
imp 3179 89
imp 3180 89
imp 3119 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 2752
imp 3187 89
imp 3188 89
all 3189
imp 2796 1233
imp 3190 89
imp 2806 3192
imp 3193 89
imp 3191 3194
mp 3193 2859 2859
intro 3196
intro 3197
mp 3195 2859 3198
intro 3199
dne 3200
= 0 2544
= 319 2798
imp 3203 89
all 3204
imp 3205 89
spec 2901 2544 2902
= 319 599
imp 3208 89
all 3209
imp 3210 89
= 319 606
imp 3212 89
all 3213
imp 3214 89
= 319 777
imp 3216 89
all 3217
imp 3218 89
* 777 5
= 319 3220
imp 3221 89
all 3222
imp 3223 89
imp 332 3224
imp 3219 3225
spec 339 599 2859
spec 3226 282 3227
= 0 599
imp 3229 89
= 2 606
imp 3231 89
all 3232
imp 3233 89
imp 2900 332
imp 112 3235
spec 225 0 2859
spec 3236 599 3237
spec 112 599 2859
mp 3234 3238 3239
imp 2686 1509
= 777 0
imp 3242 1415
= 64 810
imp 3244 89
imp 3153 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3242 89
imp 3251 3172
imp 3165 3252
imp 3253 89
imp 3250 3254
imp 3255 89
imp 3256 89
imp 3243 3257
imp 3258 89
imp 3259 89
imp 3119 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 282 208
imp 3266 89
imp 3265 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 2730 3272
imp 3273 89
imp 3241 3274
mp 3241 2859 2859
intro 3276
intro 3277
mp 3275 2859 3278
intro 3279
dne 3280
mp 2686 3281 2859
mp 1509 2859 3282
intro 3283
refl 0
law 3285
subst 206 0 599 2859 3286
mp 2686 3284 3287
intro 3288
mp 3230 3240 3289
mp 3215 3228 3290
= 0 282
imp 3292 89
= 2 599
imp 3294 89
all 3295
imp 3296 89
spec 3236 282 3237
spec 112 282 2859
mp 3297 3298 3299
= 606 0
imp 3301 1415
= 64 777
imp 3303 89
imp 3153 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3301 89
imp 3310 3172
imp 3165 3311
imp 3312 89
imp 3309 3313
imp 3314 89
imp 3315 89
imp 3302 3316
imp 3317 89
imp 3318 89
imp 3119 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
= 142 208
imp 3325 89
imp 3324 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 2400 3331
imp 3332 89
imp 2407 3333
mp 2407 2859 2859
intro 3335
intro 3336
mp 3334 2859 3337
intro 3338
dne 3339
mp 2399 3340 2859
mp 1350 2859 3341
intro 3342
subst 206 0 282 2859 3286
mp 2399 3343 3344
intro 3345
mp 3293 3300 3346
mp 3211 3291 3347
mp 3206 3207 3348
= 1 2798
refl 2544
law 3351
subst 3350 2544 0 2859 3352
mp 3202 3349 3353
intro 3354
mp 2806 3201 3355
+ 282 142
= 386 3357
= 648 1
s 208
s 6
= 3361 1
s 18
s 3363
s 2500
s 3365
= 3366 1
+ 183 6
+ 386 183
= 3369 1
+ 282 6
+ 599 183
= 3372 1503
= 1 282
refl 142
law 3375
subst 3374 142 6 2859 3376
refl 3371
law 3378
subst 3373 6 142 3377 3379
+ 1 183
= 3369 3381
refl 282
law 3383
subst 2673 282 183 2859 3384
refl 3368
law 3386
subst 3382 183 282 3385 3387
subst 3370 3371 3357 3380 3388
+ 5 17
+ 51 3390
+ 51 3391
= 1 3369
+ 51 17
+ 51 5
+ 3394 3395
+ 51 127
+ 3397 3394
= 3398 1
+ 17 3395
+ 51 3400
+ 127 3394
+ 51 3402
= 3403 319
= 3402 1
+ 51 18
+ 51 2500
= 3407 319
+ 1 127
= 128 3409
spec 15 17 2859
spec 3410 5 3411
refl 3406
law 3413
subst 3408 18 3390 3412 3414
+ 127 319
+ 51 128
= 3416 3417
+ 142 8
+ 5 143
= 3419 3420
all 3421
spec 34 17 2859
spec 3422 51 3423
spec 3418 5 3424
subst 3405 3406 3391 3415 3425
refl 3401
law 3427
subst 3404 3400 3391 3426 3428
+ 3397 1
= 3430 3417
+ 3395 1
+ 51 8
= 3432 3433
all 3434
spec 23 51 2859
spec 3435 17 3436
spec 3431 3395 3437
subst 3399 3401 3392 3429 3438
+ 3394 6
+ 3397 183
= 3441 3430
= 183 1
+ 5 51
= 25 42
spec 15 5 2859
spec 3445 51 3446
+ 17 51
= 1 3448
= 3448 1
+ 5 0
s 3451
+ 17 0
s 3453
= 3454 208
add0 5
law 3456
refl 3452
law 3458
subst 3455 3451 5 3457 3459
addS 5 0
law 3461
subst 3450 3452 6 3460 3462
refl 3444
law 3464
subst 3449 3444 6 3463 3465
subst 3443 3444 3395 3447 3466
refl 3440
law 3468
subst 3442 6 3395 3467 3469
= 386 1
spec 3410 51 3411
+ 127 51
= 1 3473
= 3473 1
+ 127 0
s 3476
= 3477 208
add0 17
law 3479
refl 3454
law 3481
subst 3478 3453 17 3480 3482
addS 17 0
law 3484
subst 3475 3454 183 3483 3485
refl 3448
law 3487
subst 3474 3448 183 3486 3488
subst 3471 3448 3394 3472 3489
subst 3382 183 3394 3490 3387
subst 3370 3440 3396 3470 3491
subst 3370 3396 3392 3439 3492
subst 3393 3368 3392 3493 3387
+ 3391 51
+ 17 127
+ 51 3496
+ 3497 51
= 3498 1
+ 3390 51
+ 51 3500
+ 3496 51
+ 51 3502
= 3503 319
= 3502 1
+ 5 3394
+ 17 319
+ 51 25
= 3507 3508
+ 127 8
+ 5 128
= 3510 3511
all 3512
spec 34 5 2859
spec 3513 51 3514
spec 3509 17 3515
+ 5 3448
+ 17 3473
= 3518 25
refl 3517
law 3520
subst 3519 3448 3394 3472 3521
+ 3496 1
+ 17 128
= 3523 3524
= 174 3510
all 3526
spec 23 5 2859
spec 3527 17 3528
spec 3525 51 3529
subst 3505 3517 3506 3522 3530
subst 3505 3506 3391 3516 3531
refl 3501
law 3533
subst 3504 3500 3391 3532 3534
+ 3497 1
+ 51 3523
= 3536 3537
spec 3435 3390 3436
spec 3538 51 3539
subst 3499 3501 3392 3535 3540
s 3391
= 1 3498
+ 3391 0
s 3544
+ 3497 0
s 3546
= 3547 208
add0 3391
law 3549
refl 3545
law 3551
subst 3548 3544 3391 3550 3552
addS 3391 0
law 3554
subst 3499 3545 3542 3553 3555
refl 3495
law 3557
subst 3543 3495 3542 3556 3558
= 3366 208
= 3365 1
s 3390
= 1 3502
+ 3390 0
s 3564
+ 3496 0
s 3566
= 3567 208
add0 3390
law 3569
refl 3565
law 3571
subst 3568 3564 3390 3570 3572
addS 3390 0
law 3574
subst 3505 3565 3562 3573 3575
refl 3500
law 3577
subst 3563 3500 3562 3576 3578
= 3365 208
refl 3363
law 3581
subst 3580 18 3390 3412 3582
subst 3561 3562 3500 3579 3583
subst 3561 3500 3391 3532 3584
refl 3364
law 3586
subst 3560 3363 3391 3585 3587
subst 3367 3542 3495 3559 3588
subst 3367 3495 3392 3541 3589
subst 3367 3392 3368 3494 3590
subst 3367 3368 3357 3389 3591
= 3361 3360
imp 3118 1233
imp 3301 1233
imp 1180 3139
all 3596
all 3597
imp 3598 1367
imp 3599 89
imp 3600 89
imp 262 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 3304
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 3313
imp 3615 89
imp 3616 89
imp 3595 3617
imp 3618 89
imp 3619 89
imp 3594 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3118 1350
imp 3242 1350
imp 1292 3139
all 3628
all 3629
imp 3630 1312
imp 3631 89
imp 3632 89
imp 262 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 3245
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 3254
imp 3647 89
imp 3648 89
imp 3627 3649
imp 3650 89
imp 3651 89
imp 3626 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
+ 1511 1
= 3658 51
imp 3659 89
all 3660
imp 3661 89
imp 3662 1233
= 3154 0
imp 3664 1233
v n16
* 5 3666
s 3667
+ 3668 1
= 3669 288
imp 3670 89
all 3671
imp 3672 89
+ 293 3667
= 142 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 281 3681
imp 1180 3682
all 3683
all 3684
imp 3685 1367
imp 3686 89
imp 3687 89
imp 262 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
* 1249 810
= 64 3697
imp 3698 89
imp 3696 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 247 1511
imp 3705 89
all 3706
imp 3707 89
imp 3664 89
* 1511 1
= 3710 5
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3709 3715
imp 3708 3716
imp 3717 89
imp 3704 3718
imp 3719 89
imp 3720 89
imp 3665 3721
imp 3722 89
imp 3723 89
imp 3663 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3662 1509
= 810 0
imp 3731 1509
= 184 1249
imp 3733 89
all 3734
imp 3735 89
imp 3736 3682
all 3737
all 3738
s 777
* 3740 5
s 3741
= 752 3742
imp 3743 89
all 3744
imp 3745 89
* 1 3742
+ 3747 127
= 17 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3746 3753
imp 3754 89
imp 3755 89
imp 3739 3756
imp 3757 89
imp 3758 89
imp 262 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
= 64 1249
imp 3768 89
imp 3767 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3731 89
imp 3775 3715
imp 3708 3776
imp 3777 89
imp 3774 3778
imp 3779 89
imp 3780 89
imp 3732 3781
imp 3782 89
imp 3783 89
imp 3730 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3662 1415
imp 1011 3682
all 3791
all 3792
imp 3793 1046
imp 3794 89
imp 3795 89
imp 262 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 3245
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3251 3715
imp 3708 3810
imp 3811 89
imp 3809 3812
imp 3813 89
imp 3814 89
imp 3243 3815
imp 3816 89
imp 3817 89
imp 3790 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
= 5 128
imp 3823 3824
imp 3789 3825
imp 3729 3826
+ 2408 1
= 3828 51
imp 3829 89
all 3830
imp 3831 89
imp 3832 1350
= 3697 0
imp 3834 1350
v n17
* 5 3836
s 3837
+ 3838 1
= 3839 288
imp 3840 89
all 3841
imp 3842 89
+ 293 3837
= 142 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3843 3849
imp 3850 89
imp 281 3851
imp 1292 3852
all 3853
all 3854
imp 3855 1312
imp 3856 89
imp 3857 89
imp 262 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
* 1511 1249
= 64 3867
imp 3868 89
imp 3866 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
= 247 2408
imp 3875 89
all 3876
imp 3877 89
imp 3834 89
* 2408 1
= 3880 5
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3879 3885
imp 3878 3886
imp 3887 89
imp 3874 3888
imp 3889 89
imp 3890 89
imp 3835 3891
imp 3892 89
imp 3893 89
imp 3833 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3832 1233
= 1249 0
imp 3901 1233
imp 1180 3852
all 3903
all 3904
imp 3905 1367
imp 3906 89
imp 3907 89
imp 262 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
= 64 1511
imp 3917 89
imp 3916 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3901 89
imp 3924 3885
imp 3878 3925
imp 3926 89
imp 3923 3927
imp 3928 89
imp 3929 89
imp 3902 3930
imp 3931 89
imp 3932 89
imp 3900 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3832 1415
imp 3731 1415
imp 1011 3852
all 3941
all 3942
imp 3943 1046
imp 3944 89
imp 3945 89
imp 262 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 3769
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3775 3885
imp 3878 3960
imp 3961 89
imp 3959 3962
imp 3963 89
imp 3964 89
imp 3940 3965
imp 3966 89
imp 3967 89
imp 3939 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 2656
imp 3938 3974
imp 3899 3975
all 3976
+ 2688 1
= 3978 51
imp 3979 89
all 3980
imp 3981 89
imp 3982 1350
= 3867 0
imp 3984 1350
v n18
* 5 3986
s 3987
+ 3988 1
= 3989 288
imp 3990 89
all 3991
imp 3992 89
+ 293 3987
= 142 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 4000 89
imp 281 4001
imp 1292 4002
all 4003
all 4004
imp 4005 1312
imp 4006 89
imp 4007 89
imp 262 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
* 2408 1511
= 64 4017
imp 4018 89
imp 4016 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
= 247 2688
imp 4025 89
all 4026
imp 4027 89
imp 3984 89
* 2688 1
= 4030 5
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4029 4035
imp 4028 4036
imp 4037 89
imp 4024 4038
imp 4039 89
imp 4040 89
imp 3985 4041
imp 4042 89
imp 4043 89
imp 3983 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 3982 1233
= 1511 0
imp 4051 1233
imp 1180 4002
all 4053
all 4054
imp 4055 1367
imp 4056 89
imp 4057 89
imp 262 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
= 64 2408
imp 4067 89
imp 4066 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4051 89
imp 4074 4035
imp 4028 4075
imp 4076 89
imp 4073 4077
imp 4078 89
imp 4079 89
imp 4052 4080
imp 4081 89
imp 4082 89
imp 4050 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 3982 1415
imp 3901 1415
imp 1011 4002
all 4091
all 4092
imp 4093 1046
imp 4094 89
imp 4095 89
imp 262 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 3918
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 3924 4035
imp 4028 4110
imp 4111 89
imp 4109 4112
imp 4113 89
imp 4114 89
imp 4090 4115
imp 4116 89
imp 4117 89
imp 4089 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 2656
imp 4088 4124
imp 4049 4125
all 4126
all 4127
= 59 1249
imp 4129 89
all 4130
imp 4131 89
= 1 810
imp 1852 4133
imp 4132 4134
all 4135
imp 4136 89
imp 3070 4137
imp 4138 89
= 59 1511
imp 4140 89
all 4141
imp 4142 89
= 1 1249
imp 1852 4144
imp 4143 4145
all 4146
imp 4147 89
imp 3165 4148
imp 4149 89
+ 3031 1
= 4151 51
imp 4152 89
all 4153
imp 4154 89
imp 4155 1350
* 2408 142
= 4157 0
imp 4158 1350
v n19
* 5 4160
s 4161
+ 4162 1
= 4163 288
imp 4164 89
all 4165
imp 4166 89
+ 293 4161
= 142 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
imp 281 4175
imp 1292 4176
all 4177
all 4178
imp 4179 1312
imp 4180 89
imp 4181 89
imp 262 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
* 2688 282
= 64 4191
imp 4192 89
imp 4190 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
= 247 3031
imp 4199 89
all 4200
imp 4201 89
imp 4158 89
* 3031 1
= 4204 5
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4202 4210
imp 4211 89
imp 4198 4212
imp 4213 89
imp 4214 89
imp 4159 4215
imp 4216 89
imp 4217 89
imp 4156 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4155 1233
= 2408 0
imp 4225 1233
imp 1180 4176
all 4227
all 4228
imp 4229 1367
imp 4230 89
imp 4231 89
imp 262 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
= 64 2688
imp 4241 89
imp 4240 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4225 89
imp 4248 4209
imp 4202 4249
imp 4250 89
imp 4247 4251
imp 4252 89
imp 4253 89
imp 4226 4254
imp 4255 89
imp 4256 89
imp 4224 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4155 1415
imp 1011 4176
all 4264
all 4265
imp 4266 1046
imp 4267 89
imp 4268 89
imp 262 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 1588
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 1553 4209
imp 4202 4283
imp 4284 89
imp 4282 4285
imp 4286 89
imp 4287 89
imp 1572 4288
imp 4289 89
imp 4290 89
imp 4263 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 2656
imp 4262 4297
imp 4223 4298
all 4299
all 4300
all 4301
imp 207 4302
imp 3251 4303
imp 4150 4304
= 59 2408
imp 4306 89
all 4307
imp 4308 89
= 1 1511
imp 1852 4310
imp 4309 4311
all 4312
imp 4313 89
imp 3708 4314
imp 4315 89
+ 3123 1
= 4317 51
imp 4318 89
all 4319
imp 4320 89
imp 4321 1350
v n20
* 5 4323
s 4324
+ 4325 1
= 4326 288
imp 4327 89
all 4328
imp 4329 89
+ 293 4324
= 142 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4330 4336
imp 4337 89
imp 281 4338
imp 1292 4339
all 4340
all 4341
imp 4342 1312
imp 4343 89
imp 4344 89
imp 262 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 2583
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
= 247 3123
imp 4359 89
all 4360
imp 4361 89
* 3123 1
= 4363 5
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 2552 4368
imp 4362 4369
imp 4370 89
imp 4358 4371
imp 4372 89
imp 4373 89
imp 2581 4374
imp 4375 89
imp 4376 89
imp 4322 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4321 1233
imp 1180 4339
all 4384
all 4385
imp 4386 1367
imp 4387 89
imp 4388 89
imp 262 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 2605
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 2400 4368
imp 4362 4403
imp 4404 89
imp 4402 4405
imp 4406 89
imp 4407 89
imp 2603 4408
imp 4409 89
imp 4410 89
imp 4383 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4321 1415
imp 1011 4339
all 4418
all 4419
imp 4420 1046
imp 4421 89
imp 4422 89
imp 262 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 1588
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 1553 4368
imp 4362 4437
imp 4438 89
imp 4436 4439
imp 4440 89
imp 4441 89
imp 1572 4442
imp 4443 89
imp 4444 89
imp 4417 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 2656
imp 4416 4451
imp 4382 4452
all 4453
all 4454
all 4455
imp 207 4456
imp 1860 4457
imp 4316 4458
all 4459
spec 2667 777 2859
spec 4460 606 4461
spec 4305 599 4462
mp 4139 4463 2859
imp 3301 2399
imp 3804 3769
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 3778
imp 4471 89
imp 4472 89
imp 3940 4473
imp 4474 89
imp 4475 89
imp 3790 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
= 599 208
imp 4482 89
imp 4481 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 3310 4488
imp 4489 89
imp 4465 4490
mp 4465 2859 2859
intro 4492
intro 4493
mp 4491 2859 4494
intro 4495
dne 4496
mp 3301 4497 2859
mp 2399 2859 4498
intro 4499
mp 3310 4464 4500
imp 3823 3267
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 2730 4506
imp 4507 89
imp 3241 4508
mp 4509 2859 3278
intro 4510
dne 4511
mp 2686 4512 2859
mp 1509 2859 4513
intro 4514
mp 2730 4501 4515
spec 4128 1 4516
spec 3977 17 4517
spec 3827 5 4518
mp 3186 4519 2859
mp 3657 4520 2859
mp 3625 4521 2859
refl 3360
law 4523
subst 3593 1 18 4522 4524
subst 3362 3364 3357 3592 4525
= 648 208
refl 386
law 4528
subst 4527 127 208 2859 4529
subst 3359 3360 3357 4526 4530
intro 4531
mp 3187 2859 2922
intro 4533
dne 4534
mp 2751 4532 4535
intro 4536
mp 3186 2859 2859
intro 4538
intro 4539
mp 3187 2859 4540
intro 4541
dne 4542
mp 3186 4537 4543
intro 4544
mp 3188 4545 2859
mp 3358 2859 4546
intro 4547
gen 4548
mp 3190 3356 4549
intro 4550
dne 4551
intro 4552
mp 3091 2859 2922
intro 4554
dne 4555
mp 2751 4553 4556
intro 4557
mp 3090 2859 2859
intro 4559
intro 4560
mp 3091 2859 4561
intro 4562
dne 4563
mp 3090 4558 4564
intro 4565
mp 3092 4566 2859
mp 3113 2859 4567
intro 4568
gen 4569
mp 3094 3111 4570
intro 4571
dne 4572
intro 4573
mp 2751 4574 2925
intro 4575
mp 2750 4576 2933
intro 4577
mp 2754 4578 2859
mp 3024 2859 4579
intro 4580
gen 4581
mp 2756 3023 4582
intro 4583
dne 4584
intro 4585
intro 4586
mp 2833 3013 4587
intro 4588
mp 2836 2955 4589
intro 4590
intro 4591
intro 4592
intro 4593
intro 4594
gen 4595
gen 4596
gen 4597
gen 4598
gen 4599
gen 4600
mp 2849 2872 4601
intro 4602
= 127 18
imp 2684 1233
imp 1180 2704
all 4606
all 4607
imp 4608 1367
imp 4609 89
imp 4610 89
imp 262 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 2605
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 2770
imp 4625 89
imp 4626 89
imp 2603 4627
imp 4628 89
imp 4629 89
imp 4605 4630
imp 4631 89
imp 4632 89
all 4633
= 142 2500
imp 3029 2399
= 2798 0
imp 4637 2399
= 184 1511
imp 4639 89
all 4640
imp 4641 89
imp 4642 3047
all 4643
all 4644
s 810
* 4646 5
s 4647
= 752 4648
imp 4649 89
all 4650
imp 4651 89
* 1 4648
+ 4653 127
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4652 4659
imp 4660 89
imp 4661 89
imp 4645 4662
imp 4663 89
imp 4664 89
imp 262 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
= 64 3120
imp 4674 89
imp 4673 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4637 89
imp 4681 3076
imp 3070 4682
imp 4683 89
imp 4680 4684
imp 4685 89
imp 4686 89
imp 4638 4687
imp 4688 89
imp 4689 89
imp 4636 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
= 1 3112
imp 3186 4696
imp 2684 2501
imp 2796 2501
imp 2510 2704
all 4700
all 4701
imp 4702 2531
imp 4703 89
imp 4704 89
imp 262 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
= 2543 2798
imp 4714 89
imp 4713 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
= 2731 69
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 2806 4725
imp 2729 4726
imp 4727 89
imp 4720 4728
imp 4729 89
imp 4730 89
imp 4699 4731
imp 4732 89
imp 4733 89
imp 4698 4734
imp 4735 89
= 3112 0
imp 3029 4737
imp 4637 4737
+ 1249 810
= 184 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 3047
all 4745
all 4746
+ 777 606
s 4748
* 4749 5
s 4750
= 752 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 127
= 17 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
imp 4764 89
imp 4747 4765
imp 4766 89
imp 4767 89
imp 262 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 4675
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 4684
imp 4782 89
imp 4783 89
imp 4739 4784
imp 4785 89
imp 4786 89
imp 4738 4787
imp 4788 89
imp 3664 1415
imp 3804 3699
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 3718
imp 4796 89
imp 4797 89
imp 4790 4798
imp 4799 89
imp 4800 89
imp 3790 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
= 1 3357
imp 4806 4807
all 4808
imp 4789 4809
imp 3834 1415
imp 3954 3869
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 3888
imp 4817 89
imp 4818 89
imp 4811 4819
imp 4820 89
imp 4821 89
imp 3939 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 1717
all 4828
imp 3183 4829
all 4830
imp 3804 1418
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 1234 3715
imp 3708 4837
imp 4838 89
imp 4836 4839
imp 4840 89
imp 4841 89
imp 1417 4842
imp 4843 89
imp 4844 89
imp 3790 4845
imp 4846 89
imp 4104 1588
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 1553 4035
imp 4028 4853
imp 4854 89
imp 4852 4855
imp 4856 89
imp 4857 89
imp 1572 4858
imp 4859 89
imp 4860 89
imp 4089 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 1717
all 4867
imp 4847 4868
all 4869
all 4870
spec 1723 606 2859
spec 4871 2544 4872
spec 4831 2500 4873
spec 4810 59 4874
imp 2684 1350
imp 2686 1350
imp 1292 2704
all 4878
all 4879
imp 4880 1312
imp 4881 89
imp 4882 89
imp 262 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
= 1379 606
imp 4892 89
imp 4891 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
= 2731 17
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 2730 4903
imp 2729 4904
imp 4905 89
imp 4898 4906
imp 4907 89
imp 4908 89
imp 4877 4909
imp 4910 89
imp 4911 89
imp 4876 4912
imp 4913 89
= 59 810
imp 4915 89
all 4916
imp 4917 89
= 1 777
imp 1852 4919
imp 4918 4920
all 4921
imp 4922 89
imp 2729 4923
imp 4924 89
imp 3029 1509
imp 3301 1509
imp 3736 3047
all 4928
all 4929
imp 4930 3756
imp 4931 89
imp 4932 89
imp 262 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
= 1058 777
imp 4942 89
imp 4941 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
= 3071 127
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 3310 4953
imp 3070 4954
imp 4955 89
imp 4948 4956
imp 4957 89
imp 4958 89
imp 4927 4959
imp 4960 89
imp 4961 89
imp 4926 4962
imp 4963 89
imp 3029 1350
imp 1292 3047
all 4966
all 4967
imp 4968 1312
imp 4969 89
imp 4970 89
imp 262 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 2720
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 3079
imp 4985 89
imp 4986 89
imp 4877 4987
imp 4988 89
imp 4989 89
imp 4965 4990
imp 4991 89
* 1 163
= 4993 3120
imp 4994 89
imp 4776 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
= 3071 163
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4681 5005
imp 3070 5006
imp 5007 89
imp 5000 5008
imp 5009 89
imp 5010 89
imp 4739 5011
imp 5012 89
imp 5013 89
imp 4738 5014
imp 5015 89
imp 4992 5016
imp 4964 5017
imp 2730 5018
imp 3310 5019
imp 4139 5020
imp 3118 2399
imp 3242 2399
imp 4642 3139
all 5024
all 5025
imp 5026 4662
imp 5027 89
imp 5028 89
imp 262 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
= 1379 810
imp 5038 89
imp 5037 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
= 3167 17
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 3251 5049
imp 3165 5050
imp 5051 89
imp 5044 5052
imp 5053 89
imp 5054 89
imp 5023 5055
imp 5056 89
imp 5057 89
imp 5022 5058
imp 5059 89
imp 3118 1509
imp 3736 3139
all 5062
all 5063
imp 5064 3756
imp 5065 89
imp 5066 89
imp 262 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 3304
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 3313
imp 5081 89
imp 5082 89
imp 4927 5083
imp 5084 89
imp 5085 89
imp 5061 5086
imp 5087 89
= 3357 0
imp 3118 5089
imp 3121 5089
+ 1511 1249
= 184 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 3139
all 5097
all 5098
s 2506
* 5100 5
s 5101
= 752 5102
imp 5103 89
all 5104
imp 5105 89
* 1 5102
+ 5107 127
= 17 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5106 5113
imp 5114 89
imp 5115 89
imp 5099 5116
imp 5117 89
imp 5118 89
imp 262 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
= 2543 3154
imp 5128 89
imp 5127 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
= 3167 69
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 3166 5139
imp 3165 5140
imp 5141 89
imp 5134 5142
imp 5143 89
imp 5144 89
imp 5091 5145
imp 5146 89
imp 5147 89
imp 5090 5148
imp 5149 89
imp 5088 5150
imp 5060 5151
imp 3310 5152
imp 3251 5153
imp 4150 5154
all 5155
imp 3662 2686
imp 3731 2686
= 184 2408
imp 5159 89
all 5160
imp 5161 89
imp 5162 3682
all 5163
all 5164
s 1249
* 5166 5
s 5167
= 752 5168
imp 5169 89
all 5170
imp 5171 89
* 1 5168
+ 5173 127
= 17 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5172 5179
imp 5180 89
imp 5181 89
imp 5165 5182
imp 5183 89
imp 5184 89
imp 262 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
= 1379 1249
imp 5194 89
imp 5193 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
= 3710 17
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 3775 5205
imp 3708 5206
imp 5207 89
imp 5200 5208
imp 5209 89
imp 5210 89
imp 5158 5211
imp 5212 89
imp 5213 89
imp 5157 5214
imp 5215 89
imp 3242 1233
imp 3696 3245
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 3812
imp 5223 89
imp 5224 89
imp 5217 5225
imp 5226 89
imp 5227 89
imp 3663 5228
imp 5229 89
+ 599 17
= 5231 0
imp 3662 5232
imp 3664 5232
+ 2408 777
= 184 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 3682
all 5240
all 5241
+ 1249 599
s 5243
* 5244 5
s 5245
= 752 5246
imp 5247 89
all 5248
imp 5249 89
* 1 5246
+ 5251 127
= 17 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5250 5257
imp 5258 89
imp 5259 89
imp 5242 5260
imp 5261 89
imp 5262 89
imp 262 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
= 2543 3697
imp 5272 89
imp 5271 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
= 3710 69
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 3709 5283
imp 3708 5284
imp 5285 89
imp 5278 5286
imp 5287 89
imp 5288 89
imp 5234 5289
imp 5290 89
imp 5291 89
imp 5233 5292
imp 5293 89
imp 5230 5294
imp 5216 5295
imp 3251 5296
imp 3775 5297
imp 4316 5298
all 5299
all 5300
= 59 2688
imp 5302 89
all 5303
imp 5304 89
= 1 2408
imp 1852 5306
imp 5305 5307
all 5308
imp 5309 89
imp 3878 5310
imp 5311 89
imp 3901 1350
= 1379 1511
imp 5314 89
imp 3866 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
= 3880 17
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 3924 5325
imp 3878 5326
imp 5327 89
imp 5320 5328
imp 5329 89
imp 5330 89
imp 5313 5331
imp 5332 89
imp 5333 89
imp 3833 5334
imp 5335 89
imp 3731 1233
imp 3916 3769
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 3962
imp 5343 89
imp 5344 89
imp 5337 5345
imp 5346 89
imp 5347 89
imp 3900 5348
imp 5349 89
imp 3832 2501
imp 3834 2501
imp 2510 3852
all 5353
all 5354
imp 5355 2531
imp 5356 89
imp 5357 89
imp 262 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
= 2543 3867
imp 5367 89
imp 5366 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
= 3880 69
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 3879 5378
imp 3878 5379
imp 5380 89
imp 5373 5381
imp 5382 89
imp 5383 89
imp 5352 5384
imp 5385 89
imp 5386 89
imp 5351 5387
imp 5388 89
imp 5350 5389
imp 5336 5390
imp 3775 5391
imp 3924 5392
imp 5312 5393
all 5394
all 5395
all 5396
= 59 3031
imp 5398 89
all 5399
imp 5400 89
= 1 2688
imp 1852 5402
imp 5401 5403
all 5404
imp 5405 89
imp 4028 5406
imp 5407 89
imp 4051 1350
= 1379 2408
imp 5410 89
imp 4016 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
= 4030 17
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 4074 5421
imp 4028 5422
imp 5423 89
imp 5416 5424
imp 5425 89
imp 5426 89
imp 5409 5427
imp 5428 89
imp 5429 89
imp 3983 5430
imp 5431 89
imp 4066 1588
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 4855
imp 5438 89
imp 5439 89
imp 2464 5440
imp 5441 89
imp 5442 89
imp 4050 5443
imp 5444 89
imp 3982 2501
* 1511 142
= 5447 0
imp 5448 2501
imp 2510 4002
all 5450
all 5451
imp 5452 2531
imp 5453 89
imp 5454 89
imp 262 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
* 2408 282
= 2543 5464
imp 5465 89
imp 5463 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5448 89
= 4030 69
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5472 5477
imp 4028 5478
imp 5479 89
imp 5471 5480
imp 5481 89
imp 5482 89
imp 5449 5483
imp 5484 89
imp 5485 89
imp 5446 5486
imp 5487 89
imp 5445 5488
imp 5432 5489
imp 1553 5490
imp 4074 5491
imp 5408 5492
all 5493
all 5494
all 5495
all 5496
= 59 3123
imp 5498 89
all 5499
imp 5500 89
= 1 3031
imp 1852 5502
imp 5501 5503
all 5504
imp 5505 89
imp 4202 5506
imp 5507 89
imp 4190 2440
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
= 4204 17
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 2400 5518
imp 4202 5519
imp 5520 89
imp 5513 5521
imp 5522 89
imp 5523 89
imp 2407 5524
imp 5525 89
imp 5526 89
imp 4156 5527
imp 5528 89
imp 4240 1588
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 4285
imp 5535 89
imp 5536 89
imp 2464 5537
imp 5538 89
imp 5539 89
imp 4224 5540
imp 5541 89
imp 4155 2501
imp 2510 4176
all 5544
all 5545
imp 5546 2531
imp 5547 89
imp 5548 89
imp 262 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 2546
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
= 4204 69
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 2552 5567
imp 4202 5568
imp 5569 89
imp 5562 5570
imp 5571 89
imp 5572 89
imp 2505 5573
imp 5574 89
imp 5575 89
imp 5543 5576
imp 5577 89
imp 5542 5578
imp 5529 5579
imp 1553 5580
imp 2400 5581
imp 5508 5582
all 5583
all 5584
all 5585
all 5586
all 5587
spec 2579 606 2859
spec 5588 599 5589
spec 5497 282 5590
spec 5397 127 5591
spec 5301 17 5592
spec 5156 5 5593
spec 5021 1 5594
mp 4925 5595 2859
mp 2730 5596 2859
mp 2400 5597 2859
mp 4914 5598 2859
mp 4632 5599 2859
mp 4736 4875 5600
spec 4697 142 5601
mp 4695 5602 2859
mp 4635 2859 5603
intro 5604
gen 5605
mp 4634 2859 5606
intro 5607
dne 5608
mp 4604 2859 5609
intro 5610
gen 5611
mp 2623 2859 5612
intro 5613
dne 5614
intro 5615
intro 5616
intro 5617
gen 5618
gen 5619
gen 5620
intro 5621
intro 5622
intro 5623
gen 5624
gen 5625
gen 5626
mp 2668 4603 5627
intro 5628
imp 2684 4737
imp 2796 4737
imp 4744 2704
all 5632
all 5633
imp 5634 4765
imp 5635 89
imp 5636 89
imp 262 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
* 1 436
= 5646 2798
imp 5647 89
imp 5645 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
= 2731 436
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 2806 5658
imp 2729 5659
imp 5660 89
imp 5653 5661
imp 5662 89
imp 5663 89
imp 5631 5664
imp 5665 89
imp 5666 89
imp 5630 5667
imp 5668 89
imp 4891 2440
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 2400 4903
imp 2729 5675
imp 5676 89
imp 5674 5677
imp 5678 89
imp 5679 89
imp 2407 5680
imp 5681 89
imp 5682 89
imp 4876 5683
imp 5684 89
imp 3029 5089
imp 4637 5089
imp 5096 3047
all 5688
all 5689
imp 5690 5116
imp 5691 89
imp 5692 89
imp 262 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
* 1 2179
= 5702 3120
imp 5703 89
imp 5701 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
= 3071 2179
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 4681 5714
imp 3070 5715
imp 5716 89
imp 5709 5717
imp 5718 89
imp 5719 89
imp 5687 5720
imp 5721 89
imp 5722 89
imp 5686 5723
imp 5724 89
= 247 51
imp 5726 89
all 5727
imp 5728 89
spec 196 51 2859
= 3114 5
imp 5731 89
all 5732
imp 5733 89
imp 5734 1828
imp 3165 5735
imp 123 1828
imp 1762 5737
all 5738
spec 140 246 2859
spec 5739 777 5740
spec 5736 51 5741
mp 3070 2859 2859
intro 5743
intro 5744
mp 4138 2859 5745
intro 5746
dne 5747
mp 3070 5742 5748
mp 3029 5749 2859
mp 5729 5730 5750
intro 5751
dne 5752
intro 5753
mp 5686 2859 5754
= 0 2798
= 319 3120
imp 5757 89
all 5758
imp 5759 89
spec 2901 2798 2902
= 319 810
imp 5762 89
all 5763
imp 5764 89
* 810 5
= 319 5766
imp 5767 89
all 5768
imp 5769 89
imp 332 5770
imp 5765 5771
spec 339 606 2859
spec 5772 599 5773
= 0 606
imp 5775 89
= 2 777
imp 5777 89
all 5778
imp 5779 89
spec 3236 606 3237
spec 112 606 2859
mp 5780 5781 5782
subst 206 0 606 2859 3286
mp 3301 2859 5784
intro 5785
mp 5776 5783 5786
mp 3219 5774 5787
mp 2686 2859 3287
intro 5789
mp 3230 3240 5790
mp 3215 5788 5791
mp 5760 5761 5792
= 1 3120
refl 2798
law 5795
subst 5794 2798 0 2859 5796
mp 5756 5793 5797
intro 5798
mp 4637 5799 2859
intro 5800
dne 5801
intro 5802
mp 5687 2859 5803
s 2179
+ 5805 1
= 5806 4751
imp 5807 89
all 5808
imp 5809 89
+ 4756 2179
= 17 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
imp 5818 89
imp 5634 5819
imp 5820 89
imp 5821 89
imp 262 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
* 59 436
= 5831 2798
imp 5832 89
imp 5830 5833
imp 5834 89
spec 5707 59 2859
= 1140 5102
imp 5837 89
all 5838
imp 5839 89
+ 5107 1138
= 17 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 89
imp 5690 5849
imp 5850 89
imp 5851 89
imp 262 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 4941 5860
imp 770 3139
all 5862
all 5863
imp 5864 864
imp 5865 89
imp 5866 89
imp 262 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
+ 2408 599
= 184 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 3139
all 5881
all 5882
* 599 127
s 5884
+ 5885 1
+ 1249 142
s 5887
* 5888 5
s 5889
= 5886 5890
imp 5891 89
all 5892
imp 5893 89
* 1 5890
+ 5895 5884
= 17 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5894 5901
imp 5902 89
imp 5903 89
imp 5883 5904
imp 5905 89
imp 5906 89
imp 262 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5875 5915
all 5916
imp 3736 2704
all 5918
all 5919
= 649 3742
imp 5921 89
all 5922
imp 5923 89
+ 3747 142
= 17 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 5932 89
imp 5920 5933
imp 5934 89
imp 5935 89
imp 262 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 770 3682
all 5945
all 5946
imp 5947 864
imp 5948 89
imp 5949 89
imp 262 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
+ 2688 599
= 184 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 3682
all 5964
all 5965
+ 1511 142
s 5967
* 5968 5
s 5969
= 1140 5970
imp 5971 89
all 5972
imp 5973 89
* 1 5970
+ 5975 1138
= 17 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5974 5981
imp 5982 89
imp 5983 89
imp 5966 5984
imp 5985 89
imp 5986 89
imp 262 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5958 5995
all 5996
all 5997
imp 4673 5998
imp 770 3852
all 6000
all 6001
imp 6002 864
imp 6003 89
imp 6004 89
imp 262 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 1134 3852
all 6014
all 6015
imp 6016 1158
imp 6017 89
imp 6018 89
imp 262 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6013 6027
all 6028
all 6029
imp 5875 6030
all 6031
spec 1175 777 2859
spec 6032 282 6033
spec 5999 5 6034
mp 5944 6035 2859
spec 5917 142 6036
spec 5861 1 6037
mp 4891 6038 2859
mp 5830 2859 6039
* 69 2179
= 6041 1
* 5 127
* 6043 1379
* 2302 6043
= 6045 1
* 606 1379
* 777 6043
= 6048 2731
refl 6047
law 6050
subst 6049 1379 599 2859 6051
* 1 6043
= 6045 6053
refl 6044
law 6055
subst 6054 6043 606 2859 6056
subst 6046 6047 2798 6052 6057
* 5 2307
* 1 6059
= 1 6045
* 1 2307
* 5 6062
* 127 142
* 5 6064
* 17 6065
= 6066 1
* 64 2307
* 5 17
* 6069 1
* 5 70
= 6070 6071
spec 86 1 2859
spec 85 5 6073
spec 6072 2307 6074
* 59 2307
* 69 6064
* 1 6064
= 6077 6078
= 70 1379
spec 66 5 2859
spec 6080 1 6081
refl 6076
law 6083
subst 6079 59 64 6082 6084
= 1 6077
* 163 1
* 127 59
= 6087 6088
all 6089
spec 86 5 2859
spec 6090 1 6091
spec 84 2307 6092
subst 6086 6076 6063 6093 6084
subst 6067 6076 6068 6085 6094
subst 6067 6068 6060 6075 6095
* 127 1379
* 5 6097
* 142 6043
* 17 6099
= 6100 70
= 6099 1
* 5 2179
= 6103 59
= 1428 2882
spec 66 127 2859
spec 6105 17 6106
refl 5646
law 6108
subst 6104 436 2307 6107 6109
* 1058 17
* 5 142
* 6112 1
* 5 1428
= 6113 6114
spec 85 127 6073
spec 6115 17 6116
* 341 17
* 2086 127
= 6119 1058
spec 6105 1 6106
refl 6118
law 6122
subst 6120 341 1058 6121 6123
= 1 6119
* 2086 1
* 142 59
= 6126 6127
* 2054 1
* 282 59
= 6129 6130
all 6131
spec 86 127 2859
spec 6132 1 6133
spec 6128 17 6134
subst 6125 6118 6097 6135 6123
subst 6102 6118 6111 6124 6136
subst 6102 6111 5646 6117 6137
subst 6102 5646 6062 6110 6138
refl 6098
law 6140
subst 6101 6097 6062 6139 6141
* 2302 1
* 17 1428
= 6143 6144
spec 6090 127 6091
spec 6145 1379 6146
subst 6046 6098 6063 6142 6147
subst 6046 6063 6060 6096 6148
subst 6061 6044 6060 6149 6056
* 64 436
* 6069 2179
= 6152 6070
refl 6151
law 6154
subst 6153 436 2307 6107 6155
= 6041 5702
refl 5831
law 6158
subst 6157 59 64 6082 6159
subst 6042 6151 6068 6156 6160
subst 6042 6068 6060 6075 6161
subst 6042 6060 6044 6150 6162
subst 6042 6044 2798 6058 6163
mp 5832 6040 6164
intro 6165
mp 5835 5836 6166
intro 6167
mp 5709 2859 6168
= 3071 142
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
= 3167 282
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
= 3167 2054
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 3172 6184
imp 6179 6185
imp 4150 6186
imp 3715 5283
imp 5205 6188
imp 4316 6189
all 6190
spec 2382 777 2859
spec 6191 127 6192
spec 6187 17 6193
mp 4139 6194 2859
= 2882 777
imp 6196 89
imp 4673 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 3310 6174
imp 3070 6203
imp 6204 89
imp 6202 6205
imp 6206 89
imp 6207 89
imp 4465 6208
imp 6209 89
imp 6210 89
imp 4636 6211
imp 6212 89
imp 3118 2686
imp 3242 2686
imp 5162 3139
all 6216
all 6217
imp 6218 5182
imp 6219 89
imp 6220 89
imp 262 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 3245
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 3254
imp 6235 89
imp 6236 89
imp 6215 6237
imp 6238 89
imp 6239 89
imp 6214 6240
imp 6241 89
imp 6242 3253
imp 4478 3777
all 6244
imp 3954 1418
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 1234 3885
imp 3878 6251
imp 6252 89
imp 6250 6253
imp 6254 89
imp 6255 89
imp 1417 6256
imp 6257 89
imp 6258 89
imp 3939 6259
imp 6260 89
imp 6261 6252
all 6262
all 6263
spec 1454 777 2859
spec 6264 606 6265
spec 6245 282 6266
spec 6243 127 6267
mp 6213 6268 2859
mp 3070 6269 5748
mp 3310 6270 2859
mp 6174 6195 6271
= 1058 606
imp 6273 89
imp 4941 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 2730 4953
imp 3070 6280
imp 6281 89
imp 6279 6282
imp 6283 89
imp 6284 89
imp 3241 6285
imp 6286 89
imp 6287 89
imp 4926 6288
imp 6289 89
imp 5037 3304
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 3313
imp 6296 89
imp 6297 89
imp 4465 6298
imp 6299 89
imp 6300 89
imp 5022 6301
imp 6302 89
imp 6303 3312
imp 3820 3811
all 6305
spec 6264 599 6265
spec 6306 142 6307
spec 6304 17 6308
mp 6290 6309 2859
mp 3070 6310 5748
mp 2730 6311 2859
mp 4953 6272 6312
intro 6313
intro 6314
mp 5716 6169 6315
intro 6316
mp 5719 5804 6317
intro 6318
mp 5722 5755 6319
intro 6320
intro 6321
mp 2439 2859 2859
intro 6323
intro 6324
mp 5670 2859 6325
intro 6326
dne 6327
mp 2439 6322 6328
intro 6329
mp 4891 2859 2859
intro 6331
intro 6332
mp 5670 2859 6333
intro 6334
dne 6335
mp 4891 6330 6336
intro 6337
mp 5671 6338 2859
mp 5725 2859 6339
intro 6340
gen 6341
mp 5673 2859 6342
intro 6343
dne 6344
intro 6345
mp 5676 2859 2859
intro 6347
intro 6348
mp 5678 2859 6349
intro 6350
dne 6351
mp 5676 6346 6352
intro 6353
mp 5674 2859 2859
intro 6355
intro 6356
mp 5678 2859 6357
intro 6358
dne 6359
mp 5674 6354 6360
intro 6361
mp 5679 2859 2859
intro 6363
intro 6364
mp 5681 2859 6365
intro 6366
dne 6367
mp 5679 6362 6368
intro 6369
mp 5681 2859 3337
intro 6371
dne 6372
mp 2407 6370 6373
intro 6374
mp 5682 2859 2859
intro 6376
intro 6377
mp 5684 2859 6378
intro 6379
dne 6380
mp 5682 6375 6381
intro 6382
mp 4876 2859 2859
intro 6384
intro 6385
mp 5684 2859 6386
intro 6387
dne 6388
mp 4876 6383 6389
intro 6390
mp 5685 6391 2859
intro 6392
mp 2441 2859 6325
intro 6394
dne 6395
mp 2439 6393 6396
intro 6397
mp 2438 2859 2859
intro 6399
intro 6400
mp 2441 2859 6401
intro 6402
dne 6403
mp 2438 6398 6404
intro 6405
mp 2442 6406 2859
mp 5669 2859 6407
intro 6408
gen 6409
mp 2444 2859 6410
intro 6411
dne 6412
intro 6413
mp 2453 2859 2859
intro 6415
intro 6416
mp 2455 2859 6417
intro 6418
dne 6419
mp 2453 6414 6420
intro 6421
mp 2445 2859 2859
intro 6423
intro 6424
mp 2455 2859 6425
intro 6426
dne 6427
mp 2445 6422 6428
intro 6429
mp 2456 2859 2859
intro 6431
intro 6432
mp 2458 2859 6433
intro 6434
dne 6435
mp 2456 6430 6436
intro 6437
mp 2458 2859 3337
intro 6439
dne 6440
mp 2407 6438 6441
intro 6442
mp 2459 2859 2859
intro 6444
intro 6445
mp 2461 2859 6446
intro 6447
dne 6448
mp 2459 6443 6449
intro 6450
mp 2406 2859 2859
intro 6452
intro 6453
mp 2461 2859 6454
intro 6455
dne 6456
mp 2406 6451 6457
intro 6458
mp 2462 6459 2859
intro 6460
intro 6461
intro 6462
intro 6463
intro 6464
gen 6465
gen 6466
gen 6467
gen 6468
gen 6469
gen 6470
gen 6471
mp 2580 5629 6472
intro 6473
imp 349 931
imp 931 349
imp 6476 89
imp 6475 6477
imp 584 2342
all 6479
imp 455 980
imp 371 6481
all 6482
= 59 161
imp 6484 89
all 6485
imp 6486 89
imp 6487 371
imp 371 6487
imp 6489 89
imp 6488 6490
imp 6491 89
imp 6483 6492
all 6493
spec 2368 5 2859
spec 6494 1 6495
spec 2366 17 6496
mp 1900 2859 2859
intro 6498
intro 6499
mp 1902 2859 6500
intro 6501
dne 6502
spec 1899 1 6503
mp 584 6504 2859
mp 1852 6505 2859
subst 584 1 127 6506 2859
mp 2112 2859 6507
intro 6508
dne 6509
intro 6510
intro 6511
gen 6512
mp 6480 6497 6513
mp 6475 2859 2859
intro 6515
intro 6516
mp 6478 6514 6517
intro 6518
dne 6519
mp 349 6520 2859
mp 931 2859 6521
intro 6522
intro 6523
intro 6524
intro 6525
gen 6526
gen 6527
gen 6528
mp 2383 6474 6529
intro 6530
imp 2311 371
imp 371 2311
imp 6533 89
imp 6532 6534
= 59 6064
imp 6536 89
all 6537
imp 6538 89
imp 6539 503
imp 503 6539
imp 6541 89
imp 6540 6542
imp 6543 89
imp 6483 6544
imp 6487 584
imp 584 6487
imp 6547 89
imp 6546 6548
imp 6549 89
imp 2344 6550
all 6551
spec 2356 5 2859
spec 6552 17 6553
spec 6545 1 6554
mp 2360 6555 2859
mp 6532 2859 2859
intro 6557
intro 6558
mp 6535 6556 6559
intro 6560
dne 6561
= 341 1058
spec 66 17 2859
spec 6563 5 6564
subst 927 69 6069 6565 2859
mp 2311 6562 6566
intro 6567
mp 2361 2859 6568
= 1 436
refl 69
law 6571
subst 6570 69 6069 6565 6572
= 70 127
imp 6574 89
all 6575
imp 6576 89
= 70 163
imp 6578 89
all 6579
imp 6580 89
imp 6577 6581
spec 352 1 2859
spec 351 5 6583
spec 6582 17 6584
mp 371 6585 2859
subst 927 6069 69 6573 6586
intro 6587
mp 2362 6569 6588
intro 6589
intro 6590
gen 6591
gen 6592
gen 6593
mp 2369 6531 6594
intro 6595
* 17 51
spec 53 17 2859
= 59 163
imp 6599 89
all 6600
imp 6601 89
imp 503 1645
imp 371 6603
all 6604
imp 6605 89
imp 2329 6606
imp 6607 89
imp 6608 89
imp 97 6609
imp 6610 89
= 55 127
imp 6612 89
all 6613
imp 6614 89
imp 584 1645
imp 503 6616
all 6617
imp 6618 89
imp 6615 6619
imp 6620 89
imp 6621 89
imp 2329 6622
imp 6623 89
= 59 2179
imp 6625 89
all 6626
imp 6627 89
* 142 51
= 59 6629
imp 6630 89
all 6631
imp 6632 89
imp 6628 6633
imp 6487 6634
imp 6624 6635
= 55 142
imp 6637 89
all 6638
imp 6639 89
imp 455 1645
imp 584 6641
all 6642
imp 6643 89
imp 6640 6644
imp 6645 89
imp 6646 89
imp 6615 6647
imp 6648 89
= 59 6597
imp 6650 89
all 6651
imp 6652 89
imp 2306 6653
imp 2311 6654
imp 6649 6655
all 6656
imp 2287 584
imp 455 6658
all 6659
imp 6660 89
imp 2279 6661
imp 6662 89
imp 6663 89
imp 2283 6664
imp 6665 89
imp 2301 2311
imp 2306 6667
imp 6666 6668
all 6669
all 6670
spec 2318 1 2859
spec 2317 5 6672
spec 6671 51 6673
spec 6657 17 6674
spec 6636 1 6675
spec 2340 1 2859
spec 2339 5 6677
mp 2344 6678 2859
mp 6611 6676 6679
= 1379 70
spec 6600 17 2859
= 1 163
spec 6563 1 6564
refl 70
law 6685
subst 6683 70 1379 6684 6686
mp 6681 6682 6687
intro 6688
mp 6602 6680 6689
mp 2348 6690 2859
subst 927 6597 17 6598 6691
intro 6692
mp 2349 2859 6693
= 70 142
imp 6695 89
all 6696
imp 6697 89
= 70 2086
imp 6699 89
all 6700
imp 6701 89
imp 6698 6702
spec 351 17 6583
spec 6703 5 6704
mp 503 6705 2859
intro 6706
mp 2350 6694 6707
intro 6708
intro 6709
gen 6710
gen 6711
gen 6712
mp 2357 6596 6713
intro 6714
spec 97 5 2859
mp 2329 2859 6716
spec 97 1 2859
mp 97 2859 6718
spec 2321 1 2859
spec 2320 51 6720
spec 6479 1 2859
mp 503 6722 2859
mp 371 6723 2859
mp 980 6721 6724
intro 6725
intro 6726
gen 6727
mp 2332 6719 6728
intro 6729
mp 2335 6717 6730
intro 6731
intro 6732
gen 6733
gen 6734
mp 2341 6715 6735
intro 6736
spec 92 5 2859
subst 931 5 1 2859 6738
intro 6739
gen 6740
gen 6741
mp 2322 6737 6742
intro 6743
* 127 599
= 59 6745
imp 6746 89
all 6747
imp 6748 89
= 59 884
imp 6750 89
all 6751
imp 6752 89
* 142 606
= 59 6754
imp 6755 89
all 6756
imp 6757 89
* 142 599
= 59 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 371
imp 6758 6764
all 6765
imp 6766 89
imp 6753 6767
imp 6768 89
imp 6769 89
imp 6749 6770
imp 6771 89
imp 6772 89
all 6773
* 282 777
= 59 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 2006
all 6780
imp 6781 89
imp 371 6782
imp 6783 89
imp 6784 89
imp 6758 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
spec 2270 6112 2859
spec 6790 6043 6791
= 70 6064
imp 6793 89
all 6794
imp 6795 89
= 341 884
imp 6797 89
all 6798
imp 6799 89
= 341 6745
imp 6801 89
all 6802
imp 6803 89
mp 6769 2859 2859
intro 6805
intro 6806
mp 6771 2859 6807
intro 6808
dne 6809
mp 6766 2859 2859
intro 6811
intro 6812
mp 6768 6810 6813
intro 6814
dne 6815
spec 6765 17 6816
= 2297 2297
spec 6802 282 2859
refl 2297
law 6820
mp 6818 6819 6821
intro 6822
mp 6804 6817 6823
= 2302 2302
spec 6798 142 2859
refl 2302
law 6827
mp 6825 6826 6828
intro 6829
mp 6800 6824 6830
* 142 282
= 341 6832
imp 6833 89
all 6834
imp 6835 89
= 70 6832
imp 6837 89
all 6838
imp 6839 89
imp 931 1432
imp 2112 6841
imp 927 1287
imp 1391 6843
all 6844
spec 935 17 2859
spec 6845 5 6846
spec 6842 6064 6847
= 341 6759
imp 6849 89
all 6850
imp 6851 89
= 341 6754
imp 6853 89
all 6854
imp 6855 89
* 282 606
= 59 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 503
imp 6779 6862
= 70 6759
imp 6864 89
all 6865
imp 6866 89
all 6863
imp 6868 89
imp 6867 6869
= 70 6754
imp 6871 89
all 6872
imp 6873 89
imp 6870 89
imp 6875 89
imp 6874 6876
mp 6875 2859 2859
intro 6878
intro 6879
mp 6877 2859 6880
intro 6881
dne 6882
mp 6868 2859 2859
intro 6884
intro 6885
mp 6870 6883 6886
intro 6887
dne 6888
spec 6863 17 6889
mp 6856 6890 2859
mp 6852 6891 2859
mp 345 6848 6892
* 282 599
= 59 6894
imp 6895 89
all 6896
imp 6897 89
* 282 17
* 6899 1
= 6900 2054
imp 6901 89
all 6902
imp 6903 89
imp 927 6904
* 599 17
* 6906 1
* 599 5
= 6907 6908
imp 6909 89
all 6910
imp 6911 89
imp 927 6912
all 6913
spec 2274 127 2859
spec 6914 1 6915
spec 6905 142 6916
imp 2672 2287
imp 2391 6918
= 1283 599
imp 6920 89
all 6921
imp 6922 89
all 6919
imp 6924 89
imp 6923 6925
= 1283 606
imp 6927 89
all 6928
imp 6929 89
imp 6926 89
imp 6931 89
imp 6930 6932
mp 6931 2859 2859
intro 6934
intro 6935
mp 6933 2859 6936
intro 6937
dne 6938
mp 6924 2859 2859
intro 6940
intro 6941
mp 6926 6939 6942
intro 6943
dne 6944
spec 6919 1 6945
= 6126 6754
imp 6947 89
all 6948
imp 6949 89
imp 6904 927
imp 1553 6951
imp 6912 927
imp 2400 6953
all 6954
spec 1243 127 2859
spec 6955 1 6956
spec 6952 599 6957
mp 1387 6958 2859
= 1 2086
refl 341
law 6961
subst 6960 341 5 2859 6962
mp 6874 2859 2859
intro 6964
intro 6965
mp 6877 2859 6966
intro 6967
dne 6968
subst 6779 5 341 6963 6969
mp 6950 6959 6970
mp 2672 6946 6971
= 6126 6759
imp 6973 89
all 6974
imp 6975 89
spec 6952 282 6957
mp 1387 6977 2859
mp 6867 2859 2859
intro 6979
intro 6980
mp 6870 6883 6981
intro 6982
dne 6983
subst 6861 5 341 6963 6984
mp 6976 6978 6985
mp 2287 6972 6986
mp 455 6917 6987
subst 6898 341 5 2859 6988
mp 6840 6893 6989
mp 6836 2859 6990
intro 6991
gen 6992
mp 930 6831 6993
intro 6994
dne 6995
mp 6796 2859 6996
intro 6997
gen 6998
mp 6774 6792 6999
intro 7000
dne 7001
mp 2311 2859 7002
intro 7003
= 1 2307
= 1058 0
refl 5
law 7007
subst 1717 5 0 2859 7008
spec 49 17 2859
subst 7006 0 5 7009 7010
refl 6069
law 7012
subst 7005 6069 0 7011 7013
spec 102 1 2859
subst 927 0 6069 7014 7015
mp 2311 2859 7016
intro 7017
mp 1860 7004 7018
intro 7019
dne 7020
intro 7021
intro 7022
intro 7023
gen 7024
gen 7025
gen 7026
gen 7027
gen 7028
mp 2319 6744 7029
intro 7030
* 2179 1
= 7032 161
imp 7033 89
all 7034
imp 7035 89
spec 7034 1 2859
* 2179 5
= 7038 1
* 127 70
* 142 163
= 7041 1428
refl 7040
law 7043
subst 7042 70 5 2859 7044
= 1 7041
= 7041 1
subst 7042 70 1379 6684 7044
subst 7047 6097 6062 6139 7048
subst 7046 7040 6062 7049 7044
* 2307 1
* 6064 5
= 7052 1
* 17 1058
* 127 6112
= 7055 1
* 1379 127
* 6043 1
* 5 341
= 7058 7059
spec 85 17 6073
spec 7060 127 7061
* 70 127
* 163 142
= 7064 2882
refl 7063
law 7066
subst 7065 70 1379 6684 7067
= 1 7064
all 6128
spec 86 17 2859
spec 7070 1 7071
spec 6089 127 7072
subst 7069 7063 7054 7073 7067
subst 7056 7063 7057 7068 7074
subst 7056 7057 6062 7062 7075
* 17 341
* 127 2086
= 7078 341
refl 7077
law 7080
subst 7079 341 1058 6121 7081
* 6064 1
* 127 1428
= 7083 7084
spec 7070 127 7071
spec 7085 1 7086
subst 7053 7077 7054 7082 7087
subst 7053 7054 6062 7076 7088
= 7038 64
refl 1235
law 7091
subst 7090 436 2307 6107 7092
subst 7039 7051 6062 7089 7093
subst 7039 6062 7040 7050 7094
subst 7039 7040 163 7045 7095
mp 1236 7037 7096
intro 7097
mp 7036 2859 7098
intro 7099
gen 7100
mp 926 2859 7101
intro 7102
dne 7103
intro 7104
gen 7105
gen 7106
gen 7107
mp 2275 7031 7108
intro 7109
= 25 17
imp 7111 89
all 7112
imp 7113 89
= 128 127
imp 7115 89
all 7116
imp 7117 89
imp 455 2006
all 7119
imp 7120 89
imp 371 7121
imp 7122 89
imp 7123 89
imp 584 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7118 7129
= 25 142
imp 7131 89
all 7132
imp 7133 89
imp 7134 2265
all 7135
spec 2268 5 2859
spec 7136 5 7137
spec 7130 1 7138
spec 107 5 2859
mp 7114 7139 7140
gen 7141
gen 7142
mp 2271 7110 7143
intro 7144
= 25 386
imp 7146 89
all 7147
imp 7148 89
imp 7149 2265
all 7150
all 7151
imp 2268 7152
all 7153
= 25 0
imp 7155 89
all 7156
imp 7157 89
imp 7158 2265
all 7159
all 7160
ind 2268
imp 503 1945
all 7163
imp 7164 89
imp 92 7165
imp 7166 89
imp 7167 89
imp 371 7168
imp 7169 89
spec 2263 1 2859
= 70 17
imp 7172 89
all 7173
imp 7174 89
imp 503 503
imp 371 7176
all 7177
imp 7178 89
imp 7175 7179
imp 7180 89
imp 7181 89
imp 927 7182
imp 7183 89
spec 1943 5 2859
mp 7158 7185 2859
subst 1717 5 0 7186 7008
spec 1953 1 2859
subst 7184 0 5 7187 7188
mp 7170 7171 7189
intro 7190
intro 7191
gen 7192
gen 7193
mp 7161 7162 7194
= 1 5
imp 1233 7196
= 1971 17
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 510 7202
imp 7203 89
imp 580 7204
imp 7205 89
imp 7197 7206
imp 7207 89
imp 7208 89
all 7209
spec 2004 1 2859
spec 2003 5 7211
imp 2256 89
all 7213
imp 7214 89
imp 2138 89
all 7216
= 25 282
imp 7218 89
all 7219
imp 7220 89
imp 7221 2265
= 25 599
imp 7223 89
all 7224
imp 7225 89
imp 7226 2265
all 7227
spec 7228 1 2859
spec 7222 17 7229
= 7 648
imp 7231 89
all 7232
imp 7233 89
spec 355 1 2859
spec 354 127 7235
= 128 648
imp 7237 89
all 7238
imp 7239 89
imp 722 201
imp 2236 7241
= 752 17
imp 7243 89
all 7244
imp 7245 89
= 752 5
imp 7247 89
all 7248
imp 7249 89
imp 123 7250
imp 7246 7251
all 7252
spec 140 208 2859
spec 7253 17 7254
spec 7242 386 7255
mp 7205 2859 2859
intro 7257
intro 7258
mp 7207 2859 7259
intro 7260
dne 7261
= 0 17
imp 7263 89
= 2 127
imp 7265 89
all 7266
imp 7267 89
spec 3236 17 3237
spec 112 17 2859
mp 7268 7269 7270
subst 206 0 17 2859 3286
mp 1233 2859 7272
intro 7273
mp 7264 7271 7274
mp 580 7262 7275
mp 510 2859 2859
intro 7277
intro 7278
mp 7203 7276 7279
intro 7280
dne 7281
mp 510 7256 7282
mp 7240 7283 2859
mp 7234 7236 7284
mp 451 7230 7285
imp 2287 2122
all 7287
imp 7288 89
imp 584 7289
imp 7290 89
imp 7291 89
imp 455 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
spec 7295 1 2859
= 17 127
imp 1509 7299
= 319 282
imp 7301 89
all 7302
imp 7303 89
+ 1283 127
= 7305 142
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 2178 7310
imp 7311 89
imp 7304 7312
imp 7313 89
imp 7300 7314
imp 7315 89
imp 2287 371
imp 584 7317
all 7318
imp 7319 89
imp 455 7320
imp 7321 89
imp 7322 89
imp 503 7323
imp 7324 89
imp 7325 7294
imp 7316 7326
= 5 142
imp 2399 7328
+ 1554 17
= 7330 282
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 770 7335
imp 7336 89
imp 3211 7337
imp 7338 89
imp 7329 7339
imp 7340 89
imp 2672 371
imp 503 7342
all 7343
imp 7344 89
imp 2287 7345
imp 7346 89
imp 7347 89
imp 371 7348
imp 7349 89
imp 2672 7317
all 7351
imp 7352 89
imp 455 7353
imp 7354 89
imp 7355 89
imp 2287 7356
imp 7357 89
imp 7350 7358
imp 7341 7359
all 7360
imp 2686 2231
+ 2446 17
= 7363 127
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 1011 7368
imp 7369 89
imp 3215 7370
imp 7371 89
imp 7362 7372
imp 7373 89
imp 2391 371
imp 503 7375
all 7376
imp 7377 89
imp 2672 7378
imp 7379 89
imp 7380 89
imp 371 7381
imp 7382 89
imp 2391 2015
all 7384
imp 7385 89
imp 503 7386
imp 7387 89
imp 7388 89
imp 2672 7389
imp 7390 89
imp 7383 7391
imp 7374 7392
all 7393
all 7394
spec 2261 127 2859
spec 7395 17 7396
spec 7361 5 7397
spec 7327 1 7398
mp 2248 7399 2859
mp 2138 7400 2859
mp 2256 7298 7401
intro 7402
mp 7297 2859 7403
intro 7404
gen 7405
mp 7217 7286 7406
intro 7407
dne 7408
mp 7215 2859 7409
intro 7410
gen 7411
mp 7210 7212 7412
intro 7413
dne 7414
mp 2265 2859 7415
intro 7416
subst 7184 0 5 7009 7188
mp 7170 7171 7418
intro 7419
mp 2265 2859 7420
intro 7421
mp 1860 7417 7422
intro 7423
dne 7424
intro 7425
gen 7426
gen 7427
intro 7428
gen 7429
mp 7154 7195 7430
mp 2269 7145 7431
intro 7432
imp 455 7317
all 7434
imp 7435 89
imp 455 7436
imp 7437 89
imp 7438 89
imp 584 7439
imp 7440 89
imp 7441 7294
imp 2287 2006
all 7443
imp 7444 89
imp 371 7445
imp 7446 89
imp 7447 89
imp 455 7448
imp 7449 89
imp 503 7317
all 7451
imp 7452 89
imp 455 7453
imp 7454 89
imp 7455 89
imp 371 7456
imp 7457 89
imp 7450 7458
all 7459
spec 2026 17 2859
spec 7460 127 7461
spec 7442 1 7462
+ 142 1283
= 2064 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
+ 142 6908
+ 282 1554
= 7472 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7325 7441
imp 7480 7481
* 606 5
+ 282 7483
+ 127 2446
= 7484 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 455 7342
all 7493
imp 7494 89
imp 2287 7495
imp 7496 89
imp 7497 89
imp 584 7498
imp 7499 89
imp 7500 7350
imp 7492 7501
all 7502
+ 142 3220
+ 127 2731
= 7504 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 584 7375
all 7513
imp 7514 89
imp 2672 7515
imp 7516 89
imp 7517 89
imp 503 7518
imp 7519 89
imp 7520 7383
imp 7512 7521
all 7522
all 7523
spec 2143 127 2859
spec 7524 5 7525
spec 7503 17 7526
spec 7482 1 7527
imp 1509 1969
+ 1283 5
= 7530 142
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 2188 7535
imp 7536 89
imp 7304 7537
imp 7538 89
imp 7529 7539
imp 7540 89
+ 17 6908
= 7542 7473
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7541 7549
imp 1415 1897
= 1989 282
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 466 7556
imp 7557 89
imp 328 7558
imp 7559 89
imp 7551 7560
imp 7561 89
+ 599 341
= 2042 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7562 7570
all 7571
spec 2229 17 2859
spec 7572 127 7573
spec 7550 5 7574
mp 2248 7575 2859
mp 7471 7528 7576
mp 2138 7577 2859
mp 2130 7463 7578
intro 7579
intro 7580
gen 7581
gen 7582
gen 7583
gen 7584
mp 2262 7433 7585
intro 7586
+ 163 1
= 7588 142
imp 7589 89
imp 2148 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 580 7595
imp 7596 89
imp 2830 7597
imp 7598 89
imp 7599 89
all 7600
= 1955 282
imp 7602 89
imp 510 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 328 7608
imp 7609 89
imp 1859 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
spec 2173 17 2859
spec 7615 5 7616
+ 282 1428
= 2087 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
spec 7623 1 2859
+ 5 70
* 17 0
+ 127 7628
= 7627 7629
spec 2221 0 2859
= 2042 1
+ 163 17
= 7633 1
* 127 0
+ 142 7635
= 1 7636
= 7636 1
add0 127
law 7639
= 7636 143
mul0 17
law 7642
refl 7629
law 7644
subst 7641 7628 0 7643 7645
subst 7638 3476 127 7640 7646
subst 7637 7629 127 7647 7645
= 5 127
imp 1233 7649
+ 341 17
= 7651 142
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 827 7656
imp 7657 89
imp 580 7658
imp 7659 89
imp 7650 7660
imp 7661 89
= 162 282
imp 7663 89
imp 2188 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 447 7669
imp 7670 89
imp 1861 7671
imp 7672 89
imp 1350 1897
+ 1428 5
= 7675 282
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 2148 7680
imp 7681 89
imp 447 7682
imp 7683 89
imp 7674 7684
imp 7685 89
imp 7686 7589
imp 7673 7687
= 7 599
imp 7689 89
all 7690
imp 7691 89
+ 6899 1
= 7693 599
imp 7694 89
imp 7692 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7304 7700
imp 7701 89
imp 1572 7702
imp 7703 89
imp 1509 3374
= 7530 599
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 2188 7710
imp 7711 89
imp 7304 7712
imp 7713 89
imp 7705 7714
imp 7715 89
imp 7716 2190
imp 7704 7717
all 7718
= 2149 606
imp 7720 89
imp 2148 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 580 7726
imp 7727 89
imp 1417 7728
imp 7729 89
imp 1233 2673
= 1971 606
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 510 7736
imp 7737 89
imp 580 7738
imp 7739 89
imp 7731 7740
imp 7741 89
= 1955 599
imp 7742 7743
imp 7730 7744
all 7745
all 7746
spec 2217 127 2859
spec 7747 17 7748
spec 7719 1 7749
spec 7688 5 7750
mp 7599 7751 2859
mp 7662 7752 2859
subst 7634 127 7629 7648 7753
+ 1379 5
= 1 7633
= 7633 42
refl 1989
law 7758
subst 7757 70 1379 6684 7759
subst 7756 1989 7755 7760 7759
+ 5 1379
spec 3445 1379 3446
= 2042 25
refl 7627
law 7765
subst 7764 70 1379 6684 7766
subst 7632 7762 7755 7763 7767
subst 7632 7755 1989 7761 7768
subst 7632 1989 7629 7754 7769
mp 7630 7631 7770
intro 7771
mp 2223 7626 7772
intro 7773
mp 7625 2859 7774
intro 7775
gen 7776
mp 7601 7617 7777
intro 7778
dne 7779
intro 7780
gen 7781
gen 7782
gen 7783
mp 2230 7587 7784
intro 7785
+ 2179 1
= 7787 282
imp 7788 89
imp 2188 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 447 7794
imp 7795 89
imp 1351 7796
imp 7797 89
imp 7686 2153
imp 7798 7799
imp 447 7800
imp 7716 2193
imp 7704 7802
imp 7304 7803
all 7804
imp 7743 89
imp 510 7806
imp 7807 89
imp 7742 7808
imp 7730 7809
imp 580 7810
all 7811
all 7812
spec 2211 127 2859
spec 7813 17 7814
spec 7805 5 7815
spec 7801 1 7816
mp 580 7817 7275
mp 2160 7818 2859
mp 1982 7819 2859
mp 1956 2859 2859
intro 7821
intro 7822
mp 1958 7820 7823
intro 7824
dne 7825
mp 1956 2859 7826
intro 7827
= 532 1
mp 1970 2859 2859
intro 7830
intro 7831
mp 1981 2859 7832
intro 7833
dne 7834
mp 1233 7835 2859
spec 3 1 2859
= 532 13
= 436 1
* 0 5
spec 49 5 2859
= 436 1379
subst 7842 17 0 2859 6572
subst 7839 7840 0 7841 7843
refl 1955
law 7845
subst 7838 69 0 7844 7846
subst 7829 2 1 7837 7847
subst 7829 1 127 7836 7848
mp 1956 2859 7849
intro 7850
mp 1234 7828 7851
intro 7852
dne 7853
intro 7854
intro 7855
gen 7856
gen 7857
gen 7858
gen 7859
mp 2218 7786 7860
intro 7861
mp 2157 2859 2859
intro 7863
intro 7864
mp 2159 2859 7865
intro 7866
dne 7867
mp 580 7868 2859
= 532 142
imp 7870 89
imp 2236 7871
imp 7872 89
= 2237 282
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 2236 7878
imp 7879 89
imp 2178 7875
imp 7881 89
+ 2503 1
= 7883 599
imp 7884 89
imp 7692 7885
imp 7886 89
= 127 1
imp 2231 89
imp 7888 7889
+ 2179 5
= 7891 282
imp 7892 89
imp 598 7893
imp 7894 89
= 752 599
imp 7896 89
all 7897
imp 7898 89
+ 2503 17
= 7900 599
imp 7901 89
imp 7899 7902
imp 7903 89
+ 2054 1
= 7905 599
imp 7906 89
imp 7692 7907
imp 7908 89
= 142 5
imp 7910 2195
imp 7911 89
imp 7909 7912
imp 7904 7913
= 649 606
imp 7915 89
all 7916
imp 7917 89
+ 2544 127
= 7919 606
imp 7920 89
imp 7918 7921
imp 7922 89
= 7 606
imp 7924 89
all 7925
imp 7926 89
+ 6908 1
= 7928 606
imp 7929 89
imp 7927 7930
imp 7931 89
= 282 5
imp 7888 89
imp 7933 7934
imp 7935 89
imp 7932 7936
imp 7923 7937
all 7938
= 752 777
imp 7940 89
all 7941
imp 7942 89
+ 2798 17
= 7944 777
imp 7945 89
imp 7943 7946
imp 7947 89
= 7 777
imp 7949 89
all 7950
imp 7951 89
+ 7483 1
= 7953 777
imp 7954 89
imp 7952 7955
imp 7956 89
= 599 5
imp 7958 2195
imp 7959 89
imp 7957 7960
imp 7948 7961
all 7962
all 7963
= 752 810
imp 7965 89
all 7966
imp 7967 89
* 777 127
+ 7969 17
= 7970 810
imp 7971 89
imp 7968 7972
imp 7973 89
= 7 810
imp 7975 89
all 7976
imp 7977 89
+ 3220 1
= 7979 810
imp 7980 89
imp 7978 7981
imp 7982 89
imp 7983 2197
imp 7974 7984
all 7985
all 7986
all 7987
= 2180 1249
imp 7989 89
imp 2178 7990
imp 7991 89
= 2189 1249
imp 7993 89
imp 2188 7994
imp 7995 89
imp 7996 2197
imp 7992 7997
all 7998
all 7999
all 8000
all 8001
spec 2204 282 2859
spec 8002 142 8003
spec 7988 127 8004
spec 7964 5 8005
spec 7939 1 8006
spec 7914 17 8007
mp 7895 8008 2859
mp 7882 8009 2859
mp 2231 2859 2859
intro 8011
intro 8012
mp 7890 8010 8013
intro 8014
dne 8015
subst 7887 5 17 8016 2859
intro 8017
mp 2178 2859 2859
mp 7874 8019 2859
intro 8020
mp 7882 8018 8021
mp 2184 2859 8022
intro 8023
gen 8024
mp 7876 2859 8025
intro 8026
dne 8027
intro 8028
mp 7877 2859 2859
intro 8030
intro 8031
mp 7879 2859 8032
intro 8033
dne 8034
mp 7877 8029 8035
intro 8036
mp 2236 2859 2859
intro 8038
intro 8039
mp 7879 2859 8040
intro 8041
dne 8042
mp 2236 8037 8043
intro 8044
imp 1350 7328
imp 447 7880
imp 8047 89
imp 8046 8048
mp 8047 2859 2859
intro 8050
intro 8051
mp 8049 2859 8052
intro 8053
dne 8054
mp 447 8055 2859
mp 7880 8045 8056
intro 8057
mp 2150 2859 2859
intro 8059
intro 8060
mp 2152 2859 8061
intro 8062
dne 8063
mp 2150 8058 8064
intro 8065
mp 2148 2859 2859
intro 8067
intro 8068
mp 2152 2859 8069
intro 8070
dne 8071
mp 2148 8066 8072
intro 8073
mp 2153 8074 2859
mp 7873 2859 8075
intro 8076
gen 8077
mp 2155 7869 8078
intro 8079
dne 8080
intro 8081
intro 8082
intro 8083
gen 8084
gen 8085
gen 8086
gen 8087
mp 2212 7862 8088
intro 8089
all 3267
spec 425 142 2859
= 319 386
imp 8093 89
all 8094
imp 8095 89
= 319 648
imp 8097 89
all 8098
imp 8099 89
= 649 5
imp 8101 89
all 8102
imp 8103 89
imp 8104 332
imp 8100 8105
imp 123 332
imp 328 8107
all 8108
spec 140 51 2859
spec 8109 183 8110
spec 8106 142 8111
imp 112 323
spec 190 0 2859
spec 8113 17 8114
mp 7268 8115 7270
mp 8096 8112 8116
intro 8019
intro 8118
mp 2183 2859 8119
intro 8120
dne 8121
mp 2178 8117 8122
mp 7304 8092 8123
= 142 17
imp 1610 89
imp 8125 8126
imp 8127 89
= 649 6
imp 8129 89
all 8130
imp 8131 89
* 208 142
+ 8133 127
= 8134 599
imp 8135 89
imp 8132 8136
imp 8137 89
* 208 17
+ 8139 5
= 8140 599
imp 8141 89
imp 188 8142
imp 8143 89
= 128 282
imp 8145 89
all 8146
imp 8147 89
= 1344 127
imp 8149 89
all 8150
imp 8151 89
= 1503 5
imp 8153 89
all 8154
imp 8155 89
= 8 599
imp 8157 89
all 8158
imp 8159 89
= 282 1
imp 8160 8161
imp 8156 8162
spec 229 142 2859
spec 8163 17 8164
= 752 183
imp 8166 89
all 8167
imp 8168 89
* 6 127
+ 8170 17
= 8171 606
+ 58 142
= 8173 606
imp 8174 451
imp 8172 8175
imp 8169 8176
= 649 386
imp 8178 89
all 8179
imp 8180 89
* 183 5
+ 8182 127
= 8183 777
* 183 1
+ 8185 282
= 8186 777
imp 8187 219
imp 8184 8188
imp 8181 8189
all 8190
+ 650 1
= 8192 648
imp 8193 89
all 8194
imp 8195 89
* 386 5
+ 8197 142
= 8198 810
= 674 810
imp 8200 219
imp 8199 8201
imp 8196 8202
all 8203
all 8204
= 656 1249
= 659 1249
imp 8207 219
imp 8206 8208
imp 654 8209
all 8210
all 8211
all 8212
= 656 1511
= 659 1511
imp 8215 219
imp 8214 8216
imp 654 8217
all 8218
all 8219
all 8220
all 8221
spec 668 599 2859
spec 8222 1 8223
spec 8213 5 8224
spec 8205 127 8225
spec 8191 17 8226
spec 8177 142 8227
mp 188 8228 2859
mp 8141 8229 2859
mp 8135 8230 2859
mp 8152 8165 8231
= 8192 183
imp 8233 89
all 8234
imp 8235 89
* 6 282
+ 8237 142
= 8238 606
+ 58 17
= 8240 606
imp 8241 8160
imp 8239 8242
imp 8236 8243
+ 876 1
= 8245 386
imp 8246 89
all 8247
imp 8248 89
+ 8182 282
= 8250 777
+ 8185 127
= 8252 777
imp 8253 219
imp 8251 8254
imp 8249 8255
all 8256
+ 1296 1
= 8258 648
imp 8259 89
all 8260
imp 8261 89
+ 8197 599
= 8263 810
imp 8264 8201
imp 8262 8265
all 8266
all 8267
spec 8213 127 8224
spec 8268 5 8269
spec 8257 142 8270
spec 8244 17 8271
mp 8132 8272 2859
mp 8135 8273 2859
mp 8141 8274 2859
mp 8148 8232 8275
mp 8125 2859 8276
+ 8133 5
= 8134 8278
+ 1 142
= 8280 42
imp 8281 8125
+ 1 282
= 8283 13
imp 8284 7933
all 8285
spec 46 127 2859
spec 8286 5 8287
spec 8282 8133 8288
= 8238 1
= 606 1
= 8171 8240
subst 3374 142 17 8276 3376
refl 8140
law 8294
subst 8292 17 142 8293 8295
= 1 8171
subst 8297 8140 599 2859 8295
subst 8291 8140 8278 8296 8298
subst 8290 599 8278 8299 2859
mp 8279 8289 8300
mp 1610 8277 8301
intro 8302
intro 8303
mp 8141 2859 2859
intro 8305
intro 8306
mp 8143 2859 8307
intro 8308
dne 8309
mp 8141 8304 8310
intro 8311
mp 188 2859 2859
intro 8313
intro 8314
mp 8143 2859 8315
intro 8316
dne 8317
mp 188 8312 8318
intro 8319
+ 1058 17
= 8321 606
imp 8322 89
imp 7250 8323
imp 8324 89
subst 8325 282 208 2859 2859
mp 8144 8320 8326
intro 8327
mp 8135 2859 2859
intro 8329
intro 8330
mp 8137 2859 8331
intro 8332
dne 8333
mp 8135 8328 8334
intro 8335
mp 8132 2859 2859
intro 8337
intro 8338
mp 8137 2859 8339
intro 8340
dne 8341
mp 8132 8336 8342
intro 8343
= 8192 5
imp 8345 89
all 8346
imp 8347 89
* 1 282
+ 8349 142
= 8350 606
imp 8351 89
imp 8348 8352
imp 8353 89
subst 8354 282 208 2859 2859
mp 8138 8344 8355
mp 8128 2859 8356
intro 8357
gen 8358
mp 8091 8124 8359
intro 8360
dne 8361
intro 8362
intro 8363
gen 8364
gen 8365
gen 8366
gen 8367
gen 8368
gen 8369
mp 2205 8090 8370
intro 8371
= 1955 142
imp 8373 89
imp 510 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 332 8382
spec 1967 5 2859
spec 8383 1 8384
spec 3236 1 3237
spec 112 1 2859
mp 112 8386 8387
subst 206 0 1 2859 3286
mp 206 2859 8389
intro 8390
mp 2900 8388 8391
mp 332 8385 8392
imp 7601 89
imp 1350 206
imp 2193 89
all 8396
imp 8397 89
imp 447 8398
imp 8399 89
imp 8395 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
spec 8403 5 2859
imp 2153 7798
imp 2193 7704
all 8408
imp 7808 7730
all 8410
all 8411
spec 2164 127 2859
spec 8412 17 8413
spec 8409 5 8414
spec 8407 1 8415
mp 1959 8416 2859
mp 2160 8406 8417
intro 8418
mp 8405 2859 8419
intro 8420
gen 8421
mp 1961 2859 8422
intro 8423
dne 8424
mp 8394 2859 8425
intro 8426
gen 8427
mp 1964 8393 8428
intro 8429
dne 8430
mp 2172 2859 8431
intro 8432
imp 206 1468
* 5 0
+ 8435 1
= 8436 17
imp 8437 89
imp 466 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 332 8443
imp 8444 89
imp 8434 8445
imp 8446 89
spec 2170 0 2859
intro 3286
mp 8434 2859 8449
spec 2901 1 2902
mp 332 8451 2859
refl 1
law 8453
subst 7196 1 0 2859 8454
mp 2899 8452 8455
intro 8456
dne 8457
intro 8458
mp 8444 8450 8459
intro 8460
mp 8447 8448 8461
intro 8462
mp 2172 2859 8463
intro 8464
mp 207 8433 8465
intro 8466
dne 8467
gen 8468
gen 8469
mp 2174 8372 8470
intro 8471
spec 2901 17 2902
= 319 183
imp 8474 89
all 8475
imp 8476 89
imp 201 332
imp 8477 8478
spec 8109 208 8110
spec 8479 17 8480
spec 8113 1 8114
mp 112 8482 8387
mp 323 8481 8483
mp 1958 2859 7279
intro 8485
dne 8486
mp 510 8484 8487
mp 580 8473 8488
subst 1969 17 0 2859 2972
mp 7263 8489 8490
intro 8491
dne 8492
intro 8493
mp 1417 2859 8494
spec 2154 1 2859
mp 1959 8496 2859
intro 8497
intro 8498
mp 2157 8495 8499
intro 8500
intro 8501
gen 8502
gen 8503
gen 8504
gen 8505
mp 2165 8472 8506
intro 8507
+ 127 69
+ 0 70
= 8509 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
spec 2052 1 2859
spec 2051 5 8518
+ 142 69
= 8520 8510
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
+ 142 70
= 8509 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
+ 142 163
+ 282 341
= 8536 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
+ 282 163
+ 17 341
= 8545 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
= 8536 8546
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8553 8560
imp 8544 8561
+ 282 2086
= 8563 2097
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
= 8563 2088
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 2095 8577
imp 8570 8578
all 8579
spec 2084 1 2859
spec 2083 5 8581
spec 8580 17 8582
spec 8562 0 8583
+ 127 70
= 8520 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
= 2042 8537
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8553 8599
spec 2107 1 2859
spec 2106 17 8601
spec 8600 5 8602
= 70 282
imp 8604 89
all 8605
imp 8606 89
+ 282 6908
+ 17 1554
= 8608 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 8553
imp 8607 8617
= 341 599
imp 8619 89
all 8620
imp 8621 89
+ 127 7483
+ 17 2446
= 8623 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 2095
imp 8622 8632
all 8633
spec 2117 1 2859
spec 2116 127 8635
spec 8634 17 8636
spec 8618 5 8637
mp 2127 2859 2859
intro 8639
intro 8640
mp 2129 2859 8641
intro 8642
dne 8643
mp 584 2859 2859
intro 8645
intro 8646
mp 2126 8644 8647
intro 8648
dne 8649
mp 584 8638 8650
mp 2063 8651 2859
mp 8592 8603 8652
mp 8535 8584 8653
spec 2120 1 2859
spec 2119 17 8655
mp 503 2859 2859
intro 8657
intro 8658
mp 2129 2859 8659
intro 8660
dne 8661
mp 503 8656 8662
mp 8527 8654 8663
mp 8517 8519 8664
mp 371 2859 8665
mp 584 2859 8650
imp 2287 503
imp 455 8668
all 8669
imp 8670 89
imp 8607 8671
imp 8672 89
imp 8673 89
imp 6698 8674
mp 8673 2859 2859
intro 8676
intro 8677
mp 8675 2859 8678
intro 8679
dne 8680
mp 8670 2859 2859
intro 8682
intro 8683
mp 8672 8681 8684
intro 8685
dne 8686
spec 8669 1 8687
+ 282 69
= 8689 8510
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
spec 2051 127 8518
= 8689 8528
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
+ 599 163
= 8705 8537
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
= 8705 8546
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8553 8719
imp 8712 8720
+ 606 2086
= 8722 2097
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
= 8722 2088
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 2095 8736
imp 8729 8737
all 8738
spec 2083 127 8581
spec 8739 17 8740
spec 8721 0 8741
+ 282 70
= 8520 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
spec 8600 127 8602
= 70 599
imp 8752 89
all 8753
imp 8754 89
= 7484 8624
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 8553
imp 8755 8763
= 341 606
imp 8765 89
all 8766
imp 8767 89
+ 127 3220
+ 17 2731
= 8769 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 2095
imp 8768 8778
all 8779
spec 2116 142 8635
spec 8780 17 8781
spec 8764 127 8782
mp 455 8783 2859
+ 142 1554
= 8608 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
+ 599 7483
= 8793 8624
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
+ 17 7483
+ 599 2446
= 8801 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8800 8809
+ 17 3220
= 8811 7505
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8777 8818
all 8819
spec 2107 142 2859
spec 8820 127 8821
spec 8810 17 8822
mp 8792 8823 2859
mp 7480 8784 8824
mp 8750 8751 8825
mp 8704 8742 8826
mp 503 8656 2859
mp 8527 8827 8828
mp 8696 8697 8829
mp 584 8688 8830
mp 455 8831 2859
intro 8832
intro 8833
gen 8834
mp 2132 8667 8835
intro 8836
mp 2135 8666 8837
intro 8838
intro 8839
intro 8840
gen 8841
gen 8842
gen 8843
gen 8844
mp 2144 8508 8845
intro 8846
+ 0 1428
= 2087 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
+ 17 7635
= 8856 2043
imp 8857 89
all 8858
imp 8859 89
spec 8853 0 2859
+ 5 7628
= 8862 8510
spec 8858 1 2859
= 8856 1
= 163 1
+ 0 163
= 1 8867
= 8867 1
+ 0 1379
spec 3 1379 2859
= 8867 2
refl 8510
law 8873
subst 8872 70 1379 6684 8874
subst 8869 8870 1379 8871 8875
subst 8868 8510 1379 8876 8874
subst 8866 1379 8510 8877 6684
subst 6683 70 5 2859 6686
subst 2194 70 8510 8878 8879
= 8856 25
refl 8862
law 8882
subst 8881 7628 0 7643 8883
subst 8865 3451 5 3457 8884
subst 8865 5 8510 8880 8885
mp 8863 8864 8886
intro 8887
mp 8860 8861 8888
intro 8889
mp 8855 2859 8890
intro 8891
gen 8892
mp 926 2859 8893
intro 8894
dne 8895
intro 8896
gen 8897
gen 8898
mp 2121 8847 8899
intro 8900
+ 127 1554
= 7472 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
+ 142 2446
= 7484 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
+ 599 3220
+ 282 2731
= 8918 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
* 606 436
+ 282 8927
= 8928 8910
imp 8929 89
all 8930
imp 8931 89
spec 8924 69 2859
* 599 69
+ 142 8934
* 599 70
+ 127 8936
= 8935 8937
spec 8930 70 2859
= 8928 1
* 6906 5
+ 142 8941
* 606 127
* 8943 17
+ 282 8944
= 8945 1
+ 282 6906
= 8947 1
= 7472 1
+ 127 6907
* 8943 5
+ 142 8951
= 8952 1
* 17 599
* 1 8954
+ 8955 127
* 606 163
+ 142 8957
= 1 8958
= 8958 1
+ 127 8955
= 143 8280
spec 15 127 2859
spec 8962 8955 8963
= 8958 143
= 8957 1
* 599 1379
* 606 6043
= 8968 1
* 1 6906
* 5 8943
= 8971 59
* 1 606
= 2446 8973
spec 66 599 2859
spec 8974 17 8975
refl 8970
law 8977
subst 8972 6906 8954 8976 8978
* 1 599
* 8980 17
* 845 1
* 5 2446
= 8982 8983
spec 85 599 6073
spec 8984 17 8985
* 1554 17
* 7483 127
= 8988 1058
spec 8974 1 8975
refl 8987
law 8991
subst 8989 1554 8980 8990 8992
= 1 8988
* 7483 1
* 606 59
= 8995 8996
* 3220 1
* 777 59
= 8998 8999
all 9000
spec 86 599 2859
spec 9001 1 9002
spec 8997 17 9003
subst 8994 8987 8967 9004 8992
subst 8969 8987 8981 8993 9005
subst 8969 8981 8970 8986 9006
subst 8969 8970 8955 8979 9007
= 8957 2446
refl 8936
law 9010
subst 9009 70 1379 6684 9011
subst 8966 8967 8955 9008 9012
refl 8937
law 9014
subst 8965 8936 8955 9013 9015
subst 8960 8961 8956 8964 9016
subst 8959 8937 8956 9017 9015
= 8952 143
= 8951 1
* 8954 1
* 127 606
* 9022 5
= 9023 1
* 17 8980
* 127 845
= 9026 1
* 1379 599
spec 7060 599 7061
* 70 599
* 163 606
= 9031 8973
refl 9030
law 9033
subst 9032 70 1379 6684 9034
= 1 9031
spec 6089 599 7072
subst 9036 9030 9025 9037 9034
subst 9027 9030 9028 9035 9038
subst 9027 9028 8955 9029 9039
* 17 1554
* 127 7483
= 9042 341
refl 9041
law 9044
subst 9043 1554 8980 8990 9045
* 9022 1
* 127 2446
= 9047 9048
spec 7070 599 7071
spec 9049 1 9050
subst 9024 9041 9025 9046 9051
subst 9024 9025 8955 9040 9052
= 8951 64
refl 6907
law 9055
subst 9054 6906 8954 8976 9056
subst 9020 9021 8955 9053 9057
refl 8950
law 9059
subst 9019 6907 8955 9058 9060
subst 8953 8961 8956 8964 9061
subst 8953 8956 8937 9018 9062
+ 142 64
= 7472 9064
= 1 8943
refl 6906
law 9067
subst 9066 6906 282 2859 9068
refl 2056
law 9070
subst 9065 282 6906 9069 9071
subst 8949 8950 8937 9063 9072
subst 8948 2056 8937 9073 2859
+ 282 1379
= 8945 9075
refl 8942
law 9077
subst 9076 6906 282 2859 9078
subst 8946 2055 8937 9074 9079
* 5 8954
+ 9081 142
= 1 8945
+ 142 9081
= 1344 8283
spec 15 142 2859
spec 9085 9081 9086
= 8945 1344
= 8944 1
* 8954 5
* 9022 17
= 9091 1
* 17 937
* 17 606
* 127 9094
= 9095 1
* 6069 599
= 7051 7077
spec 6090 17 6091
spec 9098 599 9099
* 69 599
* 436 606
= 9102 8973
refl 9101
law 9104
subst 9103 69 6069 6565 9105
= 1 9102
= 1235 7040
spec 7070 5 7071
spec 9108 599 9109
subst 9107 9101 9093 9110 9105
subst 9096 9101 9097 9106 9111
subst 9096 9097 9081 9100 9112
* 17 6908
* 606 17
* 127 9115
= 9116 341
spec 8974 5 8975
refl 9114
law 9119
subst 9117 6908 937 9118 9120
spec 9049 5 9050
subst 9092 9114 9093 9121 9122
subst 9092 9093 9081 9113 9123
= 8944 1379
refl 8941
law 9126
subst 9125 6906 8954 8976 9127
subst 9089 9090 9081 9124 9128
subst 9088 8941 9081 9129 9078
subst 8946 9084 9082 9087 9130
subst 9083 8942 9082 9131 9078
= 8928 1344
= 8927 1
* 599 6069
* 606 2307
= 9136 1
* 5 6906
* 17 8943
= 9139 70
refl 9138
law 9141
subst 9140 6906 8954 8976 9142
* 937 17
* 9094 1
* 17 2446
= 9145 9146
spec 6090 599 6091
spec 9147 17 9148
* 6908 17
* 9115 127
= 9151 1058
refl 9150
law 9153
subst 9152 6908 937 9118 9154
= 1 9151
* 9115 1
* 606 70
= 9157 9158
spec 9001 5 9002
spec 9159 17 9160
subst 9156 9150 9135 9161 9154
subst 9137 9150 9144 9155 9162
subst 9137 9144 9138 9149 9163
subst 9137 9138 9081 9143 9164
= 8927 2446
refl 8934
law 9167
subst 9166 69 6069 6565 9168
subst 9134 9135 9081 9165 9169
refl 8935
law 9171
subst 9133 8934 9081 9170 9172
subst 8940 9084 9082 9087 9173
subst 8940 9082 8942 9132 9174
subst 8940 8942 8937 9080 9175
mp 8938 8939 9176
intro 9177
mp 8932 8933 9178
intro 9179
mp 8926 2859 9180
intro 9181
gen 9182
mp 2059 2859 9183
intro 9184
dne 9185
mp 8917 2859 9186
intro 9187
gen 9188
mp 2062 2859 9189
intro 9190
dne 9191
mp 8909 2859 9192
intro 9193
gen 9194
mp 2111 2859 9195
intro 9196
dne 9197
intro 9198
intro 9199
gen 9200
gen 9201
gen 9202
gen 9203
mp 2118 8901 9204
intro 9205
spec 7478 1 2859
= 2088 2087
spec 7466 5 2859
+ 142 6899
= 1 9210
refl 2087
law 9212
subst 9211 2087 2088 2859 9213
mp 9208 9209 9214
intro 9215
mp 7468 9207 9216
intro 9217
mp 7480 2859 9218
intro 9219
gen 9220
mp 2091 2859 9221
intro 9222
dne 9223
mp 7471 2859 9224
intro 9225
gen 9226
mp 2094 2859 9227
intro 9228
dne 9229
intro 9230
gen 9231
gen 9232
gen 9233
mp 2108 9206 9234
intro 9235
= 8608 8902
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
= 8793 8910
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
+ 606 3220
= 9251 8919
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
+ 777 5766
+ 599 3071
= 9259 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
* 777 148
+ 606 9268
= 9269 8919
imp 9270 89
all 9271
imp 9272 89
spec 9265 150 2859
* 606 150
+ 599 9275
* 606 25
+ 142 9277
= 9276 9278
spec 9271 25 2859
= 9269 1
+ 599 8943
+ 9282 7483
* 777 142
+ 606 9284
* 777 17
+ 9285 9286
= 9287 1
+ 282 9115
+ 9289 7483
+ 599 7969
+ 9291 9286
= 9292 1
+ 7484 9115
+ 599 9286
+ 9295 7969
= 9296 1
+ 8910 9115
+ 282 3220
+ 9299 7969
= 9300 1
+ 9094 142
+ 8973 9302
* 777 150
+ 282 9304
= 1 9305
= 9305 1
+ 8973 9094
+ 142 9308
* 127 777
+ 1012 9310
+ 282 9311
= 9312 1
+ 142 9094
+ 8973 9314
+ 282 9310
+ 1012 9316
+ 1012 1
= 9317 9318
spec 9085 9094 9086
refl 9315
law 9321
subst 9319 9314 9302 9320 9322
+ 282 9318
+ 1012 1344
= 9324 9325
+ 599 8
+ 5 1503
= 9327 9328
all 9329
spec 34 142 2859
spec 9330 8973 9331
spec 9326 9094 9332
subst 9313 9315 9303 9323 9333
= 9305 1344
= 9304 1
* 606 42
+ 5 127
* 777 9338
= 9339 1
+ 2446 9115
+ 3220 7969
= 9342 1
+ 8973 9115
+ 1012 7969
= 9345 9318
* 1 777
= 2731 9347
spec 66 606 2859
spec 9348 17 9349
refl 9344
law 9351
subst 9346 9115 9094 9350 9352
+ 1 7969
= 9342 9354
spec 9348 1 9349
refl 9341
law 9357
subst 9355 2446 8973 9356 9358
subst 9343 9344 9308 9353 9359
* 777 8
+ 3220 2731
= 9361 9362
* 810 8
+ 5766 3071
= 9364 9365
all 9366
spec 74 606 2859
spec 9367 1 9368
spec 9363 17 9369
subst 9340 9341 9308 9360 9370
= 9304 2731
spec 3410 1 3411
refl 9277
law 9374
subst 9372 25 42 9373 9375
subst 9336 9337 9308 9371 9376
refl 9278
law 9378
subst 9335 9277 9308 9377 9379
subst 9307 9309 9303 9334 9380
subst 9306 9278 9303 9381 9379
+ 8973 142
+ 9383 9094
+ 1012 282
+ 9385 9310
= 9386 1
+ 9385 1
= 9388 9325
* 17 810
+ 9390 5
+ 9391 1
+ 9390 8
= 9392 9393
all 9394
spec 23 8973 2859
spec 9395 142 9396
spec 9389 9094 9397
subst 9387 9315 9303 9323 9398
+ 9383 9115
+ 9385 7969
= 9401 9388
refl 9400
law 9403
subst 9402 9115 9094 9350 9404
= 9300 9354
= 9299 1
+ 142 8973
spec 9085 8973 9086
= 9299 1344
refl 8910
law 9411
subst 9410 2446 8973 9356 9412
subst 9407 9408 9383 9409 9413
refl 9298
law 9415
subst 9406 8910 9383 9414 9416
subst 9301 9400 9384 9405 9417
subst 9301 9384 9303 9399 9418
subst 9301 9303 9278 9382 9419
= 9296 9354
refl 9294
law 9422
subst 9421 7484 8910 2859 9423
subst 9297 9298 9278 9420 9424
+ 9094 282
+ 845 9426
= 1 9296
+ 845 282
+ 9429 9094
* 17 777
+ 9431 599
+ 9432 9310
= 9433 1
+ 282 9094
+ 845 9435
+ 599 9310
+ 9431 9437
+ 9431 1
= 9438 9439
+ 1 599
= 1503 9441
spec 15 282 2859
spec 9442 9094 9443
refl 9436
law 9445
subst 9440 9435 9426 9444 9446
+ 9432 1
+ 9431 1503
= 9448 9449
* 127 810
+ 9451 5
+ 9452 1
+ 9451 8
= 9453 9454
all 9455
spec 23 845 2859
spec 9456 282 9457
spec 9450 9094 9458
subst 9434 9436 9427 9447 9459
+ 9429 9115
+ 9432 7969
= 9462 9448
refl 9461
law 9464
subst 9463 9115 9094 9350 9465
= 9295 1
+ 282 845
spec 9442 845 9443
= 9295 1503
spec 9348 5 9349
refl 7484
law 9472
subst 9470 7483 845 9471 9473
subst 9467 9468 9429 9469 9474
subst 9421 7484 9429 9475 9423
subst 9297 9461 9430 9466 9476
subst 9297 9430 9427 9460 9477
subst 9428 9294 9427 9478 9423
+ 9426 845
+ 9310 599
+ 9481 9431
= 9482 1
+ 9094 9429
+ 9310 9439
+ 9310 1
+ 9431 9486
= 9485 9487
* 142 810
+ 9489 8
+ 9489 1
+ 5 9491
= 9490 9492
all 9493
spec 34 9094 2859
spec 9494 845 9495
spec 9488 282 9496
+ 9094 9468
+ 599 9431
+ 9310 9499
= 9500 9486
refl 9498
law 9502
subst 9501 9468 9429 9469 9503
+ 9481 1
+ 9310 1503
= 9505 9506
+ 9489 5
+ 9508 1
= 9509 9490
all 9510
spec 23 9094 2859
spec 9511 282 9512
spec 9507 845 9513
subst 9483 9498 9484 9504 9514
subst 9483 9484 9427 9497 9515
+ 9426 7483
+ 9481 9286
= 9518 9505
refl 9517
law 9520
subst 9519 7483 845 9471 9521
+ 1 9286
= 9292 9523
= 9291 1
= 9291 1503
refl 9289
law 9527
subst 9526 9115 9094 9350 9528
subst 9525 9435 9426 9444 9529
refl 9290
law 9531
subst 9524 9289 9426 9530 9532
subst 9293 9517 9480 9522 9533
subst 9293 9480 9427 9516 9534
subst 9293 9427 9294 9479 9535
subst 9293 9294 9278 9425 9536
= 9287 9523
refl 9283
law 9539
subst 9538 9282 9289 2859 9540
subst 9288 9290 9278 9537 9541
+ 9022 599
+ 845 9543
= 1 9287
+ 9543 845
* 142 777
+ 9547 606
+ 9548 9431
= 9549 1
+ 845 599
+ 9022 9551
+ 9547 9439
+ 9547 1
+ 9431 9554
= 9553 9555
* 282 810
+ 9557 8
+ 9557 1
+ 5 9559
= 9558 9560
all 9561
spec 34 9022 2859
spec 9562 845 9563
spec 9556 599 9564
+ 599 845
+ 9022 9566
+ 606 9431
+ 9547 9568
= 9569 9554
+ 1 606
= 2401 9571
spec 15 599 2859
spec 9572 845 9573
refl 9567
law 9575
subst 9570 9566 9551 9574 9576
+ 9548 1
+ 9547 2401
= 9578 9579
+ 9557 5
+ 9581 1
= 9582 9558
all 9583
spec 23 9022 2859
spec 9584 599 9585
spec 9580 845 9586
subst 9550 9567 9552 9577 9587
subst 9550 9552 9544 9565 9588
+ 9543 7483
+ 9548 9286
= 9591 9578
refl 9590
law 9593
subst 9592 7483 845 9471 9594
= 9285 1
+ 599 9022
spec 9572 9022 9573
= 9285 2401
spec 9348 127 9349
refl 9282
law 9601
subst 9599 8943 9022 9600 9602
subst 9596 9597 9543 9598 9603
subst 9538 9282 9543 9604 9540
subst 9288 9590 9546 9595 9605
subst 9288 9546 9544 9589 9606
subst 9545 9283 9544 9607 9540
+ 845 9022
+ 599 9609
+ 9431 9547
+ 606 9611
= 9612 1
+ 845 9597
+ 606 9547
+ 9431 9615
= 9616 9439
refl 9614
law 9618
subst 9617 9597 9543 9598 9619
+ 606 9439
+ 9431 2401
= 9621 9622
+ 777 8
+ 5 2680
= 9624 9625
all 9626
spec 34 599 2859
spec 9627 845 9628
spec 9623 9022 9629
subst 9613 9614 9544 9620 9630
= 9269 2401
= 9268 1
* 606 9338
+ 17 142
* 777 9635
= 9636 1
+ 7483 8943
+ 9286 9284
= 9639 1
+ 845 8943
+ 9431 9284
= 9642 9439
refl 9641
law 9644
subst 9643 8943 9022 9600 9645
+ 1 9284
= 9639 9647
refl 9638
law 9649
subst 9648 7483 845 9471 9650
subst 9640 9641 9609 9646 9651
* 777 25
+ 9286 2731
= 9653 9654
spec 9367 5 9368
spec 9655 127 9656
subst 9637 9638 9609 9652 9657
= 9268 2731
spec 8962 5 8963
refl 9275
law 9661
subst 9659 150 9338 9660 9662
subst 9633 9634 9609 9658 9663
refl 9276
law 9665
subst 9632 9275 9609 9664 9666
subst 9281 9610 9544 9631 9667
subst 9281 9544 9283 9608 9668
subst 9281 9283 9278 9542 9669
mp 9279 9280 9670
intro 9671
mp 9273 9274 9672
intro 9673
mp 9267 2859 9674
intro 9675
gen 9676
mp 8913 2859 9677
intro 9678
dne 9679
mp 9258 2859 9680
intro 9681
gen 9682
mp 8916 2859 9683
intro 9684
dne 9685
mp 9250 2859 9686
intro 9687
gen 9688
mp 2059 2859 9689
intro 9690
dne 9691
mp 9243 2859 9692
intro 9693
gen 9694
mp 2062 2859 9695
intro 9696
dne 9697
intro 9698
intro 9699
gen 9700
gen 9701
gen 9702
gen 9703
mp 2085 9236 9704
intro 9705
+ 127 161
= 1428 9707
imp 9708 89
all 9709
imp 9710 89
= 1428 161
imp 9712 89
all 9713
imp 9714 89
+ 142 5
= 1283 9716
imp 9717 89
all 9718
imp 9719 89
= 1283 142
imp 9721 89
all 9722
imp 9723 89
imp 9720 9724
imp 1287 9725
= 1554 18
imp 9727 89
all 9728
imp 9729 89
= 1554 17
imp 9731 89
all 9732
imp 9733 89
imp 9730 9734
imp 1597 9735
all 9736
spec 2040 127 2859
spec 9737 17 9738
spec 9726 163 9739
= 163 163
spec 9713 5 2859
refl 163
law 9743
mp 9741 9742 9744
intro 9745
mp 9715 9740 9746
= 341 2042
spec 9709 1 2859
= 2086 1
= 1 9707
refl 2042
law 9752
subst 9751 2042 2043 2859 9753
+ 0 2086
= 1 9755
= 9755 1
+ 0 1058
spec 3 1058 2859
= 9755 2
refl 2043
law 9761
subst 9760 341 1058 6121 9762
subst 9757 9758 1058 9759 9763
subst 9756 2043 1058 9764 9762
subst 9750 1058 2043 9765 6121
subst 9750 2043 2042 9754 9766
mp 9748 9749 9767
intro 9768
mp 9711 9747 9769
mp 2112 2859 9770
intro 9771
gen 9772
mp 2046 2859 9773
intro 9774
dne 9775
mp 345 2859 9776
intro 9777
gen 9778
mp 2049 2859 9779
intro 9780
dne 9781
intro 9782
gen 9783
gen 9784
mp 2053 9706 9785
intro 9786
= 341 3390
imp 9788 89
all 9789
imp 9790 89
= 1428 17
imp 9792 89
all 9793
imp 9794 89
= 1428 18
imp 9796 89
all 9797
imp 9798 89
imp 9799 1432
imp 9795 9800
= 1283 18
imp 9802 89
all 9803
imp 9804 89
imp 9805 1287
imp 1391 9806
all 9807
spec 2035 17 2859
spec 9808 1 9809
spec 9801 5 9810
mp 931 9811 2859
spec 3445 1 3446
subst 1432 8 13 9813 2859
mp 9791 9812 9814
intro 9815
intro 9816
gen 9817
gen 9818
gen 9819
mp 2041 9787 9820
intro 9821
= 1428 2500
imp 9823 89
all 9824
= 1283 127
imp 9826 89
all 9827
imp 9828 89
+ 3112 1
= 9830 142
imp 9831 89
all 9832
imp 9833 89
spec 102 142 2859
subst 1597 0 17 8490 9835
intro 9836
= 128 0
imp 9838 89
all 9839
imp 9840 89
spec 1943 17 2859
+ 127 142
+ 9843 1
+ 0 142
= 9844 9845
imp 9846 89
all 9847
imp 9848 89
+ 9716 1
+ 0 5
= 9850 9851
imp 9852 89
all 9853
imp 9854 89
= 143 0
imp 9856 89
all 9857
imp 9858 89
imp 9855 9859
+ 562 1
= 9861 18
imp 9862 89
all 9863
imp 9864 89
= 1344 17
imp 9866 89
all 9867
imp 9868 89
imp 9865 9869
all 9870
spec 181 17 2859
spec 9871 0 9872
spec 9860 127 9873
= 9830 9845
imp 9875 89
all 9876
imp 9877 89
= 9844 3112
imp 9879 89
all 9880
imp 9881 89
+ 142 282
+ 9883 1
= 9884 3357
imp 9885 89
all 9886
imp 9887 89
+ 3357 1
= 9889 5
imp 9890 89
all 9891
imp 9892 89
= 9884 5
imp 9894 89
all 9895
imp 9896 89
imp 9893 9897
imp 9888 9898
+ 0 127
+ 282 599
+ 9901 1
= 9902 17
imp 9903 89
all 9904
imp 9905 89
= 9902 5
imp 9907 89
all 9908
imp 9909 89
imp 123 9910
imp 9906 9911
all 9912
spec 140 3496 2859
spec 9913 2500 9914
spec 9899 9900 9915
= 3496 2500
= 9843 1
imp 9918 9897
spec 125 3496 2859
spec 9919 2500 9920
spec 8962 17 8963
refl 2500
law 9923
subst 4696 2500 3496 9922 9924
mp 9917 9921 9925
mp 9882 9916 9926
= 143 9845
imp 9928 89
all 9929
imp 9930 89
= 9889 282
imp 9932 89
all 9933
imp 9934 89
= 1344 5
imp 9936 89
all 9937
imp 9938 89
imp 9939 9893
imp 9935 9940
+ 599 282
+ 9942 1
= 9943 17
imp 9944 89
all 9945
imp 9946 89
= 9943 5
imp 9948 89
all 9949
imp 9950 89
imp 123 9951
imp 9947 9952
all 9953
spec 140 2500 2859
spec 9954 127 9955
spec 9941 9900 9956
mp 9834 9957 2859
= 127 9900
= 142 1
imp 9960 9939
spec 125 127 2859
spec 9961 9900 9962
= 1 9845
spec 3 127 2859
refl 9900
law 9966
subst 9964 9900 127 9965 9967
mp 9959 9963 9968
mp 9931 9958 9969
mp 9878 9927 9970
mp 9849 9874 9971
mp 9841 9842 9972
mp 1233 9837 9973
intro 9974
= 7905 142
imp 9976 89
all 9977
imp 9978 89
= 9830 2054
imp 9980 89
all 9981
imp 9982 89
= 9889 6906
imp 9984 89
all 9985
imp 9986 89
+ 6906 1
= 9988 5
imp 9989 89
all 9990
imp 9991 89
imp 9992 9893
imp 9987 9993
spec 9954 1428 9955
spec 9994 127 9995
= 2500 1428
= 3112 1
imp 9998 9893
spec 125 2500 2859
spec 9999 1428 10000
= 1 2054
refl 1428
law 10003
subst 10002 1428 2500 2859 10004
mp 9997 10001 10005
mp 9983 9996 10006
= 7693 142
imp 10008 89
all 10009
imp 10010 89
= 7905 6899
imp 10012 89
all 10013
imp 10014 89
= 9988 5884
imp 10016 89
all 10017
imp 10018 89
+ 5884 1
= 10020 5
imp 10021 89
all 10022
imp 10023 89
imp 10024 9992
imp 10019 10025
+ 8943 1
= 10027 17
imp 10028 89
all 10029
imp 10030 89
= 10027 5
imp 10032 89
all 10033
imp 10034 89
imp 123 10035
imp 10031 10036
all 10037
spec 140 1428 2859
spec 10038 2086 10039
spec 10026 127 10040
= 1344 282
imp 10042 89
all 10043
imp 10044 89
= 1503 599
imp 10046 89
all 10047
imp 10048 89
= 9988 6908
imp 10050 89
all 10051
imp 10052 89
imp 123 10053
imp 10049 10054
= 2401 606
imp 10056 89
all 10057
imp 10058 89
+ 9115 1
= 10060 7483
imp 10061 89
all 10062
imp 10063 89
imp 123 10064
imp 10059 10065
all 10066
= 2680 127
imp 10068 89
all 10069
imp 10070 89
+ 9286 1
= 10072 163
imp 10073 89
all 10074
imp 10075 89
imp 123 10076
imp 10071 10077
all 10078
all 10079
spec 172 142 2859
spec 10080 142 10081
spec 10067 1 10082
spec 10055 5 10083
spec 107 142 2859
mp 10045 10084 10085
imp 375 367
spec 221 5 2859
spec 10087 1 10088
mp 215 10089 2859
mp 219 10086 10090
mp 10015 10041 10091
= 2086 127
= 6899 1
imp 10094 10024
spec 125 2086 2859
spec 10095 127 10096
mp 10093 10097 2859
mp 10011 10092 10098
mp 9979 10007 10099
mp 9834 9975 10100
mp 9829 2859 10101
intro 10102
= 1554 142
imp 10104 89
all 10105
imp 10106 89
spec 10105 1 2859
= 7464 3112
+ 1 6908
= 10110 8280
= 6908 142
imp 10111 10112
+ 1 9115
= 10114 13
= 9115 5
imp 10115 10116
all 10117
spec 46 1283 2859
spec 10118 127 10119
spec 10113 142 10120
= 8608 1
+ 6899 1283
+ 5884 6908
= 10124 1
* 282 25
* 599 150
= 10127 1
= 10127 1554
refl 10126
law 10130
subst 10129 25 5 2859 10131
subst 10128 2054 3112 2859 10132
= 1 10127
* 599 128
+ 5884 1554
= 10135 10136
* 606 8
+ 7483 2446
= 10138 10139
all 10140
spec 74 282 2859
spec 10141 17 10142
spec 10137 1 10143
subst 10134 10126 10123 10144 10131
subst 10125 10126 3112 10133 10145
= 8608 10110
= 1 5884
refl 6899
law 10149
subst 10148 6899 142 2859 10150
refl 7464
law 10152
subst 10147 142 6899 10151 10153
subst 10122 10123 3112 10146 10154
mp 10109 10121 10155
mp 9826 10108 10156
intro 10157
mp 10107 2859 10158
intro 10159
gen 10160
mp 122 2859 10161
intro 10162
dne 10163
mp 9829 2859 10164
intro 10165
mp 215 10103 10166
intro 10167
dne 10168
mp 9829 2859 10169
intro 10170
gen 10171
mp 9825 2859 10172
intro 10173
dne 10174
mp 9795 2859 10175
intro 10176
gen 10177
mp 344 2859 10178
intro 10179
dne 10180
intro 10181
intro 10182
gen 10183
gen 10184
gen 10185
mp 2036 9822 10186
intro 10187
mp 2011 2859 2859
intro 10189
intro 10190
mp 2013 2859 10191
intro 10192
dne 10193
mp 371 2859 2859
intro 10195
intro 10196
mp 2010 10194 10197
intro 10198
dne 10199
mp 371 2859 10200
mp 2013 2859 8659
intro 10202
dne 10203
mp 503 2859 10204
imp 584 503
imp 455 10206
all 10207
imp 10208 89
imp 6577 10209
imp 10210 89
imp 10211 89
imp 6698 10212
mp 10211 2859 2859
intro 10214
intro 10215
mp 10213 2859 10216
intro 10217
dne 10218
mp 10208 2859 2859
intro 10220
intro 10221
mp 10210 10219 10222
intro 10223
dne 10224
spec 10207 1 10225
mp 584 10226 2859
mp 503 10227 2859
intro 10228
intro 10229
gen 10230
mp 2017 10205 10231
intro 10232
mp 2020 10201 10233
intro 10234
intro 10235
gen 10236
gen 10237
gen 10238
mp 2027 10188 10239
intro 10240
imp 1982 89
all 10242
imp 10243 89
imp 7686 89
all 10245
imp 10246 89
spec 10245 1 2859
imp 2153 7686
imp 2193 7716
all 10250
imp 7808 7742
all 10252
all 10253
spec 1986 127 2859
spec 10254 17 10255
spec 10251 5 10256
spec 10249 1 10257
mp 1959 10258 2859
mp 1982 10248 10259
intro 10260
mp 10247 2859 10261
intro 10262
gen 10263
mp 1961 2859 10264
intro 10265
dne 10266
mp 10244 2859 10267
intro 10268
gen 10269
mp 1964 8393 10270
intro 10271
dne 10272
mp 2003 2859 10273
intro 10274
= 5 5
imp 206 10276
+ 59 17
= 10278 17
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 201 10283
imp 10284 89
imp 332 10285
imp 10286 89
imp 10277 10287
imp 10288 89
spec 2001 5 2859
intro 7008
mp 10277 2859 10291
mp 10286 10292 8459
intro 10293
mp 10289 10290 10294
intro 10295
mp 2003 2859 10296
intro 10297
mp 207 10275 10298
intro 10299
dne 10300
gen 10301
gen 10302
mp 2005 10241 10303
intro 10304
mp 1970 2859 8494
mp 510 2859 8487
spec 1973 5 2859
mp 1958 2859 7823
intro 10309
dne 10310
mp 1956 10308 10311
intro 10312
mp 1975 10307 10313
intro 10314
intro 10315
mp 1979 10306 10316
intro 10317
intro 10318
gen 10319
gen 10320
gen 10321
gen 10322
mp 1987 10305 10323
intro 10324
spec 425 1 2859
mp 332 10326 2859
imp 7595 89
all 10328
imp 10329 89
imp 7608 89
all 10331
imp 10332 89
subst 1717 5 208 2859 7008
= 7 183
imp 10335 89
all 10336
imp 10337 89
+ 8185 5
= 10339 142
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10338 10344
imp 10345 89
imp 10346 89
all 10347
spec 403 1 2859
spec 402 17 10349
+ 8197 1
= 10351 282
imp 10352 89
imp 7234 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
= 7 650
imp 10362 89
all 10363
imp 10364 89
+ 655 1
= 10366 599
imp 10367 89
imp 10365 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
spec 10374 1 2859
imp 673 10341
imp 10378 89
spec 10356 5 2859
mp 673 2859 2859
mp 10340 10381 2859
intro 10382
mp 10379 10380 10383
intro 10384
mp 10358 10377 10385
intro 10386
mp 10376 2859 10387
intro 10388
gen 10389
mp 10342 2859 10390
intro 10391
dne 10392
intro 10393
mp 10343 2859 2859
intro 10395
intro 10396
mp 10345 2859 10397
intro 10398
dne 10399
mp 10343 10394 10400
intro 10401
mp 10338 2859 2859
intro 10403
intro 10404
mp 10345 2859 10405
intro 10406
dne 10407
mp 10338 10402 10408
intro 10409
mp 10346 10410 2859
mp 10361 2859 10411
intro 10412
gen 10413
mp 10348 10350 10414
intro 10415
dne 10416
subst 10333 208 5 10334 10417
mp 10330 2859 10418
intro 10419
gen 10420
mp 211 10327 10421
intro 10422
dne 10423
intro 10424
gen 10425
gen 10426
mp 1968 10325 10427
intro 10428
mp 102 2859 7015
spec 92 1 2859
mp 92 2859 10431
intro 2859
intro 10433
gen 10434
mp 1947 10432 10435
intro 10436
mp 1950 10430 10437
intro 10438
gen 10439
mp 1954 10429 10440
intro 10441
spec 229 1 2859
spec 228 0 10443
mp 1942 10444 2859
mp 112 10445 8387
intro 10446
gen 10447
mp 1944 10442 10448
intro 10449
mp 1928 2859 2859
intro 10451
intro 10452
mp 1930 2859 10453
intro 10454
dne 10455
= 0 5
spec 2901 5 2902
imp 1183 1367
imp 10459 89
imp 10460 89
imp 262 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 332
imp 770 1265
all 10471
all 10472
imp 10473 864
imp 10474 89
imp 10475 89
imp 262 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 332
all 10485
spec 1728 127 2859
= 0 127
imp 10488 89
= 2 142
imp 10490 89
all 10491
imp 10492 89
spec 3236 127 3237
spec 112 127 2859
mp 10493 10494 10495
spec 2901 127 2902
= 319 246
imp 10498 89
all 10499
imp 10500 89
imp 1828 332
imp 10501 10502
spec 8109 246 8110
spec 10503 127 10504
spec 117 51 2859
mp 10501 10505 10506
mp 1427 2859 2859
intro 10508
intro 10509
mp 1902 2859 10510
intro 10511
dne 10512
mp 1427 10507 10513
mp 447 10497 10514
subst 1897 127 0 2859 2914
mp 10488 10515 10516
intro 10517
subst 206 0 127 2859 3286
mp 1350 10518 10519
intro 10520
mp 10489 10496 10521
mp 447 10487 10522
spec 10486 17 10523
spec 10470 5 10524
mp 1093 10525 2859
mp 328 10458 10526
mp 10457 10527 7009
intro 10528
mp 1860 10456 10529
= 5 386
= 6 208
= 8192 1185
imp 10533 89
all 10534
imp 10535 89
+ 1190 282
= 17 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
imp 10544 89
imp 1183 10545
imp 10546 89
imp 10547 89
imp 262 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
= 8245 1298
imp 10557 89
all 10558
imp 10559 89
+ 1303 599
= 17 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10560 10566
imp 10567 89
imp 10568 89
imp 1295 10569
imp 10570 89
imp 10571 89
imp 262 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 2655 1897
imp 10580 10581
imp 3736 1527
all 10583
all 10584
imp 10585 5933
imp 10586 89
imp 10587 89
imp 262 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 2718 1418
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 1234 2736
imp 2729 10602
imp 10603 89
imp 10601 10604
imp 10605 89
imp 10606 89
imp 1417 10607
imp 10608 89
imp 10609 89
imp 2685 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 3374
imp 10596 10616
all 10617
imp 2628 1082
imp 10619 89
imp 10620 89
imp 262 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 3061 1418
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 1234 3076
imp 3070 10635
imp 10636 89
imp 10634 10637
imp 10638 89
imp 10639 89
imp 1417 10640
imp 10641 89
imp 10642 89
imp 3030 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 1717
imp 10629 10649
all 10650
all 10651
imp 1552 10652
spec 1788 142 2859
spec 10653 127 10654
imp 1852 3374
imp 2287 10656
all 10657
imp 10658 89
imp 1248 10659
mp 1248 2859 2859
intro 10661
intro 10662
mp 10660 2859 10663
intro 10664
dne 10665
mp 1248 10655 10666
spec 10618 17 10667
spec 10582 1 10668
mp 10556 10669 2859
mp 1922 10670 2859
subst 10532 1 127 10671 2908
subst 2194 208 386 10672 2859
intro 10673
mp 209 2859 2859
intro 10675
intro 10676
mp 1923 2859 10677
intro 10678
dne 10679
mp 209 10674 10680
intro 10681
mp 1922 2859 2859
intro 10683
intro 10684
mp 1923 2859 10685
intro 10686
dne 10687
mp 1922 10682 10688
intro 10689
mp 1924 10690 2859
mp 10531 2859 10691
intro 10692
gen 10693
mp 1926 10530 10694
intro 10695
dne 10696
intro 10697
intro 10698
intro 10699
gen 10700
gen 10701
gen 10702
gen 10703
mp 1939 10450 10704
intro 10705
mp 1888 2859 2859
intro 10707
intro 10708
mp 1890 2859 10709
intro 10710
dne 10711
spec 10503 5 10504
mp 10501 10713 10506
mp 1762 2859 2859
intro 10715
intro 10716
mp 1857 2859 10717
intro 10718
dne 10719
mp 1762 10714 10720
mp 328 10458 10721
mp 10457 10722 7009
intro 10723
mp 1860 10712 10724
= 5 246
imp 1279 1588
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 1553 1288
imp 1248 10732
imp 10733 89
imp 10731 10734
imp 10735 89
imp 10736 89
imp 1572 10737
imp 10738 89
imp 10739 89
imp 1763 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 980
spec 1850 17 2859
mp 1480 2859 2859
intro 10748
intro 10749
mp 2374 2859 10750
intro 10751
dne 10752
mp 1480 10747 10753
spec 10746 1 10754
mp 1882 10755 2859
subst 10532 1 51 10756 2908
subst 2194 208 246 10757 2859
intro 10758
mp 1883 2859 10677
intro 10760
dne 10761
mp 209 10759 10762
intro 10763
mp 1882 2859 2859
intro 10765
intro 10766
mp 1883 2859 10767
intro 10768
dne 10769
mp 1882 10764 10770
intro 10771
mp 1884 10772 2859
mp 10726 2859 10773
intro 10774
gen 10775
mp 1886 10725 10776
intro 10777
dne 10778
intro 10779
intro 10780
gen 10781
gen 10782
mp 1896 10706 10783
intro 10784
imp 1793 952
all 10786
all 10787
= 649 1798
imp 10789 89
all 10790
imp 10791 89
+ 1803 142
= 17 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10792 10798
imp 10799 89
imp 10800 89
imp 10788 10801
imp 10802 89
imp 10803 89
imp 262 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 1793 860
all 10813
all 10814
= 8192 1798
imp 10816 89
all 10817
imp 10818 89
+ 1803 282
= 17 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10819 10825
imp 10826 89
imp 10827 89
imp 10815 10828
imp 10829 89
imp 10830 89
imp 262 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 1882 980
imp 10839 10840
imp 1793 1027
all 10842
all 10843
imp 10844 10801
imp 10845 89
imp 10846 89
imp 262 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 1782 980
imp 10855 10856
all 10857
imp 1213 1082
imp 10859 89
imp 10860 89
imp 262 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 1586 1418
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 1234 1598
imp 1552 10875
imp 10876 89
imp 10874 10877
imp 10878 89
imp 10879 89
imp 1417 10880
imp 10881 89
imp 10882 89
imp 1571 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 1717
imp 10869 10889
all 10890
all 10891
imp 1480 10892
spec 1788 5 2859
spec 10893 51 10894
mp 1762 10895 2859
spec 10858 5 10896
spec 10841 1 10897
spec 1823 5 2859
mp 10812 10898 10899
mp 1847 10900 2859
intro 10901
gen 10902
intro 10903
gen 10904
mp 1851 10785 10905
intro 10906
imp 10788 1812
imp 10908 89
imp 10909 89
imp 262 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
spec 56 1 2859
s 6064
+ 10920 1
= 10921 1798
imp 10922 89
all 10923
imp 10924 89
+ 1803 6064
= 17 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10925 10931
imp 10932 89
imp 10933 89
imp 10788 10934
imp 10935 89
imp 10936 89
imp 262 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 979 10945
spec 917 1 2859
spec 916 0 10947
spec 10946 51 10948
spec 317 1 2859
mp 317 10949 10950
subst 10918 55 1 10919 10951
gen 10952
mp 1824 10907 10953
intro 10954
imp 1922 1969
imp 1414 1233
imp 1415 1233
= 52 17
imp 10959 89
imp 10469 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
= 1428 51
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 1860 10970
imp 1427 10971
imp 10972 89
imp 10965 10973
imp 10974 89
imp 10975 89
imp 10958 10976
imp 10977 89
imp 10978 89
imp 10957 10979
imp 10980 89
imp 1348 1350
imp 1233 1350
imp 1323 1418
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 1771
imp 10989 89
imp 10990 89
imp 10983 10991
imp 10992 89
imp 10993 89
imp 10982 10994
imp 10995 89
all 10581
imp 10996 10997
imp 2781 1717
all 10999
imp 1919 11000
all 11001
imp 2639 1418
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 1234 2488
imp 2387 11008
imp 11009 89
imp 11007 11010
imp 11011 89
imp 11012 89
imp 1417 11013
imp 11014 89
imp 11015 89
imp 2625 11016
imp 11017 89
imp 3061 1588
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 1553 3076
imp 3070 11024
imp 11025 89
imp 11023 11026
imp 11027 89
imp 11028 89
imp 1572 11029
imp 11030 89
imp 11031 89
imp 3030 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 1717
all 11038
imp 11018 11039
all 11040
all 11041
spec 1723 127 2859
spec 11042 5 11043
spec 11002 17 11044
spec 10998 51 11045
imp 206 1350
imp 1323 1732
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
= 1283 51
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 207 11057
imp 1248 11058
imp 11059 89
imp 11052 11060
imp 11061 89
imp 11062 89
imp 11047 11063
imp 11064 89
imp 11065 89
imp 10982 11066
imp 11067 89
imp 10469 11068
imp 1248 11069
imp 1586 1732
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
= 1554 51
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 207 11080
imp 1552 11081
imp 11082 89
imp 11075 11083
imp 11084 89
imp 11085 89
imp 1730 11086
imp 11087 89
imp 11088 89
imp 1571 11089
imp 11090 89
imp 10484 11091
imp 1552 11092
all 11093
spec 1757 127 2859
spec 11094 17 11095
spec 11070 5 11096
mp 1427 11097 2859
mp 1093 11098 2859
mp 10981 11046 11099
spec 10956 1 11100
mp 1782 11101 2859
intro 11102
intro 11103
gen 11104
gen 11105
intro 11106
gen 11107
gen 11108
mp 1789 10955 11109
intro 11110
imp 722 1828
imp 1427 11112
spec 5739 17 5740
spec 11113 51 11114
mp 1480 11115 2859
mp 1466 11116 2859
mp 5729 5730 11117
intro 11118
dne 11119
intro 11120
mp 1467 2859 11121
imp 1057 332
imp 1129 332
all 11124
spec 1728 17 2859
spec 10503 17 10504
mp 10501 11127 10506
mp 1480 11128 2859
mp 580 11126 11129
spec 11125 5 11130
spec 11123 1 11131
mp 875 11132 2859
mp 332 8451 11133
mp 2899 11134 8455
intro 11135
mp 206 11136 2859
intro 11137
dne 11138
intro 11139
mp 1730 2859 11140
imp 53 89
imp 875 11142
imp 11143 89
spec 1735 1 2859
mp 875 2859 2859
spec 53 1 2859
mp 53 11146 11147
intro 11148
mp 11144 11145 11149
intro 11150
mp 1737 2859 11151
= 17 51
= 51 17
= 51 1
imp 11155 89
imp 1828 11156
spec 204 51 2859
spec 11157 17 11158
mp 1480 11159 2859
subst 1969 17 51 2859 2972
mp 11154 11160 11161
intro 11162
spec 1646 17 2859
mp 1741 11164 2859
mp 11153 11163 11165
intro 11166
intro 11167
intro 11168
mp 1744 11152 11169
intro 11170
mp 1747 11141 11171
intro 11172
mp 1750 11122 11173
intro 11174
intro 11175
intro 11176
gen 11177
gen 11178
gen 11179
mp 1758 11111 11180
intro 11181
imp 1007 332
all 11183
imp 1726 11184
all 11185
imp 979 332
all 11187
ind 1726
imp 266 860
all 11190
all 11191
imp 11192 968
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
imp 11203 980
spec 982 5 2859
spec 11204 1 11205
mp 979 11206 2859
subst 7196 1 51 11207 8454
spec 107 51 2859
subst 332 51 1 11208 11209
intro 11210
gen 11211
mp 11188 11189 11212
= 184 1296
imp 11214 89
all 11215
imp 11216 89
imp 11217 1027
all 11218
all 11219
s 650
* 11221 5
s 11222
= 752 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 127
= 17 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
imp 11236 89
imp 11220 11237
imp 11238 89
imp 11239 89
imp 262 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
= 5 2882
imp 11249 89
imp 10469 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11248 11255
imp 880 1115
all 11257
all 11258
imp 11259 996
imp 11260 89
imp 11261 89
imp 262 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
= 5 8349
imp 11271 89
imp 1279 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11270 11277
all 11278
spec 1068 17 2859
spec 11279 5 11280
spec 11256 1 11281
mp 1007 11282 2859
mp 1059 2859 2859
intro 11284
intro 11285
mp 1061 2859 11286
intro 11287
dne 11288
subst 1717 5 1058 11289 7008
spec 339 1 2859
spec 338 127 11291
spec 10470 1 2859
mp 1057 2859 2859
intro 11294
intro 11295
mp 1061 2859 11296
intro 11297
dne 11298
mp 1057 11293 11299
mp 332 11292 11300
mp 447 11301 2859
subst 332 1058 5 11290 11302
mp 328 2859 11303
intro 11304
gen 11305
mp 1064 11283 11306
intro 11307
dne 11308
intro 11309
gen 11310
intro 11311
gen 11312
mp 11186 11213 11313
intro 11314
gen 11315
mp 1729 11182 11316
intro 11317
imp 2478 2440
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 2454
imp 11324 89
imp 11325 89
imp 2603 11326
imp 11327 89
imp 11328 89
imp 2463 11329
imp 11330 89
imp 2405 1509
imp 2399 1509
imp 3736 2424
all 11334
all 11335
imp 11336 3756
imp 11337 89
imp 11338 89
imp 262 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 2605
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 2613
imp 11353 89
imp 11354 89
imp 11333 11355
imp 11356 89
imp 11357 89
imp 11332 11358
imp 11359 89
= 17 142
imp 11360 11361
imp 11331 11362
imp 4891 6274
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
= 2731 127
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 2730 11373
imp 2729 11374
imp 11375 89
imp 11368 11376
imp 11377 89
imp 11378 89
imp 4877 11379
imp 11380 89
imp 11381 89
imp 4876 11382
imp 11383 89
imp 2747 1610
imp 11384 11385
all 11386
imp 3061 3304
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 3310 3076
imp 3070 11393
imp 11394 89
imp 11392 11395
imp 11396 89
imp 11397 89
imp 3302 11398
imp 11399 89
imp 11400 89
imp 3030 11401
imp 11402 89
imp 11403 7910
imp 4964 11404
all 11405
all 11406
= 1058 810
imp 11408 89
imp 3641 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
= 3167 127
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 3251 11419
imp 3165 11420
imp 11421 89
imp 11414 11422
imp 11423 89
imp 11424 89
imp 3627 11425
imp 11426 89
imp 11427 89
imp 3626 11428
imp 11429 89
imp 3262 1610
imp 11430 11431
all 11432
all 11433
all 11434
imp 3662 1350
imp 1292 3682
all 11437
all 11438
imp 11439 1312
imp 11440 89
imp 11441 89
imp 262 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 1543
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
= 3710 127
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 1553 11460
imp 3708 11461
imp 11462 89
imp 11455 11463
imp 11464 89
imp 11465 89
imp 1510 11466
imp 11467 89
imp 11468 89
imp 11436 11469
imp 11470 89
imp 3804 1588
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 1553 3715
imp 3708 11477
imp 11478 89
imp 11476 11479
imp 11480 89
imp 11481 89
imp 1572 11482
imp 11483 89
imp 11484 89
imp 3790 11485
imp 11486 89
imp 11487 1610
imp 11471 11488
all 11489
all 11490
all 11491
all 11492
spec 1617 282 2859
spec 11493 142 11494
spec 11435 5 11495
spec 11407 1 11496
spec 11387 127 11497
spec 11363 17 11498
mp 1609 11499 2859
mp 1570 11500 2859
mp 7649 2859 11501
intro 11502
gen 11503
mp 1715 2859 11504
intro 11505
dne 11506
intro 11507
gen 11508
intro 11509
gen 11510
gen 11511
gen 11512
gen 11513
mp 1724 11318 11514
intro 11515
mp 1707 2859 2859
intro 11517
intro 11518
mp 1709 2859 11519
intro 11520
dne 11521
= 0 51
= 319 51
imp 11524 89
all 11525
imp 11526 89
spec 2901 51 2902
spec 323 0 2859
mp 11527 11528 11529
refl 51
law 11531
subst 980 51 0 2859 11532
mp 11523 11530 11533
intro 11534
mp 1664 11522 11535
= 5 51
imp 1279 1658
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 1664 1288
imp 1248 11543
imp 11544 89
imp 11542 11545
imp 11546 89
imp 11547 89
imp 1656 11548
imp 11549 89
imp 11550 89
imp 1763 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 206
spec 1680 17 2859
spec 11557 1 11558
mp 1701 11559 2859
subst 10532 1 0 11560 2908
subst 2194 208 51 11561 2859
intro 11562
mp 1702 2859 10677
intro 11564
dne 11565
mp 209 11563 11566
intro 11567
mp 1701 2859 2859
intro 11569
intro 11570
mp 1702 2859 11571
intro 11572
dne 11573
mp 1701 11568 11574
intro 11575
mp 1703 11576 2859
mp 11537 2859 11577
intro 11578
gen 11579
mp 1705 11536 11580
intro 11581
dne 11582
intro 11583
gen 11584
gen 11585
mp 1713 11516 11586
intro 11587
= 8 51
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 1645 89
spec 1626 1 2859
spec 1625 51 11595
spec 125 1 2859
spec 124 51 11597
spec 1646 1 2859
mp 1645 11599 2859
mp 980 11598 11600
mp 11592 2859 11601
intro 11602
mp 11594 11596 11603
mp 1680 2859 11604
intro 11605
spec 1653 1 2859
spec 1652 51 11607
mp 11592 11608 2859
mp 1680 2859 11609
intro 11610
mp 11593 11606 11611
intro 11612
dne 11613
gen 11614
mp 1681 11588 11615
intro 11616
imp 1378 1863
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 1387 1288
imp 1248 11623
imp 11624 89
imp 11622 11625
imp 11626 89
imp 11627 89
imp 1351 11628
imp 11629 89
imp 11630 89
imp 1349 11631
imp 11632 89
imp 11633 1349
imp 1609 1571
all 11635
imp 11018 2625
all 11637
all 11638
spec 1501 127 2859
spec 11639 17 11640
spec 11636 5 11641
spec 11634 1 11642
mp 1444 11643 2859
mp 1414 11644 2859
mp 1415 2859 11645
intro 11646
gen 11647
mp 1621 2859 11648
intro 11649
dne 11650
intro 11651
gen 11652
intro 11653
gen 11654
gen 11655
mp 1654 11617 11656
intro 11657
spec 1640 1 2859
spec 1639 51 11659
mp 1645 11660 2859
mp 97 11661 6718
intro 11662
gen 11663
mp 1647 11658 11664
intro 11665
imp 367 2194
imp 136 11667
spec 229 5 2859
spec 11668 1 11669
imp 207 136
imp 931 11671
spec 1630 5 2859
spec 11672 1 11673
mp 927 11674 2859
mp 207 11675 2859
mp 123 11670 11676
spec 1630 1 2859
spec 1629 5 11678
mp 371 11679 2859
mp 1860 11680 2859
mp 219 11677 11681
mp 119 2859 11682
intro 11683
subst 119 0 5 7009 2859
intro 11685
= 48 17
imp 11687 89
all 11688
imp 11689 89
spec 1636 5 2859
subst 503 1 0 2859 2859
mp 11690 11691 11692
mp 1415 11686 11693
subst 7196 1 5 11694 8454
mp 119 2859 11695
intro 11696
mp 207 11684 11697
intro 11698
dne 11699
mp 119 2859 11700
intro 11701
subst 2194 0 1 8455 2859
intro 11703
spec 1636 1 2859
subst 371 5 0 2859 2859
mp 1635 11705 11706
mp 206 11704 11707
mp 119 2859 11708
intro 11709
mp 1860 11702 11710
intro 11711
dne 11712
intro 11713
intro 11714
gen 11715
gen 11716
mp 1641 11666 11717
intro 11718
spec 49 1 2859
= 1 7840
refl 48
law 11722
subst 11721 48 5 2859 11723
subst 2194 48 0 11720 11724
mp 1415 2859 11725
intro 11726
gen 11727
mp 1634 2859 11728
intro 11729
dne 11730
intro 11731
gen 11732
mp 1637 11719 11733
intro 11734
= 7588 17
imp 11736 89
all 11737
imp 11738 89
= 128 163
imp 11740 89
all 11741
imp 11742 89
= 143 161
imp 11744 89
all 11745
imp 11746 89
= 162 5
imp 11748 89
all 11749
imp 11750 89
imp 11751 722
imp 11747 11752
imp 123 9939
imp 9869 11754
all 11755
spec 140 17 2859
spec 11756 70 11757
spec 11753 5 11758
= 143 2086
imp 11760 89
all 11761
imp 11762 89
imp 332 11763
spec 362 17 2859
spec 11764 1 11765
mp 332 11766 8392
mp 11743 11759 11767
imp 8866 11751
spec 125 70 2859
spec 11769 5 11770
mp 924 11771 2859
mp 11739 11768 11772
intro 11773
= 163 341
subst 11775 1 0 2859 6686
subst 8866 7628 0 7643 11776
subst 2194 70 0 11777 8879
mp 1415 2859 11778
intro 11779
mp 207 11774 11780
mp 132 2859 11781
intro 11782
gen 11783
mp 926 2859 11784
intro 11785
dne 11786
intro 11787
intro 11788
gen 11789
gen 11790
mp 1631 11735 11791
intro 11792
imp 1414 1468
imp 1233 1468
imp 266 1115
all 11796
all 11797
imp 11798 968
imp 11799 89
imp 11800 89
imp 262 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
= 1058 127
imp 11810 89
imp 11809 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 2112 89
imp 1234 11817
imp 1427 11818
imp 11819 89
imp 11816 11820
imp 11821 89
imp 11822 89
imp 11795 11823
imp 11824 89
imp 11825 89
imp 11794 11826
imp 11827 89
imp 1348 1468
imp 1350 1468
imp 266 1265
all 11831
all 11832
imp 11833 968
imp 11834 89
imp 11835 89
imp 262 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 11844 1863
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 11625
imp 11850 89
imp 11851 89
imp 11830 11852
imp 11853 89
imp 11854 89
imp 11829 11855
imp 11856 89
imp 11857 1233
imp 1403 11858
= 1058 599
imp 11860 89
imp 11347 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
= 2446 127
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 2400 11871
imp 2387 11872
imp 11873 89
imp 11866 11874
imp 11875 89
imp 11876 89
imp 11333 11877
imp 11878 89
imp 11879 89
imp 11332 11880
imp 11881 89
imp 2639 2605
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 2613
imp 11888 89
imp 11889 89
imp 2762 11890
imp 11891 89
imp 11892 89
imp 2625 11893
imp 11894 89
imp 11895 7910
imp 11882 11896
all 11897
all 11898
all 11387
all 11900
imp 4979 1543
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 1553 4953
imp 3070 11907
imp 11908 89
imp 11906 11909
imp 11910 89
imp 11911 89
imp 1510 11912
imp 11913 89
imp 11914 89
imp 4965 11915
imp 11916 89
imp 11034 1610
imp 11917 11918
all 11919
all 11920
all 11921
all 11922
spec 1617 127 2859
spec 11923 17 11924
spec 11901 5 11925
spec 11899 1 11926
spec 1613 0 11927
spec 11859 17 11928
mp 1444 11929 2859
mp 11794 2859 8449
mp 11795 2859 8449
imp 266 1027
all 11933
all 11934
imp 11935 306
imp 11936 89
imp 11937 89
imp 262 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
* 51 17
= 11947 17
imp 11948 89
imp 11946 11949
imp 11950 89
spec 11814 51 2859
spec 317 127 2859
mp 11946 2859 11953
spec 56 17 2859
mp 11948 11954 11955
intro 11956
mp 11951 11952 11957
intro 11958
mp 11816 2859 11959
mp 11819 11960 10434
intro 11961
mp 11822 11932 11962
intro 11963
mp 11825 11931 11964
intro 11965
mp 11828 11930 11966
mp 1415 2859 11967
intro 11968
gen 11969
mp 1621 2859 11970
intro 11971
dne 11972
intro 11973
gen 11974
intro 11975
gen 11976
gen 11977
mp 1627 11793 11978
intro 11979
imp 1507 89
= 8 282
imp 11982 89
all 11983
imp 11984 89
imp 11985 9960
imp 9939 11986
spec 229 127 2859
spec 11987 5 11988
imp 1541 2287
all 11990
imp 11991 1329
imp 1329 11991
imp 11993 89
imp 11992 11994
imp 1586 1587
all 11996
imp 2478 2604
all 11998
imp 11347 2672
all 12000
imp 12001 8152
imp 8152 12001
imp 12003 89
imp 12002 12004
imp 12005 89
imp 2488 12006
imp 11999 12007
imp 2400 12008
imp 2387 12009
imp 2718 2719
all 12011
imp 4642 2704
all 12013
all 12014
imp 12015 4662
imp 12016 89
imp 12017 89
imp 262 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 2391
all 12027
= 1503 17
imp 12029 89
all 12030
imp 12031 89
imp 12028 12032
imp 12032 12028
imp 12034 89
imp 12033 12035
imp 12036 89
imp 2736 12037
imp 12012 12038
imp 2730 12039
imp 2729 12040
all 12041
imp 3061 1280
all 12043
imp 5162 3047
all 12045
all 12046
imp 12047 5182
imp 12048 89
imp 12049 89
imp 262 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 584
all 12059
= 2401 17
imp 12061 89
all 12062
imp 12063 89
imp 12060 12064
imp 12064 12060
imp 12066 89
imp 12065 12067
imp 12068 89
imp 3076 12069
imp 12044 12070
imp 1234 12071
imp 3070 12072
all 12073
all 12074
imp 3153 1280
all 12076
imp 3641 584
all 12078
imp 12079 1329
imp 1329 12079
imp 12081 89
imp 12080 12082
imp 12083 89
imp 3172 12084
imp 12077 12085
imp 1234 12086
imp 3165 12087
all 12088
all 12089
all 12090
spec 1342 282 2859
spec 12091 127 12092
spec 12075 142 12093
spec 12042 5 12094
spec 12010 1 12095
= 2401 5
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12101 7927
spec 646 282 2859
spec 12102 51 12103
mp 11981 12104 2859
mp 1552 12096 12105
mp 1553 12106 2859
imp 2621 11999
imp 2747 12012
all 12109
imp 10645 12044
all 12111
all 12112
spec 1449 282 2859
spec 12113 142 12114
spec 12110 5 12115
spec 12108 1 12116
mp 1609 12117 2859
mp 11997 12107 12118
imp 2621 2612
imp 2747 2738
all 12121
imp 10645 10636
all 12123
all 12124
spec 1454 282 2859
spec 12125 142 12126
spec 12122 5 12127
spec 12120 1 12128
mp 1609 12129 2859
mp 1552 12130 12105
mp 1553 12131 2859
mp 1598 12119 12132
mp 11992 2859 2859
intro 12134
intro 12135
mp 11995 12133 12136
intro 12137
dne 12138
imp 11360 12001
imp 2718 2391
all 12141
imp 2747 12142
all 12143
imp 3061 584
all 12145
imp 10645 12146
all 12147
all 12148
spec 1461 282 2859
spec 12149 142 12150
spec 12144 127 12151
spec 12140 17 12152
mp 1570 12153 2859
mp 11991 12139 12154
mp 1329 11989 12155
imp 1586 2287
all 12157
imp 12158 7134
imp 7134 12158
imp 12160 89
imp 12159 12161
imp 1541 1542
all 12163
imp 11347 2604
all 12165
imp 2478 2672
all 12167
imp 12168 8148
imp 8148 12168
imp 12170 89
imp 12169 12171
imp 12172 89
imp 2488 12173
imp 12166 12174
imp 2400 12175
imp 2387 12176
imp 4891 2391
all 12178
imp 12179 1329
imp 1329 12179
imp 12181 89
imp 12180 12182
imp 12183 89
imp 2736 12184
imp 12012 12185
imp 2730 12186
imp 2729 12187
all 12188
imp 4941 584
all 12190
imp 12191 9869
imp 9869 12191
imp 12193 89
imp 12192 12194
imp 12195 89
imp 3076 12196
imp 12044 12197
imp 1234 12198
imp 3070 12199
all 12200
all 12201
spec 12091 5 12092
spec 12202 142 12203
spec 12189 127 12204
spec 12177 17 12205
mp 1552 12206 12105
mp 1553 12207 2859
imp 11360 12166
spec 12110 127 12115
spec 12209 17 12210
mp 1570 12211 2859
mp 12164 12208 12212
imp 11360 2612
spec 12122 127 12127
spec 12214 17 12215
mp 1570 12216 2859
mp 1552 12217 12105
mp 1553 12218 2859
mp 1559 12213 12219
mp 12159 2859 2859
intro 12221
intro 12222
mp 12162 12220 12223
intro 12224
dne 12225
imp 2621 12168
spec 12144 5 12151
spec 12227 1 12228
mp 1609 12229 2859
mp 12158 12226 12230
mp 7134 12156 12231
mp 1610 2859 12232
intro 12233
imp 1586 1471
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 1481 1598
imp 1552 12240
imp 12241 89
imp 12239 12242
imp 12243 89
imp 12244 89
imp 1469 12245
imp 12246 89
imp 12247 89
imp 1571 12248
imp 12249 89
imp 1468 1233
imp 2478 1471
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 1481 2488
imp 2387 12257
imp 12258 89
imp 12256 12259
imp 12260 89
imp 12261 89
imp 12251 12262
imp 12263 89
imp 12264 89
imp 2463 12265
imp 12266 89
imp 12267 1233
imp 2718 1471
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 1481 2736
imp 2729 12274
imp 12275 89
imp 12273 12276
imp 12277 89
imp 12278 89
imp 1469 12279
imp 12280 89
imp 12281 89
imp 2685 12282
imp 12283 89
imp 12284 1415
all 12285
spec 1496 282 2859
spec 12286 5 12287
spec 12268 1 12288
imp 206 1233
= 1379 5
imp 12291 89
imp 2478 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 207 2451
imp 2387 12298
imp 12299 89
imp 12297 12300
imp 12301 89
imp 12302 89
imp 12290 12303
imp 12304 89
imp 12305 89
imp 2463 12306
imp 12307 89
subst 12308 142 0 2859 2859
mp 12250 12289 12309
subst 1717 5 0 12310 7008
imp 1468 1350
imp 7006 89
imp 1541 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 1481 1559
imp 1552 12319
imp 12320 89
imp 12318 12321
imp 12322 89
imp 12323 89
imp 12312 12324
imp 12325 89
imp 12326 89
imp 1508 12327
imp 12328 89
imp 1468 1509
imp 11347 1471
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 12335 12259
imp 12336 89
imp 12337 89
imp 12330 12338
imp 12339 89
imp 12340 89
imp 11332 12341
imp 12342 89
imp 12343 1509
spec 12286 127 12287
spec 12344 17 12345
imp 206 1509
= 2882 5
imp 12348 89
imp 11347 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
= 2446 142
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 207 12359
imp 2387 12360
imp 12361 89
imp 12354 12362
imp 12363 89
imp 12364 89
imp 12347 12365
imp 12366 89
imp 12367 89
imp 11332 12368
imp 12369 89
subst 12370 142 0 2859 2859
mp 12329 12346 12371
subst 9960 0 5 12311 12372
mp 1610 2859 12373
intro 12374
mp 1553 12234 12375
intro 12376
dne 12377
mp 1610 2859 12378
intro 12379
imp 2621 2463
imp 2747 2685
all 12382
imp 10645 3030
all 12384
all 12385
spec 1501 282 2859
spec 12386 142 12387
spec 12383 5 12388
spec 12381 1 12389
mp 1609 12390 2859
mp 1507 12391 2859
subst 1717 5 0 12392 7008
imp 11360 11332
spec 12383 127 12388
spec 12394 17 12395
mp 1570 12396 2859
mp 1507 12397 2859
subst 9960 0 5 12393 12398
mp 1610 2859 12399
intro 12400
mp 11981 12380 12401
intro 12402
dne 12403
intro 12404
intro 12405
gen 12406
gen 12407
gen 12408
gen 12409
gen 12410
gen 12411
mp 1618 11980 12412
intro 12413
mp 1414 2859 2859
intro 12415
mp 1435 2859 2859
intro 12417
intro 12418
mp 1437 2859 12419
intro 12420
dne 12421
mp 1435 12416 12422
intro 12423
mp 1423 2859 2859
intro 12425
intro 12426
mp 1437 2859 12427
intro 12428
dne 12429
mp 1423 12424 12430
intro 12431
mp 1438 2859 2859
intro 12433
intro 12434
mp 1440 2859 12435
intro 12436
dne 12437
mp 1438 12432 12438
intro 12439
mp 1417 2859 2859
intro 12441
intro 12442
mp 1440 2859 12443
intro 12444
dne 12445
mp 1417 12440 12446
intro 12447
mp 1441 2859 2859
intro 12449
intro 12450
mp 1443 2859 12451
intro 12452
dne 12453
mp 1441 12448 12454
intro 12455
mp 1416 2859 2859
intro 12457
intro 12458
mp 1443 2859 12459
intro 12460
dne 12461
mp 1416 12456 12462
intro 12463
mp 1444 12464 2859
intro 12465
intro 12466
gen 12467
gen 12468
gen 12469
gen 12470
mp 1502 12414 12471
intro 12472
mp 1468 2859 3286
intro 12474
mp 1484 2859 2859
intro 12476
intro 12477
mp 1486 2859 12478
intro 12479
dne 12480
mp 1484 12475 12481
intro 12482
mp 1476 2859 2859
intro 12484
intro 12485
mp 1486 2859 12486
intro 12487
dne 12488
mp 1476 12483 12489
intro 12490
mp 1487 2859 2859
intro 12492
intro 12493
mp 1489 2859 12494
intro 12495
dne 12496
mp 1487 12491 12497
intro 12498
mp 1469 2859 2859
intro 12500
intro 12501
mp 1489 2859 12502
intro 12503
dne 12504
mp 1469 12499 12505
intro 12506
mp 1490 2859 2859
intro 12508
intro 12509
mp 1492 2859 12510
intro 12511
dne 12512
mp 1490 12507 12513
intro 12514
mp 1467 2859 2859
intro 12516
intro 12517
mp 1492 2859 12518
intro 12519
dne 12520
mp 1467 12515 12521
intro 12522
mp 1493 12523 2859
intro 12524
gen 12525
gen 12526
gen 12527
mp 1497 12473 12528
intro 12529
spec 582 5 2859
imp 1378 1380
imp 1570 12532
imp 11347 2440
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 2454
imp 12539 89
imp 12540 89
imp 11333 12541
imp 12542 89
imp 12543 89
imp 11332 12544
imp 12545 89
imp 1541 1587
imp 12546 12547
all 12548
imp 2686 1233
imp 4619 4893
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 4906
imp 12556 89
imp 12557 89
imp 12550 12558
imp 12559 89
imp 12560 89
imp 4605 12561
imp 12562 89
imp 2639 2604
imp 12563 12564
all 12565
all 12566
imp 3029 1233
imp 1180 3047
all 12569
all 12570
imp 12571 1367
imp 12572 89
imp 12573 89
imp 262 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 1381
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
= 3071 17
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 1387 12592
imp 3070 12593
imp 12594 89
imp 12587 12595
imp 12596 89
imp 12597 89
imp 1351 12598
imp 12599 89
imp 12600 89
imp 12568 12601
imp 12602 89
imp 2718 1280
imp 12603 12604
all 12605
all 12606
all 12607
spec 1409 142 2859
spec 12608 127 12609
spec 12567 17 12610
spec 12549 5 12611
spec 12533 1 12612
mp 1403 12613 2859
mp 1224 12614 2859
mp 1280 12531 12615
intro 12616
intro 12617
gen 12618
intro 12619
gen 12620
gen 12621
gen 12622
gen 12623
mp 1462 12530 12624
intro 12625
mp 1234 10508 2859
intro 12627
mp 1435 12628 12422
intro 12629
mp 1423 12630 12430
intro 12631
mp 1438 12632 12438
intro 12633
mp 1417 12634 12446
intro 12635
mp 1441 12636 12454
intro 12637
mp 1416 12638 12462
intro 12639
mp 1444 12640 2859
intro 12641
intro 12642
intro 12643
gen 12644
gen 12645
gen 12646
gen 12647
mp 1455 12626 12648
intro 12649
intro 12615
gen 12651
intro 12652
gen 12653
gen 12654
gen 12655
gen 12656
mp 1450 12650 12657
intro 12658
= 6069 142
imp 1354 1199
imp 12661 89
imp 12662 89
imp 262 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
= 649 1298
imp 12672 89
all 12673
imp 12674 89
+ 1303 142
= 17 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12675 12681
imp 12682 89
imp 12683 89
imp 1530 12684
imp 12685 89
imp 12686 89
imp 262 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 1541 119
imp 12695 12696
imp 11336 5933
imp 12698 89
imp 12699 89
imp 262 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 11347 119
imp 12708 12709
all 12710
imp 2707 1082
imp 12712 89
imp 12713 89
imp 262 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 2718 119
imp 12722 12723
all 12724
all 12725
spec 1098 282 2859
spec 12726 127 12727
spec 12711 1 12728
spec 12697 5 12729
mp 1378 12730 2859
mp 12671 12731 2859
subst 1542 1 5 12732 2859
intro 12733
mp 1380 2859 2859
intro 12735
intro 12736
mp 1382 2859 12737
intro 12738
dne 12739
mp 1380 12734 12740
intro 12741
mp 1378 2859 2859
intro 12743
intro 12744
mp 1382 2859 12745
intro 12746
dne 12747
mp 1378 12742 12748
intro 12749
mp 1383 12750 2859
mp 12660 2859 12751
intro 12752
gen 12753
mp 1385 2859 12754
intro 12755
dne 12756
intro 12757
mp 1394 2859 2859
intro 12759
intro 12760
mp 1396 2859 12761
intro 12762
dne 12763
mp 1394 12758 12764
intro 12765
mp 1386 2859 2859
intro 12767
intro 12768
mp 1396 2859 12769
intro 12770
dne 12771
mp 1386 12766 12772
intro 12773
mp 1397 2859 2859
intro 12775
intro 12776
mp 1399 2859 12777
intro 12778
dne 12779
mp 1397 12774 12780
intro 12781
mp 1351 2859 2859
intro 12783
intro 12784
mp 1399 2859 12785
intro 12786
dne 12787
mp 1351 12782 12788
intro 12789
mp 1400 2859 2859
intro 12791
intro 12792
mp 1402 2859 12793
intro 12794
dne 12795
mp 1400 12790 12796
intro 12797
mp 1349 2859 2859
intro 12799
intro 12800
mp 1402 2859 12801
intro 12802
dne 12803
mp 1349 12798 12804
intro 12805
mp 1403 12806 2859
intro 12807
intro 12808
gen 12809
gen 12810
gen 12811
gen 12812
gen 12813
mp 1410 12659 12814
intro 12815
imp 1279 89
all 12817
imp 770 1527
all 12819
all 12820
imp 12821 864
imp 12822 89
imp 12823 89
imp 262 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
spec 922 142 2859
spec 12835 5 12836
imp 10585 3756
imp 12838 89
imp 12839 89
imp 262 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 770 2424
all 12851
all 12852
imp 12853 864
imp 12854 89
imp 12855 89
imp 262 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
spec 922 282 2859
spec 12867 142 12868
= 9145 282
imp 12870 89
all 12871
imp 12872 89
= 9145 2307
imp 12874 89
all 12875
imp 12876 89
* 9310 1
= 12878 163
imp 12879 89
all 12880
imp 12881 89
imp 12882 2735
imp 1234 12883
* 161 1
= 12885 2086
imp 12886 89
all 12887
imp 12888 89
imp 12889 927
imp 1387 12890
all 12891
spec 1243 5 2859
spec 12892 599 12893
spec 12884 17 12894
subst 7005 6069 142 2859 7013
subst 8161 6069 0 7011 12896
mp 1509 2859 12897
intro 12898
mp 1860 12895 12899
= 12878 5
imp 12901 89
all 12902
imp 12903 89
subst 12904 142 6069 12896 2859
mp 12877 12900 12905
mp 11870 2859 12906
intro 12907
= 9145 5
imp 12909 89
all 12910
imp 12911 89
= 12878 17
imp 12913 89
all 12914
imp 12915 89
imp 927 12904
imp 12916 12917
* 9489 1
= 12919 17
imp 12920 89
all 12921
imp 12922 89
= 12919 5
imp 12924 89
all 12925
imp 12926 89
imp 927 12927
imp 12923 12928
all 12929
spec 935 937 2859
spec 12930 1 12931
spec 12918 142 12932
= 184 3740
imp 12934 89
all 12935
imp 12936 89
imp 12937 1527
all 12938
all 12939
s 9489
+ 12941 1
s 876
* 12943 5
s 12944
= 12942 12945
imp 12946 89
all 12947
imp 12948 89
* 1 12945
+ 12950 9489
= 17 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12949 12956
imp 12957 89
imp 12958 89
imp 12940 12959
imp 12960 89
imp 12961 89
imp 262 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
= 649 599
imp 12971 89
all 12972
imp 12973 89
= 8192 606
imp 12975 89
all 12976
imp 12977 89
= 184 4646
imp 12979 89
all 12980
imp 12981 89
imp 12982 2424
all 12983
all 12984
* 282 1249
s 12986
+ 12987 1
s 1296
* 12989 5
s 12990
= 12988 12991
imp 12992 89
all 12993
imp 12994 89
* 1 12991
+ 12996 12986
= 17 12997
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
imp 12995 13002
imp 13003 89
imp 13004 89
imp 12985 13005
imp 13006 89
imp 13007 89
imp 262 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 4642 2424
all 13017
all 13018
imp 13019 4662
imp 13020 89
imp 13021 89
imp 262 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 12904
imp 13016 13031
imp 12978 13032
= 8245 777
imp 13034 89
all 13035
imp 13036 89
= 184 5166
imp 13038 89
all 13039
imp 13040 89
imp 13041 2704
all 13042
all 13043
s 3740
* 13045 5
s 13046
= 649 13047
imp 13048 89
all 13049
imp 13050 89
* 1 13047
+ 13052 142
= 17 13053
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 13051 13058
imp 13059 89
imp 13060 89
imp 13044 13061
imp 13062 89
imp 13063 89
imp 262 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 5162 2704
all 13073
all 13074
imp 13075 5182
imp 13076 89
imp 13077 89
imp 262 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 13086 927
imp 13072 13087
imp 13037 13088
all 13089
= 8258 127
imp 13091 89
all 13092
imp 13093 89
s 1511
= 184 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 3047
all 13100
all 13101
s 4646
* 13103 5
s 13104
= 649 13105
imp 13106 89
all 13107
imp 13108 89
* 1 13105
+ 13110 142
= 17 13111
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 13109 13116
imp 13117 89
imp 13118 89
imp 13102 13119
imp 13120 89
imp 13121 89
imp 262 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 3061 927
imp 13130 13131
imp 13094 13132
all 13133
all 13134
imp 3598 1199
imp 13136 89
imp 13137 89
imp 262 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 3153 927
imp 13146 13147
imp 147 13148
all 13149
all 13150
all 13151
spec 1231 599 2859
spec 13152 386 13153
spec 13135 282 13154
spec 13090 937 13155
spec 13033 1 13156
= 1503 142
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
spec 12102 127 12103
mp 13162 13163 2859
mp 12974 13157 13164
imp 1180 1527
all 13166
all 13167
imp 13168 1199
imp 13169 89
imp 13170 89
imp 262 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
* 127 1249
s 13180
+ 13181 1
= 13182 12991
imp 13183 89
all 13184
imp 13185 89
+ 12996 13180
= 17 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13186 13192
imp 13193 89
imp 13194 89
imp 12985 13195
imp 13196 89
imp 13197 89
imp 262 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 2438 13206
imp 770 2704
all 13208
all 13209
imp 13210 864
imp 13211 89
imp 13212 89
imp 262 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 880 2704
all 13222
all 13223
* 127 1511
s 13225
+ 13226 1
= 13227 889
imp 13228 89
all 13229
imp 13230 89
+ 894 13225
= 17 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13231 13237
imp 13238 89
imp 13239 89
imp 13224 13240
imp 13241 89
imp 13242 89
imp 262 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13221 13251
all 13252
spec 917 599 2859
spec 13253 127 13254
spec 13207 5 13255
mp 13179 13256 2859
mp 12970 13165 13257
mp 12848 13258 2859
mp 12912 12933 13259
imp 13030 2287
spec 13261 1 2859
mp 12848 13262 2859
mp 455 13260 13263
mp 12873 12908 13264
intro 13265
imp 2438 1542
spec 13267 5 2859
mp 13179 13268 2859
mp 12660 13266 13269
mp 89 2859 13270
intro 13271
gen 13272
mp 12850 12869 13273
intro 13274
dne 13275
mp 89 2859 13276
intro 13277
gen 13278
mp 12818 12837 13279
intro 13280
dne 13281
intro 13282
dne 13283
intro 13284
mp 1330 2859 13285
imp 13168 1367
imp 13287 89
imp 13288 89
imp 262 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
all 13298
spec 12867 17 12868
imp 927 1432
imp 9795 13301
all 13302
spec 935 5 2859
spec 13303 1 13304
spec 933 142 13305
= 2401 282
imp 13307 89
all 13308
imp 13309 89
= 8192 4648
imp 13311 89
all 13312
imp 13313 89
+ 4653 282
= 17 13315
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 13314 13320
imp 13321 89
imp 13322 89
imp 13019 13323
imp 13324 89
imp 13325 89
imp 262 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 2438 931
imp 13334 13335
imp 13310 13336
= 2680 599
imp 13338 89
all 13339
imp 13340 89
= 649 5168
imp 13342 89
all 13343
imp 13344 89
+ 5173 142
= 17 13346
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 13345 13351
imp 13352 89
imp 13353 89
imp 13075 13354
imp 13355 89
imp 13356 89
imp 262 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 5920 3756
imp 13366 89
imp 13367 89
imp 262 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 927
imp 13365 13377
imp 13341 13378
all 13379
= 3025 127
imp 13381 89
all 13382
imp 13383 89
= 184 2688
imp 13385 89
all 13386
imp 13387 89
imp 13388 3047
all 13389
all 13390
* 13095 5
s 13392
= 649 13393
imp 13394 89
all 13395
imp 13396 89
* 1 13393
+ 13398 142
= 17 13399
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 13397 13404
imp 13405 89
imp 13406 89
imp 13391 13407
imp 13408 89
imp 13409 89
imp 262 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13418 13131
imp 13384 13419
all 13420
all 13421
spec 13152 282 13153
spec 13422 127 13423
spec 13380 5 13424
spec 13337 1 13425
mp 13161 13426 2859
mp 10596 13427 2859
mp 13297 13428 2859
mp 927 13306 13429
spec 453 17 2859
spec 13267 1 2859
mp 13297 13432 2859
mp 1380 13431 13433
intro 13434
mp 455 13430 13435
mp 8607 2859 13436
intro 13437
gen 13438
mp 13299 13300 13439
intro 13440
dne 13441
intro 13442
gen 13443
intro 13444
mp 1331 13286 13445
intro 13446
intro 13447
intro 13448
intro 13449
intro 13450
gen 13451
gen 13452
gen 13453
gen 13454
gen 13455
mp 1343 12816 13456
intro 13457
spec 343 1 2859
all 3326
spec 213 127 2859
mp 1387 13461 2859
= 163 17
* 163 208
= 13464 235
* 161 208
* 127 208
= 13466 13467
= 161 127
imp 13468 13469
* 1138 208
= 13471 236
= 1138 5
imp 13472 13473
all 13474
spec 244 163 2859
spec 13475 17 13476
spec 13470 1 13477
= 12885 341
* 161 282
= 13480 1
* 2503 17
= 13482 1
= 1283 8349
spec 66 142 2859
spec 13484 17 13485
subst 13483 161 2302 13486 2859
= 1 13482
* 6832 17
= 13489 1
* 142 2297
= 13491 1
* 6043 142
spec 6145 142 6146
= 13480 8349
spec 6105 5 6106
refl 7064
law 13497
subst 13495 163 6043 13496 13498
= 1 13480
* 142 70
= 12885 13501
spec 6132 5 6133
spec 13502 142 13503
subst 13500 7064 7055 13504 13498
subst 13492 7064 13493 13499 13505
subst 13492 13493 6065 13494 13506
* 142 6899
= 13508 1428
spec 13484 5 13485
refl 7078
law 13511
subst 13509 2086 6112 13510 13512
* 6832 1
* 142 1283
= 13514 13515
spec 6132 142 6133
spec 13516 5 13517
subst 13490 7078 7055 13513 13518
subst 13490 7055 6065 13507 13519
= 13482 1379
spec 13484 127 13485
refl 7038
law 13523
subst 13521 2179 6064 13522 13524
subst 13483 7052 6065 13520 13525
subst 13488 7038 6065 13526 13524
subst 13481 13493 6065 13494 13499
subst 13481 6065 7038 13527 13528
subst 13481 7038 2302 13487 13529
subst 13479 142 208 2859 13530
mp 13465 13478 13531
mp 13463 2859 13532
intro 13533
gen 13534
mp 13460 13462 13535
intro 13536
dne 13537
mp 924 13459 13538
intro 13539
mp 345 2859 13540
intro 13541
gen 13542
mp 1238 2859 13543
intro 13544
dne 13545
intro 13546
intro 13547
gen 13548
gen 13549
gen 13550
mp 1244 13458 13551
intro 13552
spec 12867 1 12868
= 8192 1298
imp 13555 89
all 13556
imp 13557 89
+ 1303 282
= 17 13559
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13558 13564
imp 13565 89
imp 13566 89
imp 1530 13567
imp 13568 89
imp 13569 89
imp 262 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
= 5886 1298
imp 13579 89
all 13580
imp 13581 89
+ 1303 5884
= 17 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13582 13588
imp 13589 89
imp 13590 89
imp 1530 13591
imp 13592 89
imp 13593 89
imp 262 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
* 606 142
s 13603
+ 13604 1
= 13605 3742
imp 13606 89
all 13607
imp 13608 89
+ 3747 13603
= 17 13610
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 13609 13615
imp 13616 89
imp 13617 89
imp 11336 13618
imp 13619 89
imp 13620 89
imp 262 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 11347 9750
imp 13629 13630
= 649 4648
imp 13632 89
all 13633
imp 13634 89
+ 4653 142
= 17 13636
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
imp 13635 13641
imp 13642 89
imp 13643 89
imp 12015 13644
imp 13645 89
imp 13646 89
imp 262 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 12026 119
imp 13655 13656
all 13657
imp 3050 1082
imp 13659 89
imp 13660 89
imp 262 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 3061 119
imp 13669 13670
all 13671
all 13672
spec 1098 599 2859
spec 13673 142 13674
spec 13658 341 13675
spec 13631 17 13676
imp 598 2424
all 13678
all 13679
s 8197
= 13605 13681
imp 13682 89
all 13683
imp 13684 89
* 1 13681
+ 13686 13603
= 17 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13685 13692
imp 13693 89
imp 13694 89
imp 13680 13695
imp 13696 89
imp 13697 89
imp 262 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
+ 1511 606
= 184 13707
imp 13708 89
all 13709
imp 13710 89
imp 13711 2424
all 13712
all 13713
s 8943
+ 13715 1
+ 810 282
s 13717
* 13718 5
s 13719
= 13716 13720
imp 13721 89
all 13722
imp 13723 89
* 1 13720
+ 13725 8943
= 17 13726
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 13724 13731
imp 13732 89
imp 13733 89
imp 13714 13734
imp 13735 89
imp 13736 89
imp 262 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 2639 13745
imp 5880 2704
all 13747
all 13748
s 7969
+ 13750 1
= 13751 5890
imp 13752 89
all 13753
imp 13754 89
+ 5895 7969
= 17 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 13755 13761
imp 13762 89
imp 13763 89
imp 13749 13764
imp 13765 89
imp 13766 89
imp 262 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13221 13775
all 13776
= 8245 3742
imp 13778 89
all 13779
imp 13780 89
+ 3747 599
= 17 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13781 13787
imp 13788 89
imp 13789 89
imp 10585 13790
imp 13791 89
imp 13792 89
imp 262 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 770 3047
all 13802
all 13803
imp 13804 864
imp 13805 89
imp 13806 89
imp 262 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 5963 3047
all 13816
all 13817
imp 13818 5984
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
imp 13815 13829
all 13830
all 13831
imp 13030 13832
imp 1134 3139
all 13834
all 13835
imp 13836 1158
imp 13837 89
imp 13838 89
imp 262 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 5875 13847
all 13848
all 13849
imp 13221 13850
all 13851
spec 1175 599 2859
spec 13852 282 13853
spec 13833 127 13854
mp 13801 13855 2859
spec 13777 5 13856
spec 13746 1 13857
mp 12832 13858 2859
subst 13706 562 142 2859 13859
mp 13602 13677 13860
mp 13578 13861 2859
= 341 341
= 1428 2086
imp 13864 89
spec 13865 1 2859
mp 13863 13866 6962
intro 13867
subst 1287 341 17 13862 13868
mp 2112 2859 13869
intro 13870
gen 13871
mp 12834 13554 13872
intro 13873
dne 13874
mp 345 2859 13875
intro 13876
gen 13877
mp 146 2859 13878
intro 13879
dne 13880
intro 13881
intro 13882
intro 13883
gen 13884
gen 13885
gen 13886
gen 13887
gen 13888
mp 1232 13553 13889
intro 13890
+ 777 876
= 184 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 1115
all 13897
all 13898
+ 599 648
s 13900
* 13901 5
s 13902
= 1140 13903
imp 13904 89
all 13905
imp 13906 89
* 1 13903
+ 13908 1138
= 17 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13907 13914
imp 13915 89
imp 13916 89
imp 13899 13917
imp 13918 89
imp 13919 89
imp 262 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 11270 13928
all 13929
imp 1171 13930
all 13931
imp 11935 968
imp 13933 89
imp 13934 89
imp 262 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
+ 606 0
= 184 13944
imp 13945 89
all 13946
imp 13947 89
imp 13948 1027
all 13949
all 13950
+ 282 0
s 13952
* 13953 5
s 13954
= 5806 13955
imp 13956 89
all 13957
imp 13958 89
* 1 13955
+ 13960 2179
= 17 13961
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 13959 13966
imp 13967 89
imp 13968 89
imp 13951 13969
imp 13970 89
imp 13971 89
imp 262 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13943 13980
all 13981
ind 1171
+ 777 0
= 184 13984
imp 13985 89
all 13986
imp 13987 89
imp 13988 1115
all 13989
all 13990
+ 599 0
s 13992
* 13993 5
s 13994
= 752 13995
imp 13996 89
all 13997
imp 13998 89
* 1 13995
+ 14000 127
= 17 14001
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 13999 14006
imp 14007 89
imp 14008 89
imp 13991 14009
imp 14010 89
imp 14011 89
imp 262 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
= 1 69
imp 11809 980
spec 982 127 2859
spec 14022 1 14023
mp 13943 14024 2859
subst 7196 1 51 14025 8454
spec 53 5 2859
subst 7172 51 1 14026 14027
refl 59
law 14029
subst 14021 59 5 14028 14030
imp 598 1115
all 14032
all 14033
= 8192 13681
imp 14035 89
all 14036
imp 14037 89
+ 13686 282
= 17 14039
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 14038 14044
imp 14045 89
imp 14046 89
imp 14034 14047
imp 14048 89
imp 14049 89
imp 262 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
= 1 3476
refl 3453
law 14060
subst 14059 3453 17 3480 14061
subst 14058 17 3453 14062 2859
subst 14020 5 59 14031 14063
intro 14064
gen 14065
mp 13982 13983 14066
imp 11217 1265
all 14068
all 14069
imp 14070 11237
imp 14071 89
imp 14072 89
imp 262 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
= 5 8980
imp 14082 89
imp 13297 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14081 14088
imp 880 1527
all 14090
all 14091
imp 14092 996
imp 14093 89
imp 14094 89
imp 262 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
= 5 8973
imp 14104 89
imp 2639 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14103 14110
all 14111
spec 1068 142 2859
spec 14112 5 14113
spec 14089 1 14114
mp 11270 14115 2859
+ 810 1296
= 184 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 1265
all 14122
all 14123
* 599 142
s 14125
+ 14126 1
+ 606 650
s 14128
* 14129 5
s 14130
= 14127 14131
imp 14132 89
all 14133
imp 14134 89
* 1 14131
+ 14136 14125
= 17 14137
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 14135 14142
imp 14143 89
imp 14144 89
imp 14124 14145
imp 14146 89
imp 14147 89
imp 262 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
+ 1249 3740
= 184 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 1527
all 14162
all 14163
s 13892
* 14165 5
s 14166
= 752 14167
imp 14168 89
all 14169
imp 14170 89
* 1 14167
+ 14172 127
= 17 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 14171 14178
imp 14179 89
imp 14180 89
imp 14164 14181
imp 14182 89
imp 14183 89
imp 262 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
* 341 282
* 2086 599
= 14194 1
* 127 8349
* 142 937
= 14197 1428
subst 1717 5 8349 2859 7008
refl 14196
law 14200
subst 14198 8349 5 14199 14201
* 1 884
= 1 14197
= 14197 1
* 1058 282
spec 6115 282 6116
= 14194 8980
refl 14193
law 14209
subst 14208 341 1058 6121 14210
= 1 14194
spec 6128 282 6134
subst 14212 14193 14196 14213 14210
subst 14205 14193 14206 14211 14214
subst 14205 14206 14203 14207 14215
subst 14204 14196 14203 14216 14201
subst 14195 14206 14203 14207 14211
subst 14195 14203 14196 14217 14218
subst 14195 14196 163 14202 14219
imp 598 1527
all 14221
all 14222
* 13603 810
s 14224
+ 14225 1
= 14226 13681
imp 14227 89
all 14228
imp 14229 89
+ 13686 14224
= 17 14231
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
imp 14230 14236
imp 14237 89
imp 14238 89
imp 14223 14239
imp 14240 89
imp 14241 89
imp 262 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
s 148
+ 142 183
+ 282 127
s 14253
= 14254 1
+ 51 9635
+ 282 386
= 1 14257
= 14257 1
+ 142 3394
+ 282 3397
= 14261 1
+ 51 148
+ 51 14253
= 14264 319
spec 9085 17 9086
refl 14263
law 14267
subst 14265 148 9635 14266 14268
+ 282 319
+ 51 1344
= 14270 14271
spec 9330 51 9331
spec 14272 17 14273
subst 14262 14263 14256 14269 14274
= 14257 1344
refl 14252
law 14277
subst 14276 183 3394 3490 14278
subst 14259 14260 14256 14275 14279
subst 14258 14252 14256 14280 14278
+ 9635 51
+ 127 282
+ 14283 51
= 14284 1
+ 51 142
+ 17 14286
spec 3418 142 3424
+ 142 51
+ 17 14289
+ 282 51
+ 127 14291
= 14292 128
spec 9085 51 9086
refl 14290
law 14295
subst 14293 14289 14286 14294 14296
+ 14283 1
+ 127 1344
= 14298 14299
= 9850 3419
all 14301
spec 23 17 2859
spec 14302 142 14303
spec 14300 51 14304
subst 14285 14290 14287 14297 14305
subst 14285 14287 14256 14288 14306
s 9635
= 1 14284
+ 9635 0
s 14310
+ 14283 0
s 14312
= 14313 208
add0 9635
law 14315
refl 14311
law 14317
subst 14314 14310 9635 14316 14318
addS 9635 0
law 14320
subst 14285 14311 14308 14319 14321
refl 14282
law 14323
subst 14309 14282 14308 14322 14324
= 14254 208
refl 14251
law 14327
subst 14326 148 9635 14266 14328
subst 14255 14308 14282 14325 14329
subst 14255 14282 14256 14307 14330
subst 14255 14256 14252 14281 14331
+ 810 606
= 184 14333
imp 14334 89
all 14335
imp 14336 89
imp 14337 1265
all 14338
all 14339
+ 606 282
s 14341
* 14342 5
s 14343
= 5886 14344
imp 14345 89
all 14346
imp 14347 89
* 1 14344
+ 14349 5884
= 17 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14348 14355
imp 14356 89
imp 14357 89
imp 14340 14358
imp 14359 89
imp 14360 89
imp 262 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
+ 1249 777
= 184 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 1527
all 14375
all 14376
s 1130
* 14378 5
s 14379
= 752 14380
imp 14381 89
all 14382
imp 14383 89
* 1 14380
+ 14385 127
= 17 14386
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14384 14391
imp 14392 89
imp 14393 89
imp 14377 14394
imp 14395 89
imp 14396 89
imp 262 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
s 14370
= 184 14406
imp 14407 89
all 14408
imp 14409 89
imp 14410 1527
all 14411
all 14412
s 9451
+ 14414 1
s 14378
* 14416 5
s 14417
= 14415 14418
imp 14419 89
all 14420
imp 14421 89
* 1 14418
+ 14423 9451
= 17 14424
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
imp 14422 14429
imp 14430 89
imp 14431 89
imp 14413 14432
imp 14433 89
imp 14434 89
imp 262 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14405 14443
imp 880 2424
all 14445
all 14446
= 13182 889
imp 14448 89
all 14449
imp 14450 89
+ 894 13180
= 17 14452
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 14451 14457
imp 14458 89
imp 14459 89
imp 14447 14460
imp 14461 89
imp 14462 89
imp 262 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 12864 14471
all 14472
spec 917 282 2859
spec 14473 148 14474
spec 14444 341 14475
= 13716 14380
imp 14477 89
all 14478
imp 14479 89
+ 14385 8943
= 17 14481
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 14480 14486
imp 14487 89
imp 14488 89
imp 14377 14489
imp 14490 89
imp 14491 89
imp 262 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 13297 14500
spec 14501 1 2859
mp 1279 14502 2859
mp 14369 14476 14503
subst 14250 14251 14252 14332 14504
subst 14192 14193 163 14220 14505
intro 14506
mp 11271 2859 2859
intro 14508
intro 14509
mp 11273 2859 14510
intro 14511
dne 14512
mp 11271 14507 14513
intro 14514
mp 1279 2859 2859
intro 14516
intro 14517
mp 11273 2859 14518
intro 14519
dne 14520
mp 1279 14515 14521
intro 14522
mp 11274 14523 2859
mp 14156 2859 14524
intro 14525
gen 14526
mp 11276 14116 14527
intro 14528
dne 14529
intro 14530
gen 14531
intro 14532
gen 14533
mp 13932 14067 14534
intro 14535
gen 14536
gen 14537
gen 14538
mp 1176 13891 14539
intro 14540
= 649 11223
imp 14542 89
all 14543
imp 14544 89
+ 11228 142
= 17 14546
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 14545 14551
imp 14552 89
imp 14553 89
imp 11220 14554
imp 14555 89
imp 14556 89
imp 262 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 11248 119
imp 14565 14566
all 14567
all 14568
imp 1097 14569
all 14570
= 649 249
imp 14572 89
all 14573
imp 14574 89
+ 254 142
= 17 14576
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 14575 14581
imp 14582 89
imp 14583 89
imp 11192 14584
imp 14585 89
imp 14586 89
imp 262 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 11203 119
imp 14595 14596
all 14597
all 14598
ind 1097
imp 13943 980
spec 982 17 2859
spec 14601 1 14602
mp 11203 14603 2859
subst 7196 1 51 14604 8454
spec 14601 5 14602
mp 14595 14606 2859
subst 2194 51 1 14605 14607
intro 14608
intro 14609
gen 14610
gen 14611
mp 14599 14600 14612
= 17 2882
imp 14614 89
imp 10469 14615
imp 14616 89
imp 14617 89
all 14618
imp 12937 1115
all 14620
all 14621
= 752 12945
imp 14623 89
all 14624
imp 14625 89
+ 12950 127
= 17 14627
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 14626 14632
imp 14633 89
imp 14634 89
imp 14622 14635
imp 14636 89
imp 14637 89
imp 262 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 1323 11272
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14646 14651
imp 880 1265
all 14653
all 14654
imp 14655 996
imp 14656 89
imp 14657 89
imp 262 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 1586 14083
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14666 14671
all 14672
spec 1068 127 2859
spec 14673 17 14674
spec 14652 5 14675
mp 14565 14676 2859
= 17 8349
imp 14678 89
imp 1323 14679
imp 14680 89
imp 14681 89
all 14682
= 649 12945
imp 14684 89
all 14685
imp 14686 89
+ 12950 142
= 17 14688
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 14687 14693
imp 14694 89
imp 14695 89
imp 14622 14696
imp 14697 89
imp 14698 89
imp 262 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 12982 1265
all 14708
all 14709
= 752 12991
imp 14711 89
all 14712
imp 14713 89
+ 12996 127
= 17 14715
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 14714 14720
imp 14721 89
imp 14722 89
imp 14710 14723
imp 14724 89
imp 14725 89
imp 262 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 12848 14083
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14734 14739
spec 14112 127 14113
spec 14740 5 14741
mp 14707 14742 2859
= 127 17
= 8954 1
mp 14678 2859 2859
intro 14746
intro 14747
mp 14680 2859 14748
intro 14749
dne 14750
subst 1969 17 8349 14751 2972
= 8954 8980
imp 1295 12684
imp 14754 89
imp 14755 89
imp 262 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
= 8192 3742
imp 14765 89
all 14766
imp 14767 89
+ 3747 282
= 17 14769
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 14768 14774
imp 14775 89
imp 14776 89
imp 10585 14777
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
imp 12848 2194
imp 14788 14789
imp 13019 13644
imp 14791 89
imp 14792 89
imp 262 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 13030 119
imp 14801 14802
all 14803
spec 14804 5 2859
spec 14790 1 14805
= 127 283
imp 14807 89
imp 14764 14808
mp 14764 2859 2859
intro 14810
intro 14811
mp 14809 2859 14812
intro 14813
dne 14814
mp 14764 14806 14815
mp 1323 2859 2859
intro 14817
intro 14818
mp 14680 2859 14819
intro 14820
dne 14821
mp 1323 14816 14822
refl 283
law 14824
subst 14753 5 1 14823 14825
subst 14745 8349 17 14752 14826
mp 14807 2859 2859
intro 14828
intro 14829
mp 14809 2859 14830
intro 14831
dne 14832
subst 9960 283 17 14827 14833
mp 14744 2859 14834
intro 14835
gen 14836
mp 14683 14743 14837
intro 14838
dne 14839
mp 37 2859 14840
intro 14841
gen 14842
mp 14619 14677 14843
intro 14844
dne 14845
intro 14846
intro 14847
gen 14848
gen 14849
intro 14850
gen 14851
mp 14571 14613 14852
gen 14853
mp 1099 14541 14854
intro 14855
imp 14619 89
= 127 8349
imp 14858 89
imp 1323 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
* 650 17
s 14865
= 7 14866
imp 14867 89
all 14868
imp 14869 89
* 1 14866
+ 14871 5
= 127 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14870 14877
imp 14878 89
imp 14879 89
all 14880
= 282 274
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 272 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
all 14891
spec 423 5 2859
spec 14892 1 14893
spec 421 127 14894
= 142 8980
imp 14896 89
imp 12848 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
spec 14900 1 2859
= 142 255
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
imp 253 14908
imp 14909 89
= 599 274
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 272 14915
imp 14916 89
= 599 1107
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 1106 14922
imp 14923 89
imp 14917 14924
imp 1180 14925
all 14926
all 14927
= 184 1185
imp 14929 89
all 14930
imp 14931 89
+ 1190 17
= 142 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 14932 14938
imp 14939 89
imp 14940 89
imp 14928 14941
imp 14942 89
imp 14943 89
imp 14910 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
spec 1321 17 2859
s 11947
= 247 14951
imp 14952 89
all 14953
imp 14954 89
* 1 14951
+ 14956 51
= 127 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14955 14962
imp 14963 89
* 286 142
s 14965
= 1014 14966
imp 14967 89
all 14968
imp 14969 89
* 1 14966
+ 14971 1012
= 282 14972
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
imp 14970 14977
imp 14978 89
imp 834 14979
imp 1011 14980
all 14981
all 14982
imp 14983 14880
imp 14984 89
imp 14985 89
imp 14964 14986
imp 14987 89
spec 14947 5 2859
mp 14964 2859 2859
= 752 3740
imp 14991 89
all 14992
imp 14993 89
= 7 471
imp 14995 89
all 14996
imp 14997 89
* 1 471
+ 14999 5
= 599 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14998 15005
imp 15006 89
s 386
* 15008 282
s 15009
= 1102 15010
imp 15011 89
all 15012
imp 15013 89
* 1 15010
+ 15015 1100
= 599 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15014 15021
imp 15022 89
imp 15007 15023
imp 14994 15024
* 286 599
s 15026
= 1252 15027
imp 15028 89
all 15029
imp 15030 89
* 1 15027
+ 15032 1250
= 606 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
imp 615 15040
imp 12982 15041
all 15042
spec 15043 5 2859
spec 15025 1 15044
= 2401 1296
imp 15046 89
all 15047
imp 15048 89
= 2680 5
imp 15050 89
all 15051
imp 15052 89
imp 15053 7250
imp 7943 15054
= 649 17
imp 15056 89
all 15057
imp 15058 89
imp 123 8104
imp 15059 15060
all 15061
spec 140 6 2859
spec 15062 599 15063
spec 15055 876 15064
mp 1011 15065 2859
spec 117 599 2859
mp 15049 15066 15067
mp 11217 15045 15068
mp 834 15069 2859
intro 15070
intro 15071
gen 15072
gen 15073
mp 14983 2859 15074
mp 14879 15075 2859
intro 15076
mp 14985 14990 15077
intro 15078
mp 14988 14989 15079
intro 15080
mp 14949 14950 15081
intro 15082
mp 1323 2859 15083
* 11221 17
s 15085
= 939 15086
imp 15087 89
all 15088
imp 15089 89
* 1 15086
+ 15091 937
= 127 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15090 15097
imp 15098 89
= 649 15086
imp 15100 89
all 15101
imp 15102 89
+ 15091 142
= 127 15104
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15103 15109
imp 15110 89
* 12943 127
s 15112
= 8192 15113
imp 15114 89
all 15115
imp 15116 89
* 1 15113
+ 15118 282
= 142 15119
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 15117 15124
imp 15125 89
= 7 15113
imp 15127 89
all 15128
imp 15129 89
+ 15118 5
= 142 15131
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 15130 15136
imp 15137 89
imp 15138 9960
imp 15126 15139
* 12989 142
s 15141
= 184 15142
imp 15143 89
all 15144
imp 15145 89
* 1 15142
+ 15147 17
= 282 15148
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 15146 15153
imp 15154 89
= 7 15142
imp 15156 89
all 15157
imp 15158 89
+ 15147 5
= 282 15160
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
imp 15159 15165
imp 15166 89
imp 15167 119
imp 15155 15168
all 15169
= 184 471
imp 15171 89
all 15172
imp 15173 89
+ 14999 17
= 599 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
imp 15007 119
imp 15182 15183
all 15184
all 15185
= 606 549
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 547 15191
imp 15192 89
= 606 704
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 703 15198
imp 15199 89
imp 15200 119
imp 15193 15201
all 15202
all 15203
all 15204
spec 717 17 2859
spec 15205 5 15206
spec 15186 648 15207
spec 15170 127 15208
spec 15140 8349 15209
mp 15111 15210 2859
= 8192 650
imp 15212 89
all 15213
imp 15214 89
= 8245 876
imp 15216 89
all 15217
imp 15218 89
* 876 127
s 15220
= 7 15221
imp 15222 89
all 15223
imp 15224 89
* 1 15221
+ 15226 5
= 142 15227
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
imp 15225 15232
imp 15233 89
= 847 15113
imp 15235 89
all 15236
imp 15237 89
+ 15118 845
= 142 15239
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
imp 15238 15244
imp 15245 89
imp 15234 15246
imp 15219 15247
imp 11217 14980
all 15249
spec 15250 142 2859
spec 15248 1 15251
spec 107 648 2859
mp 15215 15252 15253
mp 14879 15254 2859
mp 15099 15211 15255
mp 14858 15084 15256
intro 15257
mp 14861 14903 15258
intro 15259
mp 14902 2859 15260
intro 15261
gen 15262
mp 14881 14895 15263
intro 15264
dne 15265
intro 15266
mp 995 2859 2859
intro 15268
intro 15269
mp 997 2859 15270
intro 15271
dne 15272
mp 995 15267 15273
intro 15274
mp 883 2859 2859
intro 15276
intro 15277
mp 997 2859 15278
intro 15279
dne 15280
mp 883 15275 15281
intro 15282
mp 998 2859 2859
intro 15284
intro 15285
mp 1000 2859 15286
intro 15287
dne 15288
mp 998 15283 15289
intro 15290
mp 262 2859 2859
intro 15292
intro 15293
mp 1000 2859 15294
intro 15295
dne 15296
mp 262 15291 15297
intro 15298
mp 1001 15299 2859
mp 14864 2859 15300
intro 15301
gen 15302
mp 1003 2859 15303
intro 15304
dne 15305
mp 14857 2859 15306
intro 15307
gen 15308
mp 1006 2859 15309
intro 15310
dne 15311
intro 15312
gen 15313
gen 15314
gen 15315
mp 1069 14856 15316
intro 15317
= 649 14951
imp 15319 89
all 15320
imp 15321 89
+ 14956 142
= 127 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 15322 15328
imp 15329 89
= 7 14951
imp 15331 89
all 15332
imp 15333 89
+ 14956 5
= 127 15335
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 15334 15340
imp 15341 89
imp 15342 7888
imp 15330 15343
* 51 127
s 15345
= 184 15346
imp 15347 89
all 15348
imp 15349 89
* 1 15346
+ 15351 17
= 142 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 15350 15357
imp 15358 89
= 7 15346
imp 15360 89
all 15361
imp 15362 89
+ 15351 5
= 142 15364
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 15363 15369
imp 15370 89
imp 15371 119
imp 15359 15372
all 15373
= 599 549
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 547 15379
imp 15380 89
= 599 704
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 703 15386
imp 15387 89
imp 15388 119
imp 15381 15389
all 15390
all 15391
all 15392
spec 717 5 2859
spec 15393 1 15394
spec 715 0 15395
spec 15374 17 15396
spec 15344 51 15397
mp 967 15398 2859
mp 262 15399 2859
intro 15400
mp 967 2859 2859
intro 15402
intro 15403
mp 969 2859 15404
intro 15405
dne 15406
mp 967 15401 15407
intro 15408
mp 955 2859 2859
intro 15410
intro 15411
mp 969 2859 15412
intro 15413
dne 15414
mp 955 15409 15415
intro 15416
mp 970 2859 2859
intro 15418
intro 15419
mp 972 2859 15420
intro 15421
dne 15422
mp 970 15417 15423
intro 15424
mp 972 2859 15294
intro 15426
dne 15427
mp 262 15425 15428
intro 15429
mp 973 15430 2859
mp 11153 2859 15431
intro 15432
gen 15433
mp 975 2859 15434
intro 15435
dne 15436
mp 11537 2859 15437
intro 15438
gen 15439
mp 978 2859 15440
intro 15441
dne 15442
intro 15443
gen 15444
gen 15445
mp 983 15318 15446
intro 15447
= 6127 17
spec 9827 59 2859
* 282 69
= 15451 1
* 6899 5
= 15453 1
= 15453 64
refl 6126
law 15456
subst 15455 2086 127 2859 15457
subst 15454 341 17 2859 15458
= 1 15453
* 282 70
= 6900 15461
* 6908 1
* 599 59
= 15463 15464
all 15465
spec 86 142 2859
spec 15466 5 15467
spec 15462 1 15468
subst 15460 6126 6127 15469 15457
subst 15452 6126 17 15459 15470
mp 15449 15450 15471
intro 15472
mp 9829 2859 15473
intro 15474
gen 15475
mp 344 2859 15476
intro 15477
dne 15478
mp 9795 2859 15479
intro 15480
gen 15481
mp 344 2859 15482
intro 15483
dne 15484
intro 15485
intro 15486
gen 15487
gen 15488
gen 15489
mp 936 15448 15490
intro 15491
imp 1007 89
all 15493
imp 15494 89
imp 921 15495
all 15496
imp 979 89
all 15498
imp 15499 89
ind 921
spec 15498 51 2859
mp 317 15502 10950
intro 15503
mp 15500 15501 15504
imp 11248 89
all 15506
imp 15507 89
spec 15506 1379 2859
s 6745
+ 15510 1
= 15511 11223
imp 15512 89
all 15513
imp 15514 89
+ 11228 6745
= 17 15516
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 15515 15521
imp 15522 89
imp 15523 89
imp 11220 15524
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
imp 1057 15535
s 9022
+ 15537 1
= 15538 889
imp 15539 89
all 15540
imp 15541 89
+ 894 9022
= 17 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 15542 15548
imp 15549 89
imp 15550 89
imp 11259 15551
imp 15552 89
imp 15553 89
imp 262 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 1129 15562
all 15563
spec 917 17 2859
spec 15564 5 15565
spec 15536 1 15566
mp 875 15567 2859
mp 914 15509 15568
intro 15569
mp 15508 2859 15570
intro 15571
gen 15572
mp 920 2859 15573
intro 15574
dne 15575
intro 15576
gen 15577
mp 15497 15505 15578
gen 15579
mp 923 15492 15580
intro 15581
s 6759
+ 15583 1
= 15584 11223
imp 15585 89
all 15586
imp 15587 89
+ 11228 6759
= 17 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15588 15594
imp 15595 89
imp 15596 89
imp 11220 15597
imp 15598 89
imp 15599 89
imp 262 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
s 6857
+ 15609 1
= 15610 12945
imp 15611 89
all 15612
imp 15613 89
+ 12950 6857
= 17 15615
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 15614 15620
imp 15621 89
imp 15622 89
imp 14622 15623
imp 15624 89
imp 15625 89
imp 262 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
= 7 468
imp 15635 89
all 15636
imp 15637 89
* 1 468
+ 15639 5
= 599 15640
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 15638 15645
imp 15646 89
imp 15647 281
imp 12937 15648
all 15649
all 15650
imp 15651 89
imp 15622 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 615 281
imp 12982 15660
all 15661
all 15662
imp 15663 89
imp 14722 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
= 810 779
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 776 15677
imp 15678 89
imp 15679 281
imp 770 15680
all 15681
all 15682
imp 15683 89
imp 766 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
all 15690
imp 15691 89
all 15692
all 15693
spec 802 5 2859
spec 15694 1 15695
spec 800 386 15696
spec 15672 2302 15697
* 599 777
s 15699
+ 15700 1
= 15701 12991
imp 15702 89
all 15703
imp 15704 89
+ 12996 15699
= 17 15706
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
imp 15705 15711
imp 15712 89
imp 15713 89
imp 14710 15714
imp 15715 89
imp 15716 89
imp 262 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
imp 13041 1527
all 15726
all 15727
* 606 810
s 15729
+ 15730 1
= 15731 13047
imp 15732 89
all 15733
imp 15734 89
+ 13052 15729
= 17 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 15735 15741
imp 15742 89
imp 15743 89
imp 15728 15744
imp 15745 89
imp 15746 89
imp 262 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
= 127 255
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 253 15760
imp 15761 89
= 282 1257
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 1256 15767
imp 15768 89
imp 14888 15769
imp 12982 15770
all 15771
all 15772
= 127 15706
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15705 15778
imp 15779 89
imp 15780 89
imp 15773 15781
imp 15782 89
imp 15783 89
imp 15762 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
spec 15753 5 2859
spec 15787 1 2859
= 247 15346
imp 15792 89
all 15793
imp 15794 89
+ 15351 51
= 142 15796
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
imp 15795 15801
imp 15802 89
= 319 876
imp 15804 89
all 15805
imp 15806 89
= 319 1296
imp 15808 89
all 15809
imp 15810 89
* 51 142
s 15812
= 7 15813
imp 15814 89
all 15815
imp 15816 89
* 1 15813
+ 15818 5
= 282 15819
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 15817 15824
imp 15825 89
imp 15826 15342
imp 15811 15827
spec 15650 0 2859
spec 15828 51 15829
spec 323 282 2859
mp 15807 15830 15831
mp 15803 15832 2859
mp 262 2859 15833
= 5 606
imp 15835 89
* 286 282
s 15837
= 1102 15838
imp 15839 89
all 15840
imp 15841 89
* 1 15838
+ 15843 1100
= 599 15844
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 15842 15849
imp 15850 89
+ 286 1
= 15852 3740
imp 15853 89
all 15854
imp 15855 89
+ 15008 1
= 15857 4646
imp 15858 89
all 15859
imp 15860 89
* 15008 599
s 15862
= 7 15863
imp 15864 89
all 15865
imp 15866 89
* 1 15863
+ 15868 5
= 606 15869
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
imp 15867 15874
imp 15875 89
* 15008 142
s 15877
= 7 15878
imp 15879 89
all 15880
imp 15881 89
* 1 15878
+ 15883 5
= 282 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15882 15889
imp 15890 89
imp 15876 15891
imp 15861 15892
imp 786 15647
imp 13041 15894
all 15895
spec 15896 6 2859
spec 15893 9347 15897
= 15857 6
imp 15899 89
all 15900
imp 15901 89
imp 7250 15902
spec 190 6 2859
spec 15903 606 15904
mp 1180 15905 2859
mp 15856 15898 15906
* 386 599
s 15908
= 7 15909
imp 15910 89
all 15911
imp 15912 89
* 1 15909
+ 15914 5
= 606 15915
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 15913 15920
imp 15921 89
= 1252 15863
imp 15923 89
all 15924
imp 15925 89
+ 15868 1250
= 606 15927
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 15926 15932
imp 15933 89
imp 15922 15934
imp 7968 15935
* 286 606
s 15937
= 1514 15938
imp 15939 89
all 15940
imp 15941 89
* 1 15938
+ 15943 1512
= 777 15944
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 15942 15949
imp 15950 89
imp 786 15951
imp 3736 15952
all 15953
spec 15954 5 2859
spec 15936 1 15955
mp 1180 15956 2859
all 15896
imp 13099 820
all 15959
all 15960
= 752 4646
imp 15962 89
all 15963
imp 15964 89
imp 711 15922
imp 15965 15966
imp 15961 15967
s 2408
= 184 15969
imp 15970 89
all 15971
imp 15972 89
* 183 810
s 15974
= 7 15975
imp 15976 89
all 15977
imp 15978 89
* 1 15975
+ 15980 5
= 1249 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15979 15986
imp 15987 89
imp 15988 786
imp 15973 15989
all 15990
all 15991
imp 15647 786
imp 13041 15993
imp 15992 15994
all 15995
* 183 1249
s 15997
= 7 15998
imp 15999 89
all 16000
imp 16001 89
* 1 15998
+ 16003 5
= 1511 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16002 16009
imp 16010 89
imp 16011 819
imp 598 16012
all 16013
all 16014
imp 615 819
imp 827 16016
imp 16015 16017
all 16018
all 16019
* 183 1511
s 16021
= 7 16022
imp 16023 89
all 16024
imp 16025 89
* 1 16022
+ 16027 5
= 2408 16028
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
imp 16026 16033
imp 16034 89
= 1249 608
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 605 16040
imp 16041 89
imp 16035 16042
imp 598 16043
all 16044
all 16045
= 777 730
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 728 16051
imp 16052 89
imp 16053 15988
imp 827 16054
imp 16046 16055
all 16056
all 16057
all 16058
* 183 2408
s 16060
= 7 16061
imp 16062 89
all 16063
imp 16064 89
* 1 16061
+ 16066 5
= 2688 16067
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 16065 16072
imp 16073 89
imp 16074 615
imp 598 16075
all 16076
all 16077
imp 834 16011
imp 827 16079
imp 16078 16080
all 16081
all 16082
all 16083
all 16084
= 3031 812
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 809 16090
imp 16091 89
imp 16092 615
imp 598 16093
all 16094
all 16095
= 2408 608
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 605 16101
imp 16102 89
imp 834 16103
imp 827 16104
imp 16096 16105
all 16106
all 16107
all 16108
all 16109
all 16110
spec 843 282 2859
spec 16111 142 16112
spec 16085 127 16113
spec 16059 17 16114
spec 16020 1296 16115
spec 15996 5 16116
spec 15968 1 16117
mp 15958 16118 2859
mp 12937 16119 2859
mp 281 16120 2859
mp 15647 15957 16121
mp 15851 15907 16122
intro 16123
= 25 777
imp 16125 89
all 16126
imp 16127 89
imp 2195 7250
imp 136 16129
spec 225 5 2859
spec 16130 606 16131
= 752 6
imp 16133 89
all 16134
imp 16135 89
imp 16136 136
spec 355 5 2859
spec 16137 606 16138
mp 12937 16139 2859
mp 16128 16132 16140
mp 15836 16141 2859
mp 1180 16124 16142
mp 1114 2859 16143
intro 16144
* 17 1249
s 16146
+ 16147 1
* 3361 142
s 16149
= 16148 16150
imp 16151 89
all 16152
imp 16153 89
* 1 16150
+ 16155 16146
= 282 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
imp 16154 16161
imp 16162 89
subst 1717 5 606 2859 7008
* 13103 142
s 16165
= 1252 16166
imp 16167 89
all 16168
imp 16169 89
* 1 16166
+ 16171 1250
= 282 16172
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 16170 16177
imp 16178 89
* 3740 127
s 16180
= 7 16181
imp 16182 89
all 16183
imp 16184 89
* 1 16181
+ 16186 5
= 142 16187
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 16185 16192
imp 16193 89
= 8258 16181
imp 16195 89
all 16196
imp 16197 89
+ 16186 606
= 142 16199
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
imp 16198 16204
imp 16205 89
+ 3740 1
* 4646 142
s 16208
= 16207 16209
imp 16210 89
all 16211
imp 16212 89
* 1 16209
+ 16214 777
= 282 16215
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 16213 16220
imp 16221 89
= 7 16209
imp 16223 89
all 16224
imp 16225 89
+ 16214 5
= 282 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 16226 16232
imp 16233 89
imp 16234 8291
imp 16222 16235
* 5166 282
s 16237
= 184 16238
imp 16239 89
all 16240
imp 16241 89
* 1 16238
+ 16243 17
= 599 16244
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 16242 16249
imp 16250 89
= 7 16238
imp 16252 89
all 16253
imp 16254 89
+ 16243 5
= 599 16256
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16255 16261
imp 16262 89
imp 16263 119
imp 16251 16264
all 16265
= 184 15909
imp 16267 89
all 16268
imp 16269 89
+ 15914 17
= 606 16271
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
imp 16270 16276
imp 16277 89
imp 15922 119
imp 16278 16279
all 16280
all 16281
= 777 549
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
imp 547 16287
imp 16288 89
= 777 704
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
imp 703 16294
imp 16295 89
imp 16296 119
imp 16289 16297
all 16298
all 16299
all 16300
spec 717 127 2859
spec 16301 17 16302
spec 16282 606 16303
spec 16266 599 16304
spec 16236 1 16305
* 3740 282
s 16307
= 8258 16308
imp 16309 89
all 16310
imp 16311 89
* 1 16308
+ 16313 606
= 599 16314
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
imp 16312 16319
imp 16320 89
= 16207 3740
imp 16322 89
all 16323
imp 16324 89
+ 4646 1
= 16326 4646
imp 16327 89
all 16328
imp 16329 89
* 4646 599
s 16331
= 7 16332
imp 16333 89
all 16334
imp 16335 89
* 1 16332
+ 16337 5
= 606 16338
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 16336 16343
imp 16344 89
imp 16345 16234
imp 16330 16346
spec 15896 606 2859
spec 16347 599 16348
spec 107 1296 2859
mp 16325 16349 16350
mp 16321 16351 2859
mp 16206 16306 16352
= 184 512
imp 16354 89
all 16355
imp 16356 89
* 1 512
+ 16358 17
= 282 16359
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
imp 16357 16364
imp 16365 89
subst 16366 5 606 2859 2859
mp 16194 16353 16367
subst 16179 599 1 16368 2859
subst 16163 606 5 16164 16369
mp 1114 2859 16370
intro 16371
mp 15836 16145 16372
intro 16373
dne 16374
intro 16375
intro 16376
gen 16377
gen 16378
mp 14622 2859 16379
mp 15622 16380 2859
intro 16381
mp 15625 15834 16382
intro 16383
mp 15628 15791 16384
intro 16385
mp 15789 15790 16386
intro 16387
intro 16388
mp 15651 2859 2859
intro 16390
intro 16391
mp 15653 2859 16392
intro 16393
dne 16394
mp 15651 16389 16395
intro 16396
mp 15622 2859 2859
intro 16398
intro 16399
mp 15653 2859 16400
intro 16401
dne 16402
mp 15622 16397 16403
intro 16404
mp 15654 16405 2859
mp 15755 2859 16406
intro 16407
gen 16408
mp 15656 2859 16409
intro 16410
dne 16411
mp 15725 2859 16412
intro 16413
gen 16414
mp 15659 15698 16415
intro 16416
dne 16417
intro 16418
mp 766 2859 2859
intro 16420
intro 16421
mp 865 2859 16422
intro 16423
dne 16424
mp 766 16419 16425
intro 16426
mp 863 2859 2859
intro 16428
intro 16429
mp 865 2859 16430
intro 16431
dne 16432
mp 863 16427 16433
intro 16434
mp 866 2859 2859
intro 16436
intro 16437
mp 868 2859 16438
intro 16439
dne 16440
mp 866 16435 16441
intro 16442
mp 868 2859 15294
intro 16444
dne 16445
mp 262 16443 16446
intro 16447
mp 869 16448 2859
mp 15634 2859 16449
intro 16450
gen 16451
mp 871 2859 16452
intro 16453
dne 16454
mp 15608 2859 16455
intro 16456
gen 16457
mp 874 2859 16458
intro 16459
dne 16460
intro 16461
gen 16462
gen 16463
gen 16464
mp 918 15582 16465
intro 16466
* 386 606
s 16468
= 7 16469
imp 16470 89
all 16471
imp 16472 89
* 1 16469
+ 16474 5
= 777 16475
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 16473 16480
imp 16481 89
imp 16482 89
all 16483
imp 819 89
all 16485
imp 16486 89
= 1249 274
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
imp 272 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
all 16497
spec 423 599 2859
spec 16498 282 16499
spec 16487 5 16500
= 184 16469
imp 16502 89
all 16503
imp 16504 89
+ 16474 17
= 777 16506
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16505 16511
imp 16512 89
* 648 777
s 16514
= 7 16515
imp 16516 89
all 16517
imp 16518 89
* 1 16515
+ 16520 5
= 810 16521
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 16519 16526
imp 16527 89
* 648 599
s 16529
= 184 16530
imp 16531 89
all 16532
imp 16533 89
* 1 16530
+ 16535 17
= 606 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16534 16541
imp 16542 89
= 7 16530
imp 16544 89
all 16545
imp 16546 89
+ 16535 5
= 606 16548
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16547 16553
imp 16554 89
imp 16555 119
imp 16543 16556
* 650 606
s 16558
= 184 16559
imp 16560 89
all 16561
imp 16562 89
* 1 16559
+ 16564 17
= 777 16565
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
imp 16563 16570
imp 16571 89
= 7 16559
imp 16573 89
all 16574
imp 16575 89
+ 16564 5
= 777 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 16576 16582
imp 16583 89
imp 16584 119
imp 16572 16585
all 16586
* 386 777
s 16588
= 184 16589
imp 16590 89
all 16591
imp 16592 89
* 1 16589
+ 16594 17
= 810 16595
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 16593 16600
imp 16601 89
= 7 16589
imp 16603 89
all 16604
imp 16605 89
+ 16594 5
= 810 16607
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
imp 16606 16612
imp 16613 89
imp 16614 119
imp 16602 16615
all 16616
all 16617
= 1249 549
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 547 16623
imp 16624 89
= 1249 704
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 703 16630
imp 16631 89
imp 16632 119
imp 16625 16633
all 16634
all 16635
all 16636
spec 717 282 2859
spec 16637 142 16638
spec 16618 17 16639
spec 16587 1 16640
spec 16557 5 16641
= 752 142
imp 16643 89
all 16644
imp 16645 89
= 649 282
imp 16647 89
all 16648
imp 16649 89
imp 16528 16555
imp 16650 16651
imp 770 15989
all 16653
spec 16654 17 2859
spec 16652 1 16655
mp 16646 16656 2859
mp 16482 16657 2859
mp 15007 16642 16658
mp 15182 16659 2859
subst 16528 1 5 16660 2859
mp 16513 2859 16661
intro 16662
gen 16663
mp 16484 16501 16664
intro 16665
dne 16666
intro 16667
intro 16668
intro 16669
gen 16670
gen 16671
gen 16672
gen 16673
gen 16674
gen 16675
gen 16676
mp 844 16467 16677
intro 16678
imp 451 371
imp 332 16680
all 16681
+ 282 17
+ 16683 1
= 16684 5
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 16682 16689
imp 16690 89
imp 16691 89
imp 332 16692
imp 16693 89
imp 16694 89
all 16695
+ 599 127
+ 16697 1
= 16698 5
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
imp 374 16703
imp 16704 89
imp 16705 89
imp 332 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
spec 384 128 2859
spec 16711 5 16712
imp 819 281
imp 1011 16714
all 16715
all 16716
imp 16717 89
imp 1081 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 786 737
imp 770 16727
all 16728
all 16729
imp 16730 89
all 16731
imp 11985 371
imp 332 16733
all 16734
imp 819 737
imp 1011 16736
all 16737
all 16738
imp 16739 89
all 16740
imp 16741 89
imp 8156 16742
imp 16735 16743
imp 332 16744
imp 15988 737
imp 598 16746
all 16747
all 16748
imp 16749 89
all 16750
imp 16751 89
imp 12100 16752
imp 374 16753
imp 332 16754
all 16755
= 1511 608
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 605 16761
imp 16762 89
imp 16763 737
imp 598 16764
all 16765
all 16766
imp 16767 89
all 16768
imp 16769 89
imp 15053 16770
imp 374 16771
imp 332 16772
all 16773
all 16774
spec 750 142 2859
spec 16775 127 16776
spec 16756 17 16777
spec 16745 1 16778
mp 332 16779 2859
mp 16682 16780 2859
= 1344 16683
imp 16782 89
all 16783
imp 16784 89
= 1503 16697
imp 16786 89
all 16787
imp 16788 89
imp 16702 8156
imp 16789 16790
imp 123 12100
imp 12064 16792
all 16793
spec 140 142 2859
spec 16794 9716 16795
spec 16791 1 16796
= 9716 9716
spec 16783 5 2859
refl 9716
law 16800
mp 16798 16799 16801
intro 16802
mp 16785 16797 16803
mp 16688 16804 2859
mp 9939 16781 16805
imp 15988 281
imp 1180 16807
all 16808
all 16809
imp 16810 89
imp 10544 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
* 650 127
s 16820
= 649 16821
imp 16822 89
all 16823
imp 16824 89
* 1 16821
+ 16826 142
= 5 16827
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16825 16832
imp 16833 89
= 142 15640
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 15638 16839
imp 16840 89
= 127 15640
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 15638 16846
imp 16847 89
imp 16841 16848
imp 1011 16849
all 16850
all 16851
imp 16852 89
imp 16834 16853
imp 16854 89
imp 16855 89
all 16856
imp 11985 503
imp 332 16858
all 16859
imp 8160 584
imp 332 16861
all 16862
* 876 142
s 16864
= 184 16865
imp 16866 89
all 16867
imp 16868 89
* 1 16865
+ 16870 17
= 5 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16869 16876
imp 16877 89
= 282 608
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 605 16883
imp 16884 89
imp 16885 622
imp 1180 16886
all 16887
all 16888
imp 16889 89
imp 16878 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 367 16895
imp 16863 16896
imp 580 16897
imp 367 455
imp 332 16899
all 16900
= 5 15175
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
imp 15174 16906
imp 16907 89
= 599 779
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
imp 776 16913
imp 16914 89
= 127 779
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
imp 776 16920
imp 16921 89
imp 16915 16922
imp 598 16923
all 16924
all 16925
imp 16926 89
imp 16908 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 451 16932
imp 16901 16933
imp 447 16934
all 16935
spec 638 1 2859
spec 637 5 16937
spec 16936 127 16938
spec 16898 17 16939
mp 328 16940 2859
mp 16860 16941 2859
= 16698 17
imp 16943 89
all 16944
imp 16945 89
= 128 16697
imp 16947 89
all 16948
imp 16949 89
+ 606 142
= 143 16951
imp 16952 89
all 16953
imp 16954 89
+ 16951 1
= 16956 5
imp 16957 89
all 16958
imp 16959 89
imp 16960 722
imp 16955 16961
spec 11756 16683 11757
spec 16962 5 16963
+ 17 282
= 16965 16683
spec 16948 282 2859
spec 3410 282 3411
mp 16966 16967 16968
intro 16969
mp 16950 16964 16970
mp 16946 16971 2859
mp 132 16942 16972
imp 16011 281
imp 1292 16974
all 16975
all 16976
imp 16977 89
imp 10568 16978
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
all 16984
imp 16985 89
spec 16984 1 2859
imp 819 16848
imp 1011 16988
all 16989
all 16990
imp 16991 89
imp 16834 16992
imp 16993 89
spec 16814 17 2859
mp 16834 2859 2859
= 282 15915
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 15913 17001
imp 17002 89
= 142 15915
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 15913 17008
imp 17009 89
imp 17003 17010
imp 7943 17011
= 282 779
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 776 17017
imp 17018 89
imp 16915 17019
imp 1292 17020
all 17021
spec 17022 5 2859
spec 17012 1 17023
mp 1011 17024 2859
* 386 810
s 17026
= 7 17027
imp 17028 89
all 17029
imp 17030 89
* 1 17027
+ 17032 5
= 1249 17033
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 17031 17038
imp 17039 89
imp 17040 17003
imp 7943 17041
imp 16011 16915
imp 1292 17043
all 17044
spec 17045 5 2859
spec 17042 1 17046
mp 1011 17047 2859
mp 819 17048 2859
mp 16841 17025 17049
intro 17050
intro 17051
gen 17052
gen 17053
mp 16991 16996 17054
intro 17055
mp 16994 16995 17056
intro 17057
mp 16816 16987 17058
intro 17059
intro 17060
mp 16852 2859 2859
intro 17062
intro 17063
mp 16854 2859 17064
intro 17065
dne 17066
mp 16852 17061 17067
intro 17068
intro 16996
intro 17070
mp 16854 2859 17071
intro 17072
dne 17073
mp 16834 17069 17074
intro 17075
mp 16855 17076 2859
mp 16986 2859 17077
intro 17078
gen 17079
mp 16857 16973 17080
intro 17081
dne 17082
mp 16819 2859 17083
intro 17084
gen 17085
mp 16732 16806 17086
intro 17087
dne 17088
intro 17089
mp 16688 2859 2859
intro 17091
intro 17092
mp 16690 2859 17093
intro 17094
dne 17095
mp 16688 17090 17096
intro 17097
mp 16682 2859 2859
intro 17099
intro 17100
mp 16690 2859 17101
intro 17102
dne 17103
mp 16682 17098 17104
intro 17105
mp 16691 2859 2859
intro 17107
intro 17108
mp 16693 2859 17109
intro 17110
dne 17111
mp 16691 17106 17112
intro 17113
mp 332 2859 2859
intro 17115
intro 17116
mp 16693 2859 17117
intro 17118
dne 17119
mp 332 17114 17120
intro 17121
mp 16694 17122 2859
mp 16726 2859 17123
intro 17124
gen 17125
mp 16696 16713 17126
intro 17127
dne 17128
gen 17129
gen 17130
gen 17131
gen 17132
mp 803 16679 17133
intro 17134
imp 786 16848
imp 2236 17136
all 17137
all 17138
imp 17139 89
all 17140
imp 17141 89
imp 367 17142
all 17143
spec 17143 5 2859
mp 7114 17145 7140
intro 17146
= 184 648
imp 17148 89
all 17149
imp 17150 89
imp 17151 17136
all 17152
all 17153
imp 17154 89
all 17155
imp 17156 89
imp 510 17157
imp 17143 17158
all 17159
= 2 17
imp 17161 89
all 17162
imp 17163 89
imp 266 738
all 17165
all 17166
imp 17167 89
all 17168
imp 17169 89
imp 17164 17170
ind 17143
= 0 274
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 272 17177
imp 17178 89
imp 15647 17179
imp 266 17180
all 17181
all 17182
spec 17168 0 2859
= 184 17
imp 17185 89
all 17186
imp 17187 89
spec 196 5 2859
= 752 0
imp 17190 89
all 17191
imp 17192 89
imp 112 7250
imp 17193 17194
spec 15062 0 15063
spec 17195 5 17196
mp 266 17197 2859
spec 112 5 2859
mp 17164 17198 17199
mp 17188 17189 17200
intro 17201
dne 17202
intro 17203
intro 17204
gen 17205
gen 17206
mp 17183 17184 17207
intro 17208
intro 17209
mp 17171 17172 17210
mp 367 2859 2859
= 184 650
imp 17213 89
all 17214
imp 17215 89
imp 819 622
imp 17216 17217
all 17218
all 17219
imp 17220 89
all 17221
imp 17222 89
imp 15922 89
all 17224
imp 786 89
all 17226
imp 17227 89
= 810 274
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
imp 272 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
all 17238
spec 423 282 2859
spec 17239 142 17240
spec 17228 5 17241
imp 15988 16922
imp 880 17243
all 17244
all 17245
imp 17246 89
all 17247
imp 17248 89
* 648 282
s 17250
= 184 17251
imp 17252 89
all 17253
imp 17254 89
* 1 17251
+ 17256 17
= 5 17257
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
imp 17255 17262
imp 17263 89
imp 17019 16922
imp 770 17265
all 17266
all 17267
imp 17268 89
imp 17264 17269
imp 17270 89
imp 17271 89
all 17272
imp 11985 2287
imp 332 17274
all 17275
* 650 599
s 17277
= 184 17278
imp 17279 89
all 17280
imp 17281 89
* 1 17278
+ 17283 17
= 5 17284
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
imp 17282 17289
imp 17290 89
= 599 812
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
imp 809 17296
imp 17297 89
= 127 812
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 809 17303
imp 17304 89
imp 17298 17305
imp 1011 17306
all 17307
all 17308
imp 17309 89
imp 17291 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 11985 17315
imp 17276 17316
imp 7304 17317
imp 367 2672
imp 332 17319
all 17320
= 5 16506
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 16505 17326
imp 17327 89
= 606 15981
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 15979 17333
imp 17334 89
= 127 15981
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 15979 17340
imp 17341 89
imp 17335 17342
imp 598 17343
all 17344
all 17345
imp 17346 89
imp 17328 17347
imp 17348 89
imp 17349 89
all 17350
imp 17351 89
imp 8160 17352
imp 17321 17353
imp 3211 17354
all 17355
= 777 608
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
imp 605 17361
imp 17362 89
imp 17363 622
imp 598 17364
all 17365
all 17366
imp 17367 89
imp 594 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
imp 367 17373
imp 587 17374
imp 580 17375
all 17376
all 17377
spec 638 5 2859
spec 17378 127 17379
spec 17356 17 17380
spec 17318 1 17381
mp 447 17382 2859
= 8 606
imp 17384 89
all 17385
imp 17386 89
imp 17387 2287
imp 332 17388
spec 17389 1 2859
mp 332 17390 2859
= 143 599
imp 17392 89
all 17393
imp 17394 89
imp 9939 123
imp 7221 17396
spec 140 1 2859
spec 139 127 17398
spec 17397 282 17399
mp 451 17400 2859
mp 17395 17401 2859
mp 8160 17391 17402
intro 17403
intro 17404
gen 17405
mp 458 17383 17406
= 2401 142
imp 17408 89
all 17409
imp 17410 89
imp 15053 123
imp 16128 17412
spec 139 599 17398
spec 17413 127 17414
* 648 606
s 17416
= 7 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 5
= 777 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
= 8 777
imp 17431 89
all 17432
imp 17433 89
imp 17430 17434
= 8 810
imp 17436 89
all 17437
imp 17438 89
imp 819 17439
all 17440
= 8 1249
imp 17442 89
all 17443
imp 17444 89
imp 16494 17445
all 17446
all 17447
spec 643 599 2859
spec 17448 282 17449
spec 17441 17 17450
spec 17435 1 17451
mp 15922 17452 2859
mp 17387 17415 17453
mp 17411 17454 2859
mp 451 17407 17455
imp 16011 17305
imp 11217 17457
all 17458
all 17459
imp 17460 89
all 17461
imp 17462 89
spec 17461 1 2859
= 5 282
imp 17465 89
= 752 606
imp 17467 89
all 17468
imp 17469 89
= 599 16607
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
imp 16606 17475
imp 17476 89
= 142 16607
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 16606 17482
imp 17483 89
imp 17477 17484
imp 17470 17485
= 282 15981
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 15979 17491
imp 17492 89
imp 17335 17493
imp 1180 17494
all 17495
spec 17496 5 2859
spec 17486 1 17497
mp 770 17498 2859
* 386 1249
s 17500
= 7 17501
imp 17502 89
all 17503
imp 17504 89
* 1 17501
+ 17506 5
= 1511 17507
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
imp 17505 17512
imp 17513 89
imp 17514 17477
imp 17470 17515
imp 16035 17335
imp 1180 17517
all 17518
spec 17519 5 2859
spec 17516 1 17520
mp 770 17521 2859
mp 15988 17522 2859
mp 17019 17499 17523
intro 17524
spec 16130 282 16131
spec 16137 282 16138
mp 880 17527 2859
mp 7226 17526 17528
mp 17466 17529 2859
mp 770 17525 17530
mp 16922 2859 17531
intro 17532
* 6 777
s 17534
= 184 17535
imp 17536 89
all 17537
imp 17538 89
* 1 17535
+ 17540 17
= 142 17541
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
imp 17539 17546
imp 17547 89
subst 1717 5 282 2859 7008
* 876 810
s 17550
= 7 17551
imp 17552 89
all 17553
imp 17554 89
* 1 17551
+ 17556 5
= 1249 17557
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 17555 17562
imp 17563 89
* 1296 777
s 17565
= 7 17566
imp 17567 89
all 17568
imp 17569 89
* 1 17566
+ 17571 5
= 142 17572
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 17570 17577
imp 17578 89
= 649 17551
imp 17580 89
all 17581
imp 17582 89
+ 17556 142
= 1249 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 17583 17589
imp 17590 89
* 1296 1249
s 17592
= 8192 17593
imp 17594 89
all 17595
imp 17596 89
* 1 17593
+ 17598 282
= 1511 17599
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 17597 17604
imp 17605 89
= 7 17593
imp 17607 89
all 17608
imp 17609 89
+ 17598 5
= 1511 17611
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
imp 17610 17616
imp 17617 89
imp 17618 9960
imp 17606 17619
* 3740 1511
s 17621
= 184 17622
imp 17623 89
all 17624
imp 17625 89
* 1 17622
+ 17627 17
= 2408 17628
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
imp 17626 17633
imp 17634 89
= 7 17622
imp 17636 89
all 17637
imp 17638 89
+ 17627 5
= 2408 17640
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
imp 17639 17645
imp 17646 89
imp 17647 119
imp 17635 17648
all 17649
* 386 2408
s 17651
= 184 17652
imp 17653 89
all 17654
imp 17655 89
* 1 17652
+ 17657 17
= 2688 17658
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
imp 17656 17663
imp 17664 89
= 7 17652
imp 17666 89
all 17667
imp 17668 89
+ 17657 5
= 2688 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 17669 17675
imp 17676 89
imp 17677 119
imp 17665 17678
all 17679
all 17680
= 3031 549
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 547 17686
imp 17687 89
= 3031 704
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
imp 703 17693
imp 17694 89
imp 17695 119
imp 17688 17696
all 17697
all 17698
all 17699
spec 717 810 2859
spec 17700 777 17701
spec 17681 282 17702
spec 17650 127 17703
spec 17620 1 17704
mp 17591 17705 2859
mp 17564 17706 2859
subst 17579 127 1 17707 2859
intro 17708
* 6 1249
s 17710
= 184 17711
imp 17712 89
all 17713
imp 17714 89
* 1 17711
+ 17716 17
= 1511 17717
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 17715 17722
imp 17723 89
subst 2673 282 5 17549 3384
subst 17724 5 282 17725 2859
mp 17564 17709 17726
subst 17548 282 5 17549 17727
mp 16922 2859 17728
intro 17729
mp 17466 17533 17730
intro 17731
dne 17732
intro 17733
intro 17734
gen 17735
gen 17736
mp 17246 17464 17737
intro 17738
intro 17739
mp 17268 2859 2859
intro 17741
intro 17742
mp 17270 2859 17743
intro 17744
dne 17745
mp 17268 17740 17746
intro 17747
mp 17264 2859 2859
intro 17749
intro 17750
mp 17270 2859 17751
intro 17752
dne 17753
mp 17264 17748 17754
intro 17755
mp 17271 17756 2859
mp 17463 2859 17757
intro 17758
gen 17759
mp 17273 17456 17760
intro 17761
dne 17762
mp 17249 2859 17763
intro 17764
gen 17765
mp 17225 17242 17766
intro 17767
dne 17768
mp 17223 2859 17769
intro 17770
gen 17771
mp 17141 17212 17772
intro 17773
dne 17774
intro 17775
= 25 183
imp 17777 89
all 17778
imp 17779 89
imp 201 123
imp 17780 17781
spec 139 208 17398
spec 17782 17 17783
spec 117 1 2859
mp 117 17784 17785
mp 510 17786 2859
mp 367 17776 17787
intro 17788
intro 17789
gen 17790
mp 17160 17211 17791
mp 17144 17147 17792
intro 17793
intro 17794
intro 17795
gen 17796
gen 17797
gen 17798
gen 17799
mp 751 17135 17800
intro 17801
+ 557 5
= 17803 282
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
imp 703 17808
imp 17809 89
+ 557 17
= 17811 282
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
imp 547 17816
imp 17817 89
= 752 17251
imp 17819 89
all 17820
imp 17821 89
* 17251 1
+ 17823 127
= 17824 599
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
imp 17822 17829
imp 17830 89
= 7 17251
imp 17832 89
all 17833
imp 17834 89
+ 17823 5
= 17836 599
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17835 17841
imp 17842 89
imp 17843 2194
imp 17831 17844
* 17278 1
+ 17846 17
= 17847 606
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17282 17852
imp 17853 89
= 7 17278
imp 17855 89
all 17856
imp 17857 89
+ 17846 5
= 17859 606
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 17858 17864
imp 17865 89
imp 17866 119
imp 17854 17867
all 17868
= 674 777
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
imp 673 17874
imp 17875 89
= 392 777
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
imp 390 17881
imp 17882 89
imp 17883 119
imp 17876 17884
all 17885
all 17886
spec 693 142 2859
spec 17887 267 17888
spec 17869 5 17889
spec 17845 1 17890
+ 17256 5
= 599 17892
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
imp 17835 17897
imp 17898 89
imp 17899 17843
* 601 1
+ 17901 5
= 17902 606
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 605 17907
imp 17908 89
imp 615 17909
all 17910
= 777 274
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
imp 272 17916
imp 17917 89
= 406 777
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
imp 272 17923
imp 17924 89
imp 17918 17925
all 17926
all 17927
spec 698 142 2859
spec 17928 127 17929
spec 17911 17 17930
spec 17900 5 17931
mp 556 17932 2859
mp 17818 17891 17933
spec 17900 1 17931
mp 711 17935 2859
mp 17810 17934 17936
intro 17937
intro 17938
gen 17939
gen 17940
gen 17941
gen 17942
gen 17943
mp 718 17802 17944
intro 17945
mp 272 2859 2859
intro 17947
intro 17948
mp 280 2859 17949
intro 17950
dne 17951
mp 272 2859 17952
mp 278 2859 2859
intro 17954
intro 17955
mp 280 2859 17956
intro 17957
dne 17958
spec 17813 1 2859
* 515 5
+ 17961 17
= 17962 1
subst 3374 142 274 2859 3376
= 17962 42
= 557 548
spec 66 268 2859
spec 17966 1 17967
refl 406
law 17969
subst 17965 405 273 17968 17970
subst 17963 274 142 17964 17971
mp 407 17960 17972
intro 17973
mp 17815 2859 17974
intro 17975
gen 17976
mp 277 17959 17977
intro 17978
dne 17979
mp 410 17953 17980
intro 17981
intro 17982
gen 17983
gen 17984
gen 17985
gen 17986
mp 699 17946 17987
intro 17988
imp 660 89
all 17990
+ 655 17
= 656 17992
= 8280 3409
= 142 127
imp 17994 17995
spec 8286 17 8287
spec 17996 655 17997
+ 14865 142
= 17999 1
= 599 1
* 650 1
+ 18002 127
+ 14865 127
= 18003 18004
= 752 650
imp 18006 89
all 18007
imp 18008 89
= 649 876
imp 18010 89
all 18011
imp 18012 89
+ 1031 127
= 18014 599
+ 18002 142
= 18016 599
imp 18017 219
imp 18015 18018
imp 18013 18019
= 8192 1296
imp 18021 89
all 18022
imp 18023 89
+ 1184 142
= 18025 606
* 876 1
+ 18027 282
= 18028 606
imp 18029 219
imp 18026 18030
imp 18024 18031
all 18032
= 8245 3740
imp 18034 89
all 18035
imp 18036 89
+ 1297 282
= 18038 777
* 1296 1
+ 18040 17
= 18041 777
imp 18042 219
imp 18039 18043
imp 18037 18044
all 18045
all 18046
= 649 4646
imp 18048 89
all 18049
imp 18050 89
+ 3741 127
= 18052 810
* 3740 1
+ 18054 17
= 18055 810
imp 18056 219
imp 18053 18057
imp 18051 18058
all 18059
all 18060
all 18061
all 8213
spec 668 282 2859
spec 18063 142 18064
spec 18062 17 18065
spec 18047 127 18066
spec 18033 1 18067
spec 18020 5 18068
mp 18009 18069 2859
mp 660 18070 2859
mp 657 18071 2859
mp 123 11670 18072
= 8192 876
imp 18074 89
all 18075
imp 18076 89
= 17999 599
= 18003 599
imp 18079 367
imp 18078 18080
imp 18077 18081
= 8245 1296
imp 18083 89
all 18084
imp 18085 89
+ 1184 282
= 18087 606
+ 18027 142
= 18089 606
imp 18090 219
imp 18088 18091
imp 18086 18092
all 18093
= 8258 3740
imp 18095 89
all 18096
imp 18097 89
+ 1297 599
= 18099 777
imp 18100 18043
imp 18098 18101
all 18102
all 18103
spec 18062 127 18065
spec 18104 17 18105
spec 18094 5 18106
spec 18082 1 18107
mp 654 18108 2859
mp 657 18109 2859
mp 660 18110 2859
mp 219 18073 18111
subst 1717 5 1 18112 7008
subst 7196 1 5 18113 8454
refl 17992
law 18115
subst 18005 5 1 18114 18116
= 1 18014
refl 659
law 18119
subst 18118 659 282 2859 18120
subst 18001 659 17992 18117 18121
subst 18000 282 17992 18122 2859
mp 17993 17998 18123
mp 14744 2859 18124
intro 18125
gen 18126
mp 17991 2859 18127
intro 18128
dne 18129
mp 37 2859 18130
intro 18131
gen 18132
mp 677 2859 18133
intro 18134
dne 18135
intro 18136
mp 685 2859 2859
intro 18138
intro 18139
mp 687 2859 18140
intro 18141
dne 18142
mp 685 18137 18143
intro 18144
mp 390 2859 2859
intro 18146
intro 18147
mp 687 2859 18148
intro 18149
dne 18150
mp 390 18145 18151
intro 18152
mp 688 18153 2859
intro 18154
mp 678 2859 2859
intro 18156
intro 18157
mp 680 2859 18158
intro 18159
dne 18160
mp 678 18155 18161
intro 18162
intro 10381
intro 18164
mp 680 2859 18165
intro 18166
dne 18167
mp 673 18163 18168
intro 18169
mp 681 18170 2859
intro 18171
intro 18172
gen 18173
gen 18174
gen 18175
gen 18176
mp 694 17989 18177
intro 18178
s 17999
+ 18180 1
= 18181 17999
imp 18182 89
all 18183
imp 18184 89
spec 196 656 2859
+ 18014 1
= 18187 17999
imp 18188 89
all 18189
imp 18190 89
= 18181 18014
imp 18192 89
all 18193
imp 18194 89
+ 15220 282
s 18196
+ 18197 1
* 876 17
+ 18199 142
= 18198 18200
imp 18201 89
all 18202
imp 18203 89
+ 18200 1
= 18205 5
imp 18206 89
all 18207
imp 18208 89
= 18198 5
imp 18210 89
all 18211
imp 18212 89
imp 18209 18213
imp 18204 18214
* 1296 142
+ 18216 599
s 18217
+ 18218 1
= 18219 17
imp 18220 89
all 18221
imp 18222 89
= 18219 5
imp 18224 89
all 18225
imp 18226 89
imp 123 18227
imp 18223 18228
all 18229
s 656
spec 140 18231 2859
spec 18230 659 18232
spec 18215 656 18233
+ 14865 650
+ 18235 1
= 18236 18014
imp 18237 89
all 18238
imp 18239 89
= 18181 18235
imp 18241 89
all 18242
imp 18243 89
+ 15220 876
= 18198 18245
imp 18246 89
all 18247
imp 18248 89
+ 18245 1
= 18250 5
imp 18251 89
all 18252
imp 18253 89
imp 18254 18213
imp 18249 18255
+ 655 648
spec 18230 18257 18232
spec 18256 659 18258
+ 14865 648
+ 18260 1
= 18261 18235
imp 18262 89
all 18263
imp 18264 89
= 18181 18260
imp 18266 89
all 18267
imp 18268 89
+ 15220 650
= 18198 18270
imp 18271 89
all 18272
imp 18273 89
+ 18270 1
= 18275 5
imp 18276 89
all 18277
imp 18278 89
imp 18279 18213
imp 18274 18280
+ 655 386
spec 18230 18282 18232
spec 18281 18257 18283
= 18231 18282
= 18180 1
imp 18286 18213
spec 125 18231 2859
spec 18287 18282 18288
= 1 18260
addS 655 127
law 18291
refl 18282
law 18293
subst 18290 18282 18231 18292 18294
mp 18285 18289 18295
mp 18269 18284 18296
+ 14865 1
= 18298 14865
imp 18299 89
all 18300
imp 18301 89
+ 15220 1
= 18303 15220
imp 18304 89
all 18305
imp 18306 89
+ 15220 5
= 18275 18308
imp 18309 89
all 18310
imp 18311 89
imp 8348 18312
imp 18307 18313
+ 18216 1
= 18315 18216
imp 18316 89
all 18317
imp 18318 89
+ 18216 17
+ 18320 1
+ 18216 5
= 18321 18322
imp 18323 89
all 18324
imp 18325 89
imp 123 18326
imp 18319 18327
all 18328
+ 16307 1
= 18330 127
imp 18331 89
all 18332
imp 18333 89
+ 16307 17
+ 18335 1
= 18336 150
imp 18337 89
all 18338
imp 18339 89
imp 123 18340
imp 18334 18341
all 18342
all 18343
spec 159 655 2859
spec 18344 655 18345
spec 18329 386 18346
spec 18314 648 18347
spec 107 655 2859
mp 18302 18348 18349
mp 654 18350 2859
mp 18265 18297 18351
mp 18244 18259 18352
+ 1031 1
= 18354 18014
imp 18355 89
all 18356
imp 18357 89
= 18236 1031
imp 18359 89
all 18360
imp 18361 89
= 18250 18199
imp 18363 89
all 18364
imp 18365 89
+ 18199 1
= 18367 5
imp 18368 89
all 18369
imp 18370 89
imp 18371 18254
imp 18366 18372
+ 18216 1296
+ 18374 1
= 18375 17
imp 18376 89
all 18377
imp 18378 89
= 18375 5
imp 18380 89
all 18381
imp 18382 89
imp 123 18383
imp 18379 18384
all 18385
spec 140 18257 2859
spec 18386 658 18387
spec 18373 659 18388
* 650 183
+ 18390 1
= 18391 1031
imp 18392 89
all 18393
imp 18394 89
= 18236 18390
imp 18396 89
all 18397
imp 18398 89
* 876 386
= 18250 18400
imp 18401 89
all 18402
imp 18403 89
+ 18400 1
= 18405 5
imp 18406 89
all 18407
imp 18408 89
imp 18409 18254
imp 18404 18410
* 648 6
spec 18386 18412 18387
spec 18411 658 18413
= 18257 18412
= 18235 1
imp 18416 18254
spec 125 18257 2859
spec 18417 18412 18418
= 1 18390
mulS 648 5
law 18421
refl 18412
law 18423
subst 18420 18412 18257 18422 18424
mp 18415 18419 18425
mp 18399 18414 18426
= 18405 1184
imp 18428 89
all 18429
imp 18430 89
imp 7250 18431
imp 15219 18432
= 8258 1296
imp 18434 89
all 18435
imp 18436 89
* 1296 17
+ 18438 1
= 18439 1297
imp 18440 89
all 18441
imp 18442 89
imp 123 18443
imp 18437 18444
all 18445
= 16207 127
imp 18447 89
all 18448
imp 18449 89
* 3740 17
+ 18451 1
= 18452 163
imp 18453 89
all 18454
imp 18455 89
imp 123 18456
imp 18450 18457
all 18458
all 18459
spec 172 648 2859
spec 18460 648 18461
spec 18446 6 18462
spec 18433 1 18463
mp 15215 18464 15253
mp 201 18465 2859
mp 18395 18427 18466
mp 18362 18389 18467
= 659 659
spec 18356 17 2859
mp 18469 18470 18120
intro 18471
mp 18358 18468 18472
mp 18240 18353 18473
mp 18195 18234 18474
= 659 656
= 18014 1
imp 18477 18209
spec 125 659 2859
spec 18478 656 18479
= 1 17999
refl 656
law 18482
subst 18481 656 282 2859 18483
subst 18477 282 656 18484 2859
mp 18476 18480 18485
mp 18191 18475 18486
mp 18185 18186 18487
intro 18488
imp 219 89
spec 646 1 2859
spec 645 5 18491
mp 18490 18492 2859
mp 201 18489 18493
intro 18494
dne 18495
intro 18496
intro 18497
intro 18498
gen 18499
gen 18500
gen 18501
gen 18502
gen 18503
gen 18504
mp 669 18179 18505
intro 18506
imp 7196 89
spec 225 1 2859
spec 224 5 18509
mp 219 18510 10090
imp 2194 136
spec 125 5 2859
spec 18512 1 18513
subst 7196 1 5 2859 8454
mp 119 18514 18515
mp 123 2859 18516
intro 18517
mp 18508 18511 18518
intro 18519
gen 18520
gen 18521
mp 647 18507 18522
intro 18523
+ 5 273
= 18525 142
spec 7219 273 2859
* 5 515
+ 17 18528
= 18529 1
spec 3445 273 3446
subst 18530 274 142 17964 18531
mp 18526 18527 18532
intro 18533
mp 7221 2859 18534
intro 18535
gen 18536
mp 277 17959 18537
intro 18538
dne 18539
intro 18540
gen 18541
gen 18542
gen 18543
gen 18544
mp 644 18524 18545
intro 18546
s 8237
* 18548 1
* 17251 17
s 18550
= 18549 18551
imp 18552 89
all 18553
imp 18554 89
imp 2148 18555
all 18556
imp 18557 89
all 18558
imp 219 455
imp 332 18560
all 18561
* 6 599
s 18563
* 18564 1
* 15909 17
s 18566
= 18565 18567
imp 18568 89
all 18569
imp 18570 89
imp 510 18571
all 18572
imp 18573 89
all 18574
imp 18575 89
imp 18562 18576
imp 447 18577
spec 529 17 2859
spec 18578 5 18579
mp 580 18580 2859
mp 587 18581 2859
+ 17256 127
= 5 18583
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 17822 18588
imp 18589 89
imp 786 16922
imp 770 18591
all 18592
all 18593
imp 18594 89
imp 18590 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
s 17961
* 514 282
+ 18602 17
* 18601 18603
+ 282 18604
= 18605 549
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
imp 547 18610
imp 18611 89
* 17278 127
s 18613
* 17277 606
+ 18615 142
* 18614 18616
+ 606 18617
= 18618 608
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
imp 605 18623
imp 18624 89
imp 615 18625
imp 598 18626
all 18627
all 18628
imp 18629 89
imp 18612 18630
imp 18631 89
s 405
* 267 142
+ 18634 5
* 18633 18635
+ 142 18636
spec 18598 18637 2859
= 25 514
imp 18639 89
all 18640
imp 18641 89
imp 136 16136
spec 190 5 2859
spec 18643 267 18644
= 143 514
imp 18646 89
all 18647
imp 18648 89
imp 9939 136
imp 8148 18650
imp 123 722
imp 1329 18652
all 18653
spec 140 5 2859
spec 18654 127 18655
spec 18651 267 18656
mp 7134 18657 2859
+ 15812 1
= 18659 514
imp 18660 89
all 18661
imp 18662 89
= 143 15812
imp 18664 89
all 18665
imp 18666 89
* 51 282
= 1344 18668
imp 18669 89
all 18670
imp 18671 89
+ 18668 1
= 18673 5
imp 18674 89
all 18675
imp 18676 89
imp 18677 9939
imp 18672 18678
imp 123 8156
imp 12032 18680
all 18681
spec 140 127 2859
spec 18682 15345 18683
spec 18679 267 18684
= 127 15345
spec 9961 15345 9962
= 1 15812
spec 56 127 2859
refl 15345
law 18690
subst 18688 15345 127 18689 18691
mp 18686 18687 18692
mp 18667 18685 18693
= 143 142
imp 18695 89
all 18696
imp 18697 89
= 18673 655
imp 18699 89
all 18700
imp 18701 89
imp 9939 18702
imp 8100 18703
= 319 650
imp 18705 89
all 18706
imp 18707 89
+ 11947 1
= 18709 1031
imp 18710 89
all 18711
imp 18712 89
imp 123 18713
imp 18708 18714
all 18715
= 18709 163
imp 18717 89
all 18718
imp 18719 89
imp 123 18720
imp 580 18721
all 18722
all 18723
spec 172 51 2859
spec 18724 183 18725
spec 18716 127 18726
spec 18704 127 18727
spec 323 17 2859
mp 8096 18728 18729
spec 107 127 2859
mp 18698 18730 18731
mp 18663 18694 18732
mp 18649 18658 18733
mp 18642 18645 18734
mp 547 2859 18735
* 1 18635
+ 18737 142
* 18738 268
+ 18739 5
= 18637 18740
spec 18607 18738 2859
s 557
* 18743 18603
+ 282 18744
* 1 18603
+ 18746 282
* 18747 515
+ 18748 17
= 18745 18749
s 17823
* 17250 599
+ 18752 5
* 18751 18753
+ 599 18754
* 1 18753
+ 18756 599
* 18757 17251
+ 18758 5
= 18755 18759
all 18760
s 17846
* 17277 17
+ 18763 5
* 18762 18764
+ 17 18765
* 1 18764
+ 18767 17
* 18768 17278
+ 18769 5
= 18766 18770
all 18771
all 18772
spec 542 267 2859
spec 18773 142 18774
spec 18761 5 18775
spec 18750 1 18776
mp 18741 18742 18777
intro 18778
mp 18609 18736 18779
intro 18780
mp 18612 2859 18781
= 17901 18617
imp 18783 89
all 18784
imp 18785 89
* 16469 1
= 18787 5
imp 18788 89
all 18789
imp 18790 89
+ 777 5
= 18792 16506
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
imp 16505 18797
imp 18798 89
imp 18791 18799
imp 16513 18800
+ 18752 127
* 18551 18802
= 184 16515
imp 18804 89
all 18805
imp 18806 89
+ 16520 17
= 810 18808
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 18807 18813
imp 18814 89
* 16515 1
= 18816 5
imp 18817 89
all 18818
imp 18819 89
+ 810 5
= 18821 18808
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
imp 18807 18826
imp 18827 89
imp 18820 18828
imp 18815 18829
all 18830
= 184 17027
imp 18832 89
all 18833
imp 18834 89
+ 17032 17
= 1249 18836
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 18835 18841
imp 18842 89
* 17027 1
= 18844 5
imp 18845 89
all 18846
imp 18847 89
+ 1249 5
= 18849 18836
imp 18850 89
all 18851
imp 18852 89
imp 18853 89
imp 18835 18854
imp 18855 89
imp 18848 18856
imp 18843 18857
all 18858
all 18859
= 1511 549
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
imp 547 18865
imp 18866 89
+ 1511 5
= 18868 549
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
imp 547 18873
imp 18874 89
imp 561 18875
imp 18867 18876
all 18877
all 18878
all 18879
spec 575 599 2859
spec 18880 282 18881
spec 18860 5 18882
spec 18831 1 18883
spec 18801 18803 18884
mp 615 18885 2859
= 17901 18614
imp 18887 89
all 18888
imp 18889 89
* 876 606
s 18891
* 18892 142
s 18893
= 18787 18894
imp 18895 89
all 18896
imp 18897 89
* 18894 5
= 18787 18899
imp 18900 89
all 18901
imp 18902 89
imp 18898 18903
= 18816 17
imp 18905 89
all 18906
imp 18907 89
= 18816 69
imp 18909 89
all 18910
imp 18911 89
imp 18908 18912
all 18913
spec 352 18548 2859
spec 18914 18551 18915
spec 18904 18802 18916
* 6 606
s 18918
* 18919 1
= 18920 18894
imp 18921 89
all 18922
imp 18923 89
imp 7692 18924
spec 18925 5 2859
mp 598 18926 2859
mp 18890 18917 18927
mp 18786 18886 18928
intro 18929
intro 18930
gen 18931
gen 18932
mp 18629 18782 18933
intro 18934
mp 18632 18638 18935
intro 18936
mp 18600 2859 18937
intro 18938
gen 18939
mp 18559 18582 18940
intro 18941
dne 18942
intro 18943
intro 18944
intro 18945
gen 18946
gen 18947
gen 18948
gen 18949
mp 639 18547 18950
intro 18951
mp 547 2859 2859
intro 18953
intro 18954
mp 555 2859 18955
intro 18956
dne 18957
mp 547 2859 18958
mp 553 2859 2859
intro 18960
intro 18961
mp 555 2859 18962
intro 18963
dne 18964
= 5231 18583
imp 18966 89
all 18967
imp 18968 89
= 17823 17
imp 18970 89
all 18971
+ 606 127
+ 17283 142
= 18973 18974
imp 18975 89
all 18976
imp 18977 89
* 8 17251
+ 18979 127
= 5231 18980
spec 18976 8 2859
* 18 17278
+ 18983 142
= 3409 18984
* 5 17251
+ 18986 127
refl 599
law 18988
subst 2392 599 18987 2859 18989
* 17 17278
+ 18991 142
+ 18992 1
= 18993 18984
* 17278 5
= 1 18995
refl 17823
law 18997
subst 18996 17823 17 2859 18998
subst 1969 17 17823 18999 2972
+ 18992 18995
= 19001 1
* 1 6832
* 5 6832
+ 283 127
+ 19004 19005
+ 5 19006
+ 8349 19007
+ 19003 19008
+ 1 19009
= 1 18984
= 18984 1
+ 19004 283
+ 5 19013
+ 8349 19014
+ 19003 19015
+ 1 19016
+ 19017 127
* 5 6894
* 17 6894
+ 19020 8954
+ 17 19021
+ 937 19022
+ 19019 19023
+ 5 19024
+ 19025 142
= 19026 1
+ 19016 127
+ 1 19028
+ 19024 142
+ 5 19030
= 19031 8
= 19030 1
+ 19015 127
+ 19003 19034
+ 19023 142
+ 19019 19036
+ 19019 1
= 19037 19038
= 19036 1
+ 19014 127
+ 8349 19041
+ 19022 142
+ 937 19043
+ 937 1
= 19044 19045
= 19043 1
+ 19013 127
+ 5 19048
+ 19021 142
+ 17 19050
= 19051 25
+ 19021 1
+ 8954 1
+ 19020 19054
= 19053 19055
* 599 606
* 127 19057
+ 19058 5
+ 19059 1
+ 19058 8
= 19060 19061
all 19062
spec 23 19004 2859
spec 19063 283 19064
spec 19056 127 19065
refl 19049
law 19067
subst 19052 19048 19006 19066 19068
+ 19022 1
+ 17 19053
= 19070 19071
spec 3527 19013 3528
spec 19072 127 19073
subst 19047 19049 19007 19069 19074
refl 19042
law 19076
subst 19046 19041 19007 19075 19077
+ 19023 1
+ 937 19070
= 19079 19080
+ 9094 5
+ 19082 1
+ 9094 8
= 19083 19084
all 19085
spec 23 8349 2859
spec 19086 19014 19087
spec 19081 127 19088
subst 19040 19042 19008 19078 19089
refl 19035
law 19091
subst 19039 19034 19008 19090 19092
+ 19024 1
+ 19019 19079
= 19094 19095
* 17 19057
+ 19097 5
+ 19098 1
+ 19097 8
= 19099 19100
all 19101
spec 23 19003 2859
spec 19102 19015 19103
spec 19096 127 19104
subst 19033 19035 19009 19093 19105
refl 19029
law 19107
subst 19032 19028 19009 19106 19108
+ 19025 1
+ 5 19094
= 19110 19111
spec 23 1 2859
spec 22 19016 19113
spec 19112 127 19114
subst 19027 19029 19010 19109 19115
= 18984 8280
= 18983 1
+ 6832 282
+ 51 19119
* 13 19120
+ 6894 599
+ 51 19122
* 3390 19123
= 19124 1
+ 19003 8349
+ 1 19126
+ 19127 19014
+ 19019 937
+ 5 19129
+ 19130 19022
= 19131 1
+ 19126 19014
+ 1 19133
+ 19129 19022
+ 5 19135
= 19136 8
+ 19129 1
+ 19019 19045
= 19138 19139
spec 19102 8349 19103
spec 19140 19014 19141
refl 19134
law 19143
subst 19137 19133 19016 19142 19144
+ 19130 1
+ 5 19138
= 19146 19147
spec 22 19126 19113
spec 19148 19014 19149
subst 19132 19134 19017 19145 19150
* 1 19120
* 5 19120
+ 19152 19153
* 5 19123
* 17 19123
+ 19155 19156
= 19157 1
+ 19127 19153
+ 19130 19156
= 19160 19146
= 19156 1
* 5 51
* 5 19119
+ 19163 19164
* 17 19122
+ 6597 19166
= 19167 1
+ 5 19164
+ 17 19166
= 19170 25
+ 6894 1
* 17 19172
+ 19020 70
= 19173 19174
* 127 8
+ 163 341
= 19176 19177
all 19178
spec 74 5 2859
spec 19179 6832 19180
spec 19175 282 19181
refl 19169
law 19183
subst 19171 19164 19013 19182 19184
+ 1 19166
= 19167 19186
refl 19165
law 19188
subst 19187 19163 5 14027 19189
subst 19168 19169 19014 19185 19190
* 17 319
+ 6597 70
= 19192 19193
spec 19179 51 19180
spec 19194 19119 19195
subst 19162 19165 19014 19191 19196
refl 19159
law 19198
subst 19161 19153 19014 19197 19199
+ 1 19156
= 19157 19201
= 19155 1
* 1 19119
+ 52 19204
* 5 19122
+ 19163 19206
= 19207 1
+ 1 19204
+ 5 19206
= 19210 8
* 5 19172
+ 19019 59
= 19212 19213
spec 74 1 2859
spec 73 6832 19215
spec 19214 282 19216
refl 19209
law 19218
subst 19211 19204 19126 19217 19219
+ 1 19206
= 19207 19221
refl 19205
law 19223
subst 19222 52 1 11147 19224
subst 19208 19209 19127 19220 19225
* 5 319
+ 19163 59
= 19227 19228
spec 73 51 19215
spec 19229 19119 19230
subst 19203 19205 19127 19226 19231
refl 19154
law 19233
subst 19202 19152 19127 19232 19234
subst 19158 19159 19128 19200 19235
* 3390 1
+ 59 70
= 19237 19238
spec 80 1 2859
spec 79 5 19240
spec 19239 19120 19241
subst 19125 19154 19128 19236 19242
subst 19125 19128 19017 19151 19243
* 13 17251
* 3390 17278
= 19246 19237
= 17278 1
+ 19119 51
+ 19122 51
= 19250 1
+ 51 282
+ 6832 19252
+ 6894 319
+ 51 19172
= 19254 19255
+ 19057 8
+ 19057 1
+ 5 19258
= 19257 19259
all 19260
spec 34 6832 2859
spec 19261 51 19262
spec 19256 282 19263
+ 6832 14291
+ 599 51
+ 6894 19266
= 19267 19172
spec 9442 51 9443
refl 19265
law 19270
subst 19268 14291 19252 19269 19271
+ 19122 1
+ 6894 1503
= 19273 19274
+ 19057 5
+ 19276 1
= 19277 19257
all 19278
spec 23 6832 2859
spec 19279 282 19280
spec 19275 51 19281
subst 19251 19265 19253 19272 19282
subst 19251 19253 19120 19264 19283
s 19119
= 1 19250
+ 19119 0
s 19287
+ 19122 0
s 19289
= 19290 208
add0 19119
law 19292
refl 19288
law 19294
subst 19291 19287 19119 19293 19295
addS 19119 0
law 19297
subst 19251 19288 19285 19296 19298
refl 19249
law 19300
subst 19286 19249 19285 19299 19301
= 17278 208
= 17277 1
* 14286 282
* 19252 599
= 19306 1
+ 282 6832
spec 9442 6832 9443
+ 18668 6832
* 51 599
+ 19311 6894
+ 1 6894
= 19312 19313
spec 56 282 2859
refl 19310
law 19316
subst 19314 18668 282 19315 19317
* 19252 1
+ 55 1283
= 19319 19320
* 3395 1
+ 55 59
= 19322 19323
all 19324
spec 80 51 2859
spec 19325 142 19326
spec 19321 282 19327
subst 19307 19310 19308 19318 19328
subst 19307 19308 19119 19309 19329
= 17277 8980
= 650 1
= 1 14291
= 14291 1
+ 142 0
s 19335
= 13953 208
add0 142
law 19338
refl 19336
law 19340
subst 19337 19335 142 19339 19341
addS 142 0
law 19343
subst 19334 19336 648 19342 19344
refl 14289
law 19346
subst 19333 14289 648 19345 19347
subst 19332 14289 14286 14294 19348
refl 17250
law 19350
subst 19331 648 14286 19349 19351
subst 19304 19305 19119 19330 19352
refl 17251
law 19354
subst 19303 17250 19119 19353 19355
subst 19248 19285 19249 19302 19356
subst 19248 19249 19120 19284 19357
refl 19245
law 19359
subst 19247 17251 19120 19358 19360
= 18983 17283
refl 18979
law 19363
subst 19362 8 13 9813 19364
subst 19118 19245 19121 19361 19365
subst 19118 19121 19017 19244 19366
refl 18980
law 19368
subst 19117 18979 19017 19367 19369
subst 19012 19018 19010 19116 19370
subst 19011 18980 19010 19371 19369
+ 19007 19127
+ 8954 142
+ 19020 19374
+ 17 19375
+ 19376 19130
= 19377 1
+ 8349 19006
+ 19003 19379
+ 1 19380
+ 5 19381
+ 937 19375
+ 19019 19383
+ 5 19384
+ 17 19385
= 19386 1
+ 5 19380
+ 1 19388
+ 17 19384
+ 5 19390
= 19391 8
= 19390 1
+ 5 19379
+ 19003 19394
+ 17 19383
+ 19019 19396
= 19397 19038
+ 17 19045
+ 937 25
= 19399 19400
spec 3513 8349 3514
spec 19401 19006 19402
refl 19395
law 19404
subst 19398 19394 19008 19403 19405
+ 17 19038
+ 19019 25
= 19407 19408
spec 3513 19003 3514
spec 19409 19379 19410
subst 19393 19395 19009 19406 19411
refl 19389
law 19413
subst 19392 19388 19009 19412 19414
spec 3513 1 3514
spec 32 19380 19416
subst 19387 19389 19010 19415 19417
+ 19006 19127
+ 5 19419
+ 19375 19130
+ 17 19421
= 19422 25
= 19421 1
+ 8349 19005
+ 19003 19425
+ 1 19426
+ 19004 19427
+ 937 19374
+ 19019 19429
+ 5 19430
+ 19020 19431
= 19432 1
+ 19004 19426
+ 1 19434
+ 19020 19430
+ 5 19436
= 19437 8
= 19436 1
+ 19004 19425
+ 19003 19440
+ 19020 19429
+ 19019 19442
= 19443 19038
+ 19020 19045
+ 19020 1
+ 937 19446
= 19445 19447
+ 19058 1
+ 5 19449
= 19061 19450
all 19451
spec 34 19004 2859
spec 19452 8349 19453
spec 19448 19005 19454
refl 19441
law 19456
subst 19444 19440 19379 19455 19457
+ 19020 19038
+ 19019 19446
= 19459 19460
spec 19452 19003 19453
spec 19461 19425 19462
subst 19439 19441 19380 19458 19463
refl 19435
law 19465
subst 19438 19434 19380 19464 19466
+ 19020 8
+ 5 19446
= 19468 19469
spec 19452 1 19453
spec 19470 19426 19471
subst 19433 19435 19381 19467 19472
+ 19005 19127
+ 19004 19474
+ 19374 19130
+ 19020 19476
= 19477 19446
= 19476 1
+ 8349 127
+ 19003 19480
+ 1 19481
+ 283 19482
+ 937 142
+ 19019 19484
+ 5 19485
+ 8954 19486
= 19487 1
+ 283 19481
+ 1 19489
+ 8954 19485
+ 5 19491
= 19492 8
= 19491 1
+ 283 19480
+ 19003 19495
+ 8954 19484
+ 19019 19497
= 19498 19038
+ 8954 19045
+ 937 19054
= 19500 19501
+ 9022 8
+ 9022 1
+ 5 19504
= 19503 19505
all 19506
spec 34 283 2859
spec 19507 8349 19508
spec 19502 127 19509
refl 19496
law 19511
subst 19499 19495 19425 19510 19512
+ 8954 19038
+ 19019 19054
= 19514 19515
spec 19507 19003 19508
spec 19516 19480 19517
subst 19494 19496 19426 19513 19518
refl 19490
law 19520
subst 19493 19489 19426 19519 19521
+ 8954 8
+ 5 19054
= 19523 19524
spec 19507 1 19508
spec 19525 19481 19526
subst 19488 19490 19427 19522 19527
+ 127 19127
+ 283 19529
+ 142 19130
+ 8954 19531
= 19532 19054
= 19531 1
+ 127 19126
+ 1 19535
+ 142 19129
+ 5 19537
= 19538 8
= 19537 1
+ 127 8349
+ 19003 19541
+ 142 937
+ 19019 19543
= 19544 19038
spec 8962 8349 8963
refl 19542
law 19547
subst 19545 19541 19480 19546 19548
+ 142 19038
+ 19019 143
= 19550 19551
+ 282 8
+ 5 1344
= 19553 19554
all 19555
spec 34 127 2859
spec 19556 19003 19557
spec 19552 8349 19558
subst 19540 19542 19481 19549 19559
refl 19536
law 19561
subst 19539 19535 19481 19560 19562
spec 19556 1 19557
spec 3421 19126 19564
subst 19534 19536 19482 19563 19565
refl 19530
law 19567
subst 19533 19529 19482 19566 19568
+ 19374 1
+ 8954 143
= 19570 19571
+ 9022 5
+ 19573 1
= 19574 19503
all 19575
spec 23 283 2859
spec 19576 127 19577
spec 19572 19127 19578
subst 19479 19530 19483 19569 19579
subst 19479 19483 19427 19528 19580
refl 19475
law 19582
subst 19478 19474 19427 19581 19583
+ 19375 1
+ 19020 19570
= 19585 19586
spec 19063 19005 19064
spec 19587 19127 19588
subst 19424 19475 19428 19584 19589
subst 19424 19428 19381 19473 19590
refl 19420
law 19592
subst 19423 19419 19381 19591 19593
+ 19376 1
+ 17 19585
= 19595 19596
spec 3527 19006 3528
spec 19597 19127 19598
subst 19378 19420 19382 19594 19599
subst 19378 19382 19010 19418 19600
+ 19007 17823
+ 19376 18995
= 19603 19595
= 18995 1
* 19120 1
* 19123 5
= 19607 1
* 19119 1
+ 55 19609
* 19122 5
+ 248 19611
= 19612 1
+ 1 19609
+ 5 19611
= 19615 8
= 19611 1
+ 13514 1283
* 6894 5
+ 19619 6908
= 19620 1
+ 19003 1283
+ 19019 6908
= 19623 19038
= 1554 8980
spec 66 282 2859
spec 19625 1 19626
refl 19622
law 19628
subst 19624 1283 8349 19627 19629
= 19620 10110
= 19619 1
* 142 8349
* 282 937
= 19634 1
* 2882 282
* 283 1
* 5 1283
= 19637 19638
spec 85 142 6073
spec 19639 282 19640
* 1428 282
* 2054 599
= 19643 8980
spec 13484 1 13485
refl 19642
law 19646
subst 19644 1428 2882 19645 19647
= 1 19643
spec 15466 1 15467
spec 6131 282 19650
subst 19649 19642 19633 19651 19647
subst 19635 19642 19636 19648 19652
subst 19635 19636 19003 19641 19653
* 282 6908
= 19655 1283
refl 13515
law 19657
subst 19656 1283 8349 19627 19658
* 6894 1
* 282 1554
= 19660 19661
spec 15466 282 15467
spec 19662 1 19663
subst 19632 13515 19633 19659 19664
subst 19632 19633 19003 19654 19665
refl 19618
law 19667
subst 19631 13514 19003 19666 19668
subst 19621 19622 19126 19630 19669
* 19122 1
+ 19660 1554
= 19671 19672
* 19276 1
* 19057 1
+ 19675 59
= 19674 19676
all 19677
spec 80 6832 2859
spec 19678 282 19679
spec 19673 1 19680
subst 19617 19618 19126 19670 19681
refl 19614
law 19683
subst 19616 19609 19126 19682 19684
+ 1 19611
= 19612 19686
refl 19610
law 19688
subst 19687 55 1 10919 19689
subst 19613 19614 19127 19685 19690
* 19123 1
+ 55 19671
= 19692 19693
spec 19325 19119 19326
spec 19694 1 19695
subst 19608 19610 19127 19691 19696
= 18995 64
subst 19698 17251 19120 19358 18998
subst 19605 19606 19127 19697 19699
refl 19602
law 19701
subst 19604 17823 19127 19700 19702
+ 1 18995
= 19001 19704
= 18992 1
= 18992 8280
= 18991 1
= 18991 70
refl 18986
law 19710
subst 19709 17251 19120 19358 19711
subst 19708 19153 19014 19197 19712
refl 18987
law 19714
subst 19707 18986 19014 19713 19715
subst 19706 19041 19007 19075 19716
+ 18987 17823
refl 19718
law 19719
subst 19705 18987 19007 19717 19720
subst 19002 19602 19373 19703 19721
subst 19002 19373 19010 19601 19722
subst 19002 19010 18980 19372 19723
subst 18994 17823 17 19000 19724
subst 18985 18987 599 18990 19725
mp 18981 18982 19726
intro 19727
mp 18978 2859 19728
intro 19729
gen 19730
mp 18972 2859 19731
intro 19732
dne 19733
mp 18969 2859 19734
intro 19735
gen 19736
mp 552 18965 19737
intro 19738
dne 19739
mp 566 18959 19740
intro 19741
intro 19742
intro 19743
gen 19744
gen 19745
gen 19746
gen 19747
gen 19748
mp 576 18952 19749
intro 19750
* 753 2180
+ 127 19752
= 19753 1
* 127 127
* 17 19755
* 1 19756
+ 17 2307
+ 5 19758
+ 19757 19759
+ 6062 19760
+ 6053 19761
+ 64 19762
* 5 2180
+ 19764 127
* 19765 648
+ 19766 17
= 1 19767
= 19767 1
+ 19757 19758
+ 6062 19770
+ 6053 19771
+ 64 19772
+ 19773 5
* 5 2302
* 142 142
* 127 19776
* 5 19777
+ 127 6064
+ 19778 19779
+ 6065 19780
+ 19775 19781
+ 6069 19782
+ 19783 17
= 19784 1
+ 19772 5
+ 64 19786
+ 19782 17
+ 6069 19788
+ 6069 1
= 19789 19790
= 19788 1
+ 19771 5
+ 6053 19793
+ 19781 17
+ 19775 19795
+ 19775 1
= 19796 19797
= 19795 1
+ 19770 5
+ 6062 19800
+ 19780 17
+ 6065 19802
+ 6065 1
= 19803 19804
= 19802 1
+ 19758 5
+ 19757 19807
+ 19779 17
+ 19778 19809
+ 19778 1
= 19810 19811
= 19809 1
+ 5 2307
+ 17 19814
+ 127 25
= 19816 3524
spec 3422 5 3423
spec 19817 2307 19818
+ 2307 5
+ 17 19820
+ 6064 17
+ 127 19822
= 19823 128
+ 6064 1
+ 1 6064
= 19825 19826
spec 15 2307 2859
spec 19827 5 19828
refl 19821
law 19830
subst 19824 19820 19814 19829 19831
+ 19779 1
+ 127 19825
= 19833 19834
spec 14302 2307 14303
spec 19835 5 19836
subst 19813 19821 19815 19832 19837
subst 19813 19815 19759 19819 19838
refl 19808
law 19840
subst 19812 19807 19759 19839 19841
+ 19780 1
+ 19778 19833
= 19843 19844
* 282 282
* 142 19846
* 17 19847
+ 19848 5
+ 19849 1
+ 19848 8
= 19850 19851
all 19852
spec 23 19757 2859
spec 19853 19758 19854
spec 19845 5 19855
subst 19806 19808 19760 19842 19856
refl 19801
law 19858
subst 19805 19800 19760 19857 19859
+ 19781 1
+ 6065 19843
= 19861 19862
* 17 6832
+ 19864 5
+ 19865 1
+ 19864 8
= 19866 19867
all 19868
spec 23 6062 2859
spec 19869 19770 19870
spec 19863 5 19871
subst 19799 19801 19761 19860 19872
refl 19794
law 19874
subst 19798 19793 19761 19873 19875
+ 19782 1
+ 19775 19861
= 19877 19878
* 17 884
+ 19880 5
+ 19881 1
+ 19880 8
= 19882 19883
all 19884
spec 23 6053 2859
spec 19885 19771 19886
spec 19879 5 19887
subst 19792 19794 19762 19876 19888
refl 19787
law 19890
subst 19791 19786 19762 19889 19891
+ 19783 1
+ 6069 19877
= 19893 19894
+ 19820 1
+ 2307 8
= 19896 19897
all 19898
spec 23 64 2859
spec 19899 19772 19900
spec 19895 5 19901
subst 19785 19787 19763 19892 19902
= 19767 42
= 19766 1
+ 6062 17
+ 64 19906
* 19907 3397
+ 6065 127
+ 6069 19909
* 19910 14286
= 19911 1
+ 64 6053
+ 19913 19771
+ 6069 19775
+ 19915 1
+ 6069 19797
= 19916 19917
spec 19899 6053 19900
spec 19918 19771 19919
* 64 3397
* 19906 3397
+ 19921 19922
* 6069 14286
* 19909 14286
+ 19924 19925
= 19926 1
+ 19913 19922
+ 19915 19925
= 19929 19916
= 19925 1
+ 6062 19757
+ 19932 19758
+ 6065 19778
+ 19934 1
+ 6065 19811
= 19935 19936
spec 19869 19757 19870
spec 19937 19758 19938
* 6062 3397
* 17 3397
+ 19940 19941
* 6065 14286
* 127 14286
+ 19943 19944
= 19945 1
+ 19932 19941
+ 19934 19944
= 19948 19935
= 19944 1
+ 6597 2307
* 127 51
+ 19952 6064
= 19953 19826
refl 19951
law 19955
subst 19954 6597 17 6598 19956
* 127 319
+ 19952 341
= 19958 19959
* 142 8
+ 2086 1428
= 19961 19962
all 19963
spec 74 17 2859
spec 19964 51 19965
spec 19960 127 19966
subst 19950 19951 19758 19957 19967
refl 19947
law 19969
subst 19949 19941 19758 19968 19970
+ 1 19944
= 19945 19972
= 19943 1
* 6062 51
* 6062 127
+ 19975 19976
* 6065 51
* 6065 142
+ 19978 19979
= 19980 1
+ 6062 19976
+ 6065 19979
= 19983 19804
= 19979 1
* 2307 127
* 1 19986
* 6064 142
* 5 19988
= 19989 59
spec 7085 127 7086
refl 19987
law 19992
subst 19990 19986 19756 19991 19993
* 6065 1
* 5 7083
= 19995 19996
spec 85 2307 6073
spec 19997 127 19998
subst 19985 19987 19757 19994 19999
refl 19982
law 20001
subst 19984 19976 19757 20000 20002
+ 1 19979
= 19980 20004
spec 53 6062 2859
refl 19977
law 20007
subst 20005 19975 6062 20006 20008
subst 19981 19982 19932 20003 20009
* 6065 319
+ 19978 19995
= 20011 20012
* 19864 8
* 19864 5
* 19864 1
+ 20015 20016
= 20014 20017
all 20018
spec 74 6062 2859
spec 20019 51 20020
spec 20013 127 20021
subst 19974 19977 19932 20010 20022
refl 19942
law 20024
subst 19973 19940 19932 20023 20025
subst 19946 19947 19933 19971 20026
* 19909 1
+ 19995 341
= 20028 20029
* 19865 1
+ 20016 59
= 20031 20032
all 20033
spec 80 6062 2859
spec 20034 17 20035
spec 20030 3397 20036
subst 19931 19942 19933 20027 20037
subst 19931 19933 19771 19939 20038
refl 19928
law 20040
subst 19930 19922 19771 20039 20041
+ 1 19925
= 19926 20043
= 19924 1
* 64 51
* 64 127
+ 20046 20047
* 6069 51
* 6069 142
+ 20049 20050
= 20051 1
+ 64 20047
+ 6069 20050
= 20054 19790
spec 6072 127 6074
refl 20053
law 20057
subst 20055 20047 6053 20056 20058
+ 1 20050
= 20051 20060
spec 53 64 2859
refl 20048
law 20063
subst 20061 20046 64 20062 20064
subst 20052 20053 19913 20059 20065
* 6069 319
+ 20049 6070
= 20067 20068
* 2307 8
* 2307 5
+ 20071 7051
= 20070 20072
all 20073
spec 74 64 2859
spec 20074 51 20075
spec 20069 127 20076
subst 20045 20048 19913 20066 20077
refl 19923
law 20079
subst 20044 19921 19913 20078 20080
subst 19927 19928 19914 20042 20081
* 19910 1
+ 6070 20028
= 20083 20084
* 19820 1
+ 7051 59
= 20086 20087
all 20088
spec 80 64 2859
spec 20089 19906 20090
spec 20085 3397 20091
subst 19912 19923 19914 20082 20092
subst 19912 19914 19773 19920 20093
* 19907 386
* 19910 648
= 20096 20083
spec 8962 51 8963
= 1 14289
= 14289 1
= 19336 208
refl 3477
law 20102
subst 20101 3476 127 7640 20103
addS 127 0
law 20105
subst 20100 3477 386 20104 20106
refl 3473
law 20108
subst 20099 3473 386 20107 20109
subst 3359 3473 3397 20098 20110
refl 20095
law 20112
subst 20097 386 3397 20111 20113
* 1 648
= 19766 20115
= 19765 1
+ 64 6062
+ 20118 17
+ 6069 6065
+ 20120 1
+ 6069 19804
= 20121 20122
spec 19899 6062 19900
spec 20123 17 20124
= 19765 3409
= 19764 1
* 1 19814
* 5 25
+ 6069 59
= 20129 20130
spec 73 5 19215
spec 20131 2307 20132
= 19764 59
= 2180 1
= 2180 42
refl 532
law 20137
subst 20136 436 2307 6107 20138
subst 20135 19820 19814 19829 20139
refl 535
law 20141
subst 20134 532 19814 20140 20142
subst 20127 20128 20118 20133 20143
refl 536
law 20145
subst 20126 535 20118 20144 20146
subst 20117 20119 19907 20125 20147
refl 537
law 20149
subst 20116 536 19907 20148 20150
subst 19905 20095 19908 20114 20151
subst 19905 19908 19773 20094 20152
refl 538
law 20154
subst 19904 537 19773 20153 20155
subst 19769 19774 19763 19903 20156
subst 19768 538 19763 20157 20155
+ 19757 19814
+ 6062 20159
+ 6053 20160
+ 64 20161
+ 17 20162
+ 17 6064
+ 19778 20164
+ 6065 20165
+ 19775 20166
+ 6069 20167
+ 127 20168
= 20169 1
+ 17 20161
+ 64 20171
+ 127 20167
+ 6069 20173
= 20174 19790
= 20173 1
+ 17 20160
+ 6053 20177
+ 127 20166
+ 19775 20179
= 20180 19797
= 20179 1
+ 17 20159
+ 6062 20183
+ 127 20165
+ 6065 20185
= 20186 19804
= 20185 1
+ 19757 19815
+ 127 20164
+ 19778 20190
= 20191 19811
refl 20189
law 20193
subst 20192 19815 19759 19819 20194
+ 127 19811
+ 19778 128
= 20196 20197
spec 3422 19757 3423
spec 20198 19814 20199
subst 20188 20189 19760 20195 20200
refl 20184
law 20202
subst 20187 20183 19760 20201 20203
+ 127 19804
+ 6065 128
= 20205 20206
spec 3422 6062 3423
spec 20207 20159 20208
subst 20182 20184 19761 20204 20209
refl 20178
law 20211
subst 20181 20177 19761 20210 20212
+ 127 19797
+ 19775 128
= 20214 20215
spec 3422 6053 3423
spec 20216 20160 20217
subst 20176 20178 19762 20213 20218
refl 20172
law 20220
subst 20175 20171 19762 20219 20221
+ 127 19790
+ 6069 128
= 20223 20224
spec 3422 64 3423
spec 20225 20161 20226
subst 20170 20172 19763 20222 20227
= 19753 128
= 19752 1
+ 1 1058
+ 51 20231
* 20232 19814
+ 5 6112
+ 51 20234
* 20235 20164
= 20236 1
+ 6053 19932
+ 64 20238
+ 19814 20239
+ 19775 19934
+ 6069 20241
+ 20164 20242
= 20243 1
+ 19757 2307
+ 6062 20245
+ 6053 20246
+ 64 20247
+ 5 20248
+ 19778 6064
+ 6065 20250
+ 19775 20251
+ 6069 20252
+ 17 20253
= 20254 1
+ 5 20247
+ 64 20256
+ 17 20252
+ 6069 20258
= 20259 19790
= 20258 1
+ 5 20246
+ 6053 20262
+ 17 20251
+ 19775 20264
= 20265 19797
= 20264 1
+ 5 20245
+ 6062 20268
+ 17 20250
+ 6065 20270
= 20271 19804
+ 17 19811
+ 19778 25
= 20273 20274
spec 3513 19757 3514
spec 20275 2307 20276
refl 20269
law 20278
subst 20272 20268 20159 20277 20279
+ 17 19804
+ 6065 25
= 20281 20282
spec 3513 6062 3514
spec 20283 20245 20284
subst 20267 20269 20160 20280 20285
refl 20263
law 20287
subst 20266 20262 20160 20286 20288
+ 17 19797
+ 19775 25
= 20290 20291
spec 3513 6053 3514
spec 20292 20246 20293
subst 20261 20263 20161 20289 20294
refl 20257
law 20296
subst 20260 20256 20161 20295 20297
+ 17 19790
+ 6069 25
= 20299 20300
spec 3513 64 3514
spec 20301 20247 20302
subst 20255 20257 20162 20298 20303
+ 2307 20239
+ 5 20305
+ 6064 20242
+ 17 20307
= 20308 25
= 20307 1
+ 2307 20238
+ 64 20311
+ 6064 20241
+ 6069 20313
= 20314 19790
= 20313 1
+ 2307 19932
+ 6053 20317
+ 6064 19934
+ 19775 20319
= 20320 19797
= 20319 1
+ 2307 19757
+ 6062 20323
+ 6064 19778
+ 6065 20325
= 20326 19804
spec 19827 19757 19828
refl 20324
law 20329
subst 20327 20323 20245 20328 20330
+ 6064 19804
+ 6065 19825
= 20332 20333
+ 6832 8
+ 6832 1
+ 5 20336
= 20335 20337
all 20338
spec 34 2307 2859
spec 20339 6062 20340
spec 20334 19757 20341
subst 20322 20324 20246 20331 20342
refl 20318
law 20344
subst 20321 20317 20246 20343 20345
+ 6064 19797
+ 19775 19825
= 20347 20348
spec 20339 6053 20340
spec 20349 19932 20350
subst 20316 20318 20247 20346 20351
refl 20312
law 20353
subst 20315 20311 20247 20352 20354
+ 6064 19790
+ 6069 19825
= 20356 20357
spec 20339 64 20340
spec 20358 20238 20359
subst 20310 20312 20248 20355 20360
refl 20306
law 20362
subst 20309 20305 20248 20361 20363
+ 20164 1
+ 17 19825
= 20365 20366
spec 3527 2307 3528
spec 20367 20239 20368
subst 20244 20306 20249 20364 20369
subst 20244 20249 20162 20304 20370
* 51 19814
* 20231 19814
+ 20372 20373
* 51 20164
* 20234 20164
+ 20375 20376
= 20377 1
+ 19814 20373
+ 20164 20376
= 20380 20365
= 20376 1
+ 6053 19757
+ 20118 20383
+ 19775 19778
+ 20120 20385
= 20386 1
+ 6062 20383
+ 64 20388
+ 6065 20385
+ 6069 20390
= 20391 19790
+ 6065 19797
+ 19775 19804
= 20393 20394
+ 19864 1
+ 5 20396
= 19867 20397
all 20398
spec 34 6062 2859
spec 20399 6053 20400
spec 20395 19757 20401
refl 20389
law 20403
subst 20392 20388 20238 20402 20404
spec 20123 20383 20124
subst 20387 20389 20239 20405 20406
* 1058 19814
+ 20128 20408
* 5 20164
* 6112 20164
+ 20410 20411
= 20412 1
+ 20118 20408
+ 20120 20411
= 20415 20121
= 20411 1
* 1058 5
* 1058 2307
+ 20418 20419
* 6112 17
* 6112 6064
+ 20421 20422
= 20423 1
+ 6053 20419
+ 19775 20422
= 20426 19797
= 20422 1
* 127 2307
* 1 20429
* 142 6064
* 5 20431
= 20432 59
= 20431 1
* 436 127
* 2179 142
= 20436 2882
refl 20435
law 20438
subst 20437 436 2307 6107 20439
= 1 20436
* 142 341
= 7032 20442
spec 6132 17 6133
spec 20443 127 20444
subst 20441 20435 20429 20445 20439
subst 20434 20435 19986 20440 20446
subst 20434 19986 19756 19991 20447
refl 20430
law 20449
subst 20433 20429 19756 20448 20450
spec 6115 2307 6116
subst 20428 20430 19757 20451 20452
refl 20425
law 20454
subst 20427 20419 19757 20453 20455
+ 1 20422
= 20423 20457
= 20421 1
* 5 161
= 20460 59
refl 4993
law 20462
subst 20461 163 6043 13496 20463
spec 6115 5 6116
subst 20459 4993 6053 20464 20465
refl 20420
law 20467
subst 20458 20418 6053 20466 20468
subst 20424 20425 20383 20456 20469
* 6112 25
+ 20421 6113
= 20471 20472
* 2297 8
* 2297 5
* 2297 1
+ 20475 20476
= 20474 20477
all 20478
spec 74 1058 2859
spec 20479 5 20480
spec 20473 2307 20481
subst 20417 20420 20383 20470 20482
refl 20414
law 20484
subst 20416 20408 20383 20483 20485
+ 1 20411
= 20412 20487
refl 20409
law 20489
subst 20488 20128 20118 20133 20490
subst 20413 20414 20384 20486 20491
* 20234 1
+ 59 6113
= 20493 20494
spec 79 1058 19240
spec 20495 19814 20496
subst 20382 20409 20384 20492 20497
subst 20382 20384 20239 20407 20498
refl 20379
law 20500
subst 20381 20373 20239 20499 20501
+ 1 20376
= 20377 20503
= 20375 1
* 51 2307
+ 248 20506
* 51 6064
+ 11947 20508
= 20509 1
+ 5 20506
+ 17 20508
= 20512 25
spec 56 2307 2859
refl 20511
law 20515
subst 20513 20506 2307 20514 20516
+ 1 20508
= 20509 20518
spec 56 5 2859
refl 20507
law 20521
subst 20519 248 5 20520 20522
subst 20510 20511 19814 20517 20523
* 51 25
+ 11947 55
= 20525 20526
* 51 8
+ 248 55
= 20528 20529
all 20530
spec 74 51 2859
spec 20531 5 20532
spec 20527 2307 20533
subst 20505 20507 19814 20524 20534
refl 20374
law 20536
subst 20504 20372 19814 20535 20537
subst 20378 20379 20240 20502 20538
* 20235 1
+ 55 20493
= 20540 20541
spec 19325 20231 19326
spec 20542 19814 20543
subst 20237 20374 20240 20539 20544
subst 20237 20240 20162 20371 20545
* 20232 532
* 20235 2180
= 20548 20540
refl 20547
law 20550
subst 20549 532 19814 20140 20551
* 1 2180
= 19752 20553
= 753 1
+ 20231 51
+ 20234 51
= 20557 1
+ 51 1058
+ 1 20559
+ 5 319
= 20561 3433
spec 34 1 2859
spec 33 51 20563
spec 20562 1058 20564
+ 1058 51
+ 1 20566
+ 6112 51
+ 5 20568
= 20569 8
+ 6112 1
+ 1 6112
= 20571 20572
spec 15 1058 2859
spec 20573 51 20574
refl 20567
law 20576
subst 20570 20566 20559 20575 20577
+ 20234 1
+ 5 20571
= 20579 20580
spec 22 1058 19113
spec 20581 51 20582
subst 20558 20567 20560 20578 20583
subst 20558 20560 20232 20565 20584
s 20231
= 1 20557
+ 20231 0
s 20588
+ 20234 0
s 20590
= 20591 208
add0 20231
law 20593
refl 20589
law 20595
subst 20592 20588 20231 20594 20596
addS 20231 0
law 20598
subst 20558 20589 20586 20597 20599
refl 20556
law 20601
subst 20587 20556 20586 20600 20602
= 753 208
= 655 1
* 3397 1
* 14286 5
= 20607 1
+ 55 341
+ 248 2086
= 20610 1
+ 1 341
+ 5 2086
= 20613 8
refl 20612
law 20615
subst 20614 341 1058 6121 20616
+ 1 2086
= 20610 20618
refl 20609
law 20620
subst 20619 55 1 10919 20621
subst 20611 20612 20231 20617 20622
* 14286 1
+ 55 1428
= 20624 20625
spec 19325 127 19326
spec 20626 1 20627
subst 20608 20609 20231 20623 20628
= 655 64
refl 391
law 20631
subst 20630 386 3397 20111 20632
subst 20605 20606 20231 20629 20633
refl 531
law 20635
subst 20604 391 20231 20634 20636
subst 20555 20586 20556 20603 20637
subst 20555 20556 20232 20585 20638
refl 533
law 20640
subst 20554 531 20232 20639 20641
subst 20230 20547 20233 20552 20642
subst 20230 20233 20162 20546 20643
refl 534
law 20645
subst 20229 533 20162 20644 20646
subst 19754 20163 19763 20228 20647
subst 19754 19763 538 20158 20648
gen 20649
gen 20650
gen 20651
gen 20652
mp 543 19751 20653
intro 20654
imp 510 18555
all 20656
imp 20657 89
all 20658
imp 20659 89
imp 219 20660
all 20661
spec 20661 1 2859
spec 107 1 2859
mp 107 20663 20664
intro 20665
imp 390 18555
all 20667
imp 20668 89
all 20669
imp 20670 89
imp 466 20671
imp 20661 20672
all 20673
= 7 0
imp 20675 89
all 20676
imp 20677 89
imp 20678 521
all 20679
imp 20680 89
all 20681
imp 20682 89
imp 112 20683
ind 20661
s 8170
* 20686 1
* 268 0
s 20688
= 20687 20689
imp 20690 89
all 20691
imp 20692 89
imp 20678 20693
all 20694
spec 20681 0 2859
spec 196 1 2859
imp 112 201
imp 266 20698
spec 7253 0 7254
spec 20699 1 20700
mp 20678 20701 2859
mp 112 20702 8387
mp 195 20697 20703
intro 20704
dne 20705
intro 20706
gen 20707
mp 20695 20696 20708
intro 20709
intro 20710
mp 20684 20685 20711
spec 17782 5 17783
mp 117 20713 17785
mp 466 20714 2859
mp 219 2859 20715
* 17278 17
s 20717
= 18565 20718
imp 20719 89
all 20720
imp 20721 89
imp 7234 20722
all 20723
imp 20724 89
all 20725
imp 20726 89
* 471 5
= 20728 18751
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
all 20733
* 601 5
= 20735 18762
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 2148 20742
imp 18698 20743
imp 17276 20744
imp 7304 20745
imp 8160 2672
imp 332 20747
all 20748
* 772 5
s 18787
= 20750 20751
imp 20752 89
all 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
imp 466 20758
imp 7221 20759
imp 20749 20760
imp 3211 20761
all 20762
imp 451 2391
imp 332 20764
all 20765
* 805 5
* 16589 1
s 20768
= 20767 20769
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 466 20776
imp 462 20777
imp 20766 20778
imp 3215 20779
all 20780
all 20781
spec 487 127 2859
spec 20782 17 20783
spec 20763 17 20784
spec 20746 5 20785
mp 447 20786 2859
mp 458 20787 2859
spec 107 17 2859
mp 7118 20788 20789
mp 827 20790 2859
* 18892 17
s 20792
= 18920 20793
imp 20794 89
all 20795
imp 20796 89
imp 10365 20797
all 20798
imp 20799 89
all 20800
imp 20801 89
= 7 876
imp 20803 89
all 20804
imp 20805 89
* 17535 1
* 17566 17
s 20808
= 20807 20809
imp 20810 89
all 20811
imp 20812 89
imp 20806 20813
all 20814
imp 20815 89
all 20816
imp 20817 89
* 142 20793
+ 20819 17
* 18892 20820
s 20821
= 18920 20822
imp 20823 89
all 20824
imp 20825 89
imp 10365 20826
all 20827
* 17 18751
+ 20829 1
spec 20816 20830 2859
* 805 1
= 20832 5
imp 20833 89
all 20834
imp 20835 89
s 18995
* 18614 20837
* 127 20837
+ 20839 5
* 17278 20840
s 20841
= 1 20822
* 18892 1
s 20844
* 142 20845
+ 20846 1
* 18892 20847
s 20848
* 18894 20845
= 20849 20850
* 17566 1
s 20852
* 5 20853
+ 20854 1
* 17566 20855
s 20856
* 17566 5
s 20858
* 20859 20853
= 20857 20860
all 20861
spec 498 17278 2859
spec 20862 127 20863
spec 20851 5 20864
refl 20842
law 20866
subst 20843 20842 20838 20865 20867
imp 1897 89
* 18894 20793
= 18920 20870
imp 20871 89
all 20872
imp 20873 89
* 17566 282
s 20875
= 20832 20876
imp 20877 89
all 20878
imp 20879 89
* 20876 5
= 20832 20881
imp 20882 89
all 20883
imp 20884 89
imp 20880 20885
= 18844 17
imp 20887 89
all 20888
imp 20889 89
= 18844 69
imp 20891 89
all 20892
imp 20893 89
imp 20890 20894
all 20895
* 208 599
s 20897
spec 352 20898 2859
spec 20896 18614 20899
spec 20886 20837 20900
= 20807 20876
imp 20902 89
all 20903
imp 20904 89
imp 7692 20905
spec 20906 1 2859
spec 224 142 18509
spec 354 142 7235
mp 10365 20909 2859
mp 11985 20908 20910
mp 20869 20911 2859
mp 2188 20907 20912
mp 18924 20901 20913
mp 20874 2859 20914
intro 20915
* 17566 127
s 20917
* 20876 20918
= 20807 20919
imp 20920 89
all 20921
imp 20922 89
subst 7196 1 142 2859 8454
* 876 777
s 20925
* 20926 1
= 20927 5
imp 20928 89
all 20929
imp 20930 89
* 20837 18614
= 1 20870
* 18894 1
* 1 18894
= 20934 20935
spec 66 18614 2859
spec 20936 20837 20937
refl 20838
law 20939
subst 20933 20838 20932 20938 20940
* 16559 1
= 20942 20793
imp 20943 89
all 20944
imp 20945 89
= 20927 20918
imp 20947 89
all 20948
imp 20949 89
* 20918 5
= 20927 20951
imp 20952 89
all 20953
imp 20954 89
imp 20950 20955
* 1296 810
s 20957
* 20958 1
= 20959 17
imp 20960 89
all 20961
imp 20962 89
= 20959 69
imp 20964 89
all 20965
imp 20966 89
imp 20963 20967
all 20968
spec 352 16530 2859
spec 20969 20837 20970
spec 20956 18614 20971
* 16530 17
= 20973 20837
spec 20944 17 2859
mp 20974 20975 2859
intro 20976
mp 20946 20972 20977
subst 20931 20932 20838 20941 20978
subst 20923 142 1 20924 20979
mp 20874 2859 20980
intro 20981
mp 20869 20916 20982
intro 20983
dne 20984
subst 20836 20838 20842 20868 20985
intro 20986
gen 20987
mp 20828 20831 20988
intro 20989
mp 20818 2859 20990
intro 20991
gen 20992
mp 20731 2859 20993
intro 20994
dne 20995
mp 20802 2859 20996
intro 20997
gen 20998
mp 20734 20791 20999
intro 21000
dne 21001
mp 20727 2859 21002
intro 21003
gen 21004
mp 20659 20716 21005
intro 21006
dne 21007
intro 21008
intro 21009
gen 21010
mp 20674 20712 21011
mp 20662 20666 21012
intro 21013
intro 21014
gen 21015
gen 21016
mp 530 20655 21017
intro 21018
s 163
* 17 21020
+ 21021 5
* 127 21022
s 21023
= 21024 1
* 17 17
* 5 21026
* 1 21027
+ 1379 6069
+ 21028 21029
+ 51 21030
s 436
* 21032 21020
= 1 21033
= 21033 1
+ 51 6069
+ 51 1379
* 21036 21037
+ 51 2307
+ 51 6043
* 21039 21040
= 21041 1
+ 21028 6069
+ 21037 21043
* 5 19756
+ 21045 2307
+ 21040 21046
= 21047 1
+ 1379 21043
+ 51 21049
+ 6043 21046
+ 51 21051
= 21052 319
+ 21045 1
+ 6043 21054
+ 6043 1
+ 21045 21056
= 21055 21057
+ 2302 8
+ 2302 1
+ 5 21060
= 21059 21061
all 21062
spec 34 1379 2859
spec 21063 21028 21064
spec 21058 6069 21065
refl 21050
law 21067
subst 21053 21049 21030 21066 21068
+ 21040 1
+ 51 21056
= 21070 21071
spec 3435 1379 3436
spec 21072 21043 21073
subst 21048 21050 21031 21069 21074
* 51 21037
* 6069 21037
+ 21076 21077
* 51 21040
* 2307 21040
+ 21079 21080
= 21081 1
+ 21037 21077
+ 21040 21080
= 21084 21070
= 21080 1
+ 6069 21028
+ 2307 1
+ 1 2307
= 21088 21089
spec 15 6069 2859
spec 21090 21028 21091
* 6069 1379
+ 20049 21093
* 2307 51
* 2307 6043
+ 21095 21096
= 21097 1
+ 6069 21093
+ 2307 21096
= 21100 21088
= 21096 1
* 1 21026
* 5 21103
* 5 19755
* 17 21105
= 21106 1
* 64 21026
spec 6072 21026 6074
* 59 21026
* 69 19755
* 1 19755
= 21111 21112
refl 21110
law 21114
subst 21113 59 64 6082 21115
= 1 21111
spec 84 21026 6092
subst 21117 21110 21104 21118 21115
subst 21107 21110 21108 21116 21119
subst 21107 21108 21028 21109 21120
* 17 1379
* 5 21122
* 127 6043
* 17 21124
= 21125 70
= 21124 1
* 1379 17
spec 7060 17 7061
* 70 17
* 163 127
= 21131 1058
refl 21130
law 21133
subst 21132 70 1379 6684 21134
= 1 21131
spec 6089 17 7072
subst 21136 21130 21122 21137 21134
subst 21127 21130 21128 21135 21138
subst 21127 21128 21103 21129 21139
refl 21123
law 21141
subst 21126 21122 21103 21140 21142
spec 9098 1379 9099
subst 21102 21123 21104 21143 21144
subst 21102 21104 21028 21121 21145
refl 21099
law 21147
subst 21101 21093 21028 21146 21148
+ 1 21096
= 21097 21150
spec 53 6069 2859
refl 21094
law 21153
subst 21151 20049 6069 21152 21154
subst 21098 21099 21087 21149 21155
* 2307 319
+ 21095 7051
= 21157 21158
* 6064 8
+ 7052 7083
= 21160 21161
all 21162
spec 74 6069 2859
spec 21163 51 21164
spec 21159 1379 21165
subst 21086 21094 21087 21156 21166
subst 21086 21087 21043 21092 21167
refl 21083
law 21169
subst 21085 21077 21043 21168 21170
+ 1 21080
= 21081 21172
= 21079 1
* 51 51
* 51 1379
+ 21175 21176
* 51 6043
+ 21175 21178
= 21179 1
+ 51 21176
+ 51 21178
= 21182 319
spec 56 1379 2859
refl 21181
law 21185
subst 21183 21176 1379 21184 21186
+ 1 21178
= 21179 21188
spec 56 51 2859
refl 21177
law 21191
subst 21189 21175 51 21190 21192
subst 21180 21181 21037 21187 21193
* 51 319
+ 21175 55
= 21195 21196
spec 20531 51 20532
spec 21197 1379 21198
subst 21174 21177 21037 21194 21199
refl 21078
law 21201
subst 21173 21076 21037 21200 21202
subst 21082 21083 21044 21171 21203
* 21039 1
+ 55 7051
= 21205 21206
spec 19325 6069 19326
spec 21207 21037 21208
subst 21042 21078 21044 21204 21209
subst 21042 21044 21031 21075 21210
* 21036 489
* 21039 21020
= 21213 21205
= 21020 1
+ 1379 51
+ 1 6043
= 21056 21217
spec 15 1379 2859
spec 21218 51 21219
s 1379
+ 6043 51
= 1 21222
= 21222 1
+ 1379 0
s 21225
+ 6043 0
s 21227
= 21228 208
add0 1379
law 21230
refl 21226
law 21232
subst 21229 21225 1379 21231 21233
addS 1379 0
law 21235
subst 21224 21226 21221 21234 21236
refl 21216
law 21238
subst 21223 21216 21221 21237 21239
= 21020 208
refl 489
law 21242
subst 21241 70 1379 6684 21243
subst 21215 21221 21216 21240 21244
subst 21215 21216 21037 21220 21245
refl 21212
law 21247
subst 21214 489 21037 21246 21248
* 1 21020
= 21033 21250
= 21032 1
+ 6069 51
spec 21090 51 21091
s 6069
+ 2307 51
= 1 21256
= 21256 1
+ 6069 0
s 21259
+ 2307 0
s 21261
= 21262 208
add0 6069
law 21264
refl 21260
law 21266
subst 21263 21259 6069 21265 21267
addS 6069 0
law 21269
subst 21258 21260 21255 21268 21270
refl 21253
law 21272
subst 21257 21253 21255 21271 21273
= 21032 208
refl 494
law 21276
subst 21275 69 6069 6565 21277
subst 21252 21255 21253 21274 21278
subst 21252 21253 21036 21254 21279
refl 495
law 21281
subst 21251 494 21036 21280 21282
subst 21035 21212 21038 21249 21283
subst 21035 21038 21031 21211 21284
subst 21034 495 21031 21285 21282
+ 21030 51
+ 6043 2307
+ 21045 21288
+ 21289 51
= 21290 1
+ 51 21029
+ 21028 21292
+ 21045 319
+ 51 21054
= 21294 21295
* 17 19777
+ 21297 8
+ 21297 1
+ 5 21299
= 21298 21300
all 21301
spec 34 21028 2859
spec 21302 51 21303
spec 21296 21029 21304
+ 21029 51
+ 21028 21306
+ 21288 51
+ 21045 21308
= 21309 21054
= 21308 1
+ 1379 21036
+ 6043 319
= 21313 21071
spec 21063 51 21064
spec 21314 6069 21315
+ 1379 21253
+ 6043 21256
= 21318 21056
refl 21317
law 21320
subst 21319 21253 21036 21254 21321
+ 21288 1
+ 6043 21088
= 21323 21324
+ 2302 5
+ 21326 1
= 21327 21059
all 21328
spec 23 1379 2859
spec 21329 6069 21330
spec 21325 51 21331
subst 21311 21317 21312 21322 21332
subst 21311 21312 21292 21316 21333
refl 21307
law 21335
subst 21310 21306 21292 21334 21336
+ 21289 1
+ 21045 21323
= 21338 21339
+ 21297 5
+ 21341 1
= 21342 21298
all 21343
spec 23 21028 2859
spec 21344 21029 21345
spec 21340 51 21346
subst 21291 21307 21293 21337 21347
subst 21291 21293 21031 21305 21348
s 21030
= 1 21290
+ 21030 0
s 21352
+ 21289 0
s 21354
= 21355 208
add0 21030
law 21357
refl 21353
law 21359
subst 21356 21352 21030 21358 21360
addS 21030 0
law 21362
subst 21291 21353 21350 21361 21363
refl 21287
law 21365
subst 21351 21287 21350 21364 21366
= 21024 208
= 21023 1
* 1 6069
+ 21370 5
+ 1 21371
* 17 21372
+ 6059 17
+ 5 21374
* 127 21375
= 21376 1
* 17 21371
+ 70 21378
* 127 21374
+ 163 21380
= 21381 1
+ 1379 21378
+ 6043 21380
= 21384 21056
= 21380 1
* 17 21370
+ 21387 69
* 127 6059
+ 21389 436
= 21390 1
+ 21028 69
+ 21045 436
= 21393 21054
refl 21392
law 21395
subst 21394 69 6069 6565 21396
+ 1 436
= 21390 21398
= 21389 1
* 17 6069
* 1 21401
* 5 20429
= 21403 59
= 20429 1
* 6069 17
spec 9098 17 9099
* 69 17
= 20435 1058
refl 21408
law 21410
subst 21409 69 6069 6565 21411
= 1 20435
spec 9108 17 9109
subst 21413 21408 21401 21414 21411
subst 21405 21408 21406 21412 21415
subst 21405 21406 21027 21407 21416
refl 21402
law 21418
subst 21404 21401 21027 21417 21419
* 1379 6069
spec 7060 6069 7061
* 70 6069
* 163 2307
= 21424 6062
refl 21423
law 21426
subst 21425 70 1379 6684 21427
= 1 21424
spec 6089 6069 7072
subst 21429 21423 21387 21430 21427
subst 21400 21423 21421 21428 21431
subst 21400 21421 21402 21422 21432
subst 21400 21402 21028 21420 21433
refl 21388
law 21435
subst 21399 21387 21028 21434 21436
subst 21391 21392 21043 21397 21437
+ 6059 1
* 127 21439
+ 21389 341
= 21440 21441
spec 19964 21370 19965
spec 21442 5 21443
subst 21386 21388 21043 21438 21444
refl 21383
law 21446
subst 21385 21378 21043 21445 21447
+ 1 21380
= 21381 21449
refl 21379
law 21451
subst 21450 70 1379 6684 21452
subst 21382 21383 21049 21448 21453
spec 19964 1 19965
spec 19178 21371 21455
subst 21377 21379 21049 21454 21456
subst 21377 21049 21030 21066 21457
= 21023 341
= 21022 1
+ 21371 1
+ 21374 5
= 21462 1
+ 21370 13
+ 6059 8
+ 5 21439
= 21465 21466
* 17 6064
+ 21468 8
+ 21468 1
+ 5 21470
= 21469 21471
all 21472
spec 34 21370 2859
spec 21473 1 21474
spec 21467 5 21475
+ 21370 8
+ 6059 18
= 21478 21439
refl 21477
law 21480
subst 21479 8 13 9813 21481
+ 21374 1
+ 6059 25
= 21483 21484
+ 21468 5
+ 21486 1
= 21487 21469
all 21488
spec 23 21370 2859
spec 21489 5 21490
spec 21485 1 21491
subst 21463 21477 21464 21482 21492
subst 21463 21464 21372 21476 21493
= 21022 13
= 21021 1
* 5 21037
* 17 21040
= 21498 1
+ 5 21370
spec 3445 21370 3446
* 5 1379
+ 19163 21502
* 17 6043
+ 6597 21504
= 21505 1
+ 5 21502
+ 17 21504
= 21508 25
= 21504 1
* 64 17
spec 6072 17 6074
* 59 17
* 69 127
= 21514 1058
refl 21513
law 21516
subst 21515 59 64 6082 21517
= 1 21514
spec 84 17 6092
subst 21519 21513 21502 21520 21517
subst 21510 21513 21511 21518 21521
subst 21510 21511 21370 21512 21522
refl 21507
law 21524
subst 21509 21502 21370 21523 21525
+ 1 21504
= 21505 21527
refl 21503
law 21529
subst 21528 19163 5 14027 21530
subst 21506 21507 21500 21526 21531
spec 19194 1379 19195
subst 21499 21503 21500 21532 21533
subst 21499 21500 21371 21501 21534
= 21021 70
refl 490
law 21537
subst 21536 489 21037 21246 21538
subst 21496 21497 21371 21535 21539
refl 491
law 21541
subst 21495 490 21371 21540 21542
subst 21460 21461 21372 21494 21543
refl 492
law 21545
subst 21459 491 21372 21544 21546
subst 21369 21373 21030 21458 21547
refl 493
law 21549
subst 21368 492 21030 21548 21550
subst 21025 21350 21287 21367 21551
subst 21025 21287 21031 21349 21552
subst 21025 21031 495 21286 21553
gen 21554
gen 21555
gen 21556
mp 499 21019 21557
intro 21558
* 15909 5
* 16530 1
s 21561
= 21560 21562
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
all 21567
imp 21568 89
= 58 282
imp 21570 89
all 21571
spec 17275 208 2859
mp 323 21573 2904
= 128 142
imp 21575 89
all 21576
imp 21577 89
spec 7242 127 7255
+ 208 5
= 21580 17
spec 508 5 2859
+ 6 17
= 21583 1
+ 51 13
+ 183 5
= 1 21586
= 21586 1
+ 3394 5
= 21589 1
= 3406 319
refl 3433
law 21592
subst 21591 8 13 9813 21593
+ 3394 1
= 21595 3508
spec 3435 5 3436
spec 21596 1 21597
subst 21590 3433 21585 21594 21598
= 21586 13
refl 7
law 21601
subst 21600 6 3395 3467 21602
subst 21588 3432 21585 21599 21603
subst 21587 7 21585 21604 21602
+ 319 5
spec 3435 1 3436
spec 3434 5 21607
= 21583 42
+ 1 51
spec 15 1 2859
spec 14 51 21611
= 1 3444
= 3444 1
+ 1 0
s 21615
= 3452 208
add0 1
law 21618
refl 21616
law 21620
subst 21617 21615 1 21619 21621
addS 1 0
law 21623
subst 21614 21616 208 21622 21624
refl 21610
law 21626
subst 21613 21610 208 21625 21627
subst 2912 21610 319 21612 21628
refl 21580
law 21630
subst 21609 208 319 21629 21631
subst 21584 21606 21585 21608 21632
subst 21584 21585 7 21605 21633
subst 21584 7 17 2859 21634
mp 21581 21582 21635
intro 21636
mp 510 21579 21637
mp 21578 21638 2859
mp 2148 21574 21639
* 17417 5
s 20942
= 21641 21642
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
all 21647
imp 21648 89
* 15909 1
* 15908 15908
* 15908 21651
s 21652
= 21650 21653
imp 21654 89
all 21655
= 319 15908
imp 21657 89
all 21658
imp 21659 89
spec 434 467 2859
= 319 655
imp 21662 89
all 21663
imp 21664 89
imp 332 21665
imp 8100 21666
spec 339 183 2859
spec 21667 282 21668
mp 8096 21669 18729
mp 3211 21670 2859
mp 21660 21661 21671
* 650 777
s 21673
* 21674 5
s 20927
= 21675 21676
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
* 648 17
* 648 17416
* 21684 21685
+ 21686 5
* 17417 21687
= 21688 21642
imp 21689 89
all 21690
imp 21691 89
* 386 15908
* 8197 21693
+ 21694 1
spec 21681 21695 2859
* 15909 21695
* 16530 21694
s 21698
= 21697 21699
spec 21690 21694 2859
= 21688 1
* 15909 21694
+ 21703 21650
* 17417 21686
+ 21705 21641
= 21706 1
+ 21703 21653
* 17416 17416
* 17416 21709
s 21710
+ 21705 21711
= 21712 1
* 600 21694
s 21714
+ 21703 21715
* 16468 21686
s 21717
+ 21705 21718
= 21719 1
+ 15909 600
* 21721 21694
s 21722
+ 17417 16468
* 21724 21686
s 21725
* 1 21686
s 21727
= 21726 21728
= 1 16559
= 16559 1
* 3369 599
s 21732
+ 648 386
* 21734 606
s 21735
= 21736 1
+ 15908 600
s 21738
= 1 21724
+ 17417 1
+ 17416 1
s 21742
= 21741 21743
spec 11 15908 2859
spec 21744 600 21745
refl 21721
law 21747
subst 21740 21721 21739 21746 21748
= 21736 208
* 21734 1
+ 658 391
= 21751 21752
+ 650 5
* 21754 1
+ 18002 59
= 21755 21756
all 21757
spec 80 386 2859
spec 21758 183 21759
spec 21753 599 21760
refl 21733
law 21762
subst 21750 21732 21738 21761 21763
subst 21737 21739 21721 21749 21764
s 8973
= 16559 21766
+ 386 17
s 21768
= 1 21734
addS 386 17
law 21771
refl 3369
law 21773
subst 21770 3369 21769 21772 21774
= 650 208
+ 648 127
= 1 21777
refl 21768
law 21779
subst 21778 21768 142 2859 21780
refl 648
law 21782
subst 21776 142 21768 21781 21783
subst 19332 21769 3369 21775 21784
refl 16530
law 21786
subst 21767 648 3369 21785 21787
subst 21731 21733 21721 21765 21788
subst 21730 16530 21721 21789 21787
refl 21723
law 21791
subst 21729 21721 16530 21790 21792
+ 21703 21714
s 21794
+ 21705 21717
s 21796
= 21797 208
= 1 21725
* 21724 1
* 17417 1
* 16468 1
+ 21801 21802
= 21800 21803
+ 21674 5
* 21805 1
* 21674 1
+ 21807 59
= 21806 21808
all 21809
spec 80 15909 2859
spec 21810 600 21811
spec 21804 21694 21812
refl 21722
law 21814
subst 21799 21722 21794 21813 21815
refl 21795
law 21817
subst 21798 21794 21722 21816 21818
addS 21703 21714
law 21820
subst 21720 21795 21723 21819 21821
subst 21720 21723 21699 21793 21822
+ 21705 208
= 21712 21824
= 1 21717
= 21717 1
* 183 8197
* 599 21693
* 21828 21829
* 606 21685
* 1 21831
= 21832 21710
* 386 21684
= 1 21834
= 21834 1
* 386 8182
* 386 17
* 648 21838
= 21839 658
refl 21837
law 21841
subst 21840 8182 599 2859 21842
+ 6059 6043
+ 6069 21844
+ 5 21845
= 1 21839
= 21839 1
+ 5 6069
* 3397 21849
* 14286 19758
= 21851 1
+ 21849 21844
+ 19758 1
+ 17 21088
= 21854 21855
spec 3527 6069 3528
spec 21856 21844 21857
* 51 21849
* 127 21849
+ 21859 21860
* 51 19758
* 142 19758
+ 21862 21863
= 21864 1
+ 21849 21860
+ 19758 21863
= 21867 21854
= 21863 1
+ 6043 6059
+ 1 2302
= 21060 21871
spec 15 6043 2859
spec 21872 6059 21873
* 127 6069
+ 163 21875
* 142 2307
+ 161 21877
= 21878 1
+ 6043 21875
+ 2302 21877
= 21881 21060
= 21877 1
* 5 436
* 17 2179
= 21885 70
refl 21884
law 21887
subst 21886 436 2307 6107 21888
* 6043 17
spec 6145 17 6146
* 163 17
* 161 127
= 21893 1058
refl 21892
law 21895
subst 21894 163 6043 13496 21896
= 1 21893
spec 13502 17 13503
subst 21898 21892 21875 21899 21896
subst 21883 21892 21890 21897 21900
subst 21883 21890 21884 21891 21901
subst 21883 21884 6059 21889 21902
refl 21880
law 21904
subst 21882 21875 6059 21903 21905
+ 1 21877
= 21878 21907
refl 21876
law 21909
subst 21908 163 6043 13496 21910
subst 21879 21880 21870 21906 21911
* 142 25
+ 161 1428
= 21913 21914
* 282 8
+ 2054 1283
= 21916 21917
all 21918
spec 74 127 2859
spec 21919 5 21920
spec 21915 6069 21921
subst 21869 21876 21870 21912 21922
subst 21869 21870 21844 21874 21923
refl 21866
law 21925
subst 21868 21860 21844 21924 21926
+ 1 21863
= 21864 21928
= 21862 1
* 51 6069
+ 248 21931
+ 11947 20506
= 21933 1
+ 5 21931
+ 17 20506
= 21936 25
spec 56 6069 2859
refl 21935
law 21939
subst 21937 21931 6069 21938 21940
+ 1 20506
= 21933 21942
refl 21932
law 21944
subst 21943 248 5 20520 21945
subst 21934 21935 21849 21941 21946
spec 20527 6069 20533
subst 21930 21932 21849 21947 21948
refl 21861
law 21950
subst 21929 21859 21849 21949 21951
subst 21865 21866 21853 21927 21952
spec 20626 21849 20627
subst 21852 21861 21853 21953 21954
subst 21852 21853 21846 21858 21955
* 3397 8182
* 14286 21838
= 21958 20624
= 21838 1
* 3394 5
* 3397 17
= 21962 1
+ 248 69
+ 11947 436
= 21965 1
+ 5 69
+ 17 436
= 21968 25
refl 21967
law 21970
subst 21969 69 6069 6565 21971
= 21965 21398
refl 21964
law 21974
subst 21973 248 5 20520 21975
subst 21966 21967 21849 21972 21976
= 20606 20609
spec 19325 17 19326
spec 21978 5 21979
subst 21963 21964 21849 21977 21980
= 21838 1379
refl 8182
law 21983
subst 21982 183 3394 3490 21984
subst 21960 21961 21849 21981 21985
refl 21957
law 21987
subst 21959 8182 21849 21986 21988
* 1 21838
= 21839 21990
subst 21991 386 3397 20111 21842
subst 21848 21957 21850 21989 21992
subst 21848 21850 21846 21956 21993
subst 21847 21837 21846 21994 21842
+ 5 6043
* 3394 21996
+ 17 2302
* 3397 21998
= 21999 1
+ 6069 6059
+ 21996 22001
+ 2307 21468
+ 21998 22003
= 22004 1
+ 6043 22001
+ 5 22006
+ 2302 22003
+ 17 22008
= 22009 25
= 22008 1
+ 6069 21870
+ 2302 21468
+ 2307 22013
= 22014 21088
refl 22012
law 22016
subst 22015 21870 21844 21874 22017
+ 2302 21088
+ 2307 21060
= 22019 22020
+ 884 8
+ 884 1
+ 5 22023
= 22022 22024
all 22025
spec 34 6043 2859
spec 22026 6069 22027
spec 22021 6059 22028
subst 22011 22012 21845 22018 22029
refl 22007
law 22031
subst 22010 22006 21845 22030 22032
+ 21998 1
+ 17 21060
= 22034 22035
spec 3527 6043 3528
spec 22036 22001 22037
subst 22005 22007 21846 22033 22038
* 51 21996
* 17 21996
+ 22040 22041
* 51 21998
* 127 21998
+ 22043 22044
= 22045 1
+ 21996 22041
+ 21998 22044
= 22048 22034
= 22044 1
+ 69 21504
* 127 2302
+ 436 22052
= 22053 1
+ 6069 21504
+ 2307 22052
= 22056 21088
= 22052 1
* 6069 127
spec 9098 127 9099
* 436 142
= 22061 2882
refl 21514
law 22063
subst 22062 69 6069 6565 22064
= 1 22061
spec 9108 127 9109
subst 22066 21514 21504 22067 22064
subst 22058 21514 22059 22065 22068
subst 22058 22059 6059 22060 22069
refl 22055
law 22071
subst 22057 21504 6059 22070 22072
+ 1 22052
= 22053 22074
refl 22051
law 22076
subst 22075 69 6069 6565 22077
subst 22054 22055 22001 22073 22078
* 127 25
+ 436 341
= 22080 22081
spec 19964 5 19965
spec 22082 6043 22083
subst 22050 22051 22001 22079 22084
refl 22047
law 22086
subst 22049 22041 22001 22085 22087
+ 1 22044
= 22045 22089
= 22043 1
+ 248 21178
* 51 2302
+ 11947 22093
= 22094 1
+ 5 21178
+ 17 22093
= 22097 25
spec 56 6043 2859
refl 22096
law 22100
subst 22098 21178 6043 22099 22101
+ 1 22093
= 22094 22103
refl 22092
law 22105
subst 22104 248 5 20520 22106
subst 22095 22096 21996 22102 22107
spec 20527 6043 20533
subst 22091 22092 21996 22108 22109
refl 22042
law 22111
subst 22090 22040 21996 22110 22112
subst 22046 22047 22002 22088 22113
spec 21978 21996 21979
subst 22000 22042 22002 22114 22115
subst 22000 22002 21846 22039 22116
* 3394 8197
* 3397 21684
= 22119 20606
= 21684 1
* 3397 5
* 14286 17
= 22123 1
+ 248 163
+ 11947 161
= 22126 1
+ 5 163
+ 17 161
= 22129 25
refl 22128
law 22131
subst 22130 163 6043 13496 22132
+ 1 161
= 22126 22134
refl 22125
law 22136
subst 22135 248 5 20520 22137
subst 22127 22128 21996 22133 22138
spec 20626 5 20627
subst 22124 22125 21996 22139 22140
= 21684 1379
refl 8197
law 22143
subst 22142 386 3397 20111 22144
subst 22121 22122 21996 22141 22145
refl 22118
law 22147
subst 22120 8197 21996 22146 22148
* 1 21684
= 21834 22150
refl 21828
law 22152
subst 22151 183 3394 3490 22153
subst 21836 22118 21997 22149 22154
subst 21836 21997 21846 22117 22155
subst 21836 21846 21837 21995 22156
subst 21836 21837 15908 21843 22157
subst 21835 21828 15908 22158 22153
* 17416 1
= 22160 21710
= 1 21831
= 21831 1
* 599 386
* 22164 15908
* 606 648
* 22166 17416
* 1 17416
= 22167 22168
spec 8974 386 8975
refl 22165
law 22171
subst 22169 22164 15908 22170 22172
= 1 22167
* 22166 1
* 606 658
= 22175 22176
spec 9001 386 9002
spec 22177 15908 22178
subst 22174 22165 21829 22179 22172
subst 22163 22165 21651 22173 22180
refl 21829
law 22182
subst 22162 21829 21651 22181 22183
refl 21652
law 22185
subst 22161 21651 21829 22184 22186
subst 21833 15908 21828 22159 22187
* 21684 1
* 16468 22189
* 21834 2446
= 22190 22191
* 16514 59
* 655 2731
= 22193 22194
all 22195
* 14865 59
* 1031 70
= 22197 22198
all 22199
all 22200
spec 442 183 2859
spec 22201 599 22202
spec 22196 8197 22203
spec 22192 21693 22204
subst 21827 21830 21652 22188 22205
refl 21714
law 22207
subst 21826 21714 21652 22206 22208
refl 21708
law 22210
subst 21825 21652 21714 22209 22211
subst 21713 21716 21699 21823 22212
+ 21705 1
= 21706 22214
refl 21704
law 22216
subst 22215 21650 21653 2859 22217
subst 21707 21708 21699 22213 22218
+ 21686 1
* 17417 22220
+ 21705 21801
= 22221 22222
* 21674 8
+ 21675 21807
= 22224 22225
all 22226
spec 74 15909 2859
spec 22227 21694 22228
spec 22223 1 22229
subst 21702 21704 21699 22219 22230
mp 21700 21701 22231
intro 22232
mp 21692 21696 22233
intro 22234
mp 21683 2859 22235
intro 22236
gen 22237
mp 21656 21672 22238
intro 22239
dne 22240
mp 21649 2859 22241
intro 22242
gen 22243
mp 21572 21640 22244
intro 22245
dne 22246
mp 21569 2859 22247
intro 22248
gen 22249
mp 465 2859 22250
intro 22251
dne 22252
intro 22253
intro 22254
intro 22255
intro 22256
gen 22257
gen 22258
gen 22259
gen 22260
mp 488 21559 22261
intro 22262
* 2179 69
= 22264 1
* 127 83
* 127 69
* 142 22267
= 22268 1
* 127 6071
* 161 163
= 1 22271
spec 13502 70 13503
refl 438
law 22274
subst 22272 438 22270 22273 22275
= 22268 1428
= 22267 1
* 17 163
= 1 22279
= 22279 1
= 22279 70
refl 6071
law 22283
subst 22282 70 1379 6684 22284
subst 22281 21502 21370 21523 22285
subst 22280 6071 21370 22286 22284
* 17 64
= 21875 1
= 21884 59
refl 2543
law 22291
subst 22290 69 6069 6565 22292
* 1379 5
spec 7060 5 7061
* 70 5
= 21892 1379
refl 22296
law 22298
subst 22297 70 1379 6684 22299
= 1 21892
spec 6089 5 7072
subst 22301 22296 22288 22302 22299
subst 22289 22296 22294 22300 22303
subst 22289 22294 2543 22295 22304
subst 22289 2543 21370 22293 22305
= 22267 341
refl 83
law 22308
subst 22307 59 64 6082 22309
subst 22278 22288 21370 22306 22310
subst 22278 21370 6071 22287 22311
refl 22266
law 22313
subst 22277 83 6071 22312 22314
subst 22269 22270 438 22276 22315
spec 20443 59 20444
subst 22265 22266 438 22316 22317
gen 22318
gen 22319
gen 22320
gen 22321
mp 443 22263 22322
intro 22323
* 17 21026
s 22325
= 8185 22326
imp 22327 89
all 22328
imp 22329 89
s 59
* 6 22331
= 22332 429
spec 22328 22331 2859
s 64
* 208 22335
* 1 1
* 1 22337
s 22338
= 22336 22339
* 6 5
s 22341
* 3361 22342
= 22343 1
+ 22337 22338
+ 22337 22345
+ 22337 22346
+ 1 22347
+ 1 22348
+ 1 22349
+ 51 22350
+ 51 22351
* 208 208
* 208 22353
s 22354
* 6 6
* 6 22356
s 22357
= 1 22358
= 22358 1
+ 22351 51
+ 427 428
+ 427 22362
+ 427 22363
+ 5 22364
+ 5 22365
+ 5 22366
+ 51 22367
+ 22368 51
= 22369 1
+ 22350 51
+ 51 22371
+ 22367 51
+ 51 22373
= 22374 319
= 22373 1
+ 51 22349
+ 1 22377
spec 20562 22349 20564
+ 22349 51
+ 1 22380
+ 22366 51
+ 5 22382
= 22383 8
= 22382 1
+ 51 22348
+ 1 22386
spec 20562 22348 20564
+ 22348 51
+ 1 22389
+ 22365 51
+ 5 22391
= 22392 8
= 22391 1
+ 51 22347
+ 1 22395
spec 20562 22347 20564
+ 22347 51
+ 1 22398
+ 22364 51
+ 5 22400
= 22401 8
= 22400 1
+ 51 22346
+ 22337 22404
+ 427 319
+ 427 1
+ 51 22407
= 22406 22408
+ 21026 8
+ 21026 1
+ 5 22411
= 22410 22412
all 22413
spec 34 22337 2859
spec 22414 51 22415
spec 22409 22346 22416
+ 22346 51
+ 22337 22418
+ 22363 51
+ 427 22420
= 22421 22407
= 22420 1
+ 51 22345
+ 22337 22424
spec 22409 22345 22416
+ 22345 51
+ 22337 22427
+ 22362 51
+ 427 22429
= 22430 22407
= 22429 1
+ 51 22338
+ 22337 22433
spec 22409 22338 22416
+ 22338 51
+ 22337 22436
+ 428 51
+ 427 22438
= 22439 22407
+ 428 1
+ 1 428
= 22441 22442
spec 15 22338 2859
spec 22443 51 22444
refl 22437
law 22446
subst 22440 22436 22433 22445 22447
+ 22362 1
+ 427 22441
= 22449 22450
+ 21026 5
+ 22452 1
= 22453 22410
all 22454
spec 23 22337 2859
spec 22455 22338 22456
spec 22451 51 22457
subst 22432 22437 22434 22448 22458
subst 22432 22434 22424 22435 22459
refl 22428
law 22461
subst 22431 22427 22424 22460 22462
+ 22363 1
+ 427 22449
= 22464 22465
spec 22455 22345 22456
spec 22466 51 22467
subst 22423 22428 22425 22463 22468
subst 22423 22425 22404 22426 22469
refl 22419
law 22471
subst 22422 22418 22404 22470 22472
+ 22364 1
+ 427 22464
= 22474 22475
spec 22455 22346 22456
spec 22476 51 22477
subst 22403 22419 22405 22473 22478
subst 22403 22405 22395 22417 22479
refl 22399
law 22481
subst 22402 22398 22395 22480 22482
+ 22365 1
+ 5 22474
= 22484 22485
spec 22 22347 19113
spec 22486 51 22487
subst 22394 22399 22396 22483 22488
subst 22394 22396 22386 22397 22489
refl 22390
law 22491
subst 22393 22389 22386 22490 22492
+ 22366 1
+ 5 22484
= 22494 22495
spec 22 22348 19113
spec 22496 51 22497
subst 22385 22390 22387 22493 22498
subst 22385 22387 22377 22388 22499
refl 22381
law 22501
subst 22384 22380 22377 22500 22502
+ 22367 1
+ 5 22494
= 22504 22505
spec 22 22349 19113
spec 22506 51 22507
subst 22376 22381 22378 22503 22508
subst 22376 22378 22351 22379 22509
refl 22372
law 22511
subst 22375 22371 22351 22510 22512
+ 22368 1
+ 51 22504
= 22514 22515
spec 3435 22350 3436
spec 22516 51 22517
subst 22370 22372 22352 22513 22518
s 22351
= 1 22369
+ 22351 0
s 22522
+ 22368 0
s 22524
= 22525 208
add0 22351
law 22527
refl 22523
law 22529
subst 22526 22522 22351 22528 22530
addS 22351 0
law 22532
subst 22370 22523 22520 22531 22533
refl 22361
law 22535
subst 22521 22361 22520 22534 22536
= 22358 208
= 22357 1
+ 1 22337
+ 1 22540
+ 51 22541
* 319 22542
+ 5 427
+ 5 22544
+ 51 22545
* 3395 22546
= 22547 1
+ 1 22346
+ 22542 22549
+ 5 22363
+ 22546 22551
= 22552 1
+ 22541 22549
+ 51 22554
+ 22545 22551
+ 51 22556
= 22557 319
= 22556 1
+ 22540 22549
+ 1 22560
+ 22544 22551
+ 5 22562
= 22563 8
= 22562 1
+ 22337 22549
+ 1 22566
+ 427 22551
+ 5 22568
= 22569 8
+ 427 8
+ 5 22407
= 22571 22572
spec 22414 1 22415
spec 22573 22346 22574
refl 22567
law 22576
subst 22570 22566 22348 22575 22577
+ 22544 1
= 22579 22572
spec 22 22337 19113
spec 22580 22549 22581
subst 22565 22567 22349 22578 22582
refl 22561
law 22584
subst 22564 22560 22349 22583 22585
+ 22545 1
+ 5 22579
= 22587 22588
spec 22 22540 19113
spec 22589 22549 22590
subst 22559 22561 22350 22586 22591
refl 22555
law 22593
subst 22558 22554 22350 22592 22594
+ 22546 1
+ 51 22587
= 22596 22597
spec 3435 22541 3436
spec 22598 22549 22599
subst 22553 22555 22351 22595 22600
* 51 22542
* 1 22542
+ 22602 22603
* 51 22546
* 5 22546
+ 22605 22606
= 22607 1
+ 22542 22603
+ 22546 22606
= 22610 22596
= 22606 1
* 1 22541
+ 52 22613
* 5 22545
+ 19163 22615
= 22616 1
+ 1 22613
+ 5 22615
= 22619 8
= 22615 1
* 1 22540
+ 22337 22622
* 5 22544
+ 427 22624
= 22625 22407
* 5 8
+ 427 59
= 22627 22628
spec 73 1 19215
spec 22629 22337 22630
refl 22623
law 22632
subst 22626 22622 22345 22631 22633
spec 22629 22540 22630
subst 22621 22623 22346 22634 22635
refl 22618
law 22637
subst 22620 22613 22346 22636 22638
+ 1 22615
= 22616 22640
refl 22614
law 22642
subst 22641 52 1 11147 22643
subst 22617 22618 22549 22639 22644
spec 19229 22541 19230
subst 22612 22614 22549 22645 22646
refl 22609
law 22648
subst 22611 22603 22549 22647 22649
+ 1 22606
= 22607 22651
= 22605 1
* 51 22541
+ 21175 22654
* 51 22545
+ 21175 22656
= 22657 1
+ 51 22654
+ 51 22656
= 22660 319
= 22656 1
* 51 22540
+ 55 22663
* 51 22544
+ 248 22665
= 22666 1
+ 1 22663
+ 5 22665
= 22669 8
= 22665 1
* 51 22337
+ 55 22672
* 51 427
+ 248 22674
= 22675 1
+ 1 22672
+ 5 22674
= 22678 8
spec 56 22337 2859
refl 22677
law 22681
subst 22679 22672 22337 22680 22682
+ 1 22674
= 22675 22684
refl 22673
law 22686
subst 22685 55 1 10919 22687
subst 22676 22677 22540 22683 22688
spec 20531 1 20532
spec 20530 22337 22690
subst 22671 22673 22540 22689 22691
refl 22668
law 22693
subst 22670 22663 22540 22692 22694
+ 1 22665
= 22666 22696
refl 22664
law 22698
subst 22697 55 1 10919 22699
subst 22667 22668 22541 22695 22700
spec 20530 22540 22690
subst 22662 22664 22541 22701 22702
refl 22659
law 22704
subst 22661 22654 22541 22703 22705
+ 1 22656
= 22657 22707
refl 22655
law 22709
subst 22708 21175 51 21190 22710
subst 22658 22659 22542 22706 22711
spec 21197 22541 21198
subst 22653 22655 22542 22712 22713
refl 22604
law 22715
subst 22652 22602 22542 22714 22716
subst 22608 22609 22550 22650 22717
spec 19325 1 19326
spec 19324 22542 22719
subst 22548 22604 22550 22718 22720
subst 22548 22550 22351 22601 22721
* 319 22353
* 3395 22356
= 22724 19322
= 22356 1
* 319 319
* 3395 3395
= 22728 1
+ 319 22540
spec 3434 22540 21607
* 1 319
+ 21195 22732
* 51 3395
* 5 3395
+ 22734 22735
= 22736 1
+ 319 22732
+ 3395 22735
= 22739 3432
= 22735 1
+ 52 22337
+ 19163 427
+ 1 427
= 22743 22744
refl 22742
law 22746
subst 22745 52 1 11147 22747
spec 19229 1 19230
subst 22741 22742 22540 22748 22749
refl 22738
law 22751
subst 22740 22732 22540 22750 22752
+ 1 22735
= 22736 22754
= 22734 1
+ 21175 248
= 22757 1
+ 51 55
+ 51 248
= 22760 319
refl 22759
law 22762
subst 22761 55 1 10919 22763
+ 1 248
= 22757 22765
refl 21196
law 22767
subst 22766 21175 51 21190 22768
subst 22758 22759 319 22764 22769
spec 21197 1 21198
subst 22756 21196 319 22770 22771
refl 22733
law 22773
subst 22755 21195 319 22772 22774
subst 22737 22738 22730 22753 22775
spec 19324 319 22719
subst 22729 22733 22730 22776 22777
subst 22729 22730 22542 22731 22778
* 319 208
* 3395 6
= 22781 19322
refl 22780
law 22783
subst 22782 208 319 21629 22784
* 1 6
= 22356 22786
refl 22353
law 22788
subst 22787 208 319 21629 22789
subst 22726 22780 22727 22785 22790
subst 22726 22727 22542 22779 22791
refl 22723
law 22793
subst 22725 22353 22542 22792 22794
* 1 22356
= 22357 22796
refl 22354
law 22798
subst 22797 208 319 21629 22799
subst 22539 22723 22543 22795 22800
subst 22539 22543 22351 22722 22801
refl 22355
law 22803
subst 22538 22354 22351 22802 22804
subst 22360 22520 22361 22537 22805
subst 22360 22361 22352 22519 22806
subst 22359 22355 22352 22807 22804
+ 51 319
+ 51 22540
* 22809 22810
+ 51 3395
+ 51 22544
* 22812 22813
= 22814 1
+ 1 22549
+ 51 22816
+ 22810 22817
+ 5 22551
+ 51 22819
+ 22813 22820
= 22821 1
+ 22540 22817
+ 51 22823
+ 22544 22820
+ 51 22825
= 22826 319
= 22825 1
+ 22337 22817
+ 1 22829
+ 427 22820
+ 5 22831
= 22832 8
= 22831 1
+ 22337 22816
+ 51 22835
+ 427 22819
+ 51 22837
= 22838 319
= 22837 1
spec 22573 22549 22574
subst 22840 22567 22349 22578 22841
refl 22836
law 22843
subst 22839 22835 22349 22842 22844
spec 22409 22816 22416
subst 22834 22836 22377 22845 22846
refl 22830
law 22848
subst 22833 22829 22377 22847 22849
spec 22580 22817 22581
subst 22828 22830 22378 22850 22851
subst 22828 22378 22351 22379 22852
refl 22824
law 22854
subst 22827 22823 22351 22853 22855
+ 22813 1
+ 51 22579
= 22857 22858
spec 3435 22540 3436
spec 22859 22817 22860
subst 22822 22824 22352 22856 22861
* 51 22810
* 319 22810
+ 22863 22864
* 51 22813
* 3395 22813
+ 22866 22867
= 22868 1
+ 22810 22864
+ 22813 22867
= 22871 22857
= 22867 1
+ 1 22345
+ 22810 22874
+ 5 22362
+ 22813 22876
= 22877 1
+ 22540 22874
+ 51 22879
+ 22544 22876
+ 51 22881
= 22882 319
= 22881 1
+ 22337 22874
+ 1 22885
+ 427 22876
+ 5 22887
= 22888 8
spec 22573 22345 22574
refl 22886
law 22891
subst 22889 22885 22549 22890 22892
spec 22580 22874 22581
subst 22884 22886 22816 22893 22894
refl 22880
law 22896
subst 22883 22879 22816 22895 22897
spec 22859 22874 22860
subst 22878 22880 22817 22898 22899
* 1 22810
+ 22863 22901
* 5 22813
+ 22866 22903
= 22904 1
+ 22810 22901
+ 22813 22903
= 22907 22857
= 22903 1
+ 52 22622
+ 19163 22624
= 22911 1
+ 1 22622
+ 5 22624
= 22914 8
refl 22913
law 22916
subst 22915 22622 22345 22631 22917
+ 1 22624
= 22911 22919
refl 22910
law 22921
subst 22920 52 1 11147 22922
subst 22912 22913 22874 22918 22923
spec 19229 22540 19230
subst 22909 22910 22874 22924 22925
refl 22906
law 22927
subst 22908 22901 22874 22926 22928
+ 1 22903
= 22904 22930
= 22866 1
+ 21175 22663
+ 21175 22665
= 22934 1
+ 51 22663
+ 51 22665
= 22937 319
refl 22936
law 22939
subst 22938 22663 22540 22692 22940
= 22934 22696
refl 22933
law 22943
subst 22942 21175 51 21190 22944
subst 22935 22936 22810 22941 22945
spec 21197 22540 21198
subst 22932 22933 22810 22946 22947
refl 22902
law 22949
subst 22931 22863 22810 22948 22950
subst 22905 22906 22875 22929 22951
spec 19324 22810 22719
subst 22873 22902 22875 22952 22953
subst 22873 22875 22817 22900 22954
refl 22870
law 22956
subst 22872 22864 22817 22955 22957
+ 1 22867
= 22868 22959
refl 22865
law 22961
subst 22960 22863 22810 22948 22962
subst 22869 22870 22818 22958 22963
* 22812 1
+ 55 19322
= 22965 22966
spec 19325 319 19326
spec 22967 22810 22968
subst 22815 22865 22818 22964 22969
subst 22815 22818 22352 22862 22970
* 208 1
s 22972
* 22809 22973
* 22812 22342
= 22975 22965
= 22342 1
+ 22540 51
+ 22544 51
= 22979 1
+ 51 22337
+ 1 22981
spec 20562 22337 20564
+ 22337 51
+ 1 22984
+ 427 51
+ 5 22986
= 22987 8
= 22407 22744
spec 15 22337 2859
spec 22989 51 22990
refl 22985
law 22992
subst 22988 22984 22981 22991 22993
spec 22580 51 22581
subst 22980 22985 22982 22994 22995
subst 22980 22982 22810 22983 22996
s 22540
= 1 22979
+ 22540 0
s 23000
+ 22544 0
s 23002
= 23003 208
add0 22540
law 23005
refl 23001
law 23007
subst 23004 23000 22540 23006 23008
addS 22540 0
law 23010
subst 22980 23001 22998 23009 23011
refl 22978
law 23013
subst 22999 22978 22998 23012 23014
= 22342 208
= 22341 1
* 319 1
* 3395 5
= 23019 1
+ 55 22337
+ 248 427
= 23022 22744
refl 23021
law 23024
subst 23023 55 1 10919 23025
spec 19324 1 22719
subst 23020 23021 22540 23026 23027
= 22341 64
refl 22972
law 23030
subst 23029 208 319 21629 23031
subst 23017 23018 22540 23028 23032
refl 22973
law 23034
subst 23016 22972 22540 23033 23035
subst 22977 22998 22978 23015 23036
subst 22977 22978 22810 22997 23037
refl 22974
law 23039
subst 22976 22973 22810 23038 23040
* 1 22342
= 22343 23042
+ 319 51
+ 3395 51
= 23045 1
+ 51 21610
+ 51 3444
= 23048 319
refl 23047
law 23050
subst 23049 21610 319 21612 23051
spec 3434 51 21607
subst 23046 23047 22809 23052 23053
s 319
= 1 23045
+ 319 0
s 23057
+ 3395 0
s 23059
= 23060 208
add0 319
law 23062
refl 23058
law 23064
subst 23061 23057 319 23063 23065
addS 319 0
law 23067
subst 23046 23058 23055 23066 23068
refl 23044
law 23070
subst 23056 23044 23055 23069 23071
= 3361 208
subst 23073 208 319 21629 4524
subst 3362 23055 23044 23072 23074
subst 3362 23044 22809 23054 23075
* 3360 22973
refl 23077
law 23078
subst 23043 3360 22809 23076 23079
subst 22344 22974 22811 23041 23080
subst 22344 22811 22352 22971 23081
subst 22344 22352 22355 22808 23082
subst 22340 208 5 10334 23083
mp 22333 22334 23084
intro 23085
mp 22330 2859 23086
intro 23087
gen 23088
mp 211 10327 23089
intro 23090
dne 23091
intro 23092
gen 23093
mp 435 22324 23094
intro 23095
spec 213 1 2859
mp 207 23097 8457
intro 23098
gen 23099
mp 426 23096 23100
intro 23101
imp 413 89
all 23103
= 17803 17
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
imp 703 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
* 208 5
spec 403 23115 2859
spec 23114 17 23116
imp 711 89
all 23118
imp 23119 89
spec 23118 1 2859
imp 17810 711
* 468 1
+ 23123 5
= 23124 599
imp 23125 89
all 23126
imp 23127 89
imp 23128 89
imp 15638 23129
imp 23130 89
imp 23131 15647
all 23132
= 406 606
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
imp 272 23138
imp 23139 89
= 606 274
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
imp 272 23145
imp 23146 89
imp 23140 23147
all 23148
all 23149
spec 417 127 2859
spec 23150 17 23151
spec 23133 5 23152
spec 23122 1 23153
mp 413 23154 2859
mp 281 23121 23155
intro 23156
mp 23120 2859 23157
intro 23158
gen 23159
mp 23104 23117 23160
intro 23161
dne 23162
gen 23163
gen 23164
gen 23165
mp 424 23102 23166
intro 23167
mp 412 2859 17949
intro 23169
dne 23170
mp 272 2859 23171
mp 410 2859 2859
intro 23173
intro 23174
mp 412 2859 23175
intro 23176
dne 23177
spec 551 1 2859
= 1 17962
subst 23180 406 142 2859 17970
subst 8161 406 274 17971 23181
mp 275 23179 23182
intro 23183
mp 553 2859 23184
intro 23185
gen 23186
mp 409 23178 23187
intro 23188
dne 23189
mp 278 23172 23190
intro 23191
intro 23192
gen 23193
gen 23194
gen 23195
gen 23196
mp 418 23168 23197
intro 23198
= 392 183
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
imp 390 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
imp 402 23209
all 23210
= 10339 0
imp 23212 89
all 23213
imp 23214 89
imp 23215 89
imp 10338 23216
imp 23217 89
imp 23218 89
all 23219
imp 23220 89
ind 402
+ 58 0
= 23223 0
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
imp 323 23228
imp 23229 89
spec 23219 0 2859
mp 323 2859 2904
* 208 0
+ 23233 0
= 23234 0
spec 23225 0 2859
* 6 0
+ 23237 0
= 23238 1
mul0 208
law 23240
add0 23233
law 23242
subst 23239 23233 0 23241 23243
mp 23235 23236 23244
intro 23245
mp 23227 23232 23246
intro 23247
mp 23230 23231 23248
intro 23249
mp 23221 23222 23250
+ 658 5
= 23252 386
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
imp 7234 23257
imp 23258 89
imp 23259 89
all 23260
imp 23261 89
mp 396 2859 2859
intro 23263
intro 23264
mp 398 2859 23265
intro 23266
dne 23267
+ 18002 5
= 23269 648
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
imp 10365 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
= 6 386
imp 23280 89
= 15852 648
imp 23282 89
all 23283
imp 23284 89
+ 658 183
= 23286 386
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
imp 23285 23291
imp 23292 89
spec 23277 6 2859
imp 3443 89
= 15857 5
imp 23296 89
all 23297
imp 23298 89
imp 23295 23299
imp 7250 23300
spec 225 6 2859
spec 23301 386 23302
mp 17151 23303 2859
mp 23281 23304 2859
mp 23285 2859 23305
+ 391 6
= 23307 183
spec 23288 1 2859
+ 655 183
= 23310 1
s 392
s 17992
= 23313 208
refl 23312
law 23315
subst 23314 392 17 2859 23316
addS 391 5
law 23318
subst 23311 23312 183 23317 23319
mp 23308 23309 23320
intro 23321
mp 23290 23306 23322
intro 23323
mp 23293 23294 23324
intro 23325
mp 23279 2859 23326
intro 23327
+ 658 0
= 23329 386
imp 23330 89
all 23331
imp 23332 89
imp 23333 89
imp 8100 23334
imp 23335 89
spec 23277 0 2859
spec 323 127 2859
mp 8100 2859 23338
* 386 208
+ 23340 0
= 23341 183
spec 23331 208 2859
+ 18412 0
= 23344 1
+ 391 386
= 18257 1
+ 64 1
+ 64 183
= 23348 23349
= 1 648
refl 6
law 23352
subst 1932 6 386 2859 23353
subst 23351 386 6 23354 4529
+ 58 6
refl 23356
law 23357
subst 23350 6 386 23355 23358
subst 23347 23307 183 23320 23359
mulS 386 1
law 23361
add0 23340
law 23363
subst 23345 23340 23346 23362 23364
subst 23345 23346 183 23360 23365
mp 23342 23343 23366
intro 23367
mp 23333 23339 23368
intro 23369
mp 23336 23337 23370
intro 23371
mp 23279 2859 23372
intro 23373
mp 23281 23328 23374
intro 23375
dne 23376
mp 23279 2859 23377
intro 23378
gen 23379
mp 395 23268 23380
intro 23381
dne 23382
intro 23383
mp 398 2859 18148
intro 23385
dne 23386
mp 390 23384 23387
mp 23262 2859 23388
intro 23389
gen 23390
mp 401 2859 23391
intro 23392
dne 23393
intro 23394
gen 23395
mp 23211 23251 23396
gen 23397
mp 404 23199 23398
intro 23399
= 8 386
imp 23401 89
all 23402
imp 23403 89
imp 23404 371
imp 332 23405
all 23406
imp 23407 375
imp 23408 89
imp 23409 89
imp 332 23410
imp 23411 89
imp 23412 89
all 23413
imp 23414 89
imp 383 23415
all 23416
imp 1942 371
imp 332 23418
all 23419
imp 23420 215
imp 23421 89
imp 23422 89
imp 332 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
ind 383
= 59 183
imp 23430 89
all 23431
imp 23432 89
imp 1942 23433
imp 332 23434
all 23435
imp 117 89
imp 23436 23437
imp 23438 89
imp 23439 89
imp 323 23440
imp 23441 89
spec 23426 208 2859
= 319 0
imp 23444 89
all 23445
imp 23446 89
spec 196 0 2859
spec 8109 1 8110
spec 8108 0 23449
mp 332 23450 2859
mp 1942 23451 2859
mp 23447 23448 23452
intro 23453
dne 23454
intro 23455
intro 23456
gen 23457
mp 23436 2859 23458
mp 117 23459 17785
intro 23460
mp 23439 23232 23461
intro 23462
mp 23442 23443 23463
intro 23464
mp 23428 23429 23465
= 8 648
imp 23467 89
all 23468
imp 23469 89
imp 23470 371
imp 332 23471
all 23472
imp 722 89
imp 23473 23474
imp 23475 89
imp 23476 89
imp 332 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
* 5 183
= 319 23483
imp 23484 89
all 23485
imp 23486 89
* 17 386
= 59 23488
imp 23489 89
all 23490
imp 23491 89
imp 23404 23492
imp 332 23493
all 23494
= 128 23483
imp 23496 89
all 23497
imp 23498 89
imp 23499 89
imp 23495 23500
imp 23501 89
imp 23502 89
imp 23487 23503
imp 23504 89
spec 23480 22786 2859
spec 338 6 11291
mp 332 23507 2859
spec 323 5 2859
mp 8477 23508 23509
mp 23487 2859 23510
imp 1932 89
spec 6582 183 6584
imp 451 503
imp 332 23514
spec 23515 1 2859
mp 332 23516 2859
spec 354 17 7235
spec 224 183 18509
mp 23404 23519 2859
mp 23512 23520 2859
mp 390 23518 23521
mp 367 23517 23522
mp 371 23513 23523
mp 23492 2859 23524
intro 23525
= 64 23483
spec 23490 5 2859
= 1379 23488
subst 7196 1 183 2859 8454
* 1 386
= 391 23531
spec 66 183 2859
spec 23532 5 23533
subst 23529 183 1 23530 23534
mp 23527 23528 23535
intro 23536
mp 23492 2859 23537
intro 23538
mp 23512 23526 23539
intro 23540
dne 23541
intro 23542
intro 23543
gen 23544
mp 23495 2859 23545
= 8 23483
imp 23547 89
all 23548
imp 23549 89
spec 11756 1 11757
spec 18653 22786 23551
mp 136 23552 2859
spec 362 1 2859
spec 361 6 23554
mp 8477 23555 23509
mp 23550 23553 23556
mp 23499 23546 23557
intro 23558
mp 23502 23511 23559
intro 23560
mp 23505 23506 23561
intro 23562
intro 23563
mp 136 2859 2859
intro 23565
intro 23566
mp 376 2859 23567
intro 23568
dne 23569
mp 136 23564 23570
intro 23571
mp 374 2859 2859
intro 23573
intro 23574
mp 376 2859 23575
intro 23576
dne 23577
mp 374 23572 23578
intro 23579
mp 377 2859 2859
intro 23581
intro 23582
mp 379 2859 23583
intro 23584
dne 23585
mp 377 23580 23586
intro 23587
mp 379 2859 17117
intro 23589
dne 23590
mp 332 23588 23591
intro 23592
mp 380 23593 2859
mp 23482 2859 23594
intro 23595
gen 23596
mp 382 2859 23597
intro 23598
dne 23599
intro 23600
gen 23601
mp 23417 23466 23602
gen 23603
mp 385 23400 23604
intro 23605
+ 6597 1
= 23607 69
imp 23608 89
all 23609
imp 23610 89
= 25 6597
imp 23612 89
all 23613
imp 23614 89
= 128 19952
imp 23616 89
all 23617
imp 23618 89
+ 19952 1
= 23620 5
imp 23621 89
all 23622
imp 23623 89
imp 23624 136
imp 23619 23625
spec 18654 19163 18655
spec 23626 59 23627
= 5 19163
spec 18512 19163 18513
= 1 6597
refl 19163
law 23632
subst 23631 19163 5 14027 23633
mp 23629 23630 23634
mp 23615 23628 23635
= 23620 163
imp 23637 89
all 23638
imp 23639 89
imp 332 23640
imp 7118 23641
= 162 2086
imp 23643 89
all 23644
imp 23645 89
imp 123 23646
imp 18698 23647
all 23648
= 7693 163
imp 23650 89
all 23651
imp 23652 89
imp 123 23653
imp 8152 23654
all 23655
all 23656
spec 172 5 2859
spec 23657 5 23658
spec 23649 51 23659
spec 23642 1 23660
mp 7114 23661 7140
mp 332 23662 2859
mp 23611 23636 23663
intro 23664
gen 23665
gen 23666
mp 363 23606 23667
intro 23668
+ 3448 1
= 23670 3444
imp 23671 89
all 23672
imp 23673 89
= 9850 18
imp 23675 89
all 23676
imp 23677 89
imp 23678 1329
all 23679
spec 181 5 2859
spec 23680 1 23681
spec 179 51 23682
= 184 3444
imp 23684 89
all 23685
imp 23686 89
= 23670 183
imp 23688 89
all 23689
imp 23690 89
+ 3473 1
= 23692 386
imp 23693 89
all 23694
imp 23695 89
= 23692 5
imp 23697 89
all 23698
imp 23699 89
imp 7250 23700
imp 23696 23701
+ 14289 1
= 23703 17
imp 23704 89
all 23705
imp 23706 89
= 23703 5
imp 23708 89
all 23709
imp 23710 89
imp 123 23711
imp 23707 23712
all 23713
spec 140 3444 2859
spec 23714 6 23715
spec 23702 21610 23716
= 3444 6
imp 3450 23700
spec 125 3444 2859
spec 23719 6 23720
subst 1932 6 3395 3467 23353
subst 3450 3395 6 23722 3447
mp 23718 23721 23723
mp 23691 23717 23724
= 7 3444
imp 23726 89
all 23727
imp 23728 89
imp 201 7250
imp 8169 23730
spec 15062 208 15063
spec 23731 21610 23732
mp 188 23733 2859
= 208 21610
imp 2912 201
spec 125 208 2859
spec 23736 21610 23737
subst 21613 21610 319 21612 21627
subst 2912 319 21610 23739 21629
mp 23735 23738 23740
mp 23729 23734 23741
mp 23687 23725 23742
mp 23674 23683 23743
intro 23744
gen 23745
gen 23746
mp 356 23669 23747
intro 23748
= 1428 436
imp 23750 89
all 23751
imp 23752 89
* 127 64
= 23754 69
spec 23751 64 2859
* 142 6069
= 23757 1
* 341 5
* 2086 17
= 23760 1379
refl 23759
law 23762
subst 23761 341 17 2859 23763
= 1 23760
spec 6128 5 6134
subst 23765 23759 23754 23766 23763
subst 23758 23759 69 23764 23767
mp 23755 23756 23768
intro 23769
mp 23753 2859 23770
intro 23771
gen 23772
mp 344 2859 23773
intro 23774
dne 23775
intro 23776
gen 23777
gen 23778
gen 23779
mp 353 23749 23780
intro 23781
+ 21175 1
= 23783 69
imp 23784 89
all 23785
imp 23786 89
= 319 21175
imp 23788 89
all 23789
imp 23790 89
= 23783 5
imp 23792 89
all 23793
imp 23794 89
imp 23795 332
imp 23791 23796
spec 8109 21175 8110
spec 23797 59 23798
= 51 21175
imp 11155 332
spec 125 51 2859
spec 23801 21175 23802
= 1 21175
refl 21175
law 23805
subst 23804 21175 51 21190 23806
mp 23800 23803 23807
mp 23791 23799 23808
= 23783 163
imp 23810 89
all 23811
imp 23812 89
imp 332 23813
imp 580 23814
= 18709 2086
imp 23816 89
all 23817
imp 23818 89
imp 123 23819
imp 447 23820
all 23821
spec 18724 5 18725
spec 23822 51 23823
spec 23815 1 23824
mp 328 23825 2859
mp 332 23826 2859
mp 23787 23809 23827
intro 23828
intro 23829
gen 23830
gen 23831
mp 340 23782 23832
intro 23833
gen 8483
mp 324 23834 23835
intro 23836
= 51 255
imp 23838 89
all 23839
imp 23840 89
imp 23841 89
imp 253 23842
imp 23843 89
= 51 274
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
imp 272 23849
imp 23850 89
s 6112
+ 23852 1
= 23853 288
imp 23854 89
all 23855
imp 23856 89
+ 293 6112
= 51 23858
imp 23859 89
all 23860
imp 23861 89
imp 23862 89
imp 23857 23863
imp 23864 89
imp 23851 23865
imp 266 23866
all 23867
all 23868
imp 23844 89
imp 23869 23870
imp 23871 89
imp 23872 89
imp 23844 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
spec 315 51 2859
s 21175
= 247 23880
imp 23881 89
all 23882
imp 23883 89
* 1 23880
+ 23885 51
= 51 23886
imp 23887 89
all 23888
imp 23889 89
imp 23890 89
imp 23884 23891
imp 23892 89
* 183 51
s 23894
= 7 23895
imp 23896 89
all 23897
imp 23898 89
* 1 23895
+ 23900 5
= 51 23901
imp 23902 89
all 23903
imp 23904 89
imp 23905 89
imp 23899 23906
imp 23907 89
s 6043
+ 23909 1
* 286 51
s 23911
= 23910 23912
imp 23913 89
all 23914
imp 23915 89
* 1 23912
+ 23917 6043
= 51 23918
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
imp 23916 23923
imp 23924 89
imp 23908 23925
imp 266 23926
all 23927
all 23928
imp 23893 89
imp 23929 23930
imp 23931 89
imp 23932 89
imp 23893 23933
imp 23934 89
spec 23876 51 2859
+ 246 0
= 23937 23880
spec 23882 0 2859
= 23937 1
+ 51 51
= 1 23880
= 23880 1
= 1 23941
= 23941 1
+ 51 0
s 23946
= 23947 208
add0 51
law 23949
refl 23947
law 23951
subst 23948 23946 51 23950 23952
addS 51 0
law 23954
subst 23945 23947 246 23953 23955
refl 23941
law 23957
subst 23944 23941 246 23956 23958
= 23880 208
refl 23880
law 23961
subst 23960 21175 51 21190 23962
subst 23943 246 23941 23959 23963
subst 23942 23880 23941 23964 23962
+ 23941 0
add0 23941
law 23967
= 23937 21615
refl 23937
law 23970
subst 23969 246 23941 23959 23971
subst 23940 23966 23941 23968 23972
subst 23940 23941 23880 23965 23973
mp 23938 23939 23974
intro 23975
mp 23884 2859 23976
* 0 23880
+ 23978 51
= 51 23979
spec 23888 0 2859
= 1 23979
= 23979 1
+ 0 51
spec 3 51 2859
= 23979 21610
= 23978 1
* 0 23941
spec 49 23941 2859
= 23978 48
refl 23978
law 23991
subst 23990 23880 23941 23964 23992
subst 23987 23988 0 23989 23993
refl 23979
law 23995
subst 23986 23978 0 23994 23996
subst 23983 23984 51 23985 23997
subst 23982 23979 51 23998 23996
mp 23980 23981 23999
intro 24000
mp 23890 23977 24001
intro 24002
mp 23893 2859 24003
mp 23929 2859 17207
mp 23893 24005 24003
intro 24006
mp 23932 24004 24007
intro 24008
mp 23935 23936 24009
intro 24010
mp 23878 23879 24011
intro 24012
gen 24013
mp 318 23837 24014
intro 24015
imp 132 89
= 236 235
= 235 13467
imp 24019 7299
imp 21578 24020
= 13467 236
imp 24022 1610
imp 1329 24023
all 24024
spec 241 5 2859
spec 24025 17 24026
spec 24021 1 24027
imp 23474 451
spec 221 17 2859
spec 24029 5 24030
mp 24017 24031 2859
mp 462 24028 24032
* 127 6
= 1 24034
refl 235
law 24036
subst 24035 235 236 2859 24037
mp 24018 24033 24038
subst 1717 5 17 24039 7008
mp 37 2859 24040
intro 24041
= 13467 235
imp 24043 14744
imp 147 24044
* 142 208
= 24046 236
imp 24047 7910
imp 9869 24048
all 24049
spec 241 17 2859
spec 24050 5 24051
spec 24045 1 24052
mp 132 24053 2859
mp 237 24054 2859
mp 37 2859 24055
intro 24056
mp 24017 24042 24057
intro 24058
dne 24059
intro 24060
gen 24061
gen 24062
gen 24063
mp 245 24016 24064
intro 24065
= 22786 0
= 142 143
= 1 19335
refl 3476
law 24070
subst 24069 3476 127 7640 24071
subst 24068 0 1 8455 24072
subst 9960 128 17 2859 24073
intro 24074
= 23348 0
= 19790 0
imp 24077 206
spec 233 64 2859
spec 24078 1 24079
+ 6069 5
= 24081 1
= 1 23483
mulS 1 5
law 24084
refl 22786
law 24086
subst 24083 22786 23348 24085 24087
subst 24082 22786 0 2859 24088
mp 24076 24080 24089
mp 206 24075 24090
intro 24091
+ 24034 22786
+ 24034 0
= 24093 24094
+ 1 23483
= 24096 21615
= 23483 0
imp 24097 24098
+ 1 23488
= 24100 13
= 23488 5
imp 24101 24102
all 24103
spec 46 22786 2859
spec 24104 0 24105
spec 24099 24034 24106
* 142 183
+ 24108 23483
= 24109 1
* 128 6
* 9716 183
= 24112 1
* 17 6
* 127 183
= 24115 1
+ 24108 0
= 1 24117
add0 24034
law 24119
refl 24094
law 24121
subst 24118 24094 24034 24120 24122
= 1 24108
refl 24034
law 24125
subst 24124 24034 24114 2859 24126
subst 24116 24034 24094 24123 24127
* 1 183
= 24112 24129
refl 24111
law 24131
subst 24130 128 17 2859 24132
subst 24113 24114 24094 24128 24133
+ 6043 127
+ 64 24135
+ 1 24136
= 1 24112
* 3409 3395
+ 5 142
* 24140 3394
= 24141 1
+ 1 64
+ 24143 24135
+ 21849 1
+ 5 19790
= 24145 24146
spec 22 64 19113
spec 24147 24135 24148
* 1 3395
* 127 3395
+ 24150 24151
* 5 3394
* 142 3394
+ 24153 24154
= 24155 1
+ 24143 24151
+ 21849 24154
= 24158 24145
= 24154 1
+ 127 6043
spec 8962 6043 8963
+ 19952 163
+ 6629 161
= 24164 1
+ 127 163
+ 142 161
= 24167 143
refl 24166
law 24169
subst 24168 163 6043 13496 24170
= 24164 22134
spec 53 127 2859
refl 24163
law 24174
subst 24172 19952 127 24173 24175
subst 24165 24166 24161 24171 24176
* 142 319
+ 6629 1428
= 24178 24179
spec 21919 51 21920
spec 24180 5 24181
subst 24160 24163 24161 24177 24182
subst 24160 24161 24135 24162 24183
refl 24157
law 24185
subst 24159 24151 24135 24184 24186
+ 1 24154
= 24155 24188
= 24153 1
+ 52 64
+ 19163 6069
+ 1 6069
= 24192 24193
refl 24191
law 24195
subst 24194 52 1 11147 24196
spec 19229 5 19230
subst 24190 24191 24143 24197 24198
refl 24152
law 24200
subst 24189 24150 24143 24199 24201
subst 24156 24157 24144 24187 24202
* 24140 1
+ 59 1428
= 24204 24205
spec 79 127 19240
spec 24206 3395 24207
subst 24142 24152 24144 24203 24208
subst 24142 24144 24137 24149 24209
* 3409 6
* 24140 183
= 24212 24204
refl 24211
law 24214
subst 24213 6 3395 3467 24215
spec 8962 1 8963
subst 24130 128 3409 24217 24132
subst 24113 24211 24139 24216 24218
subst 24113 24139 24137 24210 24219
subst 24138 24111 24137 24220 24132
+ 24135 24143
+ 2302 142
+ 24223 21849
= 24224 1
+ 64 127
+ 1 24226
+ 6043 24227
+ 6069 142
+ 5 24229
+ 2302 24230
= 24231 1
+ 6043 24226
+ 1 24233
+ 2302 24229
+ 5 24235
= 24236 8
+ 2302 19790
+ 6069 21060
= 24238 24239
spec 22026 64 22027
spec 24240 127 24241
refl 24234
law 24243
subst 24237 24233 24136 24242 24244
spec 22026 1 22027
spec 21062 24226 24246
subst 24232 24234 24137 24245 24247
+ 127 24143
+ 6043 24249
+ 142 21849
+ 2302 24251
= 24252 21060
= 24251 1
+ 127 64
+ 1 24255
+ 142 6069
+ 5 24257
= 24258 8
spec 8962 64 8963
refl 24256
law 24261
subst 24259 24255 24226 24260 24262
spec 3421 64 19564
subst 24254 24256 24227 24263 24264
refl 24250
law 24266
subst 24253 24249 24227 24265 24267
+ 24223 1
+ 2302 143
= 24269 24270
+ 884 5
+ 24272 1
= 24273 22022
all 24274
spec 23 6043 2859
spec 24275 127 24276
spec 24271 24143 24277
subst 24225 24250 24228 24268 24278
subst 24225 24228 24137 24248 24279
+ 24135 22786
+ 24223 23483
= 24282 24269
= 23483 1
= 23483 59
subst 24285 6 3395 3467 24087
subst 24284 24150 24143 24199 24286
refl 24281
law 24288
subst 24283 22786 24143 24287 24289
= 24109 24096
= 24108 1
= 24108 1428
subst 24293 6 3395 3467 24126
subst 24292 24151 24135 24184 24294
refl 24093
law 24296
subst 24291 24034 24135 24295 24297
subst 24110 24281 24222 24290 24298
subst 24110 24222 24137 24280 24299
subst 24110 24137 24111 24221 24300
subst 24110 24111 24094 24134 24301
mp 24095 24107 24302
mp 24067 24092 24303
mp 14744 2859 24304
intro 24305
gen 24306
mp 131 2859 24307
intro 24308
dne 24309
intro 24310
intro 24311
gen 24312
gen 24313
gen 24314
mp 242 24066 24315
intro 24316
+ 5 208
= 24318 0
imp 24319 2897
imp 232 24320
all 24321
= 21615 0
imp 24323 1468
ind 232
mp 24324 24325 8449
= 9 0
nz 8
law 24328
= 3363 1
+ 17 6
= 1 24331
addS 5 1
law 24333
refl 24318
law 24335
subst 24332 24318 9 24334 24336
subst 24330 24318 0 2859 24337
mp 24327 24329 24338
intro 24339
dne 24340
intro 24341
intro 24342
gen 24343
mp 24322 24326 24344
gen 24345
mp 234 24317 24346
intro 24347
spec 15062 1 15063
spec 7252 5 24349
spec 16130 1 16131
mp 123 24351 2859
mp 202 24352 2859
mp 201 24350 24353
mp 219 24354 2859
mp 17188 17189 24355
intro 24356
dne 24357
intro 24358
intro 24359
gen 24360
gen 24361
mp 230 24348 24362
intro 24363
mp 207 23097 2859
= 649 127
imp 24366 89
all 24367
imp 24368 89
spec 24367 1 2859
+ 648 5
= 24371 1
= 1 148
refl 150
law 24374
subst 24373 150 17 2859 24375
subst 1969 17 150 24376 2972
= 24371 143
+ 51 3409
+ 127 208
+ 142 6
= 1 24381
= 24381 1
+ 142 3395
= 24384 1
+ 51 9716
= 24386 319
refl 3417
law 24388
subst 24387 128 3409 24217 24389
+ 142 319
+ 51 143
= 24391 24392
spec 19556 51 19557
spec 24393 1 24394
subst 24385 3417 24379 24390 24395
= 24381 143
refl 24380
law 24398
subst 24397 208 319 21629 24399
subst 24383 3416 24379 24396 24400
subst 24382 24380 24379 24401 24399
+ 14286 5
= 24403 1
+ 14286 1
= 24405 24392
spec 3435 127 3436
spec 24406 1 24407
subst 24404 3417 24379 24390 24408
= 24371 13
refl 752
law 24411
subst 24410 386 3397 20111 24412
subst 24372 3430 24379 24409 24413
subst 24372 24379 24380 24402 24414
subst 24378 208 5 10334 24415
subst 24372 150 17 24377 24416
mp 7243 24370 24417
intro 24418
mp 24369 2859 24419
intro 24420
gen 24421
mp 211 24365 24422
intro 24423
dne 24424
mp 7246 2859 24425
intro 24426
= 127 128
subst 24428 0 1 8455 14062
subst 7888 25 5 2859 24429
mp 37 2859 24430
intro 24431
dne 24432
mp 7246 2859 24433
intro 24434
mp 207 24427 24435
intro 24436
dne 24437
mp 7246 2859 24438
intro 24439
gen 24440
mp 122 2859 24441
intro 24442
dne 24443
intro 24444
intro 24445
gen 24446
gen 24447
mp 226 24364 24448
intro 24449
imp 201 89
= 8 183
imp 24452 89
all 24453
imp 24454 89
imp 24451 24455
all 24456
imp 221 24457
all 24458
imp 112 89
imp 24460 1942
all 24461
ind 221
mp 112 2859 8387
intro 24464
dne 24465
intro 24466
gen 24467
mp 24462 24463 24468
spec 190 1 2859
spec 189 17 24470
spec 24029 1 2859
imp 722 8132
spec 190 17 2859
spec 24473 1 24474
mp 136 24475 2859
subst 8104 208 5 10334 24476
mp 7246 2859 24477
intro 24478
mp 375 24472 24479
mp 367 24471 24480
subst 23470 208 5 10334 24481
mp 7149 2859 24482
intro 24483
gen 24484
mp 211 24365 24485
intro 24486
dne 24487
mp 24455 2859 24488
intro 24489
spec 112 6 2859
subst 23404 0 1 8455 24491
mp 24455 2859 24492
intro 24493
mp 207 24490 24494
intro 24495
dne 24496
intro 24497
gen 24498
intro 24499
gen 24500
mp 24459 24469 24501
mp 222 24450 24502
intro 24503
imp 2897 89
imp 10532 89
all 24506
imp 24507 89
imp 24505 24508
imp 213 24509
all 24510
imp 2898 89
all 24512
imp 24513 89
imp 1481 24514
ind 213
dne 12475
intro 24517
mp 24515 24516 24518
= 208 208
spec 24506 1 2859
mp 24520 24521 2908
intro 24522
intro 24523
intro 24524
gen 24525
mp 24511 24519 24526
mp 214 24504 24527
intro 24528
mp 201 24350 2859
spec 124 5 11597
subst 1717 5 1 2859 7008
mp 7196 24531 24532
mp 219 24530 24533
mp 17188 17189 24534
intro 24535
intro 24536
gen 24537
gen 24538
mp 205 24529 24539
intro 24540
nz 1
law 24542
= 24318 3451
+ 1 6
= 24545 21615
= 6 0
imp 24546 24547
= 3381 13
= 183 5
imp 24549 24550
all 24551
spec 46 208 2859
spec 24552 0 24553
spec 24548 5 24554
= 24331 1
= 1 3453
refl 3451
law 24558
subst 24557 3451 5 3457 24559
subst 21588 5 3451 24560 2859
= 3400 1
spec 3509 1 3515
subst 24562 3433 21585 21594 24563
= 24331 25
subst 24565 208 319 21629 24336
subst 24556 20561 21585 24564 24566
subst 24556 21585 7 21605 24567
subst 24556 7 3451 24561 24568
mp 24544 24555 24569
mp 2897 24543 24570
mp 89 2859 24571
intro 24572
gen 24573
mp 194 2859 24574
intro 24575
dne 24576
intro 24577
gen 24578
mp 197 24541 24579
intro 24580
spec 8167 1 2859
+ 386 5
= 24583 208
= 1 150
refl 25
law 24586
subst 24585 25 5 2859 24587
subst 1717 5 25 24588 7008
= 24583 1
+ 51 42
s 25
s 150
= 1 24593
= 24593 1
+ 42 51
+ 9338 51
= 24597 1
+ 1 3394
spec 20562 17 20564
+ 1 3448
+ 5 3473
= 24602 8
refl 24601
law 24604
subst 24603 3448 3394 3472 24605
+ 9338 1
= 24607 3511
spec 22 17 19113
spec 24608 51 24609
subst 24598 24601 24599 24606 24610
subst 24598 24599 24591 24600 24611
s 42
= 1 24597
+ 42 0
s 24615
+ 9338 0
s 24617
= 24618 208
add0 42
law 24620
refl 24616
law 24622
subst 24619 24615 42 24621 24623
addS 42 0
law 24625
subst 24598 24616 24613 24624 24626
refl 24596
law 24628
subst 24614 24596 24613 24627 24629
= 24593 208
refl 24592
law 24632
subst 24631 25 42 9373 24633
subst 24595 24613 24596 24630 24634
subst 24595 24596 24591 24612 24635
subst 24594 24592 24591 24636 24633
+ 3397 5
= 24638 1
+ 51 150
= 24640 319
refl 3508
law 24642
subst 24641 25 42 9373 24643
spec 3431 1 3437
subst 24639 3508 24591 24644 24645
= 24583 13
refl 184
law 24648
subst 24647 183 3394 3490 24649
subst 24590 21595 24591 24646 24650
subst 24590 24591 24592 24637 24651
subst 24584 25 5 24589 24652
mp 185 24582 24653
intro 24654
mp 8169 2859 24655
intro 24656
gen 24657
mp 122 2859 24658
intro 24659
dne 24660
intro 24661
gen 24662
gen 24663
mp 191 24581 24664
intro 24665
spec 145 1 2859
+ 128 5
= 24668 18
= 9850 128
= 9716 127
imp 24670 24671
= 16684 8
= 16683 5
imp 24673 24674
all 24675
spec 40 128 2859
spec 24676 17 24677
spec 24672 5 24678
+ 9716 17
= 24680 1
+ 1 9338
+ 148 5
= 1 24683
= 24683 1
+ 9635 5
= 24686 1
+ 5 3409
spec 32 127 19416
+ 17 9716
= 24690 25
refl 3511
law 24692
subst 24691 128 3409 24217 24693
+ 9635 1
+ 17 143
= 24695 24696
spec 3527 127 3528
spec 24697 1 24698
subst 24687 3511 24688 24694 24699
subst 24687 24688 24682 24689 24700
= 24683 13
refl 174
law 24703
subst 24702 150 9338 9660 24704
subst 24685 24607 24682 24701 24705
subst 24684 174 24682 24706 24704
+ 3409 5
+ 24140 17
= 24709 1
+ 1 150
+ 5 148
= 24712 8
refl 24711
law 24714
subst 24713 150 9338 9660 24715
+ 24140 1
= 24717 3420
spec 22 127 19113
spec 24718 5 24719
subst 24710 24711 24682 24716 24720
= 24680 42
refl 24668
law 24723
subst 24722 128 3409 24217 24724
subst 24681 24708 24682 24721 24725
subst 24681 24682 174 24707 24726
subst 24681 174 18 2859 24727
mp 24669 24679 24728
mp 129 24667 24729
intro 24730
mp 147 2859 24731
intro 24732
gen 24733
mp 177 2859 24734
intro 24735
dne 24736
intro 24737
gen 24738
gen 24739
gen 24740
mp 182 24666 24741
intro 24742
+ 1138 1
= 24744 161
imp 24745 89
all 24746
imp 24747 89
+ 14125 1
= 24749 1138
imp 24750 89
all 24751
imp 24752 89
+ 6043 1428
+ 1138 24754
= 24755 161
spec 24751 24754 2859
+ 2302 64
+ 14125 24758
= 24759 1058
= 1 5231
refl 562
law 24762
subst 24761 562 142 2859 24763
subst 3374 142 562 24764 3376
* 5231 5
+ 2302 24766
+ 14125 24767
* 5231 1
= 24768 24769
= 1 9716
refl 128
law 24772
subst 24771 128 17 2859 24773
subst 1969 17 128 24774 2972
= 24768 1
+ 6043 884
+ 8349 24777
+ 64 24778
* 562 128
* 5231 9716
= 1 24781
= 24781 1
+ 5 282
* 24784 3409
+ 17 599
* 24786 24140
= 24787 1
+ 64 6043
+ 8349 884
+ 24789 24790
+ 6069 2302
+ 937 6759
+ 24792 24793
= 24794 1
+ 6043 24790
+ 64 24796
+ 2302 24793
+ 6069 24798
= 24799 19790
+ 2302 19045
+ 937 21060
= 24801 24802
spec 22026 8349 22027
spec 24803 884 24804
refl 24797
law 24806
subst 24800 24796 24778 24805 24807
+ 24792 1
= 24809 24239
spec 19899 6043 19900
spec 24810 24790 24811
subst 24795 24797 24779 24808 24812
* 5 3409
* 282 3409
+ 24814 24815
* 17 24140
* 599 24140
+ 24817 24818
= 24819 1
+ 24789 24815
+ 24792 24818
= 24822 24809
= 24818 1
+ 1283 1138
+ 6908 14125
= 24826 1
+ 8349 1138
+ 937 14125
= 24829 19045
spec 19625 127 19626
refl 24828
law 24832
subst 24830 1138 884 24831 24833
+ 1 14125
= 24826 24835
refl 24825
law 24837
subst 24836 1283 8349 19627 24838
subst 24827 24828 24790 24834 24839
* 599 8
+ 6908 1554
= 24841 24842
spec 10141 1 10142
spec 24843 127 24844
subst 24824 24825 24790 24840 24845
refl 24821
law 24847
subst 24823 24815 24790 24846 24848
+ 1 24818
= 24819 24850
= 24817 1
+ 59 6043
+ 69 2302
= 24854 21871
refl 24853
law 24856
subst 24855 59 64 6082 24857
spec 19179 1 19180
spec 72 127 24859
subst 24852 24853 24789 24858 24860
refl 24816
law 24862
subst 24851 24814 24789 24861 24863
subst 24820 24821 24791 24849 24864
* 24786 1
+ 70 1554
= 24866 24867
* 150 1
+ 341 59
= 24869 24870
all 24871
spec 80 5 2859
spec 24872 282 24873
spec 24868 3409 24874
subst 24788 24816 24791 24865 24875
subst 24788 24791 24779 24813 24876
* 24784 128
* 24786 9716
= 24879 24866
refl 24878
law 24881
subst 24880 128 3409 24217 24882
* 1 9716
= 24781 24884
spec 9442 5 9443
refl 24780
law 24887
subst 24885 562 24784 24886 24888
subst 24783 24878 24785 24883 24889
subst 24783 24785 24779 24877 24890
subst 24782 24780 24779 24891 24888
+ 8349 6043
+ 64 24893
+ 884 24894
+ 937 2302
+ 6069 24896
+ 6759 24897
= 24898 1
+ 884 24893
+ 64 24900
+ 6759 24896
+ 6069 24902
= 24903 19790
= 24902 1
+ 884 6043
+ 8349 24906
+ 6759 2302
+ 937 24908
= 24909 19045
+ 6759 1
+ 1 6759
= 24911 24912
spec 15 884 2859
spec 24913 6043 24914
refl 24907
law 24916
subst 24910 24906 24777 24915 24917
+ 6759 19045
+ 937 24911
= 24919 24920
+ 6857 8
+ 6857 1
+ 5 24923
= 24922 24924
all 24925
spec 34 884 2859
spec 24926 8349 24927
spec 24921 6043 24928
subst 24905 24907 24778 24918 24929
refl 24901
law 24931
subst 24904 24900 24778 24930 24932
+ 6759 19790
+ 6069 24911
= 24934 24935
spec 24926 64 24927
spec 24936 24893 24937
subst 24899 24901 24779 24933 24938
* 562 1
+ 6043 24940
+ 884 24941
+ 6759 24767
= 24943 24911
= 24767 1
+ 64 8349
+ 6043 24946
+ 6069 937
+ 2302 24948
= 24949 1
+ 6043 8349
+ 64 24951
+ 2302 937
+ 6069 24953
= 24954 19790
spec 21872 8349 21873
refl 24952
law 24957
subst 24955 24951 24893 24956 24958
spec 24240 8349 24241
subst 24950 24952 24894 24959 24960
= 24767 21060
= 24766 1
* 24784 1
* 24786 5
= 24965 1
+ 59 1283
+ 69 6908
= 24968 1
+ 64 1283
+ 6069 6908
= 24971 19790
refl 24970
law 24973
subst 24972 1283 8349 19627 24974
= 24968 10110
refl 24967
law 24977
subst 24976 59 64 6082 24978
subst 24969 24970 24946 24975 24979
spec 24868 1 24874
subst 24966 24967 24946 24980 24981
= 24766 64
refl 24940
law 24984
subst 24983 562 24784 24886 24985
subst 24963 24964 24946 24982 24986
refl 24941
law 24988
subst 24962 24940 24946 24987 24989
subst 24945 24947 24894 24961 24990
refl 24942
law 24992
subst 24944 24941 24894 24991 24993
+ 1 24767
= 24768 24995
+ 1138 24941
refl 24997
law 24998
subst 24996 1138 884 24831 24999
subst 24776 24942 24895 24994 25000
subst 24776 24895 24779 24939 25001
subst 24776 24779 24780 24892 25002
subst 24770 128 17 24775 25003
subst 24760 562 142 24765 25004
mp 24756 24757 25005
intro 25006
mp 24753 2859 25007
intro 25008
gen 25009
mp 131 2859 25010
intro 25011
dne 25012
mp 24748 2859 25013
intro 25014
gen 25015
mp 146 2859 25016
intro 25017
dne 25018
intro 25019
intro 25020
gen 25021
gen 25022
gen 25023
gen 25024
mp 173 24743 25025
intro 25026
+ 14253 1
= 25028 148
imp 25029 89
all 25030
imp 25031 89
+ 1141 1
= 25033 14253
imp 25034 89
all 25035
imp 25036 89
+ 14253 8
= 25038 148
spec 25035 8 2859
+ 1141 18
= 25041 3409
+ 5231 1
= 25041 25043
= 25041 1
+ 5 14283
+ 1 25046
+ 562 128
+ 5231 9716
= 1 25049
= 25049 1
+ 24784 3409
+ 24786 24140
= 25053 1
+ 1 14283
+ 5 25055
spec 32 14283 19416
+ 282 3409
+ 5 25058
+ 599 24140
+ 17 25060
= 25061 25
= 25060 1
+ 1 14253
+ 5 1141
= 25065 8
spec 9442 127 9443
refl 25064
law 25068
subst 25066 14253 14283 25067 25069
+ 606 8
+ 5 2401
= 25071 25072
all 25073
spec 34 282 2859
spec 25074 1 25075
spec 9329 127 25076
subst 25063 25064 25055 25070 25077
refl 25059
law 25079
subst 25062 25058 25055 25078 25080
+ 24786 1
+ 17 1503
= 25082 25083
spec 3527 282 3528
spec 25084 3409 25085
subst 25054 25059 25056 25081 25086
subst 25054 25056 25047 25057 25087
+ 24784 128
+ 24786 9716
= 25090 25082
refl 25089
law 25092
subst 25091 128 3409 24217 25093
+ 1 9716
= 25049 25095
refl 25048
law 25097
subst 25096 562 24784 24886 25098
subst 25051 25089 25052 25094 25099
subst 25051 25052 25047 25088 25100
subst 25050 25048 25047 25101 25098
+ 14283 13
+ 142 599
+ 25104 3390
= 25105 1
+ 1 24784
+ 127 25107
+ 5 24786
+ 142 25109
= 25110 1
+ 127 24784
+ 1 25112
+ 142 24786
+ 5 25114
= 25115 8
+ 142 25
= 25117 24696
spec 19556 5 19557
spec 25118 282 25119
refl 25113
law 25121
subst 25116 25112 25046 25120 25122
spec 3421 24784 19564
subst 25111 25113 25047 25123 25124
+ 282 13
+ 127 25126
+ 599 3390
+ 142 25128
= 25129 143
= 25128 1
+ 1 562
+ 5 5231
= 25133 8
refl 25132
law 25135
subst 25134 562 24784 24886 25136
spec 9329 5 25076
subst 25131 25132 25107 25137 25138
refl 25127
law 25140
subst 25130 25126 25107 25139 25141
+ 25104 1
+ 142 1503
= 25143 25144
= 9861 19553
all 25146
spec 23 127 2859
spec 25147 282 25148
spec 25145 13 25149
subst 25106 25127 25108 25142 25150
subst 25106 25108 25047 25125 25151
+ 14283 8
+ 25104 18
= 25154 25143
refl 25153
law 25156
subst 25155 8 13 9813 25157
+ 1 18
= 25041 25159
refl 25038
law 25161
subst 25160 14253 14283 25067 25162
subst 25045 25153 25103 25158 25163
subst 25045 25103 25047 25152 25164
subst 25045 25047 25048 25102 25165
subst 25044 128 17 24775 25166
subst 25042 562 142 24765 25167
mp 25039 25040 25168
intro 25169
mp 25037 2859 25170
intro 25171
gen 25172
mp 131 2859 25173
intro 25174
dne 25175
mp 25032 2859 25176
intro 25177
gen 25178
mp 146 2859 25179
intro 25180
dne 25181
intro 25182
intro 25183
gen 25184
gen 25185
gen 25186
gen 25187
mp 160 25027 25188
intro 25189
= 3419 17
spec 8150 8 2859
+ 282 18
= 25193 1
= 25193 13
= 1 16683
subst 25196 9716 127 2859 16801
subst 1897 127 9716 25197 2914
+ 1 24140
+ 16683 5
= 1 25200
= 25200 1
+ 16965 5
= 25203 1
+ 5 8280
spec 32 142 19416
+ 17 562
= 25207 25
spec 9085 1 9086
refl 3420
law 25210
subst 25208 143 8280 25209 25211
+ 16965 1
+ 17 1344
= 25213 25214
spec 3527 142 3528
spec 25215 1 25216
subst 25204 3420 25205 25212 25217
subst 25204 25205 25199 25206 25218
= 25200 13
spec 9085 5 9086
refl 9850
law 25222
subst 25220 9716 24140 25221 25223
subst 25202 24717 25199 25219 25224
subst 25201 9850 25199 25225 25223
+ 142 13
+ 282 3390
= 25228 1
+ 5 16683
= 25230 8
refl 25095
law 25232
subst 25231 9716 24140 25221 25233
spec 9330 1 9331
spec 19555 5 25235
subst 25229 25095 25199 25234 25236
= 25193 1344
refl 3419
law 25239
subst 25238 8 13 9813 25240
subst 25194 25227 25199 25237 25241
subst 25194 25199 9850 25226 25242
subst 25195 9716 127 25198 25243
subst 25194 128 17 24775 25244
mp 25191 25192 25245
intro 25246
mp 8152 2859 25247
intro 25248
gen 25249
mp 131 2859 25250
intro 25251
dne 25252
mp 1329 2859 25253
intro 25254
gen 25255
mp 131 2859 25256
intro 25257
dne 25258
intro 25259
intro 25260
gen 25261
gen 25262
gen 25263
mp 141 25190 25264
intro 25265
= 3451 1
spec 121 0 2859
= 3453 1
subst 25269 5 1 2859 3457
mp 25267 25268 25270
intro 25271
intro 25272
gen 25273
gen 25274
mp 126 25266 25275
intro 25276
= 21610 208
spec 115 51 2859
subst 2906 208 319 21629 2908
subst 21614 319 208 25280 21612
mp 25278 25279 25281
intro 25282
gen 25283
mp 118 25277 25284
intro 25285
spec 110 1 2859
mp 3 25287 7837
intro 25288
gen 25289
mp 113 25286 25290
intro 25291
= 21615 1
spec 105 0 2859
mp 25293 25294 21619
intro 25295
gen 25296
mp 108 25292 25297
intro 25298
* 1 0
= 25300 0
spec 100 0 2859
mul0 1
law 25303
mp 25301 25302 25304
intro 25305
gen 25306
mp 103 25299 25307
intro 25308
spec 95 1 2859
mp 56 25310 10919
intro 25311
gen 25312
mp 98 25309 25313
intro 25314
spec 90 51 2859
mp 53 25316 11147
intro 25317
gen 25318
mp 93 25315 25319
intro 25320
* 69 208
* 17 236
= 25322 25323
imp 84 25324
all 25325
* 59 0
* 5 25300
= 25327 25328
ind 84
* 69 0
= 25331 1
= 7628 70
= 1 8435
refl 25300
law 25335
subst 25334 25300 0 25304 25336
refl 8435
law 25338
subst 25333 0 25300 25337 25339
= 1 7628
mul0 5
law 25342
subst 25341 8435 0 25343 25339
subst 2899 8435 25328 25340 25344
mul0 59
law 25346
subst 25332 0 25328 25345 25347
mp 25329 25330 25348
* 436 6
= 25350 1
+ 82 69
* 436 5
+ 25353 436
= 25354 1
+ 83 69
+ 22267 436
= 25357 1
+ 59 5
* 17 25359
+ 69 17
* 127 25361
= 25362 341
= 1 24114
mulS 5 1
law 25365
refl 236
law 25367
subst 25364 236 25359 25366 25368
refl 25360
law 25370
subst 25363 25359 236 25369 25371
= 1 25362
* 127 1955
+ 22267 341
= 25374 25375
spec 19964 59 19965
spec 25376 5 25377
subst 25373 25360 25356 25378 25371
subst 25358 25360 25323 25372 25379
= 25354 21398
refl 25352
law 25382
subst 25381 82 83 2859 25383
subst 25355 25356 25323 25380 25384
mulS 69 1
law 25386
subst 25351 25352 25323 25385 25387
intro 25388
gen 25389
mp 25326 25349 25390
gen 25391
gen 25392
mp 87 25321 25393
intro 25394
* 2500 5
= 25396 1
* 1 18
* 5 2500
= 25399 1
+ 1379 64
+ 6043 6069
= 25402 1
+ 70 64
+ 163 6069
= 25405 7588
spec 66 1 2859
spec 65 5 25407
refl 25404
law 25409
subst 25406 64 59 25408 25410
= 25402 24193
spec 65 17 25407
refl 25401
law 25414
subst 25412 1379 70 25413 25415
subst 25403 25404 77 25411 25416
* 5 128
+ 6043 59
= 25418 25419
spec 73 17 19215
spec 25420 5 25421
subst 25400 25401 77 25417 25422
* 2500 1
* 1 2500
= 25424 25425
spec 66 18 2859
spec 25426 1 25427
subst 25397 25398 77 25423 25428
gen 25429
gen 25430
gen 25431
mp 81 25395 25432
intro 25433
* 17 24318
+ 69 235
= 25435 25436
imp 72 25437
all 25438
* 5 21615
+ 59 8435
= 25440 25441
ind 72
* 17 3451
= 25444 1
= 69 1
+ 59 0
+ 69 0
= 25448 1955
refl 25447
law 25450
subst 25449 0 8435 25344 25451
= 1 25448
add0 59
law 25454
subst 25453 25447 59 25455 25451
subst 25446 25447 25441 25452 25456
= 25444 70
refl 25440
law 25459
subst 25458 21615 1 21619 25460
subst 25445 59 25441 25457 25461
mp 25442 25443 25462
* 127 24331
= 25464 1
* 17 9
* 127 3363
= 25467 1
+ 68 17
* 127 18
+ 25470 127
= 25471 1
+ 71 17
+ 436 163
+ 25474 127
= 25475 1
+ 70 17
+ 69 25477
+ 163 127
+ 436 25479
= 25480 2149
mulS 17 1
law 25482
subst 24035 235 25477 25483 24037
refl 25478
law 25485
subst 25481 25477 235 25484 25486
+ 25474 1
+ 436 7588
= 25488 25489
+ 7891 1
+ 2179 8
= 25491 25492
all 25493
spec 23 69 2859
spec 25494 70 25495
spec 25490 17 25496
subst 25476 25478 25436 25487 25497
= 25471 3409
refl 25469
law 25500
subst 25499 68 71 2859 25501
subst 25472 25473 25436 25498 25502
mulS 17 8
law 25504
subst 25468 25469 25436 25503 25505
= 25464 341
refl 25435
law 25508
subst 25507 24318 9 24334 25509
subst 25465 25466 25436 25506 25510
intro 25511
gen 25512
mp 25439 25463 25513
gen 25514
gen 25515
mp 75 25434 25516
intro 25517
= 236 23115
imp 65 25519
all 25520
= 25300 48
ind 65
= 8435 1
subst 11721 48 0 11720 11723
subst 25524 0 48 25525 25304
mp 25522 25523 25526
= 24114 1
= 25361 1
+ 64 5
* 6 17
= 1 25531
spec 62 1 2859
spec 61 5 25533
refl 23115
law 25535
subst 25532 23115 25530 25534 25536
= 25361 42
refl 25359
law 25539
subst 25538 59 64 2859 25540
subst 25529 25530 23115 25537 25541
subst 25528 25359 23115 25542 25366
intro 25543
gen 25544
mp 25521 25527 25545
gen 25546
mp 67 25518 25547
intro 25548
* 6 208
+ 236 208
= 25550 25551
imp 61 25552
all 25553
+ 25300 0
= 23233 25555
ind 61
= 23237 1
+ 8435 0
= 1 25559
add0 25300
law 25561
refl 25555
law 25563
subst 25560 25555 25300 25562 25564
subst 2899 25300 25555 25565 25337
subst 25558 0 25555 25566 23241
mp 25556 25557 25567
* 183 6
= 25569 1
+ 8182 183
= 25571 1
+ 60 6
+ 69 5
+ 25574 183
= 25575 1
+ 60 5
s 25577
+ 25574 17
s 25579
= 25580 1
+ 25359 1
s 25582
+ 25361 5
s 25584
= 25585 1
+ 25359 208
+ 25361 6
= 25588 24545
refl 25587
law 25590
subst 25589 25359 236 25369 25591
= 1 25588
addS 25359 1
law 25594
subst 25593 25587 25583 25595 25591
subst 25586 25587 25551 25592 25596
= 25580 208
+ 25574 1
+ 1955 5
= 25599 25600
+ 532 1
+ 2149 5
= 25602 25603
all 25604
spec 29 59 2859
spec 25605 1 25606
spec 25601 5 25607
refl 25578
law 25609
subst 25598 25577 25582 25608 25610
subst 25581 25583 25551 25597 25611
addS 60 5
law 25613
subst 25576 25578 25551 25612 25614
= 25571 3381
subst 25616 58 60 2859 23358
subst 25572 25573 25551 25615 25617
mulS 6 1
law 25619
subst 25570 23356 25551 25618 25620
intro 25621
gen 25622
mp 25554 25568 25623
gen 25624
mp 63 25549 25625
intro 25626
* 51 208
= 25628 208
imp 56 25629
all 25630
* 51 0
= 25632 0
ind 56
mul0 51
law 25635
mp 25633 25634 25636
* 51 6
= 25638 1
+ 55 51
+ 248 51
= 25641 1
+ 55 0
s 25643
+ 248 0
s 25645
= 25646 1
s 55
= 249 208
refl 25648
law 25650
subst 25649 55 1 2859 25651
= 25646 208
add0 55
law 25654
refl 25644
law 25656
subst 25653 25643 55 25655 25657
subst 25647 25648 208 25652 25658
addS 55 0
law 25660
subst 25642 25644 208 25659 25661
mulS 51 1
law 25663
subst 25639 25640 208 25662 25664
intro 25665
gen 25666
mp 25631 25637 25667
mp 57 25627 25668
intro 25669
= 19163 1
+ 25300 1
+ 8435 5
= 25673 1
= 25673 13
refl 25672
law 25676
subst 25675 25300 0 25304 25677
subst 25674 2 1 7837 25678
mulS 1 0
law 25680
subst 25671 25672 1 25679 25681
gen 25682
mp 54 25670 25683
intro 25684
* 0 208
= 25686 0
imp 49 25687
all 25688
* 0 0
= 25690 0
ind 49
mul0 0
law 25693
mp 25691 25692 25694
* 0 6
= 25696 1
+ 48 0
+ 7840 0
= 25699 1
add0 48
law 25701
subst 25700 48 0 2859 25702
mulS 0 1
law 25704
subst 25697 25698 0 25703 25705
intro 25706
gen 25707
mp 25689 25695 25708
mp 50 25685 25709
intro 25710
= 128 25
imp 25712 14744
= 143 8
imp 25714 7910
all 25715
spec 40 17 2859
spec 25716 5 25717
spec 25713 1 25718
= 150 1
= 9338 1
spec 14 5 21611
subst 25721 13 8 25722 2859
subst 25720 42 8 25723 9373
mp 36 25719 25724
intro 25725
gen 25726
gen 25727
gen 25728
mp 47 25711 25729
intro 25730
+ 17 208
= 25732 24318
imp 25733 37
imp 38 25734
all 25735
= 3451 21615
imp 25737 119
ind 38
subst 25269 21615 1 21619 2859
subst 2194 3451 1 25740 24560
intro 25741
mp 25738 25739 25742
= 24592 9
inj 25 8
law 25745
+ 127 6
= 25747 1
subst 25748 24318 9 24334 2859
= 1 25747
addS 17 1
law 25751
refl 25732
law 25753
subst 25750 25732 24592 25752 25754
subst 24595 25732 9 25749 25755
mp 25744 25746 25756
mp 36 2859 25757
intro 25758
intro 25759
gen 25760
mp 25736 25743 25761
gen 25762
gen 25763
mp 41 25731 25764
intro 25765
+ 127 18
= 25767 1
+ 2500 5
= 25769 1
+ 3390 1
spec 3525 1 3529
= 25769 13
refl 19
law 25774
subst 25773 18 3390 3412 25775
subst 25770 25771 31 25772 25776
= 1 25769
+ 2500 1
= 25779 19816
spec 14302 5 14303
spec 25780 1 25781
subst 25778 19 20 25782 25775
subst 25768 19 31 25777 25783
gen 25784
gen 25785
gen 25786
mp 35 25766 25787
intro 25788
+ 17 13
+ 150 17
= 1 25791
spec 14302 1 14303
spec 3526 5 25793
refl 26
law 25795
subst 25792 26 25790 25794 25796
= 25767 128
refl 20
law 25799
subst 25798 8 13 9813 25800
subst 25768 25790 26 25797 25801
subst 25770 20 26 25802 25782
gen 25803
gen 25804
gen 25805
mp 30 25789 25806
intro 25807
+ 18 208
+ 17 24318
= 25809 25810
imp 21 25811
all 25812
+ 8 0
+ 5 21615
= 25814 25815
ind 21
+ 18 0
= 25818 1
= 18 25
= 1 3451
refl 21615
law 25822
subst 25821 21615 1 21619 25823
refl 8
law 25825
subst 25820 1 21615 25824 25826
add0 8
law 25828
subst 25819 8 25815 25827 25829
mp 25816 25817 25830
+ 2500 6
= 25832 1
s 19
s 25769
= 25835 1
s 20
s 25767
= 25838 1
+ 17 9
+ 127 3363
= 25841 128
refl 25840
law 25843
subst 25842 9 24318 24337 25844
= 1 25841
addS 17 8
law 25847
subst 25846 25840 25837 25848 25844
subst 25839 25840 25810 25845 25849
= 25835 208
refl 25834
law 25852
subst 25851 19 20 2859 25853
subst 25836 25837 25810 25850 25854
addS 18 1
law 25856
subst 25833 25834 25810 25855 25857
intro 25858
gen 25859
mp 25813 25831 25860
gen 25861
gen 25862
mp 24 25808 25863
intro 25864
= 24318 21580
imp 14 25866
all 25867
= 21615 2
ind 14
= 1 9851
refl 2
law 25872
subst 25871 2 1 7837 25873
subst 25267 1 2 25874 21619
mp 25869 25870 25875
s 13
= 1 21583
spec 11 1 2859
spec 10 5 25879
subst 25878 21580 25877 25880 21631
= 3363 208
refl 9
law 25883
subst 25882 8 13 2859 25884
subst 24330 25877 21580 25881 25885
subst 24556 9 21580 25886 24334
intro 25887
gen 25888
mp 25868 25876 25889
gen 25890
mp 16 25865 25891
intro 25892
+ 6 208
s 24318
= 25894 25895
imp 10 25896
all 25897
+ 208 0
= 25899 21616
ind 10
+ 6 0
= 25902 1
subst 10532 1 21615 25824 2908
add0 208
law 25905
subst 25903 208 21616 25904 25906
mp 25900 25901 25907
= 3368 1
s 7
s 21586
= 25911 1
s 9
= 3364 208
refl 25913
law 25915
subst 25914 9 24318 24337 25916
= 25911 208
refl 25910
law 25919
subst 25918 7 9 2859 25920
subst 25912 25913 25895 25917 25921
addS 6 1
law 25923
subst 25909 25910 25895 25922 25924
intro 25925
gen 25926
mp 25898 25908 25927
gen 25928
mp 12 25893 25929
intro 25930
+ 0 208
= 25932 208
imp 3 25933
all 25934
+ 0 0
= 25936 0
ind 3
add0 0
law 25939
mp 25937 25938 25940
+ 0 6
= 25942 1
s 2
s 9851
= 25945 208
refl 25944
law 25947
subst 25946 2 1 2859 25948
addS 0 1
law 25950
subst 25943 25944 208 25949 25951
intro 25952
gen 25953
mp 25935 25941 25954
mp 4 25931 25955"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ 0) = 0) → (n1 = 0)) → (((((Nat.succ 0) = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((Nat.succ 0) = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((n2 = 0) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n2) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ n1))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((n1 = 0) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n1 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (Nat.succ n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((n2 = 0) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (Nat.succ n6)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n1 * n2) = 0) → (n5 = 0)) → (((((n1 * n2) = 0) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((((n1 * n2) = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n1 * n2)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((((n1 * n2) = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (Nat.succ n6)) → False)) → False) → False)) → False)) → False)) → False) → ((((n3 = 0) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → ((((n3 = 0) → False) → (((n4 = 0) → False) → ((Nat.succ n5) = (n3 + n4)))) → False)) → False) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → False) → (∃ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((Nat.succ 0) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) ∧ (n1 = (Nat.succ n2)))))) → (n1 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∃ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) ∧ (n1 = (Nat.succ n2)))))) → (n1 = (Nat.succ (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ (((n2 = 0) → False) → (∃ n4 : Nat, ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n2))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n2 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) ∧ (n3 = (Nat.succ n4)))))) → (n3 = (Nat.succ n1))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((((n1 = 0) → (n3 = 0)) ∧ (((n1 = 0) → False) → (∃ n6 : Nat, ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n1 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) ∧ (n3 = (Nat.succ n6)))))) → ((((n2 = 0) → (n4 = 0)) ∧ (((n2 = 0) → False) → (∃ n6 : Nat, ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) ∧ (n4 = (Nat.succ n6)))))) → (((((n1 * n2) = 0) → (n5 = 0)) ∧ ((((n1 * n2) = 0) → False) → (∃ n6 : Nat, ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ ((((n1 * n2) = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n1 * n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((((n1 * n2) = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) ∧ (n5 = (Nat.succ n6)))))) → (((n3 = 0) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ (((n3 = 0) → False) → (((n4 = 0) → False) → ((Nat.succ n5) = (n3 + n4)))))))))))))))))))) :=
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
