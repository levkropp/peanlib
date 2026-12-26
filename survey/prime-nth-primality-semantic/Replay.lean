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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 29
+ 68 2
s 22
* 70 31
s 71
= 69 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 29
= 38 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
imp 67 85
imp 67 8
= 30 72
imp 88 8
all 89
imp 90 8
+ 77 4
= 38 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
imp 87 99
imp 100 8
imp 86 101
imp 102 8
imp 47 103
imp 28 104
all 105
all 106
s 31
+ 108 2
s 38
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 31
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 107 126
imp 127 8
imp 128 8
imp 21 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
all 140
= 23 0
imp 142 8
all 143
imp 144 8
imp 145 104
all 146
all 147
imp 21 8
imp 148 149
imp 150 8
imp 151 8
imp 21 152
imp 153 8
imp 154 8
all 155
imp 156 8
imp 157 8
all 158
imp 159 8
= 23 1
imp 161 8
all 162
imp 163 8
imp 164 104
all 165
all 166
* 48 4
s 168
= 3 169
imp 170 8
all 171
imp 172 8
* 2 169
+ 174 0
= 12 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 173 180
imp 181 8
imp 182 8
imp 167 183
imp 184 8
imp 185 8
imp 21 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
all 192
imp 193 8
v n7
= 23 195
imp 196 8
all 197
imp 198 8
imp 199 104
all 200
all 201
+ 110 2
v n5
s 204
* 205 4
s 206
= 203 207
imp 208 8
all 209
imp 210 8
* 2 207
+ 212 38
= 12 213
imp 214 8
all 215
imp 216 8
imp 217 8
imp 211 218
imp 219 8
imp 220 8
imp 202 221
imp 222 8
imp 223 8
imp 21 224
imp 225 8
imp 226 8
all 227
imp 228 8
imp 229 8
all 230
imp 231 8
= 49 6
imp 233 8
all 234
imp 235 8
+ 13 1
= 12 237
imp 238 8
all 239
imp 240 8
imp 241 8
imp 236 242
imp 243 8
* 22 4
s 245
+ 246 2
= 247 72
imp 248 8
all 249
imp 250 8
+ 77 245
= 38 252
imp 253 8
all 254
imp 255 8
imp 256 8
imp 251 257
imp 258 8
imp 47 259
imp 199 260
all 261
all 262
= 109 207
imp 264 8
all 265
imp 266 8
+ 212 31
= 12 268
imp 269 8
all 270
imp 271 8
imp 272 8
imp 267 273
imp 274 8
imp 275 8
imp 263 276
imp 277 8
imp 278 8
imp 244 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
s 48
+ 12 288
= 30 289
imp 290 8
all 291
imp 292 8
= 23 204
imp 294 8
all 295
imp 296 8
imp 297 104
all 298
all 299
s 205
+ 301 2
* 108 4
s 303
= 302 304
imp 305 8
all 306
imp 307 8
* 2 304
+ 309 205
= 12 310
imp 311 8
all 312
imp 313 8
imp 314 8
imp 308 315
imp 316 8
imp 317 8
imp 300 318
imp 319 8
imp 320 8
imp 21 321
imp 322 8
imp 323 8
all 324
imp 325 8
imp 326 8
all 327
imp 328 8
imp 329 8
imp 293 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 287 335
imp 232 336
all 337
all 338
all 339
imp 340 8
imp 194 341
imp 342 8
imp 343 8
imp 160 344
imp 345 8
imp 28 260
all 347
all 348
imp 349 126
imp 350 8
imp 351 8
imp 244 352
imp 353 8
imp 354 8
all 355
imp 356 8
imp 357 8
all 358
imp 359 8
imp 360 8
all 361
imp 362 8
all 363
= 23 205
imp 365 8
all 366
imp 367 8
imp 368 104
all 369
all 370
s 110
+ 372 2
s 108
* 374 4
s 375
= 373 376
imp 377 8
all 378
imp 379 8
* 2 376
+ 381 110
= 12 382
imp 383 8
all 384
imp 385 8
imp 386 8
imp 380 387
imp 388 8
imp 389 8
imp 371 390
imp 391 8
imp 392 8
imp 21 393
imp 394 8
imp 395 8
all 396
imp 397 8
imp 398 8
all 399
imp 400 8
= 30 12
imp 402 8
all 403
imp 404 8
s 24
= 23 406
imp 407 8
all 408
imp 409 8
imp 410 104
all 411
all 412
* 372 4
s 414
= 109 415
imp 416 8
all 417
imp 418 8
* 2 415
+ 420 31
= 12 421
imp 422 8
all 423
imp 424 8
imp 425 8
imp 419 426
imp 427 8
imp 428 8
imp 413 429
imp 430 8
imp 431 8
imp 21 432
imp 433 8
imp 434 8
all 435
imp 436 8
imp 437 8
all 438
imp 439 8
+ 4 2
= 441 38
imp 442 8
all 443
imp 444 8
imp 440 445
all 446
imp 405 447
all 448
imp 449 8
imp 401 450
imp 451 8
= 49 4
imp 453 8
all 454
imp 455 8
= 54 12
imp 457 8
all 458
imp 459 8
= 2 4
imp 60 461
imp 460 462
all 463
imp 464 8
imp 456 465
imp 466 8
= 203 304
imp 468 8
all 469
imp 470 8
+ 309 38
= 12 472
imp 473 8
all 474
imp 475 8
imp 476 8
imp 471 477
imp 478 8
imp 479 8
imp 300 480
imp 481 8
imp 482 8
imp 21 483
imp 484 8
imp 485 8
all 486
imp 487 8
imp 488 8
all 489
imp 490 8
imp 491 8
imp 467 492
imp 493 8
imp 452 494
imp 494 452
imp 496 8
imp 495 497
imp 498 8
all 499
all 500
= 30 38
imp 502 8
all 503
imp 504 8
imp 494 8
imp 505 506
imp 507 8
imp 508 8
all 509
imp 510 8
imp 405 511
imp 232 512
all 513
all 514
all 515
imp 452 8
all 517
imp 518 8
all 519
= 302 415
imp 521 8
all 522
imp 523 8
+ 420 205
= 12 525
imp 526 8
all 527
imp 528 8
imp 529 8
imp 524 530
imp 531 8
imp 532 8
imp 413 533
imp 534 8
imp 535 8
imp 21 536
imp 537 8
imp 538 8
all 539
imp 540 8
imp 541 8
all 542
imp 543 8
= 30 31
imp 545 8
all 546
imp 547 8
= 441 204
imp 549 8
all 550
imp 551 8
imp 440 552
all 553
imp 548 554
all 555
imp 556 8
imp 544 557
imp 558 8
= 302 376
imp 560 8
all 561
imp 562 8
+ 381 205
= 12 564
imp 565 8
all 566
imp 567 8
imp 568 8
imp 563 569
imp 570 8
imp 571 8
imp 371 572
imp 573 8
imp 574 8
imp 21 575
imp 576 8
imp 577 8
all 578
imp 579 8
imp 580 8
all 581
imp 582 8
imp 405 554
all 584
imp 585 8
imp 583 586
imp 587 8
= 4 2
imp 588 589
imp 559 590
all 591
all 592
all 593
+ 12 48
+ 595 2
= 596 4
imp 597 8
all 598
imp 599 8
imp 452 600
all 601
all 602
imp 603 8
imp 594 604
imp 605 8
imp 606 8
imp 520 607
imp 608 8
imp 609 8
imp 516 610
imp 611 8
imp 612 8
imp 501 613
imp 614 8
imp 615 8
imp 364 616
imp 617 8
imp 618 8
imp 346 619
imp 620 8
imp 621 8
imp 141 622
imp 623 8"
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
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
s 51
+ 266 1
= 267 17
imp 268 89
all 269
imp 270 89
= 59 127
imp 272 89
all 273
imp 274 89
= 1 51
imp 276 89
= 1 17
imp 277 278
imp 275 279
all 280
imp 281 89
imp 271 282
imp 283 89
s 6
+ 285 1
s 183
* 287 127
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 6
= 142 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 284 302
imp 284 89
= 7 289
imp 305 89
all 306
imp 307 89
+ 294 5
= 142 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 304 316
imp 317 89
imp 303 318
imp 319 89
imp 265 320
imp 250 321
all 322
all 323
imp 246 89
imp 324 325
imp 326 89
imp 327 89
imp 246 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 231 6
imp 337 89
all 338
imp 339 89
all 340
= 231 17
imp 342 89
all 343
imp 344 89
= 231 5
imp 346 89
all 347
imp 348 89
= 231 69
imp 350 89
all 351
imp 352 89
imp 349 353
imp 345 354
all 355
all 356
* 127 1
= 358 17
imp 359 89
all 360
imp 361 89
= 358 69
imp 363 89
all 364
imp 365 89
imp 362 366
all 367
all 368
all 369
imp 188 123
all 371
all 372
= 25 69
imp 374 89
all 375
imp 376 89
imp 349 377
all 378
all 379
= 8 127
imp 381 89
all 382
imp 383 89
= 59 17
imp 385 89
all 386
imp 387 89
imp 384 388
imp 349 389
all 390
imp 136 89
imp 391 392
imp 393 89
imp 394 89
imp 349 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
s 127
= 7 403
imp 404 89
all 405
imp 406 89
* 403 1
+ 408 5
= 409 17
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 416 89
all 417
imp 418 89
all 419
all 420
* 252 1
+ 422 5
= 423 142
imp 424 89
all 425
imp 426 89
imp 427 89
imp 256 428
imp 429 89
imp 430 265
all 431
all 432
all 433
all 434
imp 265 89
all 436
imp 437 89
all 438
all 439
all 440
imp 349 212
all 442
* 5 5
* 5 444
s 445
= 58 446
imp 447 89
all 448
imp 449 89
imp 349 450
all 451
* 127 17
* 453 59
* 163 70
= 454 455
all 456
all 457
all 458
all 459
= 231 142
imp 461 89
all 462
imp 463 89
= 8 142
imp 465 89
all 466
imp 467 89
v n5
= 59 469
imp 470 89
all 471
imp 472 89
imp 468 473
imp 349 474
all 475
= 25 127
imp 477 89
all 478
imp 479 89
= 7 17
imp 481 89
all 482
imp 483 89
* 183 469
s 485
* 486 5
* 403 469
s 488
* 489 1
s 490
= 487 491
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 484 498
imp 480 499
imp 476 500
imp 464 501
all 502
all 503
all 504
all 505
s 70
* 5 507
+ 508 1
* 17 509
s 510
s 69
* 512 507
= 511 513
all 514
all 515
all 516
imp 219 275
imp 349 518
all 519
= 7 127
imp 521 89
all 522
imp 523 89
* 6 142
s 525
* 526 1
* 403 142
s 528
* 529 17
s 530
= 527 531
imp 532 89
all 533
imp 534 89
imp 524 535
all 536
imp 537 89
all 538
imp 539 89
imp 520 540
imp 345 541
all 542
all 543
s 408
+ 453 5
* 545 546
+ 17 547
* 1 546
+ 549 17
* 550 403
+ 551 5
= 548 552
all 553
all 554
all 555
all 556
= 184 529
imp 558 89
all 559
imp 560 89
* 1 529
+ 562 17
= 469 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
* 529 1
= 571 5
imp 572 89
all 573
imp 574 89
+ 469 5
= 576 563
imp 577 89
all 578
imp 579 89
imp 580 89
imp 561 581
imp 582 89
imp 575 583
imp 570 584
all 585
all 586
all 587
all 588
all 589
= 231 127
imp 591 89
all 592
imp 593 89
= 59 142
imp 595 89
all 596
imp 597 89
imp 384 598
imp 349 599
all 600
= 5 563
imp 602 89
all 603
imp 604 89
imp 605 89
imp 561 606
imp 607 89
= 184 469
imp 609 89
all 610
imp 611 89
v n6
* 183 613
s 614
= 7 615
imp 616 89
all 617
imp 618 89
v n7
* 1 615
+ 621 5
= 620 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 619 627
imp 628 89
= 127 622
imp 630 89
all 631
imp 632 89
imp 633 89
imp 619 634
imp 635 89
imp 629 636
imp 612 637
all 638
all 639
imp 640 89
imp 608 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 384 646
imp 601 647
imp 594 648
all 649
all 650
all 651
all 652
imp 265 468
all 654
all 655
all 656
all 657
imp 215 484
all 659
all 660
s 142
+ 662 1
s 469
= 663 664
imp 665 89
all 666
imp 667 89
* 662 5
+ 669 127
= 670 469
* 662 1
+ 672 17
= 673 469
imp 674 219
imp 671 675
imp 668 676
all 677
all 678
all 679
all 680
all 681
all 682
= 184 403
imp 684 89
all 685
imp 686 89
+ 408 17
= 688 142
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
= 409 142
imp 696 89
all 697
imp 698 89
imp 699 89
imp 407 700
imp 701 89
imp 702 119
imp 695 703
all 704
all 705
all 706
all 707
imp 265 430
all 709
all 710
all 711
all 712
= 7 529
imp 714 89
all 715
imp 716 89
+ 562 5
= 469 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 717 723
imp 724 89
imp 725 119
imp 570 726
all 727
all 728
all 729
all 730
all 731
= 143 5
imp 733 89
all 734
imp 735 89
* 183 142
s 737
= 7 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 5
= 127 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
imp 629 751
imp 612 752
all 753
all 754
imp 755 89
all 756
imp 757 89
imp 736 758
imp 391 759
imp 349 760
all 761
all 762
all 763
all 764
+ 403 1
s 669
= 766 767
imp 768 89
all 769
imp 770 89
* 1 767
+ 772 127
= 17 773
imp 774 89
all 775
imp 776 89
imp 777 89
imp 771 778
imp 779 89
= 184 613
imp 781 89
all 782
imp 783 89
* 183 620
s 785
= 7 786
imp 787 89
all 788
imp 789 89
v n8
* 1 786
+ 792 5
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 790 798
imp 799 89
imp 800 265
imp 784 801
all 802
all 803
imp 804 89
imp 780 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
all 813
all 814
all 815
all 816
* 183 791
s 818
= 7 819
imp 820 89
all 821
imp 822 89
v n9
* 1 819
+ 825 5
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
imp 833 629
imp 612 834
all 835
all 836
= 184 127
imp 838 89
all 839
imp 840 89
= 469 744
imp 842 89
all 843
imp 844 89
imp 845 89
imp 742 846
imp 847 89
imp 848 629
imp 841 849
imp 837 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
imp 784 321
all 859
all 860
imp 780 89
imp 861 862
imp 863 89
imp 864 89
imp 246 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
s 613
= 184 874
imp 875 89
all 876
imp 877 89
imp 878 321
all 879
all 880
s 662
* 882 5
s 883
= 766 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 127
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 246 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 304 909
imp 873 910
all 911
all 912
s 403
+ 914 1
= 915 884
imp 916 89
all 917
imp 918 89
+ 889 403
= 17 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 919 925
imp 926 89
imp 927 89
imp 881 928
imp 929 89
imp 930 89
imp 246 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 284 939
imp 873 940
all 941
all 942
imp 873 89
all 944
imp 945 89
all 946
= 267 5
imp 948 89
all 949
imp 950 89
= 1 5
imp 277 952
imp 388 953
all 954
imp 955 89
imp 951 956
imp 957 89
imp 958 89
imp 952 89
imp 960 89
imp 277 961
imp 962 89
imp 963 89
imp 388 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 959 969
imp 951 970
all 971
= 48 5
imp 973 89
all 974
imp 975 89
imp 976 206
all 977
= 70 5
imp 979 89
all 980
imp 981 89
= 5 0
imp 983 89
imp 207 984
imp 982 985
all 986
all 987
imp 207 123
imp 982 989
all 990
all 991
imp 484 89
imp 951 993
imp 994 89
imp 995 89
imp 388 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 959 1001
imp 951 1002
all 1003
= 358 5
imp 1005 89
all 1006
imp 1007 89
imp 982 1008
imp 362 1009
all 1010
all 1011
all 1012
* 0 0
+ 1014 1
= 1015 0
imp 1016 89
all 1017
imp 1018 89
* 51 51
= 231 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 201 89
imp 1028 219
all 1029
all 1030
s 444
+ 1032 1
* 6 6
= 1033 1034
imp 1035 89
all 1036
imp 1037 89
all 1038
+ 444 1
= 1040 444
imp 1041 89
all 1042
imp 1043 89
imp 1038 89
imp 1044 1045
imp 1046 89
all 1047
= 1040 17
imp 1049 89
all 1050
imp 1051 89
= 184 1034
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1052 1057
imp 1058 89
= 1040 403
imp 1060 89
all 1061
imp 1062 89
= 915 1034
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1063 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1059 1073
all 1074
all 1075
imp 1059 89
all 1077
imp 1078 89
all 1079
= 5 51
imp 1081 89
imp 202 959
imp 1082 1083
imp 982 1084
all 1085
all 1086
imp 201 959
imp 271 1088
imp 982 1089
all 1090
all 1091
= 663 127
imp 1093 89
all 1094
imp 1095 89
s 161
+ 1097 1
= 1098 163
imp 1099 89
all 1100
imp 1101 89
imp 123 1102
imp 345 1103
imp 1096 1104
all 1105
all 1106
all 1107
all 1108
= 7 444
imp 1110 89
all 1111
imp 1112 89
imp 951 1113
all 1114
imp 1059 484
imp 271 1116
all 1117
all 1118
all 1116
imp 951 1120
all 1121
* 17 17
+ 1123 1
= 1124 127
imp 1125 89
all 1126
imp 1127 89
= 1040 127
imp 1129 89
all 1130
imp 1131 89
= 766 1034
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1132 1137
imp 1138 89
imp 1139 123
imp 1128 1140
all 1141
all 1142
all 1143
all 1140
imp 388 89
imp 1145 1146
imp 951 1147
all 1148
imp 1149 89
imp 951 1150
imp 1151 89
imp 958 1152
imp 1152 958
imp 1154 89
imp 1153 1155
imp 1156 89
all 1157
imp 275 89
imp 219 1159
imp 951 1160
all 1161
imp 1162 284
imp 1056 1163
imp 271 1164
all 1165
all 1166
= 267 266
imp 1168 89
all 1169
imp 1170 89
= 59 266
imp 1172 89
all 1173
imp 1174 89
= 1 266
imp 277 1176
imp 1175 1177
all 1178
imp 1179 89
imp 1171 1180
imp 1181 89
imp 958 1146
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 277 1187
all 1188
= 267 233
imp 1190 89
all 1191
imp 1192 89
+ 238 51
= 17 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1193 1199
imp 1200 89
* 183 5
s 1202
+ 1203 1
= 1204 289
imp 1205 89
all 1206
imp 1207 89
+ 294 1202
= 142 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1208 1214
imp 1215 89
imp 265 1216
imp 250 1217
all 1218
all 1219
= 766 233
imp 1221 89
all 1222
imp 1223 89
+ 238 127
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
imp 1232 89
imp 1220 1233
imp 1234 89
imp 1235 89
imp 1201 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 276
all 1245
imp 878 1217
all 1247
all 1248
imp 1249 898
imp 1250 89
imp 1251 89
imp 1201 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
= 184 620
imp 1261 89
all 1262
imp 1263 89
imp 1264 1217
all 1265
all 1266
* 664 5
s 1268
= 766 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 127
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1267 1283
imp 1284 89
imp 1285 89
imp 1201 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 183 1
= 5 1295
imp 1296 89
imp 1294 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1260 1302
all 1303
all 1304
imp 784 1217
all 1306
all 1307
imp 1308 862
imp 1309 89
imp 1310 89
imp 1201 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 349
all 1320
all 1321
imp 388 119
imp 982 1323
all 1324
all 1325
= 59 51
imp 1327 89
all 1328
imp 1329 89
imp 1330 276
all 1331
imp 1330 89
imp 958 1333
all 1334
= 8 0
imp 1336 89
all 1337
imp 1338 89
imp 1339 206
all 1340
= 358 18
imp 1342 89
all 1343
imp 1344 89
imp 1345 1008
imp 362 1346
all 1347
all 1348
all 1349
imp 1201 89
imp 1220 1351
imp 1352 89
imp 1353 89
imp 1201 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
* 662 127
s 1363
+ 1364 1
= 1365 884
imp 1366 89
all 1367
imp 1368 89
+ 889 1363
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 1377 89
imp 1249 1378
imp 1379 89
imp 1380 89
imp 1201 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1319 1389
all 1390
all 1391
imp 1319 89
all 1393
imp 1394 89
all 1395
imp 1319 982
imp 345 1397
all 1398
all 1399
imp 119 982
all 1401
all 1402
= 663 1269
imp 1404 89
all 1405
imp 1406 89
+ 1274 142
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1407 1413
imp 1414 89
imp 1415 89
imp 1267 1416
imp 1417 89
imp 1418 89
imp 1201 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1294 119
imp 1427 1428
all 1429
all 1430
all 1431
+ 791 613
= 184 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 1217
all 1438
all 1439
+ 613 142
s 1441
* 1442 5
s 1443
= 766 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 127
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 1457 89
imp 1440 1458
imp 1459 89
imp 1460 89
imp 1201 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 1008
all 1470
all 1471
imp 1319 1472
all 1473
all 1474
= 184 791
imp 1476 89
all 1477
imp 1478 89
imp 1479 1217
all 1480
all 1481
* 874 5
s 1483
= 663 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 142
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1482 1498
imp 1499 89
imp 1500 89
imp 1201 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1294 982
imp 1509 1510
all 1511
all 1512
imp 123 1513
all 1514
all 1515
imp 1319 1008
all 1517
imp 123 1518
imp 345 1519
all 1520
all 1521
+ 17 51
= 8 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 958 1528
imp 1529 89
imp 1530 89
imp 136 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1319 1536
all 1537
all 1538
imp 324 1233
imp 1540 89
imp 1541 89
imp 246 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 206
all 1551
imp 1264 321
all 1553
all 1554
imp 1555 1283
imp 1556 89
imp 1557 89
imp 246 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 267 127
imp 1567 89
all 1568
imp 1569 89
= 1 127
imp 277 1571
imp 598 1572
all 1573
imp 1574 89
imp 1570 1575
imp 1576 89
imp 1577 209
imp 1577 89
imp 1579 119
imp 1580 89
imp 1578 1581
imp 1582 89
imp 1583 89
imp 1566 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 909 1589
all 1590
all 1591
imp 1555 1416
imp 1593 89
imp 1594 89
imp 246 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1566 119
imp 1603 1604
all 1605
all 1606
all 1607
s 620
= 184 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 321
all 1614
all 1615
s 664
* 1617 5
s 1618
= 766 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 127
= 17 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
imp 1632 89
imp 1616 1633
imp 1634 89
imp 1635 89
imp 246 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 1 6
imp 1577 1645
imp 1579 952
imp 1647 89
imp 1646 1648
imp 1649 89
imp 1644 1650
imp 1603 1651
all 1652
all 1653
all 1654
imp 612 321
all 1656
all 1657
* 403 5
s 1659
= 663 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 142
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1658 1674
imp 1675 89
imp 1676 89
imp 246 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 468 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 219 1691
imp 1603 1692
all 1693
all 1694
all 1695
imp 1644 123
imp 1603 1697
all 1698
all 1699
all 1700
imp 1479 321
all 1702
all 1703
imp 1704 1498
imp 1705 89
imp 1706 89
imp 246 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
+ 791 620
= 184 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 321
all 1721
all 1722
+ 613 469
s 1724
* 1725 5
s 1726
= 766 1727
imp 1728 89
all 1729
imp 1730 89
* 1 1727
+ 1732 127
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1731 1738
imp 1739 89
imp 1740 89
imp 1723 1741
imp 1742 89
imp 1743 89
imp 246 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 123
imp 1715 1753
all 1754
all 1755
all 1756
all 1757
imp 1566 123
imp 1715 1759
all 1760
all 1761
imp 123 1762
all 1763
all 1764
s 266
+ 17 1766
= 7 1767
imp 1768 89
all 1769
imp 1770 89
+ 1617 1
= 1772 1660
imp 1773 89
all 1774
imp 1775 89
+ 1665 664
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1658 1785
imp 1786 89
imp 1787 89
imp 246 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1771 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1294 1802
imp 1603 1803
all 1804
all 1805
all 1806
= 184 51
imp 1808 89
all 1809
imp 1810 89
imp 1811 321
all 1812
all 1813
* 266 5
s 1815
= 231 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 0
= 17 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
imp 1829 89
imp 1814 1830
imp 1831 89
imp 1832 89
imp 246 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1807 89
imp 1841 1842
imp 1843 89
imp 1844 89
imp 336 1845
imp 1846 89
= 184 664
imp 1848 89
all 1849
imp 1850 89
imp 1851 321
all 1852
all 1853
+ 882 1
* 914 5
s 1856
= 1855 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 662
= 17 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1870 89
imp 1854 1871
imp 1872 89
imp 1873 89
imp 246 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 909 468
all 1883
imp 484 1884
all 1885
imp 1886 89
imp 1882 1887
imp 1888 89
imp 958 1686
imp 1890 89
imp 1889 1891
imp 1891 1889
imp 1893 89
imp 1892 1894
imp 1895 89
all 1896
all 1897
= 7 142
imp 1899 89
all 1900
imp 1901 89
imp 1891 89
imp 1902 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 484 1908
imp 1603 1909
all 1910
all 1911
all 1912
imp 123 959
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
all 1918
all 1686
imp 1920 89
all 1921
imp 1889 89
all 1923
imp 1924 89
all 1925
= 1772 884
imp 1927 89
all 1928
imp 1929 89
+ 889 664
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 881 1939
imp 1940 89
imp 1941 89
imp 246 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
= 8 469
imp 1951 89
all 1952
imp 1953 89
imp 909 1954
all 1955
imp 524 1956
all 1957
imp 1958 89
imp 1950 1959
imp 1960 89
= 1772 1857
imp 1962 89
all 1963
imp 1964 89
+ 1862 664
= 17 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 1973 89
imp 1854 1974
imp 1975 89
imp 1976 89
imp 246 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 484 1956
all 1986
imp 1987 89
imp 1985 1988
imp 1989 89
imp 1990 119
imp 1961 1991
all 1992
all 1993
all 1994
= 184 266
imp 1996 89
all 1997
imp 1998 89
imp 1999 321
all 2000
all 2001
* 1766 5
s 2003
= 231 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 0
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
imp 2002 2018
imp 2019 89
imp 2020 89
imp 246 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
+ 266 613
= 184 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 321
all 2035
all 2036
+ 266 142
s 2038
* 2039 5
s 2040
= 766 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
imp 2054 89
imp 2037 2055
imp 2056 89
imp 2057 89
imp 246 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 219
all 2067
all 2068
+ 17 266
+ 2070 1
= 2071 5
imp 2072 89
all 2073
imp 2074 89
imp 1889 2075
all 2076
all 2077
imp 2078 89
imp 1995 2079
imp 2080 89
imp 2081 89
imp 1926 2082
imp 2083 89
imp 2084 89
imp 1913 2085
imp 2086 89
imp 2087 89
imp 1898 2088
imp 2089 89
imp 2090 89
imp 1396 2091
imp 2092 89
imp 2093 89
imp 1847 2094
imp 2095 89
hyp
mp 947 2097 2097
mp 1847 2097 2097
mp 1396 2097 2097
mp 1898 2097 2097
mp 1913 2097 2097
mp 1926 2097 2097
mp 1995 2097 2097
mp 2078 2104 2097
intro 2105
mp 2081 2103 2106
intro 2107
mp 2084 2102 2108
intro 2109
mp 2087 2101 2110
intro 2111
mp 2090 2100 2112
intro 2113
mp 2093 2099 2114
intro 2115
mp 2096 2098 2116
intro 2117
intro 2118
mp 951 2097 2097
intro 2120
intro 2121
mp 957 2097 2122
intro 2123
dne 2124
+ 127 266
+ 2126 1
= 2127 17
imp 2128 89
all 2129
imp 2130 89
+ 266 127
+ 2132 1
= 2133 17
imp 2134 89
all 2135
imp 2136 89
= 2127 2132
imp 2138 89
all 2139
imp 2140 89
+ 142 266
+ 2142 1
= 2143 2038
imp 2144 89
all 2145
imp 2146 89
+ 2038 1
= 2148 5
imp 2149 89
all 2150
imp 2151 89
= 2143 5
imp 2153 89
all 2154
imp 2155 89
imp 2152 2156
imp 2147 2157
+ 469 266
+ 2159 1
= 2160 17
imp 2161 89
all 2162
imp 2163 89
= 2160 5
imp 2165 89
all 2166
imp 2167 89
imp 123 2168
imp 2164 2169
all 2170
+ 266 17
spec 140 2070 2097
spec 2171 2172 2173
spec 2158 5 2174
= 2070 2172
= 2126 1
imp 2177 2156
spec 125 2070 2097
spec 2178 2172 2179
+ 51 17
+ 51 2181
= 1 2132
= 2132 1
+ 51 51
+ 2185 17
+ 2185 1
+ 51 231
= 2187 2188
+ 51 5
+ 2190 1
+ 51 8
= 2191 2192
all 2193
spec 23 51 2097
spec 2194 51 2195
spec 2189 17 2196
+ 1 127
= 2132 2198
= 1 2185
= 2185 1
+ 51 0
s 2202
= 2203 208
add0 51
law 2205
refl 2203
law 2207
subst 2204 2202 51 2206 2208
addS 51 0
law 2210
subst 2201 2203 266 2209 2211
refl 2185
law 2213
subst 2200 2185 266 2212 2214
refl 2172
law 2216
subst 2199 266 2185 2215 2217
subst 2184 2186 2182 2197 2218
subst 2183 2172 2182 2219 2217
+ 17 2185
+ 127 2185
= 2222 1
+ 51 1523
+ 127 51
+ 51 2225
= 2226 231
= 128 2198
spec 15 17 2097
spec 2228 51 2229
refl 2224
law 2231
subst 2227 1523 2181 2230 2232
+ 127 231
+ 51 128
= 2234 2235
+ 142 8
+ 5 143
= 2237 2238
all 2239
spec 34 17 2097
spec 2240 51 2241
spec 2236 51 2242
subst 2223 2224 2182 2233 2243
= 2126 128
refl 2070
law 2246
subst 2245 266 2185 2215 2247
subst 2177 2221 2182 2244 2248
subst 2177 2182 2172 2220 2249
mp 2176 2180 2250
mp 2141 2175 2251
+ 266 5
+ 2253 1
= 2254 17
imp 2255 89
all 2256
imp 2257 89
= 2133 2253
imp 2259 89
all 2260
imp 2261 89
= 2148 2172
imp 2263 89
all 2264
imp 2265 89
+ 2172 1
= 2267 5
imp 2268 89
all 2269
imp 2270 89
imp 2271 2152
imp 2266 2272
+ 266 469
+ 2274 1
= 2275 17
imp 2276 89
all 2277
imp 2278 89
= 2275 5
imp 2280 89
all 2281
imp 2282 89
imp 123 2283
imp 2279 2284
all 2285
spec 140 2172 2097
spec 2286 267 2287
spec 2273 5 2288
= 2148 2253
imp 2290 89
all 2291
imp 2292 89
imp 736 2293
imp 1171 2294
= 2267 2253
imp 2296 89
all 2297
imp 2298 89
imp 123 2299
imp 1171 2300
all 2301
= 2267 150
imp 2303 89
all 2304
imp 2305 89
imp 123 2306
imp 1570 2307
all 2308
all 2309
spec 159 266 2097
spec 2310 266 2311
spec 2302 17 2312
spec 2295 1 2313
spec 107 266 2097
mp 1171 2314 2315
= 184 2274
imp 2317 89
all 2318
imp 2319 89
imp 2320 321
all 2321
all 2322
+ 664 1
s 2132
* 2325 5
s 2326
= 2324 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 469
= 17 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
imp 2340 89
imp 2323 2341
imp 2342 89
imp 2343 89
imp 246 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
spec 2068 1 2097
spec 2067 17 2353
+ 874 1
= 2355 1660
imp 2356 89
all 2357
imp 2358 89
+ 1665 613
= 17 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2359 2365
imp 2366 89
imp 2367 89
imp 1658 2368
imp 2369 89
imp 2370 89
imp 246 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
= 1 2253
refl 267
law 2381
subst 2380 267 5 2097 2382
subst 2379 5 267 2383 2097
mp 2352 2354 2384
mp 136 2316 2385
mp 2262 2289 2386
= 2253 1
imp 2388 2271
spec 125 267 2097
spec 2389 5 2390
mp 948 2391 2097
mp 2258 2387 2392
mp 2137 2252 2393
mp 2131 2097 2394
intro 2395
gen 2396
mp 950 2125 2397
intro 2398
dne 2399
intro 2400
mp 1685 2097 2097
intro 2402
intro 2403
mp 1890 2097 2404
intro 2405
dne 2406
mp 1685 2401 2407
intro 2408
mp 958 2097 2097
intro 2410
intro 2411
mp 1890 2097 2412
intro 2413
dne 2414
mp 958 2409 2415
intro 2416
= 2324 1660
imp 2418 89
all 2419
imp 2420 89
+ 1665 469
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
imp 2429 89
imp 1658 2430
imp 2431 89
imp 2432 89
imp 246 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 958 2442
imp 2443 89
imp 1990 2444
imp 2444 1990
imp 2446 89
imp 2445 2447
imp 2448 89
spec 1897 5 2097
spec 2449 1 2450
mp 1892 2097 2097
intro 2452
intro 2453
mp 1895 2451 2454
intro 2455
dne 2456
mp 1889 2457 2097
mp 1891 2417 2458
intro 2459
gen 2460
gen 2461
mp 2078 2119 2462
intro 2463
+ 266 874
= 184 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 321
all 2470
all 2471
+ 266 662
s 2473
* 2474 5
s 2475
= 766 2476
imp 2477 89
all 2478
imp 2479 89
* 1 2476
+ 2481 127
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
imp 2489 89
imp 2472 2490
imp 2491 89
imp 2492 89
imp 246 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
= 8 183
imp 2502 89
all 2503
imp 2504 89
imp 2501 2505
all 2506
imp 2068 2507
all 2508
+ 266 0
= 184 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 321
all 2515
all 2516
s 2510
* 2518 5
s 2519
= 766 2520
imp 2521 89
all 2522
imp 2523 89
* 1 2520
+ 2525 127
= 17 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2524 2531
imp 2532 89
imp 2533 89
imp 2517 2534
imp 2535 89
imp 2536 89
imp 246 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 1339
all 2546
ind 2068
spec 125 1 2097
spec 124 0 2549
= 766 2004
imp 2551 89
all 2552
imp 2553 89
+ 2009 127
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 2002 2563
imp 2564 89
imp 2565 89
imp 246 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
= 663 2004
imp 2575 89
all 2576
imp 2577 89
+ 2009 142
= 17 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
imp 2586 89
imp 2002 2587
imp 2588 89
imp 2589 89
imp 246 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2574 119
imp 2598 2599
all 2600
spec 1607 266 2097
spec 2601 1 2602
spec 2600 0 2603
= 2510 1
refl 266
law 2606
subst 1176 266 2185 2215 2607
+ 2185 0
add0 2185
law 2610
+ 1 0
= 2510 2612
refl 2510
law 2614
subst 2613 266 2185 2215 2615
subst 2605 2609 2185 2611 2616
subst 2605 2185 266 2608 2617
subst 1685 2510 266 2618 2097
mp 2574 2604 2619
mp 2029 2620 2097
mp 206 2550 2621
intro 2622
gen 2623
mp 2547 2548 2624
+ 266 620
= 184 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 321
all 2631
all 2632
s 2274
* 2634 5
s 2635
= 766 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 127
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 2633 2650
imp 2651 89
imp 2652 89
imp 246 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
spec 946 2253 2097
= 25 403
imp 2665 89
all 2666
imp 2667 89
= 267 2132
imp 2669 89
all 2670
imp 2671 89
= 59 2038
imp 2673 89
all 2674
imp 2675 89
imp 277 2183
imp 2676 2677
all 2678
imp 2679 89
imp 2672 2680
imp 2681 89
imp 2682 89
= 8 662
imp 2684 89
all 2685
imp 2686 89
imp 2682 209
imp 2683 119
imp 2689 89
imp 2688 2690
s 2626
= 184 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 321
all 2697
all 2698
s 2634
* 2700 5
s 2701
= 663 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 142
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2715 89
imp 2699 2716
imp 2717 89
imp 2718 89
imp 246 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
+ 266 791
= 184 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 321
all 2733
all 2734
s 2030
* 2736 5
s 2737
= 663 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 142
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2751 89
imp 2735 2752
imp 2753 89
imp 2754 89
imp 246 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
s 2728
= 184 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 321
all 2769
all 2770
s 2736
* 2772 5
s 2773
= 766 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 127
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 2787 89
imp 2771 2788
imp 2789 89
imp 2790 89
imp 246 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
= 267 2038
imp 2800 89
all 2801
imp 2802 89
= 59 2274
imp 2804 89
all 2805
imp 2806 89
= 1 2038
imp 277 2808
imp 2807 2809
all 2810
imp 2811 89
imp 2803 2812
imp 2813 89
imp 2814 1645
imp 2814 89
imp 2816 952
imp 2817 89
imp 2815 2818
imp 2819 89
imp 2799 2820
imp 2763 2821
+ 266 824
= 184 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 321
all 2828
all 2829
* 2692 5
s 2831
= 663 2832
imp 2833 89
all 2834
imp 2835 89
* 1 2832
+ 2837 142
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
imp 2845 89
imp 2830 2846
imp 2847 89
imp 2848 89
imp 246 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
s 2823
= 184 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 321
all 2863
all 2864
s 2692
* 2866 5
s 2867
= 766 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 127
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2865 2882
imp 2883 89
imp 2884 89
imp 246 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
= 267 2274
imp 2894 89
all 2895
imp 2896 89
= 59 2030
imp 2898 89
all 2899
imp 2900 89
= 1 2274
imp 277 2902
imp 2901 2903
all 2904
imp 2905 89
imp 2897 2906
imp 2907 89
imp 2908 1645
imp 2908 89
imp 2910 952
imp 2911 89
imp 2909 2912
imp 2913 89
imp 2893 2914
imp 2857 2915
all 2916
spec 1654 2172 2097
spec 2917 1 2918
spec 2822 5 2919
mp 2661 2920 2097
+ 266 183
s 2172
+ 266 403
= 2924 1
+ 51 2182
= 1 2325
= 2325 1
+ 2182 51
+ 51 127
+ 51 2930
+ 2931 51
= 2932 1
+ 2181 51
+ 51 2934
+ 2930 51
+ 51 2936
= 2937 231
= 2936 1
+ 2930 1
= 2940 2235
spec 2194 17 2195
spec 2941 51 2942
subst 2939 2224 2182 2233 2943
refl 2935
law 2945
subst 2938 2934 2182 2944 2946
+ 2931 1
+ 51 2940
= 2948 2949
spec 2194 2181 2195
spec 2950 51 2951
subst 2933 2935 2926 2947 2952
s 2182
= 1 2932
+ 2182 0
s 2956
+ 2931 0
s 2958
= 2959 208
add0 2182
law 2961
refl 2957
law 2963
subst 2960 2956 2182 2962 2964
addS 2182 0
law 2966
subst 2933 2957 2954 2965 2967
refl 2929
law 2969
subst 2955 2929 2954 2968 2970
= 2325 208
refl 2923
law 2973
subst 2972 2172 2182 2219 2974
subst 2928 2954 2929 2971 2975
subst 2928 2929 2926 2953 2976
subst 2927 2923 2926 2977 2974
+ 2185 2181
spec 2189 2181 2196
+ 2185 183
+ 2185 403
= 2982 2187
= 403 1
= 1 2225
= 2225 1
+ 17 0
s 2987
+ 127 0
s 2989
= 2990 208
add0 17
law 2992
refl 2988
law 2994
subst 2991 2987 17 2993 2995
addS 17 0
law 2997
subst 2986 2988 183 2996 2998
refl 1523
law 3000
subst 2985 1523 183 2999 3001
subst 2984 1523 2181 2230 3002
refl 2981
law 3004
subst 2983 183 2181 3003 3005
+ 1 403
= 2924 3007
refl 2922
law 3009
subst 3008 266 2185 2215 3010
subst 2925 2981 2979 3006 3011
subst 2925 2979 2926 2980 3012
subst 2925 2926 2923 2978 3013
subst 2441 2922 2923 3014 2097
mp 2727 2921 3015
mp 2689 2097 2097
intro 3017
intro 3018
mp 2691 3016 3019
intro 3020
dne 3021
mp 2683 3022 2097
refl 5
law 3024
subst 278 5 1 3023 3025
= 128 403
imp 3027 89
all 3028
imp 3029 89
= 25 142
imp 3031 89
all 3032
imp 3033 89
imp 736 123
imp 3034 3035
spec 140 1 2097
spec 139 17 3037
spec 3036 183 3038
= 766 2738
imp 3040 89
all 3041
imp 3042 89
+ 2743 127
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3043 3049
imp 3050 89
imp 3051 89
imp 2735 3052
imp 3053 89
imp 3054 89
imp 246 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 468
spec 3064 1 2097
mp 2661 3065 2097
mp 384 3039 3066
spec 117 17 2097
mp 3030 3067 3068
subst 2687 1 5 3026 3069
mp 2668 2097 3070
intro 3071
mp 2688 2097 2097
intro 3073
intro 3074
mp 2691 3016 3075
intro 3076
dne 3077
mp 2682 3078 2097
subst 278 5 208 3079 3025
spec 190 1 2097
spec 189 17 3081
mp 384 3082 3066
subst 2687 208 5 3080 3083
mp 2668 2097 3084
intro 3085
mp 2683 3072 3086
intro 3087
dne 3088
mp 2668 2097 3089
intro 3090
gen 3091
mp 2663 2664 3092
intro 3093
dne 3094
intro 3095
gen 3096
intro 3097
gen 3098
mp 2509 2625 3099
mp 2069 2464 3100
intro 3101
= 267 51
imp 3103 89
all 3104
imp 3105 89
imp 277 276
imp 1330 3107
all 3108
imp 3109 89
imp 3106 3110
imp 3111 89
imp 3112 89
= 766 1816
imp 3114 89
all 3115
imp 3116 89
+ 1821 127
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 89
imp 1814 3126
imp 3127 89
imp 3128 89
imp 246 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3113 2574
imp 3137 3138
spec 912 51 2097
spec 3139 0 3140
= 267 0
imp 3142 89
all 3143
imp 3144 89
imp 277 206
imp 102 3146
all 3147
imp 3148 89
imp 3145 3149
imp 3150 89
imp 3151 89
imp 3152 3137
imp 1550 3153
spec 912 0 2097
spec 3154 0 3155
mp 336 3156 2097
spec 196 51 2097
= 2 51
imp 3159 89
all 3160
imp 3161 89
imp 112 951
imp 3145 3163
imp 123 951
imp 271 3165
all 3166
spec 140 266 2097
spec 3167 0 3168
spec 3164 51 3169
mp 3145 2097 2097
intro 3171
intro 3172
mp 3150 2097 3173
intro 3174
dne 3175
mp 3145 3170 3176
spec 112 51 2097
mp 3162 3177 3178
mp 3106 3158 3179
intro 3180
mp 3152 3157 3181
mp 1841 3141 3182
mp 3106 2097 2097
intro 3184
intro 3185
mp 3111 2097 3186
intro 3187
dne 3188
mp 3106 3158 3189
intro 3190
mp 3113 3183 3191
mp 2029 3102 3192
intro 3193
= 2324 767
imp 3195 89
all 3196
imp 3197 89
+ 772 469
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 3206 89
imp 861 3207
imp 3208 89
imp 3209 89
imp 246 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 284 3219
imp 3220 89
= 17 1
imp 384 3222
imp 136 3223
spec 229 5 2097
spec 3224 1 3225
spec 1030 1 2097
spec 1029 5 3227
= 766 127
imp 3229 89
all 3230
imp 3231 89
spec 196 17 2097
= 128 127
imp 3234 89
all 3235
imp 3236 89
= 663 142
imp 3238 89
all 3239
imp 3240 89
= 663 5
imp 3242 89
all 3243
imp 3244 89
imp 736 3245
imp 3241 3246
= 2324 17
imp 3248 89
all 3249
imp 3250 89
= 2324 5
imp 3252 89
all 3253
imp 3254 89
imp 123 3255
imp 3251 3256
all 3257
spec 140 183 2097
spec 3258 17 3259
spec 3247 17 3260
s 874
+ 3262 1
= 3263 884
imp 3264 89
all 3265
imp 3266 89
+ 889 874
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3267 3273
imp 3274 89
imp 3275 89
imp 881 3276
imp 3277 89
imp 3278 89
imp 246 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 1566 3245
imp 3287 3288
= 663 1619
imp 3290 89
all 3291
imp 3292 89
+ 1624 142
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 1616 3302
imp 3303 89
imp 3304 89
imp 246 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
= 766 1484
imp 3314 89
all 3315
imp 3316 89
+ 1489 127
= 17 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3317 3323
imp 3324 89
imp 3325 89
imp 1704 3326
imp 3327 89
imp 3328 89
imp 246 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 123
imp 3313 3338
all 3339
s 791
= 184 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 321
all 3346
all 3347
* 3262 5
s 3349
= 663 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 142
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
imp 3363 89
imp 3348 3364
imp 3365 89
imp 3366 89
imp 246 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 1759
all 3376
all 3377
imp 201 3378
spec 1764 208 2097
spec 3379 5 3380
mp 484 3381 2097
spec 3340 183 3382
spec 3289 17 3383
spec 942 1 2097
spec 941 17 3385
mp 2441 3386 2097
mp 958 3387 2097
mp 1985 3384 3388
mp 3218 3389 2097
mp 3232 3261 3390
spec 107 17 2097
mp 3237 3391 3392
mp 3232 3233 3393
intro 3394
mp 993 3228 3395
mp 123 3226 3396
= 766 5
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3402 384
spec 1030 5 2097
spec 3403 1 3404
= 3263 1619
imp 3406 89
all 3407
imp 3408 89
+ 1624 874
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3409 3415
imp 3416 89
imp 3417 89
imp 1616 3418
imp 3419 89
imp 3420 89
imp 246 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 873 3245
imp 3429 3430
s 824
= 184 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 321
all 3437
all 3438
s 1609
* 3440 5
s 3441
= 663 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 142
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
imp 3455 89
imp 3439 3456
imp 3457 89
imp 3458 89
imp 246 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 1759
all 3468
all 3469
imp 3401 3470
spec 1764 6 2097
spec 3471 1 3472
mp 201 3473 2097
spec 3377 183 3474
spec 3431 17 3475
= 915 1619
imp 3477 89
all 3478
imp 3479 89
+ 1624 403
= 17 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 89
imp 1616 3489
imp 3490 89
imp 3491 89
imp 246 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 1577 3500
imp 1566 3501
spec 942 5 2097
spec 3502 17 3503
mp 3218 3504 2097
mp 284 3505 2097
mp 1950 3476 3506
mp 2441 3507 2097
mp 3232 3261 3508
mp 3237 3509 3392
mp 3232 3233 3510
intro 3511
mp 1028 3405 3512
mp 219 3397 3513
intro 3514
mp 2441 2097 2097
intro 3516
intro 3517
mp 2443 2097 3518
intro 3519
dne 3520
mp 2441 3515 3521
intro 3522
mp 2443 2097 2412
intro 3524
dne 3525
mp 958 3523 3526
intro 3527
= 3263 1857
imp 3529 89
all 3530
imp 3531 89
+ 1862 874
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 3540 89
imp 1854 3541
imp 3542 89
imp 3543 89
imp 246 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
= 8 613
imp 3553 89
all 3554
imp 3555 89
imp 909 3556
all 3557
imp 484 3558
all 3559
imp 3560 89
imp 3552 3561
imp 3562 89
imp 2379 89
imp 958 3564
imp 3565 89
imp 3563 3566
imp 3566 3563
imp 3568 89
imp 3567 3569
imp 3570 89
spec 1897 17 2097
spec 3571 1 3572
mp 2445 2097 2097
intro 3574
intro 3575
mp 2448 3573 3576
intro 3577
dne 3578
mp 1990 3579 2097
mp 2444 3528 3580
intro 3581
mp 3218 2097 2097
intro 3583
intro 3584
mp 3220 2097 3585
intro 3586
dne 3587
mp 3218 3582 3588
intro 3589
mp 284 2097 2097
intro 3591
intro 3592
mp 3220 2097 3593
intro 3594
dne 3595
mp 284 3590 3596
intro 3597
imp 1961 3221
imp 3221 1961
imp 3600 89
imp 3599 3601
spec 3571 5 3572
mp 3599 2097 2097
intro 3604
intro 3605
mp 3602 3603 3606
intro 3607
dne 3608
mp 1961 3609 2097
mp 3221 3598 3610
intro 3611
intro 3612
gen 3613
gen 3614
gen 3615
mp 1995 3194 3616
intro 3617
= 1855 1660
imp 3619 89
all 3620
imp 3621 89
+ 1665 662
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 89
imp 1658 3631
imp 3632 89
imp 3633 89
imp 246 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
spec 1921 208 2097
imp 1990 89
all 3646
imp 3647 89
imp 2444 89
imp 484 3649
imp 3650 89
imp 3651 89
all 3652
= 184 183
imp 3654 89
all 3655
imp 3656 89
= 1772 767
imp 3658 89
all 3659
imp 3660 89
+ 772 664
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
imp 3669 89
imp 861 3670
imp 3671 89
imp 3672 89
imp 246 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 524 1903
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 407 3686
imp 3681 3687
spec 1912 1 2097
spec 1911 6 3689
spec 3688 5 3690
mp 3642 3691 2097
spec 107 6 2097
mp 3657 3692 3693
imp 3563 89
all 3695
imp 3696 89
spec 3695 1 2097
mp 2446 2097 2097
intro 3699
intro 3700
mp 2448 3573 3701
intro 3702
dne 3703
mp 2441 2410 2097
intro 3705
mp 2444 3704 3706
mp 1990 3698 3707
intro 3708
intro 3709
mp 2441 3710 3521
intro 3711
mp 958 3712 3526
intro 3713
mp 2444 2097 2097
intro 3715
intro 3716
mp 3650 2097 3717
intro 3718
dne 3719
mp 2444 3714 3720
intro 3721
mp 484 2097 2097
intro 3723
intro 3724
mp 3650 2097 3725
intro 3726
dne 3727
mp 484 3722 3728
intro 3729
mp 3651 3730 2097
mp 3697 2097 3731
intro 3732
gen 3733
mp 3653 3694 3734
intro 3735
dne 3736
mp 3648 2097 3737
intro 3738
gen 3739
mp 3644 3645 3740
intro 3741
dne 3742
gen 3743
mp 1926 3618 3744
intro 3745
imp 3644 89
imp 1921 3747
all 3748
= 231 1660
imp 3750 89
all 3751
imp 3752 89
+ 1665 0
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 89
imp 1658 3762
imp 3763 89
imp 3764 89
imp 246 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
ind 1921
spec 3774 0 2097
mp 336 3778 2097
intro 3779
mp 3776 3777 3780
all 1797
imp 3782 89
spec 1918 1 2097
= 3263 1660
imp 3785 89
all 3786
imp 3787 89
+ 1665 874
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 3796 89
imp 1658 3797
imp 3798 89
imp 3799 89
imp 246 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
spec 946 1 2097
+ 3440 1
= 3813 1660
imp 3814 89
all 3815
imp 3816 89
+ 1665 1609
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3817 3823
imp 3824 89
imp 3825 89
imp 1658 3826
imp 3827 89
imp 3828 89
imp 246 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
= 8 403
imp 3841 89
all 3842
imp 3843 89
imp 3844 3838
imp 3845 89
imp 3846 89
all 3847
= 663 6
imp 3849 89
all 3850
imp 3851 89
= 1855 1619
imp 3853 89
all 3854
imp 3855 89
+ 1624 662
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3856 3862
imp 3863 89
imp 3864 89
imp 1616 3865
imp 3866 89
imp 3867 89
imp 246 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 2687 1686
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 2505 3881
imp 3876 3882
= 8 664
imp 3884 89
all 3885
imp 3886 89
imp 3887 1686
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 219 3892
imp 3375 3893
all 3894
spec 1695 6 2097
spec 3895 208 3896
spec 3883 403 3897
spec 3502 1 3503
mp 873 3899 2097
mp 284 3900 2097
mp 939 3898 3901
+ 469 1
= 3903 5
imp 3904 89
all 3905
imp 3906 89
= 2324 6
imp 3908 89
all 3909
imp 3910 89
imp 3907 3911
spec 190 127 2097
spec 3912 1 3913
= 2355 1269
imp 3915 89
all 3916
imp 3917 89
+ 1274 613
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 1555 3927
imp 3928 89
imp 3929 89
imp 246 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
+ 1609 1
= 3939 1484
imp 3940 89
all 3941
imp 3942 89
+ 1489 620
= 17 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3943 3949
imp 3950 89
imp 3951 89
imp 1704 3952
imp 3953 89
imp 3954 89
imp 246 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 1566 3907
imp 3963 3964
= 184 824
imp 3966 89
all 3967
imp 3968 89
imp 3969 321
all 3970
all 3971
* 1609 5
s 3973
= 663 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 142
= 17 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
imp 3987 89
imp 3972 3988
imp 3989 89
imp 3990 89
imp 246 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 3338
all 4000
v n10
= 184 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 321
all 4007
all 4008
* 3341 5
s 4010
= 663 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 142
= 17 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
imp 4024 89
imp 4009 4025
imp 4026 89
imp 4027 89
imp 246 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 1759
all 4037
all 4038
imp 736 4039
spec 1764 17 2097
spec 4040 5 4041
mp 132 4042 2097
spec 4001 127 4043
spec 3965 1 4044
mp 3938 4045 2097
mp 873 4046 2097
mp 736 3914 4047
mp 3852 3902 4048
s 3341
+ 4050 1
= 4051 1660
imp 4052 89
all 4053
imp 4054 89
+ 1665 3341
= 17 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4055 4061
imp 4062 89
imp 4063 89
imp 1658 4064
imp 4065 89
imp 4066 89
imp 246 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
spec 4076 1 2097
mp 3837 2097 2097
intro 4080
intro 4081
mp 3845 2097 4082
intro 4083
dne 4084
mp 3837 4079 4085
intro 4086
mp 4078 2097 4087
intro 4088
gen 4089
mp 3848 4049 4090
intro 4091
dne 4092
mp 3840 2097 4093
intro 4094
gen 4095
mp 945 3812 4096
intro 4097
dne 4098
intro 4099
mp 1914 2097 2412
intro 4101
dne 4102
mp 958 4100 4103
intro 4104
mp 123 2097 2097
intro 4106
intro 4107
mp 1914 2097 4108
intro 4109
dne 4110
mp 123 4105 4111
intro 4112
mp 1915 4113 2097
mp 3811 2097 4114
intro 4115
gen 4116
mp 1917 3784 4117
intro 4118
dne 4119
mp 3783 2097 4120
intro 4121
gen 4122
mp 1920 2097 4123
intro 4124
dne 4125
intro 4126
gen 4127
mp 3749 3781 4128
mp 1922 3746 4129
intro 4130
spec 1395 1 2097
imp 136 959
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
= 59 1523
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 958 4142
imp 4143 89
imp 4144 89
all 4145
+ 1 51
= 4147 51
imp 4148 89
spec 1188 4147 2097
= 0 1
imp 4151 89
imp 349 4152
spec 204 0 2097
spec 4153 1 4154
imp 1294 349
spec 1321 5 2097
spec 4156 1 4157
mp 1319 4158 2097
mp 349 4155 4159
refl 1
law 4161
subst 952 1 0 2097 4162
mp 4151 4160 4163
intro 4164
+ 0 51
= 4147 4166
= 8 2
imp 4168 983
spec 40 1 2097
spec 39 0 4170
spec 4169 51 4171
+ 5 51
= 4173 1
= 1 4166
spec 3 51 2097
refl 4166
law 4177
subst 4175 4166 51 4176 4178
subst 4174 51 4166 4179 2097
mp 4167 4172 4180
mp 206 4165 4181
intro 4182
mp 4149 4150 4183
imp 736 959
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
spec 4187 1 2097
imp 384 89
spec 221 1 2097
spec 220 17 4192
spec 1334 1 2097
mp 958 4194 2097
= 70 127
imp 4196 89
all 4197
imp 4198 89
= 70 150
imp 4200 89
all 4201
imp 4202 89
imp 4203 982
imp 4199 4204
spec 1349 1 2097
spec 1348 5 4206
spec 4205 51 4207
imp 1482 3326
imp 4209 89
imp 4210 89
imp 1201 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 982
spec 1521 1 2097
spec 1520 17 4221
= 231 266
imp 4223 89
all 4224
imp 4225 89
imp 951 349
imp 4226 4227
imp 123 349
imp 345 4229
all 4230
spec 140 51 2097
spec 4231 266 4232
spec 4228 1 4233
spec 117 51 2097
mp 4226 4234 4235
mp 951 4236 2125
mp 349 4222 4237
mp 384 4238 2097
spec 4220 5 4239
mp 1427 4240 2097
mp 388 4208 4241
mp 4141 4242 2097
mp 1330 4195 4243
intro 4244
mp 4191 4193 4245
mp 136 2097 4246
mp 958 4247 2097
intro 4248
mp 4134 4190 4249
intro 4250
intro 4251
mp 4141 2097 2097
intro 4253
intro 4254
mp 4143 2097 4255
intro 4256
dne 4257
mp 4141 4252 4258
intro 4259
mp 4143 2097 2412
intro 4261
dne 4262
mp 958 4260 4263
intro 4264
mp 4144 4265 2097
mp 4189 2097 4266
intro 4267
gen 4268
mp 4146 4184 4269
intro 4270
dne 4271
mp 4137 2097 4272
intro 4273
gen 4274
mp 1394 4132 4275
intro 4276
dne 4277
gen 4278
mp 1919 4131 4279
intro 4280
= 7 662
imp 4282 89
all 4283
imp 4284 89
imp 4285 1903
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 484 4290
imp 3313 4291
all 4292
all 4293
imp 1912 4294
all 4295
= 663 233
imp 4297 89
all 4298
imp 4299 89
+ 238 142
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4300 4306
imp 4307 89
imp 4308 89
imp 324 4309
imp 4310 89
imp 4311 89
imp 246 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
= 7 0
imp 4321 89
all 4322
imp 4323 89
imp 4324 1903
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 484 4329
imp 4320 4330
all 4331
all 4332
ind 1912
spec 196 1 2097
imp 112 201
imp 250 4336
= 766 17
imp 4338 89
all 4339
imp 4340 89
imp 123 3401
imp 4341 4342
all 4343
spec 140 208 2097
spec 4344 0 4345
spec 4337 1 4346
spec 1551 5 2097
mp 4320 4348 2097
subst 201 5 0 4349 2097
mp 4324 4347 4350
spec 112 1 2097
mp 112 4351 4352
mp 195 4335 4353
intro 4354
dne 4355
intro 4356
intro 4357
gen 4358
gen 4359
mp 4333 4334 4360
imp 3337 89
all 4362
spec 946 17 2097
= 7 664
imp 4365 89
all 4366
imp 4367 89
imp 4368 3649
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
= 267 142
imp 4374 89
all 4375
imp 4376 89
= 1 142
imp 277 4378
imp 473 4379
all 4380
imp 4381 89
imp 4377 4382
imp 4383 89
imp 4384 89
= 17 208
imp 4384 4386
imp 4385 3222
imp 4388 89
imp 4387 4389
= 2324 3350
imp 4391 89
all 4392
imp 4393 89
+ 3355 469
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 3348 4403
imp 4404 89
imp 4405 89
imp 246 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
= 766 3442
imp 4415 89
all 4416
imp 4417 89
+ 3447 127
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 89
imp 3439 4427
imp 4428 89
imp 4429 89
imp 246 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
= 267 469
imp 4439 89
all 4440
imp 4441 89
= 59 613
imp 4443 89
all 4444
imp 4445 89
= 1 469
imp 277 4447
imp 4446 4448
all 4449
imp 4450 89
imp 4442 4451
imp 4452 89
imp 4453 1645
imp 4453 89
imp 4455 952
imp 4456 89
imp 4454 4457
imp 4458 89
imp 4438 4459
imp 3999 4460
s 4002
= 184 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 321
all 4467
all 4468
* 4050 5
s 4470
= 766 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 127
= 17 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
imp 4484 89
imp 4469 4485
imp 4486 89
imp 4487 89
imp 246 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
= 267 613
imp 4497 89
all 4498
imp 4499 89
= 59 620
imp 4501 89
all 4502
imp 4503 89
= 1 613
imp 277 4505
imp 4504 4506
all 4507
imp 4508 89
imp 4500 4509
imp 4510 89
imp 4511 1645
imp 4511 89
imp 4513 952
imp 4514 89
imp 4512 4515
imp 4516 89
imp 4496 4517
imp 4036 4518
all 4519
spec 1654 127 2097
spec 4520 1 4521
spec 4461 17 4522
mp 3337 4523 2097
mp 4414 4524 2097
mp 4388 2097 2097
intro 4526
intro 4527
mp 4390 4525 4528
intro 4529
dne 4530
mp 4385 4531 2097
subst 3401 17 1 4532 2097
mp 201 2097 4533
intro 4534
dne 4535
mp 4373 2097 4536
intro 4537
= 663 662
imp 4539 89
all 4540
imp 4541 89
imp 1715 89
imp 4384 4543
imp 4544 89
imp 4545 89
imp 4542 4546
imp 4547 89
spec 4371 127 2097
spec 107 403 2097
mp 4542 2097 4550
mp 4384 2097 2097
= 766 3974
imp 4553 89
all 4554
imp 4555 89
+ 3979 127
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 3972 4565
imp 4566 89
imp 4567 89
imp 246 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
= 766 6
imp 4577 89
all 4578
imp 4579 89
imp 4580 136
spec 372 5 2097
spec 4581 1 4582
mp 4387 2097 2097
intro 4584
intro 4585
mp 4390 4525 4586
intro 4587
dne 4588
mp 4384 4589 2097
subst 3401 17 208 4590 2097
mp 188 4583 4591
mp 123 3226 4592
mp 1028 3405 2097
mp 219 4593 4594
subst 278 5 1 4595 3025
subst 4576 1 5 4596 2097
mp 1715 4552 4597
intro 4598
mp 4545 4551 4599
intro 4600
mp 4548 4549 4601
intro 4602
mp 4373 2097 4603
intro 4604
mp 4385 4538 4605
intro 4606
dne 4607
mp 4373 2097 4608
intro 4609
= 7 469
imp 4611 89
all 4612
imp 4613 89
imp 4614 3649
imp 4615 89
imp 4616 89
all 4617
= 7 613
imp 4619 89
all 4620
imp 4621 89
imp 4622 1903
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 484 4627
imp 3999 4628
= 7 620
imp 4630 89
all 4631
imp 4632 89
imp 4633 1903
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 484 4638
imp 4036 4639
all 4640
spec 4641 1 2097
spec 4629 5 4642
mp 3337 4643 2097
mp 201 4644 2097
= 7 874
imp 4646 89
all 4647
imp 4648 89
imp 3566 89
imp 4649 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
spec 4653 1 2097
= 3903 664
imp 4657 89
all 4658
imp 4659 89
+ 613 1
= 4661 5
imp 4662 89
all 4663
imp 4664 89
imp 4665 201
imp 784 4666
spec 4344 142 4345
spec 4667 662 4668
mp 4614 4669 2097
spec 117 142 2097
mp 4660 4670 4671
mp 4368 2097 4672
mp 2444 4673 3706
intro 4674
mp 4370 4656 4675
intro 4676
intro 4677
mp 2441 4678 3521
intro 4679
mp 958 4680 3526
intro 4681
mp 4615 2097 3717
intro 4683
dne 4684
mp 2444 4682 4685
intro 4686
mp 4614 2097 2097
intro 4688
intro 4689
mp 4615 2097 4690
intro 4691
dne 4692
mp 4614 4687 4693
intro 4694
mp 4616 4695 2097
mp 4655 2097 4696
intro 4697
gen 4698
mp 4618 4645 4699
intro 4700
dne 4701
mp 4373 2097 4702
intro 4703
mp 1028 4610 4704
intro 4705
dne 4706
mp 4373 2097 4707
intro 4708
gen 4709
mp 4363 4364 4710
intro 4711
dne 4712
intro 4713
intro 4714
gen 4715
gen 4716
intro 4717
gen 4718
mp 4296 4361 4719
mp 1913 4281 4720
intro 4721
= 4147 1523
= 8 128
= 5 127
imp 4724 4725
spec 39 17 4170
spec 4726 51 4727
= 6 1
subst 2985 1523 2181 2230 3001
subst 2984 2181 1523 4730 3003
= 1 403
= 183 208
imp 284 4733
= 183 1
imp 304 4735
imp 4736 89
imp 4734 4737
= 766 3350
imp 4739 89
all 4740
imp 4741 89
+ 3355 127
= 17 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 4750 89
imp 3348 4751
imp 4752 89
imp 4753 89
imp 246 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4384 1645
imp 4385 952
imp 4764 89
imp 4763 4765
imp 4766 89
imp 4762 4767
imp 1715 4768
all 4769
spec 1654 5 2097
spec 4770 1 4771
spec 1652 183 4772
mp 873 4773 2097
mp 1950 2097 2097
intro 4775
intro 4776
mp 1960 2097 4777
intro 4778
dne 4779
mp 1950 4774 4780
mp 4734 2097 2097
intro 4782
intro 4783
mp 4738 4781 4784
intro 4785
dne 4786
mp 4736 2097 2097
intro 4788
intro 4789
mp 4738 4781 4790
intro 4791
dne 4792
mp 304 4793 2097
refl 183
law 4795
subst 4732 183 1 4794 4796
imp 4386 89
all 4798
spec 442 5 2097
= 0 5
imp 4801 89
= 2 17
imp 4803 89
all 4804
imp 4805 89
imp 4152 349
imp 112 4807
spec 225 0 2097
spec 4808 5 4809
spec 112 5 2097
mp 4806 4810 4811
= 183 0
= 0 183
= 231 403
imp 4815 89
all 4816
imp 4817 89
spec 4153 183 4154
spec 340 17 2097
mp 4818 4819 4820
subst 4732 183 0 2097 4796
mp 4814 4821 4822
intro 4823
= 1772 1816
imp 4825 89
all 4826
imp 4827 89
+ 1821 664
= 17 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 4836 89
imp 1814 4837
imp 4838 89
imp 4839 89
imp 246 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
= 3263 1816
imp 4849 89
all 4850
imp 4851 89
+ 1821 874
= 17 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4852 4858
imp 4859 89
imp 4860 89
imp 1814 4861
imp 4862 89
imp 4863 89
imp 246 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 3137 2984
imp 4872 4873
= 663 1816
imp 4875 89
all 4876
imp 4877 89
+ 1821 142
= 17 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4878 4884
imp 4885 89
imp 4886 89
imp 1814 4887
imp 4888 89
imp 4889 89
imp 246 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 3137 119
imp 4898 4899
all 4900
spec 1607 51 2097
spec 4901 183 4902
spec 4874 0 4903
refl 6
law 4905
subst 4733 5 0 2097 4906
subst 3808 6 51 4907 4780
mp 4848 4904 4908
mp 1841 4909 2097
mp 4813 4824 4910
intro 4911
refl 0
law 4913
subst 206 0 5 2097 4914
mp 983 4912 4915
intro 4916
mp 4802 4812 4917
mp 345 4800 4918
= 663 1857
imp 4920 89
all 4921
imp 4922 89
+ 1862 142
= 17 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4923 4929
imp 4930 89
imp 4931 89
imp 1854 4932
imp 4933 89
imp 4934 89
imp 246 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 1902 3558
all 4944
imp 4945 89
imp 3429 4946
mp 4945 2097 2097
intro 4948
intro 4949
mp 4947 2097 4950
intro 4951
dne 4952
spec 4944 1 4953
refl 17
law 4955
subst 1571 17 208 2097 4956
spec 107 208 2097
subst 201 208 17 4957 4958
mp 524 4954 4959
spec 1955 5 4960
subst 2441 17 208 2097 2097
mp 4943 4961 4962
mp 3034 2097 4963
intro 4964
gen 4965
mp 4799 4919 4966
intro 4967
dne 4968
subst 468 1 183 4797 4969
mp 3232 3233 4970
intro 4971
dne 4972
mp 284 2097 4973
intro 4974
mp 304 4975 3592
intro 4976
dne 4977
mp 284 4787 4978
subst 4732 183 208 4979 4796
subst 4729 183 1523 4731 4980
spec 15 1 2097
spec 14 51 4982
= 1 4173
s 2612
+ 5 0
s 4986
= 4987 208
add0 1
law 4989
refl 4985
law 4991
subst 4988 2612 1 4990 4992
addS 1 0
law 4994
subst 4174 4985 208 4993 4995
refl 4147
law 4997
subst 4984 4147 208 4996 4998
subst 4729 4147 231 4983 4999
refl 208
law 5001
subst 1645 208 231 5000 5002
subst 4174 231 208 5003 4983
subst 4174 208 1523 4981 5004
mp 4723 4728 5005
subst 1566 1 17 5006 2097
mp 3218 3591 5007
intro 5008
intro 5009
mp 284 5010 4978
mp 3221 2097 5011
intro 5012
gen 5013
mp 945 3812 5014
intro 5015
dne 5016
intro 5017
mp 1892 2097 5018
spec 941 5 3385
mp 1685 5020 2097
mp 958 5021 2097
mp 1882 2097 5022
imp 4576 123
imp 3375 5024
all 5025
spec 3471 17 3472
mp 841 5027 2097
spec 5026 1 5028
spec 3339 127 5029
mp 909 5030 2097
mp 3938 5031 2097
intro 5032
gen 5033
intro 5034
gen 5035
mp 1886 5023 5036
intro 5037
intro 5038
mp 1685 5039 2407
intro 5040
mp 958 5041 2415
intro 5042
mp 1891 5043 2097
intro 5044
mp 1893 5019 5045
intro 5046
gen 5047
gen 5048
mp 1898 4722 5049
intro 5050
mp 1841 5051 3182
intro 5052
mp 336 2097 2097
mp 1841 2097 3182
mp 1807 5055 2097
intro 5056
mp 1844 5054 5057
intro 5058
mp 1847 5053 5059
intro 5060
imp 736 1531
imp 5062 89
imp 5063 89
all 5064
imp 3907 1531
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 4219 5070
spec 1538 17 2097
spec 5071 1 5072
mp 1294 5073 2097
+ 127 1766
= 7 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 3809
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
+ 142 1766
= 7 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 3838
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
= 2355 3974
imp 5095 89
all 5096
imp 5097 89
+ 3979 613
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 89
imp 3972 5107
imp 5108 89
imp 5109 89
imp 246 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
= 3939 4011
imp 5119 89
all 5120
imp 5121 89
+ 4016 620
= 17 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5122 5128
imp 5129 89
imp 5130 89
imp 4009 5131
imp 5132 89
imp 5133 89
imp 246 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 3964
v n11
= 184 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 321
all 5149
all 5150
* 3432 5
s 5152
= 663 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 142
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 89
imp 5151 5167
imp 5168 89
imp 5169 89
imp 246 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 3338
all 5179
= 3903 17
imp 5181 89
all 5182
imp 5183 89
v n12
= 184 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 321
all 5190
all 5191
* 4462 5
s 5193
= 663 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 142
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
imp 5207 89
imp 5192 5208
imp 5209 89
imp 5210 89
imp 246 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 1759
all 5220
all 5221
imp 4665 5222
spec 1764 142 2097
spec 5223 5 5224
mp 5184 5225 2097
spec 5180 127 5226
spec 5143 1 5227
mp 5118 5228 2097
mp 873 5229 2097
mp 736 3914 5230
mp 3852 3902 5231
+ 469 1766
= 7 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 4076
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
spec 5240 1 2097
s 2126
s 2142
= 5245 1
+ 51 2931
= 1 5085
= 5085 1
+ 51 2185
+ 127 5250
+ 142 5250
= 5252 1
+ 51 2222
+ 142 2185
+ 51 5255
= 5256 231
= 5255 1
+ 142 51
+ 51 5259
= 5260 231
+ 1 142
= 143 5262
spec 15 127 2097
spec 5263 51 5264
refl 2226
law 5266
subst 5261 2225 2930 5265 5267
+ 142 231
+ 51 143
= 5269 5270
+ 469 8
+ 5 3903
= 5272 5273
all 5274
spec 34 127 2097
spec 5275 51 5276
spec 5271 51 5277
subst 5258 2226 2931 5268 5278
refl 5254
law 5280
subst 5257 2222 2931 5279 5281
spec 5271 2185 5277
subst 5253 5254 5247 5282 5283
= 5085 143
= 1766 1
+ 2185 51
spec 2189 51 2196
s 2185
= 1 5287
= 5287 1
s 2609
= 5292 208
refl 5292
law 5294
subst 5293 2609 2185 2611 5295
addS 2185 0
law 5297
subst 5291 5292 5289 5296 5298
refl 5287
law 5300
subst 5290 5287 5289 5299 5301
= 1766 208
refl 1766
law 5304
subst 5303 266 2185 2215 5305
subst 5286 5289 5287 5302 5306
subst 5286 5287 5250 5288 5307
refl 5075
law 5309
subst 5285 1766 5250 5308 5310
subst 5249 5251 5247 5284 5311
subst 5248 5075 5247 5312 5310
+ 51 142
+ 51 5314
+ 5315 51
= 5316 1
+ 5314 51
+ 51 5318
= 5319 231
= 5318 1
+ 5314 1
= 5322 5270
spec 2194 127 2195
spec 5323 51 5324
subst 5321 2226 2931 5268 5325
refl 2937
law 5327
subst 5320 2936 2931 5326 5328
+ 5315 1
+ 51 5322
= 5330 5331
spec 2194 2930 2195
spec 5332 51 5333
subst 5317 2937 5247 5329 5334
s 2931
= 1 5316
+ 5315 0
s 5338
= 5339 208
add0 2931
law 5341
refl 2959
law 5343
subst 5340 2958 2931 5342 5344
addS 2931 0
law 5346
subst 5317 2959 5336 5345 5347
refl 2932
law 5349
subst 5337 2932 5336 5348 5350
= 5245 208
= 2142 1
= 2142 143
refl 2126
law 5355
subst 5354 266 2185 2215 5356
subst 5353 2222 2931 5279 5357
refl 5244
law 5359
subst 5352 2126 2931 5358 5360
subst 5246 5336 2932 5351 5361
subst 5246 2932 5247 5335 5362
subst 5246 5247 5075 5313 5363
+ 5245 1
= 5365 5245
imp 5366 89
all 5367
imp 5368 89
= 7 5245
imp 5370 89
all 5371
imp 5372 89
s 2159
= 184 5374
imp 5375 89
all 5376
imp 5377 89
+ 5374 1
= 5379 5
imp 5380 89
all 5381
imp 5382 89
imp 5383 201
imp 5378 5384
spec 4344 5244 4345
spec 5385 5244 5386
= 8 2142
imp 5388 89
all 5389
imp 5390 89
spec 189 2126 3081
= 766 2142
imp 5393 89
all 5394
imp 5395 89
= 25 662
imp 5397 89
all 5398
imp 5399 89
imp 3245 123
imp 5400 5401
spec 139 183 3037
spec 5402 2126 5403
mp 3844 5404 2097
s 2225
s 5259
= 5407 1
= 1 2142
subst 5409 2126 2931 5358 5356
s 2930
= 1 5318
+ 2930 0
s 5413
+ 5314 0
s 5415
= 5416 208
add0 2930
law 5418
refl 5414
law 5420
subst 5417 5413 2930 5419 5421
addS 2930 0
law 5423
subst 5321 5414 5411 5422 5424
refl 2936
law 5426
subst 5412 2936 5411 5425 5427
= 5407 208
refl 5406
law 5430
subst 5429 2225 2930 5265 5431
subst 5408 5411 2936 5428 5432
subst 5408 2936 2931 5326 5433
subst 5408 2931 2126 5410 5434
= 128 5259
imp 5436 89
all 5437
imp 5438 89
imp 736 3852
spec 190 17 2097
spec 5440 2225 5441
mp 5439 5442 2097
subst 3245 5406 2126 5435 5443
mp 5396 5405 5444
mp 5391 5392 5445
mp 5373 5387 5446
spec 107 5244 2097
mp 5369 5447 5448
subst 201 5244 5075 5364 5449
mp 5089 2097 5450
mp 3837 5451 2097
intro 5452
mp 5091 5243 5453
intro 5454
intro 5455
mp 3837 5456 4085
intro 5457
mp 3844 2097 2097
intro 5459
intro 5460
mp 3845 2097 5461
intro 5462
dne 5463
mp 3844 5458 5464
intro 5465
mp 3846 5466 2097
mp 5242 2097 5467
intro 5468
gen 5469
mp 3848 5232 5470
intro 5471
dne 5472
mp 5094 2097 5473
intro 5474
gen 5475
mp 945 3812 5476
intro 5477
dne 5478
intro 5479
mp 1527 2097 2097
intro 5481
intro 5482
mp 1529 2097 5483
intro 5484
dne 5485
mp 1527 5480 5486
intro 5487
mp 1529 2097 2412
intro 5489
dne 5490
mp 958 5488 5491
intro 5492
mp 1530 2097 2097
intro 5494
intro 5495
mp 5062 2097 5496
intro 5497
dne 5498
mp 1530 5493 5499
intro 5500
mp 736 2097 2097
intro 5502
intro 5503
mp 5062 2097 5504
intro 5505
dne 5506
mp 736 5501 5507
intro 5508
mp 5063 5509 2097
mp 5084 2097 5510
intro 5511
gen 5512
mp 5065 5074 5513
intro 5514
dne 5515
intro 5516
intro 5517
gen 5518
gen 5519
gen 5520
mp 1807 5061 5521
intro 5522
+ 824 469
= 184 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 321
all 5529
all 5530
+ 620 127
s 5532
* 5533 5
s 5534
= 663 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 142
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
imp 5548 89
imp 5531 5549
imp 5550 89
imp 5551 89
imp 246 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
= 2324 3974
imp 5561 89
all 5562
imp 5563 89
+ 3979 469
= 17 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5564 5570
imp 5571 89
imp 5572 89
imp 3972 5573
imp 5574 89
imp 5575 89
imp 246 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
= 2355 4011
imp 5585 89
all 5586
imp 5587 89
+ 4016 613
= 17 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 89
imp 4009 5597
imp 5598 89
imp 5599 89
imp 246 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
+ 4002 613
= 184 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 321
all 5614
all 5615
+ 791 142
s 5617
* 5618 5
s 5619
= 766 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 127
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
imp 5633 89
imp 5616 5634
imp 5635 89
imp 5636 89
imp 246 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 736
imp 5608 5646
+ 5144 620
= 184 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 321
all 5653
all 5654
s 5524
* 5656 5
s 5657
= 766 5658
imp 5659 89
all 5660
imp 5661 89
* 1 5658
+ 5663 127
= 17 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5662 5669
imp 5670 89
imp 5671 89
imp 5655 5672
imp 5673 89
imp 5674 89
imp 246 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 123
imp 5178 5684
all 5685
+ 5185 620
= 184 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 321
all 5692
all 5693
+ 4002 469
s 5695
* 5696 5
s 5697
= 766 5698
imp 5699 89
all 5700
imp 5701 89
* 1 5698
+ 5703 127
= 17 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5702 5709
imp 5710 89
imp 5711 89
imp 5694 5712
imp 5713 89
imp 5714 89
imp 246 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 123
imp 5219 5724
all 5725
all 5726
spec 1757 142 2097
spec 5727 1 5728
spec 5686 17 5729
spec 5647 5 5730
mp 5584 5731 2097
= 1 576
refl 143
law 5734
subst 5733 143 127 2097 5735
subst 2441 127 143 5736 2097
mp 5560 5732 5737
mp 132 2097 5738
intro 5739
gen 5740
mp 146 2097 5741
intro 5742
dne 5743
intro 5744
intro 5745
gen 5746
gen 5747
intro 5748
gen 5749
gen 5750
mp 1765 5523 5751
intro 5752
+ 791 1609
= 184 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 321
all 5759
all 5760
+ 613 664
s 5762
* 5763 5
s 5764
= 766 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 127
= 17 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
imp 5778 89
imp 5761 5779
imp 5780 89
imp 5781 89
imp 246 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 123
imp 1715 5791
all 5792
all 5793
imp 1756 5794
all 5795
+ 620 0
= 184 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 321
all 5802
all 5803
+ 469 0
s 5805
* 5806 5
s 5807
= 766 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 127
= 17 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
imp 5821 89
imp 5804 5822
imp 5823 89
imp 5824 89
imp 246 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 123
imp 1603 5834
all 5835
all 5836
ind 1756
imp 3222 136
spec 125 5 2097
spec 5839 1 5840
= 2324 1484
imp 5842 89
all 5843
imp 5844 89
+ 1489 469
= 17 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5845 5851
imp 5852 89
imp 5853 89
imp 1704 5854
imp 5855 89
imp 5856 89
imp 246 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 3337 3222
imp 5865 5866
imp 4576 119
imp 3999 5868
all 5869
spec 1607 17 2097
spec 5870 5 5871
spec 5867 1 5872
mp 1603 5873 2097
subst 1685 2987 17 2993 2097
mp 1566 5874 5875
mp 119 5841 5876
intro 5877
intro 5878
gen 5879
gen 5880
mp 5837 5838 5881
+ 824 791
= 184 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 321
all 5888
all 5889
+ 620 613
s 5891
* 5892 5
s 5893
= 766 5894
imp 5895 89
all 5896
imp 5897 89
* 1 5894
+ 5899 127
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5898 5905
imp 5906 89
imp 5907 89
imp 5890 5908
imp 5909 89
imp 5910 89
imp 246 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
+ 127 17
spec 946 5922 2097
= 143 17
imp 5924 89
all 5925
imp 5926 89
imp 123 736
imp 5927 5928
imp 123 3907
imp 5184 5930
all 5931
spec 140 17 2097
spec 5932 1 5933
spec 5929 5 5934
+ 4002 824
= 184 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 321
all 5941
all 5942
s 1716
* 5944 5
s 5945
= 766 5946
imp 5947 89
all 5948
imp 5949 89
* 1 5946
+ 5951 127
= 17 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
imp 5959 89
imp 5943 5960
imp 5961 89
imp 5962 89
imp 246 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 736
imp 5608 5972
+ 5144 4002
= 184 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 321
all 5979
all 5980
s 5883
* 5982 5
s 5983
= 766 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 127
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
imp 5997 89
imp 5981 5998
imp 5999 89
imp 6000 89
imp 246 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 123
imp 5178 6010
all 6011
spec 6012 17 2097
spec 5973 1 6013
mp 5584 6014 2097
mp 5919 6015 2097
mp 136 5935 6016
= 184 5982
imp 6018 89
all 6019
imp 6020 89
imp 6021 321
all 6022
all 6023
s 5892
* 6025 5
s 6026
= 663 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 142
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
imp 246 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
= 663 5946
imp 6053 89
all 6054
imp 6055 89
+ 5951 142
= 17 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6056 6062
imp 6063 89
imp 6064 89
imp 5943 6065
imp 6066 89
imp 6067 89
imp 246 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
s 5936
= 184 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 321
all 6082
all 6083
s 5944
* 6085 5
s 6086
= 766 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 127
= 17 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
imp 6100 89
imp 6084 6101
imp 6102 89
imp 6103 89
imp 246 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 123
imp 6076 6113
= 663 5984
imp 6115 89
all 6116
imp 6117 89
+ 5989 142
= 17 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6118 6124
imp 6125 89
imp 6126 89
imp 5981 6127
imp 6128 89
imp 6129 89
imp 246 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
s 5974
= 184 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 321
all 6144
all 6145
s 5982
* 6147 5
s 6148
= 766 6149
imp 6150 89
all 6151
imp 6152 89
* 1 6149
+ 6154 127
= 17 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6153 6160
imp 6161 89
imp 6162 89
imp 6146 6163
imp 6164 89
imp 6165 89
imp 246 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 123
imp 6138 6175
all 6176
+ 142 127
spec 1700 6178 2097
spec 6177 1 6179
spec 6114 5 6180
mp 5919 6181 2097
+ 142 403
s 6178
+ 469 662
= 6185 1
+ 127 142
+ 51 6187
+ 469 142
s 6189
= 1 6190
= 6190 1
+ 6187 51
+ 142 469
+ 6194 51
= 6195 1
+ 127 5314
spec 5271 142 5277
+ 127 5259
+ 469 51
+ 142 6200
= 6201 143
+ 1 469
= 3903 6203
spec 15 142 2097
spec 6204 51 6205
refl 6199
law 6207
subst 6202 5259 5314 6206 6208
+ 6194 1
+ 142 3903
= 6210 6211
+ 576 1
= 6213 5272
all 6214
spec 23 127 2097
spec 6215 142 6216
spec 6212 51 6217
subst 6196 6199 6197 6209 6218
subst 6196 6197 6188 6198 6219
s 6187
= 1 6195
+ 6187 0
s 6223
+ 6194 0
s 6225
= 6226 208
add0 6187
law 6228
refl 6224
law 6230
subst 6227 6223 6187 6229 6231
addS 6187 0
law 6233
subst 6196 6224 6221 6232 6234
refl 6193
law 6236
subst 6222 6193 6221 6235 6237
= 6190 208
spec 6204 127 6205
refl 6184
law 6241
subst 6239 6178 6187 6240 6242
subst 6192 6221 6193 6238 6243
subst 6192 6193 6188 6220 6244
subst 6191 6184 6188 6245 6242
+ 142 2930
+ 469 5314
= 6248 1
+ 51 6178
+ 51 6189
= 6251 231
refl 6250
law 6253
subst 6252 6178 6187 6240 6254
+ 469 231
+ 51 3903
= 6256 6257
+ 613 8
+ 5 4661
= 6259 6260
all 6261
spec 34 142 2097
spec 6262 51 6263
spec 6258 127 6264
subst 6249 6250 6188 6255 6265
= 6185 3903
= 662 1
= 1 5259
= 5259 1
+ 142 0
s 6271
= 6272 208
add0 127
law 6274
refl 2990
law 6276
subst 6273 2989 127 6275 6277
addS 127 0
law 6279
subst 6270 2990 403 6278 6280
refl 2225
law 6282
subst 6269 2225 403 6281 6283
subst 6268 2225 2930 5265 6284
refl 6183
law 6286
subst 6267 403 2930 6285 6287
subst 6186 6247 6188 6266 6288
subst 6186 6188 6184 6246 6289
subst 2441 6183 6184 6290 2097
mp 6052 6182 6291
mp 219 6017 6292
mp 132 2097 6293
intro 6294
gen 6295
mp 5921 5923 6296
intro 6297
dne 6298
intro 6299
intro 6300
gen 6301
gen 6302
intro 6303
gen 6304
mp 5796 5882 6305
gen 6306
mp 1758 5753 6307
intro 6308
= 1 183
imp 4384 6310
imp 4385 278
imp 6312 89
imp 6311 6313
imp 6314 89
imp 4762 6315
imp 5865 6316
all 4461
spec 1654 17 2097
spec 6318 5 6319
spec 6317 1 6320
mp 1603 6321 2097
mp 1644 6322 2097
mp 1647 2097 2097
intro 6324
intro 6325
mp 1649 6323 6326
intro 6327
dne 6328
mp 1579 6329 2097
subst 952 1 5 6330 4162
mp 119 5841 6331
mp 123 2097 6332
intro 6333
= 25 183
imp 6335 89
all 6336
imp 6337 89
imp 3401 136
imp 3030 6339
all 5929
spec 140 5 2097
spec 6341 6 6342
spec 6340 1 6343
spec 117 5 2097
mp 6338 6344 6345
imp 4735 3401
spec 125 6 2097
spec 6347 1 6348
mp 1646 2097 2097
intro 6350
intro 6351
mp 1649 6323 6352
intro 6353
dne 6354
mp 1577 6355 2097
subst 952 1 6 6356 4162
mp 4729 6349 6357
mp 201 6346 6358
mp 123 2097 6359
intro 6360
mp 1579 6334 6361
intro 6362
dne 6363
intro 6364
intro 6365
gen 6366
gen 6367
gen 6368
mp 1701 6309 6369
intro 6370
imp 219 3881
imp 3313 6372
all 6373
all 6374
imp 1695 6375
all 6376
imp 1339 1686
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 219 6382
imp 4320 6383
all 6384
all 6385
ind 1695
= 2 0
imp 6388 89
all 6389
imp 6390 89
imp 1550 89
imp 6391 6392
imp 6393 89
spec 6380 0 2097
spec 107 0 2097
mp 6391 2097 6396
spec 229 1 2097
spec 228 0 6398
subst 123 5 0 4349 2097
mp 1339 6399 6400
mp 112 6401 4352
subst 952 1 0 6402 4162
subst 1550 0 1 6403 2097
mp 1550 6397 6404
intro 6405
mp 6394 6395 6406
intro 6407
intro 6408
intro 6409
gen 6410
gen 6411
mp 6386 6387 6412
imp 3887 2442
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
subst 136 17 1 4532 2097
mp 123 2097 6419
intro 6420
dne 6421
mp 6418 2097 6422
intro 6423
imp 3375 89
imp 4542 6425
imp 6426 89
spec 6416 403 2097
= 127 1
= 25 6
imp 6430 89
all 6431
imp 6432 89
spec 3224 208 3225
subst 136 17 208 4590 2097
mp 6433 6434 6435
imp 392 524
spec 660 5 2097
spec 6437 1 6438
mp 215 6439 2097
mp 484 6436 6440
subst 278 5 208 6441 3025
subst 6429 208 5 6442 4590
subst 4438 17 5 6443 2097
mp 3375 4551 6444
intro 6445
mp 6427 6428 6446
intro 6447
mp 6418 2097 6448
intro 6449
mp 4385 6424 6450
intro 6451
dne 6452
mp 6418 2097 6453
intro 6454
imp 1954 2442
imp 6456 89
imp 6457 89
all 6458
imp 3556 1686
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 219 6464
imp 3999 6465
= 8 620
imp 6467 89
all 6468
imp 6469 89
imp 6470 1686
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 219 6475
imp 4036 6476
all 6477
spec 6478 1 2097
spec 6466 5 6479
mp 3337 6480 2097
mp 123 6481 2097
= 8 874
imp 6483 89
all 6484
imp 6485 89
imp 6486 3564
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
spec 6489 1 2097
= 25 613
imp 6493 89
all 6494
imp 6495 89
imp 4665 123
imp 6496 6497
spec 139 142 3037
spec 6498 662 6499
mp 1954 6500 2097
mp 4660 6501 4671
mp 3887 2097 6502
mp 2441 6503 2097
intro 6504
mp 6415 6492 6505
intro 6506
intro 6507
mp 6456 2097 3518
intro 6509
dne 6510
mp 2441 6508 6511
intro 6512
mp 1954 2097 2097
intro 6514
intro 6515
mp 6456 2097 6516
intro 6517
dne 6518
mp 1954 6513 6519
intro 6520
mp 6457 6521 2097
mp 6491 2097 6522
intro 6523
gen 6524
mp 6459 6482 6525
intro 6526
dne 6527
mp 6418 2097 6528
intro 6529
mp 215 6455 6530
intro 6531
dne 6532
mp 6418 2097 6533
intro 6534
gen 6535
mp 4363 4364 6536
intro 6537
dne 6538
intro 6539
intro 6540
gen 6541
gen 6542
intro 6543
gen 6544
mp 6377 6413 6545
mp 1696 6371 6546
intro 6547
imp 4762 119
imp 3375 6549
imp 4438 119
imp 3467 6551
all 6552
spec 1607 183 2097
spec 6553 1 6554
spec 6550 6 6555
mp 1644 6556 2097
= 915 3350
imp 6558 89
all 6559
imp 6560 89
+ 3355 403
= 17 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6561 6567
imp 6568 89
imp 6569 89
imp 3348 6570
imp 6571 89
imp 6572 89
imp 246 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 4384 6581
imp 3337 6582
spec 942 17 2097
spec 6583 5 6584
mp 1603 6585 2097
mp 1577 6586 2097
mp 3876 6557 6587
intro 6588
mp 1646 2097 6589
spec 6550 5 6555
mp 1644 6591 2097
imp 4385 4762
imp 3337 6593
spec 912 17 2097
spec 6594 5 6595
mp 1603 6596 2097
mp 1579 6597 2097
mp 3313 6592 6598
intro 6599
mp 1647 6590 6600
intro 6601
intro 6602
intro 6603
gen 6604
gen 6605
gen 6606
mp 1655 6548 6607
intro 6608
imp 1644 119
imp 3313 6610
all 6611
all 6612
imp 1607 6613
all 6614
imp 1550 119
imp 4320 6616
all 6617
all 6618
ind 1607
spec 1551 1 2097
mp 1550 6621 2097
subst 952 1 0 6622 4162
subst 3222 0 1 6623 4349
intro 6624
intro 6625
gen 6626
gen 6627
mp 6619 6620 6628
imp 4390 89
imp 6630 89
imp 3337 6631
imp 6632 89
imp 6633 89
all 6634
imp 4453 209
imp 4455 119
imp 6637 89
imp 6636 6638
imp 6639 89
imp 6640 89
imp 4576 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 4762 6646
spec 1591 17 2097
spec 6647 5 6648
mp 3313 6649 2097
imp 4453 4386
imp 4455 3222
imp 6652 89
imp 6651 6653
imp 6654 89
imp 6655 89
imp 4576 6656
imp 6657 89
imp 6658 89
all 6659
= 766 4011
imp 6661 89
all 6662
imp 6663 89
+ 4016 127
= 17 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6664 6670
imp 6671 89
imp 6672 89
imp 4009 6673
imp 6674 89
imp 6675 89
imp 246 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 4511 209
imp 4513 119
imp 6686 89
imp 6685 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 4438 6695
spec 1591 127 2097
spec 6696 5 6697
mp 3375 6698 2097
= 127 17
= 142 1
mp 6652 2097 2097
intro 6702
intro 6703
mp 6654 2097 6704
intro 6705
dne 6706
mp 4455 6707 2097
subst 1571 17 1 6708 4956
= 2324 4011
imp 6710 89
all 6711
imp 6712 89
+ 4016 469
= 17 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6713 6719
imp 6720 89
imp 6721 89
imp 4009 6722
imp 6723 89
imp 6724 89
imp 246 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6684 3222
imp 6733 6734
= 766 5153
imp 6736 89
all 6737
imp 6738 89
+ 5158 127
= 17 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6739 6745
imp 6746 89
imp 6747 89
imp 5151 6748
imp 6749 89
imp 6750 89
imp 246 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 119
imp 5178 6760
all 6761
spec 6762 5 2097
spec 6735 1 6763
mp 3999 6764 2097
mp 4576 6765 2097
subst 3222 1 17 6709 6766
= 127 6
imp 4453 6768
= 127 5
imp 4455 6770
imp 6771 89
imp 6769 6772
mp 6771 2097 2097
intro 6774
intro 6775
mp 6773 2097 6776
intro 6777
dne 6778
mp 4455 6779 2097
subst 6701 5 17 6767 6780
mp 6700 2097 6781
intro 6782
mp 6651 2097 2097
intro 6784
intro 6785
mp 6654 2097 6786
intro 6787
dne 6788
mp 4453 6789 2097
subst 1571 17 208 6790 4956
subst 4733 5 1 6766 4906
subst 4735 208 17 6791 6792
mp 6769 2097 2097
intro 6794
intro 6795
mp 6773 2097 6796
intro 6797
dne 6798
mp 4453 6799 2097
subst 6701 6 17 6793 6800
mp 6700 2097 6801
intro 6802
mp 4455 6783 6803
intro 6804
dne 6805
intro 6806
mp 6655 2097 2097
intro 6808
intro 6809
mp 6657 2097 6810
intro 6811
dne 6812
mp 6655 6807 6813
intro 6814
mp 4576 2097 2097
intro 6816
intro 6817
mp 6657 2097 6818
intro 6819
dne 6820
mp 4576 6815 6821
intro 6822
mp 6658 6823 2097
mp 6700 2097 6824
intro 6825
gen 6826
mp 6660 6699 6827
intro 6828
dne 6829
intro 6830
mp 6630 2097 2097
intro 6832
intro 6833
mp 6632 2097 6834
intro 6835
dne 6836
mp 6630 6831 6837
intro 6838
mp 3337 2097 2097
intro 6840
intro 6841
mp 6632 2097 6842
intro 6843
dne 6844
mp 3337 6839 6845
intro 6846
mp 6633 6847 2097
mp 37 2097 6848
intro 6849
gen 6850
mp 6635 6650 6851
intro 6852
dne 6853
intro 6854
intro 6855
gen 6856
gen 6857
intro 6858
gen 6859
mp 6615 6629 6860
mp 1608 6609 6861
intro 6862
imp 6635 89
= 127 208
imp 4453 6865
imp 4455 6429
imp 6867 89
imp 6866 6868
imp 6869 89
imp 6870 89
imp 4576 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
* 664 17
s 6877
= 7 6878
imp 6879 89
all 6880
imp 6881 89
* 1 6878
+ 6883 5
= 127 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6882 6889
imp 6890 89
imp 6891 89
all 6892
= 469 258
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 256 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
all 6903
spec 440 5 2097
spec 6904 1 6905
spec 438 127 6906
= 142 208
imp 4511 6908
imp 4513 6701
imp 6910 89
imp 6909 6911
imp 6912 89
imp 6913 89
imp 6684 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
spec 6917 1 2097
= 142 239
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 237 6925
imp 6926 89
= 613 258
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 256 6932
imp 6933 89
= 613 295
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 293 6939
imp 6940 89
imp 284 6941
= 613 309
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 308 6947
imp 6948 89
imp 304 6949
imp 6950 89
imp 6942 6951
imp 6952 89
imp 6934 6953
imp 1479 6954
all 6955
all 6956
= 184 1484
imp 6958 89
all 6959
imp 6960 89
+ 1489 17
= 142 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6961 6967
imp 6968 89
imp 6969 89
imp 6957 6970
imp 6971 89
imp 6972 89
imp 6927 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
spec 4574 17 2097
* 51 17
s 6980
= 231 6981
imp 6982 89
all 6983
imp 6984 89
* 1 6981
+ 6986 0
= 127 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
* 287 142
s 6995
= 286 6996
imp 6997 89
all 6998
imp 6999 89
* 1 6996
+ 7001 6
= 469 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7000 7007
imp 7008 89
imp 284 7009
= 7 6996
imp 7011 89
all 7012
imp 7013 89
+ 7001 5
= 469 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7014 7020
imp 7021 89
imp 304 7022
imp 7023 89
imp 7010 7024
imp 7025 89
imp 848 7026
imp 1264 7027
all 7028
all 7029
imp 7030 6892
imp 7031 89
imp 7032 89
imp 6994 7033
imp 7034 89
spec 6976 5 2097
mp 6994 2097 2097
= 766 3341
imp 7038 89
all 7039
imp 7040 89
= 7 489
imp 7042 89
all 7043
imp 7044 89
* 1 489
+ 7046 5
= 613 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
* 914 469
s 7055
= 286 7056
imp 7057 89
all 7058
imp 7059 89
* 1 7056
+ 7061 6
= 613 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7060 7067
imp 7068 89
imp 1577 7069
= 7 7056
imp 7071 89
all 7072
imp 7073 89
+ 7061 5
= 613 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
imp 1579 7082
imp 7083 89
imp 7070 7084
imp 7085 89
imp 7054 7086
imp 7041 7087
* 287 613
s 7089
= 286 7090
imp 7091 89
all 7092
imp 7093 89
* 1 7090
+ 7095 6
= 620 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7094 7101
imp 7102 89
imp 284 7103
= 7 7090
imp 7105 89
all 7106
imp 7107 89
+ 7095 5
= 620 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 304 7116
imp 7117 89
imp 7104 7118
imp 7119 89
imp 629 7120
imp 3436 7121
all 7122
spec 7123 5 2097
spec 7088 1 7124
+ 620 1
= 7126 1609
imp 7127 89
all 7128
imp 7129 89
= 766 791
imp 7131 89
all 7132
imp 7133 89
+ 791 1
= 7135 5
imp 7136 89
all 7137
imp 7138 89
imp 7139 3401
imp 7134 7140
= 663 17
imp 7142 89
all 7143
imp 7144 89
imp 123 3245
imp 7145 7146
all 7147
spec 140 6 2097
spec 7148 613 7149
spec 7141 874 7150
mp 1264 7151 2097
spec 117 613 2097
mp 7130 7152 7153
mp 1613 7125 7154
mp 848 7155 2097
intro 7156
intro 7157
gen 7158
gen 7159
mp 7030 2097 7160
mp 6891 7161 2097
intro 7162
mp 7032 7037 7163
intro 7164
mp 7035 7036 7165
intro 7166
mp 6978 6979 7167
intro 7168
mp 4576 2097 7169
* 1617 17
s 7171
= 286 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 6
= 127 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
= 663 7172
imp 7186 89
all 7187
imp 7188 89
+ 7177 142
= 127 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7189 7195
imp 7196 89
* 3262 127
s 7198
= 2324 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 469
= 142 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
= 7 7199
imp 7213 89
all 7214
imp 7215 89
+ 7204 5
= 142 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7216 7222
imp 7223 89
imp 7224 6701
imp 7212 7225
* 3440 142
s 7227
= 184 7228
imp 7229 89
all 7230
imp 7231 89
* 1 7228
+ 7233 17
= 469 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7232 7239
imp 7240 89
= 7 7228
imp 7242 89
all 7243
imp 7244 89
+ 7233 5
= 469 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7245 7251
imp 7252 89
imp 7253 119
imp 7241 7254
all 7255
= 184 489
imp 7257 89
all 7258
imp 7259 89
+ 7046 17
= 613 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7260 7266
imp 7267 89
imp 7054 119
imp 7268 7269
all 7270
all 7271
= 620 563
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 561 7277
imp 7278 89
= 620 718
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 717 7284
imp 7285 89
imp 7286 119
imp 7279 7287
all 7288
all 7289
all 7290
spec 731 17 2097
spec 7291 5 7292
spec 7272 662 7293
spec 7256 127 7294
spec 7226 208 7295
mp 7197 7296 2097
imp 4453 7185
= 7 7172
imp 7299 89
all 7300
imp 7301 89
+ 7177 5
= 127 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7302 7308
imp 7309 89
imp 4455 7310
imp 7311 89
imp 7298 7312
= 2324 664
imp 7314 89
all 7315
imp 7316 89
= 2355 874
imp 7318 89
all 7319
imp 7320 89
* 874 127
s 7322
= 7 7323
imp 7324 89
all 7325
imp 7326 89
* 1 7323
+ 7328 5
= 142 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7327 7334
imp 7335 89
= 286 7199
imp 7337 89
all 7338
imp 7339 89
+ 7204 6
= 142 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7340 7346
imp 7347 89
imp 4511 7348
imp 4513 7224
imp 7350 89
imp 7349 7351
imp 7352 89
imp 7336 7353
imp 7321 7354
imp 1613 7027
all 7356
spec 7357 142 2097
spec 7355 1 7358
spec 107 662 2097
mp 7317 7359 7360
mp 6891 7361 2097
mp 7298 2097 2097
intro 7363
intro 7364
mp 7313 7362 7365
intro 7366
dne 7367
mp 4453 7368 2097
mp 7185 7297 7369
intro 7370
mp 6866 2097 7371
spec 7226 1 7295
mp 7197 7373 2097
mp 7311 2097 2097
intro 7375
intro 7376
mp 7313 7362 7377
intro 7378
dne 7379
mp 4455 7380 2097
mp 7310 7374 7381
intro 7382
mp 6867 7372 7383
intro 7384
mp 6870 7170 7385
intro 7386
mp 6873 6920 7387
intro 7388
mp 6919 2097 7389
intro 7390
gen 7391
mp 6893 6907 7392
intro 7393
dne 7394
intro 7395
mp 897 2097 2097
intro 7397
intro 7398
mp 899 2097 7399
intro 7400
dne 7401
mp 897 7396 7402
intro 7403
mp 881 2097 2097
intro 7405
intro 7406
mp 899 2097 7407
intro 7408
dne 7409
mp 881 7404 7410
intro 7411
mp 900 2097 2097
intro 7413
intro 7414
mp 902 2097 7415
intro 7416
dne 7417
mp 900 7412 7418
intro 7419
mp 246 2097 2097
intro 7421
intro 7422
mp 902 2097 7423
intro 7424
dne 7425
mp 246 7420 7426
intro 7427
mp 903 7428 2097
mp 6876 2097 7429
intro 7430
gen 7431
mp 905 2097 7432
intro 7433
dne 7434
mp 6864 2097 7435
intro 7436
gen 7437
mp 908 2097 7438
intro 7439
dne 7440
intro 7441
gen 7442
gen 7443
mp 1592 6863 7444
intro 7445
= 17 0
= 663 6981
imp 7448 89
all 7449
imp 7450 89
+ 6986 142
= 127 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7451 7457
imp 7458 89
= 7 6981
imp 7460 89
all 7461
imp 7462 89
+ 6986 5
= 127 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 6429
imp 7459 7472
* 51 127
s 7474
= 184 7475
imp 7476 89
all 7477
imp 7478 89
* 1 7475
+ 7480 17
= 142 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
= 7 7475
imp 7489 89
all 7490
imp 7491 89
+ 7480 5
= 142 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7492 7498
imp 7499 89
imp 7500 119
imp 7488 7501
all 7502
= 613 563
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 561 7508
imp 7509 89
= 613 718
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 717 7515
imp 7516 89
imp 7517 119
imp 7510 7518
all 7519
all 7520
all 7521
spec 731 5 2097
spec 7522 1 7523
spec 729 0 7524
spec 7503 17 7525
spec 7473 0 7526
mp 1232 7527 2097
mp 246 7528 2097
intro 7529
mp 1232 2097 2097
intro 7531
intro 7532
mp 1540 2097 7533
intro 7534
dne 7535
mp 1232 7530 7536
intro 7537
mp 324 2097 2097
intro 7539
intro 7540
mp 1540 2097 7541
intro 7542
dne 7543
mp 324 7538 7544
intro 7545
mp 1541 2097 2097
intro 7547
intro 7548
mp 1543 2097 7549
intro 7550
dne 7551
mp 1541 7546 7552
intro 7553
mp 1543 2097 7423
intro 7555
dne 7556
mp 246 7554 7557
intro 7558
mp 1544 7559 2097
mp 7447 2097 7560
intro 7561
gen 7562
mp 1546 2097 7563
intro 7564
dne 7565
mp 983 2097 7566
intro 7567
gen 7568
mp 1549 2097 7569
intro 7570
dne 7571
intro 7572
gen 7573
mp 1552 7446 7574
intro 7575
= 8 2225
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 958 7581
imp 7582 89
imp 7583 89
imp 736 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
spec 7587 1 2097
= 4173 0
imp 7591 89
spec 991 1 2097
spec 990 4173 7593
mp 4141 7594 2097
= 6 0
nz 5
law 7597
= 1 1523
= 25 42
spec 15 5 2097
spec 7600 51 7601
refl 4173
law 7603
subst 7599 4173 2190 7602 7604
= 1523 1
= 2988 208
add0 5
law 7608
refl 4987
law 7610
subst 7607 4986 5 7609 7611
addS 5 0
law 7613
subst 7606 4987 6 7612 7614
subst 7599 4173 6 7615 7604
subst 4735 4173 2190 7602 7616
subst 4735 2190 4173 7605 7617
subst 4735 4173 0 2097 7618
mp 7596 7598 7619
intro 7620
mp 7592 7595 7621
mp 1527 2410 7622
intro 7623
mp 1530 4247 7624
intro 7625
mp 1533 7590 7626
intro 7627
intro 7628
mp 4141 7629 4258
intro 7630
mp 958 7631 4263
intro 7632
mp 4144 7633 2097
mp 7589 2097 7634
intro 7635
gen 7636
mp 4146 4184 7637
intro 7638
dne 7639
intro 7640
gen 7641
gen 7642
mp 1539 7576 7643
intro 7644
imp 4219 89
all 7646
spec 1395 17 2097
* 142 1
= 7649 17
imp 7650 89
all 7651
imp 7652 89
= 7649 5
imp 7654 89
all 7655
imp 7656 89
* 469 1
= 7658 17
imp 7659 89
all 7660
imp 7661 89
= 7658 5
imp 7663 89
all 7664
imp 7665 89
imp 982 7666
imp 7662 7667
* 613 1
= 7669 17
imp 7670 89
all 7671
imp 7672 89
= 7669 5
imp 7674 89
all 7675
imp 7676 89
imp 982 7677
imp 7673 7678
all 7679
spec 1012 127 2097
spec 7680 1 7681
spec 7668 5 7682
= 231 469
imp 7684 89
all 7685
imp 7686 89
imp 3969 1217
all 7688
all 7689
imp 7690 4565
imp 7691 89
imp 7692 89
imp 1201 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 7666
imp 7687 7702
spec 1399 127 2097
spec 7703 1 7704
mp 464 7705 2097
mp 4219 7706 2097
mp 7657 7683 7707
imp 7690 3988
imp 7709 89
imp 7710 89
imp 1201 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 4220
imp 4006 1217
all 7721
all 7722
imp 7723 4025
imp 7724 89
imp 7725 89
imp 1201 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7701 982
imp 7734 7735
all 7736
imp 5148 1217
all 7738
all 7739
imp 7740 5167
imp 7741 89
imp 7742 89
imp 1201 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 1510
all 7752
all 7753
imp 3907 7754
spec 1515 127 2097
spec 7755 17 7756
mp 147 7757 2097
spec 7737 1 7758
spec 7720 5 7759
mp 4219 7760 2097
mp 1427 7761 2097
mp 388 7708 7762
mp 7653 2097 7763
intro 7764
gen 7765
mp 7647 7648 7766
intro 7767
dne 7768
intro 7769
gen 7770
intro 7771
intro 7772
gen 7773
gen 7774
mp 1522 7645 7775
intro 7776
imp 5528 1217
all 7778
all 7779
imp 7780 5549
imp 7781 89
imp 7782 89
imp 1201 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 5613 1217
all 7792
all 7793
imp 7794 5634
imp 7795 89
imp 7796 89
imp 1201 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 7657
+ 5144 613
= 184 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 1217
all 7812
all 7813
+ 824 142
s 7815
* 7816 5
s 7817
= 766 7818
imp 7819 89
all 7820
imp 7821 89
* 1 7818
+ 7823 127
= 17 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7822 7829
imp 7830 89
imp 7831 89
imp 7814 7832
imp 7833 89
imp 7834 89
imp 1201 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 7666
all 7844
imp 7690 5573
imp 7846 89
imp 7847 89
imp 1201 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7723 6673
imp 7857 89
imp 7858 89
imp 1201 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
+ 5185 613
= 184 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 1217
all 7873
all 7874
+ 4002 142
s 7876
* 7877 5
s 7878
= 766 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 127
= 17 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
imp 7892 89
imp 7875 7893
imp 7894 89
imp 7895 89
imp 1201 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 1008
all 7905
all 7906
imp 7867 7907
spec 1474 142 2097
spec 7908 17 7909
mp 7856 7910 2097
spec 7845 1 7911
spec 7806 5 7912
imp 612 1217
all 7914
all 7915
imp 7916 2430
imp 7917 89
imp 7918 89
imp 1201 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
subst 7927 127 143 5736 2097
mp 7791 7913 7928
mp 362 2097 7929
intro 7930
gen 7931
mp 146 2097 7932
intro 7933
dne 7934
intro 7935
intro 7936
gen 7937
gen 7938
intro 7939
gen 7940
gen 7941
mp 1516 7777 7942
intro 7943
+ 791 874
= 184 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 1217
all 7950
all 7951
+ 613 662
s 7953
* 7954 5
s 7955
= 766 7956
imp 7957 89
all 7958
imp 7959 89
* 1 7956
+ 7961 127
= 17 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7960 7967
imp 7968 89
imp 7969 89
imp 7952 7970
imp 7971 89
imp 7972 89
imp 1201 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 1008
all 7982
imp 1471 7983
all 7984
imp 5801 1217
all 7986
all 7987
imp 7988 5822
imp 7989 89
imp 7990 89
imp 1201 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 982
all 8000
ind 1471
imp 3222 1008
spec 1402 5 2097
spec 8003 1 8004
imp 1482 5854
imp 8006 89
imp 8007 89
imp 1201 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 4219 3222
imp 8016 8017
imp 7701 119
imp 7719 8019
all 8020
spec 1431 17 2097
spec 8021 5 8022
spec 8018 1 8023
mp 1427 8024 2097
imp 7916 1674
imp 8026 89
imp 8027 89
imp 1201 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
subst 8036 2987 17 2993 2097
mp 1294 8025 8037
mp 119 8005 8038
intro 8039
gen 8040
mp 8001 8002 8041
+ 824 620
= 184 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 1217
all 8048
all 8049
+ 620 469
s 8051
* 8052 5
s 8053
= 766 8054
imp 8055 89
all 8056
imp 8057 89
* 1 8054
+ 8059 127
= 17 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8058 8065
imp 8066 89
imp 8067 89
imp 8050 8068
imp 8069 89
imp 8070 89
imp 1201 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
s 148
* 8080 1
= 5 8081
imp 8082 89
imp 8079 8083
imp 8084 89
imp 8085 89
all 8086
s 1433
= 184 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 1217
all 8093
all 8094
s 1442
* 8096 5
s 8097
= 766 8098
imp 8099 89
all 8100
imp 8101 89
* 1 8098
+ 8103 127
= 17 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8102 8109
imp 8110 89
imp 8111 89
imp 8095 8112
imp 8113 89
imp 8114 89
imp 1201 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
s 8043
= 184 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 1217
all 8129
all 8130
s 8052
* 8132 5
s 8133
= 766 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 127
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
imp 8147 89
imp 8131 8148
imp 8149 89
imp 8150 89
imp 1201 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
+ 4002 791
= 184 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 1217
all 8165
all 8166
* 8088 5
s 8168
= 766 8169
imp 8170 89
all 8171
imp 8172 89
* 1 8169
+ 8174 127
= 17 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8173 8180
imp 8181 89
imp 8182 89
imp 8167 8183
imp 8184 89
imp 8185 89
imp 1201 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
+ 469 127
s 8195
* 8196 1
= 5 8197
imp 8198 89
imp 8194 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8159 8204
spec 1304 150 2097
spec 8205 1 8206
+ 127 6
s 150
+ 142 183
= 8210 1
+ 5 127
+ 51 8212
= 1 8080
= 8080 1
+ 8212 51
+ 17 142
+ 8217 51
= 8218 1
+ 5 2930
+ 17 231
+ 51 25
= 8221 8222
+ 127 8
+ 5 128
= 8224 8225
all 8226
spec 34 5 2097
spec 8227 51 8228
spec 8223 127 8229
+ 5 2225
+ 17 5259
= 8232 25
refl 8231
law 8234
subst 8233 2225 2930 5265 8235
+ 8217 1
+ 17 143
= 8237 8238
= 174 8224
all 8240
spec 23 5 2097
spec 8241 127 8242
spec 8239 51 8243
subst 8219 8231 8220 8236 8244
subst 8219 8220 8213 8230 8245
s 8212
= 1 8218
+ 8212 0
s 8249
+ 8217 0
s 8251
= 8252 208
add0 8212
law 8254
refl 8250
law 8256
subst 8253 8249 8212 8255 8257
addS 8212 0
law 8259
subst 8219 8250 8247 8258 8260
refl 8216
law 8262
subst 8248 8216 8247 8261 8263
= 8080 208
spec 5263 5 5264
refl 8209
law 8267
subst 8265 150 8212 8266 8268
subst 8215 8247 8216 8264 8269
subst 8215 8216 8213 8246 8270
subst 8214 8209 8213 8271 8268
+ 127 2190
+ 142 2181
= 8274 1
+ 51 150
+ 51 148
= 8277 231
refl 8276
law 8279
subst 8278 150 8212 8266 8280
spec 5271 5 5277
subst 8275 8276 8213 8281 8282
= 8210 143
refl 8208
law 8285
subst 8284 6 2190 7617 8286
subst 8211 8273 8213 8283 8287
subst 8211 8213 8209 8272 8288
subst 8036 8208 8209 8289 2097
mp 8123 8207 8290
subst 278 5 8081 2097 3025
* 1 8080
* 5 8196
= 8294 1
* 1 17
* 1 142
+ 8296 8297
+ 1 8298
* 8196 5
= 1 8300
= 8300 1
+ 51 8217
* 8303 1
+ 127 469
+ 51 8305
* 8306 5
= 8307 1
* 8217 1
+ 55 8309
* 8305 5
+ 232 8311
= 8312 1
+ 1 8309
+ 5 8311
= 8315 8
= 8311 1
+ 70 7649
* 469 5
+ 163 8319
= 8320 1
+ 8296 7649
* 5 127
+ 8323 8319
+ 8323 1
= 8324 8325
* 1 469
= 7658 8327
spec 66 142 2097
spec 8328 1 8329
refl 8322
law 8331
subst 8326 7649 8297 8330 8332
+ 1 8319
= 8320 8334
* 1 127
= 358 8336
spec 66 17 2097
spec 8337 1 8338
refl 8318
law 8340
subst 8335 70 8296 8339 8341
subst 8321 8322 8298 8333 8342
* 8305 1
+ 358 7658
= 8344 8345
+ 142 5
* 8347 1
+ 7649 59
= 8348 8349
all 8350
spec 80 17 2097
spec 8351 142 8352
spec 8346 1 8353
subst 8317 8318 8298 8343 8354
refl 8314
law 8356
subst 8316 8309 8298 8355 8357
+ 1 8311
= 8312 8359
spec 56 1 2097
refl 8310
law 8362
subst 8360 55 1 8361 8363
subst 8313 8314 8299 8358 8364
* 8306 1
+ 55 8344
= 8366 8367
* 2190 1
+ 55 59
= 8369 8370
all 8371
spec 80 51 2097
spec 8372 8217 8373
spec 8368 1 8374
subst 8308 8310 8299 8365 8375
= 8300 64
= 8196 1
+ 8305 51
= 8379 1
+ 17 5314
spec 2236 142 2242
+ 127 6200
= 8383 128
refl 8232
law 8385
subst 8384 5259 5314 6206 8386
+ 8305 1
+ 127 3903
= 8388 8389
+ 8347 1
= 8391 2237
all 8392
spec 23 17 2097
spec 8393 142 8394
spec 8390 51 8395
subst 8380 8232 8381 8387 8396
subst 8380 8381 8303 8382 8397
s 8217
= 1 8379
+ 8305 0
s 8401
= 8402 208
add0 8217
law 8404
refl 8252
law 8406
subst 8403 8251 8217 8405 8407
addS 8217 0
law 8409
subst 8380 8252 8399 8408 8410
refl 8218
law 8412
subst 8400 8218 8399 8411 8413
= 8196 208
spec 6204 17 6205
refl 8080
law 8417
subst 8415 148 8217 8416 8418
subst 8378 8399 8218 8414 8419
subst 8378 8218 8303 8398 8420
refl 8081
law 8422
subst 8377 8080 8303 8421 8423
subst 8302 8304 8299 8376 8424
subst 8301 8081 8299 8425 8423
* 1 8303
* 5 8306
= 8428 1
* 1 8217
+ 52 8430
* 5 51
* 5 8305
+ 8432 8433
= 8434 1
+ 1 8430
+ 5 8433
= 8437 8
* 5 128
+ 8323 59
= 8439 8440
spec 74 1 2097
spec 73 17 8442
spec 8441 142 8443
refl 8436
law 8445
subst 8438 8430 8298 8444 8446
+ 1 8433
= 8434 8448
spec 53 1 2097
refl 8431
law 8451
subst 8449 52 1 8450 8452
subst 8435 8436 8299 8447 8453
* 5 231
+ 8432 59
= 8455 8456
spec 73 51 8442
spec 8457 8217 8458
subst 8429 8431 8299 8454 8459
= 8294 59
refl 8293
law 8462
subst 8461 8080 8303 8421 8463
subst 8295 8427 8299 8460 8464
subst 8295 8299 8081 8426 8465
= 7658 69
imp 8467 89
all 8468
imp 8469 89
imp 7662 8470
= 7669 69
imp 8472 89
all 8473
imp 8474 89
imp 7673 8475
all 8476
spec 369 127 2097
spec 8477 1 8478
spec 8471 8080 8479
imp 8194 7666
spec 8481 1 2097
mp 8079 8482 2097
mp 7657 8480 8483
subst 7666 8293 8081 8466 8484
subst 7666 8081 5 8292 8485
intro 8486
mp 8082 2097 2097
intro 8488
intro 8489
mp 8084 2097 8490
intro 8491
dne 8492
mp 8082 8487 8493
intro 8494
mp 8079 2097 2097
intro 8496
intro 8497
mp 8084 2097 8498
intro 8499
dne 8500
mp 8079 8495 8501
intro 8502
mp 8085 8503 2097
mp 7653 2097 8504
intro 8505
gen 8506
mp 8087 8291 8507
intro 8508
dne 8509
intro 8510
gen 8511
intro 8512
gen 8513
mp 7985 8042 8514
intro 8515
gen 8516
gen 8517
mp 1475 7944 8518
intro 8519
imp 1613 1217
all 8521
all 8522
imp 8523 3302
imp 8524 89
imp 8525 89
imp 1201 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8523 1633
imp 8535 89
imp 8536 89
imp 1201 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 119
imp 8534 8546
all 8547
all 8548
imp 1431 8549
all 8550
imp 1220 4309
imp 8552 89
imp 8553 89
imp 1201 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 1244 119
imp 8562 8563
all 8564
all 8565
ind 1431
spec 1245 1 2097
mp 1244 8568 2097
subst 952 1 51 8569 4162
spec 1245 5 2097
mp 8562 8571 2097
subst 3222 51 1 8570 8572
intro 8573
intro 8574
gen 8575
gen 8576
mp 8566 8567 8577
= 17 408
imp 8579 89
imp 4219 8580
imp 8581 89
imp 8582 89
all 8583
imp 3345 1217
all 8585
all 8586
imp 8587 4751
imp 8588 89
imp 8589 89
imp 1201 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
= 5 672
imp 8599 89
imp 7701 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8598 8605
spec 1304 17 2097
spec 8606 5 8607
mp 8534 8608 2097
= 17 672
imp 8610 89
imp 7701 8611
imp 8612 89
imp 8613 89
all 8614
imp 8587 3364
imp 8616 89
imp 8617 89
imp 1201 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 3436 1217
all 8627
all 8628
imp 8629 4427
imp 8630 89
imp 8631 89
imp 1201 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
* 664 1
= 5 8641
imp 8642 89
imp 7867 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8640 8648
spec 1304 127 2097
spec 8649 5 8650
mp 8626 8651 2097
= 6877 1
mp 8610 2097 2097
intro 8654
intro 8655
mp 8612 2097 8656
intro 8657
dne 8658
subst 1571 17 672 8659 4956
= 6877 8641
imp 7723 6722
imp 8662 89
imp 8663 89
imp 1201 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 7867 3222
imp 8672 8673
imp 7740 6748
imp 8675 89
imp 8676 89
imp 1201 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 119
imp 7751 8686
all 8687
spec 8688 5 2097
spec 8674 1 8689
= 127 669
imp 8691 89
imp 7719 8692
mp 7719 2097 2097
intro 8694
intro 8695
mp 8693 2097 8696
intro 8697
dne 8698
mp 7719 8690 8699
mp 7701 2097 2097
intro 8701
intro 8702
mp 8612 2097 8703
intro 8704
dne 8705
mp 7701 8700 8706
refl 669
law 8708
subst 8661 5 1 8707 8709
subst 8653 672 17 8660 8710
mp 8691 2097 2097
intro 8712
intro 8713
mp 8693 2097 8714
intro 8715
dne 8716
subst 6701 669 17 8711 8717
mp 6700 2097 8718
intro 8719
gen 8720
mp 8615 8652 8721
intro 8722
dne 8723
mp 37 2097 8724
intro 8725
gen 8726
mp 8584 8609 8727
intro 8728
dne 8729
intro 8730
intro 8731
gen 8732
gen 8733
intro 8734
gen 8735
mp 8551 8578 8736
mp 1432 8520 8737
intro 8738
spec 92 5 2097
subst 1008 5 1 2097 8740
intro 8741
gen 8742
gen 8743
mp 1403 8739 8744
intro 8745
mp 345 4800 2097
= 17 58
imp 8748 89
imp 1319 8749
imp 8750 89
imp 8751 89
all 8752
imp 1851 1217
all 8754
all 8755
imp 8756 4932
imp 8757 89
imp 8758 89
imp 1201 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
spec 1304 1 2097
spec 1303 5 8768
subst 7927 17 208 2097 2097
mp 8767 8769 8770
= 7649 127
imp 8772 89
all 8773
imp 8774 89
spec 8773 1 2097
* 142 5
= 8777 1
subst 1571 17 58 2097 4956
= 8777 64
refl 358
law 8781
subst 8780 127 6 2097 8782
subst 8778 58 17 8779 8783
mp 359 8776 8784
intro 8785
intro 8786
mp 8748 2097 2097
intro 8788
intro 8789
mp 8750 2097 8790
intro 8791
dne 8792
mp 8748 8787 8793
intro 8794
mp 1319 2097 2097
intro 8796
intro 8797
mp 8750 2097 8798
intro 8799
dne 8800
mp 1319 8795 8801
intro 8802
mp 8751 8803 2097
mp 8775 2097 8804
intro 8805
gen 8806
mp 8753 8771 8807
intro 8808
dne 8809
mp 362 2097 8810
intro 8811
gen 8812
mp 4799 8747 8813
intro 8814
dne 8815
intro 8816
intro 8817
gen 8818
gen 8819
mp 1400 8746 8820
intro 8821
imp 1260 89
all 8823
imp 8824 89
imp 1395 8825
all 8826
imp 1244 89
all 8828
imp 8829 89
ind 1395
spec 8828 51 2097
mp 1362 8832 2097
intro 8833
mp 8830 8831 8834
imp 8545 89
all 8836
imp 8837 89
spec 8836 58 2097
* 664 127
s 8840
+ 8841 1
= 8842 1619
imp 8843 89
all 8844
imp 8845 89
+ 1624 8840
= 17 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8846 8852
imp 8853 89
imp 8854 89
imp 8523 8855
imp 8856 89
imp 8857 89
imp 1201 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 1294 8866
spec 1391 5 2097
spec 8867 1 8868
mp 1319 8869 2097
mp 1389 8839 8870
intro 8871
mp 8838 2097 8872
intro 8873
gen 8874
mp 1394 2097 8875
intro 8876
dne 8877
intro 8878
gen 8879
mp 8827 8835 8880
mp 1396 8822 8881
intro 8882
* 664 142
s 8884
+ 8885 1
= 8886 1619
imp 8887 89
all 8888
imp 8889 89
+ 1624 8884
= 17 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8890 8896
imp 8897 89
imp 8898 89
imp 8523 8899
imp 8900 89
imp 8901 89
imp 1201 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
* 874 469
s 8911
+ 8912 1
= 8913 3350
imp 8914 89
all 8915
imp 8916 89
+ 3355 8911
= 17 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8917 8923
imp 8924 89
imp 8925 89
imp 8587 8926
imp 8927 89
imp 8928 89
imp 1201 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
= 7 486
imp 8938 89
all 8939
imp 8940 89
* 1 486
+ 8942 5
= 613 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
imp 8950 265
imp 3345 8951
all 8952
all 8953
imp 8954 89
imp 8925 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 629 265
imp 3436 8963
all 8964
all 8965
imp 8966 89
imp 4426 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
* 403 17
= 824 793
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 790 8981
imp 8982 89
imp 8983 265
imp 784 8984
all 8985
all 8986
imp 8987 89
imp 780 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
all 8996
all 8997
spec 816 5 2097
spec 8998 1 8999
spec 814 403 9000
spec 8975 8976 9001
* 1609 613
s 9003
+ 9004 1
= 9005 3442
imp 9006 89
all 9007
imp 9008 89
+ 3447 9003
= 17 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9009 9015
imp 9016 89
imp 9017 89
imp 8629 9018
imp 9019 89
imp 9020 89
imp 1201 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 4466 1217
all 9030
all 9031
* 3341 620
s 9033
+ 9034 1
= 9035 4471
imp 9036 89
all 9037
imp 9038 89
+ 4476 9033
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9039 9045
imp 9046 89
imp 9047 89
imp 9032 9048
imp 9049 89
imp 9050 89
imp 1201 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
= 127 1194
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 1193 9064
imp 9065 89
= 469 1209
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 1208 9071
imp 9072 89
imp 6900 9073
imp 3436 9074
all 9075
all 9076
= 127 9010
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9009 9082
imp 9083 89
imp 9084 89
imp 9077 9085
imp 9086 89
imp 9087 89
imp 9066 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
spec 9057 5 2097
spec 9091 1 2097
= 267 7475
imp 9096 89
all 9097
imp 9098 89
+ 7480 51
= 142 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9099 9105
imp 9106 89
= 231 874
imp 9108 89
all 9109
imp 9110 89
= 231 1609
imp 9112 89
all 9113
imp 9114 89
* 51 142
s 9116
= 7 9117
imp 9118 89
all 9119
imp 9120 89
* 1 9117
+ 9122 5
= 469 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9121 9128
imp 9129 89
imp 9130 7471
imp 9115 9131
spec 8953 0 2097
spec 9132 51 9133
spec 340 469 2097
mp 9111 9134 9135
mp 9107 9136 2097
mp 1201 2097 9137
= 5 620
imp 9139 89
* 287 469
s 9141
= 1204 9142
imp 9143 89
all 9144
imp 9145 89
* 1 9142
+ 9147 1202
= 613 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9146 9153
imp 9154 89
+ 287 1
= 9156 3341
imp 9157 89
all 9158
imp 9159 89
= 915 3432
imp 9161 89
all 9162
imp 9163 89
* 914 613
s 9165
= 7 9166
imp 9167 89
all 9168
imp 9169 89
* 1 9166
+ 9171 5
= 620 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9170 9177
imp 9178 89
* 914 142
s 9180
= 7 9181
imp 9182 89
all 9183
imp 9184 89
* 1 9181
+ 9186 5
= 469 9187
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 9185 9192
imp 9193 89
imp 9179 9194
imp 9164 9195
imp 800 8950
imp 4466 9197
all 9198
spec 9199 6 2097
spec 9196 58 9200
= 915 6
imp 9202 89
all 9203
imp 9204 89
imp 3401 9205
spec 190 6 2097
spec 9206 620 9207
mp 1479 9208 2097
mp 9160 9201 9209
= 766 824
imp 9211 89
all 9212
imp 9213 89
* 403 613
s 9215
= 7 9216
imp 9217 89
all 9218
imp 9219 89
* 1 9216
+ 9221 5
= 620 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9220 9227
imp 9228 89
+ 1660 1
= 9230 9166
imp 9231 89
all 9232
imp 9233 89
+ 9171 1659
= 620 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9234 9240
imp 9241 89
imp 9229 9242
imp 9214 9243
* 287 620
s 9245
= 1204 9246
imp 9247 89
all 9248
imp 9249 89
* 1 9246
+ 9251 1202
= 791 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9250 9257
imp 9258 89
imp 800 9259
imp 4006 9260
all 9261
spec 9262 5 2097
spec 9244 1 9263
mp 1479 9264 2097
all 9199
s 5144
= 184 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 834
all 9272
all 9273
= 766 3432
imp 9275 89
all 9276
imp 9277 89
imp 725 9229
imp 9278 9279
imp 9274 9280
s 5185
= 184 9282
imp 9283 89
all 9284
imp 9285 89
* 183 824
s 9287
= 7 9288
imp 9289 89
all 9290
imp 9291 89
* 1 9288
+ 9293 5
= 4002 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9292 9299
imp 9300 89
imp 9301 800
imp 9286 9302
all 9303
all 9304
imp 8950 800
imp 4466 9306
imp 9305 9307
all 9308
* 183 4002
s 9310
= 7 9311
imp 9312 89
all 9313
imp 9314 89
* 1 9311
+ 9316 5
= 5144 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9315 9322
imp 9323 89
imp 9324 833
imp 612 9325
all 9326
all 9327
imp 629 833
imp 841 9329
imp 9328 9330
all 9331
all 9332
* 183 5144
s 9334
= 7 9335
imp 9336 89
all 9337
imp 9338 89
* 1 9335
+ 9340 5
= 5185 9341
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9339 9346
imp 9347 89
= 4002 622
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 619 9353
imp 9354 89
imp 9348 9355
imp 612 9356
all 9357
all 9358
= 791 744
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 742 9364
imp 9365 89
imp 9366 9301
imp 841 9367
imp 9359 9368
all 9369
all 9370
all 9371
* 183 5185
s 9373
= 7 9374
imp 9375 89
all 9376
imp 9377 89
v n13
* 1 9374
+ 9380 5
= 9379 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9378 9386
imp 9387 89
imp 9388 629
imp 612 9389
all 9390
all 9391
imp 848 9324
imp 841 9393
imp 9392 9394
all 9395
all 9396
all 9397
all 9398
v n14
= 9400 826
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 823 9405
imp 9406 89
imp 9407 629
imp 612 9408
all 9409
all 9410
= 5185 622
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 619 9416
imp 9417 89
imp 848 9418
imp 841 9419
imp 9411 9420
all 9421
all 9422
all 9423
all 9424
all 9425
spec 857 469 2097
spec 9426 142 9427
spec 9399 127 9428
spec 9372 17 9429
spec 9333 1609 9430
spec 9309 5 9431
spec 9281 1 9432
mp 9266 9433 2097
mp 3345 9434 2097
mp 265 9435 2097
mp 8950 9265 9436
mp 9155 9210 9437
intro 9438
= 25 791
imp 9440 89
all 9441
imp 9442 89
imp 3222 89
imp 9444 3401
imp 136 9445
spec 225 5 2097
spec 9446 620 9447
spec 4581 620 4582
mp 3345 9449 2097
mp 9443 9448 9450
mp 9140 9451 2097
mp 1479 9439 9452
mp 1216 2097 9453
intro 9454
* 6 17
s 9456
+ 9457 1
* 285 142
s 9459
= 9458 9460
imp 9461 89
all 9462
imp 9463 89
* 1 9460
+ 9465 9456
= 469 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9464 9471
imp 9472 89
subst 278 5 620 2097 3025
+ 5153 1
s 3432
* 9476 142
s 9477
= 9475 9478
imp 9479 89
all 9480
imp 9481 89
* 1 9478
+ 9483 5152
= 469 9484
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 9482 9489
imp 9490 89
* 3341 127
s 9492
= 7 9493
imp 9494 89
all 9495
imp 9496 89
* 1 9493
+ 9498 5
= 142 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 9497 9504
imp 9505 89
= 3939 9493
imp 9507 89
all 9508
imp 9509 89
+ 9498 620
= 142 9511
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 9510 9516
imp 9517 89
+ 3341 1
* 3432 142
s 9520
= 9519 9521
imp 9522 89
all 9523
imp 9524 89
* 1 9521
+ 9526 791
= 469 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9525 9532
imp 9533 89
= 7 9521
imp 9535 89
all 9536
imp 9537 89
+ 9526 5
= 469 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
= 620 1
imp 9546 9547
imp 9534 9548
* 4462 469
s 9550
= 184 9551
imp 9552 89
all 9553
imp 9554 89
* 1 9551
+ 9556 17
= 613 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9555 9562
imp 9563 89
= 7 9551
imp 9565 89
all 9566
imp 9567 89
+ 9556 5
= 613 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9568 9574
imp 9575 89
imp 9576 119
imp 9564 9577
all 9578
= 184 9216
imp 9580 89
all 9581
imp 9582 89
+ 9221 17
= 620 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9583 9589
imp 9590 89
imp 9229 119
imp 9591 9592
all 9593
all 9594
= 791 563
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
imp 561 9600
imp 9601 89
= 791 718
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 717 9607
imp 9608 89
imp 9609 119
imp 9602 9610
all 9611
all 9612
all 9613
spec 731 127 2097
spec 9614 17 9615
spec 9595 620 9616
spec 9579 613 9617
spec 9549 1 9618
* 3341 469
s 9620
= 3939 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 620
= 613 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
= 9519 3341
imp 9635 89
all 9636
imp 9637 89
+ 3432 1
= 9639 3432
imp 9640 89
all 9641
imp 9642 89
* 3432 613
s 9644
= 7 9645
imp 9646 89
all 9647
imp 9648 89
* 1 9645
+ 9650 5
= 620 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9649 9656
imp 9657 89
imp 9658 9546
imp 9643 9659
spec 9199 620 2097
spec 9660 613 9661
spec 107 1609 2097
mp 9638 9662 9663
mp 9634 9664 2097
mp 9518 9619 9665
= 184 526
imp 9667 89
all 9668
imp 9669 89
* 1 526
+ 9671 17
= 469 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9670 9677
imp 9678 89
subst 9679 5 620 2097 2097
mp 9506 9666 9680
subst 9491 613 1 9681 2097
subst 9473 620 5 9474 9682
mp 1216 2097 9683
intro 9684
mp 9140 9455 9685
intro 9686
dne 9687
intro 9688
intro 9689
gen 9690
gen 9691
mp 8587 2097 9692
mp 8925 9693 2097
intro 9694
mp 8928 9138 9695
intro 9696
mp 8931 9095 9697
intro 9698
mp 9093 9094 9699
intro 9700
intro 9701
mp 8954 2097 2097
intro 9703
intro 9704
mp 8956 2097 9705
intro 9706
dne 9707
mp 8954 9702 9708
intro 9709
mp 8925 2097 2097
intro 9711
intro 9712
mp 8956 2097 9713
intro 9714
dne 9715
mp 8925 9710 9716
intro 9717
mp 8957 9718 2097
mp 9059 2097 9719
intro 9720
gen 9721
mp 8959 2097 9722
intro 9723
dne 9724
mp 9029 2097 9725
intro 9726
gen 9727
mp 8962 9002 9728
intro 9729
dne 9730
intro 9731
mp 780 2097 2097
intro 9733
intro 9734
mp 1309 2097 9735
intro 9736
dne 9737
mp 780 9732 9738
intro 9739
mp 1308 2097 2097
intro 9741
intro 9742
mp 1309 2097 9743
intro 9744
dne 9745
mp 1308 9740 9746
intro 9747
mp 1310 2097 2097
intro 9749
intro 9750
mp 1312 2097 9751
intro 9752
dne 9753
mp 1310 9748 9754
intro 9755
mp 1201 2097 2097
intro 9757
intro 9758
mp 1312 2097 9759
intro 9760
dne 9761
mp 1201 9756 9762
intro 9763
mp 1313 9764 2097
mp 8937 2097 9765
intro 9766
gen 9767
mp 1315 2097 9768
intro 9769
dne 9770
mp 8910 2097 9771
intro 9772
gen 9773
mp 1318 2097 9774
intro 9775
dne 9776
intro 9777
gen 9778
gen 9779
mp 1392 8883 9780
intro 9781
= 51 1194
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 1193 9787
imp 9788 89
= 51 258
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 256 9794
imp 9795 89
= 51 1209
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 1208 9801
imp 9802 89
imp 9796 9803
imp 250 9804
all 9805
all 9806
imp 9789 89
imp 9807 9808
imp 9809 89
imp 9810 89
imp 9789 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
spec 1360 51 2097
s 1020
= 267 9818
imp 9819 89
all 9820
imp 9821 89
* 1 9818
+ 9823 51
= 51 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9822 9829
imp 9830 89
* 183 51
s 9832
= 7 9833
imp 9834 89
all 9835
imp 9836 89
* 1 9833
+ 9838 5
= 51 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
* 287 51
s 9847
= 1204 9848
imp 9849 89
all 9850
imp 9851 89
* 1 9848
+ 9853 1202
= 51 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 9852 9859
imp 9860 89
imp 9846 9861
imp 250 9862
all 9863
all 9864
imp 9831 89
imp 9865 9866
imp 9867 89
imp 9868 89
imp 9831 9869
imp 9870 89
spec 9814 51 2097
= 2510 9818
spec 9820 0 2097
= 1 9818
= 9818 1
= 9818 208
spec 56 51 2097
refl 9818
law 9879
subst 9877 1020 51 9878 9880
subst 9876 266 2185 2215 9881
subst 9875 9818 2185 9882 9880
subst 2605 2185 9818 9883 2617
mp 9873 9874 9884
intro 9885
mp 9822 2097 9886
* 0 9818
+ 9888 51
= 51 9889
spec 9826 0 2097
= 1 9889
= 9889 1
= 9889 4147
= 9888 1
* 0 2185
spec 49 2185 2097
= 9888 48
refl 9888
law 9899
subst 9898 9818 2185 9882 9900
subst 9895 9896 0 9897 9901
refl 9889
law 9903
subst 9894 9888 0 9902 9904
subst 9893 4166 51 4176 9905
subst 9892 9889 51 9906 9904
mp 9890 9891 9907
intro 9908
mp 9828 9887 9909
intro 9910
mp 9831 2097 9911
= 184 17
imp 9913 89
all 9914
imp 9915 89
spec 196 5 2097
= 766 0
imp 9918 89
all 9919
imp 9920 89
imp 112 3401
imp 9921 9922
spec 7148 0 7149
spec 9923 5 9924
mp 250 9925 2097
mp 4806 9926 4811
mp 9916 9917 9927
intro 9928
dne 9929
intro 9930
intro 9931
gen 9932
gen 9933
mp 9865 2097 9934
mp 9831 9935 9911
intro 9936
mp 9868 9912 9937
intro 9938
mp 9871 9872 9939
intro 9940
mp 9816 9817 9941
intro 9942
mp 1362 9782 9943
intro 9944
= 7649 5922
imp 9946 89
all 9947
= 7658 127
imp 9949 89
all 9950
imp 9951 89
+ 6178 1
= 9953 142
imp 9954 89
all 9955
imp 9956 89
subst 1571 17 0 2097 4956
spec 102 142 2097
subst 7677 0 17 9958 9959
intro 9960
= 128 0
imp 9962 89
all 9963
imp 9964 89
spec 1340 17 2097
+ 6187 1
+ 0 142
= 9967 9968
imp 9969 89
all 9970
imp 9971 89
+ 0 5
= 8391 9973
imp 9974 89
all 9975
imp 9976 89
= 143 0
imp 9978 89
all 9979
imp 9980 89
imp 9977 9981
= 6213 18
imp 9983 89
all 9984
imp 9985 89
imp 9986 5184
all 9987
spec 181 17 2097
spec 9988 0 9989
spec 9982 127 9990
= 9953 9968
imp 9992 89
all 9993
imp 9994 89
= 9967 6178
imp 9996 89
all 9997
imp 9998 89
= 6210 6189
imp 10000 89
all 10001
imp 10002 89
+ 6189 1
= 10004 5
imp 10005 89
all 10006
imp 10007 89
= 6210 5
imp 10009 89
all 10010
imp 10011 89
imp 10008 10012
imp 10003 10013
+ 0 127
+ 469 613
+ 10016 1
= 10017 17
imp 10018 89
all 10019
imp 10020 89
= 10017 5
imp 10022 89
all 10023
imp 10024 89
imp 123 10025
imp 10021 10026
all 10027
+ 17 127
spec 140 10029 2097
spec 10028 5922 10030
spec 10014 10015 10031
= 10029 5922
= 6187 1
imp 10034 10012
spec 125 10029 2097
spec 10035 5922 10036
= 1 6178
spec 5263 17 5264
refl 5922
law 10040
subst 10038 5922 10029 10039 10041
mp 10033 10037 10042
mp 9999 10032 10043
= 143 9968
imp 10045 89
all 10046
imp 10047 89
= 10004 469
imp 10049 89
all 10050
imp 10051 89
imp 3907 10008
imp 10052 10053
+ 1724 1
= 10055 17
imp 10056 89
all 10057
imp 10058 89
= 10055 5
imp 10060 89
all 10061
imp 10062 89
imp 123 10063
imp 10059 10064
all 10065
spec 140 5922 2097
spec 10066 127 10067
spec 10054 10015 10068
mp 9957 10069 2097
= 127 10015
imp 6701 3907
spec 125 127 2097
spec 10072 10015 10073
= 1 9968
spec 3 127 2097
refl 10015
law 10077
subst 10075 10015 127 10076 10078
mp 10071 10074 10079
mp 10048 10070 10080
mp 9995 10044 10081
mp 9972 9991 10082
mp 9965 9966 10083
mp 7447 9961 10084
intro 10085
+ 8319 1
= 10087 142
imp 10088 89
all 10089
imp 10090 89
= 9953 8319
imp 10092 89
all 10093
imp 10094 89
* 613 17
= 10004 10096
imp 10097 89
all 10098
imp 10099 89
+ 10096 1
= 10101 5
imp 10102 89
all 10103
imp 10104 89
imp 10105 10008
imp 10100 10106
spec 10066 7649 10067
spec 10107 127 10108
= 5922 7649
= 6178 1
imp 10111 10008
spec 125 5922 2097
spec 10112 7649 10113
= 1 8319
refl 7649
law 10116
subst 10115 7649 5922 2097 10117
mp 10110 10114 10118
mp 10095 10109 10119
* 469 17
+ 10121 1
= 10122 142
imp 10123 89
all 10124
imp 10125 89
= 10087 10121
imp 10127 89
all 10128
imp 10129 89
* 613 127
= 10101 10131
imp 10132 89
all 10133
imp 10134 89
+ 10131 1
= 10136 5
imp 10137 89
all 10138
imp 10139 89
imp 10140 10105
imp 10135 10141
* 620 127
+ 10143 1
= 10144 17
imp 10145 89
all 10146
imp 10147 89
= 10144 5
imp 10149 89
all 10150
imp 10151 89
imp 123 10152
imp 10148 10153
all 10154
spec 140 7649 2097
spec 10155 8777 10156
spec 10142 127 10157
= 3903 469
imp 10159 89
all 10160
imp 10161 89
= 4661 613
imp 10163 89
all 10164
imp 10165 89
* 613 5
= 10101 10167
imp 10168 89
all 10169
imp 10170 89
imp 123 10171
imp 10166 10172
= 7126 620
imp 10174 89
all 10175
imp 10176 89
* 620 17
+ 10178 1
* 620 5
= 10179 10180
imp 10181 89
all 10182
imp 10183 89
imp 123 10184
imp 10177 10185
all 10186
= 7135 127
imp 10188 89
all 10189
imp 10190 89
* 791 17
+ 10192 1
= 10193 163
imp 10194 89
all 10195
imp 10196 89
imp 123 10197
imp 10191 10198
all 10199
all 10200
spec 172 142 2097
spec 10201 142 10202
spec 10187 1 10203
spec 10173 5 10204
spec 107 142 2097
mp 10162 10205 10206
imp 392 384
spec 221 5 2097
spec 10208 1 10209
mp 215 10210 2097
mp 219 10207 10211
mp 10130 10158 10212
= 8777 127
= 10121 1
imp 10215 10140
spec 125 8777 2097
spec 10216 127 10217
mp 10214 10218 2097
mp 10126 10213 10219
mp 10091 10120 10220
mp 9957 10086 10221
mp 9952 2097 10222
intro 10223
= 7669 142
imp 10225 89
all 10226
imp 10227 89
spec 10226 1 2097
+ 142 7658
= 10230 6178
+ 1 10167
= 10232 5262
= 10167 142
imp 10233 10234
+ 1 10178
= 10236 13
= 10178 5
imp 10237 10238
all 10239
spec 46 7658 2097
spec 10240 127 10241
spec 10235 142 10242
+ 469 10167
= 10244 1
+ 10121 7658
+ 10131 10167
= 10247 1
* 469 25
* 613 150
= 10250 1
= 10250 7669
refl 10249
law 10253
subst 10252 25 5 2097 10254
subst 10251 8319 6178 2097 10255
= 1 10250
* 613 128
+ 10131 7669
= 10258 10259
* 620 8
* 620 1
+ 10180 10262
= 10261 10263
all 10264
spec 74 469 2097
spec 10265 17 10266
spec 10260 1 10267
subst 10257 10249 10246 10268 10254
subst 10248 10249 6178 10256 10269
= 10244 10232
= 1 10131
refl 10121
law 10273
subst 10272 10121 142 2097 10274
refl 10230
law 10276
subst 10271 142 10121 10275 10277
subst 10245 10246 6178 10270 10278
mp 10231 10243 10279
mp 9949 10229 10280
intro 10281
mp 10228 2097 10282
intro 10283
gen 10284
mp 122 2097 10285
intro 10286
dne 10287
mp 9952 2097 10288
intro 10289
mp 215 10224 10290
intro 10291
dne 10292
mp 9952 2097 10293
intro 10294
gen 10295
mp 9948 2097 10296
intro 10297
dne 10298
mp 7653 2097 10299
intro 10300
gen 10301
mp 361 2097 10302
intro 10303
dne 10304
intro 10305
intro 10306
gen 10307
gen 10308
gen 10309
mp 1350 9945 10310
intro 10311
mp 1339 6399 2097
mp 112 10313 4352
intro 10314
gen 10315
mp 1341 10312 10316
intro 10317
= 51 1
imp 10319 89
imp 951 10320
spec 204 51 2097
spec 10321 1 10322
mp 951 10323 2125
subst 952 1 51 2097 4162
mp 10319 10324 10325
intro 10326
spec 1331 1 2097
mp 1330 10328 2097
mp 276 10327 10329
intro 10330
intro 10331
gen 10332
mp 1335 10318 10333
intro 10334
spec 1325 1 2097
spec 1324 51 10336
mp 1330 10337 2097
spec 97 1 2097
mp 97 10338 10339
intro 10340
gen 10341
mp 1332 10335 10342
intro 10343
imp 207 136
imp 1008 10345
spec 991 5 2097
spec 10346 1 10347
mp 982 10348 2097
mp 207 10349 2097
mp 123 3226 10350
spec 990 5 7593
mp 388 10352 2097
mp 984 10353 2097
mp 219 10351 10354
mp 119 2097 10355
intro 10356
subst 278 5 0 2097 3025
subst 119 0 5 10358 2097
intro 10359
= 48 17
imp 10361 89
all 10362
imp 10363 89
spec 977 5 2097
subst 275 1 0 2097 2097
mp 10364 10365 10366
mp 983 10360 10367
subst 952 1 5 10368 4162
mp 119 2097 10369
intro 10370
mp 207 10357 10371
intro 10372
dne 10373
mp 119 2097 10374
intro 10375
subst 3222 0 1 4163 2097
intro 10377
spec 977 1 2097
subst 388 5 0 2097 2097
mp 976 10379 10380
mp 206 10378 10381
mp 119 2097 10382
intro 10383
mp 984 10376 10384
intro 10385
dne 10386
intro 10387
intro 10388
gen 10389
gen 10390
mp 1326 10344 10391
intro 10392
imp 1260 349
all 10394
imp 1321 10395
all 10396
imp 1244 349
all 10398
ind 1321
spec 340 0 2097
subst 349 51 1 8570 10401
intro 10402
gen 10403
mp 10399 10400 10404
= 5 408
imp 10406 89
imp 4219 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 8545 10412
spec 1304 5 2097
spec 10413 1 10414
mp 1260 10415 2097
subst 278 5 1295 2097 3025
= 231 662
imp 10418 89
all 10419
imp 10420 89
= 231 669
imp 10422 89
all 10423
imp 10424 89
imp 349 10425
imp 10421 10426
spec 356 183 2097
spec 10427 1 10428
mp 4818 10429 4820
imp 4219 349
spec 10431 1 2097
mp 1294 10432 2097
mp 349 10430 10433
subst 349 1295 5 10417 10434
intro 10435
mp 1296 2097 2097
intro 10437
intro 10438
mp 1298 2097 10439
intro 10440
dne 10441
mp 1296 10436 10442
intro 10443
mp 1294 2097 2097
intro 10445
intro 10446
mp 1298 2097 10447
intro 10448
dne 10449
mp 1294 10444 10450
intro 10451
mp 1299 10452 2097
mp 345 2097 10453
intro 10454
gen 10455
mp 1301 10416 10456
intro 10457
dne 10458
intro 10459
gen 10460
intro 10461
gen 10462
mp 10397 10405 10463
mp 1322 10393 10464
intro 10465
imp 8584 89
= 127 672
imp 10468 89
imp 7701 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
= 142 8641
imp 10475 89
imp 7867 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
spec 10479 1 2097
= 142 1194
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 1193 10487
imp 10488 89
= 613 1209
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 1208 10494
imp 10495 89
imp 6934 10496
imp 1479 10497
all 10498
all 10499
imp 10500 6970
imp 10501 89
imp 10502 89
imp 10489 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
spec 7699 17 2097
= 267 6981
imp 10510 89
all 10511
imp 10512 89
+ 6986 51
= 127 10514
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
imp 10513 10519
imp 10520 89
= 1204 6996
imp 10522 89
all 10523
imp 10524 89
+ 7001 1202
= 469 10526
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
imp 10525 10531
imp 10532 89
imp 848 10533
imp 1264 10534
all 10535
all 10536
imp 10537 6892
imp 10538 89
imp 10539 89
imp 10521 10540
imp 10541 89
spec 10506 5 2097
mp 10521 2097 2097
= 9230 7056
imp 10545 89
all 10546
imp 10547 89
+ 7061 1659
= 613 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10548 10554
imp 10555 89
imp 7054 10556
imp 7041 10557
= 1204 7090
imp 10559 89
all 10560
imp 10561 89
+ 7095 1202
= 620 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10562 10568
imp 10569 89
imp 629 10570
imp 3436 10571
all 10572
spec 10573 5 2097
spec 10558 1 10574
mp 1613 10575 7154
mp 848 10576 2097
intro 10577
intro 10578
gen 10579
gen 10580
mp 10537 2097 10581
mp 6891 10582 2097
intro 10583
mp 10539 10544 10584
intro 10585
mp 10542 10543 10586
intro 10587
mp 10508 10509 10588
intro 10589
mp 7701 2097 10590
+ 1269 1
= 10592 7172
imp 10593 89
all 10594
imp 10595 89
+ 7177 1268
= 127 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10596 10602
imp 10603 89
spec 7226 672 7295
mp 7197 10605 2097
+ 1484 1
= 10607 7199
imp 10608 89
all 10609
imp 10610 89
+ 7204 1483
= 142 10612
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 10611 10617
imp 10618 89
imp 7336 10619
imp 7321 10620
imp 1613 10534
all 10622
spec 10623 142 2097
spec 10621 1 10624
mp 7317 10625 7360
mp 6891 10626 2097
mp 10604 10606 10627
mp 10468 10591 10628
intro 10629
mp 10471 10482 10630
intro 10631
mp 10481 2097 10632
intro 10633
gen 10634
mp 6893 6907 10635
intro 10636
dne 10637
intro 10638
mp 1250 2097 7399
intro 10640
dne 10641
mp 897 10639 10642
intro 10643
mp 1249 2097 2097
intro 10645
intro 10646
mp 1250 2097 10647
intro 10648
dne 10649
mp 1249 10644 10650
intro 10651
mp 1251 2097 2097
intro 10653
intro 10654
mp 1253 2097 10655
intro 10656
dne 10657
mp 1251 10652 10658
intro 10659
mp 1253 2097 9759
intro 10661
dne 10662
mp 1201 10660 10663
intro 10664
mp 1254 10665 2097
mp 10474 2097 10666
intro 10667
gen 10668
mp 1256 2097 10669
intro 10670
dne 10671
mp 10467 2097 10672
intro 10673
gen 10674
mp 1259 2097 10675
intro 10676
dne 10677
intro 10678
gen 10679
gen 10680
mp 1305 10466 10681
intro 10682
= 17 51
spec 7473 51 7526
mp 1232 10685 2097
mp 1201 10686 2097
intro 10687
mp 1234 2097 7533
intro 10689
dne 10690
mp 1232 10688 10691
intro 10692
mp 1220 2097 2097
intro 10694
intro 10695
mp 1234 2097 10696
intro 10697
dne 10698
mp 1220 10693 10699
intro 10700
mp 1235 2097 2097
intro 10702
intro 10703
mp 1237 2097 10704
intro 10705
dne 10706
mp 1235 10701 10707
intro 10708
mp 1237 2097 9759
intro 10710
dne 10711
mp 1201 10709 10712
intro 10713
mp 1238 10714 2097
mp 10684 2097 10715
intro 10716
gen 10717
mp 1240 2097 10718
intro 10719
dne 10720
mp 1081 2097 10721
intro 10722
gen 10723
mp 1243 2097 10724
intro 10725
dne 10726
intro 10727
gen 10728
mp 1246 10683 10729
intro 10730
imp 484 1188
all 10732
all 10733
= 7 6
imp 10735 89
all 10736
imp 10737 89
= 7 183
imp 10739 89
all 10740
imp 10741 89
imp 10742 1188
spec 10733 208 2097
spec 10743 1 10744
mp 10738 10745 4958
gen 10746
intro 10747
all 10743
imp 10733 10749
all 10750
imp 4324 1188
all 10752
ind 10733
mp 4324 4347 2097
mp 112 10755 4352
mp 195 4335 10756
intro 10757
dne 10758
intro 10759
gen 10760
mp 10753 10754 10761
spec 1003 1 2097
imp 10320 951
imp 349 10764
spec 225 51 2097
spec 10765 1 10766
spec 4808 1 4809
mp 112 10768 4352
subst 206 0 1 2097 4914
mp 206 2097 10770
intro 10771
mp 4152 10769 10772
mp 349 10767 10773
refl 51
law 10775
subst 276 51 1 2097 10776
mp 276 2097 10777
intro 10778
mp 10320 10774 10779
mp 951 10763 10780
mp 959 10781 2097
imp 958 1159
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 524 1188
spec 10788 1 2097
mp 484 10789 2097
mp 951 10323 2097
mp 10319 10791 10325
intro 10792
mp 277 10790 10793
imp 598 89
imp 958 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
spec 10798 1 2097
imp 1008 982
imp 4199 10802
spec 1012 1 2097
spec 1011 5 10804
spec 10803 17 10805
mp 388 10806 2097
mp 4199 10807 2097
mp 275 2410 10808
intro 10809
mp 10784 10801 10810
intro 10811
intro 10812
mp 388 2097 2097
intro 10814
intro 10815
mp 1183 2097 10816
intro 10817
dne 10818
mp 388 10813 10819
intro 10820
mp 1183 2097 2412
intro 10822
dne 10823
mp 958 10821 10824
intro 10825
mp 1184 10826 2097
mp 10800 2097 10827
intro 10828
gen 10829
mp 1186 10794 10830
intro 10831
dne 10832
intro 10833
mp 994 2097 3725
intro 10835
dne 10836
mp 484 10834 10837
intro 10838
mp 994 2097 2122
intro 10840
dne 10841
mp 951 10839 10842
intro 10843
mp 995 2097 2097
intro 10845
intro 10846
mp 997 2097 10847
intro 10848
dne 10849
mp 995 10844 10850
intro 10851
mp 997 2097 10816
intro 10853
dne 10854
mp 388 10852 10855
intro 10856
mp 998 10857 2097
mp 10787 2097 10858
intro 10859
gen 10860
mp 1000 10782 10861
intro 10862
dne 10863
mp 1187 2097 10864
intro 10865
imp 92 89
imp 958 10867
imp 10868 89
spec 1185 1 2097
spec 92 1 2097
mp 92 2410 10871
intro 10872
mp 10869 10870 10873
intro 10874
mp 1187 2097 10875
intro 10876
mp 959 10866 10877
intro 10878
dne 10879
mp 1187 2097 10880
intro 10881
* 266 1
= 10883 5
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 1182 10888
imp 10889 89
spec 1185 266 2097
mp 1182 2097 2097
spec 102 266 2097
subst 10887 0 1 4163 10893
mp 10887 10892 10894
intro 10895
mp 10890 10891 10896
intro 10897
mp 1187 2097 10898
intro 10899
mp 207 10882 10900
intro 10901
dne 10902
intro 10903
intro 10904
imp 1902 1188
spec 10906 1 2097
imp 136 201
imp 841 10908
spec 4344 5 4345
spec 10909 17 10910
mp 484 10911 2097
spec 4581 17 4582
mp 687 10913 2097
mp 480 10912 10914
mp 524 10907 10915
intro 10916
gen 10917
mp 10733 10905 10918
intro 10919
gen 10920
intro 10921
gen 10922
mp 10751 10762 10923
mp 10734 10748 10924
mp 1189 10731 10925
intro 10926
= 8 51
imp 10928 89
all 10929
imp 10930 89
imp 1175 89
imp 10931 10932
imp 951 10933
all 10934
+ 1766 1
* 266 266
= 10936 10937
imp 10938 89
all 10939
imp 10940 89
= 10936 1034
imp 10942 89
all 10943
imp 10944 89
imp 219 10932
imp 951 10946
all 10947
imp 10948 1182
imp 10945 10949
imp 1171 10950
spec 1166 266 2097
spec 10951 51 10952
= 2510 266
spec 1169 0 2097
mp 10954 10955 2618
intro 10956
mp 1171 10953 10957
+ 1766 51
= 10959 10937
spec 10939 51 2097
= 10959 1
+ 51 5250
= 1 10937
= 10937 1
* 2185 2185
= 10966 1
+ 2185 2185
spec 2189 2185 2196
* 51 2185
+ 10970 10970
= 10971 1
+ 2185 10970
= 10973 2187
= 10970 1
+ 1020 1020
= 10976 1
+ 51 1020
= 10978 231
refl 10978
law 10980
subst 10979 1020 51 9878 10981
+ 1 1020
= 10976 10983
refl 10976
law 10985
subst 10984 1020 51 9878 10986
subst 10977 10978 2185 10982 10987
* 51 231
+ 1020 55
= 10989 10990
* 51 8
+ 232 55
= 10992 10993
all 10994
spec 74 51 2097
spec 10995 51 10996
spec 10991 51 10997
subst 10975 10976 2185 10988 10998
refl 10973
law 11000
subst 10974 10970 2185 10999 11001
+ 1 10970
= 10971 11003
refl 10971
law 11005
subst 11004 10970 2185 10999 11006
subst 10972 10973 10968 11002 11007
* 2185 1
+ 55 55
= 11009 11010
spec 8372 51 8373
spec 11011 2185 11012
subst 10967 10971 10968 11008 11013
subst 10967 10968 10963 10969 11014
* 2185 266
= 11016 11009
refl 11016
law 11018
subst 11017 266 2185 2215 11019
* 1 266
= 10937 11021
refl 10937
law 11023
subst 11022 266 2185 2215 11024
subst 10965 11016 10966 11020 11025
subst 10965 10966 10963 11015 11026
subst 10964 10937 10963 11027 11024
+ 5250 51
= 11029 1
+ 51 5287
= 11031 231
refl 11031
law 11033
subst 11032 5287 5250 5288 11034
+ 5250 1
+ 51 2187
= 11036 11037
spec 2194 2185 2195
spec 11038 51 11039
subst 11030 11031 10963 11035 11040
= 10959 4147
refl 10959
law 11043
subst 11042 1766 5250 5308 11044
subst 10962 11029 10963 11041 11045
subst 10962 10963 10937 11028 11046
mp 10960 10961 11047
intro 11048
mp 10941 10958 11049
spec 3167 1 3168
spec 3166 51 11051
mp 951 11052 2097
mp 10931 11053 2097
mp 3106 3158 11054
intro 11055
intro 11056
intro 11057
gen 11058
mp 10935 11050 11059
mp 1182 10927 11060
intro 11061
= 1040 142
imp 11063 89
all 11064
imp 11065 89
= 663 1034
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11066 11071
imp 11072 89
imp 11073 123
all 11074
imp 11075 1159
imp 951 11076
all 11077
imp 11078 89
imp 271 11079
imp 11080 89
imp 284 11081
imp 11081 284
imp 11083 89
imp 11082 11084
spec 1157 5 2097
mp 11083 2097 2097
intro 11087
intro 11088
mp 11085 11086 11089
intro 11090
dne 11091
mp 271 2097 2097
imp 384 10795
imp 951 11094
spec 11095 1 2097
mp 951 11096 2097
imp 11073 89
all 11098
spec 1079 17 2097
spec 196 127 2097
* 403 403
+ 11102 1
= 11103 142
imp 11104 89
all 11105
imp 11106 89
= 663 11102
imp 11108 89
all 11109
imp 11110 89
* 662 662
= 2324 11112
imp 11113 89
all 11114
imp 11115 89
+ 11112 1
= 11117 5
imp 11118 89
all 11119
imp 11120 89
imp 11121 3255
imp 11116 11122
= 2355 17
imp 11124 89
all 11125
imp 11126 89
= 2355 5
imp 11128 89
all 11129
imp 11130 89
imp 123 11131
imp 11127 11132
all 11133
* 183 183
spec 140 403 2097
spec 11134 11135 11136
spec 11123 127 11137
mp 11111 11138 2097
= 11103 444
imp 11140 89
all 11141
imp 11142 89
= 11117 1123
imp 11144 89
all 11145
imp 11146 89
= 1124 5
imp 11148 89
all 11149
imp 11150 89
imp 11151 11121
imp 11147 11152
* 664 664
+ 11154 1
= 11155 17
imp 11156 89
all 11157
imp 11158 89
= 11155 5
imp 11160 89
all 11161
imp 11162 89
imp 123 11163
imp 11159 11164
all 11165
* 1 1
spec 140 11135 2097
spec 11166 11167 11168
spec 11153 127 11169
= 11117 69
imp 11171 89
all 11172
imp 11173 89
imp 3245 11174
imp 7145 11175
= 2324 127
imp 11177 89
all 11178
imp 11179 89
+ 6877 1
= 11181 163
imp 11182 89
all 11183
imp 11184 89
imp 123 11185
imp 11180 11186
all 11187
= 2355 127
imp 11189 89
all 11190
imp 11191 89
* 874 17
+ 11193 1
= 11194 163
imp 11195 89
all 11196
imp 11197 89
imp 123 11198
imp 11192 11199
all 11200
all 11201
spec 172 183 2097
spec 11202 1 11203
spec 11188 183 11204
spec 11176 1 11205
imp 136 3245
imp 1096 11207
spec 3258 5 3259
spec 11208 1 11209
mp 4341 11210 2097
= 1040 469
imp 11212 89
all 11213
imp 11214 89
= 2324 1034
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 11215 11220
imp 11221 89
imp 11222 136
spec 11223 1 2097
mp 11073 11224 2097
mp 123 11211 11225
mp 3401 11206 11226
mp 3401 11227 11226
mp 11143 11170 11228
mp 11066 2097 2097
intro 11230
intro 11231
mp 11072 2097 11232
intro 11233
dne 11234
mp 11066 11229 11235
mp 11107 11139 11236
mp 3241 11101 11237
mp 89 2097 11238
intro 11239
gen 11240
mp 11099 11100 11241
intro 11242
dne 11243
intro 11244
mp 1028 3405 11245
mp 219 11097 11246
mp 275 11247 2097
intro 11248
intro 11249
intro 11250
gen 11251
mp 11078 11093 11252
intro 11253
mp 11081 11092 11254
intro 11255
intro 11256
intro 11257
gen 11258
gen 11259
mp 1167 11062 11260
intro 11261
mp 951 2097 2125
imp 1139 89
all 11264
spec 1079 5 2097
imp 3401 959
imp 1570 11267
imp 1008 11268
spec 1091 5 2097
spec 11269 17 11270
mp 4199 11271 2097
mp 271 11272 2097
= 766 183
imp 11274 89
all 11275
imp 11276 89
imp 201 3401
imp 11277 11278
spec 7148 208 7149
spec 11279 17 11280
imp 136 4580
spec 190 5 2097
spec 11282 1 11283
imp 11073 136
spec 11285 1 2097
mp 1139 11286 2097
mp 123 11284 11287
mp 188 11281 11288
imp 11073 1902
spec 1121 17 2097
mp 1570 2097 2097
intro 11292
intro 11293
mp 1576 2097 11294
intro 11295
dne 11296
mp 1570 11291 11297
spec 11290 1 11298
mp 1139 11299 2097
mp 524 11289 11300
mp 841 11273 11301
mp 1577 11302 2097
mp 89 2097 11303
intro 11304
gen 11305
mp 11265 11266 11306
intro 11307
dne 11308
intro 11309
intro 11310
intro 11311
gen 11312
mp 1149 11263 11313
intro 11314
intro 11315
mp 1153 2097 11316
mp 951 10763 2097
mp 959 11318 2097
imp 11222 123
all 11320
imp 11321 10795
imp 951 11322
spec 11323 1 2097
imp 7447 89
spec 987 1 2097
spec 986 17 11326
= 64 17
spec 273 5 2097
* 5 17
= 11330 1
= 1 69
= 70 8296
spec 66 5 2097
spec 11333 1 11334
refl 59
law 11336
subst 11332 59 64 11335 11337
subst 11331 59 17 2097 11338
mp 11328 11329 11339
intro 11340
mp 275 11327 11341
= 0 17
spec 4153 17 4154
spec 4228 17 4233
mp 4226 11345 4235
mp 1570 11346 2097
mp 594 11344 11347
mp 11343 11348 9958
intro 11349
mp 11325 11342 11350
mp 206 11351 10770
intro 11352
mp 4152 10769 11353
mp 349 10767 11354
= 5 17
imp 3401 9444
spec 204 5 2097
spec 11357 17 11358
mp 841 11359 2097
= 70 17
spec 53 5 2097
subst 11361 51 1 10325 11362
subst 11332 59 5 11363 11337
subst 3222 59 17 2097 11364
mp 11356 11360 11365
intro 11366
mp 276 11367 10777
intro 11368
mp 10320 11355 11369
mp 951 11324 11370
= 1124 142
imp 11372 89
all 11373
imp 11374 89
* 127 127
+ 11376 1
= 11377 469
imp 11378 89
all 11379
imp 11380 89
imp 11381 11223
= 1124 613
imp 11383 89
all 11384
imp 11385 89
= 1040 613
imp 11387 89
all 11388
imp 11389 89
= 2355 1034
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11390 11395
imp 11396 89
imp 11397 123
imp 11386 11398
all 11399
spec 1143 127 2097
spec 11400 5 11401
spec 11382 1 11402
+ 453 1
= 11404 142
imp 11405 89
all 11406
imp 11407 89
= 1124 453
imp 11409 89
all 11410
imp 11411 89
* 142 127
= 11377 11413
imp 11414 89
all 11415
imp 11416 89
+ 11413 1
= 11418 5
imp 11419 89
all 11420
imp 11421 89
= 11377 5
imp 11423 89
all 11424
imp 11425 89
imp 11422 11426
imp 11417 11427
* 142 142
+ 11429 1
= 11430 17
imp 11431 89
all 11432
imp 11433 89
= 11430 5
imp 11435 89
all 11436
imp 11437 89
imp 123 11438
imp 11434 11439
all 11440
spec 140 444 2097
spec 11441 69 11442
spec 11428 127 11443
= 25 17
imp 11445 89
all 11446
imp 11447 89
= 128 142
imp 11449 89
all 11450
imp 11451 89
= 11377 8777
imp 11453 89
all 11454
imp 11455 89
imp 136 11456
imp 11452 11457
= 143 469
imp 11459 89
all 11460
imp 11461 89
= 162 8319
imp 11463 89
all 11464
imp 11465 89
imp 123 11466
imp 11462 11467
all 11468
= 3903 127
imp 11470 89
all 11471
imp 11472 89
= 10122 163
imp 11474 89
all 11475
imp 11476 89
imp 123 11477
imp 11473 11478
all 11479
all 11480
spec 172 5 2097
spec 11481 17 11482
spec 11469 5 11483
spec 11458 5 11484
imp 132 89
imp 736 89
imp 11487 468
spec 221 17 2097
spec 11488 5 11489
mp 11486 11490 2097
mp 480 11485 11491
spec 107 5 2097
mp 11448 11492 11493
mp 11412 11444 11494
= 69 127
= 453 1
imp 11497 11422
spec 125 69 2097
spec 11498 127 11499
mp 11496 11500 2097
mp 11408 11495 11501
mp 11375 11403 11502
mp 11073 11503 2097
intro 11504
gen 11505
mp 11075 11371 11506
mp 275 11507 11341
mp 89 2097 11508
intro 11509
all 11285
spec 11323 5 2097
mp 271 11512 2097
= 11377 142
imp 11514 89
all 11515
imp 11516 89
= 11430 469
imp 11518 89
all 11519
imp 11520 89
imp 11222 736
imp 11521 11522
spec 11400 17 11401
spec 11523 1 11524
= 11377 453
imp 11526 89
all 11527
imp 11528 89
= 11430 11413
imp 11530 89
all 11531
imp 11532 89
imp 11422 11438
imp 11533 11534
* 469 469
+ 11536 1
= 11537 17
imp 11538 89
all 11539
imp 11540 89
= 11537 5
imp 11542 89
all 11543
imp 11544 89
imp 123 11545
imp 11541 11546
all 11547
spec 140 1123 2097
spec 11548 69 11549
spec 11535 127 11550
= 143 142
imp 11552 89
all 11553
imp 11554 89
= 11430 8777
imp 11556 89
all 11557
imp 11558 89
imp 736 11559
imp 11555 11560
= 10122 8319
imp 11562 89
all 11563
imp 11564 89
imp 123 11565
imp 10162 11566
all 11567
= 4661 127
imp 11569 89
all 11570
imp 11571 89
= 10101 163
imp 11573 89
all 11574
imp 11575 89
imp 123 11576
imp 11572 11577
all 11578
all 11579
spec 172 17 2097
spec 11580 17 11581
spec 11568 17 11582
spec 11561 5 11583
mp 3237 11584 3392
mp 132 11585 2097
mp 11529 11551 11586
mp 11408 11587 11501
mp 11517 11525 11588
mp 11073 11589 2097
intro 11590
gen 11591
mp 11511 11513 11592
mp 4199 11593 2097
mp 89 2097 11594
intro 11595
mp 215 11510 11596
intro 11597
dne 11598
mp 89 2097 11599
intro 11600
gen 11601
mp 387 2097 11602
intro 11603
dne 11604
intro 11605
mp 484 11606 10837
intro 11607
mp 951 11608 10842
intro 11609
mp 995 11610 10850
intro 11611
mp 388 11612 10855
intro 11613
mp 998 11614 2097
mp 89 2097 11615
intro 11616
gen 11617
mp 1000 11319 11618
intro 11619
dne 11620
intro 11621
dne 11622
intro 11623
mp 1149 2097 2097
intro 11625
intro 11626
mp 1151 2097 11627
intro 11628
dne 11629
mp 1149 11624 11630
intro 11631
mp 1151 2097 2122
intro 11633
dne 11634
mp 951 11632 11635
intro 11636
mp 1152 11637 2097
intro 11638
mp 1154 11317 11639
intro 11640
gen 11641
mp 1158 11262 11642
intro 11643
+ 1034 1
= 11645 127
imp 11646 89
all 11647
imp 11648 89
= 663 11135
imp 11650 89
all 11651
imp 11652 89
+ 11135 1
= 11654 5
imp 11655 89
all 11656
imp 11657 89
imp 11658 3245
imp 11653 11659
* 208 208
spec 3258 11661 3259
spec 11660 17 11662
mp 1136 2097 2097
intro 11664
intro 11665
mp 1138 2097 11666
intro 11667
dne 11668
mp 1136 11663 11669
= 11645 1123
imp 11671 89
all 11672
imp 11673 89
= 11654 11376
imp 11675 89
all 11676
imp 11677 89
imp 11426 11658
imp 11678 11679
= 11103 17
imp 11681 89
all 11682
imp 11683 89
= 11103 5
imp 11685 89
all 11686
imp 11687 89
imp 123 11688
imp 11684 11689
all 11690
spec 140 11661 2097
spec 11691 444 11692
spec 11680 17 11693
= 11654 163
imp 11695 89
all 11696
imp 11697 89
imp 201 11698
imp 841 11699
= 766 142
imp 11701 89
all 11702
imp 11703 89
+ 8976 1
= 11705 8777
imp 11706 89
all 11707
imp 11708 89
imp 123 11709
imp 11704 11710
all 11711
* 662 17
+ 11713 1
= 11714 163
imp 11715 89
all 11716
imp 11717 89
imp 123 11718
imp 1096 11719
all 11720
all 11721
spec 172 208 2097
spec 11722 5 11723
spec 11712 208 11724
spec 11700 5 11725
mp 484 11726 2097
mp 484 11727 2097
mp 11674 11694 11728
mp 1128 11729 2097
mp 11649 11670 11730
mp 3232 3233 11731
intro 11732
mp 993 3228 11733
intro 11734
intro 11735
gen 11736
gen 11737
gen 11738
mp 1144 11644 11739
intro 11740
imp 1139 524
imp 1570 11742
spec 1118 5 2097
spec 11743 1 11744
mp 271 11745 2097
mp 1059 11746 2097
intro 11747
gen 11748
intro 11749
gen 11750
mp 1122 11741 11751
intro 11752
= 1124 17
imp 11754 89
all 11755
imp 11756 89
= 184 1123
imp 11758 89
all 11759
imp 11760 89
= 766 11376
imp 11762 89
all 11763
imp 11764 89
imp 11426 3401
imp 11765 11766
spec 7148 444 7149
spec 11767 5 11768
spec 1114 5 2097
mp 271 11770 2097
mp 11761 11769 11771
= 1124 444
imp 11773 89
all 11774
imp 11775 89
= 11377 1123
imp 11777 89
all 11778
imp 11779 89
imp 11151 11426
imp 11780 11781
spec 11441 11167 11442
spec 11782 5 11783
= 11377 69
imp 11785 89
all 11786
imp 11787 89
imp 136 11788
imp 132 11789
spec 11481 1 11482
spec 170 5 11791
spec 11790 1 11792
mp 123 11793 2097
mp 123 11794 2097
mp 11776 11784 11795
mp 1052 2097 2097
intro 11797
intro 11798
mp 1058 2097 11799
intro 11800
dne 11801
mp 1052 11796 11802
mp 11757 11772 11803
mp 9916 9917 11804
intro 11805
mp 215 6439 11806
intro 11807
intro 11808
gen 11809
gen 11810
mp 1119 11753 11811
intro 11812
+ 233 1
= 11814 444
imp 11815 89
all 11816
imp 11817 89
= 7 233
imp 11819 89
all 11820
imp 11821 89
= 184 6981
imp 11823 89
all 11824
imp 11825 89
+ 6981 1
= 11827 5
imp 11828 89
all 11829
imp 11830 89
imp 11831 201
imp 11826 11832
s 55
spec 4344 11834 4345
spec 11833 11167 11835
= 208 11834
imp 4729 201
spec 125 208 2097
spec 11838 11834 11839
= 1 233
= 233 1
= 233 208
refl 11834
law 11844
subst 11843 55 1 8361 11845
subst 11842 208 4147 4999 11846
subst 11842 4147 231 4983 11847
subst 11841 11834 231 11848 11845
subst 4729 231 11834 11849 5000
mp 11837 11840 11850
mp 11822 11836 11851
= 11827 1123
imp 11853 89
all 11854
imp 11855 89
imp 11151 11831
imp 11856 11857
+ 7475 1
= 11859 17
imp 11860 89
all 11861
imp 11862 89
= 11859 5
imp 11864 89
all 11865
imp 11866 89
imp 123 11867
imp 11863 11868
all 11869
spec 140 11834 2097
spec 11870 11167 11871
spec 11858 11167 11872
= 11827 69
imp 11874 89
all 11875
imp 11876 89
imp 123 11877
imp 345 11878
imp 271 11879
= 11827 163
imp 11881 89
all 11882
imp 11883 89
imp 123 11884
imp 345 11885
imp 1570 11886
all 11887
all 11888
spec 1108 51 2097
spec 11889 1 11890
spec 11888 1 11891
spec 11880 1 11892
mp 951 11893 2097
mp 951 4236 2097
mp 349 11894 11895
spec 107 1 2097
mp 107 11896 11897
mp 11818 11873 11898
= 11167 11167
= 444 1
imp 11901 11151
spec 125 11167 2097
spec 11902 11167 11903
refl 11167
law 11905
mp 11900 11904 11906
mp 1044 11899 11907
mp 11818 11852 11908
intro 11909
gen 11910
mp 1115 11813 11911
intro 11912
= 1098 11713
imp 11914 89
all 11915
imp 11916 89
* 469 127
s 11918
+ 11919 1
= 11920 8840
imp 11921 89
all 11922
imp 11923 89
+ 8840 1
= 11925 5
imp 11926 89
all 11927
imp 11928 89
= 11920 5
imp 11930 89
all 11931
imp 11932 89
imp 11929 11933
imp 11924 11934
* 613 142
s 11936
+ 11937 1
= 11938 17
imp 11939 89
all 11940
imp 11941 89
= 11938 5
imp 11943 89
all 11944
imp 11945 89
imp 123 11946
imp 11942 11947
all 11948
s 163
spec 140 11950 2097
spec 11949 1659 11951
spec 11935 70 11952
+ 161 51
+ 11954 1
= 11955 11713
imp 11956 89
all 11957
imp 11958 89
= 1098 11954
imp 11960 89
all 11961
imp 11962 89
+ 11918 51
= 11920 11964
imp 11965 89
all 11966
imp 11967 89
+ 11964 1
= 11969 5
imp 11970 89
all 11971
imp 11972 89
imp 11973 11933
imp 11968 11974
+ 163 51
spec 11949 11976 11951
spec 11975 1659 11977
= 11950 11976
= 1097 1
imp 11980 11933
spec 125 11950 2097
spec 11981 11976 11982
+ 51 8323
= 1 11954
= 11954 1
+ 8323 51
* 17 142
+ 11988 1
+ 1 11988
= 11989 11990
spec 15 8323 2097
spec 11991 51 11992
= 11954 4147
= 7649 8297
spec 66 127 2097
spec 11995 5 11996
refl 11976
law 11998
subst 11994 163 8323 11997 11999
subst 11986 11987 11984 11993 12000
subst 11985 11976 11984 12001 11999
s 8323
+ 11988 51
= 1 12004
= 12004 1
+ 8323 0
s 12007
+ 11988 0
s 12009
= 12010 208
add0 8323
law 12012
refl 12008
law 12014
subst 12011 12007 8323 12013 12015
addS 8323 0
law 12017
subst 12006 12008 12003 12016 12018
refl 11987
law 12020
subst 12005 11987 12003 12019 12021
= 1097 208
refl 11950
law 12024
subst 12023 163 8323 11997 12025
subst 11980 12003 11987 12022 12026
subst 11980 11987 11984 11993 12027
subst 11980 11984 11976 12002 12028
mp 11979 11983 12029
mp 11963 11978 12030
+ 161 17
+ 12032 1
= 12033 11713
imp 12034 89
all 12035
imp 12036 89
= 11955 12032
imp 12038 89
all 12039
imp 12040 89
+ 11918 127
= 11969 12042
imp 12043 89
all 12044
imp 12045 89
+ 12042 1
= 12047 5
imp 12048 89
all 12049
imp 12050 89
imp 12051 11973
imp 12046 12052
+ 11936 51
+ 12054 1
= 12055 17
imp 12056 89
all 12057
imp 12058 89
= 12055 5
imp 12060 89
all 12061
imp 12062 89
imp 123 12063
imp 12059 12064
all 12065
+ 163 5
spec 140 11976 2097
spec 12066 12067 12068
spec 12053 1659 12069
= 162 161
imp 12071 89
all 12072
imp 12073 89
+ 11918 1
= 12075 11918
imp 12076 89
all 12077
imp 12078 89
+ 11918 5
= 11969 12080
imp 12081 89
all 12082
imp 12083 89
imp 349 12084
imp 12079 12085
+ 11936 1
= 12087 11936
imp 12088 89
all 12089
imp 12090 89
+ 11936 17
+ 12092 1
+ 11936 5
= 12093 12094
imp 12095 89
all 12096
imp 12097 89
imp 123 12098
imp 12091 12099
all 12100
* 620 469
+ 12102 1
= 12103 127
imp 12104 89
all 12105
imp 12106 89
+ 12102 17
+ 12108 1
= 12109 150
imp 12110 89
all 12111
imp 12112 89
imp 123 12113
imp 12107 12114
all 12115
all 12116
spec 159 163 2097
spec 12117 163 12118
spec 12101 51 12119
spec 12086 5 12120
spec 107 163 2097
mp 12074 12121 12122
mp 345 12123 2097
mp 12041 12070 12124
= 12067 1659
= 12032 1
imp 12127 12051
spec 125 12067 2097
spec 12128 1659 12129
+ 5 8323
= 1 11713
= 11713 1
* 2930 5
* 5314 17
= 12135 1
+ 232 163
+ 6980 161
= 12138 1
+ 5 163
+ 17 161
= 12141 25
refl 12140
law 12143
subst 12142 163 8323 11997 12144
+ 1 161
= 12138 12146
spec 56 5 2097
refl 12137
law 12149
subst 12147 232 5 12148 12150
subst 12139 12140 12131 12145 12151
* 5314 1
+ 55 7649
= 12153 12154
spec 8372 127 8373
spec 12155 5 12156
subst 12136 12137 12131 12152 12157
= 11713 8296
refl 1659
law 12160
subst 12159 403 2930 6285 12161
subst 12133 12134 12131 12158 12162
subst 12132 1659 12131 12163 12161
+ 8323 5
spec 11991 5 11992
= 12032 42
refl 12067
law 12168
subst 12167 163 8323 11997 12169
subst 12127 12165 12131 12166 12170
subst 12127 12131 1659 12164 12171
mp 12126 12130 12172
mp 12037 12125 12173
mp 11959 12031 12174
mp 11917 11953 12175
= 2324 142
imp 12177 89
all 12178
imp 12179 89
= 11925 8777
imp 12181 89
all 12182
imp 12183 89
imp 136 12184
imp 12180 12185
= 2355 469
imp 12187 89
all 12188
imp 12189 89
= 11194 8319
imp 12191 89
all 12192
imp 12193 89
imp 123 12194
imp 12190 12195
all 12196
= 3939 127
imp 12198 89
all 12199
imp 12200 89
* 1609 17
+ 12202 1
= 12203 163
imp 12204 89
all 12205
imp 12206 89
imp 123 12207
imp 12201 12208
all 12209
all 12210
spec 172 403 2097
spec 12211 17 12212
spec 12197 5 12213
spec 12186 1 12214
mp 1096 12215 2097
mp 123 12216 2097
mp 11718 12176 12217
intro 12218
intro 12219
intro 12220
gen 12221
gen 12222
gen 12223
gen 12224
mp 1109 11913 12225
intro 12226
imp 10684 89
imp 9444 959
imp 12228 12229
imp 1008 12230
spec 1086 5 2097
spec 12231 1 12232
mp 982 12233 2097
= 51 5
spec 10321 5 10322
mp 271 12236 2097
subst 278 5 51 2097 3025
mp 12235 12237 12238
intro 12239
mp 1082 12234 12240
spec 11357 1 11358
mp 201 12242 2097
mp 202 12241 12243
intro 12244
intro 12245
intro 12246
gen 12247
gen 12248
mp 1092 12227 12249
intro 12250
mp 955 2097 2097
intro 12252
intro 12253
mp 957 2097 12254
intro 12255
dne 12256
spec 954 5 12257
mp 982 12258 2097
mp 1082 12259 2097
mp 119 2097 12260
intro 12261
intro 12262
intro 12263
intro 12264
gen 12265
gen 12266
mp 1087 12251 12267
intro 12268
= 1040 183
imp 12270 89
all 12271
imp 12272 89
= 9156 1034
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 12273 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 1079 12283
all 12284
= 1040 0
imp 12286 89
all 12287
imp 12288 89
= 231 1034
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12289 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
ind 1079
spec 12297 0 2097
mp 1027 12301 2097
intro 12302
mp 12299 12300 12303
= 1040 662
imp 12305 89
all 12306
imp 12307 89
= 1855 1034
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12308 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 1139 12318
spec 1075 5 2097
spec 12319 1 12320
mp 1059 12321 2097
mp 1073 2097 12322
intro 12323
gen 12324
mp 1078 2097 12325
intro 12326
dne 12327
intro 12328
gen 12329
mp 12285 12304 12330
mp 1080 12269 12331
intro 12332
= 11645 183
imp 12334 89
all 12335
imp 12336 89
* 285 285
= 9156 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12337 12343
imp 12344 89
spec 1071 208 2097
* 287 287
= 7 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 11658 12352
imp 12353 89
= 8 11135
imp 12355 89
all 12356
imp 12357 89
= 1034 1
imp 12358 12359
imp 11658 12360
spec 229 11661 2097
spec 12361 6 12362
= 915 5
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12368 3844
spec 1030 6 2097
spec 12369 11661 12370
mp 12278 12371 2097
mp 12337 12363 12372
mp 1056 2097 2097
intro 12374
intro 12375
mp 1058 2097 12376
intro 12377
dne 12378
mp 1056 12373 12379
spec 1047 208 2097
subst 12354 11661 6 12380 12381
mp 12345 12346 12382
intro 12383
mp 1073 2097 12384
intro 12385
spec 1071 1 2097
imp 136 11151
imp 1128 12388
= 11377 17
imp 12390 89
all 12391
imp 12392 89
imp 123 11426
imp 12393 12394
all 12395
spec 140 11167 2097
spec 12396 5 12397
spec 12389 6 12398
mp 1052 12399 11802
mp 6338 12400 6345
mp 12273 2097 12401
mp 12277 12402 2097
intro 12403
mp 12280 12387 12404
intro 12405
mp 1073 2097 12406
intro 12407
mp 12278 12386 12408
intro 12409
dne 12410
intro 12411
gen 12412
gen 12413
mp 1076 12333 12414
intro 12415
spec 107 11167 2097
mp 1044 2097 12417
spec 1038 1 2097
mp 1038 12418 12419
intro 12420
gen 12421
mp 1048 12416 12422
intro 12423
s 11167
+ 1 1
+ 12425 12426
= 12427 11661
spec 1036 12426 2097
+ 5 5
+ 1032 12430
= 12431 1
+ 1 11167
+ 1 12433
+ 51 12434
= 1 1034
* 231 231
* 2190 2190
= 12438 1
+ 231 12433
spec 2194 1 2195
spec 2193 12433 12441
* 1 231
+ 10989 12443
* 51 2190
* 5 2190
+ 12445 12446
= 12447 1
+ 231 12443
+ 2190 12446
= 12450 2191
= 12446 1
+ 52 11167
+ 8432 444
+ 1 444
= 12454 12455
refl 12453
law 12457
subst 12456 52 1 8450 12458
spec 8457 1 8458
subst 12452 12453 12433 12459 12460
refl 12449
law 12462
subst 12451 12443 12433 12461 12463
+ 1 12446
= 12447 12465
= 12445 1
+ 1020 232
= 12468 1
+ 51 55
+ 51 232
= 12471 231
refl 12470
law 12473
subst 12472 55 1 8361 12474
+ 1 232
= 12468 12476
refl 10990
law 12478
subst 12477 1020 51 9878 12479
subst 12469 12470 231 12475 12480
spec 10991 1 10997
subst 12467 10990 231 12481 12482
refl 12444
law 12484
subst 12466 10989 231 12483 12485
subst 12448 12449 12440 12464 12486
spec 8372 1 8373
spec 8371 231 12488
subst 12439 12444 12440 12487 12489
subst 12439 12440 12435 12442 12490
* 231 208
* 2190 6
= 12493 8369
refl 12492
law 12495
subst 12494 208 231 5000 12496
* 1 6
= 1034 12498
refl 11661
law 12500
subst 12499 208 231 5000 12501
subst 12359 12492 12437 12497 12502
subst 12359 12437 12435 12491 12503
subst 12436 11661 12435 12504 12501
+ 51 11167
+ 12506 12426
+ 51 444
+ 12508 12430
= 12509 1
+ 11167 12426
+ 51 12511
+ 444 12430
+ 51 12513
= 12514 231
= 12513 1
+ 11167 1
+ 1 12517
+ 444 5
+ 5 12519
= 12520 8
= 1040 12455
spec 15 11167 2097
spec 12522 1 12523
refl 12518
law 12525
subst 12521 12517 12433 12524 12526
+ 444 8
+ 5 1040
= 12528 12529
+ 1123 8
+ 5 1124
= 12531 12532
all 12533
spec 34 11167 2097
spec 12534 1 12535
spec 12530 1 12536
subst 12516 12518 12434 12527 12537
refl 12512
law 12539
subst 12515 12511 12434 12538 12540
+ 12508 1
+ 51 1040
= 12542 12543
spec 2194 11167 2195
spec 12544 12426 12545
subst 12510 12512 12435 12541 12546
+ 1 12430
= 12431 12548
= 1032 1
+ 11167 51
spec 12522 51 12523
+ 444 51
= 1 12553
= 12553 1
+ 11167 0
s 12556
+ 444 0
s 12558
= 12559 208
add0 11167
law 12561
refl 12557
law 12563
subst 12560 12556 11167 12562 12564
addS 11167 0
law 12566
subst 12555 12557 12425 12565 12567
refl 12551
law 12569
subst 12554 12551 12425 12568 12570
subst 12550 12551 12506 12552 12571
refl 12427
law 12573
subst 12549 12425 12506 12572 12574
subst 12432 12507 12435 12547 12575
subst 12432 12435 11661 12505 12576
mp 12428 12429 12577
intro 12578
gen 12579
mp 1039 12424 12580
intro 12581
imp 219 89
spec 660 1 2097
spec 659 5 12584
mp 12583 12585 2097
mp 201 2097 12586
intro 12587
dne 12588
intro 12589
gen 12590
gen 12591
mp 1031 12582 12592
intro 12593
+ 1014 0
= 12595 0
spec 1017 0 2097
= 12595 1
+ 0 0
add0 0
law 12600
= 12595 2612
mul0 0
law 12603
refl 12595
law 12605
subst 12602 1014 0 12604 12606
subst 12598 12599 0 12601 12607
mp 12596 12597 12608
intro 12609
mp 1019 2097 12610
= 2202 1020
spec 1022 0 2097
= 2202 1
= 1 1020
refl 1020
law 12616
subst 12615 1020 51 9878 12617
subst 12614 51 1020 12618 2206
mp 12612 12613 12619
intro 12620
mp 1024 12611 12621
intro 12622
mp 1027 12594 12623
intro 12624
* 142 59
= 12626 17
spec 9950 59 2097
* 469 69
= 12629 1
* 8777 1
* 10121 5
= 12632 1
= 12632 64
refl 12631
law 12635
subst 12634 8777 127 2097 12636
subst 12633 358 17 2097 12637
= 1 12632
* 10121 1
* 469 70
= 12640 12641
* 10167 1
* 613 59
= 12643 12644
all 12645
spec 86 142 2097
spec 12646 5 12647
spec 12642 1 12648
subst 12639 12631 12626 12649 12636
subst 12630 12631 17 12638 12650
mp 12627 12628 12651
intro 12652
mp 9952 2097 12653
intro 12654
gen 12655
mp 361 2097 12656
intro 12657
dne 12658
mp 7653 2097 12659
intro 12660
gen 12661
mp 361 2097 12662
intro 12663
dne 12664
intro 12665
intro 12666
gen 12667
gen 12668
gen 12669
mp 1013 12625 12670
intro 12671
spec 971 1 2097
mp 951 12673 2097
mp 959 12674 2097
imp 524 89
imp 951 12676
imp 12677 89
imp 12678 89
imp 275 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
spec 12682 1 2097
spec 986 5 11326
mp 388 12686 2097
spec 4153 5 4154
spec 4228 5 4233
mp 4226 12689 4235
mp 271 12690 2097
mp 345 12688 12691
mp 4801 12692 10358
intro 12693
mp 984 12687 12694
mp 206 12695 10770
intro 12696
mp 4152 10769 12697
mp 349 10767 12698
mp 10320 12699 10779
mp 951 2097 12700
spec 225 1 2097
spec 224 5 12702
mp 984 10353 12694
mp 219 12703 12704
mp 960 12705 2097
mp 484 12701 12706
intro 12707
mp 995 10814 12708
intro 12709
mp 998 12685 12710
intro 12711
intro 12712
mp 960 2097 2097
intro 12714
intro 12715
mp 962 2097 12716
intro 12717
dne 12718
mp 960 12713 12719
intro 12720
mp 277 2097 2097
intro 12722
intro 12723
mp 962 2097 12724
intro 12725
dne 12726
mp 277 12721 12727
intro 12728
mp 963 2097 2097
intro 12730
intro 12731
mp 965 2097 12732
intro 12733
dne 12734
mp 963 12729 12735
intro 12736
mp 965 2097 10816
intro 12738
dne 12739
mp 388 12737 12740
intro 12741
mp 966 12742 2097
mp 12684 2097 12743
intro 12744
gen 12745
mp 968 12675 12746
intro 12747
dne 12748
intro 12749
intro 12750
gen 12751
mp 1004 12672 12752
intro 12753
+ 163 1
= 12755 17
imp 12756 89
all 12757
imp 12758 89
= 128 163
imp 12760 89
all 12761
imp 12762 89
= 143 161
imp 12764 89
all 12765
imp 12766 89
= 162 5
imp 12768 89
all 12769
imp 12770 89
imp 12771 736
imp 12767 12772
spec 5932 70 5933
spec 12773 5 12774
= 143 8777
imp 12776 89
all 12777
imp 12778 89
imp 349 12779
spec 379 17 2097
spec 12780 1 12781
mp 349 12782 10773
mp 12763 12775 12783
= 163 1
imp 12785 12771
spec 125 70 2097
spec 12786 5 12787
mp 979 12788 2097
mp 12759 12784 12789
intro 12790
* 17 0
mul0 17
law 12793
= 163 358
refl 70
law 12796
subst 12795 1 0 2097 12797
subst 12785 12792 0 12794 12798
= 1 163
subst 12800 70 5 2097 12797
subst 3222 70 0 12799 12801
mp 983 2097 12802
intro 12803
mp 207 12791 12804
mp 132 2097 12805
intro 12806
gen 12807
mp 981 2097 12808
intro 12809
dne 12810
intro 12811
intro 12812
gen 12813
gen 12814
mp 992 12754 12815
intro 12816
mp 206 2097 10381
intro 12818
intro 12819
intro 12820
gen 12821
gen 12822
mp 988 12817 12823
intro 12824
spec 49 1 2097
* 0 5
= 1 12827
refl 48
law 12829
subst 12828 48 5 2097 12830
subst 3222 48 0 12826 12831
mp 983 2097 12832
intro 12833
gen 12834
mp 975 2097 12835
intro 12836
dne 12837
intro 12838
gen 12839
mp 978 12825 12840
intro 12841
imp 278 89
imp 12843 89
imp 277 12844
imp 12845 89
imp 12846 89
imp 275 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
spec 12850 1 2097
mp 960 12722 2097
intro 12854
mp 963 10814 12855
intro 12856
mp 966 12853 12857
intro 12858
mp 12852 2097 12859
intro 12860
dne 12861
intro 12862
intro 12863
gen 12864
mp 955 2120 12865
intro 12866
mp 958 2097 12867
intro 12868
dne 12869
intro 12870
intro 12871
gen 12872
mp 972 12842 12873
intro 12874
imp 909 89
all 12876
imp 12877 89
imp 946 12878
all 12879
all 6392
imp 12881 89
ind 946
spec 6392 0 2097
mp 336 12884 2097
intro 12885
mp 12882 12883 12886
imp 1644 89
all 12888
imp 12889 89
spec 12888 1 2097
imp 1579 1644
imp 1566 12892
spec 912 5 2097
spec 12893 1 12894
mp 873 12895 2097
mp 304 12896 2097
mp 909 12891 12897
intro 12898
mp 12890 2097 12899
intro 12900
spec 12888 208 2097
mp 939 12902 3901
intro 12903
mp 12890 2097 12904
intro 12905
mp 304 12901 12906
intro 12907
dne 12908
mp 12890 2097 12909
intro 12910
gen 12911
mp 945 2097 12912
intro 12913
dne 12914
intro 12915
gen 12916
mp 12880 12887 12917
mp 947 12875 12918
intro 12919
= 1772 3350
imp 12921 89
all 12922
imp 12923 89
+ 3355 664
= 17 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 12924 12930
imp 12931 89
imp 12932 89
imp 3348 12933
imp 12934 89
imp 12935 89
imp 246 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12932 8955
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
spec 8975 183 9001
= 3263 3442
imp 12953 89
all 12954
imp 12955 89
+ 3447 874
= 17 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 12964 89
imp 3439 12965
imp 12966 89
imp 12967 89
imp 246 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
= 3813 4471
imp 12977 89
all 12978
imp 12979 89
+ 4476 1609
= 17 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 12980 12986
imp 12987 89
imp 12988 89
imp 4469 12989
imp 12990 89
imp 12991 89
imp 246 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 4511 12932
imp 4513 4402
imp 13002 89
imp 13001 13003
imp 13004 89
= 127 239
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 237 13010
imp 13011 89
= 469 295
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 293 13017
imp 13018 89
imp 284 13019
= 469 309
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 308 13025
imp 13026 89
imp 304 13027
imp 13028 89
imp 13020 13029
imp 13030 89
imp 6900 13031
imp 3436 13032
all 13033
all 13034
= 127 12957
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 12956 13040
imp 13041 89
imp 13042 89
imp 13035 13043
imp 13044 89
imp 13045 89
imp 13012 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
spec 12998 5 2097
spec 13049 1 2097
= 231 7475
imp 13054 89
all 13055
imp 13056 89
+ 7480 0
= 142 13058
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 13057 13063
imp 13064 89
spec 9132 0 9133
mp 9111 13066 9135
mp 13065 13067 2097
mp 246 2097 13068
= 286 9142
imp 13070 89
all 13071
imp 13072 89
+ 9147 6
= 613 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 13073 13079
imp 13080 89
spec 9196 208 9200
mp 9160 13082 9209
imp 284 13081
= 7 9142
imp 13085 89
all 13086
imp 13087 89
+ 9147 5
= 613 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13088 13094
imp 13095 89
imp 304 13096
imp 13097 89
imp 13084 13098
= 286 9166
imp 13100 89
all 13101
imp 13102 89
+ 9171 6
= 620 13104
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 13103 13109
imp 13110 89
imp 1577 13111
imp 1579 9179
imp 13113 89
imp 13112 13114
imp 13115 89
imp 9229 13116
imp 9214 13117
= 286 9246
imp 13119 89
all 13120
imp 13121 89
+ 9251 6
= 791 13123
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 13122 13128
imp 13129 89
imp 284 13130
= 7 9246
imp 13132 89
all 13133
imp 13134 89
+ 9251 5
= 791 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13135 13141
imp 13142 89
imp 304 13143
imp 13144 89
imp 13131 13145
imp 13146 89
imp 800 13147
imp 4006 13148
all 13149
spec 13150 5 2097
spec 13118 1 13151
mp 1479 13152 2097
mp 8950 13153 9436
mp 13084 2097 2097
intro 13155
intro 13156
mp 13099 13154 13157
intro 13158
dne 13159
mp 284 13160 2097
mp 13081 13083 13161
intro 13162
mp 303 2097 13163
spec 9196 1 9200
mp 9160 13165 9209
mp 13097 2097 2097
intro 13167
intro 13168
mp 13099 13154 13169
intro 13170
dne 13171
mp 304 13172 2097
mp 13096 13166 13173
intro 13174
mp 317 13164 13175
intro 13176
intro 13177
mp 1479 13178 9452
mp 320 2097 13179
intro 13180
= 9156 9460
imp 13182 89
all 13183
imp 13184 89
+ 9465 183
= 469 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13185 13191
imp 13192 89
imp 958 13193
= 184 9460
imp 13195 89
all 13196
imp 13197 89
+ 9465 17
= 469 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 13198 13204
imp 13205 89
imp 959 13206
imp 13207 89
imp 13194 13208
imp 13209 89
= 267 824
imp 13211 89
all 13212
imp 13213 89
= 59 4002
imp 13215 89
all 13216
imp 13217 89
= 1 824
imp 277 13219
imp 13218 13220
all 13221
imp 13222 89
imp 13214 13223
imp 13224 89
= 286 9478
imp 13226 89
all 13227
imp 13228 89
+ 9483 6
= 469 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13229 13235
imp 13236 89
imp 13225 13237
imp 13225 89
= 7 9478
imp 13240 89
all 13241
imp 13242 89
+ 9483 5
= 469 13244
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 13243 13249
imp 13250 89
imp 13239 13251
imp 13252 89
imp 13238 13253
imp 13254 89
subst 13255 613 1 9681 2097
subst 13210 620 5 9474 13256
mp 320 2097 13257
intro 13258
mp 9140 13181 13259
intro 13260
dne 13261
intro 13262
intro 13263
gen 13264
gen 13265
mp 3348 2097 13266
mp 12932 13267 2097
intro 13268
mp 12935 13069 13269
intro 13270
mp 12938 13053 13271
intro 13272
mp 13051 13052 13273
intro 13274
intro 13275
intro 2097
mp 13001 2097 13277
mp 4511 2097 2097
intro 13279
dne 13280
intro 13281
mp 13002 13278 13282
intro 13283
mp 13005 13276 13284
intro 13285
mp 12945 2097 9705
intro 13287
dne 13288
mp 8954 13286 13289
intro 13290
mp 12932 2097 2097
intro 13292
intro 13293
mp 12945 2097 13294
intro 13295
dne 13296
mp 12932 13291 13297
intro 13298
mp 12946 13299 2097
mp 13000 2097 13300
intro 13301
gen 13302
mp 12948 2097 13303
intro 13304
dne 13305
mp 12976 2097 13306
intro 13307
gen 13308
mp 12951 12952 13309
intro 13310
dne 13311
intro 13312
mp 863 2097 9735
intro 13314
dne 13315
mp 780 13313 13316
intro 13317
mp 861 2097 2097
intro 13319
intro 13320
mp 863 2097 13321
intro 13322
dne 13323
mp 861 13318 13324
intro 13325
mp 864 2097 2097
intro 13327
intro 13328
mp 866 2097 13329
intro 13330
dne 13331
mp 864 13326 13332
intro 13333
mp 866 2097 7423
intro 13335
dne 13336
mp 246 13334 13337
intro 13338
mp 867 13339 2097
mp 12944 2097 13340
intro 13341
gen 13342
mp 869 2097 13343
intro 13344
dne 13345
mp 3876 2097 13346
intro 13347
gen 13348
mp 872 2097 13349
intro 13350
dne 13351
intro 13352
intro 13353
gen 13354
gen 13355
mp 943 12920 13356
intro 13357
imp 4402 8955
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
spec 8975 17 9001
= 2355 3442
imp 13367 89
all 13368
imp 13369 89
+ 3447 613
= 17 13371
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
imp 13370 13376
imp 13377 89
imp 13378 89
imp 3439 13379
imp 13380 89
imp 13381 89
imp 246 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
= 3939 4471
imp 13391 89
all 13392
imp 13393 89
+ 4476 620
= 17 13395
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 13394 13400
imp 13401 89
imp 13402 89
imp 4469 13403
imp 13404 89
imp 13405 89
imp 246 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
= 127 13371
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13370 13419
imp 13420 89
imp 13421 89
imp 13035 13422
imp 13423 89
imp 13424 89
imp 13012 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
spec 13412 5 2097
spec 13428 1 2097
mp 4402 13267 2097
intro 13433
mp 4405 13069 13434
intro 13435
mp 4408 13432 13436
intro 13437
mp 13430 13431 13438
intro 13439
intro 13440
mp 13001 2097 13282
mp 13002 13442 13277
intro 13443
mp 13005 13441 13444
intro 13445
mp 13359 2097 9705
intro 13447
dne 13448
mp 8954 13446 13449
intro 13450
mp 4402 2097 2097
intro 13452
intro 13453
mp 13359 2097 13454
intro 13455
dne 13456
mp 4402 13451 13457
intro 13458
mp 13360 13459 2097
mp 13414 2097 13460
intro 13461
gen 13462
mp 13362 2097 13463
intro 13464
dne 13465
mp 13390 2097 13466
intro 13467
gen 13468
mp 13365 13366 13469
intro 13470
dne 13471
intro 13472
mp 780 13473 13316
intro 13474
mp 861 13475 13324
intro 13476
mp 864 13477 13332
intro 13478
mp 246 13479 13337
intro 13480
mp 867 13481 2097
mp 4414 2097 13482
intro 13483
gen 13484
mp 869 2097 13485
intro 13486
dne 13487
mp 3313 2097 13488
intro 13489
gen 13490
mp 872 2097 13491
intro 13492
dne 13493
intro 13494
intro 13495
gen 13496
gen 13497
mp 913 13358 13498
intro 13499
* 403 620
s 13501
= 7 13502
imp 13503 89
all 13504
imp 13505 89
* 1 13502
+ 13507 5
= 791 13508
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 13506 13513
imp 13514 89
imp 13515 89
all 13516
imp 833 89
all 13518
imp 13519 89
= 4002 258
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 256 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
all 13530
spec 440 613 2097
spec 13531 469 13532
spec 13520 5 13533
= 184 13502
imp 13535 89
all 13536
imp 13537 89
+ 13507 17
= 791 13539
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13538 13544
imp 13545 89
* 662 791
s 13547
= 7 13548
imp 13549 89
all 13550
imp 13551 89
* 1 13548
+ 13553 5
= 824 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13552 13559
imp 13560 89
* 662 613
s 13562
= 184 13563
imp 13564 89
all 13565
imp 13566 89
* 1 13563
+ 13568 17
= 620 13569
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 13567 13574
imp 13575 89
= 7 13563
imp 13577 89
all 13578
imp 13579 89
+ 13568 5
= 620 13581
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 13580 13586
imp 13587 89
imp 13588 119
imp 13576 13589
* 664 620
s 13591
= 184 13592
imp 13593 89
all 13594
imp 13595 89
* 1 13592
+ 13597 17
= 791 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13596 13603
imp 13604 89
= 7 13592
imp 13606 89
all 13607
imp 13608 89
+ 13597 5
= 791 13610
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 13609 13615
imp 13616 89
imp 13617 119
imp 13605 13618
all 13619
* 403 791
s 13621
= 184 13622
imp 13623 89
all 13624
imp 13625 89
* 1 13622
+ 13627 17
= 824 13628
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 13626 13633
imp 13634 89
= 7 13622
imp 13636 89
all 13637
imp 13638 89
+ 13627 5
= 824 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13639 13645
imp 13646 89
imp 13647 119
imp 13635 13648
all 13649
all 13650
= 4002 563
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 561 13656
imp 13657 89
= 4002 718
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 717 13663
imp 13664 89
imp 13665 119
imp 13658 13666
all 13667
all 13668
all 13669
spec 731 469 2097
spec 13670 142 13671
spec 13651 17 13672
spec 13620 1 13673
spec 13590 5 13674
= 663 469
imp 13676 89
all 13677
imp 13678 89
imp 13561 13588
imp 13679 13680
imp 784 9302
all 13682
spec 13683 17 2097
spec 13681 1 13684
mp 11704 13685 2097
mp 13515 13686 2097
mp 7054 13675 13687
mp 7268 13688 2097
subst 13561 1 5 13689 2097
mp 13546 2097 13690
intro 13691
gen 13692
mp 13517 13534 13693
intro 13694
dne 13695
intro 13696
intro 13697
intro 13698
gen 13699
gen 13700
gen 13701
gen 13702
gen 13703
gen 13704
gen 13705
mp 858 13500 13706
intro 13707
imp 468 388
imp 349 13709
all 13710
+ 469 17
+ 13712 1
= 13713 5
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13711 13718
imp 13719 89
imp 13720 89
imp 349 13721
imp 13722 89
imp 13723 89
all 13724
+ 613 127
+ 13726 1
= 13727 5
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 391 13732
imp 13733 89
imp 13734 89
imp 349 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
spec 401 128 2097
spec 13740 5 13741
imp 833 265
imp 1264 13743
all 13744
all 13745
imp 13746 89
imp 1415 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 800 751
imp 784 13756
all 13757
all 13758
imp 13759 89
all 13760
imp 1954 388
imp 349 13762
all 13763
imp 833 751
imp 1264 13765
all 13766
all 13767
imp 13768 89
all 13769
imp 13770 89
imp 4665 13771
imp 13764 13772
imp 349 13773
= 7126 5
imp 13775 89
all 13776
imp 13777 89
imp 9301 751
imp 612 13779
all 13780
all 13781
imp 13782 89
all 13783
imp 13784 89
imp 13778 13785
imp 391 13786
imp 349 13787
all 13788
= 5144 622
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 619 13794
imp 13795 89
imp 13796 751
imp 612 13797
all 13798
all 13799
imp 13800 89
all 13801
imp 13802 89
imp 7139 13803
imp 391 13804
imp 349 13805
all 13806
all 13807
spec 764 142 2097
spec 13808 127 13809
spec 13789 17 13810
spec 13774 1 13811
mp 349 13812 2097
mp 13711 13813 2097
= 3903 13712
imp 13815 89
all 13816
imp 13817 89
= 4661 13726
imp 13819 89
all 13820
imp 13821 89
imp 13731 4665
imp 13822 13823
= 7126 17
imp 13825 89
all 13826
imp 13827 89
imp 123 13778
imp 13828 13829
all 13830
spec 140 142 2097
spec 13831 8347 13832
spec 13824 1 13833
= 8347 8347
spec 13816 5 2097
refl 8347
law 13837
mp 13835 13836 13838
intro 13839
mp 13818 13834 13840
mp 13717 13841 2097
mp 3907 13814 13842
imp 9301 265
imp 1479 13844
all 13845
all 13846
imp 13847 89
imp 5853 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
= 663 8841
imp 13857 89
all 13858
imp 13859 89
* 1 8841
+ 13861 142
= 5 13862
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
imp 13860 13867
imp 13868 89
= 142 8943
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 8941 13874
imp 13875 89
= 127 8943
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 8941 13881
imp 13882 89
imp 13876 13883
imp 1264 13884
all 13885
all 13886
imp 13887 89
imp 13869 13888
imp 13889 89
imp 13890 89
all 13891
imp 1954 275
imp 349 13893
all 13894
imp 3556 598
imp 349 13896
all 13897
* 874 142
s 13899
= 184 13900
imp 13901 89
all 13902
imp 13903 89
* 1 13900
+ 13905 17
= 5 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13904 13911
imp 13912 89
= 469 622
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 619 13918
imp 13919 89
imp 13920 636
imp 1479 13921
all 13922
all 13923
imp 13924 89
imp 13913 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 384 13930
imp 13898 13931
imp 594 13932
imp 384 473
imp 349 13934
all 13935
= 5 7261
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 7260 13941
imp 13942 89
= 613 793
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 790 13948
imp 13949 89
= 127 793
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 790 13955
imp 13956 89
imp 13950 13957
imp 612 13958
all 13959
all 13960
imp 13961 89
imp 13943 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 468 13967
imp 13936 13968
imp 464 13969
all 13970
spec 652 1 2097
spec 651 5 13972
spec 13971 127 13973
spec 13933 17 13974
mp 345 13975 2097
mp 13895 13976 2097
= 13727 17
imp 13978 89
all 13979
imp 13980 89
= 128 13726
imp 13982 89
all 13983
imp 13984 89
+ 620 142
= 143 13986
imp 13987 89
all 13988
imp 13989 89
+ 13986 1
= 13991 5
imp 13992 89
all 13993
imp 13994 89
imp 13995 736
imp 13990 13996
spec 5932 13712 5933
spec 13997 5 13998
+ 17 469
= 14000 13712
spec 13983 469 2097
spec 2228 469 2229
mp 14001 14002 14003
intro 14004
mp 13985 13999 14005
mp 13981 14006 2097
mp 132 13977 14007
imp 9324 265
imp 3969 14009
all 14010
all 14011
imp 14012 89
imp 5106 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
spec 14019 1 2097
imp 833 13883
imp 1264 14023
all 14024
all 14025
imp 14026 89
imp 13869 14027
imp 14028 89
spec 13851 17 2097
mp 13869 2097 2097
= 469 9222
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 9220 14036
imp 14037 89
= 142 9222
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 9220 14043
imp 14044 89
imp 14038 14045
imp 7134 14046
= 469 793
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 790 14052
imp 14053 89
imp 13950 14054
imp 3969 14055
all 14056
spec 14057 5 2097
spec 14047 1 14058
mp 1264 14059 2097
* 403 824
s 14061
= 7 14062
imp 14063 89
all 14064
imp 14065 89
* 1 14062
+ 14067 5
= 4002 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14066 14073
imp 14074 89
imp 14075 14038
imp 7134 14076
imp 9324 13950
imp 3969 14078
all 14079
spec 14080 5 2097
spec 14077 1 14081
mp 1264 14082 2097
mp 833 14083 2097
mp 13876 14060 14084
intro 14085
intro 14086
gen 14087
gen 14088
mp 14026 14031 14089
intro 14090
mp 14029 14030 14091
intro 14092
mp 13853 14022 14093
intro 14094
intro 14095
mp 13887 2097 2097
intro 14097
intro 14098
mp 13889 2097 14099
intro 14100
dne 14101
mp 13887 14096 14102
intro 14103
intro 14031
intro 14105
mp 13889 2097 14106
intro 14107
dne 14108
mp 13869 14104 14109
intro 14110
mp 13890 14111 2097
mp 14021 2097 14112
intro 14113
gen 14114
mp 13892 14008 14115
intro 14116
dne 14117
mp 13856 2097 14118
intro 14119
gen 14120
mp 13761 13843 14121
intro 14122
dne 14123
intro 14124
mp 13717 2097 2097
intro 14126
intro 14127
mp 13719 2097 14128
intro 14129
dne 14130
mp 13717 14125 14131
intro 14132
mp 13711 2097 2097
intro 14134
intro 14135
mp 13719 2097 14136
intro 14137
dne 14138
mp 13711 14133 14139
intro 14140
mp 13720 2097 2097
intro 14142
intro 14143
mp 13722 2097 14144
intro 14145
dne 14146
mp 13720 14141 14147
intro 14148
mp 349 2097 2097
intro 14150
intro 14151
mp 13722 2097 14152
intro 14153
dne 14154
mp 349 14149 14155
intro 14156
mp 13723 14157 2097
mp 13755 2097 14158
intro 14159
gen 14160
mp 13725 13742 14161
intro 14162
dne 14163
gen 14164
gen 14165
gen 14166
gen 14167
mp 817 13708 14168
intro 14169
= 184 142
imp 14171 89
all 14172
imp 14173 89
imp 800 13883
imp 14174 14175
all 14176
all 14177
imp 14178 89
all 14179
imp 14180 89
imp 384 14181
all 14182
spec 14182 5 2097
mp 11448 14184 11493
intro 14185
= 184 662
imp 14187 89
all 14188
imp 14189 89
imp 14190 14175
all 14191
all 14192
imp 14193 89
all 14194
imp 14195 89
imp 524 14196
imp 14182 14197
all 14198
imp 250 752
all 14200
all 14201
imp 14202 89
all 14203
imp 14204 89
imp 4806 14205
ind 14182
= 0 258
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 256 14212
imp 14213 89
imp 8950 14214
imp 250 14215
all 14216
all 14217
spec 14203 0 2097
mp 14218 14219 9934
intro 14220
intro 14221
mp 14206 14207 14222
mp 384 2097 2097
imp 833 636
imp 1851 14225
all 14226
all 14227
imp 14228 89
all 14229
imp 14230 89
imp 9229 89
all 14232
imp 800 89
all 14234
imp 14235 89
= 824 258
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 256 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
all 14246
spec 440 469 2097
spec 14247 142 14248
spec 14236 5 14249
imp 9301 13957
imp 878 14251
all 14252
all 14253
imp 14254 89
all 14255
imp 14256 89
* 662 469
s 14258
= 184 14259
imp 14260 89
all 14261
imp 14262 89
* 1 14259
+ 14264 17
= 5 14265
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 14263 14270
imp 14271 89
imp 14054 13957
imp 784 14273
all 14274
all 14275
imp 14276 89
imp 14272 14277
imp 14278 89
imp 14279 89
all 14280
imp 1954 4446
imp 349 14282
all 14283
* 664 613
s 14285
= 184 14286
imp 14287 89
all 14288
imp 14289 89
* 1 14286
+ 14291 17
= 5 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14290 14297
imp 14298 89
= 613 826
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 823 14304
imp 14305 89
= 127 826
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 823 14311
imp 14312 89
imp 14306 14313
imp 1264 14314
all 14315
all 14316
imp 14317 89
imp 14299 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 1954 14323
imp 14284 14324
imp 7687 14325
= 231 613
imp 14327 89
all 14328
imp 14329 89
imp 384 4504
imp 349 14331
all 14332
= 5 13539
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
imp 13538 14338
imp 14339 89
= 620 9294
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 9292 14345
imp 14346 89
= 127 9294
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 9292 14352
imp 14353 89
imp 14347 14354
imp 612 14355
all 14356
all 14357
imp 14358 89
imp 14340 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 3556 14364
imp 14333 14365
imp 14330 14366
all 14367
= 791 622
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 619 14373
imp 14374 89
imp 14375 636
imp 612 14376
all 14377
all 14378
imp 14379 89
imp 608 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 384 14385
imp 601 14386
imp 594 14387
all 14388
all 14389
spec 652 5 2097
spec 14390 127 14391
spec 14368 17 14392
spec 14326 1 14393
mp 464 14394 2097
imp 6470 4446
imp 349 14396
spec 14397 1 2097
mp 349 14398 2097
= 143 613
imp 14400 89
all 14401
imp 14402 89
= 25 469
imp 14404 89
all 14405
imp 14406 89
imp 3907 123
imp 14407 14408
spec 139 127 3037
spec 14409 469 14410
mp 468 14411 2097
mp 14403 14412 2097
mp 3556 14399 14413
intro 14414
intro 14415
gen 14416
mp 476 14395 14417
= 7126 142
imp 14419 89
all 14420
imp 14421 89
imp 7139 123
imp 9443 14423
spec 139 613 3037
spec 14424 127 14425
* 662 620
s 14427
= 7 14428
imp 14429 89
all 14430
imp 14431 89
* 1 14428
+ 14433 5
= 791 14434
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 14432 14439
imp 14440 89
= 8 791
imp 14442 89
all 14443
imp 14444 89
imp 14441 14445
= 8 824
imp 14447 89
all 14448
imp 14449 89
imp 833 14450
all 14451
= 8 4002
imp 14453 89
all 14454
imp 14455 89
imp 13527 14456
all 14457
all 14458
spec 657 613 2097
spec 14459 469 14460
spec 14452 17 14461
spec 14446 1 14462
mp 9229 14463 2097
mp 6470 14426 14464
mp 14422 14465 2097
mp 468 14418 14466
imp 9324 14313
imp 1613 14468
all 14469
all 14470
imp 14471 89
all 14472
imp 14473 89
spec 14472 1 2097
= 5 469
imp 14476 89
= 766 620
imp 14478 89
all 14479
imp 14480 89
= 613 13640
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 13639 14486
imp 14487 89
= 142 13640
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 13639 14493
imp 14494 89
imp 14488 14495
imp 14481 14496
= 469 9294
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 9292 14502
imp 14503 89
imp 14347 14504
imp 1479 14505
all 14506
spec 14507 5 2097
spec 14497 1 14508
mp 784 14509 2097
* 403 4002
s 14511
= 7 14512
imp 14513 89
all 14514
imp 14515 89
* 1 14512
+ 14517 5
= 5144 14518
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 14516 14523
imp 14524 89
imp 14525 14488
imp 14481 14526
imp 9348 14347
imp 1479 14528
all 14529
spec 14530 5 2097
spec 14527 1 14531
mp 784 14532 2097
mp 9301 14533 2097
mp 14054 14510 14534
intro 14535
spec 9446 469 9447
spec 4581 469 4582
mp 878 14538 2097
mp 6496 14537 14539
mp 14477 14540 2097
mp 784 14536 14541
mp 13957 2097 14542
intro 14543
* 6 791
s 14545
= 184 14546
imp 14547 89
all 14548
imp 14549 89
* 1 14546
+ 14551 17
= 142 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14550 14557
imp 14558 89
subst 278 5 469 2097 3025
* 874 824
s 14561
= 7 14562
imp 14563 89
all 14564
imp 14565 89
* 1 14562
+ 14567 5
= 4002 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14566 14573
imp 14574 89
* 1609 791
s 14576
= 7 14577
imp 14578 89
all 14579
imp 14580 89
* 1 14577
+ 14582 5
= 142 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14581 14588
imp 14589 89
= 663 14562
imp 14591 89
all 14592
imp 14593 89
+ 14567 142
= 4002 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14594 14600
imp 14601 89
* 1609 4002
s 14603
= 2324 14604
imp 14605 89
all 14606
imp 14607 89
* 1 14604
+ 14609 469
= 5144 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14608 14615
imp 14616 89
= 7 14604
imp 14618 89
all 14619
imp 14620 89
+ 14609 5
= 5144 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14621 14627
imp 14628 89
imp 14629 6701
imp 14617 14630
* 3341 5144
s 14632
= 184 14633
imp 14634 89
all 14635
imp 14636 89
* 1 14633
+ 14638 17
= 5185 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14637 14644
imp 14645 89
= 7 14633
imp 14647 89
all 14648
imp 14649 89
+ 14638 5
= 5185 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 14650 14656
imp 14657 89
imp 14658 119
imp 14646 14659
all 14660
* 403 5185
s 14662
= 184 14663
imp 14664 89
all 14665
imp 14666 89
* 1 14663
+ 14668 17
= 9379 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14667 14674
imp 14675 89
= 7 14663
imp 14677 89
all 14678
imp 14679 89
+ 14668 5
= 9379 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14680 14686
imp 14687 89
imp 14688 119
imp 14676 14689
all 14690
all 14691
= 9400 563
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 561 14697
imp 14698 89
= 9400 718
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 717 14704
imp 14705 89
imp 14706 119
imp 14699 14707
all 14708
all 14709
all 14710
spec 731 824 2097
spec 14711 791 14712
spec 14692 469 14713
spec 14661 127 14714
spec 14631 1 14715
mp 14602 14716 2097
mp 14575 14717 2097
subst 14590 127 1 14718 2097
intro 14719
* 6 4002
s 14721
= 184 14722
imp 14723 89
all 14724
imp 14725 89
* 1 14722
+ 14727 17
= 5144 14728
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 14726 14733
imp 14734 89
refl 469
law 14736
subst 4505 469 5 14560 14737
subst 14735 5 469 14738 2097
mp 14575 14720 14739
subst 14559 469 5 14560 14740
mp 13957 2097 14741
intro 14742
mp 14477 14544 14743
intro 14744
dne 14745
intro 14746
intro 14747
gen 14748
gen 14749
mp 14254 14475 14750
intro 14751
intro 14752
mp 14276 2097 2097
intro 14754
intro 14755
mp 14278 2097 14756
intro 14757
dne 14758
mp 14276 14753 14759
intro 14760
mp 14272 2097 2097
intro 14762
intro 14763
mp 14278 2097 14764
intro 14765
dne 14766
mp 14272 14761 14767
intro 14768
mp 14279 14769 2097
mp 14474 2097 14770
intro 14771
gen 14772
mp 14281 14467 14773
intro 14774
dne 14775
mp 14257 2097 14776
intro 14777
gen 14778
mp 14233 14250 14779
intro 14780
dne 14781
mp 14231 2097 14782
intro 14783
gen 14784
mp 14180 14224 14785
intro 14786
dne 14787
intro 14788
imp 201 123
imp 6338 14790
spec 139 208 3037
spec 14791 17 14792
spec 117 1 2097
mp 117 14793 14794
mp 524 14795 2097
mp 384 14789 14796
intro 14797
intro 14798
gen 14799
mp 14199 14223 14800
mp 14183 14186 14801
intro 14802
intro 14803
intro 14804
gen 14805
gen 14806
gen 14807
gen 14808
mp 765 14170 14809
intro 14810
+ 571 5
= 14812 469
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
imp 717 14817
imp 14818 89
+ 571 17
= 14820 469
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 561 14825
imp 14826 89
= 766 14259
imp 14828 89
all 14829
imp 14830 89
* 14259 1
+ 14832 127
= 14833 613
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14831 14838
imp 14839 89
= 7 14259
imp 14841 89
all 14842
imp 14843 89
+ 14832 5
= 14845 613
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 14844 14850
imp 14851 89
imp 14852 3222
imp 14840 14853
* 14286 1
+ 14855 17
= 14856 620
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14290 14861
imp 14862 89
= 7 14286
imp 14864 89
all 14865
imp 14866 89
+ 14855 5
= 14868 620
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14867 14873
imp 14874 89
imp 14875 119
imp 14863 14876
all 14877
= 688 791
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 687 14883
imp 14884 89
= 409 791
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
imp 407 14890
imp 14891 89
imp 14892 119
imp 14885 14893
all 14894
all 14895
spec 707 142 2097
spec 14896 251 14897
spec 14878 5 14898
spec 14854 1 14899
+ 14264 5
= 613 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14844 14906
imp 14907 89
imp 14908 14852
* 615 1
+ 14910 5
= 14911 620
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 619 14916
imp 14917 89
imp 629 14918
all 14919
= 791 258
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 256 14925
imp 14926 89
= 423 791
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 256 14932
imp 14933 89
imp 14927 14934
all 14935
all 14936
spec 712 142 2097
spec 14937 127 14938
spec 14920 17 14939
spec 14909 5 14940
mp 570 14941 2097
mp 14827 14900 14942
spec 14909 1 14940
mp 725 14944 2097
mp 14819 14943 14945
intro 14946
intro 14947
gen 14948
gen 14949
gen 14950
gen 14951
gen 14952
mp 732 14811 14953
intro 14954
mp 256 2097 2097
intro 14956
intro 14957
mp 264 2097 14958
intro 14959
dne 14960
mp 256 2097 14961
mp 262 2097 2097
intro 14963
intro 14964
mp 264 2097 14965
intro 14966
dne 14967
spec 14822 1 2097
* 529 5
+ 14970 17
= 14971 1
refl 142
law 14973
subst 4447 142 258 2097 14974
= 14971 42
= 571 562
spec 66 252 2097
spec 14977 1 14978
refl 423
law 14980
subst 14976 422 257 14979 14981
subst 14972 258 142 14975 14982
mp 424 14969 14983
intro 14984
mp 14824 2097 14985
intro 14986
gen 14987
mp 261 14968 14988
intro 14989
dne 14990
mp 427 14962 14991
intro 14992
intro 14993
gen 14994
gen 14995
gen 14996
gen 14997
mp 713 14955 14998
intro 14999
imp 674 89
all 15001
+ 669 17
= 670 15003
= 5262 2198
= 142 127
imp 15005 15006
= 6203 13
= 469 5
imp 15008 15009
all 15010
spec 46 127 2097
spec 15011 17 15012
spec 15007 669 15013
+ 6877 142
= 15015 1
= 613 1
+ 8641 127
+ 6877 127
= 15018 15019
= 766 664
imp 15021 89
all 15022
imp 15023 89
= 663 874
imp 15025 89
all 15026
imp 15027 89
+ 1268 127
= 15029 613
+ 8641 142
= 15031 613
imp 15032 219
imp 15030 15033
imp 15028 15034
= 2324 1609
imp 15036 89
all 15037
imp 15038 89
+ 1483 142
= 15040 620
* 874 1
+ 15042 469
= 15043 620
imp 15044 219
imp 15041 15045
imp 15039 15046
all 15047
= 2355 3341
imp 15049 89
all 15050
imp 15051 89
+ 3973 469
= 15053 791
* 1609 1
+ 15055 17
= 15056 791
imp 15057 219
imp 15054 15058
imp 15052 15059
all 15060
all 15061
= 663 3432
imp 15063 89
all 15064
imp 15065 89
+ 4010 127
= 15067 824
* 3341 1
+ 15069 17
= 15070 824
imp 15071 219
imp 15068 15072
imp 15066 15073
all 15074
all 15075
all 15076
= 670 4002
= 673 4002
imp 15079 219
imp 15078 15080
imp 668 15081
all 15082
all 15083
all 15084
all 15085
spec 682 469 2097
spec 15086 142 15087
spec 15077 17 15088
spec 15062 127 15089
spec 15048 1 15090
spec 15035 5 15091
mp 15024 15092 2097
mp 674 15093 2097
mp 671 15094 2097
mp 123 3226 15095
= 2324 874
imp 15097 89
all 15098
imp 15099 89
= 15015 613
= 15018 613
imp 15102 384
imp 15101 15103
imp 15100 15104
= 2355 1609
imp 15106 89
all 15107
imp 15108 89
+ 1483 469
= 15110 620
+ 15042 142
= 15112 620
imp 15113 219
imp 15111 15114
imp 15109 15115
all 15116
= 3939 3341
imp 15118 89
all 15119
imp 15120 89
+ 3973 613
= 15122 791
imp 15123 15058
imp 15121 15124
all 15125
all 15126
spec 15077 127 15088
spec 15127 17 15128
spec 15117 5 15129
spec 15105 1 15130
mp 668 15131 2097
mp 671 15132 2097
mp 674 15133 2097
mp 219 15096 15134
subst 278 5 1 15135 3025
subst 952 1 5 15136 4162
refl 15003
law 15138
subst 15020 5 1 15137 15139
= 1 15029
refl 673
law 15142
subst 15141 673 469 2097 15143
subst 15017 673 15003 15140 15144
subst 15016 469 15003 15145 2097
mp 15004 15014 15146
mp 6700 2097 15147
intro 15148
gen 15149
mp 15002 2097 15150
intro 15151
dne 15152
mp 37 2097 15153
intro 15154
gen 15155
mp 691 2097 15156
intro 15157
dne 15158
intro 15159
mp 699 2097 2097
intro 15161
intro 15162
mp 701 2097 15163
intro 15164
dne 15165
mp 699 15160 15166
intro 15167
mp 407 2097 2097
intro 15169
intro 15170
mp 701 2097 15171
intro 15172
dne 15173
mp 407 15168 15174
intro 15175
mp 702 15176 2097
intro 15177
mp 692 2097 2097
intro 15179
intro 15180
mp 694 2097 15181
intro 15182
dne 15183
mp 692 15178 15184
intro 15185
mp 687 2097 2097
intro 15187
intro 15188
mp 694 2097 15189
intro 15190
dne 15191
mp 687 15186 15192
intro 15193
mp 695 15194 2097
intro 15195
intro 15196
gen 15197
gen 15198
gen 15199
gen 15200
mp 708 15000 15201
intro 15202
s 15015
+ 15204 1
= 15205 15015
imp 15206 89
all 15207
imp 15208 89
spec 196 670 2097
+ 15029 1
= 15211 15015
imp 15212 89
all 15213
imp 15214 89
= 15205 15029
imp 15216 89
all 15217
imp 15218 89
+ 7322 469
s 15220
+ 15221 1
+ 11193 142
= 15222 15223
imp 15224 89
all 15225
imp 15226 89
+ 15223 1
= 15228 5
imp 15229 89
all 15230
imp 15231 89
= 15222 5
imp 15233 89
all 15234
imp 15235 89
imp 15232 15236
imp 15227 15237
* 1609 142
+ 15239 613
s 15240
+ 15241 1
= 15242 17
imp 15243 89
all 15244
imp 15245 89
= 15242 5
imp 15247 89
all 15248
imp 15249 89
imp 123 15250
imp 15246 15251
all 15252
s 670
spec 140 15254 2097
spec 15253 673 15255
spec 15238 670 15256
+ 6877 664
+ 15258 1
= 15259 15029
imp 15260 89
all 15261
imp 15262 89
= 15205 15258
imp 15264 89
all 15265
imp 15266 89
+ 7322 874
= 15222 15268
imp 15269 89
all 15270
imp 15271 89
+ 15268 1
= 15273 5
imp 15274 89
all 15275
imp 15276 89
imp 15277 15236
imp 15272 15278
+ 669 662
spec 15253 15280 15255
spec 15279 673 15281
+ 6877 662
+ 15283 1
= 15284 15258
imp 15285 89
all 15286
imp 15287 89
= 15205 15283
imp 15289 89
all 15290
imp 15291 89
+ 7322 664
= 15222 15293
imp 15294 89
all 15295
imp 15296 89
+ 15293 1
= 15298 5
imp 15299 89
all 15300
imp 15301 89
imp 15302 15236
imp 15297 15303
+ 669 403
spec 15253 15305 15255
spec 15304 15280 15306
= 15254 15305
= 15204 1
imp 15309 15236
spec 125 15254 2097
spec 15310 15305 15311
= 1 15283
addS 669 127
law 15314
refl 15305
law 15316
subst 15313 15305 15254 15315 15317
mp 15308 15312 15318
mp 15292 15307 15319
= 11181 6877
imp 15321 89
all 15322
imp 15323 89
+ 7322 1
= 15325 7322
imp 15326 89
all 15327
imp 15328 89
+ 7322 5
= 15298 15330
imp 15331 89
all 15332
imp 15333 89
imp 3255 15334
imp 15329 15335
+ 15239 1
= 15337 15239
imp 15338 89
all 15339
imp 15340 89
+ 15239 17
+ 15342 1
+ 15239 5
= 15343 15344
imp 15345 89
all 15346
imp 15347 89
imp 123 15348
imp 15341 15349
all 15350
+ 9620 1
= 15352 127
imp 15353 89
all 15354
imp 15355 89
+ 9620 17
+ 15357 1
= 15358 150
imp 15359 89
all 15360
imp 15361 89
imp 123 15362
imp 15356 15363
all 15364
all 15365
spec 159 669 2097
spec 15366 669 15367
spec 15351 403 15368
spec 15336 662 15369
spec 107 669 2097
mp 15324 15370 15371
mp 668 15372 2097
mp 15288 15320 15373
mp 15267 15282 15374
+ 1268 1
= 15376 15029
imp 15377 89
all 15378
imp 15379 89
= 15259 1268
imp 15381 89
all 15382
imp 15383 89
= 15273 11193
imp 15385 89
all 15386
imp 15387 89
= 11194 5
imp 15389 89
all 15390
imp 15391 89
imp 15392 15277
imp 15388 15393
+ 15239 1609
+ 15395 1
= 15396 17
imp 15397 89
all 15398
imp 15399 89
= 15396 5
imp 15401 89
all 15402
imp 15403 89
imp 123 15404
imp 15400 15405
all 15406
spec 140 15280 2097
spec 15407 672 15408
spec 15394 673 15409
* 664 183
+ 15411 1
= 15412 1268
imp 15413 89
all 15414
imp 15415 89
= 15259 15411
imp 15417 89
all 15418
imp 15419 89
* 874 403
= 15273 15421
imp 15422 89
all 15423
imp 15424 89
+ 15421 1
= 15426 5
imp 15427 89
all 15428
imp 15429 89
imp 15430 15277
imp 15425 15431
* 662 6
spec 15407 15433 15408
spec 15432 672 15434
= 15280 15433
= 15258 1
imp 15437 15277
spec 125 15280 2097
spec 15438 15433 15439
= 1 15411
mulS 662 5
law 15442
refl 15433
law 15444
subst 15441 15433 15280 15443 15445
mp 15436 15440 15446
mp 15420 15435 15447
= 15426 1483
imp 15449 89
all 15450
imp 15451 89
imp 3401 15452
imp 7321 15453
= 3939 1609
imp 15455 89
all 15456
imp 15457 89
= 12203 3973
imp 15459 89
all 15460
imp 15461 89
imp 123 15462
imp 15458 15463
all 15464
= 9519 127
imp 15466 89
all 15467
imp 15468 89
* 3341 17
+ 15470 1
= 15471 163
imp 15472 89
all 15473
imp 15474 89
imp 123 15475
imp 15469 15476
all 15477
all 15478
spec 172 662 2097
spec 15479 662 15480
spec 15465 6 15481
spec 15454 1 15482
mp 7317 15483 7360
mp 201 15484 2097
mp 15416 15448 15485
mp 15384 15410 15486
= 673 673
spec 15378 17 2097
mp 15488 15489 15143
intro 15490
mp 15380 15487 15491
mp 15263 15375 15492
mp 15219 15257 15493
= 673 670
= 15029 1
imp 15496 15232
spec 125 673 2097
spec 15497 670 15498
= 1 15015
refl 670
law 15501
subst 15500 670 469 2097 15502
subst 15496 469 670 15503 2097
mp 15495 15499 15504
mp 15215 15494 15505
mp 15209 15210 15506
intro 15507
mp 201 15508 12586
intro 15509
dne 15510
intro 15511
intro 15512
intro 15513
gen 15514
gen 15515
gen 15516
gen 15517
gen 15518
gen 15519
mp 683 15203 15520
intro 15521
mp 219 12703 10211
subst 952 1 5 2097 4162
mp 119 5841 15524
mp 123 2097 15525
intro 15526
mp 960 15523 15527
intro 15528
gen 15529
gen 15530
mp 661 15522 15531
intro 15532
+ 5 257
= 15534 142
spec 14405 257 2097
* 5 529
+ 17 15537
= 15538 1
spec 7600 257 7601
subst 15539 258 142 14975 15540
mp 15535 15536 15541
intro 15542
mp 14407 2097 15543
intro 15544
gen 15545
mp 261 14968 15546
intro 15547
dne 15548
intro 15549
gen 15550
gen 15551
gen 15552
gen 15553
mp 658 15533 15554
intro 15555
* 6 469
s 15557
* 15558 1
* 14259 17
s 15560
= 15559 15561
imp 15562 89
all 15563
imp 15564 89
imp 1902 15565
all 15566
imp 15567 89
all 15568
imp 219 473
imp 349 15570
all 15571
* 6 613
s 15573
* 15574 1
* 9216 17
s 15576
= 15575 15577
imp 15578 89
all 15579
imp 15580 89
imp 524 15581
all 15582
imp 15583 89
all 15584
imp 15585 89
imp 15572 15586
imp 464 15587
spec 543 17 2097
spec 15588 5 15589
mp 594 15590 2097
mp 601 15591 2097
+ 14264 127
= 5 15593
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 14831 15598
imp 15599 89
imp 800 13957
imp 784 15601
all 15602
all 15603
imp 15604 89
imp 15600 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
s 14970
* 528 469
+ 15612 17
* 15611 15613
+ 469 15614
= 15615 563
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 561 15620
imp 15621 89
* 14286 127
s 15623
* 14285 620
+ 15625 142
* 15624 15626
+ 620 15627
= 15628 622
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 619 15633
imp 15634 89
imp 629 15635
imp 612 15636
all 15637
all 15638
imp 15639 89
imp 15622 15640
imp 15641 89
s 422
* 251 142
+ 15644 5
* 15643 15645
+ 142 15646
spec 15608 15647 2097
= 25 528
imp 15649 89
all 15650
imp 15651 89
spec 11282 251 11283
= 143 528
imp 15654 89
all 15655
imp 15656 89
= 128 469
imp 15658 89
all 15659
imp 15660 89
imp 3907 136
imp 15661 15662
spec 6341 127 6342
spec 15663 251 15664
mp 3034 15665 2097
+ 9116 1
= 15667 528
imp 15668 89
all 15669
imp 15670 89
= 143 9116
imp 15672 89
all 15673
imp 15674 89
* 51 469
= 3903 15676
imp 15677 89
all 15678
imp 15679 89
+ 15676 1
= 15681 5
imp 15682 89
all 15683
imp 15684 89
imp 15685 3907
imp 15680 15686
= 4661 17
imp 15688 89
all 15689
imp 15690 89
imp 123 4665
imp 15691 15692
all 15693
spec 140 127 2097
spec 15694 7474 15695
spec 15687 251 15696
= 127 7474
spec 10072 7474 10073
= 1 9116
spec 56 127 2097
refl 7474
law 15702
subst 15700 7474 127 15701 15703
mp 15698 15699 15704
mp 15675 15697 15705
= 15681 669
imp 15707 89
all 15708
imp 15709 89
imp 3907 15710
imp 10421 15711
= 231 664
imp 15713 89
all 15714
imp 15715 89
+ 6980 1
= 15717 1268
imp 15718 89
all 15719
imp 15720 89
imp 123 15721
imp 15716 15722
all 15723
= 15717 163
imp 15725 89
all 15726
imp 15727 89
imp 123 15728
imp 594 15729
all 15730
all 15731
spec 172 51 2097
spec 15732 183 15733
spec 15724 127 15734
spec 15712 127 15735
mp 4818 15736 4820
spec 107 127 2097
mp 11555 15737 15738
mp 15671 15706 15739
mp 15657 15666 15740
mp 15652 15653 15741
mp 561 2097 15742
* 1 15645
+ 15744 142
* 15745 252
+ 15746 5
= 15647 15747
spec 15617 15745 2097
s 571
* 15750 15613
+ 469 15751
* 1 15613
+ 15753 469
* 15754 529
+ 15755 17
= 15752 15756
s 14832
* 14258 613
+ 15759 5
* 15758 15760
+ 613 15761
* 1 15760
+ 15763 613
* 15764 14259
+ 15765 5
= 15762 15766
all 15767
s 14855
* 14285 17
+ 15770 5
* 15769 15771
+ 17 15772
* 1 15771
+ 15774 17
* 15775 14286
+ 15776 5
= 15773 15777
all 15778
all 15779
spec 556 251 2097
spec 15780 142 15781
spec 15768 5 15782
spec 15757 1 15783
mp 15748 15749 15784
intro 15785
mp 15619 15743 15786
intro 15787
mp 15622 2097 15788
= 14910 15627
imp 15790 89
all 15791
imp 15792 89
* 13502 1
= 15794 5
imp 15795 89
all 15796
imp 15797 89
+ 791 5
= 15799 13539
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 13538 15804
imp 15805 89
imp 15798 15806
imp 13546 15807
+ 15759 127
* 15561 15809
= 184 13548
imp 15811 89
all 15812
imp 15813 89
+ 13553 17
= 824 15815
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 15814 15820
imp 15821 89
* 13548 1
= 15823 5
imp 15824 89
all 15825
imp 15826 89
+ 824 5
= 15828 15815
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15814 15833
imp 15834 89
imp 15827 15835
imp 15822 15836
all 15837
= 184 14062
imp 15839 89
all 15840
imp 15841 89
+ 14067 17
= 4002 15843
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 15842 15848
imp 15849 89
* 14062 1
= 15851 5
imp 15852 89
all 15853
imp 15854 89
+ 4002 5
= 15856 15843
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15842 15861
imp 15862 89
imp 15855 15863
imp 15850 15864
all 15865
all 15866
= 5144 563
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
imp 561 15872
imp 15873 89
+ 5144 5
= 15875 563
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 561 15880
imp 15881 89
imp 575 15882
imp 15874 15883
all 15884
all 15885
all 15886
spec 589 613 2097
spec 15887 469 15888
spec 15867 5 15889
spec 15838 1 15890
spec 15808 15810 15891
mp 629 15892 2097
= 14910 15624
imp 15894 89
all 15895
imp 15896 89
* 874 620
s 15898
* 15899 142
s 15900
= 15794 15901
imp 15902 89
all 15903
imp 15904 89
* 15901 5
= 15794 15906
imp 15907 89
all 15908
imp 15909 89
imp 15905 15910
= 15823 17
imp 15912 89
all 15913
imp 15914 89
= 15823 69
imp 15916 89
all 15917
imp 15918 89
imp 15915 15919
all 15920
spec 369 15558 2097
spec 15921 15561 15922
spec 15911 15809 15923
* 6 620
s 15925
* 15926 1
= 15927 15901
imp 15928 89
all 15929
imp 15930 89
imp 4622 15931
spec 15932 5 2097
mp 612 15933 2097
mp 15897 15924 15934
mp 15793 15893 15935
intro 15936
intro 15937
gen 15938
gen 15939
mp 15639 15789 15940
intro 15941
mp 15642 15648 15942
intro 15943
mp 15610 2097 15944
intro 15945
gen 15946
mp 15569 15592 15947
intro 15948
dne 15949
intro 15950
intro 15951
intro 15952
gen 15953
gen 15954
gen 15955
gen 15956
mp 653 15556 15957
intro 15958
mp 561 2097 2097
intro 15960
intro 15961
mp 569 2097 15962
intro 15963
dne 15964
mp 561 2097 15965
mp 567 2097 2097
intro 15967
intro 15968
mp 569 2097 15969
intro 15970
dne 15971
+ 613 17
= 15973 15593
imp 15974 89
all 15975
imp 15976 89
= 14832 17
imp 15978 89
all 15979
+ 14291 142
= 5532 15981
imp 15982 89
all 15983
imp 15984 89
* 8 14259
+ 15986 127
= 15973 15987
spec 15983 8 2097
* 18 14286
+ 15990 142
= 2198 15991
* 5 14259
+ 15993 127
= 1 620
refl 613
law 15996
subst 15995 613 15994 2097 15997
* 17 14286
+ 15999 142
+ 16000 1
= 16001 15991
* 14286 5
= 1 16003
refl 14832
law 16005
subst 16004 14832 17 2097 16006
subst 1571 17 14832 16007 4956
+ 16000 16003
= 16009 1
* 142 469
* 1 16011
* 5 16011
* 5 469
+ 16014 127
+ 16013 16015
+ 5 16016
+ 8327 16017
+ 16012 16018
+ 1 16019
= 1 15991
= 15991 1
+ 16013 16014
+ 5 16023
+ 8327 16024
+ 16012 16025
+ 1 16026
+ 16027 127
* 469 613
* 5 16029
* 5 613
* 17 16029
* 17 613
+ 16032 16033
+ 17 16034
+ 16031 16035
+ 16030 16036
+ 5 16037
+ 16038 142
= 16039 1
+ 16026 127
+ 1 16041
+ 16037 142
+ 5 16043
= 16044 8
= 16043 1
+ 16025 127
+ 16012 16047
+ 16036 142
+ 16030 16049
+ 16030 1
= 16050 16051
= 16049 1
+ 16024 127
+ 8327 16054
+ 16035 142
+ 16031 16056
+ 16031 1
= 16057 16058
= 16056 1
+ 16023 127
+ 5 16061
+ 16034 142
+ 17 16063
= 16064 25
+ 16034 1
+ 16033 1
+ 16032 16067
= 16066 16068
* 613 620
* 127 16070
+ 16071 5
+ 16072 1
+ 16071 8
= 16073 16074
all 16075
spec 23 16013 2097
spec 16076 16014 16077
spec 16069 127 16078
refl 16062
law 16080
subst 16065 16061 16016 16079 16081
+ 16035 1
+ 17 16066
= 16083 16084
spec 8241 16023 8242
spec 16085 127 16086
subst 16060 16062 16017 16082 16087
refl 16055
law 16089
subst 16059 16054 16017 16088 16090
+ 16036 1
+ 16031 16083
= 16092 16093
* 17 620
+ 16095 5
+ 16096 1
+ 16095 8
= 16097 16098
all 16099
spec 23 8327 2097
spec 16100 16024 16101
spec 16094 127 16102
subst 16053 16055 16018 16091 16103
refl 16048
law 16105
subst 16052 16047 16018 16104 16106
+ 16037 1
+ 16030 16092
= 16108 16109
* 17 16070
+ 16111 5
+ 16112 1
+ 16111 8
= 16113 16114
all 16115
spec 23 16012 2097
spec 16116 16025 16117
spec 16110 127 16118
subst 16046 16048 16019 16107 16119
refl 16042
law 16121
subst 16045 16041 16019 16120 16122
+ 16038 1
+ 5 16108
= 16124 16125
spec 23 1 2097
spec 22 16026 16127
spec 16126 127 16128
subst 16040 16042 16020 16123 16129
= 15991 5262
= 15990 1
+ 16011 469
+ 51 16133
* 13 16134
+ 5 17
+ 16029 613
+ 51 16137
* 16136 16138
= 16139 1
+ 16012 8327
+ 1 16141
+ 16142 16024
+ 16030 16031
+ 5 16144
+ 16145 16035
= 16146 1
+ 16141 16024
+ 1 16148
+ 16144 16035
+ 5 16150
= 16151 8
+ 16144 1
+ 16030 16058
= 16153 16154
spec 16116 8327 16117
spec 16155 16024 16156
refl 16149
law 16158
subst 16152 16148 16026 16157 16159
+ 16145 1
+ 5 16153
= 16161 16162
spec 22 16141 16127
spec 16163 16024 16164
subst 16147 16149 16027 16160 16165
* 1 16134
* 5 16134
+ 16167 16168
* 5 16138
* 17 16138
+ 16170 16171
= 16172 1
+ 16142 16168
+ 16145 16171
= 16175 16161
= 16171 1
* 5 16133
+ 8432 16178
* 17 51
* 17 16137
+ 16180 16181
= 16182 1
+ 5 16178
+ 17 16181
= 16185 25
+ 16029 1
* 17 16187
+ 16032 70
= 16188 16189
* 127 8
+ 163 358
= 16191 16192
all 16193
spec 74 5 2097
spec 16194 16011 16195
spec 16190 469 16196
refl 16184
law 16198
subst 16186 16178 16023 16197 16199
+ 1 16181
= 16182 16201
refl 16179
law 16203
subst 16202 8432 5 11362 16204
subst 16183 16184 16024 16200 16205
* 17 231
+ 16180 70
= 16207 16208
spec 16194 51 16195
spec 16209 16133 16210
subst 16177 16179 16024 16206 16211
refl 16174
law 16213
subst 16176 16168 16024 16212 16214
+ 1 16171
= 16172 16216
= 16170 1
* 1 16133
+ 52 16219
* 5 16137
+ 8432 16221
= 16222 1
+ 1 16219
+ 5 16221
= 16225 8
* 5 16187
+ 16030 59
= 16227 16228
spec 73 16011 8442
spec 16229 469 16230
refl 16224
law 16232
subst 16226 16219 16141 16231 16233
+ 1 16221
= 16222 16235
refl 16220
law 16237
subst 16236 52 1 8450 16238
subst 16223 16224 16142 16234 16239
spec 8457 16133 8458
subst 16218 16220 16142 16240 16241
refl 16169
law 16243
subst 16217 16167 16142 16242 16244
subst 16173 16174 16143 16215 16245
* 16136 1
+ 59 70
= 16247 16248
spec 80 1 2097
spec 79 5 16250
spec 16249 16134 16251
subst 16140 16169 16143 16246 16252
subst 16140 16143 16027 16166 16253
* 13 14259
* 16136 14286
= 16256 16247
= 14286 1
+ 16133 51
+ 16137 51
= 16260 1
+ 51 469
+ 16011 16262
+ 16029 231
+ 51 16187
= 16264 16265
+ 16070 8
+ 16070 1
+ 5 16268
= 16267 16269
all 16270
spec 34 16011 2097
spec 16271 51 16272
spec 16266 469 16273
+ 16011 6200
+ 613 51
+ 16029 16276
= 16277 16187
+ 1 613
= 4661 16279
spec 15 469 2097
spec 16280 51 16281
refl 16275
law 16283
subst 16278 6200 16262 16282 16284
+ 16137 1
+ 16029 4661
= 16286 16287
+ 16070 5
+ 16289 1
= 16290 16267
all 16291
spec 23 16011 2097
spec 16292 469 16293
spec 16288 51 16294
subst 16261 16275 16263 16285 16295
subst 16261 16263 16134 16274 16296
s 16133
= 1 16260
+ 16133 0
s 16300
+ 16137 0
s 16302
= 16303 208
add0 16133
law 16305
refl 16301
law 16307
subst 16304 16300 16133 16306 16308
addS 16133 0
law 16310
subst 16261 16301 16298 16309 16311
refl 16259
law 16313
subst 16299 16259 16298 16312 16314
= 14286 208
= 14285 1
* 5314 469
* 16262 613
= 16319 1
+ 469 16011
spec 16280 16011 16281
+ 15676 16011
* 51 613
+ 16324 16029
+ 1 16029
= 16325 16326
spec 56 469 2097
refl 16323
law 16329
subst 16327 15676 469 16328 16330
* 16262 1
+ 55 7658
= 16332 16333
spec 8372 142 8373
spec 16334 469 16335
subst 16320 16323 16321 16331 16336
subst 16320 16321 16133 16322 16337
* 1 613
= 14285 16339
= 664 1
= 1 6200
= 6200 1
= 5806 208
add0 142
law 16345
refl 6272
law 16347
subst 16344 6271 142 16346 16348
addS 142 0
law 16350
subst 16343 6272 662 16349 16351
refl 5259
law 16353
subst 16342 5259 662 16352 16354
subst 16341 5259 5314 6206 16355
refl 14258
law 16357
subst 16340 662 5314 16356 16358
subst 16317 16318 16133 16338 16359
refl 14259
law 16361
subst 16316 14258 16133 16360 16362
subst 16258 16298 16259 16315 16363
subst 16258 16259 16134 16297 16364
refl 16255
law 16366
subst 16257 14259 16134 16365 16367
= 15990 14291
spec 7600 1 7601
refl 15986
law 16371
subst 16369 8 13 16370 16372
subst 16132 16255 16135 16368 16373
subst 16132 16135 16027 16254 16374
refl 15987
law 16376
subst 16131 15986 16027 16375 16377
subst 16022 16028 16020 16130 16378
subst 16021 15987 16020 16379 16377
+ 16017 16142
+ 16033 142
+ 16032 16382
+ 17 16383
+ 16384 16145
= 16385 1
+ 8327 16016
+ 16012 16387
+ 1 16388
+ 5 16389
+ 16031 16383
+ 16030 16391
+ 5 16392
+ 17 16393
= 16394 1
+ 5 16388
+ 1 16396
+ 17 16392
+ 5 16398
= 16399 8
= 16398 1
+ 5 16387
+ 16012 16402
+ 17 16391
+ 16030 16404
= 16405 16051
+ 17 16058
+ 16031 25
= 16407 16408
spec 8227 8327 8228
spec 16409 16016 16410
refl 16403
law 16412
subst 16406 16402 16018 16411 16413
+ 17 16051
+ 16030 25
= 16415 16416
spec 8227 16012 8228
spec 16417 16387 16418
subst 16401 16403 16019 16414 16419
refl 16397
law 16421
subst 16400 16396 16019 16420 16422
spec 8227 1 8228
spec 32 16388 16424
subst 16395 16397 16020 16423 16425
+ 16016 16142
+ 5 16427
+ 16383 16145
+ 17 16429
= 16430 25
= 16429 1
+ 8327 16015
+ 16012 16433
+ 1 16434
+ 16013 16435
+ 16031 16382
+ 16030 16437
+ 5 16438
+ 16032 16439
= 16440 1
+ 16013 16434
+ 1 16442
+ 16032 16438
+ 5 16444
= 16445 8
= 16444 1
+ 16013 16433
+ 16012 16448
+ 16032 16437
+ 16030 16450
= 16451 16051
+ 16032 16058
+ 16032 1
+ 16031 16454
= 16453 16455
+ 16071 1
+ 5 16457
= 16074 16458
all 16459
spec 34 16013 2097
spec 16460 8327 16461
spec 16456 16015 16462
refl 16449
law 16464
subst 16452 16448 16387 16463 16465
+ 16032 16051
+ 16030 16454
= 16467 16468
spec 16460 16012 16461
spec 16469 16433 16470
subst 16447 16449 16388 16466 16471
refl 16443
law 16473
subst 16446 16442 16388 16472 16474
+ 16032 8
+ 5 16454
= 16476 16477
spec 16460 1 16461
spec 16478 16434 16479
subst 16441 16443 16389 16475 16480
+ 16015 16142
+ 16013 16482
+ 16382 16145
+ 16032 16484
= 16485 16454
= 16484 1
+ 8327 127
+ 16012 16488
+ 1 16489
+ 16014 16490
+ 16031 142
+ 16030 16492
+ 5 16493
+ 16033 16494
= 16495 1
+ 16014 16489
+ 1 16497
+ 16033 16493
+ 5 16499
= 16500 8
= 16499 1
+ 16014 16488
+ 16012 16503
+ 16033 16492
+ 16030 16505
= 16506 16051
+ 16033 16058
+ 16031 16067
= 16508 16509
* 127 620
+ 16511 8
+ 16511 1
+ 5 16513
= 16512 16514
all 16515
spec 34 16014 2097
spec 16516 8327 16517
spec 16510 127 16518
refl 16504
law 16520
subst 16507 16503 16433 16519 16521
+ 16033 16051
+ 16030 16067
= 16523 16524
spec 16516 16012 16517
spec 16525 16488 16526
subst 16502 16504 16434 16522 16527
refl 16498
law 16529
subst 16501 16497 16434 16528 16530
+ 16033 8
+ 5 16067
= 16532 16533
spec 16516 1 16517
spec 16534 16489 16535
subst 16496 16498 16435 16531 16536
+ 127 16142
+ 16014 16538
+ 142 16145
+ 16033 16540
= 16541 16067
= 16540 1
+ 127 16141
+ 1 16544
+ 142 16144
+ 5 16546
= 16547 8
= 16546 1
+ 127 8327
+ 16012 16550
+ 142 16031
+ 16030 16552
= 16553 16051
spec 5263 8327 5264
refl 16551
law 16556
subst 16554 16550 16488 16555 16557
+ 142 16051
+ 16030 143
= 16559 16560
spec 5275 16012 5276
spec 16561 8327 16562
subst 16549 16551 16489 16558 16563
refl 16545
law 16565
subst 16548 16544 16489 16564 16566
spec 5275 1 5276
spec 2239 16141 16568
subst 16543 16545 16490 16567 16569
refl 16539
law 16571
subst 16542 16538 16490 16570 16572
+ 16382 1
+ 16033 143
= 16574 16575
+ 16511 5
+ 16577 1
= 16578 16512
all 16579
spec 23 16014 2097
spec 16580 127 16581
spec 16576 16142 16582
subst 16487 16539 16491 16573 16583
subst 16487 16491 16435 16537 16584
refl 16483
law 16586
subst 16486 16482 16435 16585 16587
+ 16383 1
+ 16032 16574
= 16589 16590
spec 16076 16015 16077
spec 16591 16142 16592
subst 16432 16483 16436 16588 16593
subst 16432 16436 16389 16481 16594
refl 16428
law 16596
subst 16431 16427 16389 16595 16597
+ 16384 1
+ 17 16589
= 16599 16600
spec 8241 16016 8242
spec 16601 16142 16602
subst 16386 16428 16390 16598 16603
subst 16386 16390 16020 16426 16604
+ 16017 14832
+ 16384 16003
= 16607 16599
= 16003 1
* 16134 1
* 16138 5
= 16611 1
* 16133 1
+ 55 16613
* 16137 5
+ 232 16615
= 16616 1
+ 1 16613
+ 5 16615
= 16619 8
= 16615 1
* 16011 1
+ 16622 7658
* 16029 5
+ 16624 10167
= 16625 1
+ 16012 7658
+ 16030 10167
= 16628 16051
= 7669 16339
spec 66 469 2097
spec 16630 1 16631
refl 16627
law 16633
subst 16629 7658 8327 16632 16634
= 16625 10232
= 16624 1
* 142 8327
* 469 16031
= 16639 1
* 8297 469
* 16014 1
* 5 7658
= 16642 16643
spec 86 1 2097
spec 85 142 16645
spec 16644 469 16646
* 7649 469
* 8319 613
= 16649 16339
refl 16648
law 16651
subst 16650 7649 8297 8330 16652
= 1 16649
* 8319 1
* 469 59
= 16655 16656
spec 12646 1 12647
spec 16657 469 16658
subst 16654 16648 16638 16659 16652
subst 16640 16648 16641 16653 16660
subst 16640 16641 16012 16647 16661
* 142 7658
* 469 10167
= 16664 7658
refl 16663
law 16666
subst 16665 7658 8327 16632 16667
* 16029 1
* 469 7669
= 16669 16670
spec 12646 469 12647
spec 16671 1 16672
subst 16637 16663 16638 16668 16673
subst 16637 16638 16012 16662 16674
refl 16623
law 16676
subst 16636 16622 16012 16675 16677
subst 16626 16627 16141 16635 16678
* 16137 1
+ 16669 7669
= 16680 16681
* 16289 1
* 16070 1
+ 16684 59
= 16683 16685
all 16686
spec 80 16011 2097
spec 16687 469 16688
spec 16682 1 16689
subst 16621 16623 16141 16679 16690
refl 16618
law 16692
subst 16620 16613 16141 16691 16693
+ 1 16615
= 16616 16695
refl 16614
law 16697
subst 16696 55 1 8361 16698
subst 16617 16618 16142 16694 16699
* 16138 1
+ 55 16680
= 16701 16702
spec 8372 16133 8373
spec 16703 1 16704
subst 16612 16614 16142 16700 16705
= 16003 64
subst 16707 14259 16134 16365 16006
subst 16609 16610 16142 16706 16708
refl 16606
law 16710
subst 16608 14832 16142 16709 16711
+ 1 16003
= 16009 16713
= 16000 1
= 16000 5262
= 15999 1
= 15999 70
refl 15993
law 16719
subst 16718 14259 16134 16365 16720
subst 16717 16168 16024 16212 16721
refl 15994
law 16723
subst 16716 15993 16024 16722 16724
subst 16715 16054 16017 16088 16725
+ 15994 14832
refl 16727
law 16728
subst 16714 15994 16017 16726 16729
subst 16010 16606 16381 16712 16730
subst 16010 16381 16020 16605 16731
subst 16010 16020 15987 16380 16732
subst 16002 14832 17 16008 16733
subst 15992 15994 613 15998 16734
mp 15988 15989 16735
intro 16736
mp 15985 2097 16737
intro 16738
gen 16739
mp 15980 2097 16740
intro 16741
dne 16742
mp 15977 2097 16743
intro 16744
gen 16745
mp 566 15972 16746
intro 16747
dne 16748
mp 580 15966 16749
intro 16750
intro 16751
intro 16752
gen 16753
gen 16754
gen 16755
gen 16756
gen 16757
mp 590 15959 16758
intro 16759
+ 11413 17
* 767 16761
+ 127 16762
= 16763 1
* 1 8323
* 17 127
* 1 16766
* 17 11376
* 1 16768
+ 17 16766
+ 5 16770
+ 16769 16771
+ 16767 16772
+ 16765 16773
+ 64 16774
* 5 16761
+ 16776 127
* 16777 662
+ 16778 17
= 1 16779
= 16779 1
+ 16769 16770
+ 16767 16782
+ 16765 16783
+ 64 16784
+ 16785 5
* 5 11988
* 127 142
* 5 16788
* 127 11429
* 5 16790
+ 127 16788
+ 16791 16792
+ 16789 16793
+ 16787 16794
+ 11330 16795
+ 16796 17
= 16797 1
+ 16784 5
+ 64 16799
+ 16795 17
+ 11330 16801
+ 11330 1
= 16802 16803
= 16801 1
+ 16783 5
+ 16765 16806
+ 16794 17
+ 16787 16808
+ 16787 1
= 16809 16810
= 16808 1
+ 16782 5
+ 16767 16813
+ 16793 17
+ 16789 16815
+ 16789 1
= 16816 16817
= 16815 1
+ 16770 5
+ 16769 16820
+ 16792 17
+ 16791 16822
+ 16791 1
= 16823 16824
= 16822 1
+ 5 16766
+ 17 16827
+ 127 25
+ 17 128
= 16829 16830
spec 2240 5 2241
spec 16831 16766 16832
+ 16766 5
+ 17 16834
+ 16788 17
+ 127 16836
= 16837 128
+ 16788 1
+ 1 16788
= 16839 16840
spec 15 16766 2097
spec 16841 5 16842
refl 16835
law 16844
subst 16838 16834 16827 16843 16845
+ 16792 1
+ 127 16839
= 16847 16848
spec 8393 16766 8394
spec 16849 5 16850
subst 16826 16835 16828 16846 16851
subst 16826 16828 16771 16833 16852
refl 16821
law 16854
subst 16825 16820 16771 16853 16855
+ 16793 1
+ 16791 16847
= 16857 16858
* 142 11536
* 17 16860
+ 16861 5
+ 16862 1
+ 16861 8
= 16863 16864
all 16865
spec 23 16769 2097
spec 16866 16770 16867
spec 16859 5 16868
subst 16819 16821 16772 16856 16869
refl 16814
law 16871
subst 16818 16813 16772 16870 16872
+ 16794 1
+ 16789 16857
= 16874 16875
* 17 16011
+ 16877 5
+ 16878 1
+ 16877 8
= 16879 16880
all 16881
spec 23 16767 2097
spec 16882 16782 16883
spec 16876 5 16884
subst 16812 16814 16773 16873 16885
refl 16807
law 16887
subst 16811 16806 16773 16886 16888
+ 16795 1
+ 16787 16874
= 16890 16891
* 127 469
* 17 16893
+ 16894 5
+ 16895 1
+ 16894 8
= 16896 16897
all 16898
spec 23 16765 2097
spec 16899 16783 16900
spec 16892 5 16901
subst 16805 16807 16774 16889 16902
refl 16800
law 16904
subst 16804 16799 16774 16903 16905
+ 16796 1
+ 11330 16890
= 16907 16908
+ 16834 1
+ 16766 8
= 16910 16911
all 16912
spec 23 64 2097
spec 16913 16784 16914
spec 16909 5 16915
subst 16798 16800 16775 16906 16916
= 16779 42
= 16778 1
+ 16767 17
+ 64 16920
* 16921 2930
+ 16789 127
+ 11330 16923
* 16924 5314
= 16925 1
+ 64 16765
+ 16927 16783
+ 11330 16787
+ 16929 1
+ 11330 16810
= 16930 16931
spec 16913 16765 16914
spec 16932 16783 16933
* 64 2930
* 16920 2930
+ 16935 16936
* 11330 5314
* 16923 5314
+ 16938 16939
= 16940 1
+ 16927 16936
+ 16929 16939
= 16943 16930
= 16939 1
+ 16767 16769
+ 16946 16770
+ 16789 16791
+ 16948 1
+ 16789 16824
= 16949 16950
spec 16882 16769 16883
spec 16951 16770 16952
* 16767 2930
* 17 2930
+ 16954 16955
* 16789 5314
* 127 5314
+ 16957 16958
= 16959 1
+ 16946 16955
+ 16948 16958
= 16962 16949
= 16958 1
+ 16180 16766
* 127 51
+ 16966 16788
= 16967 16840
spec 53 17 2097
refl 16965
law 16970
subst 16968 16180 17 16969 16971
* 127 231
+ 16966 358
= 16973 16974
* 142 8
+ 8777 7649
= 16976 16977
all 16978
spec 74 17 2097
spec 16979 51 16980
spec 16975 127 16981
subst 16964 16965 16770 16972 16982
refl 16961
law 16984
subst 16963 16955 16770 16983 16985
+ 1 16958
= 16959 16987
= 16957 1
* 16767 51
* 16767 127
+ 16990 16991
* 16789 51
* 16789 142
+ 16993 16994
= 16995 1
+ 16767 16991
+ 16789 16994
= 16998 16817
= 16994 1
* 16766 127
* 1 17001
* 16788 142
* 5 17003
= 17004 59
* 16788 1
* 127 7649
= 17006 17007
= 12631 12626
all 17009
spec 86 17 2097
spec 17010 127 17011
spec 17008 127 17012
refl 17002
law 17014
subst 17005 17001 16768 17013 17015
* 16789 1
* 5 17006
= 17017 17018
spec 85 16766 16645
spec 17019 127 17020
subst 17000 17002 16769 17016 17021
refl 16997
law 17023
subst 16999 16991 16769 17022 17024
+ 1 16994
= 16995 17026
spec 53 16767 2097
refl 16992
law 17029
subst 17027 16990 16767 17028 17030
subst 16996 16997 16946 17025 17031
* 16789 231
+ 16993 17017
= 17033 17034
* 16877 8
* 16877 5
* 16877 1
+ 17037 17038
= 17036 17039
all 17040
spec 74 16767 2097
spec 17041 51 17042
spec 17035 127 17043
subst 16989 16992 16946 17032 17044
refl 16956
law 17046
subst 16988 16954 16946 17045 17047
subst 16960 16961 16947 16986 17048
* 16923 1
+ 17017 358
= 17050 17051
* 16878 1
+ 17038 59
= 17053 17054
all 17055
spec 80 16767 2097
spec 17056 17 17057
spec 17052 2930 17058
subst 16945 16956 16947 17049 17059
subst 16945 16947 16783 16953 17060
refl 16942
law 17062
subst 16944 16936 16783 17061 17063
+ 1 16939
= 16940 17065
= 16938 1
* 64 51
* 64 127
+ 17068 17069
* 11330 51
* 11330 142
+ 17071 17072
= 17073 1
+ 64 17069
+ 11330 17072
= 17076 16803
* 11330 1
* 5 70
= 17078 17079
spec 85 5 16645
spec 17080 127 17081
refl 17075
law 17083
subst 17077 17069 16765 17082 17084
+ 1 17072
= 17073 17086
spec 53 64 2097
refl 17070
law 17089
subst 17087 17068 64 17088 17090
subst 17074 17075 16927 17085 17091
* 11330 231
+ 17071 17078
= 17093 17094
* 16766 8
* 16766 5
* 16766 1
+ 17097 17098
= 17096 17099
all 17100
spec 74 64 2097
spec 17101 51 17102
spec 17095 127 17103
subst 17067 17070 16927 17092 17104
refl 16937
law 17106
subst 17066 16935 16927 17105 17107
subst 16941 16942 16928 17064 17108
* 16924 1
+ 17078 17050
= 17110 17111
* 16834 1
+ 17098 59
= 17113 17114
all 17115
spec 80 64 2097
spec 17116 16920 17117
spec 17112 2930 17118
subst 16926 16937 16928 17109 17119
subst 16926 16928 16785 16934 17120
* 16921 403
* 16924 662
= 17123 17110
refl 17122
law 17125
subst 17124 403 2930 6285 17126
* 1 662
= 16778 17128
= 16777 1
+ 64 16767
+ 17131 17
+ 11330 16789
+ 17133 1
+ 11330 16817
= 17134 17135
spec 16913 16767 16914
spec 17136 17 17137
= 16777 2198
= 16776 1
* 1 16827
* 5 25
+ 11330 59
= 17142 17143
spec 73 5 8442
spec 17144 16766 17145
= 16776 59
= 16761 1
= 16761 42
spec 11995 17 11996
refl 546
law 17151
subst 17149 453 16766 17150 17152
subst 17148 16834 16827 16843 17153
refl 549
law 17155
subst 17147 546 16827 17154 17156
subst 17140 17141 17131 17146 17157
refl 550
law 17159
subst 17139 549 17131 17158 17160
subst 17130 17132 16921 17138 17161
refl 551
law 17163
subst 17129 550 16921 17162 17164
subst 16919 17122 16922 17127 17165
subst 16919 16922 16785 17121 17166
refl 552
law 17168
subst 16918 551 16785 17167 17169
subst 16781 16786 16775 16917 17170
subst 16780 552 16775 17171 17169
+ 16769 16827
+ 16767 17173
+ 16765 17174
+ 64 17175
+ 17 17176
+ 17 16788
+ 16791 17178
+ 16789 17179
+ 16787 17180
+ 11330 17181
+ 127 17182
= 17183 1
+ 17 17175
+ 64 17185
+ 127 17181
+ 11330 17187
= 17188 16803
= 17187 1
+ 17 17174
+ 16765 17191
+ 127 17180
+ 16787 17193
= 17194 16810
= 17193 1
+ 17 17173
+ 16767 17197
+ 127 17179
+ 16789 17199
= 17200 16817
= 17199 1
+ 16769 16828
+ 127 17178
+ 16791 17204
= 17205 16824
refl 17203
law 17207
subst 17206 16828 16771 16833 17208
+ 127 16824
+ 16791 128
= 17210 17211
spec 2240 16769 2241
spec 17212 16827 17213
subst 17202 17203 16772 17209 17214
refl 17198
law 17216
subst 17201 17197 16772 17215 17217
+ 127 16817
+ 16789 128
= 17219 17220
spec 2240 16767 2241
spec 17221 17173 17222
subst 17196 17198 16773 17218 17223
refl 17192
law 17225
subst 17195 17191 16773 17224 17226
+ 127 16810
+ 16787 128
= 17228 17229
spec 2240 16765 2241
spec 17230 17174 17231
subst 17190 17192 16774 17227 17232
refl 17186
law 17234
subst 17189 17185 16774 17233 17235
+ 127 16803
+ 11330 128
= 17237 17238
spec 2240 64 2241
spec 17239 17175 17240
subst 17184 17186 16775 17236 17241
= 16763 128
= 16762 1
+ 1 8336
+ 51 17245
* 17246 16827
* 5 142
+ 5 17248
+ 51 17249
* 17250 17178
= 17251 1
+ 16765 16946
+ 64 17253
+ 16827 17254
+ 16787 16948
+ 11330 17256
+ 17178 17257
= 17258 1
+ 16769 16766
+ 16767 17260
+ 16765 17261
+ 64 17262
+ 5 17263
+ 16791 16788
+ 16789 17265
+ 16787 17266
+ 11330 17267
+ 17 17268
= 17269 1
+ 5 17262
+ 64 17271
+ 17 17267
+ 11330 17273
= 17274 16803
= 17273 1
+ 5 17261
+ 16765 17277
+ 17 17266
+ 16787 17279
= 17280 16810
= 17279 1
+ 5 17260
+ 16767 17283
+ 17 17265
+ 16789 17285
= 17286 16817
+ 17 16824
+ 16791 25
= 17288 17289
spec 8227 16769 8228
spec 17290 16766 17291
refl 17284
law 17293
subst 17287 17283 17173 17292 17294
+ 17 16817
+ 16789 25
= 17296 17297
spec 8227 16767 8228
spec 17298 17260 17299
subst 17282 17284 17174 17295 17300
refl 17278
law 17302
subst 17281 17277 17174 17301 17303
+ 17 16810
+ 16787 25
= 17305 17306
spec 8227 16765 8228
spec 17307 17261 17308
subst 17276 17278 17175 17304 17309
refl 17272
law 17311
subst 17275 17271 17175 17310 17312
+ 17 16803
+ 11330 25
= 17314 17315
spec 8227 64 8228
spec 17316 17262 17317
subst 17270 17272 17176 17313 17318
+ 16766 17254
+ 5 17320
+ 16788 17257
+ 17 17322
= 17323 25
= 17322 1
+ 16766 17253
+ 64 17326
+ 16788 17256
+ 11330 17328
= 17329 16803
= 17328 1
+ 16766 16946
+ 16765 17332
+ 16788 16948
+ 16787 17334
= 17335 16810
= 17334 1
+ 16766 16769
+ 16767 17338
+ 16788 16791
+ 16789 17340
= 17341 16817
spec 16841 16769 16842
refl 17339
law 17344
subst 17342 17338 17260 17343 17345
+ 16788 16817
+ 16789 16839
= 17347 17348
+ 16011 8
+ 16011 1
+ 5 17351
= 17350 17352
all 17353
spec 34 16766 2097
spec 17354 16767 17355
spec 17349 16769 17356
subst 17337 17339 17261 17346 17357
refl 17333
law 17359
subst 17336 17332 17261 17358 17360
+ 16788 16810
+ 16787 16839
= 17362 17363
spec 17354 16765 17355
spec 17364 16946 17365
subst 17331 17333 17262 17361 17366
refl 17327
law 17368
subst 17330 17326 17262 17367 17369
+ 16788 16803
+ 11330 16839
= 17371 17372
spec 17354 64 17355
spec 17373 17253 17374
subst 17325 17327 17263 17370 17375
refl 17321
law 17377
subst 17324 17320 17263 17376 17378
+ 17178 1
+ 17 16839
= 17380 17381
spec 8241 16766 8242
spec 17382 17254 17383
subst 17259 17321 17264 17379 17384
subst 17259 17264 17176 17319 17385
* 51 16827
* 17245 16827
+ 17387 17388
* 51 17178
* 17249 17178
+ 17390 17391
= 17392 1
+ 16827 17388
+ 17178 17391
= 17395 17380
= 17391 1
+ 16765 16769
+ 17131 17398
+ 16787 16791
+ 17133 17400
= 17401 1
+ 16767 17398
+ 64 17403
+ 16789 17400
+ 11330 17405
= 17406 16803
+ 16789 16810
+ 16787 16817
= 17408 17409
+ 16877 1
+ 5 17411
= 16880 17412
all 17413
spec 34 16767 2097
spec 17414 16765 17415
spec 17410 16769 17416
refl 17404
law 17418
subst 17407 17403 17253 17417 17419
spec 17136 17398 17137
subst 17402 17404 17254 17420 17421
* 8336 16827
+ 17141 17423
* 5 17178
* 17248 17178
+ 17425 17426
= 17427 1
+ 17131 17423
+ 17133 17426
= 17430 17134
= 17426 1
* 8336 5
* 8336 16766
+ 17433 17434
* 17248 17
* 17248 16788
+ 17436 17437
= 17438 1
+ 16765 17434
+ 16787 17437
= 17441 16810
= 17437 1
* 127 16766
* 1 17444
* 142 16788
* 5 17446
= 17447 59
= 17446 1
* 453 127
* 11413 142
= 17451 8297
refl 17450
law 17453
subst 17452 453 16766 17150 17454
= 1 17451
* 11413 1
* 142 358
= 17457 17458
all 16657
spec 86 127 2097
spec 17460 17 17461
spec 17459 127 17462
subst 17456 17450 17444 17463 17454
subst 17449 17450 17001 17455 17464
subst 17449 17001 16768 17013 17465
refl 17445
law 17467
subst 17448 17444 16768 17466 17468
* 17248 1
* 5 7649
= 17470 17471
spec 85 127 16645
spec 17472 16766 17473
subst 17443 17445 16769 17469 17474
refl 17440
law 17476
subst 17442 17434 16769 17475 17477
+ 1 17437
= 17438 17479
= 17436 1
* 1 163
* 5 161
= 17483 59
refl 17482
law 17485
subst 17484 163 8323 11997 17486
spec 17472 5 17473
subst 17481 17482 16765 17487 17488
refl 17435
law 17490
subst 17480 17433 16765 17489 17491
subst 17439 17440 17398 17478 17492
* 17248 25
+ 17436 17470
= 17494 17495
* 17 469
* 17497 8
* 17497 5
* 17497 1
+ 17499 17500
= 17498 17501
all 17502
spec 74 8336 2097
spec 17503 5 17504
spec 17496 16766 17505
subst 17432 17435 17398 17493 17506
refl 17429
law 17508
subst 17431 17423 17398 17507 17509
+ 1 17426
= 17427 17511
refl 17424
law 17513
subst 17512 17141 17131 17146 17514
subst 17428 17429 17399 17510 17515
* 17249 1
+ 59 17470
= 17517 17518
spec 79 8336 16250
spec 17519 16827 17520
subst 17397 17424 17399 17516 17521
subst 17397 17399 17254 17422 17522
refl 17394
law 17524
subst 17396 17388 17254 17523 17525
+ 1 17391
= 17392 17527
= 17390 1
* 51 16766
+ 232 17530
* 51 16788
+ 6980 17532
= 17533 1
+ 5 17530
+ 17 17532
= 17536 25
spec 56 16766 2097
refl 17535
law 17539
subst 17537 17530 16766 17538 17540
+ 1 17532
= 17533 17542
refl 17531
law 17544
subst 17543 232 5 12148 17545
subst 17534 17535 16827 17541 17546
* 51 25
+ 6980 55
= 17548 17549
spec 10995 5 10996
spec 17550 16766 17551
subst 17529 17531 16827 17547 17552
refl 17389
law 17554
subst 17528 17387 16827 17553 17555
subst 17393 17394 17255 17526 17556
* 17250 1
+ 55 17517
= 17558 17559
spec 8372 17245 8373
spec 17560 16827 17561
subst 17252 17389 17255 17557 17562
subst 17252 17255 17176 17386 17563
* 17246 546
* 17250 16761
= 17566 17558
refl 17565
law 17568
subst 17567 546 16827 17154 17569
* 1 16761
= 16762 17571
= 767 1
+ 17245 51
+ 17249 51
= 17575 1
+ 51 8336
+ 1 17577
+ 5 231
= 17579 2192
spec 34 1 2097
spec 33 51 17581
spec 17580 8336 17582
+ 8336 51
+ 1 17584
+ 17248 51
+ 5 17586
= 17587 8
+ 17248 1
+ 1 17248
= 17589 17590
spec 15 8336 2097
spec 17591 51 17592
refl 17585
law 17594
subst 17588 17584 17577 17593 17595
+ 17249 1
+ 5 17589
= 17597 17598
spec 22 8336 16127
spec 17599 51 17600
subst 17576 17585 17578 17596 17601
subst 17576 17578 17246 17583 17602
s 17245
= 1 17575
+ 17245 0
s 17606
+ 17249 0
s 17608
= 17609 208
add0 17245
law 17611
refl 17607
law 17613
subst 17610 17606 17245 17612 17614
addS 17245 0
law 17616
subst 17576 17607 17604 17615 17617
refl 17574
law 17619
subst 17605 17574 17604 17618 17620
= 767 208
= 669 1
* 2930 1
* 5314 5
= 17625 1
+ 55 358
+ 232 8777
= 17628 1
+ 1 358
+ 5 8777
= 17631 8
spec 11995 1 11996
refl 17630
law 17634
subst 17632 358 8336 17633 17635
+ 1 8777
= 17628 17637
refl 17627
law 17639
subst 17638 55 1 8361 17640
subst 17629 17630 17245 17636 17641
spec 12155 1 12156
subst 17626 17627 17245 17642 17643
= 669 64
refl 408
law 17646
subst 17645 403 2930 6285 17647
subst 17623 17624 17245 17644 17648
refl 545
law 17650
subst 17622 408 17245 17649 17651
subst 17573 17604 17574 17621 17652
subst 17573 17574 17246 17603 17653
refl 547
law 17655
subst 17572 545 17246 17654 17656
subst 17244 17565 17247 17570 17657
subst 17244 17247 17176 17564 17658
refl 548
law 17660
subst 17243 547 17176 17659 17661
subst 16764 17177 16775 17242 17662
subst 16764 16775 552 17172 17663
gen 17664
gen 17665
gen 17666
gen 17667
mp 557 16760 17668
intro 17669
imp 524 15565
all 17671
imp 17672 89
all 17673
imp 17674 89
imp 219 17675
all 17676
spec 17676 1 2097
mp 107 17678 11897
intro 17679
imp 407 15565
all 17681
imp 17682 89
all 17683
imp 17684 89
imp 484 17685
imp 17676 17686
all 17687
imp 4324 535
all 17689
imp 17690 89
all 17691
imp 17692 89
imp 112 17693
ind 17676
* 6 127
s 17696
* 17697 1
* 252 0
s 17699
= 17698 17700
imp 17701 89
all 17702
imp 17703 89
imp 4324 17704
all 17705
spec 17691 0 2097
mp 17706 17707 10761
intro 17708
intro 17709
mp 17694 17695 17710
spec 14791 5 14792
mp 117 17712 14794
mp 484 17713 2097
mp 219 2097 17714
* 14286 17
s 17716
= 15575 17717
imp 17718 89
all 17719
imp 17720 89
imp 4285 17721
all 17722
imp 17723 89
all 17724
imp 17725 89
* 489 5
= 17727 15758
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
* 615 5
= 17734 15769
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 1902 17741
imp 11555 17742
imp 14284 17743
imp 7687 17744
imp 3556 4504
imp 349 17746
all 17747
* 786 5
s 15794
= 17749 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 484 17757
imp 14407 17758
imp 17748 17759
imp 14330 17760
all 17761
= 231 620
imp 17763 89
all 17764
imp 17765 89
= 59 791
imp 17767 89
all 17768
imp 17769 89
imp 468 17770
imp 349 17771
all 17772
* 819 5
* 13622 1
s 17775
= 17774 17776
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 484 17783
imp 480 17784
imp 17773 17785
imp 17766 17786
all 17787
all 17788
spec 505 127 2097
spec 17789 17 17790
spec 17762 17 17791
spec 17745 5 17792
mp 464 17793 2097
mp 476 17794 2097
mp 3237 17795 3392
mp 841 17796 2097
* 15899 17
s 17798
= 15927 17799
imp 17800 89
all 17801
imp 17802 89
imp 4368 17803
all 17804
imp 17805 89
all 17806
imp 17807 89
* 14546 1
* 14577 17
s 17810
= 17809 17811
imp 17812 89
all 17813
imp 17814 89
imp 4649 17815
all 17816
imp 17817 89
all 17818
imp 17819 89
* 142 17799
+ 17821 17
* 15899 17822
s 17823
= 15927 17824
imp 17825 89
all 17826
imp 17827 89
imp 4368 17828
all 17829
* 17 15758
+ 17831 1
spec 17818 17832 2097
* 819 1
= 17834 5
imp 17835 89
all 17836
imp 17837 89
s 16003
* 15624 17839
* 127 17839
+ 17841 5
* 14286 17842
s 17843
= 1 17824
* 15899 1
s 17846
* 142 17847
+ 17848 1
* 15899 17849
s 17850
* 15901 17847
= 17851 17852
* 14577 1
s 17854
* 5 17855
+ 17856 1
* 14577 17857
s 17858
* 14577 5
s 17860
* 17861 17855
= 17859 17862
all 17863
spec 516 14286 2097
spec 17864 127 17865
spec 17853 5 17866
refl 17844
law 17868
subst 17845 17844 17840 17867 17869
imp 4378 89
* 15901 17799
= 15927 17872
imp 17873 89
all 17874
imp 17875 89
* 14577 469
s 17877
= 17834 17878
imp 17879 89
all 17880
imp 17881 89
* 17878 5
= 17834 17883
imp 17884 89
all 17885
imp 17886 89
imp 17882 17887
= 15851 17
imp 17889 89
all 17890
imp 17891 89
= 15851 69
imp 17893 89
all 17894
imp 17895 89
imp 17892 17896
all 17897
* 208 613
s 17899
spec 369 17900 2097
spec 17898 15624 17901
spec 17888 17839 17902
= 17809 17878
imp 17904 89
all 17905
imp 17906 89
imp 4622 17907
spec 17908 1 2097
spec 224 142 12702
spec 372 1 2097
spec 371 142 17911
mp 4368 17912 2097
mp 1954 17910 17913
mp 17871 17914 2097
mp 4614 17909 17915
mp 15931 17903 17916
mp 17876 2097 17917
intro 17918
* 14577 127
s 17920
* 17878 17921
= 17809 17922
imp 17923 89
all 17924
imp 17925 89
subst 952 1 142 2097 4162
* 874 791
s 17928
* 17929 1
= 17930 5
imp 17931 89
all 17932
imp 17933 89
* 17839 15624
= 1 17872
* 15901 1
* 1 15901
= 17937 17938
spec 66 15624 2097
spec 17939 17839 17940
refl 17840
law 17942
subst 17936 17840 17935 17941 17943
* 13592 1
= 17945 17799
imp 17946 89
all 17947
imp 17948 89
= 17930 17921
imp 17950 89
all 17951
imp 17952 89
* 17921 5
= 17930 17954
imp 17955 89
all 17956
imp 17957 89
imp 17953 17958
* 1609 824
s 17960
* 17961 1
= 17962 17
imp 17963 89
all 17964
imp 17965 89
= 17962 69
imp 17967 89
all 17968
imp 17969 89
imp 17966 17970
all 17971
spec 369 13563 2097
spec 17972 17839 17973
spec 17959 15624 17974
* 13563 17
= 17976 17839
spec 17947 17 2097
mp 17977 17978 2097
intro 17979
mp 17949 17975 17980
subst 17934 17935 17840 17944 17981
subst 17926 142 1 17927 17982
mp 17876 2097 17983
intro 17984
mp 17871 17919 17985
intro 17986
dne 17987
subst 17838 17840 17844 17870 17988
intro 17989
gen 17990
mp 17830 17833 17991
intro 17992
mp 17820 2097 17993
intro 17994
gen 17995
mp 17730 2097 17996
intro 17997
dne 17998
mp 17808 2097 17999
intro 18000
gen 18001
mp 17733 17797 18002
intro 18003
dne 18004
mp 17726 2097 18005
intro 18006
gen 18007
mp 17674 17715 18008
intro 18009
dne 18010
intro 18011
intro 18012
gen 18013
mp 17688 17711 18014
mp 17677 17680 18015
intro 18016
intro 18017
gen 18018
gen 18019
mp 544 17670 18020
intro 18021
* 17 11950
+ 18023 5
* 127 18024
s 18025
= 18026 1
* 5 1123
* 1 18028
+ 8296 11330
+ 18029 18030
+ 51 18031
s 453
* 18033 11950
= 1 18034
= 18034 1
+ 51 11330
+ 51 8296
* 18037 18038
+ 51 16766
* 18040 11984
= 18041 1
+ 18029 11330
+ 18038 18043
* 5 16768
+ 18045 16766
+ 11984 18046
= 18047 1
+ 8296 18043
+ 51 18049
+ 8323 18046
+ 51 18051
= 18052 231
+ 18045 1
+ 8323 18054
+ 18045 8325
= 18055 18056
+ 11988 8
+ 5 11989
= 18058 18059
all 18060
spec 34 8296 2097
spec 18061 18029 18062
spec 18057 11330 18063
refl 18050
law 18065
subst 18053 18049 18031 18064 18066
+ 11984 1
+ 51 8325
= 18068 18069
spec 2194 8296 2195
spec 18070 18043 18071
subst 18048 18050 18032 18067 18072
* 51 18038
* 11330 18038
+ 18074 18075
* 51 11984
* 16766 11984
+ 18077 18078
= 18079 1
+ 18038 18075
+ 11984 18078
= 18082 18068
= 18078 1
+ 11330 18029
+ 16766 1
+ 1 16766
= 18086 18087
spec 15 11330 2097
spec 18088 18029 18089
* 11330 8296
+ 17071 18091
* 16766 51
* 16766 8323
+ 18093 18094
= 18095 1
+ 11330 18091
+ 16766 18094
= 18098 18086
= 18094 1
* 1 1123
* 5 18101
* 5 11376
* 17 18103
= 18104 1
* 64 1123
spec 17080 1123 17081
* 59 1123
* 69 11376
* 1 11376
= 18109 18110
refl 18108
law 18112
subst 18111 59 64 11335 18113
= 1 18109
* 163 1
* 127 59
= 18116 18117
all 18118
spec 86 5 2097
spec 18119 1 18120
spec 84 1123 18121
subst 18115 18108 18102 18122 18113
subst 18105 18108 18106 18114 18123
subst 18105 18106 18029 18107 18124
* 17 8296
* 5 18126
* 127 8323
* 17 18128
= 18129 70
= 18128 1
* 8296 17
* 8323 1
* 5 358
= 18133 18134
spec 85 17 16645
spec 18135 17 18136
* 70 17
* 163 127
= 18139 8336
refl 18138
law 18141
subst 18140 70 8296 8339 18142
= 1 18139
spec 17010 1 17011
spec 18118 17 18145
subst 18144 18138 18126 18146 18142
subst 18131 18138 18132 18143 18147
subst 18131 18132 18101 18137 18148
refl 18127
law 18150
subst 18130 18126 18101 18149 18151
* 17 358
= 17098 18153
spec 18119 17 18120
spec 18154 8296 18155
subst 18100 18127 18102 18152 18156
subst 18100 18102 18029 18125 18157
refl 18097
law 18159
subst 18099 18091 18029 18158 18160
+ 1 18094
= 18095 18162
spec 53 11330 2097
refl 18092
law 18165
subst 18163 17071 11330 18164 18166
subst 18096 18097 18085 18161 18167
* 16766 231
+ 18093 17098
= 18169 18170
* 16788 8
* 16788 5
+ 18173 17006
= 18172 18174
all 18175
spec 74 11330 2097
spec 18176 51 18177
spec 18171 8296 18178
subst 18084 18092 18085 18168 18179
subst 18084 18085 18043 18090 18180
refl 18081
law 18182
subst 18083 18075 18043 18181 18183
+ 1 18078
= 18079 18185
= 18077 1
* 51 8296
+ 1020 18188
* 51 8323
+ 1020 18190
= 18191 1
+ 51 18188
+ 51 18190
= 18194 231
spec 56 8296 2097
refl 18193
law 18197
subst 18195 18188 8296 18196 18198
+ 1 18190
= 18191 18200
refl 18189
law 18202
subst 18201 1020 51 9878 18203
subst 18192 18193 18038 18199 18204
spec 10991 8296 10997
subst 18187 18189 18038 18205 18206
refl 18076
law 18208
subst 18186 18074 18038 18207 18209
subst 18080 18081 18044 18184 18210
* 18040 1
+ 55 17098
= 18212 18213
spec 8372 11330 8373
spec 18214 18038 18215
subst 18042 18076 18044 18211 18216
subst 18042 18044 18032 18073 18217
* 18037 507
* 18040 11950
= 18220 18212
= 11950 1
+ 8296 51
+ 1 8323
= 8325 18224
spec 15 8296 2097
spec 18225 51 18226
s 8296
= 1 11987
= 11987 1
+ 8296 0
s 18231
= 12008 208
add0 8296
law 18234
refl 18232
law 18236
subst 18233 18231 8296 18235 18237
addS 8296 0
law 18239
subst 18230 18232 18228 18238 18240
refl 18223
law 18242
subst 18229 18223 18228 18241 18243
= 11950 208
refl 507
law 18246
subst 18245 70 8296 8339 18247
subst 18222 18228 18223 18244 18248
subst 18222 18223 18038 18227 18249
refl 18219
law 18251
subst 18221 507 18038 18250 18252
* 1 11950
= 18034 18254
= 18033 1
+ 11330 51
spec 18088 51 18089
s 11330
+ 16766 51
= 1 18260
= 18260 1
+ 11330 0
s 18263
+ 16766 0
s 18265
= 18266 208
add0 11330
law 18268
refl 18264
law 18270
subst 18267 18263 11330 18269 18271
addS 11330 0
law 18273
subst 18262 18264 18259 18272 18274
refl 18257
law 18276
subst 18261 18257 18259 18275 18277
= 18033 208
spec 8337 5 8338
refl 512
law 18281
subst 18279 69 11330 18280 18282
subst 18256 18259 18257 18278 18283
subst 18256 18257 18037 18258 18284
refl 513
law 18286
subst 18255 512 18037 18285 18287
subst 18036 18219 18039 18253 18288
subst 18036 18039 18032 18218 18289
subst 18035 513 18032 18290 18287
+ 18031 51
+ 8323 16766
+ 18045 18293
+ 18294 51
= 18295 1
+ 51 18030
+ 18029 18297
+ 18045 231
+ 51 18054
= 18299 18300
* 17 16790
+ 18302 8
+ 18302 1
+ 5 18304
= 18303 18305
all 18306
spec 34 18029 2097
spec 18307 51 18308
spec 18301 18030 18309
+ 18030 51
+ 18029 18311
+ 18293 51
+ 18045 18313
= 18314 18054
= 18313 1
+ 8296 18037
+ 8323 231
= 18318 18069
spec 18061 51 18062
spec 18319 11330 18320
+ 8296 18257
+ 8323 18260
= 18323 8325
refl 18322
law 18325
subst 18324 18257 18037 18258 18326
+ 18293 1
+ 8323 18086
= 18328 18329
+ 11988 5
+ 18331 1
= 18332 18058
all 18333
spec 23 8296 2097
spec 18334 11330 18335
spec 18330 51 18336
subst 18316 18322 18317 18327 18337
subst 18316 18317 18297 18321 18338
refl 18312
law 18340
subst 18315 18311 18297 18339 18341
+ 18294 1
+ 18045 18328
= 18343 18344
+ 18302 5
+ 18346 1
= 18347 18303
all 18348
spec 23 18029 2097
spec 18349 18030 18350
spec 18345 51 18351
subst 18296 18312 18298 18342 18352
subst 18296 18298 18032 18310 18353
s 18031
= 1 18295
+ 18031 0
s 18357
+ 18294 0
s 18359
= 18360 208
add0 18031
law 18362
refl 18358
law 18364
subst 18361 18357 18031 18363 18365
addS 18031 0
law 18367
subst 18296 18358 18355 18366 18368
refl 18292
law 18370
subst 18356 18292 18355 18369 18371
= 18026 208
= 18025 1
* 1 11330
+ 18375 5
+ 1 18376
* 17 18377
* 5 16766
+ 18379 17
+ 5 18380
* 127 18381
= 18382 1
* 17 18376
+ 70 18384
* 127 18380
+ 163 18386
= 18387 1
+ 8296 18384
+ 8323 18386
= 18390 8325
= 18386 1
* 17 18375
+ 18393 69
* 127 18379
+ 18395 453
= 18396 1
+ 18029 69
+ 18045 453
= 18399 18054
refl 18398
law 18401
subst 18400 69 11330 18280 18402
+ 1 453
= 18396 18404
= 18395 1
* 17 11330
* 1 18407
* 5 17444
= 18409 59
= 17444 1
* 11330 17
spec 18154 17 18155
* 69 17
= 17450 8336
refl 18414
law 18416
subst 18415 69 11330 18280 18417
= 1 17450
* 453 1
* 127 70
= 18420 18421
spec 17010 5 17011
spec 18422 17 18423
subst 18419 18414 18407 18424 18417
subst 18411 18414 18412 18418 18425
subst 18411 18412 18028 18413 18426
refl 18408
law 18428
subst 18410 18407 18028 18427 18429
* 8296 11330
spec 18135 11330 18136
* 70 11330
* 163 16766
= 18434 16767
refl 18433
law 18436
subst 18435 70 8296 8339 18437
= 1 18434
spec 18118 11330 18145
subst 18439 18433 18393 18440 18437
subst 18406 18433 18431 18438 18441
subst 18406 18431 18408 18432 18442
subst 18406 18408 18029 18430 18443
refl 18394
law 18445
subst 18405 18393 18029 18444 18446
subst 18397 18398 18043 18403 18447
+ 18379 1
* 127 18449
+ 18395 358
= 18450 18451
spec 16979 18375 16980
spec 18452 5 18453
subst 18392 18394 18043 18448 18454
refl 18389
law 18456
subst 18391 18384 18043 18455 18457
+ 1 18386
= 18387 18459
refl 18385
law 18461
subst 18460 70 8296 8339 18462
subst 18388 18389 18049 18458 18463
spec 16979 1 16980
spec 16193 18376 18465
subst 18383 18385 18049 18464 18466
subst 18383 18049 18031 18064 18467
= 18025 358
= 18024 1
+ 18376 1
+ 18380 5
= 18472 1
+ 18375 13
+ 18379 8
+ 5 18449
= 18475 18476
* 17 16788
+ 18478 8
+ 18478 1
+ 5 18480
= 18479 18481
all 18482
spec 34 18375 2097
spec 18483 1 18484
spec 18477 5 18485
+ 18375 8
+ 18379 18
= 18488 18449
refl 18487
law 18490
subst 18489 8 13 16370 18491
+ 18380 1
+ 18379 25
= 18493 18494
+ 18478 5
+ 18496 1
= 18497 18479
all 18498
spec 23 18375 2097
spec 18499 5 18500
spec 18495 1 18501
subst 18473 18487 18474 18492 18502
subst 18473 18474 18377 18486 18503
= 18024 13
= 18023 1
* 5 18038
* 17 11984
= 18508 1
+ 5 18375
spec 7600 18375 7601
* 5 8296
+ 8432 18512
* 17 8323
+ 16180 18514
= 18515 1
+ 5 18512
+ 17 18514
= 18518 25
= 18514 1
* 64 17
spec 17080 17 17081
* 59 17
* 69 127
= 18524 8336
refl 18523
law 18526
subst 18525 59 64 11335 18527
= 1 18524
spec 84 17 18121
subst 18529 18523 18512 18530 18527
subst 18520 18523 18521 18528 18531
subst 18520 18521 18375 18522 18532
refl 18517
law 18534
subst 18519 18512 18375 18533 18535
+ 1 18514
= 18515 18537
refl 18513
law 18539
subst 18538 8432 5 11362 18540
subst 18516 18517 18510 18536 18541
spec 16209 8296 16210
subst 18509 18513 18510 18542 18543
subst 18509 18510 18376 18511 18544
= 18023 70
refl 508
law 18547
subst 18546 507 18038 18250 18548
subst 18506 18507 18376 18545 18549
refl 509
law 18551
subst 18505 508 18376 18550 18552
subst 18470 18471 18377 18504 18553
refl 510
law 18555
subst 18469 509 18377 18554 18556
subst 18374 18378 18031 18468 18557
refl 511
law 18559
subst 18373 510 18031 18558 18560
subst 18027 18355 18292 18372 18561
subst 18027 18292 18032 18354 18562
subst 18027 18032 513 18291 18563
gen 18564
gen 18565
gen 18566
mp 517 18022 18567
intro 18568
* 9216 5
* 13563 1
s 18571
= 18570 18572
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
= 58 469
imp 18580 89
all 18581
spec 14283 208 2097
spec 340 1 2097
mp 340 18583 18584
imp 736 201
imp 14174 18586
spec 4344 17 4345
spec 18587 127 18588
+ 208 5
= 18590 17
spec 522 5 2097
+ 6 17
= 18593 1
+ 51 13
+ 183 5
= 1 18596
= 18596 1
+ 2181 5
= 18599 1
+ 51 18
= 18601 231
refl 2192
law 18603
subst 18602 8 13 16370 18604
+ 2181 1
= 18606 8222
spec 2194 5 2195
spec 18607 1 18608
subst 18600 2192 18595 18605 18609
= 18596 13
refl 7
law 18612
subst 18611 6 2190 7617 18613
subst 18598 2191 18595 18610 18614
subst 18597 7 18595 18615 18613
+ 231 5
spec 2193 5 12441
= 18593 42
refl 18590
law 18620
subst 18619 208 231 5000 18621
subst 18594 18617 18595 18618 18622
subst 18594 18595 7 18616 18623
subst 18594 7 17 2097 18624
mp 18591 18592 18625
intro 18626
mp 524 18589 18627
mp 11452 18628 2097
mp 1902 18585 18629
* 14428 5
s 17945
= 18631 18632
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
* 9216 1
* 9215 9215
* 9215 18641
s 18642
= 18640 18643
imp 18644 89
all 18645
= 231 9215
imp 18647 89
all 18648
imp 18649 89
spec 451 485 2097
spec 10427 469 10428
mp 4818 18652 4820
mp 14330 18653 2097
mp 18650 18651 18654
* 664 791
s 18656
* 18657 5
s 17930
= 18658 18659
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
* 662 14427
* 11713 18667
+ 18668 5
* 14428 18669
= 18670 18632
imp 18671 89
all 18672
imp 18673 89
* 403 9215
* 1659 18675
+ 18676 1
spec 18664 18677 2097
* 9216 18677
* 13563 18676
s 18680
= 18679 18681
spec 18672 18676 2097
= 18670 1
* 9216 18676
+ 18685 18640
* 14428 18668
+ 18687 18631
= 18688 1
+ 18685 18643
* 14427 14427
* 14427 18691
s 18692
+ 18687 18693
= 18694 1
* 614 18676
s 18696
+ 18685 18697
* 13501 18668
s 18699
+ 18687 18700
= 18701 1
+ 9216 614
* 18703 18676
s 18704
+ 14428 13501
* 18706 18668
s 18707
* 1 18668
s 18709
= 18708 18710
= 1 13592
= 13592 1
+ 403 183
* 18714 613
s 18715
+ 662 403
* 18717 620
s 18718
= 18719 1
+ 9215 614
s 18721
= 1 18706
+ 14428 1
+ 14427 1
s 18725
= 18724 18726
spec 11 9215 2097
spec 18727 614 18728
refl 18703
law 18730
subst 18723 18703 18722 18729 18731
= 18719 208
* 18717 1
+ 672 408
= 18734 18735
+ 664 5
* 18737 1
+ 8641 59
= 18738 18739
all 18740
spec 80 403 2097
spec 18741 183 18742
spec 18736 613 18743
refl 18716
law 18745
subst 18733 18715 18721 18744 18746
subst 18720 18722 18703 18732 18747
* 1 620
s 18749
= 13592 18750
+ 403 17
s 18752
= 1 18717
addS 403 17
law 18755
refl 18714
law 18757
subst 18754 18714 18753 18756 18758
= 664 208
+ 662 127
= 1 18761
refl 18752
law 18763
subst 18762 18752 142 2097 18764
refl 662
law 18766
subst 18760 142 18752 18765 18767
subst 16341 18753 18714 18759 18768
refl 13563
law 18770
subst 18751 662 18714 18769 18771
subst 18713 18716 18703 18748 18772
subst 18712 13563 18703 18773 18771
refl 18705
law 18775
subst 18711 18703 13563 18774 18776
+ 18685 18696
s 18778
+ 18687 18699
s 18780
= 18781 208
= 1 18707
* 18706 1
* 14428 1
* 13501 1
+ 18785 18786
= 18784 18787
+ 18657 5
* 18789 1
* 18657 1
+ 18791 59
= 18790 18792
all 18793
spec 80 9216 2097
spec 18794 614 18795
spec 18788 18676 18796
refl 18704
law 18798
subst 18783 18704 18778 18797 18799
refl 18779
law 18801
subst 18782 18778 18704 18800 18802
addS 18685 18696
law 18804
subst 18702 18779 18705 18803 18805
subst 18702 18705 18681 18777 18806
+ 18687 208
= 18694 18808
= 1 18699
= 18699 1
* 183 1659
* 613 18675
* 18812 18813
* 620 18667
* 1 18815
= 18816 18692
* 403 11713
= 1 18818
= 18818 1
* 403 1202
* 662 8976
= 18822 672
refl 18821
law 18824
subst 18823 1202 613 2097 18825
+ 18379 8323
+ 11330 18827
+ 5 18828
= 1 18822
= 18822 1
+ 5 11330
* 2930 18832
* 5314 16770
= 18834 1
+ 18832 18827
+ 16770 1
+ 17 18086
= 18837 18838
spec 8241 11330 8242
spec 18839 18827 18840
* 51 18832
* 127 18832
+ 18842 18843
* 51 16770
* 142 16770
+ 18845 18846
= 18847 1
+ 18832 18843
+ 16770 18846
= 18850 18837
= 18846 1
+ 8323 18379
spec 11991 18379 11992
* 127 11330
+ 163 18855
* 142 16766
+ 161 18857
= 18858 1
+ 8323 18855
+ 11988 18857
= 18861 11989
= 18857 1
* 5 453
* 17 11413
= 18865 70
refl 18864
law 18867
subst 18866 453 16766 17150 18868
* 8323 17
* 11988 1
* 17 7649
= 18871 18872
spec 18119 127 18120
spec 18873 17 18874
* 163 17
* 161 127
= 18877 8336
refl 18876
law 18879
subst 18878 163 8323 11997 18880
= 1 18877
* 161 1
* 142 70
= 18883 18884
spec 17460 5 17461
spec 18885 17 18886
subst 18882 18876 18855 18887 18880
subst 18863 18876 18870 18881 18888
subst 18863 18870 18864 18875 18889
subst 18863 18864 18379 18869 18890
refl 18860
law 18892
subst 18862 18855 18379 18891 18893
+ 1 18857
= 18858 18895
refl 18856
law 18897
subst 18896 163 8323 11997 18898
subst 18859 18860 18853 18894 18899
* 142 25
+ 161 7649
= 18901 18902
* 469 8
+ 8319 7658
= 18904 18905
all 18906
spec 74 127 2097
spec 18907 5 18908
spec 18903 11330 18909
subst 18852 18856 18853 18900 18910
subst 18852 18853 18827 18854 18911
refl 18849
law 18913
subst 18851 18843 18827 18912 18914
+ 1 18846
= 18847 18916
= 18845 1
* 51 11330
+ 232 18919
+ 6980 17530
= 18921 1
+ 5 18919
+ 17 17530
= 18924 25
spec 56 11330 2097
refl 18923
law 18927
subst 18925 18919 11330 18926 18928
+ 1 17530
= 18921 18930
refl 18920
law 18932
subst 18931 232 5 12148 18933
subst 18922 18923 18832 18929 18934
spec 17550 11330 17551
subst 18918 18920 18832 18935 18936
refl 18844
law 18938
subst 18917 18842 18832 18937 18939
subst 18848 18849 18836 18915 18940
spec 12155 18832 12156
subst 18835 18844 18836 18941 18942
subst 18835 18836 18829 18841 18943
* 2930 1202
* 5314 8976
= 18946 12153
= 8976 1
* 2181 5
* 2930 17
= 18950 1
+ 232 69
+ 6980 453
= 18953 1
+ 5 69
+ 17 453
= 18956 25
refl 18955
law 18958
subst 18957 69 11330 18280 18959
= 18953 18404
refl 18952
law 18962
subst 18961 232 5 12148 18963
subst 18954 18955 18832 18960 18964
= 17624 17627
spec 8372 17 8373
spec 18966 5 18967
subst 18951 18952 18832 18965 18968
= 8976 8296
refl 1202
law 18971
subst 18970 183 2181 3003 18972
subst 18948 18949 18832 18969 18973
refl 18945
law 18975
subst 18947 1202 18832 18974 18976
* 1 8976
= 18822 18978
subst 18979 403 2930 6285 18825
subst 18831 18945 18833 18977 18980
subst 18831 18833 18829 18944 18981
subst 18830 18821 18829 18982 18825
* 2181 12131
+ 17 11988
* 2930 18985
= 18986 1
+ 11330 18379
+ 12131 18988
+ 16766 18478
+ 18985 18990
= 18991 1
+ 8323 18988
+ 5 18993
+ 11988 18990
+ 17 18995
= 18996 25
= 18995 1
+ 11330 18853
+ 11988 18478
+ 16766 19000
= 19001 18086
refl 18999
law 19003
subst 19002 18853 18827 18854 19004
+ 11988 18086
+ 16766 11989
= 19006 19007
+ 16893 8
+ 16893 1
+ 5 19010
= 19009 19011
all 19012
spec 34 8323 2097
spec 19013 11330 19014
spec 19008 18379 19015
subst 18998 18999 18828 19005 19016
refl 18994
law 19018
subst 18997 18993 18828 19017 19019
+ 18985 1
+ 17 11989
= 19021 19022
spec 8241 8323 8242
spec 19023 18988 19024
subst 18992 18994 18829 19020 19025
* 51 12131
* 17 12131
+ 19027 19028
* 51 18985
* 127 18985
+ 19030 19031
= 19032 1
+ 12131 19028
+ 18985 19031
= 19035 19021
= 19031 1
+ 69 18514
* 127 11988
+ 453 19039
= 19040 1
+ 11330 18514
+ 16766 19039
= 19043 18086
= 19039 1
* 11330 127
spec 18154 127 18155
* 453 142
= 19048 8297
refl 18524
law 19050
subst 19049 69 11330 18280 19051
= 1 19048
spec 18422 127 18423
subst 19053 18524 18514 19054 19051
subst 19045 18524 19046 19052 19055
subst 19045 19046 18379 19047 19056
refl 19042
law 19058
subst 19044 18514 18379 19057 19059
+ 1 19039
= 19040 19061
refl 19038
law 19063
subst 19062 69 11330 18280 19064
subst 19041 19042 18988 19060 19065
* 127 25
+ 453 358
= 19067 19068
spec 16979 5 16980
spec 19069 8323 19070
subst 19037 19038 18988 19066 19071
refl 19034
law 19073
subst 19036 19028 18988 19072 19074
+ 1 19031
= 19032 19076
= 19030 1
+ 232 18190
* 51 11988
+ 6980 19080
= 19081 1
+ 5 18190
+ 17 19080
= 19084 25
spec 56 8323 2097
refl 19083
law 19087
subst 19085 18190 8323 19086 19088
+ 1 19080
= 19081 19090
refl 19079
law 19092
subst 19091 232 5 12148 19093
subst 19082 19083 12131 19089 19094
spec 17550 8323 17551
subst 19078 19079 12131 19095 19096
refl 19029
law 19098
subst 19077 19027 12131 19097 19099
subst 19033 19034 18989 19075 19100
spec 18966 12131 18967
subst 18987 19029 18989 19101 19102
subst 18987 18989 18829 19026 19103
* 2181 1659
* 2930 11713
= 19106 17624
refl 19105
law 19108
subst 19107 1659 12131 12163 19109
* 1 11713
= 18818 19111
refl 18812
law 19113
subst 19112 183 2181 3003 19114
subst 18820 19105 18984 19110 19115
subst 18820 18984 18829 19104 19116
subst 18820 18829 18821 18983 19117
subst 18820 18821 9215 18826 19118
subst 18819 18812 9215 19119 19114
* 14427 1
= 19121 18692
= 1 18815
= 18815 1
* 613 403
* 19125 9215
* 620 662
* 19127 14427
* 1 14427
= 19128 19129
= 10262 18749
spec 66 613 2097
spec 19131 403 19132
refl 19126
law 19134
subst 19130 19125 9215 19133 19135
= 1 19128
* 19127 1
* 620 672
= 19138 19139
* 791 5
* 19141 1
* 791 59
= 19142 19143
all 19144
spec 86 613 2097
spec 19145 403 19146
spec 19140 9215 19147
subst 19137 19126 18813 19148 19135
subst 19124 19126 18641 19136 19149
refl 18813
law 19151
subst 19123 18813 18641 19150 19152
refl 18642
law 19154
subst 19122 18641 18813 19153 19155
subst 18817 9215 18812 19120 19156
* 11713 1
* 13501 19158
* 18818 10262
= 19159 19160
* 13547 59
* 791 1
* 669 19163
= 19162 19164
all 19165
* 6877 59
* 1268 70
= 19167 19168
all 19169
all 19170
spec 459 183 2097
spec 19171 613 19172
spec 19166 1659 19173
spec 19161 18675 19174
subst 18811 18814 18642 19157 19175
refl 18696
law 19177
subst 18810 18696 18642 19176 19178
refl 18690
law 19180
subst 18809 18642 18696 19179 19181
subst 18695 18698 18681 18807 19182
+ 18687 1
= 18688 19184
refl 18686
law 19186
subst 19185 18640 18643 2097 19187
subst 18689 18690 18681 19183 19188
+ 18668 1
* 14428 19190
+ 18687 18785
= 19191 19192
* 18657 8
+ 18658 18791
= 19194 19195
all 19196
spec 74 9216 2097
spec 19197 18676 19198
spec 19193 1 19199
subst 18684 18686 18681 19189 19200
mp 18682 18683 19201
intro 19202
mp 18674 18678 19203
intro 19204
mp 18666 2097 19205
intro 19206
gen 19207
mp 18646 18655 19208
intro 19209
dne 19210
mp 18639 2097 19211
intro 19212
gen 19213
mp 18582 18630 19214
intro 19215
dne 19216
mp 18579 2097 19217
intro 19218
gen 19219
mp 483 2097 19220
intro 19221
dne 19222
intro 19223
intro 19224
intro 19225
intro 19226
gen 19227
gen 19228
gen 19229
gen 19230
mp 506 18569 19231
intro 19232
* 11413 69
= 19234 1
* 127 83
* 127 69
* 142 19237
= 19238 1
* 127 17079
* 161 163
= 1 19241
spec 18885 70 18886
refl 455
law 19244
subst 19242 455 19240 19243 19245
= 19238 7649
= 19237 1
* 17 163
= 1 19249
= 19249 1
= 19249 70
refl 17079
law 19253
subst 19252 70 8296 8339 19254
subst 19251 18512 18375 18533 19255
subst 19250 17079 18375 19256 19254
* 17 64
= 18855 1
* 1 69
= 18864 59
refl 19260
law 19262
subst 19261 69 11330 18280 19263
* 8296 5
spec 18135 5 18136
* 70 5
= 18876 8296
refl 19267
law 19269
subst 19268 70 8296 8339 19270
= 1 18876
spec 18118 5 18145
subst 19272 19267 19258 19273 19270
subst 19259 19267 19265 19271 19274
subst 19259 19265 19260 19266 19275
subst 19259 19260 18375 19264 19276
= 19237 358
refl 83
law 19279
subst 19278 59 64 11335 19280
subst 19248 19258 18375 19277 19281
subst 19248 18375 17079 19257 19282
refl 19236
law 19284
subst 19247 83 17079 19283 19285
subst 19239 19240 455 19246 19286
spec 17459 59 17462
subst 19235 19236 455 19287 19288
gen 19289
gen 19290
gen 19291
gen 19292
mp 460 19233 19293
intro 19294
spec 442 1 2097
mp 349 19296 2097
* 17 1123
s 19298
= 1295 19299
imp 19300 89
all 19301
imp 19302 89
s 59
* 6 19304
= 19305 446
spec 19301 19304 2097
s 64
* 208 19308
* 1 11167
s 19310
= 19309 19311
subst 278 5 208 2097 3025
* 6 5
s 19314
* 285 19315
= 19316 1
+ 11167 19310
+ 11167 19318
+ 11167 19319
+ 1 19320
+ 1 19321
+ 1 19322
+ 51 19323
+ 51 19324
* 208 11661
s 19326
* 6 1034
s 19328
= 1 19329
= 19329 1
+ 19324 51
+ 444 445
+ 444 19333
+ 444 19334
+ 5 19335
+ 5 19336
+ 5 19337
+ 51 19338
+ 19339 51
= 19340 1
+ 19323 51
+ 51 19342
+ 19338 51
+ 51 19344
= 19345 231
= 19344 1
+ 51 19322
+ 1 19348
spec 17580 19322 17582
+ 19322 51
+ 1 19351
+ 19337 51
+ 5 19353
= 19354 8
= 19353 1
+ 51 19321
+ 1 19357
spec 17580 19321 17582
+ 19321 51
+ 1 19360
+ 19336 51
+ 5 19362
= 19363 8
= 19362 1
+ 51 19320
+ 1 19366
spec 17580 19320 17582
+ 19320 51
+ 1 19369
+ 19335 51
+ 5 19371
= 19372 8
= 19371 1
+ 51 19319
+ 11167 19375
+ 444 231
= 19377 12543
spec 12534 51 12535
spec 19378 19319 19379
+ 19319 51
+ 11167 19381
+ 19334 51
+ 444 19383
= 19384 1040
= 19383 1
+ 51 19318
+ 11167 19387
spec 19378 19318 19379
+ 19318 51
+ 11167 19390
+ 19333 51
+ 444 19392
= 19393 1040
= 19392 1
+ 51 19310
+ 11167 19396
spec 19378 19310 19379
+ 19310 51
+ 11167 19399
+ 445 51
+ 444 19401
= 19402 1040
+ 445 1
+ 1 445
= 19404 19405
spec 15 19310 2097
spec 19406 51 19407
refl 19400
law 19409
subst 19403 19399 19396 19408 19410
+ 19333 1
+ 444 19404
= 19412 19413
+ 1123 5
+ 19415 1
= 19416 12531
all 19417
spec 23 11167 2097
spec 19418 19310 19419
spec 19414 51 19420
subst 19395 19400 19397 19411 19421
subst 19395 19397 19387 19398 19422
refl 19391
law 19424
subst 19394 19390 19387 19423 19425
+ 19334 1
+ 444 19412
= 19427 19428
spec 19418 19318 19419
spec 19429 51 19430
subst 19386 19391 19388 19426 19431
subst 19386 19388 19375 19389 19432
refl 19382
law 19434
subst 19385 19381 19375 19433 19435
+ 19335 1
+ 444 19427
= 19437 19438
spec 19418 19319 19419
spec 19439 51 19440
subst 19374 19382 19376 19436 19441
subst 19374 19376 19366 19380 19442
refl 19370
law 19444
subst 19373 19369 19366 19443 19445
+ 19336 1
+ 5 19437
= 19447 19448
spec 22 19320 16127
spec 19449 51 19450
subst 19365 19370 19367 19446 19451
subst 19365 19367 19357 19368 19452
refl 19361
law 19454
subst 19364 19360 19357 19453 19455
+ 19337 1
+ 5 19447
= 19457 19458
spec 22 19321 16127
spec 19459 51 19460
subst 19356 19361 19358 19456 19461
subst 19356 19358 19348 19359 19462
refl 19352
law 19464
subst 19355 19351 19348 19463 19465
+ 19338 1
+ 5 19457
= 19467 19468
spec 22 19322 16127
spec 19469 51 19470
subst 19347 19352 19349 19466 19471
subst 19347 19349 19324 19350 19472
refl 19343
law 19474
subst 19346 19342 19324 19473 19475
+ 19339 1
+ 51 19467
= 19477 19478
spec 2194 19323 2195
spec 19479 51 19480
subst 19341 19343 19325 19476 19481
s 19324
= 1 19340
+ 19324 0
s 19485
+ 19339 0
s 19487
= 19488 208
add0 19324
law 19490
refl 19486
law 19492
subst 19489 19485 19324 19491 19493
addS 19324 0
law 19495
subst 19341 19486 19483 19494 19496
refl 19332
law 19498
subst 19484 19332 19483 19497 19499
= 19329 208
= 19328 1
* 231 12435
+ 5 444
+ 5 19504
+ 51 19505
* 2190 19506
= 19507 1
+ 1 19319
+ 12435 19509
+ 5 19334
+ 19506 19511
= 19512 1
+ 12434 19509
+ 51 19514
+ 19505 19511
+ 51 19516
= 19517 231
= 19516 1
+ 12433 19509
+ 1 19520
+ 19504 19511
+ 5 19522
= 19523 8
= 19522 1
+ 11167 19509
+ 1 19526
+ 444 19511
+ 5 19528
= 19529 8
spec 12530 19319 12536
refl 19527
law 19532
subst 19530 19526 19321 19531 19533
+ 19504 1
= 19535 12529
spec 22 11167 16127
spec 19536 19509 19537
subst 19525 19527 19322 19534 19538
refl 19521
law 19540
subst 19524 19520 19322 19539 19541
+ 19505 1
+ 5 19535
= 19543 19544
spec 22 12433 16127
spec 19545 19509 19546
subst 19519 19521 19323 19542 19547
refl 19515
law 19549
subst 19518 19514 19323 19548 19550
+ 19506 1
+ 51 19543
= 19552 19553
spec 2194 12434 2195
spec 19554 19509 19555
subst 19513 19515 19324 19551 19556
* 51 12435
* 1 12435
+ 19558 19559
* 51 19506
* 5 19506
+ 19561 19562
= 19563 1
+ 12435 19559
+ 19506 19562
= 19566 19552
= 19562 1
* 1 12434
+ 52 19569
* 5 19505
+ 8432 19571
= 19572 1
+ 1 19569
+ 5 19571
= 19575 8
= 19571 1
* 1 12433
+ 11167 19578
* 5 19504
+ 444 19580
= 19581 1040
* 5 8
+ 444 59
= 19583 19584
spec 73 1 8442
spec 19585 11167 19586
refl 19579
law 19588
subst 19582 19578 19318 19587 19589
spec 19585 12433 19586
subst 19577 19579 19319 19590 19591
refl 19574
law 19593
subst 19576 19569 19319 19592 19594
+ 1 19571
= 19572 19596
refl 19570
law 19598
subst 19597 52 1 8450 19599
subst 19573 19574 19509 19595 19600
spec 8457 12434 8458
subst 19568 19570 19509 19601 19602
refl 19565
law 19604
subst 19567 19559 19509 19603 19605
+ 1 19562
= 19563 19607
= 19561 1
* 51 12434
+ 1020 19610
* 51 19505
+ 1020 19612
= 19613 1
+ 51 19610
+ 51 19612
= 19616 231
= 19612 1
* 51 12433
+ 55 19619
* 51 19504
+ 232 19621
= 19622 1
+ 1 19619
+ 5 19621
= 19625 8
= 19621 1
* 51 11167
+ 55 19628
* 51 444
+ 232 19630
= 19631 1
+ 1 19628
+ 5 19630
= 19634 8
spec 56 11167 2097
refl 19633
law 19637
subst 19635 19628 11167 19636 19638
+ 1 19630
= 19631 19640
refl 19629
law 19642
subst 19641 55 1 8361 19643
subst 19632 19633 12433 19639 19644
spec 10995 1 10996
spec 10994 11167 19646
subst 19627 19629 12433 19645 19647
refl 19624
law 19649
subst 19626 19619 12433 19648 19650
+ 1 19621
= 19622 19652
refl 19620
law 19654
subst 19653 55 1 8361 19655
subst 19623 19624 12434 19651 19656
spec 10994 12433 19646
subst 19618 19620 12434 19657 19658
refl 19615
law 19660
subst 19617 19610 12434 19659 19661
+ 1 19612
= 19613 19663
refl 19611
law 19665
subst 19664 1020 51 9878 19666
subst 19614 19615 12435 19662 19667
spec 10991 12434 10997
subst 19609 19611 12435 19668 19669
refl 19560
law 19671
subst 19608 19558 12435 19670 19672
subst 19564 19565 19510 19606 19673
spec 8371 12435 12488
subst 19508 19560 19510 19674 19675
subst 19508 19510 19324 19557 19676
* 231 11661
* 2190 1034
= 19679 8369
refl 19678
law 19681
subst 19680 11661 12435 12504 19682
* 1 1034
= 19328 19684
refl 19326
law 19686
subst 19685 208 231 5000 19687
subst 19502 19678 19503 19683 19688
subst 19502 19503 19324 19677 19689
refl 19327
law 19691
subst 19501 19326 19324 19690 19692
subst 19331 19483 19332 19500 19693
subst 19331 19332 19325 19482 19694
subst 19330 19327 19325 19695 19692
+ 51 12433
* 2188 19697
+ 51 2190
+ 51 19504
* 19699 19700
= 19701 1
+ 1 19509
+ 51 19703
+ 19697 19704
+ 5 19511
+ 51 19706
+ 19700 19707
= 19708 1
+ 12433 19704
+ 51 19710
+ 19504 19707
+ 51 19712
= 19713 231
= 19712 1
+ 11167 19704
+ 1 19716
+ 444 19707
+ 5 19718
= 19719 8
= 19718 1
+ 11167 19703
+ 51 19722
+ 444 19706
+ 51 19724
= 19725 231
= 19724 1
spec 12530 19509 12536
subst 19727 19527 19322 19534 19728
refl 19723
law 19730
subst 19726 19722 19322 19729 19731
spec 19378 19703 19379
subst 19721 19723 19348 19732 19733
refl 19717
law 19735
subst 19720 19716 19348 19734 19736
spec 19536 19704 19537
subst 19715 19717 19349 19737 19738
subst 19715 19349 19324 19350 19739
refl 19711
law 19741
subst 19714 19710 19324 19740 19742
+ 19700 1
+ 51 19535
= 19744 19745
spec 2194 12433 2195
spec 19746 19704 19747
subst 19709 19711 19325 19743 19748
* 51 19697
* 231 19697
+ 19750 19751
* 51 19700
* 2190 19700
+ 19753 19754
= 19755 1
+ 19697 19751
+ 19700 19754
= 19758 19744
= 19754 1
+ 1 19318
+ 19697 19761
+ 5 19333
+ 19700 19763
= 19764 1
+ 12433 19761
+ 51 19766
+ 19504 19763
+ 51 19768
= 19769 231
= 19768 1
+ 11167 19761
+ 1 19772
+ 444 19763
+ 5 19774
= 19775 8
spec 12530 19318 12536
refl 19773
law 19778
subst 19776 19772 19509 19777 19779
spec 19536 19761 19537
subst 19771 19773 19703 19780 19781
refl 19767
law 19783
subst 19770 19766 19703 19782 19784
spec 19746 19761 19747
subst 19765 19767 19704 19785 19786
* 1 19697
+ 19750 19788
* 5 19700
+ 19753 19790
= 19791 1
+ 19697 19788
+ 19700 19790
= 19794 19744
= 19790 1
+ 52 19578
+ 8432 19580
= 19798 1
+ 1 19578
+ 5 19580
= 19801 8
refl 19800
law 19803
subst 19802 19578 19318 19587 19804
+ 1 19580
= 19798 19806
refl 19797
law 19808
subst 19807 52 1 8450 19809
subst 19799 19800 19761 19805 19810
spec 8457 12433 8458
subst 19796 19797 19761 19811 19812
refl 19793
law 19814
subst 19795 19788 19761 19813 19815
+ 1 19790
= 19791 19817
= 19753 1
+ 1020 19619
+ 1020 19621
= 19821 1
+ 51 19619
+ 51 19621
= 19824 231
refl 19823
law 19826
subst 19825 19619 12433 19648 19827
= 19821 19652
refl 19820
law 19830
subst 19829 1020 51 9878 19831
subst 19822 19823 19697 19828 19832
spec 10991 12433 10997
subst 19819 19820 19697 19833 19834
refl 19789
law 19836
subst 19818 19750 19697 19835 19837
subst 19792 19793 19762 19816 19838
spec 8371 19697 12488
subst 19760 19789 19762 19839 19840
subst 19760 19762 19704 19787 19841
refl 19757
law 19843
subst 19759 19751 19704 19842 19844
+ 1 19754
= 19755 19846
refl 19752
law 19848
subst 19847 19750 19697 19835 19849
subst 19756 19757 19705 19845 19850
* 19699 1
+ 55 8369
= 19852 19853
spec 8372 231 8373
spec 19854 19697 19855
subst 19702 19752 19705 19851 19856
subst 19702 19705 19325 19749 19857
* 208 1
s 19859
* 2188 19860
* 19699 19315
= 19862 19852
= 19315 1
+ 12433 51
+ 19504 51
= 19866 1
+ 1 12506
spec 17580 11167 17582
+ 1 12551
+ 5 12553
= 19871 8
refl 19870
law 19873
subst 19872 12551 12506 12552 19874
spec 19536 51 19537
subst 19867 19870 19868 19875 19876
subst 19867 19868 19697 19869 19877
s 12433
= 1 19866
+ 12433 0
s 19881
+ 19504 0
s 19883
= 19884 208
add0 12433
law 19886
refl 19882
law 19888
subst 19885 19881 12433 19887 19889
addS 12433 0
law 19891
subst 19867 19882 19879 19890 19892
refl 19865
law 19894
subst 19880 19865 19879 19893 19895
= 19315 208
= 19314 1
* 231 1
* 2190 5
= 19900 1
+ 55 11167
+ 232 444
= 19903 12455
refl 19902
law 19905
subst 19904 55 1 8361 19906
spec 8371 1 12488
subst 19901 19902 12433 19907 19908
= 19314 64
refl 19859
law 19911
subst 19910 208 231 5000 19912
subst 19898 19899 12433 19909 19913
refl 19860
law 19915
subst 19897 19859 12433 19914 19916
subst 19864 19879 19865 19896 19917
subst 19864 19865 19697 19878 19918
refl 19861
law 19920
subst 19863 19860 19697 19919 19921
* 1 19315
= 19316 19923
s 208
= 285 1
+ 231 51
+ 2190 51
= 19928 1
+ 51 4147
+ 51 4173
= 19931 231
refl 19930
law 19933
subst 19932 4147 231 4983 19934
spec 2193 51 12441
subst 19929 19930 2188 19935 19936
s 231
= 1 19928
+ 231 0
s 19940
+ 2190 0
s 19942
= 19943 208
add0 231
law 19945
refl 19941
law 19947
subst 19944 19940 231 19946 19948
addS 231 0
law 19950
subst 19929 19941 19938 19949 19951
refl 19927
law 19953
subst 19939 19927 19938 19952 19954
= 285 208
refl 19925
law 19957
subst 19956 208 231 5000 19958
subst 19926 19938 19927 19955 19959
subst 19926 19927 2188 19937 19960
* 19925 19860
refl 19962
law 19963
subst 19924 19925 2188 19961 19964
subst 19317 19861 19698 19922 19965
subst 19317 19698 19325 19858 19966
subst 19317 19325 19327 19696 19967
subst 19312 208 5 19313 19968
mp 19306 19307 19969
intro 19970
mp 19303 2097 19971
intro 19972
gen 19973
mp 211 19297 19974
intro 19975
dne 19976
intro 19977
gen 19978
mp 452 19295 19979
intro 19980
spec 213 1 2097
mp 349 4155 2097
mp 4151 19983 4163
intro 19984
mp 207 19982 19985
intro 19986
gen 19987
mp 443 19981 19988
intro 19989
imp 430 89
all 19991
= 14812 17
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
imp 717 19997
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
* 208 5
spec 420 20003 2097
spec 20002 17 20004
imp 725 89
all 20006
imp 20007 89
spec 20006 1 2097
imp 14819 725
* 486 1
+ 20011 5
= 20012 613
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 8941 20017
imp 20018 89
imp 20019 8950
all 20020
= 423 620
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 256 20026
imp 20027 89
= 620 258
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
imp 256 20033
imp 20034 89
imp 20028 20035
all 20036
all 20037
spec 434 127 2097
spec 20038 17 20039
spec 20021 5 20040
spec 20010 1 20041
mp 430 20042 2097
mp 265 20009 20043
intro 20044
mp 20008 2097 20045
intro 20046
gen 20047
mp 19992 20005 20048
intro 20049
dne 20050
gen 20051
gen 20052
gen 20053
mp 441 19990 20054
intro 20055
mp 429 2097 14958
intro 20057
dne 20058
mp 256 2097 20059
mp 427 2097 2097
intro 20061
intro 20062
mp 429 2097 20063
intro 20064
dne 20065
spec 565 1 2097
= 469 1
= 1 14971
subst 20069 423 142 2097 14981
subst 20068 423 258 14982 20070
mp 259 20067 20071
intro 20072
mp 567 2097 20073
intro 20074
gen 20075
mp 426 20066 20076
intro 20077
dne 20078
mp 262 20060 20079
intro 20080
intro 20081
gen 20082
gen 20083
gen 20084
gen 20085
mp 435 20056 20086
intro 20087
= 409 183
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
imp 407 20093
imp 20094 89
imp 20095 89
all 20096
imp 20097 89
imp 419 20098
all 20099
+ 1295 5
= 20101 0
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 10742 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
ind 419
+ 58 0
= 20113 0
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
imp 340 20118
imp 20119 89
spec 20109 0 2097
mp 340 2097 18584
* 208 0
+ 20123 0
= 20124 0
spec 20115 0 2097
* 6 0
+ 20127 0
= 20128 1
mul0 208
law 20130
add0 20123
law 20132
subst 20129 20123 0 20131 20133
mp 20125 20126 20134
intro 20135
mp 20117 20122 20136
intro 20137
mp 20120 20121 20138
intro 20139
mp 20111 20112 20140
+ 672 5
= 20142 403
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 4285 20147
imp 20148 89
imp 20149 89
all 20150
imp 20151 89
mp 413 2097 2097
intro 20153
intro 20154
mp 415 2097 20155
intro 20156
dne 20157
+ 8641 5
= 20159 662
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
imp 4368 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
= 6 403
imp 20170 89
= 9156 662
imp 20172 89
all 20173
imp 20174 89
+ 672 183
= 20176 403
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
imp 20175 20181
imp 20182 89
spec 20167 6 2097
imp 4735 89
imp 20185 12367
imp 3401 20186
spec 225 6 2097
spec 20187 403 20188
mp 14190 20189 2097
mp 20171 20190 2097
mp 20175 2097 20191
+ 408 6
= 20193 183
spec 20178 1 2097
+ 669 183
= 20196 1
s 409
s 15003
= 20199 208
refl 20198
law 20201
subst 20200 409 17 2097 20202
addS 408 5
law 20204
subst 20197 20198 183 20203 20205
mp 20194 20195 20206
intro 20207
mp 20180 20192 20208
intro 20209
mp 20183 20184 20210
intro 20211
mp 20169 2097 20212
intro 20213
+ 672 0
= 20215 403
imp 20216 89
all 20217
imp 20218 89
imp 20219 89
imp 10421 20220
imp 20221 89
spec 20167 0 2097
spec 340 127 2097
mp 10421 2097 20224
* 403 208
+ 20226 0
= 20227 183
spec 20217 208 2097
+ 15433 0
= 20230 1
+ 408 403
= 15280 1
+ 64 1
+ 64 183
= 20234 20235
= 1 662
subst 6310 6 403 2097 4906
refl 403
law 20239
subst 20237 403 6 20238 20240
+ 58 6
refl 20242
law 20243
subst 20236 6 403 20241 20244
subst 20233 20193 183 20206 20245
mulS 403 1
law 20247
add0 20226
law 20249
subst 20231 20226 20232 20248 20250
subst 20231 20232 183 20246 20251
mp 20228 20229 20252
intro 20253
mp 20219 20225 20254
intro 20255
mp 20222 20223 20256
intro 20257
mp 20169 2097 20258
intro 20259
mp 20171 20214 20260
intro 20261
dne 20262
mp 20169 2097 20263
intro 20264
gen 20265
mp 412 20158 20266
intro 20267
dne 20268
intro 20269
mp 415 2097 15171
intro 20271
dne 20272
mp 407 20270 20273
mp 20152 2097 20274
intro 20275
gen 20276
mp 418 2097 20277
intro 20278
dne 20279
intro 20280
gen 20281
mp 20100 20141 20282
gen 20283
mp 421 20088 20284
intro 20285
imp 3844 388
imp 349 20287
all 20288
imp 20289 392
imp 20290 89
imp 20291 89
imp 349 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 400 20297
all 20298
imp 1339 388
imp 349 20300
all 20301
imp 20302 215
imp 20303 89
imp 20304 89
imp 349 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
ind 400
= 59 183
imp 20312 89
all 20313
imp 20314 89
imp 1339 20315
imp 349 20316
all 20317
imp 117 89
imp 20318 20319
imp 20320 89
imp 20321 89
imp 340 20322
imp 20323 89
spec 20308 208 2097
= 231 0
imp 20326 89
all 20327
imp 20328 89
spec 196 0 2097
spec 4231 1 4232
spec 4230 0 20331
mp 349 20332 2097
mp 1339 20333 2097
mp 20329 20330 20334
intro 20335
dne 20336
intro 20337
intro 20338
gen 20339
mp 20318 2097 20340
mp 117 20341 14794
intro 20342
mp 20321 20122 20343
intro 20344
mp 20324 20325 20345
intro 20346
mp 20310 20311 20347
imp 2687 388
imp 349 20349
all 20350
imp 20351 11487
imp 20352 89
imp 20353 89
imp 349 20354
imp 20355 89
imp 20356 89
all 20357
imp 20358 89
* 5 183
= 231 20360
imp 20361 89
all 20362
imp 20363 89
* 17 403
= 59 20365
imp 20366 89
all 20367
imp 20368 89
imp 3844 20369
imp 349 20370
all 20371
= 128 20360
imp 20373 89
all 20374
imp 20375 89
imp 20376 89
imp 20372 20377
imp 20378 89
imp 20379 89
imp 20364 20380
imp 20381 89
spec 20357 12498 2097
= 231 183
imp 20384 89
all 20385
imp 20386 89
spec 356 1 2097
spec 355 6 20388
mp 349 20389 2097
spec 340 5 2097
mp 20387 20390 20391
mp 20364 2097 20392
imp 6310 89
= 70 163
imp 20395 89
all 20396
imp 20397 89
imp 4199 20398
spec 369 1 2097
spec 368 5 20400
spec 20399 183 20401
imp 468 275
imp 349 20403
spec 20404 1 2097
mp 349 20405 2097
spec 371 17 17911
spec 224 183 12702
mp 3844 20408 2097
mp 20394 20409 2097
mp 407 20407 20410
mp 384 20406 20411
mp 388 20402 20412
mp 20369 2097 20413
intro 20414
= 64 20360
spec 20367 5 2097
= 8296 20365
subst 952 1 183 2097 4162
* 1 403
= 408 20420
spec 66 183 2097
spec 20421 5 20422
subst 20418 183 1 20419 20423
mp 20416 20417 20424
intro 20425
mp 20369 2097 20426
intro 20427
mp 20394 20415 20428
intro 20429
dne 20430
intro 20431
intro 20432
gen 20433
mp 20372 2097 20434
= 8 20360
imp 20436 89
all 20437
imp 20438 89
spec 5929 12498 5934
mp 136 20440 2097
spec 379 1 2097
spec 378 6 20442
mp 20387 20443 20391
mp 20439 20441 20444
mp 20376 20435 20445
intro 20446
mp 20379 20393 20447
intro 20448
mp 20382 20383 20449
intro 20450
intro 20451
mp 136 2097 2097
intro 20453
intro 20454
mp 393 2097 20455
intro 20456
dne 20457
mp 136 20452 20458
intro 20459
mp 391 2097 2097
intro 20461
intro 20462
mp 393 2097 20463
intro 20464
dne 20465
mp 391 20460 20466
intro 20467
mp 394 2097 2097
intro 20469
intro 20470
mp 396 2097 20471
intro 20472
dne 20473
mp 394 20468 20474
intro 20475
mp 396 2097 14152
intro 20477
dne 20478
mp 349 20476 20479
intro 20480
mp 397 20481 2097
mp 20359 2097 20482
intro 20483
gen 20484
mp 399 2097 20485
intro 20486
dne 20487
intro 20488
gen 20489
mp 20299 20348 20490
gen 20491
mp 402 20286 20492
intro 20493
+ 16180 1
= 20495 69
imp 20496 89
all 20497
imp 20498 89
= 25 16180
imp 20500 89
all 20501
imp 20502 89
= 128 16966
imp 20504 89
all 20505
imp 20506 89
+ 16966 1
= 20508 5
imp 20509 89
all 20510
imp 20511 89
imp 20512 136
imp 20507 20513
spec 6341 8432 6342
spec 20514 59 20515
= 5 8432
spec 5839 8432 5840
= 1 16180
refl 8432
law 20520
subst 20519 8432 5 11362 20521
mp 20517 20518 20522
mp 20503 20516 20523
= 20508 163
imp 20525 89
all 20526
imp 20527 89
imp 349 20528
imp 3237 20529
= 162 8777
imp 20531 89
all 20532
imp 20533 89
imp 123 20534
imp 11555 20535
all 20536
spec 11481 5 11482
spec 20537 51 20538
spec 20530 1 20539
mp 11448 20540 11493
mp 349 20541 2097
mp 20499 20524 20542
intro 20543
gen 20544
gen 20545
mp 380 20494 20546
intro 20547
+ 1523 1
= 20549 4173
imp 20550 89
all 20551
imp 20552 89
= 8391 18
imp 20554 89
all 20555
imp 20556 89
imp 20557 5927
all 20558
spec 181 5 2097
spec 20559 1 20560
spec 179 51 20561
= 184 4173
imp 20563 89
all 20564
imp 20565 89
= 20549 183
imp 20567 89
all 20568
imp 20569 89
+ 2225 1
= 20571 403
imp 20572 89
all 20573
imp 20574 89
= 20571 5
imp 20576 89
all 20577
imp 20578 89
imp 3401 20579
imp 20575 20580
+ 5259 1
= 20582 17
imp 20583 89
all 20584
imp 20585 89
= 20582 5
imp 20587 89
all 20588
imp 20589 89
imp 123 20590
imp 20586 20591
all 20592
spec 140 4173 2097
spec 20593 6 20594
spec 20581 4147 20595
= 4173 6
imp 7606 20579
spec 125 4173 2097
spec 20598 6 20599
subst 6310 6 2190 7617 4906
subst 7606 2190 6 20601 7602
mp 20597 20600 20602
mp 20570 20596 20603
= 7 4173
imp 20605 89
all 20606
imp 20607 89
spec 11279 4147 11280
mp 188 20609 2097
= 208 4147
spec 11838 4147 11839
subst 4984 4147 231 4983 4998
subst 4729 231 4147 20613 5000
mp 20611 20612 20614
mp 20608 20610 20615
mp 20566 20604 20616
mp 20553 20562 20617
intro 20618
gen 20619
gen 20620
mp 373 20548 20621
intro 20622
= 7649 453
imp 20624 89
all 20625
imp 20626 89
* 127 64
= 20628 69
spec 20625 64 2097
* 142 11330
= 20631 1
* 358 5
* 8777 17
= 20634 8296
refl 20633
law 20636
subst 20635 358 17 2097 20637
= 1 20634
spec 17460 1 17461
spec 17009 5 20640
subst 20639 20633 20628 20641 20637
subst 20632 20633 69 20638 20642
mp 20629 20630 20643
intro 20644
mp 20627 2097 20645
intro 20646
gen 20647
mp 361 2097 20648
intro 20649
dne 20650
intro 20651
gen 20652
gen 20653
gen 20654
mp 370 20623 20655
intro 20656
+ 1020 1
= 20658 69
imp 20659 89
all 20660
imp 20661 89
= 20658 5
imp 20663 89
all 20664
imp 20665 89
imp 20666 349
imp 1024 20667
spec 4231 1020 4232
spec 20668 59 20669
= 51 1020
imp 10319 349
spec 125 51 2097
spec 20672 1020 20673
mp 20671 20674 12618
mp 1024 20670 20675
= 20658 163
imp 20677 89
all 20678
imp 20679 89
imp 349 20680
imp 594 20681
= 15717 8777
imp 20683 89
all 20684
imp 20685 89
imp 123 20686
imp 464 20687
all 20688
spec 15732 5 15733
spec 20689 51 20690
spec 20682 1 20691
mp 345 20692 2097
mp 349 20693 2097
mp 20662 20676 20694
intro 20695
intro 20696
gen 20697
gen 20698
mp 357 20657 20699
intro 20700
imp 112 340
spec 190 0 2097
spec 20702 1 20703
mp 112 20704 4352
gen 20705
mp 341 20701 20706
intro 20707
= 0 239
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
imp 237 20713
imp 20714 89
= 0 295
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 293 20720
imp 20721 89
imp 284 20722
= 0 309
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
imp 308 20728
imp 20729 89
imp 304 20730
imp 20731 89
imp 20723 20732
imp 20733 89
imp 14214 20734
imp 250 20735
all 20736
all 20737
imp 20715 89
imp 20738 20739
imp 20740 89
imp 20741 89
imp 20715 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
spec 334 0 2097
* 51 0
s 20749
= 231 20750
imp 20751 89
all 20752
imp 20753 89
* 1 20750
+ 20755 0
= 0 20756
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 20754 20761
imp 20762 89
* 183 0
s 20764
= 7 20765
imp 20766 89
all 20767
imp 20768 89
* 1 20765
+ 20770 5
= 0 20771
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
imp 20769 20776
imp 20777 89
* 287 0
s 20779
= 286 20780
imp 20781 89
all 20782
imp 20783 89
* 1 20780
+ 20785 6
= 0 20786
imp 20787 89
all 20788
imp 20789 89
imp 20790 89
imp 20784 20791
imp 20792 89
imp 284 20793
= 7 20780
imp 20795 89
all 20796
imp 20797 89
+ 20785 5
= 0 20799
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 20798 20804
imp 20805 89
imp 304 20806
imp 20807 89
imp 20794 20808
imp 20809 89
imp 20778 20810
imp 250 20811
all 20812
all 20813
imp 20763 89
imp 20814 20815
imp 20816 89
imp 20817 89
imp 20763 20818
imp 20819 89
spec 20745 0 2097
= 2202 20750
spec 20752 0 2097
= 1 20750
= 20750 208
mul0 51
law 20826
refl 20750
law 20828
subst 20825 20749 0 20827 20829
subst 20824 20750 51 20830 20829
subst 12614 51 20750 20831 2206
mp 20822 20823 20832
intro 20833
mp 20754 2097 20834
* 0 20750
+ 20836 0
= 0 20837
spec 20758 0 2097
= 1 20837
= 20837 1
= 20837 2612
= 20836 1
* 0 51
spec 49 51 2097
= 20836 48
refl 20836
law 20847
subst 20846 20750 51 20830 20848
subst 20843 20844 0 20845 20849
refl 20837
law 20851
subst 20842 20836 0 20850 20852
subst 20841 12599 0 12601 20853
subst 20840 20837 0 20854 20852
mp 20838 20839 20855
intro 20856
mp 20760 20835 20857
intro 20858
mp 20763 2097 20859
mp 20814 2097 9934
mp 20763 20861 20859
intro 20862
mp 20817 20860 20863
intro 20864
mp 20820 20821 20865
intro 20866
mp 20747 20748 20867
intro 20868
mp 336 20708 20869
intro 20870
spec 7148 1 7149
spec 4343 5 20872
spec 9446 1 9447
mp 123 20874 2097
mp 202 20875 2097
mp 201 20873 20876
mp 219 20877 2097
mp 9916 9917 20878
intro 20879
dne 20880
intro 20881
intro 20882
gen 20883
gen 20884
mp 230 20871 20885
intro 20886
mp 207 19982 2097
spec 1094 1 2097
+ 662 5
= 20890 1
= 1 148
refl 150
law 20893
subst 20892 150 17 2097 20894
subst 1571 17 150 20895 4956
= 20890 143
+ 51 2198
+ 127 208
+ 142 6
= 1 20900
= 20900 1
+ 142 2190
= 20903 1
+ 51 8347
= 20905 231
spec 5263 1 5264
refl 2235
law 20908
subst 20906 128 2198 20907 20909
spec 5271 1 5277
subst 20904 2235 20898 20910 20911
= 20900 143
refl 20899
law 20914
subst 20913 208 231 5000 20915
subst 20902 2234 20898 20912 20916
subst 20901 20899 20898 20917 20915
+ 5314 5
= 20919 1
spec 5323 1 5324
subst 20920 2235 20898 20910 20921
= 20890 13
refl 766
law 20924
subst 20923 403 2930 6285 20925
subst 20891 2940 20898 20922 20926
subst 20891 20898 20899 20918 20927
subst 20897 208 5 19313 20928
subst 20891 150 17 20896 20929
mp 4338 20889 20930
intro 20931
mp 1096 2097 20932
intro 20933
gen 20934
mp 211 20888 20935
intro 20936
dne 20937
mp 4341 2097 20938
intro 20939
= 127 128
= 1 2989
refl 2987
law 20943
subst 20942 2987 17 2993 20944
subst 20941 0 1 4163 20945
subst 6429 25 5 2097 20946
mp 37 2097 20947
intro 20948
dne 20949
mp 4341 2097 20950
intro 20951
mp 207 20940 20952
intro 20953
dne 20954
mp 4341 2097 20955
intro 20956
gen 20957
mp 122 2097 20958
intro 20959
dne 20960
intro 20961
intro 20962
gen 20963
gen 20964
mp 226 20887 20965
intro 20966
imp 1028 2505
all 20968
imp 221 20969
all 20970
imp 112 89
imp 20972 1339
all 20973
ind 221
mp 112 2097 4352
intro 20976
dne 20977
intro 20978
gen 20979
mp 20974 20975 20980
spec 11488 1 2097
spec 5440 1 5441
mp 136 20983 2097
subst 3245 208 5 19313 20984
mp 4341 2097 20985
intro 20986
mp 392 20982 20987
mp 384 3082 20988
subst 2687 208 5 19313 20989
mp 2668 2097 20990
intro 20991
gen 20992
mp 211 20888 20993
intro 20994
dne 20995
mp 2505 2097 20996
intro 20997
spec 112 6 2097
subst 3844 0 1 4163 20999
mp 2505 2097 21000
intro 21001
mp 207 20998 21002
intro 21003
dne 21004
intro 21005
gen 21006
intro 21007
gen 21008
mp 20971 20981 21009
mp 222 20967 21010
intro 21011
= 208 0
imp 21013 89
= 6 208
imp 21015 89
all 21016
imp 21017 89
imp 21014 21018
imp 213 21019
all 21020
= 0 0
imp 21022 89
= 0 208
imp 21024 89
all 21025
imp 21026 89
imp 21023 21027
ind 213
mp 21022 2097 4914
intro 21030
dne 21031
intro 21032
mp 21028 21029 21033
= 208 208
spec 21016 1 2097
mp 21035 21036 5002
intro 21037
intro 21038
intro 21039
gen 21040
mp 21021 21034 21041
mp 214 21012 21042
intro 21043
mp 201 20873 2097
spec 124 5 2549
subst 278 5 1 2097 3025
mp 952 21046 21047
mp 219 21045 21048
mp 9916 9917 21049
intro 21050
intro 21051
gen 21052
gen 21053
mp 205 21044 21054
intro 21055
nz 1
law 21057
+ 5 208
= 21059 4986
+ 1 6
= 21061 2612
imp 21062 7596
+ 1 183
= 21064 13
= 183 5
imp 21065 21066
all 21067
spec 46 208 2097
spec 21068 0 21069
spec 21063 5 21070
+ 17 6
= 21072 1
= 1 2987
refl 4986
law 21075
subst 21074 4986 5 7609 21076
subst 18598 5 4986 21077 2097
+ 17 2190
= 21079 1
spec 8223 1 8229
subst 21080 2192 18595 18605 21081
= 21072 25
refl 21059
law 21084
subst 21083 208 231 5000 21085
subst 21073 17579 18595 21082 21086
subst 21073 18595 7 18616 21087
subst 21073 7 4986 21078 21088
mp 21060 21071 21089
mp 21013 21058 21090
mp 89 2097 21091
intro 21092
gen 21093
mp 194 2097 21094
intro 21095
dne 21096
intro 21097
gen 21098
mp 197 21056 21099
intro 21100
spec 11275 1 2097
+ 403 5
= 21103 208
= 1 150
refl 25
law 21106
subst 21105 25 5 2097 21107
subst 278 5 25 21108 3025
= 21103 1
+ 51 42
s 25
= 1 8209
= 8209 1
+ 42 51
= 8216 1
+ 1 2181
spec 17580 17 17582
+ 1 1523
= 8231 8
refl 21119
law 21121
subst 21120 1523 2181 2230 21122
+ 8212 1
= 21124 8225
spec 22 17 16127
spec 21125 51 21126
subst 21116 21119 21117 21123 21127
subst 21116 21117 21111 21118 21128
s 42
= 1 8216
+ 42 0
s 21132
= 8250 208
add0 42
law 21135
refl 21133
law 21137
subst 21134 21132 42 21136 21138
addS 42 0
law 21140
subst 21116 21133 21130 21139 21141
refl 21115
law 21143
subst 21131 21115 21130 21142 21144
= 8209 208
spec 2228 1 2229
refl 21112
law 21148
subst 21146 25 42 21147 21149
subst 21114 21130 21115 21145 21150
subst 21114 21115 21111 21129 21151
subst 21113 21112 21111 21152 21149
+ 2930 5
= 21154 1
= 8276 231
refl 8222
law 21157
subst 21156 25 42 21147 21158
spec 2941 1 2942
subst 21155 8222 21111 21159 21160
= 21103 13
refl 184
law 21163
subst 21162 183 2181 3003 21164
subst 21110 18606 21111 21161 21165
subst 21110 21111 21112 21153 21166
subst 21104 25 5 21109 21167
mp 185 21102 21168
intro 21169
mp 11277 2097 21170
intro 21171
gen 21172
mp 122 2097 21173
intro 21174
dne 21175
intro 21176
gen 21177
gen 21178
mp 191 21101 21179
intro 21180
spec 145 1 2097
+ 128 5
= 21183 18
= 8391 128
= 8347 127
imp 21185 21186
= 13713 8
= 13712 5
imp 21188 21189
all 21190
spec 40 128 2097
spec 21191 17 21192
spec 21187 5 21193
+ 8347 17
= 21195 1
+ 1 8212
+ 148 5
= 1 21198
= 21198 1
+ 8217 5
= 21201 1
+ 5 2198
spec 32 127 16424
+ 17 8347
= 21205 25
refl 8225
law 21207
subst 21206 128 2198 20907 21208
spec 8239 1 8243
subst 21202 8225 21203 21209 21210
subst 21202 21203 21197 21204 21211
= 21198 13
refl 174
law 21214
subst 21213 150 8212 8266 21215
subst 21200 21124 21197 21212 21216
subst 21199 174 21197 21217 21215
+ 2198 5
+ 5 142
+ 21220 17
= 21221 1
+ 1 150
+ 5 148
= 21224 8
refl 21223
law 21226
subst 21225 150 8212 8266 21227
+ 21220 1
= 21229 2238
spec 22 127 16127
spec 21230 5 21231
subst 21222 21223 21197 21228 21232
= 21195 42
refl 21183
law 21235
subst 21234 128 2198 20907 21236
subst 21196 21219 21197 21233 21237
subst 21196 21197 174 21218 21238
subst 21196 174 18 2097 21239
mp 21184 21194 21240
mp 129 21182 21241
intro 21242
mp 147 2097 21243
intro 21244
gen 21245
mp 177 2097 21246
intro 21247
dne 21248
intro 21249
gen 21250
gen 21251
gen 21252
mp 182 21181 21253
intro 21254
= 12075 161
imp 21256 89
all 21257
imp 21258 89
= 12087 11918
imp 21260 89
all 21261
imp 21262 89
+ 8323 7649
+ 11918 21264
= 21265 161
spec 21261 21264 2097
+ 11988 64
+ 11936 21268
= 21269 8336
= 1 15973
refl 576
law 21272
subst 21271 576 142 2097 21273
subst 4447 142 576 21274 14974
* 15973 5
+ 11988 21276
+ 11936 21277
* 15973 1
= 21278 21279
= 1 8347
refl 128
law 21282
subst 21281 128 17 2097 21283
subst 1571 17 128 21284 4956
= 21278 1
+ 8323 16893
+ 8327 21287
+ 64 21288
* 576 128
* 15973 8347
= 1 21291
= 21291 1
+ 5 469
* 21294 2198
+ 17 613
* 21296 21220
= 21297 1
+ 64 8323
+ 8327 16893
+ 21299 21300
+ 11330 11988
* 142 613
+ 16031 21303
+ 21302 21304
= 21305 1
+ 8323 21300
+ 64 21307
+ 11988 21304
+ 11330 21309
= 21310 16803
+ 11988 16058
+ 16031 11989
= 21312 21313
spec 19013 8327 19014
spec 21314 16893 21315
refl 21308
law 21317
subst 21311 21307 21288 21316 21318
+ 21302 1
+ 11330 11989
= 21320 21321
spec 16913 8323 16914
spec 21322 21300 21323
subst 21306 21308 21289 21319 21324
* 5 2198
* 469 2198
+ 21326 21327
* 17 21220
* 613 21220
+ 21329 21330
= 21331 1
+ 21299 21327
+ 21302 21330
= 21334 21320
= 21330 1
+ 7658 11918
+ 10167 11936
= 21338 1
+ 8327 11918
+ 16031 11936
= 21341 16058
spec 16630 127 16631
refl 21340
law 21344
subst 21342 11918 16893 21343 21345
+ 1 11936
= 21338 21347
refl 21337
law 21349
subst 21348 7658 8327 16632 21350
subst 21339 21340 21300 21346 21351
* 613 8
+ 10167 7669
= 21353 21354
spec 10265 1 10266
spec 21355 127 21356
subst 21336 21337 21300 21352 21357
refl 21333
law 21359
subst 21335 21327 21300 21358 21360
+ 1 21330
= 21331 21362
= 21329 1
+ 59 8323
+ 69 11988
= 21366 11990
refl 21365
law 21368
subst 21367 59 64 11335 21369
spec 16194 1 16195
spec 72 127 21371
subst 21364 21365 21299 21370 21372
refl 21328
law 21374
subst 21363 21326 21299 21373 21375
subst 21332 21333 21301 21361 21376
* 21296 1
+ 70 7669
= 21378 21379
* 150 1
+ 358 59
= 21381 21382
all 21383
spec 80 5 2097
spec 21384 469 21385
spec 21380 2198 21386
subst 21298 21328 21301 21377 21387
subst 21298 21301 21289 21325 21388
* 21294 128
* 21296 8347
= 21391 21378
refl 21390
law 21393
subst 21392 128 2198 20907 21394
* 1 8347
= 21291 21396
spec 16280 5 16281
refl 21290
law 21399
subst 21397 576 21294 21398 21400
subst 21293 21390 21295 21395 21401
subst 21293 21295 21289 21389 21402
subst 21292 21290 21289 21403 21400
+ 8327 8323
+ 64 21405
+ 16893 21406
+ 16031 11988
+ 11330 21408
+ 21303 21409
= 21410 1
+ 16893 21405
+ 64 21412
+ 21303 21408
+ 11330 21414
= 21415 16803
= 21414 1
+ 16893 8323
+ 8327 21418
+ 21303 11988
+ 16031 21420
= 21421 16058
+ 21303 1
+ 1 21303
= 21423 21424
spec 15 16893 2097
spec 21425 8323 21426
refl 21419
law 21428
subst 21422 21418 21287 21427 21429
+ 21303 16058
+ 16031 21423
= 21431 21432
* 469 620
+ 21434 8
+ 21434 1
+ 5 21436
= 21435 21437
all 21438
spec 34 16893 2097
spec 21439 8327 21440
spec 21433 8323 21441
subst 21417 21419 21288 21430 21442
refl 21413
law 21444
subst 21416 21412 21288 21443 21445
+ 21303 16803
+ 11330 21423
= 21447 21448
spec 21439 64 21440
spec 21449 21405 21450
subst 21411 21413 21289 21446 21451
* 576 1
+ 8323 21453
+ 16893 21454
+ 21303 21277
= 21456 21423
= 21277 1
+ 64 8327
+ 8323 21459
+ 11330 16031
+ 11988 21461
= 21462 1
+ 8323 8327
+ 64 21464
+ 11988 16031
+ 11330 21466
= 21467 16803
spec 11991 8327 11992
refl 21465
law 21470
subst 21468 21464 21405 21469 21471
+ 11988 16803
= 21473 21321
spec 19013 64 19014
spec 21474 8327 21475
subst 21463 21465 21406 21472 21476
= 21277 11989
= 21276 1
* 21294 1
* 21296 5
= 21481 1
+ 59 7658
+ 69 10167
= 21484 1
+ 64 7658
+ 11330 10167
= 21487 16803
refl 21486
law 21489
subst 21488 7658 8327 16632 21490
= 21484 10232
refl 21483
law 21493
subst 21492 59 64 11335 21494
subst 21485 21486 21459 21491 21495
spec 21380 1 21386
subst 21482 21483 21459 21496 21497
= 21276 64
refl 21453
law 21500
subst 21499 576 21294 21398 21501
subst 21479 21480 21459 21498 21502
refl 21454
law 21504
subst 21478 21453 21459 21503 21505
subst 21458 21460 21406 21477 21506
refl 21455
law 21508
subst 21457 21454 21406 21507 21509
+ 1 21277
= 21278 21511
+ 11918 21454
refl 21513
law 21514
subst 21512 11918 16893 21343 21515
subst 21286 21455 21407 21510 21516
subst 21286 21407 21289 21452 21517
subst 21286 21289 21290 21404 21518
subst 21280 128 17 21285 21519
subst 21270 576 142 21275 21520
mp 21266 21267 21521
intro 21522
mp 21263 2097 21523
intro 21524
gen 21525
mp 131 2097 21526
intro 21527
dne 21528
mp 21259 2097 21529
intro 21530
gen 21531
mp 146 2097 21532
intro 21533
dne 21534
intro 21535
intro 21536
gen 21537
gen 21538
gen 21539
gen 21540
mp 173 21255 21541
intro 21542
+ 8195 1
= 21544 148
imp 21545 89
all 21546
imp 21547 89
+ 1441 1
= 21549 8195
imp 21550 89
all 21551
imp 21552 89
+ 8195 8
= 21554 148
spec 21551 8 2097
+ 1441 18
= 21557 2198
+ 15973 1
= 21557 21559
= 21557 1
+ 5 8305
+ 1 21562
+ 576 128
+ 15973 8347
= 1 21565
= 21565 1
+ 21294 2198
+ 21296 21220
= 21569 1
+ 1 8305
+ 5 21571
spec 32 8305 16424
+ 469 2198
+ 5 21574
+ 613 21220
+ 17 21576
= 21577 25
= 21576 1
+ 1 8195
+ 5 1441
= 21581 8
spec 16280 127 16281
refl 21580
law 21584
subst 21582 8195 8305 21583 21585
+ 620 8
+ 5 7126
= 21587 21588
all 21589
spec 34 469 2097
spec 21590 1 21591
spec 6261 127 21592
subst 21579 21580 21571 21586 21593
refl 21575
law 21595
subst 21578 21574 21571 21594 21596
+ 21296 1
+ 17 4661
= 21598 21599
spec 8241 469 8242
spec 21600 2198 21601
subst 21570 21575 21572 21597 21602
subst 21570 21572 21563 21573 21603
+ 21294 128
+ 21296 8347
= 21606 21598
refl 21605
law 21608
subst 21607 128 2198 20907 21609
+ 1 8347
= 21565 21611
refl 21564
law 21613
subst 21612 576 21294 21398 21614
subst 21567 21605 21568 21610 21615
subst 21567 21568 21563 21604 21616
subst 21566 21564 21563 21617 21614
+ 8305 13
+ 142 613
+ 21620 16136
= 21621 1
+ 1 21294
+ 127 21623
+ 5 21296
+ 142 21625
= 21626 1
+ 127 21294
+ 1 21628
+ 142 21296
+ 5 21630
= 21631 8
+ 142 25
= 21633 8238
spec 5275 5 5276
spec 21634 469 21635
refl 21629
law 21637
subst 21632 21628 21562 21636 21638
spec 2239 21294 16568
subst 21627 21629 21563 21639 21640
+ 469 13
+ 127 21642
+ 613 16136
+ 142 21644
= 21645 143
= 21644 1
+ 1 576
+ 5 15973
= 21649 8
refl 21648
law 21651
subst 21650 576 21294 21398 21652
spec 6261 5 21592
subst 21647 21648 21623 21653 21654
refl 21643
law 21656
subst 21646 21642 21623 21655 21657
+ 21620 1
+ 142 4661
= 21659 21660
spec 6215 469 6216
spec 21661 13 21662
subst 21622 21643 21624 21658 21663
subst 21622 21624 21563 21641 21664
+ 8305 8
+ 21620 18
= 21667 21659
refl 21666
law 21669
subst 21668 8 13 16370 21670
+ 1 18
= 21557 21672
refl 21554
law 21674
subst 21673 8195 8305 21583 21675
subst 21561 21666 21619 21671 21676
subst 21561 21619 21563 21665 21677
subst 21561 21563 21564 21618 21678
subst 21560 128 17 21285 21679
subst 21558 576 142 21275 21680
mp 21555 21556 21681
intro 21682
mp 21553 2097 21683
intro 21684
gen 21685
mp 131 2097 21686
intro 21687
dne 21688
mp 21548 2097 21689
intro 21690
gen 21691
mp 146 2097 21692
intro 21693
dne 21694
intro 21695
intro 21696
gen 21697
gen 21698
gen 21699
gen 21700
mp 160 21543 21701
intro 21702
= 2237 17
spec 11471 8 2097
+ 469 18
= 21706 1
= 21706 13
= 1 13712
subst 21709 8347 127 2097 13838
refl 127
law 21711
subst 4378 127 8347 21710 21712
+ 1 21220
+ 13712 5
= 1 21715
= 21715 1
+ 14000 5
= 21718 1
+ 5 5262
spec 32 142 16424
+ 17 576
= 21722 25
spec 6204 1 6205
refl 2238
law 21725
subst 21723 143 5262 21724 21726
+ 14000 1
+ 17 3903
= 21728 21729
spec 8241 142 8242
spec 21730 1 21731
subst 21719 2238 21720 21727 21732
subst 21719 21720 21714 21721 21733
= 21715 13
spec 6204 5 6205
refl 8391
law 21737
subst 21735 8347 21220 21736 21738
subst 21717 21229 21714 21734 21739
subst 21716 8391 21714 21740 21738
+ 142 13
+ 469 16136
= 21743 1
+ 5 13712
= 21745 8
refl 21611
law 21747
subst 21746 8347 21220 21736 21748
spec 6262 1 6263
spec 5274 5 21750
subst 21744 21611 21714 21749 21751
= 21706 3903
refl 2237
law 21754
subst 21753 8 13 16370 21755
subst 21707 21742 21714 21752 21756
subst 21707 21714 8391 21741 21757
subst 21708 8347 127 21713 21758
subst 21707 128 17 21285 21759
mp 21704 21705 21760
intro 21761
mp 11473 2097 21762
intro 21763
gen 21764
mp 131 2097 21765
intro 21766
dne 21767
mp 5927 2097 21768
intro 21769
gen 21770
mp 131 2097 21771
intro 21772
dne 21773
intro 21774
intro 21775
gen 21776
gen 21777
gen 21778
mp 141 21703 21779
intro 21780
= 4986 1
spec 121 0 2097
= 2987 1
subst 21784 5 1 2097 7609
mp 21782 21783 21785
intro 21786
intro 21787
gen 21788
gen 21789
mp 126 21781 21790
intro 21791
= 4147 208
spec 115 51 2097
mp 21793 21794 5004
intro 21795
gen 21796
mp 118 21792 21797
intro 21798
spec 110 1 2097
spec 3 1 2097
mp 3 21800 21801
intro 21802
gen 21803
mp 113 21799 21804
intro 21805
= 2612 1
spec 105 0 2097
mp 21807 21808 4990
intro 21809
gen 21810
mp 108 21806 21811
intro 21812
* 1 0
= 21814 0
spec 100 0 2097
mul0 1
law 21817
mp 21815 21816 21818
intro 21819
gen 21820
mp 103 21813 21821
intro 21822
spec 95 1 2097
mp 56 21824 8361
intro 21825
gen 21826
mp 98 21823 21827
intro 21828
spec 90 51 2097
mp 53 21830 8450
intro 21831
gen 21832
mp 93 21829 21833
intro 21834
* 69 208
* 5 208
* 17 21837
= 21836 21838
imp 84 21839
all 21840
* 59 0
* 5 21814
= 21842 21843
ind 84
* 69 0
= 21846 1
* 5 0
= 12792 70
= 1 21848
refl 21814
law 21851
subst 21850 21814 0 21818 21852
refl 21848
law 21854
subst 21849 0 21814 21853 21855
= 1 12792
mul0 5
law 21858
subst 21857 21848 0 21859 21855
subst 4151 21848 21843 21856 21860
mul0 59
law 21862
subst 21847 0 21843 21861 21863
mp 21844 21845 21864
* 453 6
= 21866 1
+ 82 69
* 453 5
+ 21869 453
= 21870 1
+ 83 69
+ 19237 453
= 21873 1
+ 59 5
* 17 21875
+ 69 17
* 127 21877
= 21878 358
* 17 6
= 1 21880
mulS 5 1
law 21882
refl 21837
law 21884
subst 21881 21837 21875 21883 21885
refl 21876
law 21887
subst 21879 21875 21837 21886 21888
= 1 21878
+ 69 1
* 127 21891
+ 19237 358
= 21892 21893
spec 16979 59 16980
spec 21894 5 21895
subst 21890 21876 21872 21896 21888
subst 21874 21876 21838 21889 21897
= 21870 18404
refl 21868
law 21900
subst 21899 82 83 2097 21901
subst 21871 21872 21838 21898 21902
mulS 69 1
law 21904
subst 21867 21868 21838 21903 21905
intro 21906
gen 21907
mp 21841 21865 21908
gen 21909
gen 21910
mp 87 21835 21911
intro 21912
* 5922 5
= 21914 1
* 1 18
* 5 5922
= 21917 1
+ 8296 64
+ 8323 11330
= 21920 1
+ 70 64
+ 163 11330
= 21923 12755
spec 66 1 2097
spec 65 5 21925
refl 21922
law 21927
subst 21924 64 59 21926 21928
+ 1 11330
= 21920 21930
spec 65 17 21925
refl 21919
law 21933
subst 21931 8296 70 21932 21934
subst 21921 21922 77 21929 21935
spec 8441 5 8443
subst 21918 21919 77 21936 21937
* 5922 1
* 1 5922
= 21939 21940
spec 66 18 2097
spec 21941 1 21942
subst 21915 21916 77 21938 21943
gen 21944
gen 21945
gen 21946
mp 81 21913 21947
intro 21948
* 17 21059
* 17 208
+ 69 21951
= 21950 21952
imp 72 21953
all 21954
* 5 2612
+ 59 21848
= 21956 21957
ind 72
* 17 4986
= 21960 1
= 69 1
+ 59 0
+ 69 0
= 21964 21891
refl 21963
law 21966
subst 21965 0 21848 21860 21967
= 1 21964
add0 59
law 21970
subst 21969 21963 59 21971 21967
subst 21962 21963 21957 21968 21972
= 21960 70
refl 21956
law 21975
subst 21974 2612 1 4990 21976
subst 21961 59 21957 21973 21977
mp 21958 21959 21978
* 127 21072
= 21980 1
* 17 9
s 18
* 127 21983
= 21984 1
+ 68 17
* 127 18
+ 21987 127
= 21988 1
+ 71 17
+ 453 163
+ 21991 127
= 21992 1
+ 70 17
+ 69 21994
+ 163 127
+ 453 21996
= 21997 11404
* 127 6
= 1 21999
mulS 17 1
law 22001
refl 21951
law 22003
subst 22000 21951 21994 22002 22004
refl 21995
law 22006
subst 21998 21994 21951 22005 22007
+ 21991 1
+ 453 12755
= 22009 22010
+ 11413 5
+ 22012 1
+ 11413 8
= 22013 22014
all 22015
spec 23 69 2097
spec 22016 70 22017
spec 22011 17 22018
subst 21993 21995 21952 22008 22019
= 21988 2198
refl 21986
law 22022
subst 22021 68 71 2097 22023
subst 21989 21990 21952 22020 22024
mulS 17 8
law 22026
subst 21985 21986 21952 22025 22027
= 21980 358
addS 5 1
law 22030
refl 21950
law 22032
subst 22029 21059 9 22031 22033
subst 21981 21982 21952 22028 22034
intro 22035
gen 22036
mp 21955 21979 22037
gen 22038
gen 22039
mp 75 21949 22040
intro 22041
= 21837 20003
imp 65 22043
all 22044
= 21814 48
ind 65
= 21848 1
subst 12828 48 0 12826 12830
subst 22048 0 48 22049 21818
mp 22046 22047 22050
= 21880 1
= 21877 1
+ 64 5
= 1 9456
spec 62 1 2097
spec 61 5 22056
refl 20003
law 22058
subst 22055 20003 22054 22057 22059
= 21877 42
refl 21875
law 22062
subst 22061 59 64 2097 22063
subst 22053 22054 20003 22060 22064
subst 22052 21875 20003 22065 21883
intro 22066
gen 22067
mp 22045 22051 22068
gen 22069
mp 67 22042 22070
intro 22071
* 6 208
+ 21837 208
= 22073 22074
imp 61 22075
all 22076
+ 21814 0
= 20123 22078
ind 61
= 20127 1
+ 21848 0
= 1 22082
add0 21814
law 22084
refl 22078
law 22086
subst 22083 22078 21814 22085 22087
subst 4151 21814 22078 22088 21853
subst 22081 0 22078 22089 20131
mp 22079 22080 22090
* 183 6
= 22092 1
+ 1202 183
= 22094 1
+ 60 6
+ 69 5
+ 22097 183
= 22098 1
+ 60 5
s 22100
+ 22097 17
s 22102
= 22103 1
+ 21875 1
s 22105
+ 21877 5
s 22107
= 22108 1
+ 21875 208
+ 21877 6
= 22111 21061
refl 22110
law 22113
subst 22112 21875 21837 21886 22114
= 1 22111
addS 21875 1
law 22117
subst 22116 22110 22106 22118 22114
subst 22109 22110 22074 22115 22119
= 22103 208
+ 22097 1
+ 21891 5
= 22122 22123
+ 546 1
+ 11404 5
= 22125 22126
all 22127
spec 29 59 2097
spec 22128 1 22129
spec 22124 5 22130
refl 22101
law 22132
subst 22121 22100 22105 22131 22133
subst 22104 22106 22074 22120 22134
addS 60 5
law 22136
subst 22099 22101 22074 22135 22137
= 22094 21064
subst 22139 58 60 2097 20244
subst 22095 22096 22074 22138 22140
mulS 6 1
law 22142
subst 22093 20242 22074 22141 22143
intro 22144
gen 22145
mp 22077 22091 22146
gen 22147
mp 63 22072 22148
intro 22149
* 51 208
= 22151 208
imp 56 22152
all 22153
= 20749 0
ind 56
mp 22155 22156 20827
* 51 6
= 22158 1
+ 55 51
+ 232 51
= 22161 1
+ 55 0
s 22163
+ 232 0
s 22165
= 22166 1
subst 11843 55 1 2097 11845
= 22166 208
add0 55
law 22170
refl 22164
law 22172
subst 22169 22163 55 22171 22173
subst 22167 11834 208 22168 22174
addS 55 0
law 22176
subst 22162 22164 208 22175 22177
mulS 51 1
law 22179
subst 22159 22160 208 22178 22180
intro 22181
gen 22182
mp 22154 22157 22183
mp 57 22150 22184
intro 22185
= 8432 1
+ 21814 1
+ 21848 5
= 22189 1
= 22189 13
refl 22188
law 22192
subst 22191 21814 0 21818 22193
subst 22190 2 1 21801 22194
mulS 1 0
law 22196
subst 22187 22188 1 22195 22197
gen 22198
mp 54 22186 22199
intro 22200
* 0 208
= 22202 0
imp 49 22203
all 22204
= 1014 0
ind 49
mp 22206 22207 12604
* 0 6
= 22209 1
+ 48 0
+ 12827 0
= 22212 1
add0 48
law 22214
subst 22213 48 0 2097 22215
mulS 0 1
law 22217
subst 22210 22211 0 22216 22218
intro 22219
gen 22220
mp 22205 22208 22221
mp 50 22201 22222
intro 22223
= 128 25
imp 22225 6700
= 143 8
= 142 5
imp 22227 22228
all 22229
spec 40 17 2097
spec 22230 5 22231
spec 22226 1 22232
= 150 1
= 8212 1
spec 14 5 4982
subst 22235 13 8 22236 2097
subst 22234 42 8 22237 21147
mp 36 22233 22238
intro 22239
gen 22240
gen 22241
gen 22242
mp 47 22224 22243
intro 22244
+ 17 208
= 22246 21059
imp 22247 37
imp 38 22248
all 22249
= 4986 2612
imp 22251 119
ind 38
subst 21784 2612 1 4990 2097
subst 3222 4986 1 22254 21077
intro 22255
mp 22252 22253 22256
= 21112 9
inj 25 8
law 22259
= 8208 1
subst 22261 21059 9 22031 2097
= 1 8208
addS 17 1
law 22264
refl 22246
law 22266
subst 22263 22246 21112 22265 22267
subst 21114 22246 9 22262 22268
mp 22258 22260 22269
mp 36 2097 22270
intro 22271
intro 22272
gen 22273
mp 22250 22257 22274
gen 22275
gen 22276
mp 41 22245 22277
intro 22278
+ 127 18
= 22280 1
+ 5922 5
= 22282 1
+ 16136 1
+ 10029 1
= 22285 16830
spec 8241 17 8242
spec 22286 1 22287
= 22282 13
spec 2228 5 2229
refl 19
law 22291
subst 22289 18 16136 22290 22292
subst 22283 22284 31 22288 22293
= 1 22282
+ 5922 1
= 22296 16829
spec 8393 5 8394
spec 22297 1 22298
subst 22295 19 20 22299 22292
subst 22281 19 31 22294 22300
gen 22301
gen 22302
gen 22303
mp 35 22279 22304
intro 22305
+ 17 13
+ 150 17
= 1 22308
spec 8393 1 8394
spec 8240 5 22310
refl 26
law 22312
subst 22309 26 22307 22311 22313
= 22280 128
refl 20
law 22316
subst 22315 8 13 16370 22317
subst 22281 22307 26 22314 22318
subst 22283 20 26 22319 22299
gen 22320
gen 22321
gen 22322
mp 30 22306 22323
intro 22324
+ 18 208
+ 17 21059
= 22326 22327
imp 21 22328
all 22329
+ 8 0
+ 5 2612
= 22331 22332
ind 21
+ 18 0
= 22335 1
= 18 25
= 1 4986
refl 2612
law 22339
subst 22338 2612 1 4990 22340
refl 8
law 22342
subst 22337 1 2612 22341 22343
add0 8
law 22345
subst 22336 8 22332 22344 22346
mp 22333 22334 22347
+ 5922 6
= 22349 1
s 19
s 22282
= 22352 1
s 20
s 22280
= 22355 1
+ 17 9
+ 127 21983
= 22358 128
= 1 21072
subst 22360 21059 9 22031 21085
refl 22357
law 22362
subst 22359 9 21059 22361 22363
= 1 22358
addS 17 8
law 22366
subst 22365 22357 22354 22367 22363
subst 22356 22357 22327 22364 22368
= 22352 208
refl 22351
law 22371
subst 22370 19 20 2097 22372
subst 22353 22354 22327 22369 22373
addS 18 1
law 22375
subst 22350 22351 22327 22374 22376
intro 22377
gen 22378
mp 22330 22348 22379
gen 22380
gen 22381
mp 24 22325 22382
intro 22383
= 21059 18590
imp 14 22385
all 22386
= 2612 2
ind 14
= 1 9973
refl 2
law 22391
subst 22390 2 1 21801 22392
subst 21782 1 2 22393 4990
mp 22388 22389 22394
= 21983 1
s 13
= 1 18593
spec 11 1 2097
spec 10 5 22399
subst 22398 18590 22397 22400 18621
= 21983 208
refl 9
law 22403
subst 22402 8 13 2097 22404
subst 22396 22397 18590 22401 22405
subst 21073 9 18590 22406 22031
intro 22407
gen 22408
mp 22387 22395 22409
gen 22410
mp 16 22384 22411
intro 22412
+ 6 208
s 21059
= 22414 22415
imp 10 22416
all 22417
+ 208 0
= 22419 4985
ind 10
+ 6 0
= 22422 1
subst 21015 1 2612 22341 5002
add0 208
law 22425
subst 22423 208 4985 22424 22426
mp 22420 22421 22427
+ 183 6
= 22429 1
s 7
s 18596
= 22432 1
s 9
s 21983
= 22435 208
refl 22434
law 22437
subst 22436 9 21059 22361 22438
= 22432 208
refl 22431
law 22441
subst 22440 7 9 2097 22442
subst 22433 22434 22415 22439 22443
addS 6 1
law 22445
subst 22430 22431 22415 22444 22446
intro 22447
gen 22448
mp 22418 22428 22449
gen 22450
mp 12 22413 22451
intro 22452
+ 0 208
= 22454 208
imp 3 22455
all 22456
= 12599 0
ind 3
mp 22458 22459 12601
+ 0 6
= 22461 1
s 2
s 9973
= 22464 208
refl 22463
law 22466
subst 22465 2 1 2097 22467
addS 0 1
law 22469
subst 22462 22463 208 22468 22470
intro 22471
gen 22472
mp 22457 22460 22473
mp 4 22453 22474"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = 0) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + (Nat.succ n3))) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n3)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ 0)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + (Nat.succ n3))) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n3)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n2 + (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n1)) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + (Nat.succ n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False))))) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + (Nat.succ n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False))))) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + (Nat.succ n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False))))) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + (Nat.succ n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n7) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n7)))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n7) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n7)))) → False)) → False) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False))))) → False)) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n2)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n4))) + (Nat.succ n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n7) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n7)))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n7) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n7)))) → False)) → False) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False))))) → False)) → False) → (n1 = n2)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + (Nat.succ n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ (((∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = 0)) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + (Nat.succ n3)))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) → False) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n3)))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))))))) ∧ ((∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ 0))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + (Nat.succ n3)))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) → False) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n3)))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n2 + (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n1)) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ n1)))))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n1))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + (Nat.succ n0))))))))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n0))))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)))))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0))))))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n1))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + (Nat.succ n0))))))))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n1))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + (Nat.succ n0))))))))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + (Nat.succ n0))))))))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n7)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n7)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n7))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n7)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n7)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n7))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 + n5) = n0))))))) → (((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n2))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n4))) + (Nat.succ n0))))))))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n7)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n7)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n7))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n7)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n7)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n7))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 + n5) = n0))))))) → (n1 = n2)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n1))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + (Nat.succ n0))))))))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n0))))))) → (∃ n2 : Nat, (((n0 + (Nat.succ (Nat.succ 0))) + n2) = n1)))))))))))) :=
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
