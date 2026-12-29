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
v n2
* 0 1
z
s 3
s 4
s 5
v n1
* 6 7
+ 2 8
v n0
* 6 10
+ 5 11
= 9 12
bot
imp 13 14
all 15
imp 16 14
imp 17 14
all 18
imp 19 14
+ 0 8
= 21 12
imp 22 14
all 23
imp 24 14
imp 25 14
all 26
imp 27 14
imp 28 14
+ 1 8
= 30 12
imp 31 14
all 32
imp 33 14
imp 34 14
all 35
imp 36 14
imp 29 37
imp 20 38
all 39
all 40
+ 5 10
= 42 7
imp 43 14
all 44
imp 45 14
* 7 10
= 47 1
imp 48 14
all 49
imp 50 14
= 10 4
imp 52 14
= 10 7
imp 53 54
imp 51 55
all 56
imp 57 14
imp 46 58
imp 59 14
imp 37 14
imp 51 61
imp 62 14
imp 63 14
imp 60 64
imp 65 14
imp 66 14
all 67
imp 68 14
imp 37 69
all 70
s 1
+ 72 10
= 73 7
imp 74 14
all 75
imp 76 14
imp 60 61
imp 78 14
imp 79 14
imp 77 80
imp 81 14
imp 82 14
all 83
imp 84 14
all 85
s 6
* 87 7
+ 2 88
* 87 10
+ 6 90
= 89 91
imp 92 14
all 93
imp 94 14
imp 95 14
all 96
imp 97 14
+ 0 88
= 99 91
imp 100 14
all 101
imp 102 14
imp 103 14
all 104
imp 105 14
imp 106 14
+ 1 88
= 108 91
imp 109 14
all 110
imp 111 14
imp 112 14
all 113
imp 114 14
imp 107 115
imp 98 116
all 117
all 118
imp 115 14
imp 51 120
imp 121 14
imp 122 14
imp 60 123
imp 124 14
imp 125 14
all 126
imp 127 14
imp 115 128
all 129
imp 60 120
imp 131 14
imp 132 14
imp 77 133
imp 134 14
imp 135 14
all 136
imp 137 14
all 138
s 87
s 140
* 141 7
+ 2 142
* 141 10
+ 140 144
= 143 145
imp 146 14
all 147
imp 148 14
imp 149 14
all 150
imp 151 14
+ 0 142
= 153 145
imp 154 14
all 155
imp 156 14
imp 157 14
all 158
imp 159 14
imp 160 14
+ 1 142
= 162 145
imp 163 14
all 164
imp 165 14
imp 166 14
all 167
imp 168 14
imp 161 169
imp 152 170
all 171
all 172
imp 169 14
imp 51 174
imp 175 14
imp 176 14
imp 60 177
imp 178 14
imp 179 14
all 180
imp 181 14
imp 169 182
all 183
imp 60 174
imp 185 14
imp 186 14
imp 77 187
imp 188 14
imp 189 14
all 190
imp 191 14
all 192
imp 193 14
imp 184 194
imp 195 14
imp 196 14
imp 173 197
imp 198 14
imp 199 14
imp 139 200
imp 201 14
imp 202 14
imp 130 203
imp 204 14
imp 205 14
imp 119 206
imp 207 14
imp 208 14
imp 86 209
imp 210 14
imp 211 14
imp 71 212
imp 213 14
imp 214 14
imp 41 215
imp 216 14"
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
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 212
all 236
= 231 6
imp 238 89
all 239
imp 240 89
all 241
s 127
= 7 243
imp 244 89
all 245
imp 246 89
* 243 1
+ 248 5
= 249 17
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
imp 256 89
all 257
imp 258 89
all 259
all 260
= 7 127
imp 262 89
all 263
imp 264 89
+ 69 1
= 266 127
imp 267 89
imp 265 268
imp 269 89
imp 270 89
all 271
imp 272 89
imp 273 89
all 274
imp 275 89
imp 235 276
all 277
all 278
* 142 127
+ 280 17
* 142 5
+ 281 282
* 142 1
+ 17 284
= 283 285
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
all 292
all 293
all 294
= 25 69
imp 296 89
all 297
imp 298 89
imp 235 299
all 300
all 301
= 70 5
imp 303 89
all 304
imp 305 89
imp 207 123
imp 306 307
all 308
all 309
= 8 0
imp 311 89
all 312
imp 313 89
imp 314 206
all 315
* 127 1
= 317 17
imp 318 89
all 319
imp 320 89
= 317 18
imp 322 89
all 323
imp 324 89
= 317 5
imp 326 89
all 327
imp 328 89
imp 325 329
imp 321 330
all 331
all 332
all 333
imp 325 321
imp 329 335
all 336
all 337
all 338
+ 17 163
+ 0 317
= 340 341
imp 342 89
all 343
imp 344 89
imp 345 89
all 346
imp 347 89
imp 348 306
all 349
all 350
+ 17 142
v n5
* 353 5
+ 352 354
+ 17 127
* 353 1
+ 356 357
= 355 358
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
+ 142 354
+ 127 357
= 366 367
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 365 374
all 375
all 376
all 377
all 378
+ 127 282
= 380 285
imp 381 89
all 382
imp 383 89
imp 384 89
all 385
imp 386 89
+ 17 282
+ 127 284
= 388 389
imp 390 89
all 391
imp 392 89
imp 393 89
all 394
imp 395 89
imp 387 396
all 397
all 398
all 399
imp 374 365
all 401
all 402
all 403
all 404
imp 306 348
all 406
all 407
+ 127 17
+ 409 284
= 380 410
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 417 329
imp 329 417
imp 419 89
imp 418 420
imp 421 89
all 422
all 423
all 424
+ 356 1
= 426 5
imp 427 89
all 428
imp 429 89
imp 201 430
imp 387 431
all 432
all 433
all 434
= 7 17
imp 436 89
all 437
imp 438 89
imp 215 439
all 440
all 441
+ 5 127
= 184 443
imp 444 89
all 445
imp 446 89
imp 447 123
imp 387 448
all 449
all 450
all 451
= 184 127
imp 453 89
all 454
imp 455 89
imp 265 119
imp 456 457
imp 387 458
all 459
all 460
all 461
+ 127 354
+ 17 357
= 463 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
= 366 464
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 471 478
imp 374 479
all 480
all 481
all 482
all 483
+ 161 354
* 127 17
+ 486 357
= 485 487
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 374 494
all 495
all 496
all 497
all 498
* 17 142
+ 500 354
* 17 127
+ 502 357
= 501 503
imp 504 89
all 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 374 510
all 511
all 512
all 513
all 514
v n6
* 516 5
+ 353 517
* 516 1
+ 142 519
= 518 520
imp 521 89
all 522
imp 523 89
imp 524 89
all 525
imp 526 89
+ 127 517
+ 17 519
= 528 529
imp 530 89
all 531
imp 532 89
imp 533 89
all 534
imp 535 89
* 353 127
+ 537 517
+ 161 519
= 538 539
imp 540 89
all 541
imp 542 89
imp 543 89
all 544
imp 545 89
imp 536 546
imp 527 547
all 548
all 549
all 550
all 551
all 552
s 51
s 554
* 555 5
+ 486 556
* 555 1
+ 554 558
= 557 559
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
+ 127 556
= 567 559
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
+ 17 556
= 576 559
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 575 583
imp 566 584
all 585
all 586
imp 188 123
all 588
all 589
+ 554 1
= 591 5
imp 592 89
all 593
imp 594 89
= 59 17
imp 596 89
all 597
imp 598 89
= 1 51
imp 600 89
= 1 5
imp 601 602
imp 599 603
all 604
imp 605 89
imp 595 606
imp 607 89
imp 608 89
imp 602 89
imp 610 89
imp 601 611
imp 612 89
imp 613 89
imp 599 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 609 619
imp 595 620
all 621
= 48 5
imp 623 89
all 624
imp 625 89
imp 626 206
all 627
= 5 0
imp 629 89
imp 207 630
imp 306 631
all 632
all 633
imp 439 89
imp 595 635
imp 636 89
imp 637 89
imp 599 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 609 643
imp 595 644
all 645
s 142
+ 647 1
= 648 127
imp 649 89
all 650
imp 651 89
= 231 17
imp 653 89
all 654
imp 655 89
s 161
+ 657 1
= 658 163
imp 659 89
all 660
imp 661 89
imp 123 662
imp 656 663
imp 652 664
all 665
all 666
all 667
all 668
imp 265 597
imp 670 89
imp 671 89
imp 456 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 609 680
imp 680 609
imp 682 89
imp 681 683
imp 684 89
imp 595 685
all 686
imp 387 219
imp 265 688
all 689
all 690
all 691
imp 306 329
imp 321 693
all 694
all 695
all 696
imp 583 89
imp 599 698
imp 699 89
imp 700 89
imp 608 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 583 706
all 707
* 51 5
s 709
= 591 710
imp 711 89
all 712
imp 713 89
* 1 710
+ 715 51
= 17 716
imp 717 89
all 718
imp 719 89
imp 720 89
imp 714 721
imp 722 89
= 184 0
imp 724 89
all 725
imp 726 89
* 183 127
s 728
= 7 729
imp 730 89
all 731
imp 732 89
* 1 729
+ 734 5
= 142 735
imp 736 89
all 737
imp 738 89
imp 739 89
imp 733 740
imp 741 89
* 183 5
s 743
+ 744 1
s 183
* 746 127
s 747
= 745 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 743
= 142 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
imp 742 761
imp 727 762
all 763
all 764
imp 723 89
imp 765 766
imp 767 89
imp 768 89
imp 723 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
= 231 69
imp 778 89
all 779
imp 780 89
imp 235 781
imp 656 782
all 783
all 784
= 317 69
imp 786 89
all 787
imp 788 89
imp 321 789
all 790
all 791
all 792
= 8 127
imp 794 89
all 795
imp 796 89
imp 797 599
imp 235 798
all 799
imp 136 89
imp 800 801
imp 802 89
imp 803 89
imp 235 804
imp 805 89
imp 806 89
all 807
imp 808 89
all 809
all 810
* 729 1
+ 812 5
= 813 142
imp 814 89
all 815
imp 816 89
imp 817 89
imp 733 818
imp 819 89
imp 820 742
all 821
all 822
all 823
all 824
imp 742 89
all 826
imp 827 89
all 828
all 829
all 830
* 5 5
* 5 832
s 833
= 58 834
imp 835 89
all 836
imp 837 89
imp 235 838
all 839
* 486 59
* 163 70
= 841 842
all 843
all 844
all 845
all 846
= 231 142
imp 848 89
all 849
imp 850 89
= 8 142
imp 852 89
all 853
imp 854 89
= 59 353
imp 856 89
all 857
imp 858 89
imp 855 859
imp 235 860
all 861
= 25 127
imp 863 89
all 864
imp 865 89
* 183 353
s 867
* 868 5
* 243 353
s 870
* 871 1
s 872
= 869 873
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 439 880
imp 866 881
imp 862 882
imp 851 883
all 884
all 885
all 886
all 887
s 70
* 5 889
+ 890 1
* 17 891
s 892
s 69
* 894 889
= 893 895
all 896
all 897
all 898
= 59 127
imp 900 89
all 901
imp 902 89
imp 219 903
imp 235 904
all 905
* 6 142
s 907
* 908 1
* 243 142
s 910
* 911 17
s 912
= 909 913
imp 914 89
all 915
imp 916 89
imp 265 917
all 918
imp 919 89
all 920
imp 921 89
imp 906 922
imp 656 923
all 924
all 925
s 248
+ 486 5
* 927 928
+ 17 929
* 1 928
+ 931 17
* 932 243
+ 933 5
= 930 934
all 935
all 936
all 937
all 938
= 184 911
imp 940 89
all 941
imp 942 89
* 1 911
+ 944 17
= 353 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
* 911 1
= 953 5
imp 954 89
all 955
imp 956 89
+ 353 5
= 958 945
imp 959 89
all 960
imp 961 89
imp 962 89
imp 943 963
imp 964 89
imp 957 965
imp 952 966
all 967
all 968
all 969
all 970
all 971
= 231 127
imp 973 89
all 974
imp 975 89
= 59 142
imp 977 89
all 978
imp 979 89
imp 797 980
imp 235 981
all 982
= 5 945
imp 984 89
all 985
imp 986 89
imp 987 89
imp 943 988
imp 989 89
= 184 353
imp 991 89
all 992
imp 993 89
* 183 516
s 995
= 7 996
imp 997 89
all 998
imp 999 89
v n7
* 1 996
+ 1002 5
= 1001 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1000 1008
imp 1009 89
= 127 1003
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1000 1015
imp 1016 89
imp 1010 1017
imp 994 1018
all 1019
all 1020
imp 1021 89
imp 990 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 797 1027
imp 983 1028
imp 976 1029
all 1030
all 1031
all 1032
all 1033
imp 742 855
all 1035
all 1036
all 1037
all 1038
s 353
= 648 1040
imp 1041 89
all 1042
imp 1043 89
* 647 5
+ 1045 127
= 1046 353
* 647 1
+ 1048 17
= 1049 353
imp 1050 219
imp 1047 1051
imp 1044 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
= 184 243
imp 1060 89
all 1061
imp 1062 89
+ 248 17
= 1064 142
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
= 249 142
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 247 1076
imp 1077 89
imp 1078 119
imp 1071 1079
all 1080
all 1081
all 1082
all 1083
imp 742 820
all 1085
all 1086
all 1087
all 1088
= 7 911
imp 1090 89
all 1091
imp 1092 89
+ 944 5
= 353 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 1101 119
imp 952 1102
all 1103
all 1104
all 1105
all 1106
all 1107
= 143 5
imp 1109 89
all 1110
imp 1111 89
* 183 142
s 1113
= 7 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 5
= 127 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
imp 1010 1127
imp 994 1128
all 1129
all 1130
imp 1131 89
all 1132
imp 1133 89
imp 1112 1134
imp 800 1135
imp 235 1136
all 1137
all 1138
all 1139
all 1140
+ 243 1
s 1045
= 1142 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 127
= 17 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
= 184 516
imp 1157 89
all 1158
imp 1159 89
* 183 1001
s 1161
= 7 1162
imp 1163 89
all 1164
imp 1165 89
v n8
* 1 1162
+ 1168 5
= 1167 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1166 1174
imp 1175 89
imp 1176 742
imp 1160 1177
all 1178
all 1179
imp 1180 89
imp 1156 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
all 1189
all 1190
all 1191
all 1192
* 183 1167
s 1194
= 7 1195
imp 1196 89
all 1197
imp 1198 89
v n9
* 1 1195
+ 1201 5
= 1200 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1199 1207
imp 1208 89
imp 1209 1010
imp 994 1210
all 1211
all 1212
= 353 1120
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1118 1218
imp 1219 89
imp 1220 1010
imp 456 1221
imp 1213 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
imp 1160 762
all 1231
all 1232
imp 1156 89
imp 1233 1234
imp 1235 89
imp 1236 89
imp 723 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
s 516
= 184 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 762
all 1251
all 1252
* 647 127
s 1254
+ 1255 1
s 647
* 1257 5
s 1258
= 1256 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 1254
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1253 1273
imp 1274 89
imp 1275 89
imp 723 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1245 1284
all 1285
all 1286
imp 1245 89
all 1288
imp 1289 89
all 1290
= 1142 710
imp 1292 89
all 1293
imp 1294 89
+ 715 127
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 1303 89
imp 765 1304
imp 1305 89
imp 1306 89
imp 723 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 600
all 1316
= 1142 1259
imp 1318 89
all 1319
imp 1320 89
+ 1264 127
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 1253 1330
imp 1331 89
imp 1332 89
imp 723 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 184 1001
imp 1342 89
all 1343
imp 1344 89
imp 1345 762
all 1346
all 1347
* 1040 5
s 1349
= 1142 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 127
= 17 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
imp 1363 89
imp 1348 1364
imp 1365 89
imp 1366 89
imp 723 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
* 183 1
= 5 1376
imp 1377 89
imp 1375 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1341 1383
all 1384
all 1385
imp 1245 235
all 1387
all 1388
imp 599 119
imp 306 1390
all 1391
all 1392
= 59 51
imp 1394 89
all 1395
imp 1396 89
imp 1397 600
all 1398
imp 1397 89
imp 608 1400
all 1401
imp 1245 306
imp 656 1403
all 1404
all 1405
imp 119 306
all 1407
all 1408
= 648 1350
imp 1410 89
all 1411
imp 1412 89
+ 1355 142
= 17 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1413 1419
imp 1420 89
imp 1421 89
imp 1348 1422
imp 1423 89
imp 1424 89
imp 723 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1375 119
imp 1433 1434
all 1435
all 1436
all 1437
+ 1167 516
= 184 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 762
all 1444
all 1445
+ 516 142
s 1447
* 1448 5
s 1449
= 1142 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1446 1464
imp 1465 89
imp 1466 89
imp 723 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 329
all 1476
all 1477
imp 1245 1478
all 1479
all 1480
= 184 1167
imp 1482 89
all 1483
imp 1484 89
imp 1485 762
all 1486
all 1487
* 1246 5
s 1489
= 648 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 142
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1488 1504
imp 1505 89
imp 1506 89
imp 723 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1375 306
imp 1515 1516
all 1517
all 1518
imp 123 1519
all 1520
all 1521
imp 1245 329
all 1523
imp 123 1524
imp 656 1525
all 1526
all 1527
imp 608 698
imp 1529 89
imp 1530 89
imp 201 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
all 1536
s 555
* 1538 5
+ 486 1539
* 1538 1
+ 555 1541
= 1540 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
+ 127 1539
= 1550 1542
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
+ 17 1539
= 1559 1542
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1558 1566
imp 1549 1567
all 1568
all 1569
imp 1566 89
imp 599 1571
imp 1572 89
imp 1573 89
imp 608 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1566 1579
all 1580
imp 608 1571
imp 1582 89
imp 1583 89
imp 201 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
all 1589
s 1538
s 1591
* 1592 5
+ 486 1593
* 1592 1
+ 1591 1595
= 1594 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
+ 127 1593
= 1604 1596
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
+ 17 1593
= 1613 1596
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1612 1620
imp 1603 1621
all 1622
all 1623
imp 1620 89
imp 599 1625
imp 1626 89
imp 1627 89
imp 608 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1620 1633
all 1634
imp 608 1625
imp 1636 89
imp 1637 89
imp 201 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
all 1643
imp 1644 89
imp 1635 1645
imp 1646 89
imp 1647 89
imp 1624 1648
imp 1649 89
imp 1650 89
imp 1590 1651
imp 1652 89
imp 1653 89
imp 1581 1654
imp 1655 89
imp 1656 89
imp 1570 1657
imp 1658 89
imp 1659 89
imp 1537 1660
imp 1661 89
imp 1662 89
imp 708 1663
imp 1664 89
hyp
mp 587 1666 1666
mp 708 1666 1666
mp 1537 1666 1666
mp 1570 1666 1666
mp 1581 1666 1666
mp 1590 1666 1666
mp 1624 1666 1666
mp 1635 1666 1666
mp 1644 1674 1666
intro 1675
mp 1647 1673 1676
intro 1677
mp 1650 1672 1678
intro 1679
mp 1653 1671 1680
intro 1681
mp 1656 1670 1682
intro 1683
mp 1659 1669 1684
intro 1685
mp 1662 1668 1686
intro 1687
mp 1665 1667 1688
intro 1689
intro 1690
spec 1290 1 1666
= 1142 5
imp 1693 89
all 1694
imp 1695 89
imp 1696 1638
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
spec 236 1 1666
imp 1375 235
spec 1388 5 1666
spec 1703 1 1704
mp 1245 1705 1666
mp 235 1702 1706
= 648 5
imp 1708 89
all 1709
imp 1710 89
imp 1711 1638
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
* 1592 17
+ 1717 1591
= 59 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 1625
imp 1723 89
imp 1724 89
imp 608 1725
imp 1726 89
imp 1727 89
all 1728
+ 1718 1593
= 1730 1596
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
+ 1595 1591
spec 1634 1738 1666
* 1592 127
+ 1740 17
+ 1741 1593
+ 17 1595
= 1742 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
all 1750
spec 294 1592 1666
spec 1751 1 1752
spec 1750 1591 1753
mp 1737 1739 1754
+ 1040 1
= 1756 5
imp 1757 89
all 1758
imp 1759 89
imp 1760 1638
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
spec 1763 1 1666
imp 855 89
spec 441 1 1666
spec 440 127 1768
spec 1401 1 1666
mp 608 1770 1666
+ 1718 51
= 59 1772
imp 1773 89
all 1774
imp 1775 89
+ 1740 1591
= 70 1777
imp 1778 89
all 1779
imp 1780 89
+ 1777 5
= 70 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 306
imp 1781 1787
+ 1593 1591
spec 333 1 1666
spec 332 1789 1790
spec 1788 51 1791
mp 1722 1792 1666
s 1789
+ 1789 51
s 1718
= 1796 1
+ 5 5
+ 5 1798
+ 5 1799
+ 5 1800
+ 5 1801
+ 51 1802
+ 51 1803
+ 51 1804
+ 51 1805
+ 51 1806
+ 51 1807
= 1 1772
= 1772 1
+ 1807 51
+ 17 17
+ 17 1812
+ 17 1813
+ 17 1814
+ 17 1815
+ 51 1816
+ 51 1817
+ 51 1818
+ 51 1819
+ 51 1820
+ 1821 51
= 1822 1
+ 1806 51
+ 51 1824
+ 1820 51
+ 51 1826
= 1827 231
= 1826 1
+ 1805 51
+ 51 1830
+ 1819 51
+ 51 1832
= 1833 231
= 1832 1
+ 1804 51
+ 51 1836
+ 1818 51
+ 51 1838
= 1839 231
= 1838 1
+ 1803 51
+ 51 1842
+ 1817 51
+ 51 1844
= 1845 231
= 1844 1
+ 1802 51
+ 51 1848
+ 1816 51
+ 51 1850
= 1851 231
= 1850 1
+ 51 1801
+ 5 1854
+ 17 231
+ 51 25
= 1856 1857
+ 127 8
+ 5 128
= 1859 1860
all 1861
spec 34 5 1666
spec 1862 51 1863
spec 1858 1801 1864
+ 1801 51
+ 5 1866
+ 1815 51
+ 17 1868
= 1869 25
= 1868 1
+ 51 1800
+ 5 1872
spec 1858 1800 1864
+ 1800 51
+ 5 1875
+ 1814 51
+ 17 1877
= 1878 25
= 1877 1
+ 51 1799
+ 5 1881
spec 1858 1799 1864
+ 1799 51
+ 5 1884
+ 1813 51
+ 17 1886
= 1887 25
= 1886 1
+ 51 1798
+ 5 1890
spec 1858 1798 1864
+ 1798 51
+ 5 1893
+ 1812 51
+ 17 1895
= 1896 25
= 1895 1
+ 51 5
+ 5 1899
spec 1858 5 1864
+ 5 51
+ 5 1902
+ 17 51
+ 17 1904
= 1905 25
= 25 42
spec 15 5 1666
spec 1907 51 1908
refl 1903
law 1910
subst 1906 1902 1899 1909 1911
+ 1812 1
+ 17 25
= 1913 1914
= 174 1859
all 1916
spec 23 5 1666
spec 1917 5 1918
spec 1915 51 1919
subst 1898 1903 1900 1912 1920
subst 1898 1900 1890 1901 1921
refl 1894
law 1923
subst 1897 1893 1890 1922 1924
+ 1813 1
+ 17 1913
= 1926 1927
spec 1917 1798 1918
spec 1928 51 1929
subst 1889 1894 1891 1925 1930
subst 1889 1891 1881 1892 1931
refl 1885
law 1933
subst 1888 1884 1881 1932 1934
+ 1814 1
+ 17 1926
= 1936 1937
spec 1917 1799 1918
spec 1938 51 1939
subst 1880 1885 1882 1935 1940
subst 1880 1882 1872 1883 1941
refl 1876
law 1943
subst 1879 1875 1872 1942 1944
+ 1815 1
+ 17 1936
= 1946 1947
spec 1917 1800 1918
spec 1948 51 1949
subst 1871 1876 1873 1945 1950
subst 1871 1873 1854 1874 1951
refl 1867
law 1953
subst 1870 1866 1854 1952 1954
+ 1816 1
+ 17 1946
= 1956 1957
spec 1917 1801 1918
spec 1958 51 1959
subst 1853 1867 1855 1955 1960
subst 1853 1855 1803 1865 1961
refl 1849
law 1963
subst 1852 1848 1803 1962 1964
+ 1817 1
+ 51 1956
= 1966 1967
+ 1899 1
+ 51 8
= 1969 1970
all 1971
spec 23 51 1666
spec 1972 1802 1973
spec 1968 51 1974
subst 1847 1849 1804 1965 1975
refl 1843
law 1977
subst 1846 1842 1804 1976 1978
+ 1818 1
+ 51 1966
= 1980 1981
spec 1972 1803 1973
spec 1982 51 1983
subst 1841 1843 1805 1979 1984
refl 1837
law 1986
subst 1840 1836 1805 1985 1987
+ 1819 1
+ 51 1980
= 1989 1990
spec 1972 1804 1973
spec 1991 51 1992
subst 1835 1837 1806 1988 1993
refl 1831
law 1995
subst 1834 1830 1806 1994 1996
+ 1820 1
+ 51 1989
= 1998 1999
spec 1972 1805 1973
spec 2000 51 2001
subst 1829 1831 1807 1997 2002
refl 1825
law 2004
subst 1828 1824 1807 2003 2005
+ 1821 1
+ 51 1998
= 2007 2008
spec 1972 1806 1973
spec 2009 51 2010
subst 1823 1825 1808 2006 2011
+ 1 51
= 1772 2013
= 1718 1
+ 51 51
+ 51 2016
+ 51 2017
+ 51 2018
+ 1802 2019
+ 1816 2019
= 2021 1
+ 51 1854
+ 51 2023
+ 51 2024
+ 51 2025
+ 5 2026
+ 51 1815
+ 51 2028
+ 51 2029
+ 51 2030
+ 51 2031
+ 17 2032
= 2033 1
+ 5 2025
+ 51 2035
+ 17 2031
+ 51 2037
= 2038 231
= 2037 1
+ 5 2024
+ 51 2041
+ 17 2030
+ 51 2043
= 2044 231
= 2043 1
+ 5 2023
+ 51 2047
+ 17 2029
+ 51 2049
= 2050 231
= 2049 1
+ 51 1855
+ 17 2028
+ 51 2054
= 2055 231
refl 2053
law 2057
subst 2056 1855 1803 1865 2058
spec 1858 1854 1864
subst 2052 2053 1804 2059 2060
refl 2048
law 2062
subst 2051 2047 1804 2061 2063
spec 1858 2023 1864
subst 2046 2048 1805 2064 2065
refl 2042
law 2067
subst 2045 2041 1805 2066 2068
spec 1858 2024 1864
subst 2040 2042 1806 2069 2070
refl 2036
law 2072
subst 2039 2035 1806 2071 2073
spec 1858 2025 1864
subst 2034 2036 1807 2074 2075
+ 1801 2019
+ 5 2077
+ 1815 2019
+ 17 2079
= 2080 25
= 2079 1
+ 51 1872
+ 51 2083
+ 51 2084
+ 51 2085
+ 5 2086
+ 51 1814
+ 51 2088
+ 51 2089
+ 51 2090
+ 51 2091
+ 17 2092
= 2093 1
+ 5 2085
+ 51 2095
+ 17 2091
+ 51 2097
= 2098 231
= 2097 1
+ 5 2084
+ 51 2101
+ 17 2090
+ 51 2103
= 2104 231
= 2103 1
+ 5 2083
+ 51 2107
+ 17 2089
+ 51 2109
= 2110 231
= 2109 1
+ 51 1873
+ 17 2088
+ 51 2114
= 2115 231
refl 2113
law 2117
subst 2116 1873 1854 1874 2118
spec 1858 1872 1864
subst 2112 2113 2023 2119 2120
refl 2108
law 2122
subst 2111 2107 2023 2121 2123
spec 1858 2083 1864
subst 2106 2108 2024 2124 2125
refl 2102
law 2127
subst 2105 2101 2024 2126 2128
spec 1858 2084 1864
subst 2100 2102 2025 2129 2130
refl 2096
law 2132
subst 2099 2095 2025 2131 2133
spec 1858 2085 1864
subst 2094 2096 2026 2134 2135
+ 1800 2019
+ 5 2137
+ 1814 2019
+ 17 2139
= 2140 25
= 2139 1
+ 51 1881
+ 51 2143
+ 51 2144
+ 51 2145
+ 5 2146
+ 51 1813
+ 51 2148
+ 51 2149
+ 51 2150
+ 51 2151
+ 17 2152
= 2153 1
+ 5 2145
+ 51 2155
+ 17 2151
+ 51 2157
= 2158 231
= 2157 1
+ 5 2144
+ 51 2161
+ 17 2150
+ 51 2163
= 2164 231
= 2163 1
+ 5 2143
+ 51 2167
+ 17 2149
+ 51 2169
= 2170 231
= 2169 1
+ 51 1882
+ 17 2148
+ 51 2174
= 2175 231
refl 2173
law 2177
subst 2176 1882 1872 1883 2178
spec 1858 1881 1864
subst 2172 2173 2083 2179 2180
refl 2168
law 2182
subst 2171 2167 2083 2181 2183
spec 1858 2143 1864
subst 2166 2168 2084 2184 2185
refl 2162
law 2187
subst 2165 2161 2084 2186 2188
spec 1858 2144 1864
subst 2160 2162 2085 2189 2190
refl 2156
law 2192
subst 2159 2155 2085 2191 2193
spec 1858 2145 1864
subst 2154 2156 2086 2194 2195
+ 1799 2019
+ 5 2197
+ 1813 2019
+ 17 2199
= 2200 25
= 2199 1
+ 51 1890
+ 51 2203
+ 51 2204
+ 51 2205
+ 5 2206
+ 51 1812
+ 51 2208
+ 51 2209
+ 51 2210
+ 51 2211
+ 17 2212
= 2213 1
+ 5 2205
+ 51 2215
+ 17 2211
+ 51 2217
= 2218 231
= 2217 1
+ 5 2204
+ 51 2221
+ 17 2210
+ 51 2223
= 2224 231
= 2223 1
+ 5 2203
+ 51 2227
+ 17 2209
+ 51 2229
= 2230 231
= 2229 1
+ 51 1891
+ 17 2208
+ 51 2234
= 2235 231
refl 2233
law 2237
subst 2236 1891 1881 1892 2238
spec 1858 1890 1864
subst 2232 2233 2143 2239 2240
refl 2228
law 2242
subst 2231 2227 2143 2241 2243
spec 1858 2203 1864
subst 2226 2228 2144 2244 2245
refl 2222
law 2247
subst 2225 2221 2144 2246 2248
spec 1858 2204 1864
subst 2220 2222 2145 2249 2250
refl 2216
law 2252
subst 2219 2215 2145 2251 2253
spec 1858 2205 1864
subst 2214 2216 2146 2254 2255
+ 1798 2019
+ 5 2257
+ 1812 2019
+ 17 2259
= 2260 25
= 2259 1
+ 51 1899
+ 51 2263
+ 51 2264
+ 51 2265
+ 5 2266
+ 51 17
+ 51 2268
+ 51 2269
+ 51 2270
+ 51 2271
+ 17 2272
= 2273 1
+ 5 2265
+ 51 2275
+ 17 2271
+ 51 2277
= 2278 231
= 2277 1
+ 5 2264
+ 51 2281
+ 17 2270
+ 51 2283
= 2284 231
= 2283 1
+ 5 2263
+ 51 2287
+ 17 2269
+ 51 2289
= 2290 231
= 2289 1
+ 51 1900
+ 17 2268
+ 51 2294
= 2295 231
refl 2293
law 2297
subst 2296 1900 1890 1901 2298
spec 1858 1899 1864
subst 2292 2293 2203 2299 2300
refl 2288
law 2302
subst 2291 2287 2203 2301 2303
spec 1858 2263 1864
subst 2286 2288 2204 2304 2305
refl 2282
law 2307
subst 2285 2281 2204 2306 2308
spec 1858 2264 1864
subst 2280 2282 2205 2309 2310
refl 2276
law 2312
subst 2279 2275 2205 2311 2313
spec 1858 2265 1864
subst 2274 2276 2206 2314 2315
+ 5 2019
+ 5 2317
+ 17 2019
+ 17 2319
= 2320 25
= 2319 1
+ 5 2018
+ 51 2323
+ 17 2018
+ 51 2325
= 2326 231
= 2325 1
+ 5 2017
+ 51 2329
+ 17 2017
+ 51 2331
= 2332 231
= 2331 1
+ 5 2016
+ 51 2335
+ 17 2016
+ 51 2337
= 2338 231
= 2337 1
+ 51 1902
+ 51 1904
= 2342 231
refl 2341
law 2344
subst 2343 1902 1899 1909 2345
spec 1858 51 1864
subst 2340 2341 2263 2346 2347
refl 2336
law 2349
subst 2339 2335 2263 2348 2350
spec 1858 2016 1864
subst 2334 2336 2264 2351 2352
refl 2330
law 2354
subst 2333 2329 2264 2353 2355
spec 1858 2017 1864
subst 2328 2330 2265 2356 2357
refl 2324
law 2359
subst 2327 2323 2265 2358 2360
spec 1858 2018 1864
subst 2322 2324 2266 2361 2362
refl 2318
law 2364
subst 2321 2317 2266 2363 2365
spec 1915 2019 1919
subst 2262 2318 2267 2366 2367
subst 2262 2267 2206 2316 2368
refl 2258
law 2370
subst 2261 2257 2206 2369 2371
spec 1928 2019 1929
subst 2202 2258 2207 2372 2373
subst 2202 2207 2146 2256 2374
refl 2198
law 2376
subst 2201 2197 2146 2375 2377
spec 1938 2019 1939
subst 2142 2198 2147 2378 2379
subst 2142 2147 2086 2196 2380
refl 2138
law 2382
subst 2141 2137 2086 2381 2383
spec 1948 2019 1949
subst 2082 2138 2087 2384 2385
subst 2082 2087 2026 2136 2386
refl 2078
law 2388
subst 2081 2077 2026 2387 2389
spec 1958 2019 1959
subst 2022 2078 2027 2390 2391
subst 2022 2027 1807 2076 2392
+ 1802 1591
+ 1816 1591
= 2395 1956
= 1591 1
+ 2018 51
= 2398 1
+ 2017 51
+ 51 2400
= 2401 231
= 2400 1
+ 2016 51
+ 51 2404
= 2405 231
+ 2016 1
+ 51 231
= 2407 2408
spec 1972 51 1973
spec 2409 51 2410
refl 2405
law 2412
subst 2406 2404 2017 2411 2413
+ 2017 1
+ 51 2407
= 2415 2416
spec 1972 2016 1973
spec 2417 51 2418
subst 2403 2405 2018 2414 2419
refl 2401
law 2421
subst 2402 2400 2018 2420 2422
+ 2018 1
+ 51 2415
= 2424 2425
spec 1972 2017 1973
spec 2426 51 2427
subst 2399 2401 2019 2423 2428
s 2018
= 1 2398
+ 2018 0
s 2432
= 2433 208
add0 2018
law 2435
refl 2433
law 2437
subst 2434 2432 2018 2436 2438
addS 2018 0
law 2440
subst 2399 2433 2430 2439 2441
refl 2398
law 2443
subst 2431 2398 2430 2442 2444
= 1591 208
= 1538 1
s 2017
= 1 2400
+ 2017 0
s 2450
= 2451 208
add0 2017
law 2453
refl 2451
law 2455
subst 2452 2450 2017 2454 2456
addS 2017 0
law 2458
subst 2403 2451 2448 2457 2459
refl 2400
law 2461
subst 2449 2400 2448 2460 2462
= 1538 208
= 555 1
s 2016
= 1 2404
= 2404 1
+ 2016 0
s 2469
= 2470 208
add0 2016
law 2472
refl 2470
law 2474
subst 2471 2469 2016 2473 2475
addS 2016 0
law 2477
subst 2468 2470 2466 2476 2478
refl 2404
law 2480
subst 2467 2404 2466 2479 2481
= 555 208
= 1 2016
= 2016 1
+ 51 0
s 2486
= 2487 208
add0 51
law 2489
refl 2487
law 2491
subst 2488 2486 51 2490 2492
addS 51 0
law 2494
subst 2485 2487 554 2493 2495
refl 2016
law 2497
subst 2484 2016 554 2496 2498
refl 555
law 2500
subst 2483 554 2016 2499 2501
subst 2465 2466 2404 2482 2502
subst 2465 2404 2017 2411 2503
refl 1538
law 2505
subst 2464 555 2017 2504 2506
subst 2447 2448 2400 2463 2507
subst 2447 2400 2018 2420 2508
refl 1591
law 2510
subst 2446 1538 2018 2509 2511
subst 2397 2430 2398 2445 2512
subst 2397 2398 2019 2429 2513
refl 2394
law 2515
subst 2396 1591 2019 2514 2516
+ 1 1591
= 1718 2518
= 1717 1
+ 51 2019
* 2521 5
* 2521 17
= 2523 1
* 2019 5
+ 709 2525
* 51 17
* 2019 17
+ 2527 2528
= 2529 1
+ 5 2525
+ 17 2528
= 2532 25
= 2528 1
* 2018 5
+ 709 2535
* 2018 17
+ 2527 2537
= 2538 1
+ 5 2535
+ 17 2537
= 2541 25
= 2537 1
* 2017 5
+ 709 2544
* 2017 17
+ 2527 2546
= 2547 1
+ 5 2544
+ 17 2546
= 2550 25
= 2546 1
* 2016 5
+ 709 2553
* 2016 17
+ 2527 2555
= 2556 1
+ 5 2553
+ 17 2555
= 2559 25
= 2555 1
+ 709 709
+ 2527 2527
= 2563 1
+ 5 709
+ 17 2527
= 2566 25
spec 56 5 1666
refl 2565
law 2569
subst 2567 709 5 2568 2570
+ 1 2527
= 2563 2572
refl 2562
law 2574
subst 2573 709 5 2568 2575
subst 2564 2565 1798 2571 2576
* 2016 1
+ 55 55
= 2578 2579
* 1899 1
+ 55 59
= 2581 2582
all 2583
spec 80 51 1666
spec 2584 51 2585
spec 2580 5 2586
subst 2561 2562 1798 2577 2587
refl 2558
law 2589
subst 2560 2553 1798 2588 2590
+ 1 2555
= 2556 2592
refl 2554
law 2594
subst 2593 709 5 2568 2595
subst 2557 2558 1799 2591 2596
* 2017 1
+ 55 2578
= 2598 2599
spec 2584 2016 2585
spec 2600 5 2601
subst 2552 2554 1799 2597 2602
refl 2549
law 2604
subst 2551 2544 1799 2603 2605
+ 1 2546
= 2547 2607
refl 2545
law 2609
subst 2608 709 5 2568 2610
subst 2548 2549 1800 2606 2611
* 2018 1
+ 55 2598
= 2613 2614
spec 2584 2017 2585
spec 2615 5 2616
subst 2543 2545 1800 2612 2617
refl 2540
law 2619
subst 2542 2535 1800 2618 2620
+ 1 2537
= 2538 2622
refl 2536
law 2624
subst 2623 709 5 2568 2625
subst 2539 2540 1801 2621 2626
* 2019 1
+ 55 2613
= 2628 2629
spec 2584 2018 2585
spec 2630 5 2631
subst 2534 2536 1801 2627 2632
refl 2531
law 2634
subst 2533 2525 1801 2633 2635
+ 1 2528
= 2529 2637
refl 2526
law 2639
subst 2638 709 5 2568 2640
subst 2530 2531 1802 2636 2641
* 2521 1
+ 55 2628
= 2643 2644
spec 2584 2019 2585
spec 2645 5 2646
subst 2524 2526 1802 2642 2647
* 1 17
= 1717 2649
= 1592 1
+ 2019 51
= 2652 1
+ 51 2398
= 2654 231
refl 2654
law 2656
subst 2655 2398 2019 2429 2657
+ 2019 1
+ 51 2424
= 2659 2660
spec 1972 2018 1973
spec 2661 51 2662
subst 2653 2654 2521 2658 2663
s 2019
= 1 2652
+ 2019 0
s 2667
= 2668 208
add0 2019
law 2670
refl 2668
law 2672
subst 2669 2667 2019 2671 2673
addS 2019 0
law 2675
subst 2653 2668 2665 2674 2676
refl 2652
law 2678
subst 2666 2652 2665 2677 2679
= 1592 208
refl 1592
law 2682
subst 2681 1591 2019 2514 2683
subst 2651 2665 2652 2680 2684
subst 2651 2652 2521 2664 2685
refl 1593
law 2687
subst 2650 1592 2521 2686 2688
subst 2520 2522 1802 2648 2689
refl 1789
law 2691
subst 2519 1593 1802 2690 2692
subst 2015 2394 2020 2517 2693
subst 2015 2020 1807 2393 2694
refl 1795
law 2696
subst 2014 1789 1807 2695 2697
subst 1810 1811 1808 2012 2698
subst 1809 1795 1808 2699 2697
s 1807
= 1 1822
+ 1807 0
s 2703
+ 1821 0
s 2705
= 2706 208
add0 1807
law 2708
refl 2704
law 2710
subst 2707 2703 1807 2709 2711
addS 1807 0
law 2713
subst 1823 2704 2701 2712 2714
refl 1811
law 2716
subst 2702 1811 2701 2715 2717
= 1796 208
refl 1794
law 2720
subst 2719 1789 1807 2695 2721
subst 1797 2701 1811 2718 2722
subst 1797 1811 1808 2012 2723
subst 1797 1808 1795 2700 2724
* 17 1592
* 127 1592
= 2727 1
= 1740 1
* 1592 6
* 1592 183
= 2731 1
= 1 1796
subst 2733 1794 1808 2724 2721
* 2521 1899
* 2521 2268
= 2736 1
+ 1899 2026
+ 2268 2032
= 2739 1
+ 51 2027
+ 51 2033
= 2742 231
refl 2741
law 2744
subst 2743 2027 1807 2076 2745
+ 2268 1
= 2747 1857
spec 1972 5 1973
spec 2748 2026 2749
subst 2740 2741 1808 2746 2750
* 51 1899
* 2019 1899
+ 2752 2753
* 51 2268
* 2019 2268
+ 2755 2756
= 2757 1
+ 1899 2753
+ 2268 2756
= 2760 2747
= 2756 1
+ 1899 2085
+ 2268 2091
= 2764 1
spec 2748 2085 2749
subst 2765 2096 2026 2134 2766
* 2018 1899
+ 2752 2768
* 2018 2268
+ 2755 2770
= 2771 1
+ 1899 2768
+ 2268 2770
= 2774 2747
= 2770 1
+ 1899 2144
+ 2268 2150
= 2778 1
spec 2748 2144 2749
subst 2779 2162 2085 2189 2780
* 2017 1899
+ 2752 2782
* 2017 2268
+ 2755 2784
= 2785 1
+ 1899 2782
+ 2268 2784
= 2788 2747
= 2784 1
+ 1899 2203
+ 2268 2209
= 2792 1
spec 2748 2203 2749
subst 2793 2228 2144 2244 2794
* 2016 1899
+ 2752 2796
* 2016 2268
+ 2755 2798
= 2799 1
+ 1899 2796
+ 2268 2798
= 2802 2747
= 2798 1
+ 1899 1899
+ 2268 2268
= 2806 1
spec 2748 1899 2749
subst 2807 2293 2203 2299 2808
+ 2752 2752
+ 2755 2755
= 2811 1
+ 1899 2752
+ 2268 2755
= 2814 2747
= 2755 1
* 51 51
+ 2817 709
+ 2817 2527
= 2819 1
+ 51 709
+ 51 2527
= 2822 231
refl 2821
law 2824
subst 2823 709 5 2568 2825
= 2819 2572
spec 56 51 1666
refl 2818
law 2829
subst 2827 2817 51 2828 2830
subst 2820 2821 1899 2826 2831
* 51 231
+ 2817 55
= 2833 2834
* 51 8
+ 709 55
= 2836 2837
all 2838
spec 74 51 1666
spec 2839 51 2840
spec 2835 5 2841
subst 2816 2818 1899 2832 2842
refl 2813
law 2844
subst 2815 2752 1899 2843 2845
+ 1 2755
= 2811 2847
refl 2810
law 2849
subst 2848 2752 1899 2843 2850
subst 2812 2813 2805 2846 2851
spec 2580 1899 2586
subst 2804 2810 2805 2852 2853
subst 2804 2805 2203 2809 2854
refl 2801
law 2856
subst 2803 2796 2203 2855 2857
+ 1 2798
= 2799 2859
refl 2797
law 2861
subst 2860 2752 1899 2843 2862
subst 2800 2801 2791 2858 2863
spec 2600 1899 2601
subst 2790 2797 2791 2864 2865
subst 2790 2791 2144 2795 2866
refl 2787
law 2868
subst 2789 2782 2144 2867 2869
+ 1 2784
= 2785 2871
refl 2783
law 2873
subst 2872 2752 1899 2843 2874
subst 2786 2787 2777 2870 2875
spec 2615 1899 2616
subst 2776 2783 2777 2876 2877
subst 2776 2777 2085 2781 2878
refl 2773
law 2880
subst 2775 2768 2085 2879 2881
+ 1 2770
= 2771 2883
refl 2769
law 2885
subst 2884 2752 1899 2843 2886
subst 2772 2773 2763 2882 2887
spec 2630 1899 2631
subst 2762 2769 2763 2888 2889
subst 2762 2763 2026 2767 2890
refl 2759
law 2892
subst 2761 2753 2026 2891 2893
+ 1 2756
= 2757 2895
refl 2754
law 2897
subst 2896 2752 1899 2843 2898
subst 2758 2759 2738 2894 2899
spec 2645 1899 2646
subst 2737 2754 2738 2900 2901
subst 2737 2738 1808 2751 2902
* 2521 6
* 2521 183
= 2905 2643
= 183 1
= 1 1904
= 1904 1
+ 5 0
s 2910
+ 17 0
s 2912
= 2913 208
add0 5
law 2915
refl 2911
law 2917
subst 2914 2910 5 2916 2918
addS 5 0
law 2920
subst 2909 2911 6 2919 2921
refl 1902
law 2923
subst 2908 1902 6 2922 2924
subst 2907 1902 1899 1909 2925
refl 2904
law 2927
subst 2906 6 1899 2926 2928
* 1 183
= 2731 2930
refl 2730
law 2932
subst 2931 1592 2521 2686 2933
subst 2732 2904 2735 2929 2934
subst 2732 2735 1808 2903 2935
subst 2732 1808 1794 2734 2936
= 1740 1595
refl 1717
law 2939
subst 2938 17 6 1666 2940
subst 2729 2730 1794 2937 2941
= 1 1740
* 2521 127
= 2944 1
* 51 127
* 2019 127
+ 2946 2947
= 2948 1
+ 127 2947
= 2950 128
= 2947 1
* 2018 127
+ 2946 2953
= 2954 1
+ 127 2953
= 2956 128
= 2953 1
* 2017 127
+ 2946 2959
= 2960 1
+ 127 2959
= 2962 128
= 2959 1
* 2016 127
+ 2946 2965
= 2966 1
+ 127 2965
= 2968 128
= 2965 1
+ 2946 2946
= 2971 1
+ 127 2946
= 2973 128
spec 56 17 1666
refl 2566
law 2976
subst 2974 2527 17 2975 2977
+ 1 2946
= 2971 2979
refl 2563
law 2981
subst 2980 2527 17 2975 2982
subst 2972 2566 1812 2978 2983
spec 2580 17 2586
subst 2970 2563 1812 2984 2985
refl 2559
law 2987
subst 2969 2555 1812 2986 2988
+ 1 2965
= 2966 2990
refl 2556
law 2992
subst 2991 2527 17 2975 2993
subst 2967 2559 1813 2989 2994
spec 2600 17 2601
subst 2964 2556 1813 2995 2996
refl 2550
law 2998
subst 2963 2546 1813 2997 2999
+ 1 2959
= 2960 3001
refl 2547
law 3003
subst 3002 2527 17 2975 3004
subst 2961 2550 1814 3000 3005
spec 2615 17 2616
subst 2958 2547 1814 3006 3007
refl 2541
law 3009
subst 2957 2537 1814 3008 3010
+ 1 2953
= 2954 3012
refl 2538
law 3014
subst 3013 2527 17 2975 3015
subst 2955 2541 1815 3011 3016
spec 2630 17 2631
subst 2952 2538 1815 3017 3018
refl 2532
law 3020
subst 2951 2528 1815 3019 3021
+ 1 2947
= 2948 3023
refl 2529
law 3025
subst 3024 2527 17 2975 3026
subst 2949 2532 1816 3022 3027
spec 2645 17 2646
subst 2945 2529 1816 3028 3029
* 1 127
= 1740 3031
subst 3032 1592 2521 2686 2940
subst 2729 2523 1816 3030 3033
subst 2943 1717 1816 3034 2940
* 17 2521
* 127 2521
= 3037 1
* 17 51
* 17 2019
+ 3039 3040
* 127 51
* 127 2019
+ 3042 3043
= 3044 1
+ 17 3040
+ 127 3043
= 3047 128
= 3043 1
* 17 2018
+ 3039 3050
* 127 2018
+ 3042 3052
= 3053 1
+ 17 3050
+ 127 3052
= 3056 128
= 3052 1
* 17 2017
+ 3039 3059
* 127 2017
+ 3042 3061
= 3062 1
+ 17 3059
+ 127 3061
= 3065 128
= 3061 1
* 17 2016
+ 3039 3068
* 127 2016
+ 3042 3070
= 3071 1
+ 17 3068
+ 127 3070
= 3074 128
= 3070 1
+ 3039 3039
+ 3042 3042
= 3078 1
+ 17 3039
+ 127 3042
= 3081 128
spec 53 17 1666
refl 3080
law 3084
subst 3082 3039 17 3083 3085
+ 1 3042
= 3078 3087
refl 3077
law 3089
subst 3088 3039 17 3083 3090
subst 3079 3080 1812 3086 3091
* 127 231
+ 3042 317
= 3093 3094
* 142 8
+ 282 284
= 3096 3097
all 3098
spec 74 17 1666
spec 3099 51 3100
spec 3095 51 3101
subst 3076 3077 1812 3092 3102
refl 3073
law 3104
subst 3075 3068 1812 3103 3105
+ 1 3070
= 3071 3107
refl 3069
law 3109
subst 3108 3039 17 3083 3110
subst 3072 3073 1813 3106 3111
spec 3095 2016 3101
subst 3067 3069 1813 3112 3113
refl 3064
law 3115
subst 3066 3059 1813 3114 3116
+ 1 3061
= 3062 3118
refl 3060
law 3120
subst 3119 3039 17 3083 3121
subst 3063 3064 1814 3117 3122
spec 3095 2017 3101
subst 3058 3060 1814 3123 3124
refl 3055
law 3126
subst 3057 3050 1814 3125 3127
+ 1 3052
= 3053 3129
refl 3051
law 3131
subst 3130 3039 17 3083 3132
subst 3054 3055 1815 3128 3133
spec 3095 2018 3101
subst 3049 3051 1815 3134 3135
refl 3046
law 3137
subst 3048 3040 1815 3136 3138
+ 1 3043
= 3044 3140
refl 3041
law 3142
subst 3141 3039 17 3083 3143
subst 3045 3046 1816 3139 3144
spec 3095 2019 3101
subst 3038 3041 1816 3145 3146
= 2727 317
refl 2726
law 3149
subst 3148 1592 2521 2686 3150
subst 2728 3036 1816 3147 3151
subst 2728 1816 1717 3035 3152
subst 2728 1717 1794 2942 3153
= 70 142
imp 3155 89
all 3156
imp 3157 89
= 70 282
imp 3159 89
all 3160
imp 3161 89
imp 3158 3162
spec 792 1 1666
spec 791 17 3164
spec 3163 1592 3165
= 1756 1490
imp 3167 89
all 3168
imp 3169 89
+ 1495 353
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
imp 3178 89
imp 1488 3179
imp 3180 89
imp 3181 89
imp 723 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
= 184 1200
imp 3191 89
all 3192
imp 3193 89
imp 3194 762
all 3195
all 3196
s 1001
* 3198 5
s 3199
= 1142 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 127
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 3213 89
imp 3197 3214
imp 3215 89
imp 3216 89
imp 723 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 306
spec 1527 1 1666
spec 1526 127 3227
= 231 554
imp 3229 89
all 3230
imp 3231 89
imp 595 235
imp 3232 3233
imp 123 235
imp 656 3235
all 3236
spec 140 51 1666
spec 3237 554 3238
spec 3234 1 3239
spec 117 51 1666
mp 3232 3240 3241
mp 595 1666 1666
intro 3243
intro 3244
mp 607 1666 3245
intro 3246
dne 3247
mp 595 3242 3248
mp 235 3228 3249
mp 855 3250 1666
spec 3226 17 3251
mp 3190 3252 1666
mp 903 3166 3253
subst 306 2726 1794 3154 3254
subst 306 1794 1795 2725 3255
mp 1776 1793 3256
mp 1397 1771 3257
intro 3258
mp 1767 1769 3259
mp 1711 1666 3260
mp 608 1666 1666
mp 1620 3262 1666
intro 3263
mp 1637 3261 3264
intro 3265
mp 1713 1766 3266
intro 3267
intro 3268
mp 1620 1666 1666
intro 3270
intro 3271
mp 1723 1666 3272
intro 3273
dne 3274
mp 1620 3269 3275
intro 3276
mp 1722 1666 1666
intro 3278
intro 3279
mp 1723 1666 3280
intro 3281
dne 3282
mp 1722 3277 3283
intro 3284
mp 1724 1666 1666
intro 3286
intro 3287
mp 1726 1666 3288
intro 3289
dne 3290
mp 1724 3285 3291
intro 3292
intro 3262
intro 3294
mp 1726 1666 3295
intro 3296
dne 3297
mp 608 3293 3298
intro 3299
mp 1727 3300 1666
mp 1765 1666 3301
intro 3302
gen 3303
mp 1729 1755 3304
intro 3305
dne 3306
mp 1716 1666 3307
intro 3308
gen 3309
mp 211 1707 3310
intro 3311
dne 3312
mp 1701 1666 3313
intro 3314
gen 3315
mp 1289 1692 3316
intro 3317
dne 3318
gen 3319
mp 1644 1691 3320
intro 3321
imp 439 1634
all 3323
all 3324
= 7 6
imp 3326 89
all 3327
imp 3328 89
= 7 183
imp 3330 89
all 3331
imp 3332 89
imp 3333 1634
spec 3324 208 1666
spec 3334 1 3335
spec 107 208 1666
mp 3329 3336 3337
gen 3338
intro 3339
all 3334
imp 3324 3341
all 3342
= 7 0
imp 3344 89
all 3345
imp 3346 89
imp 3347 1634
all 3348
ind 3324
spec 196 1 1666
imp 112 201
imp 727 3352
= 1142 17
imp 3354 89
all 3355
imp 3356 89
imp 123 1696
imp 3357 3358
all 3359
spec 140 208 1666
spec 3360 0 3361
spec 3353 1 3362
mp 3347 3363 1666
spec 112 1 1666
mp 112 3364 3365
mp 195 3351 3366
intro 3367
dne 3368
intro 3369
gen 3370
mp 3349 3350 3371
spec 686 1 1666
+ 1591 1
= 3374 5
imp 3375 89
all 3376
imp 3377 89
= 591 1591
imp 3379 89
all 3380
imp 3381 89
imp 3378 595
imp 3382 3383
= 591 17
imp 3385 89
all 3386
imp 3387 89
imp 123 595
imp 3388 3389
all 3390
spec 140 554 1666
spec 3391 1591 3392
spec 3384 1 3393
+ 554 555
= 3395 1591
spec 3380 555 1666
= 3395 1
= 1 1591
subst 3399 1591 2019 2514 2511
+ 2016 2017
spec 2409 2017 2410
+ 2016 555
= 3403 2407
refl 3403
law 3405
subst 3404 555 2017 2504 3406
+ 1 555
= 3395 3408
refl 3395
law 3410
subst 3409 554 2016 2499 3411
subst 3398 3403 3401 3407 3412
subst 3398 3401 2019 3402 3413
subst 3398 2019 1591 3400 3414
mp 3396 3397 3415
intro 3416
mp 3382 3394 3417
+ 1592 1
= 3419 1592
imp 3420 89
all 3421
imp 3422 89
= 7 1592
imp 3424 89
all 3425
imp 3426 89
= 1604 1743
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 219
imp 3427 3435
all 3436
spec 691 1592 1666
spec 3437 1 3438
spec 3436 1591 3439
+ 1592 0
= 3441 1592
spec 3421 0 1666
= 3441 1
= 1 1592
subst 3445 1592 2521 2686 2683
+ 2521 0
add0 2521
law 3448
+ 1 0
= 3441 3450
refl 3441
law 3452
subst 3451 1592 2521 2686 3453
subst 3444 3447 2521 3449 3454
subst 3444 2521 1592 3446 3455
mp 3442 3443 3456
intro 3457
mp 3423 3440 3458
mp 1620 3459 1666
mp 3378 3418 3460
mp 595 3373 3461
mp 681 1666 1666
intro 3463
intro 3464
mp 684 3462 3465
intro 3466
dne 3467
mp 609 3468 1666
imp 903 1625
imp 3470 89
imp 3471 89
imp 608 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 980 1625
imp 3478 89
imp 3479 89
imp 608 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
= 7 142
imp 3486 89
all 3487
imp 3488 89
imp 3489 1634
spec 3490 1 1666
mp 265 3491 1666
+ 161 1593
= 3493 1596
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
+ 142 1593
= 3501 1596
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3509 1620
imp 3500 3510
spec 1623 5 1666
spec 3511 1 3512
= 1 69
refl 59
law 3515
subst 3514 59 17 1666 3516
subst 1620 17 59 3517 1666
mp 1603 3513 3518
mp 1612 3519 1666
mp 1620 3492 3520
imp 859 1625
imp 3522 89
imp 3523 89
imp 608 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
spec 3527 1 1666
= 70 127
imp 3531 89
all 3532
imp 3533 89
imp 329 306
imp 3534 3535
spec 696 1 1666
spec 695 5 3537
spec 3536 127 3538
mp 599 3539 1666
* 5 17
= 3541 69
= 70 486
imp 3543 89
spec 3544 17 1666
= 1 486
= 317 3031
spec 66 17 1666
spec 3547 5 3548
refl 69
law 3550
subst 3546 69 3541 3549 3551
mp 3542 3545 3552
intro 3553
subst 329 69 127 1666 3554
mp 3158 3540 3555
mp 980 1666 3556
mp 1620 3557 1666
intro 3558
mp 3479 3262 3559
intro 3560
mp 3482 3530 3561
intro 3562
intro 3563
mp 1626 1666 3272
intro 3565
dne 3566
mp 1620 3564 3567
intro 3568
mp 599 1666 1666
intro 3570
intro 3571
mp 1626 1666 3572
intro 3573
dne 3574
mp 599 3569 3575
intro 3576
mp 1627 1666 1666
intro 3578
intro 3579
mp 1629 1666 3580
intro 3581
dne 3582
mp 1627 3577 3583
intro 3584
mp 1629 1666 3295
intro 3586
dne 3587
mp 608 3585 3588
intro 3589
mp 1630 3590 1666
mp 3529 1666 3591
intro 3592
gen 3593
mp 1632 3521 3594
intro 3595
dne 3596
mp 3485 1666 3597
intro 3598
spec 3490 5 1666
mp 456 3600 1666
mp 1611 3601 1666
= 317 142
imp 3603 89
all 3604
imp 3605 89
= 284 5
imp 3607 89
all 3608
imp 3609 89
imp 3610 306
imp 3158 3611
spec 695 17 3537
spec 3612 127 3613
mp 903 3614 1666
= 69 69
= 317 486
imp 3617 89
spec 3618 5 1666
mp 3616 3619 3551
intro 3620
subst 3610 69 127 1666 3621
mp 3606 3615 3622
mp 980 1666 3623
mp 1620 3624 1666
intro 3625
mp 3479 3262 3626
intro 3627
mp 3482 3530 3628
intro 3629
intro 3630
mp 3470 1666 3272
intro 3632
dne 3633
mp 1620 3631 3634
intro 3635
mp 903 1666 1666
intro 3637
intro 3638
mp 3470 1666 3639
intro 3640
dne 3641
mp 903 3636 3642
intro 3643
mp 3471 1666 1666
intro 3645
intro 3646
mp 3473 1666 3647
intro 3648
dne 3649
mp 3471 3644 3650
intro 3651
mp 3473 1666 3295
intro 3653
dne 3654
mp 608 3652 3655
intro 3656
mp 3474 3657 1666
mp 3529 1666 3658
intro 3659
gen 3660
mp 3476 3602 3661
intro 3662
dne 3663
mp 3485 1666 3664
intro 3665
mp 1612 3599 3666
intro 3667
dne 3668
intro 3669
mp 596 1666 1666
intro 3671
intro 3672
mp 670 1666 3673
intro 3674
dne 3675
mp 596 3670 3676
intro 3677
mp 265 1666 1666
intro 3679
intro 3680
mp 670 1666 3681
intro 3682
dne 3683
mp 265 3678 3684
intro 3685
mp 671 1666 1666
intro 3687
intro 3688
mp 673 1666 3689
intro 3690
dne 3691
mp 671 3686 3692
intro 3693
mp 456 1666 1666
intro 3695
intro 3696
mp 673 1666 3697
intro 3698
dne 3699
mp 456 3694 3700
intro 3701
mp 674 3702 1666
mp 3485 1666 3703
intro 3704
gen 3705
mp 676 1666 3706
intro 3707
dne 3708
mp 3477 1666 3709
intro 3710
gen 3711
mp 679 3469 3712
intro 3713
dne 3714
mp 1633 1666 3715
intro 3716
imp 92 1625
imp 3718 89
imp 3719 89
imp 608 3720
imp 3721 89
spec 1631 1 1666
spec 92 1 1666
mp 92 1666 3724
mp 1620 3725 1666
intro 3726
mp 3719 3262 3727
intro 3728
mp 3722 3723 3729
intro 3730
mp 1633 1666 3731
intro 3732
mp 609 3717 3733
intro 3734
dne 3735
intro 3736
intro 3737
imp 136 201
imp 456 3739
spec 3360 5 3361
spec 3740 17 3741
mp 439 3742 1666
= 1142 6
imp 3744 89
all 3745
imp 3746 89
imp 3747 136
spec 589 5 1666
spec 3748 17 3749
mp 1063 3750 1666
mp 866 3743 3751
mp 265 3491 3752
intro 3753
gen 3754
mp 3324 3738 3755
intro 3756
gen 3757
intro 3758
gen 3759
mp 3343 3372 3760
mp 3325 3340 3761
mp 1635 3322 3762
intro 3763
+ 1593 1
= 3765 127
imp 3766 89
imp 3427 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
= 231 1592
imp 3775 89
all 3776
imp 3777 89
= 266 142
imp 3779 89
imp 265 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 235 3788
spec 278 5 1666
spec 3789 1592 3790
+ 51 1591
= 3792 1592
spec 3776 1591 1666
= 3792 1
= 3792 231
refl 3792
law 3797
subst 3796 1591 2019 2514 3798
subst 3795 2521 1592 3446 3799
mp 3793 3794 3800
intro 3801
mp 3778 3791 3802
= 3765 142
imp 3804 89
imp 3427 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
= 266 353
imp 3813 89
imp 265 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 235 3822
spec 278 17 1666
spec 3823 1592 3824
mp 3778 3825 3802
+ 353 1593
= 3827 1596
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
+ 516 1593
= 3835 1596
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
= 17 0
imp 3843 89
= 17 51
imp 3845 89
= 591 127
imp 3847 89
all 3848
imp 3849 89
= 17 554
imp 3851 89
+ 555 1
= 3853 127
imp 3854 89
all 3855
imp 3856 89
= 17 555
imp 3858 89
+ 1538 1
= 3860 127
imp 3861 89
all 3862
imp 3863 89
= 17 1538
imp 3865 89
= 3374 127
imp 3867 89
all 3868
imp 3869 89
= 17 1591
imp 3871 89
= 3419 127
imp 3873 89
all 3874
imp 3875 89
= 1142 127
imp 3877 89
all 3878
imp 3879 89
spec 196 17 1666
= 1142 1592
imp 3882 89
all 3883
imp 3884 89
= 648 1592
imp 3886 89
all 3887
imp 3888 89
= 3419 5
imp 3890 89
all 3891
imp 3892 89
imp 3893 1711
imp 3889 3894
= 1756 17
imp 3896 89
all 3897
imp 3898 89
imp 123 1760
imp 3899 3900
all 3901
spec 140 183 1666
spec 3902 1592 3903
spec 3895 17 3904
mp 3885 3905 1666
mp 3876 3906 1666
mp 3880 3881 3907
intro 3908
dne 3909
intro 3910
= 1591 17
imp 3912 89
imp 2397 89
imp 3914 3893
imp 3378 3915
spec 225 1591 1666
spec 3916 17 3917
mp 3870 3918 1666
subst 3399 1591 17 1666 2511
mp 3871 1666 3920
intro 3921
mp 3913 3919 3922
mp 3876 3911 3923
mp 3842 1666 3924
intro 3925
= 1 554
imp 3927 89
= 3853 5
imp 3929 89
all 3930
imp 3931 89
= 1 555
imp 3933 89
= 3860 5
imp 3935 89
all 3936
imp 3937 89
= 1 1538
imp 3939 89
imp 3399 89
= 184 1592
imp 3942 89
all 3943
imp 3944 89
imp 3893 201
imp 3945 3946
spec 3360 1592 3361
spec 3947 1 3948
mp 3427 3949 1666
mp 3893 3950 1666
mp 195 3351 3951
intro 3952
dne 3953
intro 3954
spec 3916 1 3917
mp 3378 3956 1666
subst 3399 1591 1 1666 2511
mp 3399 1666 3958
intro 3959
mp 3914 3957 3960
mp 3893 3955 3961
mp 3842 1666 3962
intro 3963
+ 1001 1593
= 3965 1596
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
+ 1167 1593
= 3973 1743
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
+ 353 1595
= 1613 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
* 1592 516
+ 3989 17
+ 3990 1593
= 3991 1743
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
spec 1751 127 1752
spec 3998 17 3999
subst 3988 1741 353 1666 4000
subst 3980 17 1591 1666 4001
mp 3972 1666 4002
intro 4003
dne 4004
mp 3842 1666 4005
intro 4006
mp 3941 3964 4007
intro 4008
dne 4009
intro 4010
imp 2447 89
imp 4012 3378
imp 3938 4013
spec 225 1538 1666
spec 4014 1 4015
mp 3938 4016 1666
subst 3939 1538 1 1666 2506
mp 3939 1666 4018
intro 4019
mp 4012 4017 4020
mp 3378 4011 4021
mp 3842 1666 4022
intro 4023
mp 3940 4024 4007
intro 4025
dne 4026
intro 4027
imp 2465 89
imp 4029 3938
imp 3932 4030
spec 225 555 1666
spec 4031 1 4032
mp 3932 4033 1666
subst 3933 555 1 1666 2501
mp 3933 1666 4035
intro 4036
mp 4029 4034 4037
mp 3938 4028 4038
mp 3842 1666 4039
intro 4040
mp 3934 4041 4007
intro 4042
dne 4043
intro 4044
= 554 1
imp 4046 89
imp 4047 3932
imp 595 4048
spec 225 554 1666
spec 4049 1 4050
mp 595 4051 1666
refl 554
law 4053
subst 3927 554 1 1666 4054
mp 3927 1666 4055
intro 4056
mp 4047 4052 4057
mp 3932 4045 4058
mp 3842 1666 4059
intro 4060
mp 3928 4061 4007
intro 4062
dne 4063
intro 4064
= 51 1
imp 4066 89
imp 4067 595
imp 235 4068
spec 225 51 1666
spec 4069 1 4070
mp 235 4071 1666
refl 51
law 4073
subst 600 51 1 1666 4074
mp 600 1666 4075
intro 4076
mp 4067 4072 4077
mp 595 4065 4078
mp 3842 1666 4079
intro 4080
mp 601 4081 4007
intro 4082
dne 4083
intro 4084
= 0 1
imp 4086 89
imp 4087 235
imp 112 4088
spec 225 0 1666
spec 4089 1 4090
mp 112 4091 3365
refl 0
law 4093
subst 206 0 1 1666 4094
mp 206 1666 4095
intro 4096
mp 4087 4092 4097
mp 235 4085 4098
mp 3842 1666 4099
intro 4100
mp 207 4101 4007
intro 4102
dne 4103
mp 3842 1666 4104
intro 4105
mp 3872 3926 4106
intro 4107
dne 4108
intro 4109
= 1538 17
imp 4111 89
spec 4014 17 4015
mp 3864 4113 1666
subst 3939 1538 17 1666 2506
mp 3865 1666 4115
intro 4116
mp 4112 4114 4117
mp 3870 4110 4118
mp 3842 1666 4119
intro 4120
= 3965 1743
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
+ 127 1595
= 1613 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
* 1592 142
+ 4137 17
+ 4138 1593
= 4139 1743
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
spec 1751 5 1752
spec 4146 1 4147
subst 4136 3765 142 1666 4148
subst 4128 1 1591 1666 4149
mp 3842 1666 4150
intro 4151
mp 3941 3964 4152
intro 4153
dne 4154
intro 4155
mp 3378 4156 4021
mp 3842 1666 4157
intro 4158
= 1538 1591
= 3374 1591
imp 4161 89
all 4162
imp 4163 89
imp 3378 4012
spec 204 1538 1666
spec 4165 1591 4166
+ 1591 0
= 4168 1591
spec 4162 0 1666
= 4168 1
= 4168 3450
refl 4168
law 4173
subst 4172 1591 2019 2514 4174
subst 4171 2667 2019 2671 4175
subst 4171 2019 1591 3400 4176
mp 4169 4170 4177
intro 4178
mp 4164 4167 4179
= 3374 1592
imp 4181 89
all 4182
imp 4183 89
+ 1538 1593
= 4185 1596
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
= 4185 1743
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 3427 2447
imp 4184 4200
imp 4199 4201
imp 3427 119
imp 3945 4203
imp 3434 4204
all 4205
spec 461 1592 1666
spec 4206 1538 4207
spec 4202 1591 4208
s 1592
s 4210
s 4211
s 4212
s 4213
s 4214
s 4215
s 4216
s 4217
s 4218
+ 4219 1593
= 4220 1596
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
+ 4219 1595
= 4185 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 4220 1743
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 4199
imp 4235 4243
= 4185 4129
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 3434 4199
imp 4251 4252
all 4253
= 3501 4129
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
= 3501 1743
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 3434 4268
imp 4261 4269
all 4270
all 4271
spec 483 1592 1666
spec 4272 1538 4273
spec 4254 4219 4274
spec 4244 1591 4275
+ 1538 1595
= 4220 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
= 1613 4228
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4242 4291
imp 3434 4136
all 4293
spec 399 1592 1666
spec 4294 4219 4295
spec 4292 1538 4296
= 1613 4277
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
* 1592 554
+ 4305 1538
= 4306 1
+ 51 2521
+ 51 4308
+ 51 4309
+ 51 4310
+ 51 4311
+ 51 4312
+ 51 4313
+ 51 4314
+ 51 4315
+ 51 4316
= 1 4219
= 4219 1
+ 4316 51
= 4320 1
+ 4315 51
+ 51 4322
= 4323 231
= 4322 1
+ 4314 51
+ 51 4326
= 4327 231
= 4326 1
+ 4313 51
+ 51 4330
= 4331 231
= 4330 1
+ 4312 51
+ 51 4334
= 4335 231
= 4334 1
+ 4311 51
+ 51 4338
= 4339 231
= 4338 1
+ 4310 51
+ 51 4342
= 4343 231
= 4342 1
+ 4309 51
+ 51 4346
= 4347 231
= 4346 1
+ 4308 51
+ 51 4350
= 4351 231
= 4350 1
+ 2521 51
+ 51 4354
= 4355 231
= 4354 1
+ 51 2652
= 4358 231
refl 4358
law 4360
subst 4359 2652 2521 2664 4361
+ 2521 1
+ 51 2659
= 4363 4364
spec 1972 2019 1973
spec 4365 51 4366
subst 4357 4358 4308 4362 4367
refl 4355
law 4369
subst 4356 4354 4308 4368 4370
+ 4308 1
+ 51 4363
= 4372 4373
spec 1972 2521 1973
spec 4374 51 4375
subst 4353 4355 4309 4371 4376
refl 4351
law 4378
subst 4352 4350 4309 4377 4379
+ 4309 1
+ 51 4372
= 4381 4382
spec 1972 4308 1973
spec 4383 51 4384
subst 4349 4351 4310 4380 4385
refl 4347
law 4387
subst 4348 4346 4310 4386 4388
+ 4310 1
+ 51 4381
= 4390 4391
spec 1972 4309 1973
spec 4392 51 4393
subst 4345 4347 4311 4389 4394
refl 4343
law 4396
subst 4344 4342 4311 4395 4397
+ 4311 1
+ 51 4390
= 4399 4400
spec 1972 4310 1973
spec 4401 51 4402
subst 4341 4343 4312 4398 4403
refl 4339
law 4405
subst 4340 4338 4312 4404 4406
+ 4312 1
+ 51 4399
= 4408 4409
spec 1972 4311 1973
spec 4410 51 4411
subst 4337 4339 4313 4407 4412
refl 4335
law 4414
subst 4336 4334 4313 4413 4415
+ 4313 1
+ 51 4408
= 4417 4418
spec 1972 4312 1973
spec 4419 51 4420
subst 4333 4335 4314 4416 4421
refl 4331
law 4423
subst 4332 4330 4314 4422 4424
+ 4314 1
+ 51 4417
= 4426 4427
spec 1972 4313 1973
spec 4428 51 4429
subst 4329 4331 4315 4425 4430
refl 4327
law 4432
subst 4328 4326 4315 4431 4433
+ 4315 1
+ 51 4426
= 4435 4436
spec 1972 4314 1973
spec 4437 51 4438
subst 4325 4327 4316 4434 4439
refl 4323
law 4441
subst 4324 4322 4316 4440 4442
+ 4316 1
+ 51 4435
= 4444 4445
spec 1972 4315 1973
spec 4446 51 4447
subst 4321 4323 4317 4443 4448
s 4316
= 1 4320
+ 4316 0
s 4452
= 4453 208
add0 4316
law 4455
refl 4453
law 4457
subst 4454 4452 4316 4456 4458
addS 4316 0
law 4460
subst 4321 4453 4450 4459 4461
refl 4320
law 4463
subst 4451 4320 4450 4462 4464
= 4219 208
= 4218 1
s 4315
= 1 4322
+ 4315 0
s 4470
= 4471 208
add0 4315
law 4473
refl 4471
law 4475
subst 4472 4470 4315 4474 4476
addS 4315 0
law 4478
subst 4325 4471 4468 4477 4479
refl 4322
law 4481
subst 4469 4322 4468 4480 4482
= 4218 208
= 4217 1
s 4314
= 1 4326
+ 4314 0
s 4488
= 4489 208
add0 4314
law 4491
refl 4489
law 4493
subst 4490 4488 4314 4492 4494
addS 4314 0
law 4496
subst 4329 4489 4486 4495 4497
refl 4326
law 4499
subst 4487 4326 4486 4498 4500
= 4217 208
= 4216 1
s 4313
= 1 4330
+ 4313 0
s 4506
= 4507 208
add0 4313
law 4509
refl 4507
law 4511
subst 4508 4506 4313 4510 4512
addS 4313 0
law 4514
subst 4333 4507 4504 4513 4515
refl 4330
law 4517
subst 4505 4330 4504 4516 4518
= 4216 208
= 4215 1
s 4312
= 1 4334
+ 4312 0
s 4524
= 4525 208
add0 4312
law 4527
refl 4525
law 4529
subst 4526 4524 4312 4528 4530
addS 4312 0
law 4532
subst 4337 4525 4522 4531 4533
refl 4334
law 4535
subst 4523 4334 4522 4534 4536
= 4215 208
= 4214 1
s 4311
= 1 4338
+ 4311 0
s 4542
= 4543 208
add0 4311
law 4545
refl 4543
law 4547
subst 4544 4542 4311 4546 4548
addS 4311 0
law 4550
subst 4341 4543 4540 4549 4551
refl 4338
law 4553
subst 4541 4338 4540 4552 4554
= 4214 208
= 4213 1
s 4310
= 1 4342
+ 4310 0
s 4560
= 4561 208
add0 4310
law 4563
refl 4561
law 4565
subst 4562 4560 4310 4564 4566
addS 4310 0
law 4568
subst 4345 4561 4558 4567 4569
refl 4342
law 4571
subst 4559 4342 4558 4570 4572
= 4213 208
= 4212 1
s 4309
= 1 4346
+ 4309 0
s 4578
= 4579 208
add0 4309
law 4581
refl 4579
law 4583
subst 4580 4578 4309 4582 4584
addS 4309 0
law 4586
subst 4349 4579 4576 4585 4587
refl 4346
law 4589
subst 4577 4346 4576 4588 4590
= 4212 208
= 4211 1
s 4308
= 1 4350
+ 4308 0
s 4596
= 4597 208
add0 4308
law 4599
refl 4597
law 4601
subst 4598 4596 4308 4600 4602
addS 4308 0
law 4604
subst 4353 4597 4594 4603 4605
refl 4350
law 4607
subst 4595 4350 4594 4606 4608
= 4211 208
= 4210 1
s 2521
= 1 4354
s 3447
= 4614 208
refl 4614
law 4616
subst 4615 3447 2521 3449 4617
addS 2521 0
law 4619
subst 4357 4614 4612 4618 4620
refl 4354
law 4622
subst 4613 4354 4612 4621 4623
= 4210 208
refl 4210
law 4626
subst 4625 1592 2521 2686 4627
subst 4611 4612 4354 4624 4628
subst 4611 4354 4308 4368 4629
refl 4211
law 4631
subst 4610 4210 4308 4630 4632
subst 4593 4594 4350 4609 4633
subst 4593 4350 4309 4377 4634
refl 4212
law 4636
subst 4592 4211 4309 4635 4637
subst 4575 4576 4346 4591 4638
subst 4575 4346 4310 4386 4639
refl 4213
law 4641
subst 4574 4212 4310 4640 4642
subst 4557 4558 4342 4573 4643
subst 4557 4342 4311 4395 4644
refl 4214
law 4646
subst 4556 4213 4311 4645 4647
subst 4539 4540 4338 4555 4648
subst 4539 4338 4312 4404 4649
refl 4215
law 4651
subst 4538 4214 4312 4650 4652
subst 4521 4522 4334 4537 4653
subst 4521 4334 4313 4413 4654
refl 4216
law 4656
subst 4520 4215 4313 4655 4657
subst 4503 4504 4330 4519 4658
subst 4503 4330 4314 4422 4659
refl 4217
law 4661
subst 4502 4216 4314 4660 4662
subst 4485 4486 4326 4501 4663
subst 4485 4326 4315 4431 4664
refl 4218
law 4666
subst 4484 4217 4315 4665 4667
subst 4467 4468 4322 4483 4668
subst 4467 4322 4316 4440 4669
refl 4219
law 4671
subst 4466 4218 4316 4670 4672
subst 4319 4450 4320 4465 4673
subst 4319 4320 4317 4449 4674
subst 4318 4219 4317 4675 4672
+ 4313 2018
= 4677 1
+ 4312 2018
+ 51 4679
= 4680 231
= 4679 1
+ 4311 2018
+ 51 4683
= 4684 231
= 4683 1
+ 4310 2018
+ 51 4687
= 4688 231
= 4687 1
+ 4309 2018
+ 51 4691
= 4692 231
= 4691 1
+ 4308 2018
+ 51 4695
= 4696 231
= 4695 1
+ 2521 2018
+ 51 4699
= 4700 231
= 4699 1
+ 2019 2018
+ 51 4703
= 4704 231
= 4703 1
+ 2018 2018
+ 51 4707
= 4708 231
= 4707 1
+ 2017 2018
+ 51 4711
= 4712 231
= 4711 1
+ 2016 2018
+ 51 4715
= 4716 231
spec 2409 2018 2410
refl 4716
law 4719
subst 4717 4715 2521 4718 4720
spec 2417 2018 2418
subst 4714 4716 4308 4721 4722
refl 4712
law 4724
subst 4713 4711 4308 4723 4725
spec 2426 2018 2427
subst 4710 4712 4309 4726 4727
refl 4708
law 4729
subst 4709 4707 4309 4728 4730
spec 2661 2018 2662
subst 4706 4708 4310 4731 4732
refl 4704
law 4734
subst 4705 4703 4310 4733 4735
spec 4365 2018 4366
subst 4702 4704 4311 4736 4737
refl 4700
law 4739
subst 4701 4699 4311 4738 4740
spec 4374 2018 4375
subst 4698 4700 4312 4741 4742
refl 4696
law 4744
subst 4697 4695 4312 4743 4745
spec 4383 2018 4384
subst 4694 4696 4313 4746 4747
refl 4692
law 4749
subst 4693 4691 4313 4748 4750
spec 4392 2018 4393
subst 4690 4692 4314 4751 4752
refl 4688
law 4754
subst 4689 4687 4314 4753 4755
spec 4401 2018 4402
subst 4686 4688 4315 4756 4757
refl 4684
law 4759
subst 4685 4683 4315 4758 4760
spec 4410 2018 4411
subst 4682 4684 4316 4761 4762
refl 4680
law 4764
subst 4681 4679 4316 4763 4765
spec 4419 2018 4420
subst 4678 4680 4317 4766 4767
+ 4313 1538
= 4769 4417
refl 4769
law 4771
subst 4770 1538 2018 2509 4772
+ 1 1538
= 4306 4774
= 4305 1
* 2521 2016
= 4777 1
+ 2016 4311
spec 2409 4311 2410
* 51 2016
* 2019 2016
+ 4781 4782
= 4783 1
+ 2016 4782
= 4785 2407
= 4782 1
+ 2016 4309
spec 2409 4309 2410
* 2018 2016
+ 4781 4790
= 4791 1
+ 2016 4790
= 4793 2407
= 4790 1
+ 2016 2521
spec 2409 2521 2410
* 2017 2016
+ 4781 4798
= 4799 1
+ 2016 4798
= 4801 2407
= 4798 1
* 2016 2016
+ 4781 4804
= 4805 1
+ 2016 4804
= 4807 2407
= 4804 1
+ 2016 2016
spec 2409 2016 2410
+ 4781 4781
= 4812 1
+ 2016 4781
= 4814 2407
= 4781 1
+ 2817 2817
= 4817 1
+ 51 2817
= 4819 231
refl 4819
law 4821
subst 4820 2817 51 2828 4822
+ 1 2817
= 4817 4824
refl 4817
law 4826
subst 4825 2817 51 2828 4827
subst 4818 4819 2016 4823 4828
spec 2835 51 2841
subst 4816 4817 2016 4829 4830
refl 4814
law 4832
subst 4815 4781 2016 4831 4833
+ 1 4781
= 4812 4835
refl 4812
law 4837
subst 4836 4781 2016 4831 4838
subst 4813 4814 4810 4834 4839
spec 2580 2016 2586
subst 4809 4812 4810 4840 4841
subst 4809 4810 2018 4811 4842
refl 4807
law 4844
subst 4808 4804 2018 4843 4845
+ 1 4804
= 4805 4847
refl 4805
law 4849
subst 4848 4781 2016 4831 4850
subst 4806 4807 4715 4846 4851
spec 2600 2016 2601
subst 4803 4805 4715 4852 4853
subst 4803 4715 2521 4718 4854
refl 4801
law 4856
subst 4802 4798 2521 4855 4857
+ 1 4798
= 4799 4859
refl 4799
law 4861
subst 4860 4781 2016 4831 4862
subst 4800 4801 4796 4858 4863
spec 2615 2016 2616
subst 4795 4799 4796 4864 4865
subst 4795 4796 4309 4797 4866
refl 4793
law 4868
subst 4794 4790 4309 4867 4869
+ 1 4790
= 4791 4871
refl 4791
law 4873
subst 4872 4781 2016 4831 4874
subst 4792 4793 4788 4870 4875
spec 2630 2016 2631
subst 4787 4791 4788 4876 4877
subst 4787 4788 4311 4789 4878
refl 4785
law 4880
subst 4786 4782 4311 4879 4881
+ 1 4782
= 4783 4883
refl 4783
law 4885
subst 4884 4781 2016 4831 4886
subst 4784 4785 4779 4882 4887
spec 2645 2016 2646
subst 4778 4783 4779 4888 4889
subst 4778 4779 4313 4780 4890
* 2521 554
= 4892 2643
refl 4892
law 4894
subst 4893 554 2016 2499 4895
* 1 554
= 4305 4897
refl 4305
law 4899
subst 4898 1592 2521 2686 4900
subst 4776 4892 4777 4896 4901
subst 4776 4777 4313 4891 4902
refl 4306
law 4904
subst 4775 4305 4313 4903 4905
subst 4307 4769 4677 4773 4906
subst 4307 4677 4317 4768 4907
subst 4307 4317 4219 4676 4908
+ 4305 17
+ 4910 1593
= 4911 1743
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
spec 1751 554 1752
spec 4918 1538 4919
subst 4304 4306 4219 4909 4920
mp 4284 4297 4921
mp 4235 4276 4922
* 1001 516
+ 4924 1593
= 4925 1596
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
+ 4924 1595
= 4220 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
* 1167 1001
+ 4941 1595
= 4220 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
+ 4941 1593
= 4950 1743
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 4242
imp 4949 4958
= 4220 4129
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 3434 4242
imp 4966 4967
all 4968
* 353 142
spec 4272 4219 4273
spec 4969 4970 4971
spec 4959 1591 4972
= 4925 4228
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
= 1613 4942
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4957 4987
spec 4294 4970 4295
spec 4988 4219 4989
* 1538 1538
= 4991 1
* 2018 2018
= 4993 1
+ 2018 4313
= 4995 1
+ 2017 4313
+ 51 4997
= 4998 231
= 4997 1
+ 2016 4313
+ 51 5001
= 5002 231
spec 2409 4313 2410
refl 5002
law 5005
subst 5003 5001 4315 5004 5006
spec 2417 4313 2418
subst 5000 5002 4316 5007 5008
refl 4998
law 5010
subst 4999 4997 4316 5009 5011
spec 2426 4313 2427
subst 4996 4998 4317 5012 5013
* 51 2018
* 2017 2018
+ 5015 5016
= 5017 1
+ 2018 5016
= 5019 2424
= 5016 1
+ 2018 4309
= 5022 1
+ 2017 4309
+ 51 5024
= 5025 231
= 5024 1
+ 51 4788
= 5028 231
refl 5028
law 5030
subst 5029 4788 4311 4789 5031
spec 2417 4309 2418
subst 5027 5028 4312 5032 5033
refl 5025
law 5035
subst 5026 5024 4312 5034 5036
spec 2426 4309 2427
subst 5023 5025 4313 5037 5038
* 2016 2018
+ 5015 5040
= 5041 1
+ 2018 5040
= 5043 2424
= 5040 1
+ 5015 5015
= 5046 1
+ 2018 5015
= 5048 2424
= 5015 1
* 51 2017
+ 2817 5051
= 5052 1
+ 51 5051
= 5054 231
= 5051 1
+ 2817 4781
= 5057 1
+ 51 4781
= 5059 231
refl 5059
law 5061
subst 5060 4781 2016 4831 5062
= 5057 4835
refl 5057
law 5065
subst 5064 2817 51 2828 5066
subst 5058 5059 2017 5063 5067
spec 2835 2016 2841
subst 5056 5057 2017 5068 5069
refl 5054
law 5071
subst 5055 5051 2017 5070 5072
+ 1 5051
= 5052 5074
refl 5052
law 5076
subst 5075 2817 51 2828 5077
subst 5053 5054 2018 5073 5078
spec 2835 2017 2841
subst 5050 5052 2018 5079 5080
refl 5048
law 5082
subst 5049 5015 2018 5081 5083
+ 1 5015
= 5046 5085
refl 5046
law 5087
subst 5086 5015 2018 5081 5088
subst 5047 5048 4707 5084 5089
spec 2580 2018 2586
subst 5045 5046 4707 5090 5091
subst 5045 4707 4309 4728 5092
refl 5043
law 5094
subst 5044 5040 4309 5093 5095
+ 1 5040
= 5041 5097
refl 5041
law 5099
subst 5098 5015 2018 5081 5100
subst 5042 5043 5022 5096 5101
spec 2600 2018 2601
subst 5021 5041 5022 5102 5103
subst 5021 5022 4313 5039 5104
refl 5019
law 5106
subst 5020 5016 4313 5105 5107
+ 1 5016
= 5017 5109
refl 5017
law 5111
subst 5110 5015 2018 5081 5112
subst 5018 5019 4995 5108 5113
spec 2615 2018 2616
subst 4994 5017 4995 5114 5115
subst 4994 4995 4317 5014 5116
* 2018 1538
= 5118 2613
refl 5118
law 5120
subst 5119 1538 2018 2509 5121
* 1 1538
= 4991 5123
refl 4991
law 5125
subst 5124 1538 2018 2509 5126
subst 4992 5118 4993 5122 5127
subst 4992 4993 4317 5117 5128
subst 4992 4317 4219 4676 5129
= 3835 4277
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
= 3965 4277
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
= 3973 4277
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
* 1538 17
+ 5152 1595
= 4950 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 4128 5160
imp 5151 5161
+ 1200 1593
= 5163 4277
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
* 1200 127
+ 5171 1593
= 5172 5153
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 3434 5179
imp 5170 5180
all 5181
v n10
+ 5183 1593
+ 142 1595
= 5184 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
* 5183 127
+ 5193 1593
+ 161 1595
= 5194 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 3434 5202
imp 5192 5203
all 5204
all 5205
= 3827 5185
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
+ 537 1593
= 5214 5195
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 3434 5221
imp 5213 5222
all 5223
all 5224
all 5225
spec 552 1592 1666
spec 5226 353 5227
spec 5206 1538 5228
spec 5182 142 5229
spec 5162 1538 5230
subst 3980 17 1538 1666 4001
mp 5144 5231 5232
subst 4128 1 1538 1666 4149
mp 5137 5233 5234
subst 4957 4991 4219 5130 5235
mp 4980 4990 5236
mp 4940 4973 5237
mp 4932 5238 1666
mp 4227 4923 5239
mp 4192 4209 5240
+ 1591 51
= 5242 1592
spec 4182 51 1666
= 5242 1
= 5242 2013
refl 5242
law 5247
subst 5246 1591 2019 2514 5248
subst 5245 2652 2521 2664 5249
subst 5245 2521 1592 3446 5250
mp 5243 5244 5251
intro 5252
mp 4184 5241 5253
mp 3423 5254 3458
mp 4160 4180 5255
intro 5256
dne 5257
mp 3842 1666 5258
intro 5259
mp 3940 4159 5260
intro 5261
dne 5262
intro 5263
mp 3938 5264 4038
mp 3842 1666 5265
intro 5266
= 0 1591
= 231 1591
imp 5269 89
all 5270
imp 5271 89
imp 235 4087
spec 204 0 1666
spec 5273 1591 5274
+ 51 1538
= 5276 1591
spec 5270 1538 1666
= 5276 1
= 5276 231
refl 5276
law 5281
subst 5280 1538 2018 2509 5282
subst 5279 2019 1591 3400 5283
mp 5277 5278 5284
intro 5285
mp 5272 5275 5286
+ 0 1593
= 5288 1596
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
= 5288 1743
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 3427 4086
imp 3778 5303
imp 5302 5304
spec 4206 0 4207
spec 5305 1591 5306
+ 4215 1593
= 5308 1596
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
+ 4215 1595
= 5288 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
= 5308 1743
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 5302
imp 5323 5331
= 5288 4129
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 3434 5302
imp 5339 5340
all 5341
spec 4272 0 4273
spec 5342 4215 5343
spec 5332 1591 5344
+ 0 1595
= 5308 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
= 1613 5316
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5330 5360
spec 4294 4215 4295
spec 5361 0 5362
= 1613 5346
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
+ 4305 0
= 5371 1
= 1 4215
subst 5373 4215 4313 4655 4652
= 5371 3450
refl 5371
law 5376
subst 5375 4305 4313 4903 5377
subst 5372 4506 4313 4510 5378
subst 5372 4313 4215 5374 5379
spec 4918 0 4919
subst 5370 5371 4215 5380 5381
mp 5353 5363 5382
mp 5323 5345 5383
= 5308 4933
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
= 5308 4942
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 4957 5330
imp 5398 5399
= 5308 4129
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 3434 5330
imp 5407 5408
all 5409
spec 4272 4215 4273
spec 5410 4970 5411
spec 5400 1591 5412
= 4925 5316
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
spec 4988 4215 4989
* 1538 555
= 5422 1
* 2018 2017
= 5424 1
+ 2017 4310
= 5426 1
+ 2016 4310
+ 51 5428
= 5429 231
spec 2409 4310 2410
refl 5429
law 5432
subst 5430 5428 4312 5431 5433
spec 2417 4310 2418
subst 5427 5429 4313 5434 5435
* 2017 2017
+ 5051 5437
= 5438 1
+ 2017 5437
= 5440 2415
= 5437 1
+ 2017 2521
= 5443 1
+ 51 4796
= 5445 231
refl 5445
law 5447
subst 5446 4796 4309 4797 5448
spec 2417 2521 2418
subst 5444 5445 4310 5449 5450
* 2016 2017
+ 5051 5452
= 5453 1
+ 2017 5452
= 5455 2415
= 5452 1
+ 2017 2017
= 5458 1
+ 51 3401
= 5460 231
refl 5460
law 5462
subst 5461 3401 2019 3402 5463
spec 2417 2017 2418
subst 5459 5460 2521 5464 5465
+ 5051 5051
= 5467 1
+ 2017 5051
= 5469 2415
refl 5469
law 5471
subst 5470 5051 2017 5070 5472
= 5467 5074
refl 5467
law 5475
subst 5474 5051 2017 5070 5476
subst 5468 5469 5458 5473 5477
spec 2580 2017 2586
subst 5457 5467 5458 5478 5479
subst 5457 5458 2521 5466 5480
refl 5455
law 5482
subst 5456 5452 2521 5481 5483
+ 1 5452
= 5453 5485
refl 5453
law 5487
subst 5486 5051 2017 5070 5488
subst 5454 5455 5443 5484 5489
spec 2600 2017 2601
subst 5442 5453 5443 5490 5491
subst 5442 5443 4310 5451 5492
refl 5440
law 5494
subst 5441 5437 4310 5493 5495
+ 1 5437
= 5438 5497
refl 5438
law 5499
subst 5498 5051 2017 5070 5500
subst 5439 5440 5426 5496 5501
spec 2615 2017 2616
subst 5425 5438 5426 5502 5503
subst 5425 5426 4313 5436 5504
* 2018 555
= 5506 2613
refl 5506
law 5508
subst 5507 555 2017 2504 5509
* 1 555
= 5422 5511
refl 5422
law 5513
subst 5512 1538 2018 2509 5514
subst 5423 5506 5424 5510 5515
subst 5423 5424 4313 5505 5516
subst 5423 4313 4215 5374 5517
+ 555 1595
= 3835 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
spec 5162 555 5230
mp 5144 5527 5232
subst 4128 1 555 1666 4149
mp 5526 5528 5529
subst 4957 5422 4215 5518 5530
mp 5420 5421 5531
mp 5391 5413 5532
mp 4932 5533 1666
mp 5315 5384 5534
mp 5295 5307 5535
mp 3778 5536 3802
mp 3423 5537 3458
mp 5268 5287 5538
intro 5539
dne 5540
mp 3842 1666 5541
intro 5542
mp 3934 5267 5543
intro 5544
dne 5545
intro 5546
mp 3932 5547 4058
mp 3842 1666 5548
intro 5549
= 554 1591
= 3853 1591
imp 5552 89
all 5553
imp 5554 89
imp 3932 4047
spec 204 554 1666
spec 5556 1591 5557
+ 555 554
= 5559 1591
spec 5553 554 1666
= 5559 1
+ 2017 2016
= 5563 1
+ 51 4810
= 5565 231
refl 5565
law 5567
subst 5566 4810 2018 4811 5568
spec 2417 2016 2418
subst 5564 5565 2019 5569 5570
+ 2017 554
= 5572 2415
refl 5572
law 5574
subst 5573 554 2016 2499 5575
+ 1 554
= 5559 5577
refl 5559
law 5579
subst 5578 555 2017 2504 5580
subst 5562 5572 5563 5576 5581
subst 5562 5563 2019 5571 5582
subst 5562 2019 1591 3400 5583
mp 5560 5561 5584
intro 5585
mp 5555 5558 5586
= 3853 1592
imp 5588 89
all 5589
imp 5590 89
+ 554 1593
= 5592 1596
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
= 5592 1743
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 3427 4046
imp 5591 5607
imp 5606 5608
spec 4206 554 4207
spec 5609 1591 5610
+ 4211 1593
= 5612 1596
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
+ 4211 1595
= 5592 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
= 5612 1743
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 5606
imp 5627 5635
= 5592 4129
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 3434 5606
imp 5643 5644
all 5645
spec 4272 554 4273
spec 5646 4211 5647
spec 5636 1591 5648
+ 554 1595
= 5612 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
= 1613 5620
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5634 5664
spec 4294 4211 4295
spec 5665 554 5666
= 1613 5650
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
* 1592 51
+ 5675 554
= 5676 1
= 1 4211
subst 5678 4211 4309 4635 4632
+ 2521 2016
= 5680 1
+ 2019 2016
+ 51 5682
= 5683 231
= 5682 1
+ 2018 2016
+ 51 5686
= 5687 231
= 5686 1
+ 51 5563
= 5690 231
refl 5690
law 5692
subst 5691 5563 2019 5571 5693
spec 2426 2016 2427
subst 5689 5690 2521 5694 5695
refl 5687
law 5697
subst 5688 5686 2521 5696 5698
spec 2661 2016 2662
subst 5685 5687 4308 5699 5700
refl 5683
law 5702
subst 5684 5682 4308 5701 5703
spec 4365 2016 4366
subst 5681 5683 4309 5704 5705
+ 2521 554
= 5707 4363
refl 5707
law 5709
subst 5708 554 2016 2499 5710
= 5676 5577
= 5675 1
* 2521 51
= 5714 1
* 2019 51
+ 2817 5716
= 5717 1
+ 51 5716
= 5719 231
= 5716 1
* 2018 51
+ 2817 5722
= 5723 1
+ 51 5722
= 5725 231
= 5722 1
* 2017 51
+ 2817 5728
= 5729 1
+ 51 5728
= 5731 231
= 5728 1
* 2016 51
+ 2817 5734
= 5735 1
+ 51 5734
= 5737 231
= 5734 1
spec 2580 51 2586
subst 5739 4817 2016 4829 5740
refl 5737
law 5742
subst 5738 5734 2016 5741 5743
+ 1 5734
= 5735 5745
refl 5735
law 5747
subst 5746 2817 51 2828 5748
subst 5736 5737 2017 5744 5749
spec 2600 51 2601
subst 5733 5735 2017 5750 5751
refl 5731
law 5753
subst 5732 5728 2017 5752 5754
+ 1 5728
= 5729 5756
refl 5729
law 5758
subst 5757 2817 51 2828 5759
subst 5730 5731 2018 5755 5760
spec 2615 51 2616
subst 5727 5729 2018 5761 5762
refl 5725
law 5764
subst 5726 5722 2018 5763 5765
+ 1 5722
= 5723 5767
refl 5723
law 5769
subst 5768 2817 51 2828 5770
subst 5724 5725 2019 5766 5771
spec 2630 51 2631
subst 5721 5723 2019 5772 5773
refl 5719
law 5775
subst 5720 5716 2019 5774 5776
+ 1 5716
= 5717 5778
refl 5717
law 5780
subst 5779 2817 51 2828 5781
subst 5718 5719 2521 5777 5782
spec 2645 51 2646
subst 5715 5717 2521 5783 5784
= 5675 52
refl 5675
law 5787
subst 5786 1592 2521 2686 5788
subst 5713 5714 2521 5785 5789
refl 5676
law 5791
subst 5712 5675 2521 5790 5792
subst 5677 5707 5680 5711 5793
subst 5677 5680 4309 5706 5794
subst 5677 4309 4211 5679 5795
+ 5675 17
+ 5797 1593
= 5798 1743
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
spec 1751 51 1752
spec 5805 554 5806
subst 5674 5676 4211 5796 5807
mp 5657 5667 5808
mp 5627 5649 5809
= 5612 4933
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
= 5612 4942
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 4957 5634
imp 5824 5825
= 5612 4129
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 3434 5634
imp 5833 5834
all 5835
spec 4272 4211 4273
spec 5836 4970 5837
spec 5826 1591 5838
= 4925 5620
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
spec 4988 4211 4989
* 1538 554
= 5848 1
* 2018 554
= 5850 2613
refl 5850
law 5852
subst 5851 554 2016 2499 5853
= 5848 4897
refl 5848
law 5856
subst 5855 1538 2018 2509 5857
subst 5849 5850 4790 5854 5858
subst 5849 4790 4309 4867 5859
subst 5849 4309 4211 5679 5860
= 3835 5650
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
spec 5162 554 5230
mp 5144 5869 5232
subst 4128 1 554 1666 4149
mp 5868 5870 5871
subst 4957 5848 4211 5861 5872
mp 5846 5847 5873
mp 5817 5839 5874
mp 4932 5875 1666
mp 5619 5810 5876
mp 5599 5611 5877
+ 555 555
= 5879 1592
spec 5589 555 1666
= 5879 1
+ 2017 555
= 5883 2415
refl 5883
law 5885
subst 5884 555 2017 2504 5886
= 5879 3408
refl 5879
law 5889
subst 5888 555 2017 2504 5890
subst 5882 5883 5458 5887 5891
subst 5882 5458 2521 5466 5892
subst 5882 2521 1592 3446 5893
mp 5880 5881 5894
intro 5895
mp 5591 5878 5896
mp 3423 5897 3458
mp 5551 5587 5898
intro 5899
dne 5900
mp 3842 1666 5901
intro 5902
mp 3928 5550 5903
intro 5904
dne 5905
intro 5906
mp 595 5907 4078
mp 3842 1666 5908
intro 5909
= 4185 4277
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 4199 4199
imp 5917 5918
spec 4254 1538 4274
spec 5919 1591 5920
imp 4199 4304
spec 4294 1538 4295
spec 5922 1538 5923
* 1592 0
+ 5925 1538
= 5926 1
subst 3939 1538 2018 2509 2506
+ 0 2018
spec 3 2018 1666
+ 0 1538
= 5931 2
refl 5931
law 5933
subst 5932 1538 2018 2509 5934
= 5926 4774
= 5925 1
* 2521 0
mul0 2521
law 5939
* 1 0
= 5925 5941
refl 5925
law 5943
subst 5942 1592 2521 2686 5944
subst 5937 5938 0 5940 5945
refl 5926
law 5947
subst 5936 5925 0 5946 5948
subst 5927 5931 5929 5935 5949
subst 5927 5929 2018 5930 5950
subst 5927 2018 1538 5928 5951
+ 5925 17
+ 5953 1593
= 5954 1743
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
spec 1751 0 1752
spec 5961 1538 5962
subst 4304 5926 1538 5952 5963
mp 5917 5924 5964
mp 5917 5921 5965
= 4185 4933
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
= 4185 4942
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 4957 4199
imp 5980 5981
spec 4254 4970 4274
spec 5982 1591 5983
= 4925 4277
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
spec 4988 1538 4989
* 1538 51
= 5993 1
= 5993 52
refl 5993
law 5996
subst 5995 1538 2018 2509 5997
subst 5994 5722 2018 5763 5998
subst 5994 2018 1538 5928 5999
+ 51 1595
= 3835 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
spec 5162 51 5230
mp 5144 6009 5232
subst 4128 1 51 1666 4149
mp 6008 6010 6011
subst 4957 5993 1538 6000 6012
mp 5991 5992 6013
mp 5973 5984 6014
mp 4932 6015 1666
mp 4192 5966 6016
mp 4192 4209 6017
mp 4184 6018 5253
mp 3423 6019 3458
mp 4160 4180 6020
intro 6021
dne 6022
mp 3842 1666 6023
intro 6024
mp 601 5910 6025
intro 6026
dne 6027
intro 6028
mp 235 6029 4098
mp 3842 1666 6030
intro 6031
= 5288 5346
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 5302 5302
imp 6039 6040
spec 5342 0 5343
spec 6041 1591 6042
imp 5302 5370
spec 4294 0 4295
spec 6044 0 6045
+ 5925 0
= 6047 1
+ 0 0
add0 0
law 6050
= 6047 3450
refl 6047
law 6053
subst 6052 5925 0 5946 6054
subst 6048 6049 0 6051 6055
spec 5961 0 5962
subst 5370 6047 0 6056 6057
mp 6039 6046 6058
mp 6039 6043 6059
= 5288 4933
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
= 5288 4942
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 4957 5302
imp 6074 6075
spec 5342 4970 5343
spec 6076 1591 6077
= 4925 5346
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
spec 4988 0 4989
* 1538 0
= 6087 1
* 2018 0
mul0 2018
law 6090
= 6087 5941
refl 6087
law 6093
subst 6092 1538 2018 2509 6094
subst 6088 6089 0 6091 6095
= 3835 5346
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
spec 5162 0 5230
mp 5144 6104 5232
subst 4128 1 0 1666 4149
mp 6103 6105 6106
subst 4957 6087 0 6096 6107
mp 6085 6086 6108
mp 6067 6078 6109
mp 4932 6110 1666
mp 5295 6060 6111
mp 5295 5307 6112
mp 3778 6113 3802
mp 3423 6114 3458
mp 5268 5287 6115
intro 6116
dne 6117
mp 3842 1666 6118
intro 6119
mp 207 6032 6120
intro 6121
dne 6122
mp 3842 1666 6123
intro 6124
mp 3866 4121 6125
intro 6126
dne 6127
intro 6128
= 555 17
imp 6130 89
spec 4031 17 4032
mp 3857 6132 1666
subst 3933 555 17 1666 2501
mp 3858 1666 6134
intro 6135
mp 6131 6133 6136
mp 3864 6129 6137
mp 3842 1666 6138
intro 6139
* 555 1538
= 6141 1
* 2017 1538
= 6143 2598
refl 6143
law 6145
subst 6144 1538 2018 2509 6146
= 6141 5123
refl 6141
law 6149
subst 6148 555 2017 2504 6150
subst 6142 6143 5016 6147 6151
subst 6142 5016 4313 5105 6152
subst 6142 4313 4215 5374 6153
= 3965 5519
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
= 3973 5519
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
* 555 17
+ 6169 1595
= 4950 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 4128 6177
imp 6168 6178
= 5163 5519
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
= 5172 6170
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 3434 6193
imp 6186 6194
all 6195
spec 5206 555 5228
spec 6196 142 6197
spec 6179 1538 6198
subst 3980 17 555 1666 4001
mp 6161 6199 6200
mp 5137 6201 5234
subst 4957 6141 4215 6154 6202
mp 5420 5421 6203
mp 5391 5413 6204
mp 4932 6205 1666
mp 5315 5384 6206
mp 5295 5307 6207
mp 3778 6208 3802
mp 3423 6209 3458
mp 5268 5287 6210
intro 6211
dne 6212
mp 3842 1666 6213
intro 6214
mp 3940 4159 6215
intro 6216
dne 6217
intro 6218
mp 3938 6219 4038
mp 3842 1666 6220
intro 6221
= 555 1591
= 3860 1591
imp 6224 89
all 6225
imp 6226 89
imp 3938 4029
spec 204 555 1666
spec 6228 1591 6229
+ 1538 51
= 6231 1591
spec 6225 51 1666
= 6231 1
= 6231 2013
refl 6231
law 6236
subst 6235 1538 2018 2509 6237
subst 6234 2398 2019 2429 6238
subst 6234 2019 1591 3400 6239
mp 6232 6233 6240
intro 6241
mp 6227 6230 6242
= 3860 1592
imp 6244 89
all 6245
imp 6246 89
+ 555 1593
= 6248 1596
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
= 6248 1743
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 3427 2465
imp 6247 6263
imp 6262 6264
spec 4206 555 4207
spec 6265 1591 6266
+ 4212 1593
= 6268 1596
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
+ 4212 1595
= 6248 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
= 6268 1743
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 6262
imp 6283 6291
= 6248 4129
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 3434 6262
imp 6299 6300
all 6301
spec 4272 555 4273
spec 6302 4212 6303
spec 6292 1591 6304
= 6268 5519
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
= 1613 6276
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6290 6319
spec 4294 4212 4295
spec 6320 555 6321
= 1613 5519
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
+ 5675 555
= 6330 1
= 1 4212
subst 6332 4212 4310 4640 4637
+ 2521 2017
= 6334 1
+ 2019 2017
+ 51 6336
= 6337 231
= 6336 1
+ 2018 2017
+ 51 6340
= 6341 231
= 6340 1
+ 51 5458
= 6344 231
refl 6344
law 6346
subst 6345 5458 2521 5466 6347
spec 2426 2017 2427
subst 6343 6344 4308 6348 6349
refl 6341
law 6351
subst 6342 6340 4308 6350 6352
spec 2661 2017 2662
subst 6339 6341 4309 6353 6354
refl 6337
law 6356
subst 6338 6336 4309 6355 6357
spec 4365 2017 4366
subst 6335 6337 4310 6358 6359
+ 2521 555
= 6361 4363
refl 6361
law 6363
subst 6362 555 2017 2504 6364
= 6330 3408
refl 6330
law 6367
subst 6366 5675 2521 5790 6368
subst 6331 6361 6334 6365 6369
subst 6331 6334 4310 6360 6370
subst 6331 4310 4212 6333 6371
spec 5805 555 5806
subst 6329 6330 4212 6372 6373
mp 6312 6322 6374
mp 6283 6305 6375
= 6268 4933
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
= 6268 4942
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 4957 6290
imp 6390 6391
= 6268 4129
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 3434 6290
imp 6399 6400
all 6401
spec 4272 4212 4273
spec 6402 4970 6403
spec 6392 1591 6404
= 4925 6276
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
spec 4988 4212 4989
* 555 555
= 6414 1
* 2017 555
= 6416 2598
refl 6416
law 6418
subst 6417 555 2017 2504 6419
= 6414 5511
refl 6414
law 6422
subst 6421 555 2017 2504 6423
subst 6415 6416 5437 6420 6424
subst 6415 5437 4310 5493 6425
subst 6415 4310 4212 6333 6426
spec 6179 555 6198
mp 6161 6428 6200
mp 5526 6429 5529
subst 4957 6414 4212 6427 6430
mp 6412 6413 6431
mp 6383 6405 6432
mp 4932 6433 1666
mp 6275 6376 6434
mp 6255 6267 6435
+ 1538 554
= 6437 1592
spec 6245 554 1666
= 6437 1
+ 2018 554
= 6441 2424
refl 6441
law 6443
subst 6442 554 2016 2499 6444
= 6437 5577
refl 6437
law 6447
subst 6446 1538 2018 2509 6448
subst 6440 6441 5686 6445 6449
subst 6440 5686 2521 5696 6450
subst 6440 2521 1592 3446 6451
mp 6438 6439 6452
intro 6453
mp 6247 6436 6454
mp 3423 6455 3458
mp 6223 6243 6456
intro 6457
dne 6458
mp 3842 1666 6459
intro 6460
mp 3934 6222 6461
intro 6462
dne 6463
intro 6464
mp 3932 6465 4058
mp 3842 1666 6466
intro 6467
+ 1592 1593
= 6469 1596
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
+ 1592 1595
= 5288 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
= 6469 1743
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 5302
imp 6484 6492
spec 5342 1592 5343
spec 6493 1591 6494
= 6469 5346
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
= 1613 6477
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6491 6509
spec 4294 1592 4295
spec 6510 0 6511
+ 5675 0
= 6513 1
= 6513 3450
refl 6513
law 6516
subst 6515 5675 2521 5790 6517
subst 6514 3447 2521 3449 6518
subst 6514 2521 1592 3446 6519
spec 5805 0 5806
subst 5370 6513 1592 6520 6521
mp 6502 6512 6522
mp 6484 6495 6523
= 6469 4933
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
= 6469 4942
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 4957 6491
imp 6538 6539
= 6469 4129
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 3434 6491
imp 6547 6548
all 6549
spec 4272 1592 4273
spec 6550 4970 6551
spec 6540 1591 6552
= 4925 6477
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
spec 4988 1592 4989
* 555 554
= 6562 1
* 2017 554
= 6564 2598
refl 6564
law 6566
subst 6565 554 2016 2499 6567
= 6562 4897
refl 6562
law 6570
subst 6569 555 2017 2504 6571
subst 6563 6564 4798 6568 6572
subst 6563 4798 2521 4855 6573
subst 6563 2521 1592 3446 6574
spec 6179 554 6198
mp 6161 6576 6200
mp 5868 6577 5871
subst 4957 6562 1592 6575 6578
mp 6560 6561 6579
mp 6531 6553 6580
mp 4932 6581 1666
mp 6476 6524 6582
mp 5295 5307 6583
mp 3778 6584 3802
mp 3423 6585 3458
mp 5268 5287 6586
intro 6587
dne 6588
mp 3842 1666 6589
intro 6590
mp 3928 6468 6591
intro 6592
dne 6593
intro 6594
mp 595 6595 4078
mp 3842 1666 6596
intro 6597
= 6248 5519
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6262 6262
imp 6605 6606
spec 6302 555 6303
spec 6607 1591 6608
imp 6262 6329
spec 4294 555 4295
spec 6610 555 6611
+ 5925 555
= 6613 1
subst 3933 555 2017 2504 2501
+ 0 2017
spec 3 2017 1666
+ 0 555
= 6618 2
refl 6618
law 6620
subst 6619 555 2017 2504 6621
= 6613 3408
refl 6613
law 6624
subst 6623 5925 0 5946 6625
subst 6614 6618 6616 6622 6626
subst 6614 6616 2017 6617 6627
subst 6614 2017 555 6615 6628
spec 5961 555 5962
subst 6329 6613 555 6629 6630
mp 6605 6612 6631
mp 6605 6609 6632
= 6248 4933
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
= 6248 4942
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 4957 6262
imp 6647 6648
spec 6302 4970 6303
spec 6649 1591 6650
= 4925 5519
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
spec 4988 555 4989
* 555 51
= 6660 1
= 6660 52
refl 6660
law 6663
subst 6662 555 2017 2504 6664
subst 6661 5728 2017 5752 6665
subst 6661 2017 555 6615 6666
spec 6179 51 6198
mp 6161 6668 6200
mp 6008 6669 6011
subst 4957 6660 555 6667 6670
mp 6658 6659 6671
mp 6640 6651 6672
mp 4932 6673 1666
mp 6255 6633 6674
mp 6255 6267 6675
mp 6247 6676 6454
mp 3423 6677 3458
mp 6223 6243 6678
intro 6679
dne 6680
mp 3842 1666 6681
intro 6682
mp 601 6598 6683
intro 6684
dne 6685
intro 6686
mp 235 6687 4098
mp 3842 1666 6688
intro 6689
* 555 0
= 6691 1
* 2017 0
mul0 2017
law 6694
= 6691 5941
refl 6691
law 6697
subst 6696 555 2017 2504 6698
subst 6692 6693 0 6695 6699
spec 6179 0 6198
mp 6161 6701 6200
mp 6103 6702 6106
subst 4957 6691 0 6700 6703
mp 6085 6086 6704
mp 6067 6078 6705
mp 4932 6706 1666
mp 5295 6060 6707
mp 5295 5307 6708
mp 3778 6709 3802
mp 3423 6710 3458
mp 5268 5287 6711
intro 6712
dne 6713
mp 3842 1666 6714
intro 6715
mp 207 6690 6716
intro 6717
dne 6718
mp 3842 1666 6719
intro 6720
mp 3859 6140 6721
intro 6722
dne 6723
intro 6724
= 554 17
imp 6726 89
spec 4049 17 4050
mp 3850 6728 1666
subst 3927 554 17 1666 4054
mp 3851 1666 6730
intro 6731
mp 6727 6729 6732
mp 3857 6725 6733
mp 3842 1666 6734
intro 6735
* 554 1538
= 6737 1
* 2016 1538
= 6739 2578
refl 6739
law 6741
subst 6740 1538 2018 2509 6742
= 6737 5123
refl 6737
law 6745
subst 6744 554 2016 2499 6746
subst 6738 6739 5040 6743 6747
subst 6738 5040 4309 5093 6748
subst 6738 4309 4211 5679 6749
= 3965 5650
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
= 3973 5650
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
* 554 17
+ 6765 1595
= 4950 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 4128 6773
imp 6764 6774
= 5163 5650
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
= 5172 6766
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 3434 6789
imp 6782 6790
all 6791
spec 5206 554 5228
spec 6792 142 6793
spec 6775 1538 6794
subst 3980 17 554 1666 4001
mp 6757 6795 6796
mp 5137 6797 5234
subst 4957 6737 4211 6750 6798
mp 5846 5847 6799
mp 5817 5839 6800
mp 4932 6801 1666
mp 5619 5810 6802
mp 5599 5611 6803
mp 5591 6804 5896
mp 3423 6805 3458
mp 5551 5587 6806
intro 6807
dne 6808
mp 3842 1666 6809
intro 6810
mp 3940 4159 6811
intro 6812
dne 6813
intro 6814
mp 3938 6815 4038
mp 3842 1666 6816
intro 6817
* 554 555
= 6819 1
* 2016 555
= 6821 2578
refl 6821
law 6823
subst 6822 555 2017 2504 6824
= 6819 5511
refl 6819
law 6827
subst 6826 554 2016 2499 6828
subst 6820 6821 5452 6825 6829
subst 6820 5452 2521 5481 6830
subst 6820 2521 1592 3446 6831
spec 6775 555 6794
mp 6757 6833 6796
mp 5526 6834 5529
subst 4957 6819 1592 6832 6835
mp 6560 6561 6836
mp 6531 6553 6837
mp 4932 6838 1666
mp 6476 6524 6839
mp 5295 5307 6840
mp 3778 6841 3802
mp 3423 6842 3458
mp 5268 5287 6843
intro 6844
dne 6845
mp 3842 1666 6846
intro 6847
mp 3934 6818 6848
intro 6849
dne 6850
intro 6851
mp 3932 6852 4058
mp 3842 1666 6853
intro 6854
* 554 554
= 6856 1
* 2016 554
= 6858 2578
refl 6858
law 6860
subst 6859 554 2016 2499 6861
= 6856 4897
refl 6856
law 6864
subst 6863 554 2016 2499 6865
subst 6857 6858 4804 6862 6866
subst 6857 4804 2018 4843 6867
subst 6857 2018 1538 5928 6868
spec 6775 554 6794
mp 6757 6870 6796
mp 5868 6871 5871
subst 4957 6856 1538 6869 6872
mp 5991 5992 6873
mp 5973 5984 6874
mp 4932 6875 1666
mp 4192 5966 6876
mp 4192 4209 6877
mp 4184 6878 5253
mp 3423 6879 3458
mp 4160 4180 6880
intro 6881
dne 6882
mp 3842 1666 6883
intro 6884
mp 3928 6855 6885
intro 6886
dne 6887
intro 6888
mp 595 6889 4078
mp 3842 1666 6890
intro 6891
= 5592 5650
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 5606 5606
imp 6899 6900
spec 5646 554 5647
spec 6901 1591 6902
imp 5606 5674
spec 4294 554 4295
spec 6904 554 6905
+ 5925 554
= 6907 1
subst 3927 554 2016 2499 4054
+ 0 2016
spec 3 2016 1666
+ 0 554
= 6912 2
refl 6912
law 6914
subst 6913 554 2016 2499 6915
= 6907 5577
refl 6907
law 6918
subst 6917 5925 0 5946 6919
subst 6908 6912 6910 6916 6920
subst 6908 6910 2016 6911 6921
subst 6908 2016 554 6909 6922
spec 5961 554 5962
subst 5674 6907 554 6923 6924
mp 6899 6906 6925
mp 6899 6903 6926
= 5592 4933
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
= 5592 4942
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 4957 5606
imp 6941 6942
spec 5646 4970 5647
spec 6943 1591 6944
= 4925 5650
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
spec 4988 554 4989
* 554 51
= 6954 1
= 6954 52
refl 6954
law 6957
subst 6956 554 2016 2499 6958
subst 6955 5734 2016 5741 6959
subst 6955 2016 554 6909 6960
spec 6775 51 6794
mp 6757 6962 6796
mp 6008 6963 6011
subst 4957 6954 554 6961 6964
mp 6952 6953 6965
mp 6934 6945 6966
mp 4932 6967 1666
mp 5599 6927 6968
mp 5599 5611 6969
mp 5591 6970 5896
mp 3423 6971 3458
mp 5551 5587 6972
intro 6973
dne 6974
mp 3842 1666 6975
intro 6976
mp 601 6892 6977
intro 6978
dne 6979
intro 6980
mp 235 6981 4098
mp 3842 1666 6982
intro 6983
* 554 0
= 6985 1
* 2016 0
mul0 2016
law 6988
= 6985 5941
refl 6985
law 6991
subst 6990 554 2016 2499 6992
subst 6986 6987 0 6989 6993
spec 6775 0 6794
mp 6757 6995 6796
mp 6103 6996 6106
subst 4957 6985 0 6994 6997
mp 6085 6086 6998
mp 6067 6078 6999
mp 4932 7000 1666
mp 5295 6060 7001
mp 5295 5307 7002
mp 3778 7003 3802
mp 3423 7004 3458
mp 5268 5287 7005
intro 7006
dne 7007
mp 3842 1666 7008
intro 7009
mp 207 6984 7010
intro 7011
dne 7012
mp 3842 1666 7013
intro 7014
mp 3852 6736 7015
intro 7016
dne 7017
intro 7018
= 51 17
imp 7020 89
spec 4069 17 4070
mp 976 7022 1666
subst 600 51 17 1666 4074
mp 3845 1666 7024
intro 7025
mp 7021 7023 7026
mp 3850 7019 7027
mp 3842 1666 7028
intro 7029
* 51 1538
= 7031 1
= 7031 55
refl 7031
law 7034
subst 7033 1538 2018 2509 7035
subst 7032 5015 2018 5081 7036
subst 7032 2018 1538 5928 7037
= 3965 6001
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
= 3973 6001
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
+ 2527 1595
= 4950 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 4128 7060
imp 7052 7061
= 5163 6001
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
= 5172 7053
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 3434 7076
imp 7069 7077
all 7078
spec 5206 51 5228
spec 7079 142 7080
spec 7062 1538 7081
subst 3980 17 51 1666 4001
mp 7045 7082 7083
mp 5137 7084 5234
subst 4957 7031 1538 7038 7085
mp 5991 5992 7086
mp 5973 5984 7087
mp 4932 7088 1666
mp 4192 5966 7089
mp 4192 4209 7090
mp 4184 7091 5253
mp 3423 7092 3458
mp 4160 4180 7093
intro 7094
dne 7095
mp 3842 1666 7096
intro 7097
mp 3940 4159 7098
intro 7099
dne 7100
intro 7101
mp 3938 7102 4038
mp 3842 1666 7103
intro 7104
* 51 555
= 7106 1
= 7106 55
refl 7106
law 7109
subst 7108 555 2017 2504 7110
subst 7107 5051 2017 5070 7111
subst 7107 2017 555 6615 7112
spec 7062 555 7081
mp 7045 7114 7083
mp 5526 7115 5529
subst 4957 7106 555 7113 7116
mp 6658 6659 7117
mp 6640 6651 7118
mp 4932 7119 1666
mp 6255 6633 7120
mp 6255 6267 7121
mp 6247 7122 6454
mp 3423 7123 3458
mp 6223 6243 7124
intro 7125
dne 7126
mp 3842 1666 7127
intro 7128
mp 3934 7105 7129
intro 7130
dne 7131
intro 7132
mp 3932 7133 4058
mp 3842 1666 7134
intro 7135
* 51 554
= 7137 1
= 7137 55
refl 7137
law 7140
subst 7139 554 2016 2499 7141
subst 7138 4781 2016 4831 7142
subst 7138 2016 554 6909 7143
spec 7062 554 7081
mp 7045 7145 7083
mp 5868 7146 5871
subst 4957 7137 554 7144 7147
mp 6952 6953 7148
mp 6934 6945 7149
mp 4932 7150 1666
mp 5599 6927 7151
mp 5599 5611 7152
mp 5591 7153 5896
mp 3423 7154 3458
mp 5551 5587 7155
intro 7156
dne 7157
mp 3842 1666 7158
intro 7159
mp 3928 7136 7160
intro 7161
dne 7162
intro 7163
mp 595 7164 4078
mp 3842 1666 7165
intro 7166
= 51 1591
imp 595 4067
spec 204 51 1666
spec 7169 1591 7170
mp 3382 7171 3417
= 591 1592
imp 7173 89
all 7174
imp 7175 89
+ 51 1593
= 7177 1596
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
= 7177 1743
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 3427 4066
imp 7176 7192
imp 7191 7193
spec 4206 51 4207
spec 7194 1591 7195
= 7177 6001
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7191 7191
imp 7203 7204
= 7177 4129
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 3434 7191
imp 7212 7213
all 7214
spec 4272 51 4273
spec 7215 51 7216
spec 7205 1591 7217
= 1613 6001
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7191 7225
spec 4294 51 4295
spec 7226 51 7227
+ 5925 51
= 7229 1
+ 0 51
spec 3 51 1666
= 7229 2013
refl 7229
law 7234
subst 7233 5925 0 5946 7235
subst 7230 7231 51 7232 7236
spec 5961 51 5962
subst 7225 7229 51 7237 7238
mp 7203 7228 7239
mp 7203 7218 7240
= 7177 4933
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
= 7177 4942
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 4957 7191
imp 7255 7256
spec 7215 4970 7216
spec 7257 1591 7258
= 4925 6001
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
spec 4988 51 4989
spec 7062 51 7081
mp 7045 7268 7083
mp 6008 7269 6011
subst 4957 2817 51 2828 7270
mp 7266 7267 7271
mp 7248 7259 7272
mp 4932 7273 1666
mp 7184 7241 7274
mp 7184 7196 7275
+ 554 1538
= 7277 1592
spec 7174 1538 1666
= 7277 1
+ 2016 1538
= 7281 2407
refl 7281
law 7283
subst 7282 1538 2018 2509 7284
= 7277 4774
refl 7277
law 7287
subst 7286 554 2016 2499 7288
subst 7280 7281 4715 7285 7289
subst 7280 4715 2521 4718 7290
subst 7280 2521 1592 3446 7291
mp 7278 7279 7292
intro 7293
mp 7176 7276 7294
mp 3423 7295 3458
mp 7168 7172 7296
intro 7297
dne 7298
mp 3842 1666 7299
intro 7300
mp 601 7167 7301
intro 7302
dne 7303
intro 7304
mp 235 7305 4098
mp 3842 1666 7306
intro 7307
* 51 0
mul0 51
law 7310
spec 7062 0 7081
mp 7045 7312 7083
mp 6103 7313 6106
subst 4957 7309 0 7311 7314
mp 6085 6086 7315
mp 6067 6078 7316
mp 4932 7317 1666
mp 5295 6060 7318
mp 5295 5307 7319
mp 3778 7320 3802
mp 3423 7321 3458
mp 5268 5287 7322
intro 7323
dne 7324
mp 3842 1666 7325
intro 7326
mp 207 7308 7327
intro 7328
dne 7329
mp 3842 1666 7330
intro 7331
mp 3846 7030 7332
intro 7333
dne 7334
intro 7335
= 0 17
imp 7337 89
= 2 127
imp 7339 89
all 7340
imp 7341 89
spec 4089 17 4090
spec 112 17 1666
mp 7342 7343 7344
subst 206 0 17 1666 4094
mp 3843 1666 7346
intro 7347
mp 7338 7345 7348
mp 976 7336 7349
mp 3842 1666 7350
intro 7351
* 0 1538
= 7353 1
* 0 2018
spec 49 2018 1666
= 7353 48
refl 7353
law 7358
subst 7357 1538 2018 2509 7359
subst 7354 7355 0 7356 7360
= 3965 5346
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
= 3973 5346
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
* 0 17
+ 7376 1595
= 4950 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 4128 7384
imp 7375 7385
= 5163 5346
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
= 5172 7377
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 3434 7400
imp 7393 7401
all 7402
spec 5206 0 5228
spec 7403 142 7404
spec 7386 1538 7405
subst 3980 17 0 1666 4001
mp 7368 7406 7407
mp 5137 7408 5234
subst 4957 7353 0 7361 7409
mp 6085 6086 7410
mp 6067 6078 7411
mp 4932 7412 1666
mp 5295 6060 7413
mp 5295 5307 7414
mp 3778 7415 3802
mp 3423 7416 3458
mp 5268 5287 7417
intro 7418
dne 7419
mp 3842 1666 7420
intro 7421
mp 3940 4159 7422
intro 7423
dne 7424
intro 7425
mp 3938 7426 4038
mp 3842 1666 7427
intro 7428
* 0 555
= 7430 1
* 0 2017
spec 49 2017 1666
= 7430 48
refl 7430
law 7435
subst 7434 555 2017 2504 7436
subst 7431 7432 0 7433 7437
spec 7386 555 7405
mp 7368 7439 7407
mp 5526 7440 5529
subst 4957 7430 0 7438 7441
mp 6085 6086 7442
mp 6067 6078 7443
mp 4932 7444 1666
mp 5295 6060 7445
mp 5295 5307 7446
mp 3778 7447 3802
mp 3423 7448 3458
mp 5268 5287 7449
intro 7450
dne 7451
mp 3842 1666 7452
intro 7453
mp 3934 7429 7454
intro 7455
dne 7456
intro 7457
mp 3932 7458 4058
mp 3842 1666 7459
intro 7460
* 0 554
= 7462 1
* 0 2016
spec 49 2016 1666
= 7462 48
refl 7462
law 7467
subst 7466 554 2016 2499 7468
subst 7463 7464 0 7465 7469
spec 7386 554 7405
mp 7368 7471 7407
mp 5868 7472 5871
subst 4957 7462 0 7470 7473
mp 6085 6086 7474
mp 6067 6078 7475
mp 4932 7476 1666
mp 5295 6060 7477
mp 5295 5307 7478
mp 3778 7479 3802
mp 3423 7480 3458
mp 5268 5287 7481
intro 7482
dne 7483
mp 3842 1666 7484
intro 7485
mp 3928 7461 7486
intro 7487
dne 7488
intro 7489
mp 595 7490 4078
mp 3842 1666 7491
intro 7492
* 0 51
spec 49 51 1666
spec 7386 51 7405
mp 7368 7496 7407
mp 6008 7497 6011
subst 4957 7494 0 7495 7498
mp 6085 6086 7499
mp 6067 6078 7500
mp 4932 7501 1666
mp 5295 6060 7502
mp 5295 5307 7503
mp 3778 7504 3802
mp 3423 7505 3458
mp 5268 5287 7506
intro 7507
dne 7508
mp 3842 1666 7509
intro 7510
mp 601 7493 7511
intro 7512
dne 7513
intro 7514
mp 235 7515 4098
mp 3842 1666 7516
intro 7517
* 0 0
mul0 0
law 7520
spec 7386 0 7405
mp 7368 7522 7407
mp 6103 7523 6106
subst 4957 7519 0 7521 7524
mp 6085 6086 7525
mp 6067 6078 7526
mp 4932 7527 1666
mp 5295 6060 7528
mp 5295 5307 7529
mp 3778 7530 3802
mp 3423 7531 3458
mp 5268 5287 7532
intro 7533
dne 7534
mp 3842 1666 7535
intro 7536
mp 207 7518 7537
intro 7538
dne 7539
mp 3842 1666 7540
intro 7541
mp 3844 7352 7542
intro 7543
dne 7544
intro 7545
mp 3804 1666 1666
intro 7547
intro 7548
mp 3806 1666 7549
intro 7550
dne 7551
mp 3804 7546 7552
intro 7553
mp 3427 1666 1666
intro 7555
intro 7556
mp 3806 1666 7557
intro 7558
dne 7559
mp 3427 7554 7560
intro 7561
mp 3807 7562 1666
mp 3842 1666 7563
intro 7564
gen 7565
mp 3809 1666 7566
intro 7567
dne 7568
mp 3834 1666 7569
intro 7570
gen 7571
mp 3812 3826 7572
intro 7573
dne 7574
intro 7575
mp 3766 1666 1666
intro 7577
intro 7578
mp 3768 1666 7579
intro 7580
dne 7581
mp 3766 7576 7582
intro 7583
mp 3768 1666 7557
intro 7585
dne 7586
mp 3427 7584 7587
intro 7588
mp 3769 7589 1666
mp 3508 1666 7590
intro 7591
gen 7592
mp 3771 1666 7593
intro 7594
dne 7595
mp 1611 1666 7596
intro 7597
gen 7598
mp 3774 3803 7599
intro 7600
dne 7601
intro 7602
intro 7603
gen 7604
gen 7605
mp 1624 3764 7606
intro 7607
imp 1696 1584
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 1711 1584
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
+ 5152 555
= 59 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 1571
imp 7624 89
imp 7625 89
imp 608 7626
imp 7627 89
imp 7628 89
all 7629
+ 7619 1539
= 7631 1542
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
+ 1541 555
spec 1580 7639 1666
* 1538 127
+ 7641 17
+ 7642 1539
+ 17 1541
= 7643 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
all 7651
spec 294 1538 1666
spec 7652 1 7653
spec 7651 555 7654
mp 7638 7640 7655
imp 1760 1584
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
spec 7659 1 1666
+ 7619 51
= 59 7663
imp 7664 89
all 7665
imp 7666 89
+ 7641 555
= 70 7668
imp 7669 89
all 7670
imp 7671 89
+ 7668 5
= 70 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 306
imp 7672 7678
+ 1539 555
spec 332 7680 1790
spec 7679 51 7681
mp 7623 7682 1666
s 7680
+ 7680 51
s 7619
= 7686 1
= 1 7663
= 7663 1
+ 2084 51
+ 2090 51
= 7691 1
+ 2083 51
+ 51 7693
+ 2089 51
+ 51 7695
= 7696 231
= 7695 1
+ 1872 51
+ 51 7699
+ 2088 51
+ 51 7701
= 7702 231
= 7701 1
+ 51 1875
+ 51 1877
= 7706 231
refl 7705
law 7708
subst 7707 1875 1872 1942 7709
+ 2088 1
+ 51 1936
= 7711 7712
spec 1972 1800 1973
spec 7713 51 7714
subst 7704 7705 2083 7710 7715
refl 7700
law 7717
subst 7703 7699 2083 7716 7718
+ 2089 1
+ 51 7711
= 7720 7721
spec 1972 1872 1973
spec 7722 51 7723
subst 7698 7700 2084 7719 7724
refl 7694
law 7726
subst 7697 7693 2084 7725 7727
+ 2090 1
+ 51 7720
= 7729 7730
spec 1972 2083 1973
spec 7731 51 7732
subst 7692 7694 2085 7728 7733
= 7663 2013
= 7619 1
+ 1800 2017
+ 1814 2017
= 7738 1
+ 1799 2017
+ 5 7740
+ 1813 2017
+ 17 7742
= 7743 25
= 7742 1
+ 1798 2017
+ 5 7746
+ 1812 2017
+ 17 7748
= 7749 25
= 7748 1
+ 5 2329
+ 17 2331
= 7753 25
refl 7752
law 7755
subst 7754 2329 2264 2353 7756
spec 1915 2017 1919
subst 7751 7752 2281 7757 7758
subst 7751 2281 2204 2306 7759
refl 7747
law 7761
subst 7750 7746 2204 7760 7762
spec 1928 2017 1929
subst 7745 7747 2221 7763 7764
subst 7745 2221 2144 2246 7765
refl 7741
law 7767
subst 7744 7740 2144 7766 7768
spec 1938 2017 1939
subst 7739 7741 2161 7769 7770
subst 7739 2161 2084 2186 7771
+ 1800 555
+ 1814 555
= 7774 1936
refl 7773
law 7776
subst 7775 555 2017 2504 7777
= 7619 3408
= 5152 1
= 5152 2649
refl 1539
law 7782
subst 7781 1538 2018 2509 7783
subst 7780 2535 1800 2618 7784
refl 7680
law 7786
subst 7779 1539 1800 7785 7787
subst 7736 7773 7737 7778 7788
subst 7736 7737 2084 7772 7789
refl 7685
law 7791
subst 7735 7680 2084 7790 7792
subst 7689 7690 2085 7734 7793
subst 7688 7685 2085 7794 7792
s 2084
= 1 7691
+ 2084 0
s 7798
+ 2090 0
s 7800
= 7801 208
add0 2084
law 7803
refl 7799
law 7805
subst 7802 7798 2084 7804 7806
addS 2084 0
law 7808
subst 7692 7799 7796 7807 7809
refl 7690
law 7811
subst 7797 7690 7796 7810 7812
= 7686 208
refl 7684
law 7815
subst 7814 7680 2084 7790 7816
subst 7687 7796 7690 7813 7817
subst 7687 7690 2085 7734 7818
subst 7687 2085 7685 7795 7819
* 17 1538
* 127 1538
= 7822 1
= 7641 1
* 1538 6
* 1538 183
= 7826 1
= 1 7686
subst 7828 7684 2085 7819 7816
* 2018 6
* 2018 183
= 7831 2613
refl 7830
law 7833
subst 7832 6 1899 2926 7834
= 7826 2930
refl 7825
law 7837
subst 7836 1538 2018 2509 7838
subst 7827 7830 2768 7835 7839
subst 7827 2768 2085 2879 7840
subst 7827 2085 7684 7829 7841
= 7641 1541
refl 5152
law 7844
subst 7843 17 6 1666 7845
subst 7824 7825 7684 7842 7846
= 1 7641
= 7641 3031
subst 7849 1538 2018 2509 7845
subst 7824 2537 1814 3008 7850
subst 7848 5152 1814 7851 7845
= 7822 317
refl 7821
law 7854
subst 7853 1538 2018 2509 7855
subst 7823 3050 1814 3125 7856
subst 7823 1814 5152 7852 7857
subst 7823 5152 7684 7847 7858
spec 3163 1538 3165
mp 903 7860 3253
subst 306 7821 7684 7859 7861
subst 306 7684 7685 7820 7862
mp 7667 7683 7863
mp 1397 1771 7864
intro 7865
mp 1767 1769 7866
mp 1711 1666 7867
mp 1566 3262 1666
intro 7869
mp 1583 7868 7870
intro 7871
mp 7615 7662 7872
intro 7873
intro 7874
mp 1566 1666 1666
intro 7876
intro 7877
mp 7624 1666 7878
intro 7879
dne 7880
mp 1566 7875 7881
intro 7882
mp 7623 1666 1666
intro 7884
intro 7885
mp 7624 1666 7886
intro 7887
dne 7888
mp 7623 7883 7889
intro 7890
mp 7625 1666 1666
intro 7892
intro 7893
mp 7627 1666 7894
intro 7895
dne 7896
mp 7625 7891 7897
intro 7898
mp 7627 1666 3295
intro 7900
dne 7901
mp 608 7899 7902
intro 7903
mp 7628 7904 1666
mp 7661 1666 7905
intro 7906
gen 7907
mp 7630 7656 7908
intro 7909
dne 7910
mp 7618 1666 7911
intro 7912
gen 7913
mp 211 1707 7914
intro 7915
dne 7916
mp 7613 1666 7917
intro 7918
gen 7919
mp 1289 1692 7920
intro 7921
dne 7922
gen 7923
mp 1590 7608 7924
intro 7925
imp 439 1580
all 7927
all 7928
imp 3333 1580
spec 7928 208 1666
spec 7930 1 7931
mp 3329 7932 3337
gen 7933
intro 7934
all 7930
imp 7928 7936
all 7937
imp 3347 1580
all 7939
ind 7928
mp 7940 7941 3371
= 591 555
imp 7943 89
all 7944
imp 7945 89
imp 3932 595
imp 7946 7947
spec 3391 555 3392
spec 7948 1 7949
+ 554 51
= 7951 555
spec 7944 51 1666
= 7951 1
= 7951 2013
refl 7951
law 7956
subst 7955 554 2016 2499 7957
subst 7954 2404 2017 2411 7958
subst 7954 2017 555 6615 7959
mp 7952 7953 7960
intro 7961
mp 7946 7950 7962
= 3860 1538
imp 7964 89
all 7965
imp 7966 89
= 7 1538
imp 7968 89
all 7969
imp 7970 89
= 1550 7644
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 219
imp 7971 7979
all 7980
spec 691 1538 1666
spec 7981 1 7982
spec 7980 555 7983
+ 1538 0
= 7985 1538
spec 7965 0 1666
= 7985 1
= 7985 3450
refl 7985
law 7990
subst 7989 1538 2018 2509 7991
subst 7988 2432 2018 2436 7992
subst 7988 2018 1538 5928 7993
mp 7986 7987 7994
intro 7995
mp 7967 7984 7996
mp 1566 7997 1666
mp 3932 7963 7998
mp 595 3373 7999
mp 684 8000 3465
intro 8001
dne 8002
mp 609 8003 1666
imp 903 1571
imp 8005 89
imp 8006 89
imp 608 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 980 1571
imp 8013 89
imp 8014 89
imp 608 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 3489 1580
spec 8021 1 1666
mp 265 8022 1666
+ 161 1539
= 8024 1542
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
+ 142 1539
= 8032 1542
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8040 1566
imp 8031 8041
spec 1569 5 1666
spec 8042 1 8043
subst 1566 17 59 3517 1666
mp 1549 8044 8045
mp 1558 8046 1666
mp 1566 8023 8047
imp 859 1571
imp 8049 89
imp 8050 89
imp 608 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
spec 8054 1 1666
mp 1566 3557 1666
intro 8058
mp 8014 3262 8059
intro 8060
mp 8017 8057 8061
intro 8062
intro 8063
mp 1572 1666 7878
intro 8065
dne 8066
mp 1566 8064 8067
intro 8068
mp 1572 1666 3572
intro 8070
dne 8071
mp 599 8069 8072
intro 8073
mp 1573 1666 1666
intro 8075
intro 8076
mp 1575 1666 8077
intro 8078
dne 8079
mp 1573 8074 8080
intro 8081
mp 1575 1666 3295
intro 8083
dne 8084
mp 608 8082 8085
intro 8086
mp 1576 8087 1666
mp 8056 1666 8088
intro 8089
gen 8090
mp 1578 8048 8091
intro 8092
dne 8093
mp 8020 1666 8094
intro 8095
spec 8021 5 1666
mp 456 8097 1666
mp 1557 8098 1666
mp 1566 3624 1666
intro 8100
mp 8014 3262 8101
intro 8102
mp 8017 8057 8103
intro 8104
intro 8105
mp 8005 1666 7878
intro 8107
dne 8108
mp 1566 8106 8109
intro 8110
mp 8005 1666 3639
intro 8112
dne 8113
mp 903 8111 8114
intro 8115
mp 8006 1666 1666
intro 8117
intro 8118
mp 8008 1666 8119
intro 8120
dne 8121
mp 8006 8116 8122
intro 8123
mp 8008 1666 3295
intro 8125
dne 8126
mp 608 8124 8127
intro 8128
mp 8009 8129 1666
mp 8056 1666 8130
intro 8131
gen 8132
mp 8011 8099 8133
intro 8134
dne 8135
mp 8020 1666 8136
intro 8137
mp 1558 8096 8138
intro 8139
dne 8140
intro 8141
mp 596 8142 3676
intro 8143
mp 265 8144 3684
intro 8145
mp 671 8146 3692
intro 8147
mp 456 8148 3700
intro 8149
mp 674 8150 1666
mp 8020 1666 8151
intro 8152
gen 8153
mp 676 1666 8154
intro 8155
dne 8156
mp 8012 1666 8157
intro 8158
gen 8159
mp 679 8004 8160
intro 8161
dne 8162
mp 1579 1666 8163
intro 8164
imp 92 1571
imp 8166 89
imp 8167 89
imp 608 8168
imp 8169 89
spec 1577 1 1666
mp 1566 3725 1666
intro 8172
mp 8167 3262 8173
intro 8174
mp 8170 8171 8175
intro 8176
mp 1579 1666 8177
intro 8178
mp 609 8165 8179
intro 8180
dne 8181
intro 8182
intro 8183
mp 265 8022 3752
intro 8185
gen 8186
mp 7928 8184 8187
intro 8188
gen 8189
intro 8190
gen 8191
mp 7938 7942 8192
mp 7929 7935 8193
mp 1581 7926 8194
intro 8195
+ 1539 1
= 8197 127
imp 8198 89
imp 7971 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
= 231 1538
imp 8207 89
all 8208
imp 8209 89
spec 3789 1538 3790
+ 51 555
= 8212 1538
spec 8208 555 1666
= 8212 1
= 8212 231
refl 8212
law 8217
subst 8216 555 2017 2504 8218
subst 8215 2018 1538 5928 8219
mp 8213 8214 8220
intro 8221
mp 8210 8211 8222
= 8197 142
imp 8224 89
imp 7971 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
spec 3823 1538 3824
mp 8210 8233 8222
+ 353 1539
= 8235 1542
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
+ 516 1539
= 8243 1542
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
= 1142 1538
imp 8251 89
all 8252
imp 8253 89
= 648 1538
imp 8255 89
all 8256
imp 8257 89
imp 3938 1711
imp 8258 8259
spec 3902 1538 3903
spec 8260 17 8261
mp 8254 8262 1666
mp 3864 8263 1666
mp 3880 3881 8264
intro 8265
dne 8266
intro 8267
mp 3864 8268 6137
mp 8250 1666 8269
intro 8270
= 184 1538
imp 8272 89
all 8273
imp 8274 89
imp 3938 201
imp 8275 8276
spec 3360 1538 3361
spec 8277 1 8278
mp 7971 8279 1666
mp 3938 8280 1666
mp 195 3351 8281
intro 8282
dne 8283
intro 8284
mp 3938 8285 4038
mp 8250 1666 8286
intro 8287
+ 1001 1539
= 8289 1542
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
+ 1167 1539
= 8297 7644
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
+ 353 1541
= 1559 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
* 1538 516
+ 8313 17
+ 8314 1539
= 8315 7644
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
spec 7652 127 7653
spec 8322 17 8323
subst 8312 7642 353 1666 8324
subst 8304 17 555 1666 8325
mp 8296 1666 8326
intro 8327
dne 8328
mp 8250 1666 8329
intro 8330
mp 3934 8288 8331
intro 8332
dne 8333
intro 8334
mp 3932 8335 4058
mp 8250 1666 8336
intro 8337
mp 3928 8338 8331
intro 8339
dne 8340
intro 8341
mp 595 8342 4078
mp 8250 1666 8343
intro 8344
mp 601 8345 8331
intro 8346
dne 8347
intro 8348
mp 235 8349 4098
mp 8250 1666 8350
intro 8351
mp 207 8352 8331
intro 8353
dne 8354
mp 8250 1666 8355
intro 8356
mp 3859 8271 8357
intro 8358
dne 8359
intro 8360
mp 3857 8361 6733
mp 8250 1666 8362
intro 8363
= 8289 7644
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
+ 127 1541
= 1559 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
* 1538 142
+ 8380 17
+ 8381 1539
= 8382 7644
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
spec 7652 5 7653
spec 8389 1 8390
subst 8379 8197 142 1666 8391
subst 8371 1 555 1666 8392
mp 8250 1666 8393
intro 8394
mp 3934 8288 8395
intro 8396
dne 8397
intro 8398
mp 3932 8399 4058
mp 8250 1666 8400
intro 8401
= 0 555
= 231 555
imp 8404 89
all 8405
imp 8406 89
spec 5273 555 5274
+ 51 554
= 8409 555
spec 8405 554 1666
= 8409 1
= 8409 231
refl 8409
law 8414
subst 8413 554 2016 2499 8415
subst 8412 2017 555 6615 8416
mp 8410 8411 8417
intro 8418
mp 8407 8408 8419
+ 0 1539
= 8421 1542
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
= 8421 7644
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 7971 4086
imp 8210 8436
imp 8435 8437
imp 7971 119
imp 8275 8439
imp 7978 8440
all 8441
spec 461 1538 1666
spec 8442 0 8443
spec 8438 555 8444
+ 1538 1539
= 8446 1542
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
+ 1538 1541
= 8421 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
= 8446 7644
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 8435
imp 8461 8469
= 8421 8372
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 7978 8435
imp 8477 8478
all 8479
= 8032 8372
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
= 8032 7644
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 7978 8494
imp 8487 8495
all 8496
all 8497
spec 483 1538 1666
spec 8498 0 8499
spec 8480 1538 8500
spec 8470 555 8501
+ 0 1541
= 8446 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
= 1559 8454
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8468 8517
imp 7978 8379
all 8519
spec 399 1538 1666
spec 8520 1538 8521
spec 8518 0 8522
= 1559 8503
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
+ 5993 0
= 8531 1
= 8531 3450
refl 8531
law 8534
subst 8533 5993 2018 5999 8535
subst 8532 2432 2018 2436 8536
subst 8532 2018 1538 5928 8537
+ 5993 17
+ 8539 1539
= 8540 7644
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
spec 7652 51 7653
spec 8547 0 8548
subst 8530 8531 1538 8538 8549
mp 8510 8523 8550
mp 8461 8502 8551
+ 4924 1539
= 8553 1542
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
+ 4924 1541
= 8446 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
+ 4941 1541
= 8446 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
+ 4941 1539
= 8577 7644
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 8468
imp 8576 8585
= 8446 8372
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 7978 8468
imp 8593 8594
all 8595
spec 8498 1538 8499
spec 8596 4970 8597
spec 8586 555 8598
= 8553 8454
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
= 1559 8569
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8584 8613
spec 8520 4970 8521
spec 8614 1538 8615
+ 554 1541
= 8243 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
= 8289 8617
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
= 8297 8617
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
+ 6765 1541
= 8577 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8371 8646
imp 8638 8647
+ 1200 1539
= 8649 8617
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
+ 5171 1539
= 8657 8639
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 7978 8664
imp 8656 8665
all 8666
+ 5183 1539
+ 142 1541
= 8668 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
+ 5193 1539
+ 161 1541
= 8677 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 7978 8685
imp 8676 8686
all 8687
all 8688
= 8235 8669
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
+ 537 1539
= 8697 8678
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 7978 8704
imp 8696 8705
all 8706
all 8707
all 8708
spec 552 1538 1666
spec 8709 353 8710
spec 8689 554 8711
spec 8667 142 8712
spec 8648 554 8713
subst 8304 17 554 1666 8325
mp 8631 8714 8715
subst 8371 1 554 1666 8392
mp 8624 8716 8717
subst 8584 6856 1538 6869 8718
mp 8606 8616 8719
mp 8568 8599 8720
mp 8560 8721 1666
mp 8453 8552 8722
mp 8428 8445 8723
mp 8210 8724 8222
mp 7967 8725 7996
mp 8403 8420 8726
intro 8727
dne 8728
mp 8250 1666 8729
intro 8730
mp 3928 8402 8731
intro 8732
dne 8733
intro 8734
mp 595 8735 4078
mp 8250 1666 8736
intro 8737
= 554 555
= 3853 555
imp 8740 89
all 8741
imp 8742 89
spec 5556 555 5557
+ 555 0
= 8745 555
spec 8741 0 1666
= 8745 1
= 8745 3450
refl 8745
law 8750
subst 8749 555 2017 2504 8751
subst 8748 2450 2017 2454 8752
subst 8748 2017 555 6615 8753
mp 8746 8747 8754
intro 8755
mp 8743 8744 8756
= 3853 1538
imp 8758 89
all 8759
imp 8760 89
+ 554 1539
= 8762 1542
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
= 8762 7644
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 7971 4046
imp 8761 8777
imp 8776 8778
spec 8442 554 8443
spec 8779 555 8780
= 8762 8617
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8776 8776
imp 8788 8789
= 8762 8372
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 7978 8776
imp 8797 8798
all 8799
spec 8498 554 8499
spec 8800 554 8801
spec 8790 555 8802
= 1559 8617
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8776 8810
spec 8520 554 8521
spec 8811 554 8812
+ 6087 554
= 8814 1
= 8814 5577
refl 8814
law 8817
subst 8816 6087 0 6096 8818
subst 8815 6912 6910 6916 8819
subst 8815 6910 2016 6911 8820
subst 8815 2016 554 6909 8821
+ 6087 17
+ 8823 1539
= 8824 7644
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
spec 7652 0 7653
spec 8831 554 8832
subst 8810 8814 554 8822 8833
mp 8788 8813 8834
mp 8788 8803 8835
= 8762 8561
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
= 8762 8569
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8584 8776
imp 8850 8851
spec 8800 4970 8801
spec 8852 555 8853
= 8553 8617
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
spec 8614 554 8615
+ 51 1541
= 8243 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
spec 8648 51 8713
mp 8631 8871 8715
subst 8371 1 51 1666 8392
mp 8870 8872 8873
subst 8584 6954 554 6961 8874
mp 8861 8862 8875
mp 8843 8854 8876
mp 8560 8877 1666
mp 8769 8836 8878
mp 8769 8781 8879
+ 555 51
= 8881 1538
spec 8759 51 1666
= 8881 1
= 8881 2013
refl 8881
law 8886
subst 8885 555 2017 2504 8887
subst 8884 2400 2018 2420 8888
subst 8884 2018 1538 5928 8889
mp 8882 8883 8890
intro 8891
mp 8761 8880 8892
mp 7967 8893 7996
mp 8739 8757 8894
intro 8895
dne 8896
mp 8250 1666 8897
intro 8898
mp 601 8738 8899
intro 8900
dne 8901
intro 8902
mp 235 8903 4098
mp 8250 1666 8904
intro 8905
= 8421 8503
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8435 8435
imp 8913 8914
spec 8480 0 8500
spec 8915 555 8916
imp 8435 8530
spec 8520 0 8521
spec 8918 0 8919
+ 6087 0
= 8921 1
= 8921 3450
refl 8921
law 8924
subst 8923 6087 0 6096 8925
subst 8922 6049 0 6051 8926
spec 8831 0 8832
subst 8530 8921 0 8927 8928
mp 8913 8920 8929
mp 8913 8917 8930
= 8421 8561
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
= 8421 8569
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8584 8435
imp 8945 8946
spec 8480 4970 8500
spec 8947 555 8948
= 8553 8503
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
spec 8614 0 8615
= 8243 8503
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
spec 8648 0 8713
mp 8631 8965 8715
subst 8371 1 0 1666 8392
mp 8964 8966 8967
subst 8584 6985 0 6994 8968
mp 8956 8957 8969
mp 8938 8949 8970
mp 8560 8971 1666
mp 8428 8931 8972
mp 8428 8445 8973
mp 8210 8974 8222
mp 7967 8975 7996
mp 8403 8420 8976
intro 8977
dne 8978
mp 8250 1666 8979
intro 8980
mp 207 8906 8981
intro 8982
dne 8983
mp 8250 1666 8984
intro 8985
mp 3852 8364 8986
intro 8987
dne 8988
intro 8989
mp 3850 8990 7027
mp 8250 1666 8991
intro 8992
= 8289 8863
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
= 8297 8863
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
+ 2527 1541
= 8577 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 8371 9015
imp 9007 9016
= 8649 8863
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
= 8657 9008
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 7978 9031
imp 9024 9032
all 9033
spec 8689 51 8711
spec 9034 142 9035
spec 9017 554 9036
subst 8304 17 51 1666 8325
mp 9000 9037 9038
mp 8624 9039 8717
subst 8584 7137 554 7144 9040
mp 8861 8862 9041
mp 8843 8854 9042
mp 8560 9043 1666
mp 8769 8836 9044
mp 8769 8781 9045
mp 8761 9046 8892
mp 7967 9047 7996
mp 8739 8757 9048
intro 9049
dne 9050
mp 8250 1666 9051
intro 9052
mp 3928 8402 9053
intro 9054
dne 9055
intro 9056
mp 595 9057 4078
mp 8250 1666 9058
intro 9059
= 51 555
spec 7169 555 7170
mp 7946 9062 7962
= 591 1538
imp 9064 89
all 9065
imp 9066 89
+ 51 1539
= 9068 1542
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
= 9068 7644
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 7971 4066
imp 9067 9083
imp 9082 9084
spec 8442 51 8443
spec 9085 555 9086
= 9068 8863
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9082 9082
imp 9094 9095
= 9068 8372
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 7978 9082
imp 9103 9104
all 9105
spec 8498 51 8499
spec 9106 51 9107
spec 9096 555 9108
= 1559 8863
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9082 9116
spec 8520 51 8521
spec 9117 51 9118
+ 6087 51
= 9120 1
= 9120 2013
refl 9120
law 9123
subst 9122 6087 0 6096 9124
subst 9121 7231 51 7232 9125
spec 8831 51 8832
subst 9116 9120 51 9126 9127
mp 9094 9119 9128
mp 9094 9109 9129
= 9068 8561
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
= 9068 8569
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 8584 9082
imp 9144 9145
spec 9106 4970 9107
spec 9146 555 9147
= 8553 8863
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
spec 8614 51 8615
spec 9017 51 9036
mp 9000 9157 9038
mp 8870 9158 8873
subst 8584 2817 51 2828 9159
mp 9155 9156 9160
mp 9137 9148 9161
mp 8560 9162 1666
mp 9075 9130 9163
mp 9075 9087 9164
+ 554 554
= 9166 1538
spec 9065 554 1666
= 9166 1
+ 2016 554
= 9170 2407
refl 9170
law 9172
subst 9171 554 2016 2499 9173
= 9166 5577
refl 9166
law 9176
subst 9175 554 2016 2499 9177
subst 9169 9170 4810 9174 9178
subst 9169 4810 2018 4811 9179
subst 9169 2018 1538 5928 9180
mp 9167 9168 9181
intro 9182
mp 9067 9165 9183
mp 7967 9184 7996
mp 9061 9063 9185
intro 9186
dne 9187
mp 8250 1666 9188
intro 9189
mp 601 9060 9190
intro 9191
dne 9192
intro 9193
mp 235 9194 4098
mp 8250 1666 9195
intro 9196
spec 9017 0 9036
mp 9000 9198 9038
mp 8964 9199 8967
subst 8584 7309 0 7311 9200
mp 8956 8957 9201
mp 8938 8949 9202
mp 8560 9203 1666
mp 8428 8931 9204
mp 8428 8445 9205
mp 8210 9206 8222
mp 7967 9207 7996
mp 8403 8420 9208
intro 9209
dne 9210
mp 8250 1666 9211
intro 9212
mp 207 9197 9213
intro 9214
dne 9215
mp 8250 1666 9216
intro 9217
mp 3846 8993 9218
intro 9219
dne 9220
intro 9221
mp 976 9222 7349
mp 8250 1666 9223
intro 9224
= 8289 8503
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
= 8297 8503
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
+ 7376 1541
= 8577 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 8371 9247
imp 9239 9248
= 8649 8503
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
= 8657 9240
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 7978 9263
imp 9256 9264
all 9265
spec 8689 0 8711
spec 9266 142 9267
spec 9249 554 9268
subst 8304 17 0 1666 8325
mp 9232 9269 9270
mp 8624 9271 8717
subst 8584 7462 0 7470 9272
mp 8956 8957 9273
mp 8938 8949 9274
mp 8560 9275 1666
mp 8428 8931 9276
mp 8428 8445 9277
mp 8210 9278 8222
mp 7967 9279 7996
mp 8403 8420 9280
intro 9281
dne 9282
mp 8250 1666 9283
intro 9284
mp 3928 8402 9285
intro 9286
dne 9287
intro 9288
mp 595 9289 4078
mp 8250 1666 9290
intro 9291
spec 9249 51 9268
mp 9232 9293 9270
mp 8870 9294 8873
subst 8584 7494 0 7495 9295
mp 8956 8957 9296
mp 8938 8949 9297
mp 8560 9298 1666
mp 8428 8931 9299
mp 8428 8445 9300
mp 8210 9301 8222
mp 7967 9302 7996
mp 8403 8420 9303
intro 9304
dne 9305
mp 8250 1666 9306
intro 9307
mp 601 9292 9308
intro 9309
dne 9310
intro 9311
mp 235 9312 4098
mp 8250 1666 9313
intro 9314
spec 9249 0 9268
mp 9232 9316 9270
mp 8964 9317 8967
subst 8584 7519 0 7521 9318
mp 8956 8957 9319
mp 8938 8949 9320
mp 8560 9321 1666
mp 8428 8931 9322
mp 8428 8445 9323
mp 8210 9324 8222
mp 7967 9325 7996
mp 8403 8420 9326
intro 9327
dne 9328
mp 8250 1666 9329
intro 9330
mp 207 9315 9331
intro 9332
dne 9333
mp 8250 1666 9334
intro 9335
mp 3844 9225 9336
intro 9337
dne 9338
intro 9339
mp 8224 1666 1666
intro 9341
intro 9342
mp 8226 1666 9343
intro 9344
dne 9345
mp 8224 9340 9346
intro 9347
mp 7971 1666 1666
intro 9349
intro 9350
mp 8226 1666 9351
intro 9352
dne 9353
mp 7971 9348 9354
intro 9355
mp 8227 9356 1666
mp 8250 1666 9357
intro 9358
gen 9359
mp 8229 1666 9360
intro 9361
dne 9362
mp 8242 1666 9363
intro 9364
gen 9365
mp 8232 8234 9366
intro 9367
dne 9368
intro 9369
mp 8198 1666 1666
intro 9371
intro 9372
mp 8200 1666 9373
intro 9374
dne 9375
mp 8198 9370 9376
intro 9377
mp 8200 1666 9351
intro 9379
dne 9380
mp 7971 9378 9381
intro 9382
mp 8201 9383 1666
mp 8039 1666 9384
intro 9385
gen 9386
mp 8203 1666 9387
intro 9388
dne 9389
mp 1557 1666 9390
intro 9391
gen 9392
mp 8206 8223 9393
intro 9394
dne 9395
intro 9396
intro 9397
gen 9398
gen 9399
mp 1570 8196 9400
intro 9401
imp 1696 1531
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 1711 1531
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
+ 6169 554
= 59 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 698
imp 9418 89
imp 9419 89
imp 608 9420
imp 9421 89
imp 9422 89
all 9423
+ 9413 556
= 9425 559
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
+ 558 554
spec 707 9433 1666
* 555 127
+ 9435 17
+ 9436 556
+ 17 558
= 9437 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
all 9445
spec 294 555 1666
spec 9446 1 9447
spec 9445 554 9448
mp 9432 9434 9449
imp 1760 1531
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
spec 9453 1 1666
+ 9413 51
= 59 9457
imp 9458 89
all 9459
imp 9460 89
+ 9435 554
= 70 9462
imp 9463 89
all 9464
imp 9465 89
+ 9462 5
= 70 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 306
imp 9466 9472
+ 556 554
spec 332 9474 1790
spec 9473 51 9475
mp 9417 9476 1666
s 9474
+ 9474 51
s 9413
= 9480 1
= 1 9457
= 9457 1
+ 2143 51
+ 2149 51
= 9485 1
+ 1881 51
+ 51 9487
+ 2148 51
+ 51 9489
= 9490 231
= 9489 1
+ 51 1884
+ 51 1886
= 9494 231
refl 9493
law 9496
subst 9495 1884 1881 1932 9497
+ 2148 1
+ 51 1926
= 9499 9500
spec 1972 1799 1973
spec 9501 51 9502
subst 9492 9493 2143 9498 9503
refl 9488
law 9505
subst 9491 9487 2143 9504 9506
+ 2149 1
+ 51 9499
= 9508 9509
spec 1972 1881 1973
spec 9510 51 9511
subst 9486 9488 2144 9507 9512
= 9457 2013
= 9413 1
+ 1799 2016
+ 1813 2016
= 9517 1
+ 1798 2016
+ 5 9519
+ 1812 2016
+ 17 9521
= 9522 25
= 9521 1
+ 5 2335
+ 17 2337
= 9526 25
refl 9525
law 9528
subst 9527 2335 2263 2348 9529
spec 1915 2016 1919
subst 9524 9525 2287 9530 9531
subst 9524 2287 2203 2301 9532
refl 9520
law 9534
subst 9523 9519 2203 9533 9535
spec 1928 2016 1929
subst 9518 9520 2227 9536 9537
subst 9518 2227 2143 2241 9538
+ 1799 554
+ 1813 554
= 9541 1926
refl 9540
law 9543
subst 9542 554 2016 2499 9544
= 9413 5577
= 6169 1
= 6169 2649
refl 556
law 9549
subst 9548 555 2017 2504 9550
subst 9547 2544 1799 2603 9551
refl 9474
law 9553
subst 9546 556 1799 9552 9554
subst 9515 9540 9516 9545 9555
subst 9515 9516 2143 9539 9556
refl 9479
law 9558
subst 9514 9474 2143 9557 9559
subst 9483 9484 2144 9513 9560
subst 9482 9479 2144 9561 9559
s 2143
= 1 9485
+ 2143 0
s 9565
+ 2149 0
s 9567
= 9568 208
add0 2143
law 9570
refl 9566
law 9572
subst 9569 9565 2143 9571 9573
addS 2143 0
law 9575
subst 9486 9566 9563 9574 9576
refl 9484
law 9578
subst 9564 9484 9563 9577 9579
= 9480 208
refl 9478
law 9582
subst 9581 9474 2143 9557 9583
subst 9481 9563 9484 9580 9584
subst 9481 9484 2144 9513 9585
subst 9481 2144 9479 9562 9586
* 17 555
* 127 555
= 9589 1
= 9435 1
* 555 6
* 555 183
= 9593 1
= 1 9480
subst 9595 9478 2144 9586 9583
* 2017 6
* 2017 183
= 9598 2598
refl 9597
law 9600
subst 9599 6 1899 2926 9601
= 9593 2930
refl 9592
law 9604
subst 9603 555 2017 2504 9605
subst 9594 9597 2782 9602 9606
subst 9594 2782 2144 2867 9607
subst 9594 2144 9478 9596 9608
= 9435 558
refl 6169
law 9611
subst 9610 17 6 1666 9612
subst 9591 9592 9478 9609 9613
= 1 9435
= 9435 3031
subst 9616 555 2017 2504 9612
subst 9591 2546 1813 2997 9617
subst 9615 6169 1813 9618 9612
= 9589 317
refl 9588
law 9621
subst 9620 555 2017 2504 9622
subst 9590 3059 1813 3114 9623
subst 9590 1813 6169 9619 9624
subst 9590 6169 9478 9614 9625
spec 3163 555 3165
mp 903 9627 3253
subst 306 9588 9478 9626 9628
subst 306 9478 9479 9587 9629
mp 9461 9477 9630
mp 1397 1771 9631
intro 9632
mp 1767 1769 9633
mp 1711 1666 9634
mp 583 3262 1666
intro 9636
mp 1530 9635 9637
intro 9638
mp 9409 9456 9639
intro 9640
intro 9641
mp 583 1666 1666
intro 9643
intro 9644
mp 9418 1666 9645
intro 9646
dne 9647
mp 583 9642 9648
intro 9649
mp 9417 1666 1666
intro 9651
intro 9652
mp 9418 1666 9653
intro 9654
dne 9655
mp 9417 9650 9656
intro 9657
mp 9419 1666 1666
intro 9659
intro 9660
mp 9421 1666 9661
intro 9662
dne 9663
mp 9419 9658 9664
intro 9665
mp 9421 1666 3295
intro 9667
dne 9668
mp 608 9666 9669
intro 9670
mp 9422 9671 1666
mp 9455 1666 9672
intro 9673
gen 9674
mp 9424 9450 9675
intro 9676
dne 9677
mp 9412 1666 9678
intro 9679
gen 9680
mp 211 1707 9681
intro 9682
dne 9683
mp 9407 1666 9684
intro 9685
gen 9686
mp 1289 1692 9687
intro 9688
dne 9689
gen 9690
mp 1537 9402 9691
intro 9692
= 1142 1490
imp 9694 89
all 9695
imp 9696 89
+ 1495 127
= 17 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9697 9703
imp 9704 89
imp 9705 89
imp 1488 9706
imp 9707 89
imp 9708 89
imp 723 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
spec 1290 17 1666
= 284 17
imp 9721 89
all 9722
imp 9723 89
= 357 17
imp 9725 89
all 9726
imp 9727 89
= 357 5
imp 9729 89
all 9730
imp 9731 89
imp 306 9732
imp 9728 9733
= 519 17
imp 9735 89
all 9736
imp 9737 89
= 519 5
imp 9739 89
all 9740
imp 9741 89
imp 306 9742
imp 9738 9743
all 9744
spec 696 127 1666
spec 9745 1 9746
spec 9734 5 9747
= 231 353
imp 9749 89
all 9750
imp 9751 89
imp 3225 9732
imp 9752 9753
spec 1405 127 1666
spec 9754 1 9755
mp 851 9756 1666
mp 9717 9757 1666
mp 3610 9748 9758
= 648 3200
imp 9760 89
all 9761
imp 9762 89
+ 3205 142
= 17 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9763 9769
imp 9770 89
imp 9771 89
imp 3197 9772
imp 9773 89
imp 9774 89
imp 723 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9717 306
imp 9783 9784
= 184 5183
imp 9786 89
all 9787
imp 9788 89
imp 9789 762
all 9790
all 9791
s 1167
* 9793 5
s 9794
= 648 9795
imp 9796 89
all 9797
imp 9798 89
* 1 9795
+ 9800 142
= 17 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9799 9806
imp 9807 89
imp 9808 89
imp 9792 9809
imp 9810 89
imp 9811 89
imp 723 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 3226
all 9821
+ 353 1
= 9823 5
imp 9824 89
all 9825
imp 9826 89
v n11
= 184 9828
imp 9829 89
all 9830
imp 9831 89
imp 9832 762
all 9833
all 9834
s 1200
* 9836 5
s 9837
= 648 9838
imp 9839 89
all 9840
imp 9841 89
* 1 9838
+ 9843 142
= 17 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9842 9849
imp 9850 89
imp 9851 89
imp 9835 9852
imp 9853 89
imp 9854 89
imp 723 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 1516
all 9864
all 9865
imp 9827 9866
spec 1521 127 1666
spec 9867 17 9868
mp 147 9869 1666
spec 9822 1 9870
spec 9785 5 9871
mp 9717 9872 1666
mp 1433 9873 1666
mp 599 9759 9874
mp 9724 1666 9875
intro 9876
gen 9877
mp 9719 9720 9878
intro 9879
dne 9880
intro 9881
gen 9882
intro 9883
intro 9884
gen 9885
gen 9886
mp 1528 9693 9887
intro 9888
+ 1200 353
= 184 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 762
all 9895
all 9896
+ 1001 127
s 9898
* 9899 5
s 9900
= 648 9901
imp 9902 89
all 9903
imp 9904 89
* 1 9901
+ 9906 142
= 17 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9905 9912
imp 9913 89
imp 9914 89
imp 9897 9915
imp 9916 89
imp 9917 89
imp 723 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
+ 5183 516
= 184 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 762
all 9932
all 9933
+ 1167 142
s 9935
* 9936 5
s 9937
= 1142 9938
imp 9939 89
all 9940
imp 9941 89
* 1 9938
+ 9943 127
= 17 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9942 9949
imp 9950 89
imp 9951 89
imp 9934 9952
imp 9953 89
imp 9954 89
imp 723 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 3610
+ 9828 516
= 184 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 762
all 9970
all 9971
+ 1200 142
s 9973
* 9974 5
s 9975
= 1142 9976
imp 9977 89
all 9978
imp 9979 89
* 1 9976
+ 9981 127
= 17 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9980 9987
imp 9988 89
imp 9989 89
imp 9972 9990
imp 9991 89
imp 9992 89
imp 723 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 9732
all 10002
= 1756 3200
imp 10004 89
all 10005
imp 10006 89
+ 3205 353
= 17 10008
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 10007 10013
imp 10014 89
imp 10015 89
imp 3197 10016
imp 10017 89
imp 10018 89
imp 723 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
= 1142 9795
imp 10028 89
all 10029
imp 10030 89
+ 9800 127
= 17 10032
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
imp 10031 10037
imp 10038 89
imp 10039 89
imp 9792 10040
imp 10041 89
imp 10042 89
imp 723 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
v n12
+ 10052 516
= 184 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 762
all 10058
all 10059
+ 5183 142
s 10061
* 10062 5
s 10063
= 1142 10064
imp 10065 89
all 10066
imp 10067 89
* 1 10064
+ 10069 127
= 17 10070
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 10068 10075
imp 10076 89
imp 10077 89
imp 10060 10078
imp 10079 89
imp 10080 89
imp 723 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 329
all 10090
all 10091
imp 10051 10092
spec 1480 142 1666
spec 10093 17 10094
mp 10027 10095 1666
spec 10003 1 10096
spec 9964 5 10097
imp 994 762
all 10099
all 10100
* 243 5
s 10102
= 1756 10103
imp 10104 89
all 10105
imp 10106 89
* 1 10103
+ 10108 353
= 17 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10107 10114
imp 10115 89
imp 10116 89
imp 10101 10117
imp 10118 89
imp 10119 89
imp 723 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
= 1 958
refl 143
law 10130
subst 10129 143 127 1666 10131
subst 10128 127 143 10132 1666
mp 9926 10098 10133
mp 321 1666 10134
intro 10135
gen 10136
mp 146 1666 10137
intro 10138
dne 10139
intro 10140
intro 10141
gen 10142
gen 10143
intro 10144
gen 10145
gen 10146
mp 1522 9889 10147
intro 10148
+ 1167 1246
= 184 10150
imp 10151 89
all 10152
imp 10153 89
imp 10154 762
all 10155
all 10156
+ 516 647
s 10158
* 10159 5
s 10160
= 1142 10161
imp 10162 89
all 10163
imp 10164 89
* 1 10161
+ 10166 127
= 17 10167
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 10165 10172
imp 10173 89
imp 10174 89
imp 10157 10175
imp 10176 89
imp 10177 89
imp 723 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 329
all 10187
imp 1477 10188
all 10189
+ 1001 0
= 184 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 762
all 10196
all 10197
+ 353 0
s 10199
* 10200 5
s 10201
= 1142 10202
imp 10203 89
all 10204
imp 10205 89
* 1 10202
+ 10207 127
= 17 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10206 10213
imp 10214 89
imp 10215 89
imp 10198 10216
imp 10217 89
imp 10218 89
imp 723 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 306
all 10228
ind 1477
= 17 1
imp 10231 329
spec 1408 5 1666
spec 10232 1 10233
imp 9717 10231
imp 3190 10235
imp 3225 119
imp 9783 10237
all 10238
spec 1437 17 1666
spec 10239 5 10240
spec 10236 1 10241
mp 1433 10242 1666
= 648 10103
imp 10244 89
all 10245
imp 10246 89
+ 10108 142
= 17 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 10247 10253
imp 10254 89
imp 10255 89
imp 10101 10256
imp 10257 89
imp 10258 89
imp 723 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
add0 17
law 10268
subst 10267 2912 17 10269 1666
mp 1375 10243 10270
mp 119 10234 10271
intro 10272
gen 10273
mp 10229 10230 10274
+ 1200 1001
= 184 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 762
all 10281
all 10282
+ 1001 353
s 10284
* 10285 5
s 10286
= 1142 10287
imp 10288 89
all 10289
imp 10290 89
* 1 10287
+ 10292 127
= 17 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10291 10298
imp 10299 89
imp 10300 89
imp 10283 10301
imp 10302 89
imp 10303 89
imp 723 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
s 148
* 10313 1
= 5 10314
imp 10315 89
imp 10312 10316
imp 10317 89
imp 10318 89
all 10319
s 1439
= 184 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 762
all 10326
all 10327
s 1448
* 10329 5
s 10330
= 1142 10331
imp 10332 89
all 10333
imp 10334 89
* 1 10331
+ 10336 127
= 17 10337
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 10335 10342
imp 10343 89
imp 10344 89
imp 10328 10345
imp 10346 89
imp 10347 89
imp 723 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
s 10276
= 184 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 762
all 10362
all 10363
s 10285
* 10365 5
s 10366
= 1142 10367
imp 10368 89
all 10369
imp 10370 89
* 1 10367
+ 10372 127
= 17 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10371 10378
imp 10379 89
imp 10380 89
imp 10364 10381
imp 10382 89
imp 10383 89
imp 723 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
+ 5183 1167
= 184 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 762
all 10398
all 10399
* 10321 5
s 10401
= 1142 10402
imp 10403 89
all 10404
imp 10405 89
* 1 10402
+ 10407 127
= 17 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 10406 10413
imp 10414 89
imp 10415 89
imp 10400 10416
imp 10417 89
imp 10418 89
imp 723 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
+ 353 127
s 10428
* 10429 1
= 5 10430
imp 10431 89
imp 10427 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10392 10437
spec 1385 150 1666
spec 10438 1 10439
+ 127 6
s 150
+ 142 183
= 10443 1
+ 51 443
= 1 10313
= 10313 1
+ 443 51
+ 352 51
= 10449 1
+ 51 127
+ 5 10451
spec 1858 127 1864
+ 127 51
+ 5 10454
+ 142 51
+ 17 10456
= 10457 25
+ 1 142
= 143 10459
spec 15 127 1666
spec 10460 51 10461
refl 10455
law 10463
subst 10458 10454 10451 10462 10464
+ 352 1
+ 17 143
= 10466 10467
spec 1917 127 1918
spec 10468 51 10469
subst 10450 10455 10452 10465 10470
subst 10450 10452 10445 10453 10471
s 443
= 1 10449
+ 443 0
s 10475
+ 352 0
s 10477
= 10478 208
add0 443
law 10480
refl 10476
law 10482
subst 10479 10475 443 10481 10483
addS 443 0
law 10485
subst 10450 10476 10473 10484 10486
refl 10448
law 10488
subst 10474 10448 10473 10487 10489
= 10313 208
spec 10460 5 10461
refl 10442
law 10493
subst 10491 150 443 10492 10494
subst 10447 10473 10448 10490 10495
subst 10447 10448 10445 10472 10496
subst 10446 10442 10445 10497 10494
+ 127 1899
+ 142 2268
= 10500 1
+ 51 150
+ 51 148
= 10503 231
refl 10502
law 10505
subst 10504 150 443 10492 10506
+ 142 231
+ 51 143
= 10508 10509
+ 353 8
+ 5 9823
= 10511 10512
all 10513
spec 34 127 1666
spec 10514 51 10515
spec 10510 5 10516
subst 10501 10502 10445 10507 10517
= 10443 143
refl 10441
law 10520
subst 10519 6 1899 2926 10521
subst 10444 10499 10445 10518 10522
subst 10444 10445 10442 10498 10523
subst 10267 10441 10442 10524 1666
mp 10356 10440 10525
= 1 17
refl 5
law 10528
subst 10527 5 10314 1666 10529
* 1 10313
* 5 10429
= 10532 1
* 1 142
+ 2649 10534
+ 1 10535
* 10429 5
= 1 10537
= 10537 1
+ 51 352
* 10540 1
+ 127 353
+ 51 10542
* 10543 5
= 10544 1
* 352 1
+ 55 10546
* 10542 5
+ 709 10548
= 10549 1
+ 1 10546
+ 5 10548
= 10552 8
= 10548 1
+ 70 284
+ 163 354
= 10556 1
+ 2649 284
* 5 127
+ 10559 354
+ 10559 1
= 10560 10561
* 1 353
= 357 10563
spec 66 142 1666
spec 10564 1 10565
refl 10558
law 10567
subst 10562 284 10534 10566 10568
+ 1 354
= 10556 10570
spec 3547 1 3548
refl 10555
law 10573
subst 10571 70 2649 10572 10574
subst 10557 10558 10535 10569 10575
* 10542 1
+ 317 357
= 10577 10578
+ 142 5
* 10580 1
+ 284 59
= 10581 10582
all 10583
spec 80 17 1666
spec 10584 142 10585
spec 10579 1 10586
subst 10554 10555 10535 10576 10587
refl 10551
law 10589
subst 10553 10546 10535 10588 10590
+ 1 10548
= 10549 10592
spec 56 1 1666
refl 10547
law 10595
subst 10593 55 1 10594 10596
subst 10550 10551 10536 10591 10597
* 10543 1
+ 55 10577
= 10599 10600
spec 2584 352 2585
spec 10601 1 10602
subst 10545 10547 10536 10598 10603
= 10537 64
= 10429 1
+ 10542 51
= 10607 1
+ 51 142
+ 17 10609
+ 127 231
+ 51 128
= 10611 10612
+ 142 8
+ 5 143
= 10614 10615
all 10616
spec 34 17 1666
spec 10617 51 10618
spec 10613 142 10619
+ 353 51
+ 127 10621
= 10622 128
+ 1 353
= 9823 10624
spec 15 142 1666
spec 10625 51 10626
refl 10457
law 10628
subst 10623 10456 10609 10627 10629
+ 10542 1
+ 127 9823
= 10631 10632
+ 10580 1
= 10634 10614
all 10635
spec 23 17 1666
spec 10636 142 10637
spec 10633 51 10638
subst 10608 10457 10610 10630 10639
subst 10608 10610 10540 10620 10640
s 352
= 1 10607
+ 10542 0
s 10644
= 10645 208
add0 352
law 10647
refl 10478
law 10649
subst 10646 10477 352 10648 10650
addS 352 0
law 10652
subst 10608 10478 10642 10651 10653
refl 10449
law 10655
subst 10643 10449 10642 10654 10656
= 10429 208
spec 10625 17 10626
refl 10313
law 10660
subst 10658 148 352 10659 10661
subst 10606 10642 10449 10657 10662
subst 10606 10449 10540 10641 10663
refl 10314
law 10665
subst 10605 10313 10540 10664 10666
subst 10539 10541 10536 10604 10667
subst 10538 10314 10536 10668 10666
* 1 10540
* 5 10543
= 10671 1
* 1 352
+ 52 10673
* 5 51
* 5 10542
+ 10675 10676
= 10677 1
+ 1 10673
+ 5 10676
= 10680 8
* 5 128
+ 10559 59
= 10682 10683
spec 74 1 1666
spec 73 17 10685
spec 10684 142 10686
refl 10679
law 10688
subst 10681 10673 10535 10687 10689
+ 1 10676
= 10677 10691
spec 53 1 1666
refl 10674
law 10694
subst 10692 52 1 10693 10695
subst 10678 10679 10536 10690 10696
* 5 231
+ 10675 59
= 10698 10699
spec 73 51 10685
spec 10700 352 10701
subst 10672 10674 10536 10697 10702
= 10532 59
refl 10531
law 10705
subst 10704 10313 10540 10664 10706
subst 10533 10670 10536 10703 10707
subst 10533 10536 10314 10669 10708
= 357 69
imp 10710 89
all 10711
imp 10712 89
imp 9728 10713
= 519 69
imp 10715 89
all 10716
imp 10717 89
imp 9738 10718
all 10719
spec 792 127 1666
spec 10720 1 10721
spec 10714 10313 10722
imp 10427 9732
spec 10724 1 1666
mp 10312 10725 1666
mp 3610 10723 10726
subst 9732 10531 10314 10709 10727
subst 9732 10314 5 10530 10728
intro 10729
mp 10315 1666 1666
intro 10731
intro 10732
mp 10317 1666 10733
intro 10734
dne 10735
mp 10315 10730 10736
intro 10737
mp 10312 1666 1666
intro 10739
intro 10740
mp 10317 1666 10741
intro 10742
dne 10743
mp 10312 10738 10744
intro 10745
mp 10318 10746 1666
mp 9724 1666 10747
intro 10748
gen 10749
mp 10320 10526 10750
intro 10751
dne 10752
intro 10753
gen 10754
intro 10755
gen 10756
mp 10190 10275 10757
intro 10758
gen 10759
gen 10760
mp 1481 10149 10761
intro 10762
= 184 3198
imp 10764 89
all 10765
imp 10766 89
imp 10767 762
all 10768
all 10769
s 1040
* 10771 5
s 10772
= 648 10773
imp 10774 89
all 10775
imp 10776 89
* 1 10773
+ 10778 142
= 17 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10777 10784
imp 10785 89
imp 10786 89
imp 10770 10787
imp 10788 89
imp 10789 89
imp 723 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
= 1142 10773
imp 10799 89
all 10800
imp 10801 89
+ 10778 127
= 17 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10802 10808
imp 10809 89
imp 10810 89
imp 10770 10811
imp 10812 89
imp 10813 89
imp 723 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 119
imp 10798 10823
all 10824
all 10825
imp 1437 10826
all 10827
= 648 710
imp 10829 89
all 10830
imp 10831 89
+ 715 142
= 17 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10832 10838
imp 10839 89
imp 10840 89
imp 765 10841
imp 10842 89
imp 10843 89
imp 723 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 1315 119
imp 10852 10853
all 10854
all 10855
ind 1437
spec 1316 1 1666
mp 1315 10858 1666
refl 1
law 10860
subst 602 1 51 10859 10861
spec 1316 5 1666
mp 10852 10863 1666
subst 10231 51 1 10862 10864
intro 10865
intro 10866
gen 10867
gen 10868
mp 10856 10857 10869
= 17 248
imp 10871 89
imp 9717 10872
imp 10873 89
imp 10874 89
all 10875
= 184 9793
imp 10877 89
all 10878
imp 10879 89
imp 10880 762
all 10881
all 10882
s 1246
* 10884 5
s 10885
= 1142 10886
imp 10887 89
all 10888
imp 10889 89
* 1 10886
+ 10891 127
= 17 10892
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 10890 10897
imp 10898 89
imp 10899 89
imp 10883 10900
imp 10901 89
imp 10902 89
imp 723 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
= 5 1048
imp 10912 89
imp 3225 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10911 10918
spec 1385 17 1666
spec 10919 5 10920
mp 10798 10921 1666
= 17 1048
imp 10923 89
imp 3225 10924
imp 10925 89
imp 10926 89
all 10927
= 648 10886
imp 10929 89
all 10930
imp 10931 89
+ 10891 142
= 17 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
imp 10940 89
imp 10883 10941
imp 10942 89
imp 10943 89
imp 723 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
= 184 9836
imp 10953 89
all 10954
imp 10955 89
imp 10956 762
all 10957
all 10958
s 3198
* 10960 5
s 10961
= 1142 10962
imp 10963 89
all 10964
imp 10965 89
* 1 10962
+ 10967 127
= 17 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10966 10973
imp 10974 89
imp 10975 89
imp 10959 10976
imp 10977 89
imp 10978 89
imp 723 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
* 1040 1
= 5 10988
imp 10989 89
imp 10051 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10987 10995
spec 1385 127 1666
spec 10996 5 10997
mp 10952 10998 1666
= 127 17
= 142 1
* 1040 17
= 11002 1
= 1 127
mp 10923 1666 1666
intro 11005
intro 11006
mp 10925 1666 11007
intro 11008
dne 11009
refl 17
law 11011
subst 11004 17 1048 11010 11012
= 11002 10988
= 1756 9795
imp 11015 89
all 11016
imp 11017 89
+ 9800 353
= 17 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 11018 11024
imp 11025 89
imp 11026 89
imp 9792 11027
imp 11028 89
imp 11029 89
imp 723 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 10051 10231
imp 11038 11039
= 1142 9838
imp 11041 89
all 11042
imp 11043 89
+ 9843 127
= 17 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 11044 11050
imp 11051 89
imp 11052 89
imp 9835 11053
imp 11054 89
imp 11055 89
imp 723 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 119
imp 9863 11065
all 11066
spec 11067 5 1666
spec 11040 1 11068
= 127 1045
imp 11070 89
imp 9783 11071
mp 9783 1666 1666
intro 11073
intro 11074
mp 11072 1666 11075
intro 11076
dne 11077
mp 9783 11069 11078
mp 3225 1666 1666
intro 11080
intro 11081
mp 10925 1666 11082
intro 11083
dne 11084
mp 3225 11079 11085
refl 1045
law 11087
subst 11014 5 1 11086 11088
subst 11003 1048 17 11013 11089
mp 11070 1666 1666
intro 11091
intro 11092
mp 11072 1666 11093
intro 11094
dne 11095
subst 11001 1045 17 11090 11096
mp 11000 1666 11097
intro 11098
gen 11099
mp 10928 10999 11100
intro 11101
dne 11102
mp 37 1666 11103
intro 11104
gen 11105
mp 10876 10922 11106
intro 11107
dne 11108
intro 11109
intro 11110
gen 11111
gen 11112
intro 11113
gen 11114
mp 10828 10870 11115
mp 1438 10763 11116
intro 11117
spec 92 5 1666
subst 329 5 1 1666 11119
intro 11120
gen 11121
gen 11122
mp 1409 11118 11123
intro 11124
= 17 208
imp 11126 89
all 11127
spec 236 5 1666
mp 656 11129 1666
= 17 58
imp 11131 89
imp 1245 11132
imp 11133 89
imp 11134 89
all 11135
= 184 1040
imp 11137 89
all 11138
imp 11139 89
imp 11140 762
all 11141
all 11142
s 243
* 11144 5
s 11145
= 648 11146
imp 11147 89
all 11148
imp 11149 89
* 1 11146
+ 11151 142
= 17 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11150 11157
imp 11158 89
imp 11159 89
imp 11143 11160
imp 11161 89
imp 11162 89
imp 723 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
spec 1385 1 1666
spec 1384 5 11172
subst 10128 17 208 1666 1666
mp 11171 11173 11174
= 284 127
imp 11176 89
all 11177
imp 11178 89
spec 11177 1 1666
= 282 1
subst 11004 17 58 1666 11012
= 282 64
refl 317
law 11184
subst 11183 127 6 1666 11185
subst 11181 58 17 11182 11186
mp 318 11180 11187
intro 11188
intro 11189
mp 11131 1666 1666
intro 11191
intro 11192
mp 11133 1666 11193
intro 11194
dne 11195
mp 11131 11190 11196
intro 11197
mp 1245 1666 1666
intro 11199
intro 11200
mp 11133 1666 11201
intro 11202
dne 11203
mp 1245 11198 11204
intro 11205
mp 11134 11206 1666
mp 11179 1666 11207
intro 11208
gen 11209
mp 11136 11175 11210
intro 11211
dne 11212
mp 321 1666 11213
intro 11214
gen 11215
mp 11128 11130 11216
intro 11217
dne 11218
intro 11219
intro 11220
gen 11221
gen 11222
mp 1406 11125 11223
intro 11224
spec 7169 1 7170
mp 595 11226 3248
subst 602 1 51 1666 10861
mp 4066 11227 11228
intro 11229
spec 1398 1 1666
mp 1397 11231 1666
mp 600 11230 11232
intro 11233
intro 11234
gen 11235
mp 1402 11225 11236
intro 11237
spec 1392 1 1666
spec 1391 51 11239
mp 1397 11240 1666
spec 97 1 1666
mp 97 11241 11242
intro 11243
gen 11244
mp 1399 11238 11245
intro 11246
imp 797 10231
imp 136 11248
spec 229 5 1666
spec 11249 1 11250
imp 207 136
imp 329 11252
spec 309 5 1666
spec 11253 1 11254
mp 306 11255 1666
mp 207 11256 1666
mp 123 11251 11257
spec 309 1 1666
spec 308 5 11259
mp 599 11260 1666
mp 630 11261 1666
mp 219 11258 11262
mp 119 1666 11263
intro 11264
subst 10527 5 0 1666 10529
subst 119 0 5 11266 1666
intro 11267
= 48 17
imp 11269 89
all 11270
imp 11271 89
spec 627 5 1666
subst 903 1 0 1666 1666
mp 11272 11273 11274
mp 629 11268 11275
subst 602 1 5 11276 10861
mp 119 1666 11277
intro 11278
mp 207 11265 11279
intro 11280
dne 11281
mp 119 1666 11282
intro 11283
subst 602 1 0 1666 10861
subst 10231 0 1 11285 1666
intro 11286
spec 627 1 1666
subst 599 5 0 1666 1666
mp 626 11288 11289
mp 206 11287 11290
mp 119 1666 11291
intro 11292
mp 630 11284 11293
intro 11294
dne 11295
intro 11296
intro 11297
gen 11298
gen 11299
mp 1393 11247 11300
intro 11301
imp 1341 235
all 11303
imp 1388 11304
all 11305
imp 1315 235
all 11307
ind 1388
spec 241 0 1666
subst 235 51 1 10862 11310
intro 11311
gen 11312
mp 11308 11309 11313
= 5 248
imp 11315 89
imp 9717 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 10822 11321
spec 1385 5 1666
spec 11322 1 11323
mp 1341 11324 1666
subst 10527 5 1376 1666 10529
= 231 243
imp 11327 89
all 11328
imp 11329 89
= 231 647
imp 11331 89
all 11332
imp 11333 89
= 231 1045
imp 11335 89
all 11336
imp 11337 89
imp 235 11338
imp 11334 11339
spec 784 183 1666
spec 11340 1 11341
spec 241 17 1666
mp 11330 11342 11343
imp 9717 235
spec 11345 1 1666
mp 1375 11346 1666
mp 235 11344 11347
subst 235 1376 5 11326 11348
intro 11349
mp 1377 1666 1666
intro 11351
intro 11352
mp 1379 1666 11353
intro 11354
dne 11355
mp 1377 11350 11356
intro 11357
mp 1375 1666 1666
intro 11359
intro 11360
mp 1379 1666 11361
intro 11362
dne 11363
mp 1375 11358 11364
intro 11365
mp 1380 11366 1666
mp 656 1666 11367
intro 11368
gen 11369
mp 1382 11325 11370
intro 11371
dne 11372
intro 11373
gen 11374
intro 11375
gen 11376
mp 11306 11314 11377
mp 1389 11302 11378
intro 11379
imp 10876 89
= 127 1048
imp 11382 89
imp 3225 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
s 11002
= 7 11389
imp 11390 89
all 11391
imp 11392 89
* 1 11389
+ 11394 5
= 127 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11393 11400
imp 11401 89
imp 11402 89
all 11403
= 353 735
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 733 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
all 11414
spec 830 5 1666
spec 11415 1 11416
spec 828 127 11417
= 142 10988
imp 11419 89
imp 10051 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
spec 11423 1 1666
= 142 716
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 714 11431
imp 11432 89
= 516 735
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 733 11438
imp 11439 89
= 516 754
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 752 11445
imp 11446 89
imp 11440 11447
imp 1485 11448
all 11449
all 11450
= 184 1490
imp 11452 89
all 11453
imp 11454 89
+ 1495 17
= 142 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11455 11461
imp 11462 89
imp 11463 89
imp 11451 11464
imp 11465 89
imp 11466 89
imp 11433 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
spec 3223 17 1666
s 2527
= 591 11474
imp 11475 89
all 11476
imp 11477 89
* 1 11474
+ 11479 51
= 127 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11478 11485
imp 11486 89
* 746 142
s 11488
= 745 11489
imp 11490 89
all 11491
imp 11492 89
* 1 11489
+ 11494 743
= 353 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 11493 11500
imp 11501 89
imp 1220 11502
imp 1345 11503
all 11504
all 11505
imp 11506 11403
imp 11507 89
imp 11508 89
imp 11487 11509
imp 11510 89
spec 11470 5 1666
mp 11487 1666 1666
= 1142 9793
imp 11514 89
all 11515
imp 11516 89
= 7 871
imp 11518 89
all 11519
imp 11520 89
* 1 871
+ 11522 5
= 516 11523
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 11521 11528
imp 11529 89
+ 10103 1
* 11144 353
s 11532
= 11531 11533
imp 11534 89
all 11535
imp 11536 89
* 1 11533
+ 11538 10102
= 516 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 11537 11544
imp 11545 89
imp 11530 11546
imp 11517 11547
* 746 516
s 11549
= 745 11550
imp 11551 89
all 11552
imp 11553 89
* 1 11550
+ 11555 743
= 1001 11556
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 11554 11561
imp 11562 89
imp 1010 11563
imp 10956 11564
all 11565
spec 11566 5 1666
spec 11548 1 11567
+ 1001 1
= 11569 3198
imp 11570 89
all 11571
imp 11572 89
= 1142 1167
imp 11574 89
all 11575
imp 11576 89
+ 1167 1
= 11578 5
imp 11579 89
all 11580
imp 11581 89
imp 11582 1696
imp 11577 11583
= 648 17
imp 11585 89
all 11586
imp 11587 89
imp 123 1711
imp 11588 11589
all 11590
spec 140 6 1666
spec 11591 516 11592
spec 11584 1246 11593
mp 1345 11594 1666
spec 117 516 1666
mp 11573 11595 11596
mp 10767 11568 11597
mp 1220 11598 1666
intro 11599
intro 11600
gen 11601
gen 11602
mp 11506 1666 11603
mp 11402 11604 1666
intro 11605
mp 11508 11513 11606
intro 11607
mp 11511 11512 11608
intro 11609
mp 11472 11473 11610
intro 11611
mp 3225 1666 11612
+ 1350 1
* 10771 17
s 11615
= 11614 11616
imp 11617 89
all 11618
imp 11619 89
* 1 11616
+ 11621 1349
= 127 11622
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 11620 11627
imp 11628 89
= 648 11616
imp 11630 89
all 11631
imp 11632 89
+ 11621 142
= 127 11634
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 11633 11639
imp 11640 89
* 10884 127
s 11642
= 1756 11643
imp 11644 89
all 11645
imp 11646 89
* 1 11643
+ 11648 353
= 142 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11647 11654
imp 11655 89
= 7 11643
imp 11657 89
all 11658
imp 11659 89
+ 11648 5
= 142 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11660 11666
imp 11667 89
imp 11668 11001
imp 11656 11669
* 10960 142
s 11671
= 184 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 17
= 353 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
= 7 11672
imp 11686 89
all 11687
imp 11688 89
+ 11677 5
= 353 11690
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11689 11695
imp 11696 89
imp 11697 119
imp 11685 11698
all 11699
= 184 871
imp 11701 89
all 11702
imp 11703 89
+ 11522 17
= 516 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11704 11710
imp 11711 89
imp 11530 119
imp 11712 11713
all 11714
all 11715
= 1001 945
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 943 11721
imp 11722 89
= 1001 1094
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 1093 11728
imp 11729 89
imp 11730 119
imp 11723 11731
all 11732
all 11733
all 11734
spec 1107 17 1666
spec 11735 5 11736
spec 11716 647 11737
spec 11700 127 11738
spec 11670 1048 11739
mp 11641 11740 1666
= 1756 1040
imp 11742 89
all 11743
imp 11744 89
+ 1246 1
= 11746 1246
imp 11747 89
all 11748
imp 11749 89
* 1246 127
s 11751
= 7 11752
imp 11753 89
all 11754
imp 11755 89
* 1 11752
+ 11757 5
= 142 11758
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 11756 11763
imp 11764 89
+ 1490 1
= 11766 11643
imp 11767 89
all 11768
imp 11769 89
+ 11648 1489
= 142 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11770 11776
imp 11777 89
imp 11765 11778
imp 11750 11779
imp 10767 11503
all 11781
spec 11782 142 1666
spec 11780 1 11783
spec 107 647 1666
mp 11745 11784 11785
mp 11402 11786 1666
mp 11629 11741 11787
mp 11382 11613 11788
intro 11789
mp 11385 11426 11790
intro 11791
mp 11425 1666 11792
intro 11793
gen 11794
mp 11404 11418 11795
intro 11796
dne 11797
intro 11798
mp 1329 1666 1666
intro 11800
intro 11801
mp 1331 1666 11802
intro 11803
dne 11804
mp 1329 11799 11805
intro 11806
mp 1253 1666 1666
intro 11808
intro 11809
mp 1331 1666 11810
intro 11811
dne 11812
mp 1253 11807 11813
intro 11814
mp 1332 1666 1666
intro 11816
intro 11817
mp 1334 1666 11818
intro 11819
dne 11820
mp 1332 11815 11821
intro 11822
mp 723 1666 1666
intro 11824
intro 11825
mp 1334 1666 11826
intro 11827
dne 11828
mp 723 11823 11829
intro 11830
mp 1335 11831 1666
mp 11388 1666 11832
intro 11833
gen 11834
mp 1337 1666 11835
intro 11836
dne 11837
mp 11381 1666 11838
intro 11839
gen 11840
mp 1340 1666 11841
intro 11842
dne 11843
intro 11844
gen 11845
gen 11846
mp 1386 11380 11847
intro 11848
= 5 51
= 648 11474
imp 11851 89
all 11852
imp 11853 89
+ 11479 142
= 127 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11854 11860
imp 11861 89
= 7 11474
imp 11863 89
all 11864
imp 11865 89
+ 11479 5
= 127 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11866 11872
imp 11873 89
= 127 1
imp 11874 11875
imp 11862 11876
s 2946
= 184 11878
imp 11879 89
all 11880
imp 11881 89
* 1 11878
+ 11883 17
= 142 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11882 11889
imp 11890 89
= 7 11878
imp 11892 89
all 11893
imp 11894 89
+ 11883 5
= 142 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
imp 11903 119
imp 11891 11904
all 11905
= 516 945
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 943 11911
imp 11912 89
= 516 1094
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 1093 11918
imp 11919 89
imp 11920 119
imp 11913 11921
all 11922
all 11923
all 11924
spec 1107 5 1666
spec 11925 1 11926
spec 1105 0 11927
spec 11906 17 11928
spec 11877 51 11929
mp 1303 11930 1666
mp 723 11931 1666
intro 11932
mp 1303 1666 1666
intro 11934
intro 11935
mp 1305 1666 11936
intro 11937
dne 11938
mp 1303 11933 11939
intro 11940
mp 765 1666 1666
intro 11942
intro 11943
mp 1305 1666 11944
intro 11945
dne 11946
mp 765 11941 11947
intro 11948
mp 1306 1666 1666
intro 11950
intro 11951
mp 1308 1666 11952
intro 11953
dne 11954
mp 1306 11949 11955
intro 11956
mp 1308 1666 11826
intro 11958
dne 11959
mp 723 11957 11960
intro 11961
mp 1309 11962 1666
mp 3845 1666 11963
intro 11964
gen 11965
mp 1311 1666 11966
intro 11967
dne 11968
mp 11850 1666 11969
intro 11970
gen 11971
mp 1314 1666 11972
intro 11973
dne 11974
intro 11975
gen 11976
mp 1317 11849 11977
intro 11978
imp 1341 89
all 11980
imp 11981 89
imp 1290 11982
all 11983
imp 1315 89
all 11985
imp 11986 89
ind 1290
spec 11985 51 1666
mp 777 11989 1666
intro 11990
mp 11987 11988 11991
imp 10822 89
all 11993
imp 11994 89
spec 11993 58 1666
* 1040 127
s 11997
+ 11998 1
= 11999 10773
imp 12000 89
all 12001
imp 12002 89
+ 10778 11997
= 17 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12003 12009
imp 12010 89
imp 12011 89
imp 10770 12012
imp 12013 89
imp 12014 89
imp 723 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 1375 12023
spec 1286 5 1666
spec 12024 1 12025
mp 1245 12026 1666
mp 1284 11996 12027
intro 12028
mp 11995 1666 12029
intro 12030
gen 12031
mp 1289 1666 12032
intro 12033
dne 12034
intro 12035
gen 12036
mp 11984 11992 12037
mp 1291 11979 12038
intro 12039
* 1040 142
s 12041
+ 12042 1
= 12043 10773
imp 12044 89
all 12045
imp 12046 89
+ 10778 12041
= 17 12048
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 12047 12053
imp 12054 89
imp 12055 89
imp 10770 12056
imp 12057 89
imp 12058 89
imp 723 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
* 1246 353
s 12068
+ 12069 1
= 12070 10886
imp 12071 89
all 12072
imp 12073 89
+ 10891 12068
= 17 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
imp 12074 12080
imp 12081 89
imp 12082 89
imp 10883 12083
imp 12084 89
imp 12085 89
imp 723 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
= 7 868
imp 12095 89
all 12096
imp 12097 89
* 1 868
+ 12099 5
= 516 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 12098 12105
imp 12106 89
imp 12107 742
imp 10880 12108
all 12109
all 12110
imp 12111 89
imp 12082 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 1010 742
imp 10956 12120
all 12121
all 12122
imp 12123 89
imp 10975 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
* 243 17
= 1200 1169
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 1166 12138
imp 12139 89
imp 12140 742
imp 1160 12141
all 12142
all 12143
imp 12144 89
imp 1156 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
all 12153
all 12154
spec 1192 5 1666
spec 12155 1 12156
spec 1190 243 12157
spec 12132 12133 12158
* 3198 516
s 12160
+ 12161 1
= 12162 10962
imp 12163 89
all 12164
imp 12165 89
+ 10967 12160
= 17 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 12166 12172
imp 12173 89
imp 12174 89
imp 10959 12175
imp 12176 89
imp 12177 89
imp 723 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
s 5183
= 184 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 762
all 12192
all 12193
* 9793 1001
s 12195
+ 12196 1
s 9793
* 12198 5
s 12199
= 12197 12200
imp 12201 89
all 12202
imp 12203 89
* 1 12200
+ 12205 12195
= 17 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12204 12211
imp 12212 89
imp 12213 89
imp 12194 12214
imp 12215 89
imp 12216 89
imp 723 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
= 127 716
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 714 12230
imp 12231 89
= 353 754
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 752 12237
imp 12238 89
imp 11411 12239
imp 10956 12240
all 12241
all 12242
= 127 12167
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12166 12248
imp 12249 89
imp 12250 89
imp 12243 12251
imp 12252 89
imp 12253 89
imp 12232 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
spec 12223 5 1666
spec 12257 1 1666
= 591 11878
imp 12262 89
all 12263
imp 12264 89
+ 11883 51
= 142 12266
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12265 12271
imp 12272 89
= 231 1246
imp 12274 89
all 12275
imp 12276 89
= 231 3198
imp 12278 89
all 12279
imp 12280 89
* 51 142
s 12282
= 7 12283
imp 12284 89
all 12285
imp 12286 89
* 1 12283
+ 12288 5
= 353 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12287 12294
imp 12295 89
imp 12296 11874
imp 12281 12297
spec 12110 0 1666
spec 12298 51 12299
spec 241 353 1666
mp 12277 12300 12301
mp 12273 12302 1666
mp 723 1666 12303
= 5 1001
imp 12305 89
* 746 353
s 12307
= 745 12308
imp 12309 89
all 12310
imp 12311 89
* 1 12308
+ 12313 743
= 516 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 12312 12319
imp 12320 89
+ 746 1
= 12322 9793
imp 12323 89
all 12324
imp 12325 89
+ 11144 1
= 12327 9836
imp 12328 89
all 12329
imp 12330 89
* 11144 516
s 12332
= 7 12333
imp 12334 89
all 12335
imp 12336 89
* 1 12333
+ 12338 5
= 1001 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12337 12344
imp 12345 89
* 11144 142
s 12347
= 7 12348
imp 12349 89
all 12350
imp 12351 89
* 1 12348
+ 12353 5
= 353 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12352 12359
imp 12360 89
imp 12346 12361
imp 12331 12362
imp 1176 12107
imp 12191 12364
all 12365
spec 12366 6 1666
spec 12363 58 12367
= 12327 6
imp 12369 89
all 12370
imp 12371 89
imp 1696 12372
spec 190 6 1666
spec 12373 1001 12374
mp 1485 12375 1666
mp 12326 12368 12376
= 1142 1200
imp 12378 89
all 12379
imp 12380 89
* 243 516
s 12382
= 7 12383
imp 12384 89
all 12385
imp 12386 89
* 1 12383
+ 12388 5
= 1001 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12387 12394
imp 12395 89
= 11531 12333
imp 12397 89
all 12398
imp 12399 89
+ 12338 10102
= 1001 12401
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 12400 12406
imp 12407 89
imp 12396 12408
imp 12381 12409
* 746 1001
s 12411
= 745 12412
imp 12413 89
all 12414
imp 12415 89
* 1 12412
+ 12417 743
= 1167 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12416 12423
imp 12424 89
imp 1176 12425
imp 9789 12426
all 12427
spec 12428 5 1666
spec 12410 1 12429
mp 1485 12430 1666
all 12366
s 9828
= 184 12433
imp 12434 89
all 12435
imp 12436 89
imp 12437 1210
all 12438
all 12439
= 1142 9836
imp 12441 89
all 12442
imp 12443 89
imp 1101 12396
imp 12444 12445
imp 12440 12446
s 10052
= 184 12448
imp 12449 89
all 12450
imp 12451 89
* 183 1200
s 12453
= 7 12454
imp 12455 89
all 12456
imp 12457 89
* 1 12454
+ 12459 5
= 5183 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12458 12465
imp 12466 89
imp 12467 1176
imp 12452 12468
all 12469
all 12470
imp 12107 1176
imp 12191 12472
imp 12471 12473
all 12474
* 183 5183
s 12476
= 7 12477
imp 12478 89
all 12479
imp 12480 89
* 1 12477
+ 12482 5
= 9828 12483
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
imp 12481 12488
imp 12489 89
imp 12490 1209
imp 994 12491
all 12492
all 12493
imp 1010 1209
imp 456 12495
imp 12494 12496
all 12497
all 12498
* 183 9828
s 12500
= 7 12501
imp 12502 89
all 12503
imp 12504 89
* 1 12501
+ 12506 5
= 10052 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 12505 12512
imp 12513 89
= 5183 1003
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
imp 1000 12519
imp 12520 89
imp 12514 12521
imp 994 12522
all 12523
all 12524
= 1167 1120
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 1118 12530
imp 12531 89
imp 12532 12467
imp 456 12533
imp 12525 12534
all 12535
all 12536
all 12537
* 183 10052
s 12539
= 7 12540
imp 12541 89
all 12542
imp 12543 89
v n13
* 1 12540
+ 12546 5
= 12545 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12544 12552
imp 12553 89
imp 12554 1010
imp 994 12555
all 12556
all 12557
imp 1220 12490
imp 456 12559
imp 12558 12560
all 12561
all 12562
all 12563
all 12564
v n14
= 12566 1202
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 1199 12571
imp 12572 89
imp 12573 1010
imp 994 12574
all 12575
all 12576
= 10052 1003
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
imp 1000 12582
imp 12583 89
imp 1220 12584
imp 456 12585
imp 12577 12586
all 12587
all 12588
all 12589
all 12590
all 12591
spec 1229 353 1666
spec 12592 142 12593
spec 12565 127 12594
spec 12538 17 12595
spec 12499 3198 12596
spec 12475 5 12597
spec 12447 1 12598
mp 12432 12599 1666
mp 10880 12600 1666
mp 742 12601 1666
mp 12107 12431 12602
mp 12321 12377 12603
intro 12604
= 25 1167
imp 12606 89
all 12607
imp 12608 89
imp 10231 89
imp 12610 1696
imp 136 12611
spec 225 5 1666
spec 12612 1001 12613
spec 3748 1001 3749
mp 10880 12615 1666
mp 12609 12614 12616
mp 12306 12617 1666
mp 1485 12605 12618
mp 761 1666 12619
intro 12620
* 6 17
s 12622
+ 12623 1
s 6
* 12625 142
s 12626
= 12624 12627
imp 12628 89
all 12629
imp 12630 89
* 1 12627
+ 12632 12622
= 353 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12631 12638
imp 12639 89
subst 10527 5 1001 1666 10529
+ 9838 1
s 9836
* 12643 142
s 12644
= 12642 12645
imp 12646 89
all 12647
imp 12648 89
* 1 12645
+ 12650 9837
= 353 12651
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 12649 12656
imp 12657 89
* 9793 127
s 12659
= 7 12660
imp 12661 89
all 12662
imp 12663 89
* 1 12660
+ 12665 5
= 142 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 12664 12671
imp 12672 89
+ 3198 1
= 12674 12660
imp 12675 89
all 12676
imp 12677 89
+ 12665 1001
= 142 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 12678 12684
imp 12685 89
+ 9793 1
* 9836 142
s 12688
= 12687 12689
imp 12690 89
all 12691
imp 12692 89
* 1 12689
+ 12694 1167
= 353 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 12693 12700
imp 12701 89
= 7 12689
imp 12703 89
all 12704
imp 12705 89
+ 12694 5
= 353 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 12706 12712
imp 12713 89
= 1001 1
imp 12714 12715
imp 12702 12716
* 12187 353
s 12718
= 184 12719
imp 12720 89
all 12721
imp 12722 89
* 1 12719
+ 12724 17
= 516 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12723 12730
imp 12731 89
= 7 12719
imp 12733 89
all 12734
imp 12735 89
+ 12724 5
= 516 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12736 12742
imp 12743 89
imp 12744 119
imp 12732 12745
all 12746
= 184 12383
imp 12748 89
all 12749
imp 12750 89
+ 12388 17
= 1001 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12751 12757
imp 12758 89
imp 12396 119
imp 12759 12760
all 12761
all 12762
= 1167 945
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 943 12768
imp 12769 89
= 1167 1094
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 1093 12775
imp 12776 89
imp 12777 119
imp 12770 12778
all 12779
all 12780
all 12781
spec 1107 127 1666
spec 12782 17 12783
spec 12763 1001 12784
spec 12747 516 12785
spec 12717 1 12786
* 9793 353
s 12788
= 12674 12789
imp 12790 89
all 12791
imp 12792 89
* 1 12789
+ 12794 1001
= 516 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12793 12800
imp 12801 89
= 12687 9793
imp 12803 89
all 12804
imp 12805 89
+ 9836 1
= 12807 9836
imp 12808 89
all 12809
imp 12810 89
* 9836 516
s 12812
= 7 12813
imp 12814 89
all 12815
imp 12816 89
* 1 12813
+ 12818 5
= 1001 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 12817 12824
imp 12825 89
imp 12826 12714
imp 12811 12827
spec 12366 1001 1666
spec 12828 516 12829
spec 107 3198 1666
mp 12806 12830 12831
mp 12802 12832 1666
mp 12686 12787 12833
= 184 908
imp 12835 89
all 12836
imp 12837 89
* 1 908
+ 12839 17
= 353 12840
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 12838 12845
imp 12846 89
subst 12847 5 1001 1666 1666
mp 12673 12834 12848
subst 12658 516 1 12849 1666
subst 12640 1001 5 12641 12850
mp 761 1666 12851
intro 12852
mp 12306 12621 12853
intro 12854
dne 12855
intro 12856
intro 12857
gen 12858
gen 12859
mp 10883 1666 12860
mp 12082 12861 1666
intro 12862
mp 12085 12304 12863
intro 12864
mp 12088 12261 12865
intro 12866
mp 12259 12260 12867
intro 12868
intro 12869
mp 12111 1666 1666
intro 12871
intro 12872
mp 12113 1666 12873
intro 12874
dne 12875
mp 12111 12870 12876
intro 12877
mp 12082 1666 1666
intro 12879
intro 12880
mp 12113 1666 12881
intro 12882
dne 12883
mp 12082 12878 12884
intro 12885
mp 12114 12886 1666
mp 12225 1666 12887
intro 12888
gen 12889
mp 12116 1666 12890
intro 12891
dne 12892
mp 12186 1666 12893
intro 12894
gen 12895
mp 12119 12159 12896
intro 12897
dne 12898
intro 12899
mp 1156 1666 1666
intro 12901
intro 12902
mp 1235 1666 12903
intro 12904
dne 12905
mp 1156 12900 12906
intro 12907
mp 1233 1666 1666
intro 12909
intro 12910
mp 1235 1666 12911
intro 12912
dne 12913
mp 1233 12908 12914
intro 12915
mp 1236 1666 1666
intro 12917
intro 12918
mp 1238 1666 12919
intro 12920
dne 12921
mp 1236 12916 12922
intro 12923
mp 1238 1666 11826
intro 12925
dne 12926
mp 723 12924 12927
intro 12928
mp 1239 12929 1666
mp 12094 1666 12930
intro 12931
gen 12932
mp 1241 1666 12933
intro 12934
dne 12935
mp 12067 1666 12936
intro 12937
gen 12938
mp 1244 1666 12939
intro 12940
dne 12941
intro 12942
gen 12943
gen 12944
mp 1287 12040 12945
intro 12946
* 243 1001
s 12948
= 7 12949
imp 12950 89
all 12951
imp 12952 89
* 1 12949
+ 12954 5
= 1167 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 12953 12960
imp 12961 89
imp 12962 89
all 12963
imp 1209 89
all 12965
imp 12966 89
= 5183 735
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 733 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
all 12977
spec 830 516 1666
spec 12978 353 12979
spec 12967 5 12980
= 184 12949
imp 12982 89
all 12983
imp 12984 89
+ 12954 17
= 1167 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12985 12991
imp 12992 89
* 647 1167
s 12994
= 7 12995
imp 12996 89
all 12997
imp 12998 89
* 1 12995
+ 13000 5
= 1200 13001
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 12999 13006
imp 13007 89
* 647 516
s 13009
= 184 13010
imp 13011 89
all 13012
imp 13013 89
* 1 13010
+ 13015 17
= 1001 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
imp 13014 13021
imp 13022 89
= 7 13010
imp 13024 89
all 13025
imp 13026 89
+ 13015 5
= 1001 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 13027 13033
imp 13034 89
imp 13035 119
imp 13023 13036
* 1040 1001
s 13038
= 184 13039
imp 13040 89
all 13041
imp 13042 89
* 1 13039
+ 13044 17
= 1167 13045
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 13043 13050
imp 13051 89
= 7 13039
imp 13053 89
all 13054
imp 13055 89
+ 13044 5
= 1167 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13056 13062
imp 13063 89
imp 13064 119
imp 13052 13065
all 13066
* 243 1167
s 13068
= 184 13069
imp 13070 89
all 13071
imp 13072 89
* 1 13069
+ 13074 17
= 1200 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13073 13080
imp 13081 89
= 7 13069
imp 13083 89
all 13084
imp 13085 89
+ 13074 5
= 1200 13087
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 13086 13092
imp 13093 89
imp 13094 119
imp 13082 13095
all 13096
all 13097
= 5183 945
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 943 13103
imp 13104 89
= 5183 1094
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 1093 13110
imp 13111 89
imp 13112 119
imp 13105 13113
all 13114
all 13115
all 13116
spec 1107 353 1666
spec 13117 142 13118
spec 13098 17 13119
spec 13067 1 13120
spec 13037 5 13121
= 1142 142
imp 13123 89
all 13124
imp 13125 89
= 648 353
imp 13127 89
all 13128
imp 13129 89
imp 13008 13035
imp 13130 13131
imp 1160 12468
all 13133
spec 13134 17 1666
spec 13132 1 13135
mp 13126 13136 1666
mp 12962 13137 1666
mp 11530 13122 13138
mp 11712 13139 1666
subst 13008 1 5 13140 1666
mp 12993 1666 13141
intro 13142
gen 13143
mp 12964 12981 13144
intro 13145
dne 13146
intro 13147
intro 13148
intro 13149
gen 13150
gen 13151
gen 13152
gen 13153
gen 13154
gen 13155
gen 13156
mp 1230 12947 13157
intro 13158
imp 855 599
imp 235 13160
all 13161
+ 353 17
+ 13163 1
= 13164 5
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13162 13169
imp 13170 89
imp 13171 89
imp 235 13172
imp 13173 89
imp 13174 89
all 13175
+ 516 127
+ 13177 1
= 13178 5
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 800 13183
imp 13184 89
imp 13185 89
imp 235 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
spec 810 128 1666
spec 13191 5 13192
imp 1209 742
imp 1345 13194
all 13195
all 13196
imp 13197 89
imp 1421 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 1176 1127
imp 1160 13207
all 13208
all 13209
imp 13210 89
all 13211
= 8 353
imp 13213 89
all 13214
imp 13215 89
imp 13216 599
imp 235 13217
all 13218
+ 516 1
= 13220 5
imp 13221 89
all 13222
imp 13223 89
imp 1209 1127
imp 1345 13225
all 13226
all 13227
imp 13228 89
all 13229
imp 13230 89
imp 13224 13231
imp 13219 13232
imp 235 13233
= 11569 5
imp 13235 89
all 13236
imp 13237 89
imp 12467 1127
imp 994 13239
all 13240
all 13241
imp 13242 89
all 13243
imp 13244 89
imp 13238 13245
imp 800 13246
imp 235 13247
all 13248
= 9828 1003
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
imp 1000 13254
imp 13255 89
imp 13256 1127
imp 994 13257
all 13258
all 13259
imp 13260 89
all 13261
imp 13262 89
imp 11582 13263
imp 800 13264
imp 235 13265
all 13266
all 13267
spec 1140 142 1666
spec 13268 127 13269
spec 13249 17 13270
spec 13234 1 13271
mp 235 13272 1666
mp 13162 13273 1666
= 9823 13163
imp 13275 89
all 13276
imp 13277 89
= 13220 13177
imp 13279 89
all 13280
imp 13281 89
imp 13182 13224
imp 13282 13283
= 11569 17
imp 13285 89
all 13286
imp 13287 89
imp 123 13238
imp 13288 13289
all 13290
spec 140 142 1666
spec 13291 10580 13292
spec 13284 1 13293
= 10580 10580
spec 13276 5 1666
refl 10580
law 13297
mp 13295 13296 13298
intro 13299
mp 13278 13294 13300
mp 13168 13301 1666
mp 9827 13274 13302
imp 12467 742
imp 1485 13304
all 13305
all 13306
imp 13307 89
imp 3178 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
= 648 11998
imp 13317 89
all 13318
imp 13319 89
* 1 11998
+ 13321 142
= 5 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 13320 13327
imp 13328 89
= 142 12100
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 12098 13334
imp 13335 89
= 127 12100
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 12098 13341
imp 13342 89
imp 13336 13343
imp 1345 13344
all 13345
all 13346
imp 13347 89
imp 13329 13348
imp 13349 89
imp 13350 89
all 13351
imp 13216 903
imp 235 13353
all 13354
= 8 516
imp 13356 89
all 13357
imp 13358 89
imp 13359 980
imp 235 13360
all 13361
* 1246 142
s 13363
= 184 13364
imp 13365 89
all 13366
imp 13367 89
* 1 13364
+ 13369 17
= 5 13370
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 13368 13375
imp 13376 89
= 353 1003
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 1000 13382
imp 13383 89
imp 13384 1017
imp 1485 13385
all 13386
all 13387
imp 13388 89
imp 13377 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 797 13394
imp 13362 13395
imp 976 13396
imp 797 859
imp 235 13398
all 13399
= 5 11705
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 11704 13405
imp 13406 89
= 516 1169
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 1166 13412
imp 13413 89
= 127 1169
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 1166 13419
imp 13420 89
imp 13414 13421
imp 994 13422
all 13423
all 13424
imp 13425 89
imp 13407 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 855 13431
imp 13400 13432
imp 851 13433
all 13434
spec 1033 1 1666
spec 1032 5 13436
spec 13435 127 13437
spec 13397 17 13438
mp 656 13439 1666
mp 13355 13440 1666
= 13178 17
imp 13442 89
all 13443
imp 13444 89
= 128 13177
imp 13446 89
all 13447
imp 13448 89
+ 1001 142
= 143 13450
imp 13451 89
all 13452
imp 13453 89
+ 13450 1
= 13455 5
imp 13456 89
all 13457
imp 13458 89
imp 13459 1112
imp 13454 13460
= 9823 17
imp 13462 89
all 13463
imp 13464 89
imp 123 9827
imp 13465 13466
all 13467
spec 140 17 1666
spec 13468 13163 13469
spec 13461 5 13470
+ 17 353
= 13472 13163
spec 13447 353 1666
+ 1 127
= 128 13475
spec 15 17 1666
spec 13476 353 13477
mp 13473 13474 13478
intro 13479
mp 13449 13471 13480
mp 13445 13481 1666
mp 132 13441 13482
= 11746 3200
imp 13484 89
all 13485
imp 13486 89
+ 3205 516
= 17 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13487 13493
imp 13494 89
imp 12490 742
imp 3194 13496
all 13497
all 13498
imp 13499 89
imp 13495 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
spec 13506 1 1666
imp 1209 13343
imp 1345 13510
all 13511
all 13512
imp 13513 89
imp 13329 13514
imp 13515 89
spec 13311 17 1666
mp 13329 1666 1666
= 353 12389
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 12387 13523
imp 13524 89
= 142 12389
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 12387 13530
imp 13531 89
imp 13525 13532
imp 11577 13533
= 353 1169
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 1166 13539
imp 13540 89
imp 13414 13541
imp 3194 13542
all 13543
spec 13544 5 1666
spec 13534 1 13545
mp 1345 13546 1666
* 243 1200
s 13548
= 7 13549
imp 13550 89
all 13551
imp 13552 89
* 1 13549
+ 13554 5
= 5183 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13553 13560
imp 13561 89
imp 13562 13525
imp 11577 13563
imp 12490 13414
imp 3194 13565
all 13566
spec 13567 5 1666
spec 13564 1 13568
mp 1345 13569 1666
mp 1209 13570 1666
mp 13336 13547 13571
intro 13572
intro 13573
gen 13574
gen 13575
mp 13513 13518 13576
intro 13577
mp 13516 13517 13578
intro 13579
mp 13313 13509 13580
intro 13581
intro 13582
mp 13347 1666 1666
intro 13584
intro 13585
mp 13349 1666 13586
intro 13587
dne 13588
mp 13347 13583 13589
intro 13590
intro 13518
intro 13592
mp 13349 1666 13593
intro 13594
dne 13595
mp 13329 13591 13596
intro 13597
mp 13350 13598 1666
mp 13508 1666 13599
intro 13600
gen 13601
mp 13352 13483 13602
intro 13603
dne 13604
mp 13316 1666 13605
intro 13606
gen 13607
mp 13212 13303 13608
intro 13609
dne 13610
intro 13611
mp 13168 1666 1666
intro 13613
intro 13614
mp 13170 1666 13615
intro 13616
dne 13617
mp 13168 13612 13618
intro 13619
mp 13162 1666 1666
intro 13621
intro 13622
mp 13170 1666 13623
intro 13624
dne 13625
mp 13162 13620 13626
intro 13627
mp 13171 1666 1666
intro 13629
intro 13630
mp 13173 1666 13631
intro 13632
dne 13633
mp 13171 13628 13634
intro 13635
mp 235 1666 1666
intro 13637
intro 13638
mp 13173 1666 13639
intro 13640
dne 13641
mp 235 13636 13642
intro 13643
mp 13174 13644 1666
mp 13206 1666 13645
intro 13646
gen 13647
mp 13176 13193 13648
intro 13649
dne 13650
gen 13651
gen 13652
gen 13653
gen 13654
mp 1193 13159 13655
intro 13656
= 184 142
imp 13658 89
all 13659
imp 13660 89
imp 1176 13343
imp 13661 13662
all 13663
all 13664
imp 13665 89
all 13666
imp 13667 89
imp 797 13668
all 13669
= 25 17
imp 13671 89
all 13672
imp 13673 89
spec 13669 5 1666
spec 107 5 1666
mp 13674 13675 13676
intro 13677
= 184 647
imp 13679 89
all 13680
imp 13681 89
imp 13682 13662
all 13683
all 13684
imp 13685 89
all 13686
imp 13687 89
imp 265 13688
imp 13669 13689
all 13690
= 2 17
imp 13692 89
all 13693
imp 13694 89
imp 727 1128
all 13696
all 13697
imp 13698 89
all 13699
imp 13700 89
imp 13695 13701
ind 13669
= 0 735
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 733 13708
imp 13709 89
imp 12107 13710
imp 727 13711
all 13712
all 13713
spec 13699 0 1666
= 184 17
imp 13716 89
all 13717
imp 13718 89
spec 196 5 1666
= 1142 0
imp 13721 89
all 13722
imp 13723 89
imp 112 1696
imp 13724 13725
spec 11591 0 11592
spec 13726 5 13727
mp 727 13728 1666
spec 112 5 1666
mp 13695 13729 13730
mp 13719 13720 13731
intro 13732
dne 13733
intro 13734
intro 13735
gen 13736
gen 13737
mp 13714 13715 13738
intro 13739
intro 13740
mp 13702 13703 13741
mp 797 1666 1666
imp 1209 1017
imp 11140 13744
all 13745
all 13746
imp 13747 89
all 13748
imp 13749 89
imp 12396 89
all 13751
imp 1176 89
all 13753
imp 13754 89
= 1200 735
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 733 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
all 13765
spec 830 353 1666
spec 13766 142 13767
spec 13755 5 13768
imp 12467 13421
imp 1250 13770
all 13771
all 13772
imp 13773 89
all 13774
imp 13775 89
* 647 353
s 13777
= 184 13778
imp 13779 89
all 13780
imp 13781 89
* 1 13778
+ 13783 17
= 5 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13782 13789
imp 13790 89
imp 13541 13421
imp 1160 13792
all 13793
all 13794
imp 13795 89
imp 13791 13796
imp 13797 89
imp 13798 89
all 13799
= 59 516
imp 13801 89
all 13802
imp 13803 89
imp 13216 13804
imp 235 13805
all 13806
* 1040 516
s 13808
= 184 13809
imp 13810 89
all 13811
imp 13812 89
* 1 13809
+ 13814 17
= 5 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13813 13820
imp 13821 89
= 516 1202
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
imp 1199 13827
imp 13828 89
= 127 1202
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 1199 13834
imp 13835 89
imp 13829 13836
imp 1345 13837
all 13838
all 13839
imp 13840 89
imp 13822 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13216 13846
imp 13807 13847
imp 9752 13848
= 231 516
imp 13850 89
all 13851
imp 13852 89
= 59 1001
imp 13854 89
all 13855
imp 13856 89
imp 797 13857
imp 235 13858
all 13859
= 5 12986
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 12985 13865
imp 13866 89
= 1001 12460
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 12458 13872
imp 13873 89
= 127 12460
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 12458 13879
imp 13880 89
imp 13874 13881
imp 994 13882
all 13883
all 13884
imp 13885 89
imp 13867 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13359 13891
imp 13860 13892
imp 13853 13893
all 13894
= 1167 1003
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 1000 13900
imp 13901 89
imp 13902 1017
imp 994 13903
all 13904
all 13905
imp 13906 89
imp 990 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 797 13912
imp 983 13913
imp 976 13914
all 13915
all 13916
spec 1033 5 1666
spec 13917 127 13918
spec 13895 17 13919
spec 13849 1 13920
mp 851 13921 1666
= 8 1001
imp 13923 89
all 13924
imp 13925 89
imp 13926 13804
imp 235 13927
spec 13928 1 1666
mp 235 13929 1666
= 143 516
imp 13931 89
all 13932
imp 13933 89
= 25 353
imp 13935 89
all 13936
imp 13937 89
imp 9827 123
imp 13938 13939
spec 140 1 1666
spec 139 127 13941
spec 13940 353 13942
mp 855 13943 1666
mp 13934 13944 1666
mp 13359 13930 13945
intro 13946
intro 13947
gen 13948
mp 862 13922 13949
= 11569 142
imp 13951 89
all 13952
imp 13953 89
imp 11582 123
imp 12609 13955
spec 139 516 13941
spec 13956 127 13957
* 647 1001
s 13959
= 7 13960
imp 13961 89
all 13962
imp 13963 89
* 1 13960
+ 13965 5
= 1167 13966
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 13964 13971
imp 13972 89
= 8 1167
imp 13974 89
all 13975
imp 13976 89
imp 13973 13977
= 8 1200
imp 13979 89
all 13980
imp 13981 89
imp 1209 13982
all 13983
= 8 5183
imp 13985 89
all 13986
imp 13987 89
imp 12974 13988
all 13989
all 13990
spec 1038 516 1666
spec 13991 353 13992
spec 13984 17 13993
spec 13978 1 13994
mp 12396 13995 1666
mp 13926 13958 13996
mp 13954 13997 1666
mp 855 13950 13998
imp 12490 13836
imp 10767 14000
all 14001
all 14002
imp 14003 89
all 14004
imp 14005 89
spec 14004 1 1666
= 5 353
imp 14008 89
= 1142 1001
imp 14010 89
all 14011
imp 14012 89
= 516 13087
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 13086 14018
imp 14019 89
= 142 13087
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 13086 14025
imp 14026 89
imp 14020 14027
imp 14013 14028
= 353 12460
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
imp 12458 14034
imp 14035 89
imp 13874 14036
imp 1485 14037
all 14038
spec 14039 5 1666
spec 14029 1 14040
mp 1160 14041 1666
* 243 5183
s 14043
= 7 14044
imp 14045 89
all 14046
imp 14047 89
* 1 14044
+ 14049 5
= 9828 14050
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 14048 14055
imp 14056 89
imp 14057 14020
imp 14013 14058
imp 12514 13874
imp 1485 14060
all 14061
spec 14062 5 1666
spec 14059 1 14063
mp 1160 14064 1666
mp 12467 14065 1666
mp 13541 14042 14066
intro 14067
= 25 516
imp 14069 89
all 14070
imp 14071 89
spec 12612 353 12613
spec 3748 353 3749
mp 1250 14074 1666
mp 14072 14073 14075
mp 14009 14076 1666
mp 1160 14068 14077
mp 13421 1666 14078
intro 14079
* 6 1167
s 14081
= 184 14082
imp 14083 89
all 14084
imp 14085 89
* 1 14082
+ 14087 17
= 142 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14086 14093
imp 14094 89
subst 10527 5 353 1666 10529
* 1246 1200
s 14097
= 7 14098
imp 14099 89
all 14100
imp 14101 89
* 1 14098
+ 14103 5
= 5183 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 14102 14109
imp 14110 89
* 3198 1167
s 14112
= 7 14113
imp 14114 89
all 14115
imp 14116 89
* 1 14113
+ 14118 5
= 142 14119
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 14117 14124
imp 14125 89
= 648 14098
imp 14127 89
all 14128
imp 14129 89
+ 14103 142
= 5183 14131
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 14130 14136
imp 14137 89
* 3198 5183
s 14139
= 1756 14140
imp 14141 89
all 14142
imp 14143 89
* 1 14140
+ 14145 353
= 9828 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14144 14151
imp 14152 89
= 7 14140
imp 14154 89
all 14155
imp 14156 89
+ 14145 5
= 9828 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14157 14163
imp 14164 89
imp 14165 11001
imp 14153 14166
* 9793 9828
s 14168
= 184 14169
imp 14170 89
all 14171
imp 14172 89
* 1 14169
+ 14174 17
= 10052 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 14173 14180
imp 14181 89
= 7 14169
imp 14183 89
all 14184
imp 14185 89
+ 14174 5
= 10052 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 14186 14192
imp 14193 89
imp 14194 119
imp 14182 14195
all 14196
* 243 10052
s 14198
= 184 14199
imp 14200 89
all 14201
imp 14202 89
* 1 14199
+ 14204 17
= 12545 14205
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 14203 14210
imp 14211 89
= 7 14199
imp 14213 89
all 14214
imp 14215 89
+ 14204 5
= 12545 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14216 14222
imp 14223 89
imp 14224 119
imp 14212 14225
all 14226
all 14227
= 12566 945
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
imp 943 14233
imp 14234 89
= 12566 1094
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 1093 14240
imp 14241 89
imp 14242 119
imp 14235 14243
all 14244
all 14245
all 14246
spec 1107 1200 1666
spec 14247 1167 14248
spec 14228 353 14249
spec 14197 127 14250
spec 14167 1 14251
mp 14138 14252 1666
mp 14111 14253 1666
subst 14126 127 1 14254 1666
intro 14255
* 6 5183
s 14257
= 184 14258
imp 14259 89
all 14260
imp 14261 89
* 1 14258
+ 14263 17
= 9828 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14262 14269
imp 14270 89
= 1 516
refl 353
law 14273
subst 14272 353 5 14096 14274
subst 14271 5 353 14275 1666
mp 14111 14256 14276
subst 14095 353 5 14096 14277
mp 13421 1666 14278
intro 14279
mp 14009 14080 14280
intro 14281
dne 14282
intro 14283
intro 14284
gen 14285
gen 14286
mp 13773 14007 14287
intro 14288
intro 14289
mp 13795 1666 1666
intro 14291
intro 14292
mp 13797 1666 14293
intro 14294
dne 14295
mp 13795 14290 14296
intro 14297
mp 13791 1666 1666
intro 14299
intro 14300
mp 13797 1666 14301
intro 14302
dne 14303
mp 13791 14298 14304
intro 14305
mp 13798 14306 1666
mp 14006 1666 14307
intro 14308
gen 14309
mp 13800 13999 14310
intro 14311
dne 14312
mp 13776 1666 14313
intro 14314
gen 14315
mp 13752 13769 14316
intro 14317
dne 14318
mp 13750 1666 14319
intro 14320
gen 14321
mp 13667 13743 14322
intro 14323
dne 14324
intro 14325
= 25 183
imp 14327 89
all 14328
imp 14329 89
imp 201 123
imp 14330 14331
spec 139 208 13941
spec 14332 17 14333
spec 117 1 1666
mp 117 14334 14335
mp 265 14336 1666
mp 797 14326 14337
intro 14338
intro 14339
gen 14340
mp 13691 13742 14341
mp 13670 13678 14342
intro 14343
intro 14344
intro 14345
gen 14346
gen 14347
gen 14348
gen 14349
mp 1141 13657 14350
intro 14351
+ 953 5
= 14353 353
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
imp 1093 14358
imp 14359 89
+ 953 17
= 14361 353
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 943 14366
imp 14367 89
= 1142 13778
imp 14369 89
all 14370
imp 14371 89
* 13778 1
+ 14373 127
= 14374 516
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 14372 14379
imp 14380 89
= 7 13778
imp 14382 89
all 14383
imp 14384 89
+ 14373 5
= 14386 516
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14385 14391
imp 14392 89
imp 14393 10231
imp 14381 14394
* 13809 1
+ 14396 17
= 14397 1001
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 13813 14402
imp 14403 89
= 7 13809
imp 14405 89
all 14406
imp 14407 89
+ 14396 5
= 14409 1001
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14408 14414
imp 14415 89
imp 14416 119
imp 14404 14417
all 14418
= 1064 1167
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 1063 14424
imp 14425 89
= 249 1167
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 247 14431
imp 14432 89
imp 14433 119
imp 14426 14434
all 14435
all 14436
spec 1083 142 1666
spec 14437 728 14438
spec 14419 5 14439
spec 14395 1 14440
+ 13783 5
= 516 14442
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 14385 14447
imp 14448 89
imp 14449 14393
* 996 1
+ 14451 5
= 14452 1001
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 1000 14457
imp 14458 89
imp 1010 14459
all 14460
= 1167 735
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 733 14466
imp 14467 89
= 813 1167
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 733 14473
imp 14474 89
imp 14468 14475
all 14476
all 14477
spec 1088 142 1666
spec 14478 127 14479
spec 14461 17 14480
spec 14450 5 14481
mp 952 14482 1666
mp 14368 14441 14483
spec 14450 1 14481
mp 1101 14485 1666
mp 14360 14484 14486
intro 14487
intro 14488
gen 14489
gen 14490
gen 14491
gen 14492
gen 14493
mp 1108 14352 14494
intro 14495
mp 733 1666 1666
intro 14497
intro 14498
mp 741 1666 14499
intro 14500
dne 14501
mp 733 1666 14502
mp 739 1666 1666
intro 14504
intro 14505
mp 741 1666 14506
intro 14507
dne 14508
spec 14363 1 1666
* 911 5
+ 14511 17
= 14512 1
= 1 353
refl 142
law 14515
subst 14514 142 735 1666 14516
= 14512 42
= 953 944
spec 66 729 1666
spec 14519 1 14520
refl 813
law 14522
subst 14518 812 734 14521 14523
subst 14513 735 142 14517 14524
mp 814 14510 14525
intro 14526
mp 14365 1666 14527
intro 14528
gen 14529
mp 738 14509 14530
intro 14531
dne 14532
mp 817 14503 14533
intro 14534
intro 14535
gen 14536
gen 14537
gen 14538
gen 14539
mp 1089 14496 14540
intro 14541
imp 1050 89
all 14543
+ 1045 17
= 1046 14545
= 10459 13475
= 142 127
imp 14547 14548
= 10624 13
= 353 5
imp 14550 14551
all 14552
spec 46 127 1666
spec 14553 17 14554
spec 14549 1045 14555
+ 11002 142
= 14557 1
= 516 1
+ 10988 127
+ 11002 127
= 14560 14561
= 1142 1040
imp 14563 89
all 14564
imp 14565 89
= 648 1246
imp 14567 89
all 14568
imp 14569 89
+ 1349 127
= 14571 516
+ 10988 142
= 14573 516
imp 14574 219
imp 14572 14575
imp 14570 14576
= 1756 3198
imp 14578 89
all 14579
imp 14580 89
+ 1489 142
= 14582 1001
* 1246 1
+ 14584 353
= 14585 1001
imp 14586 219
imp 14583 14587
imp 14581 14588
all 14589
= 11746 9793
imp 14591 89
all 14592
imp 14593 89
+ 3199 353
= 14595 1167
* 3198 1
+ 14597 17
= 14598 1167
imp 14599 219
imp 14596 14600
imp 14594 14601
all 14602
all 14603
= 648 9836
imp 14605 89
all 14606
imp 14607 89
+ 9794 127
= 14609 1200
* 9793 1
+ 14611 17
= 14612 1200
imp 14613 219
imp 14610 14614
imp 14608 14615
all 14616
all 14617
all 14618
= 1046 5183
= 1049 5183
imp 14621 219
imp 14620 14622
imp 1044 14623
all 14624
all 14625
all 14626
all 14627
spec 1058 353 1666
spec 14628 142 14629
spec 14619 17 14630
spec 14604 127 14631
spec 14590 1 14632
spec 14577 5 14633
mp 14566 14634 1666
mp 1050 14635 1666
mp 1047 14636 1666
mp 123 11251 14637
= 1756 1246
imp 14639 89
all 14640
imp 14641 89
= 14557 516
= 14560 516
imp 14644 797
imp 14643 14645
imp 14642 14646
= 11746 3198
imp 14648 89
all 14649
imp 14650 89
+ 1489 353
= 14652 1001
+ 14584 142
= 14654 1001
imp 14655 219
imp 14653 14656
imp 14651 14657
all 14658
= 12674 9793
imp 14660 89
all 14661
imp 14662 89
+ 3199 516
= 14664 1167
imp 14665 14600
imp 14663 14666
all 14667
all 14668
spec 14619 127 14630
spec 14669 17 14670
spec 14659 5 14671
spec 14647 1 14672
mp 1044 14673 1666
mp 1047 14674 1666
mp 1050 14675 1666
mp 219 14638 14676
subst 10527 5 1 14677 10529
subst 602 1 5 14678 10861
refl 14545
law 14680
subst 14562 5 1 14679 14681
= 1 14571
refl 1049
law 14684
subst 14683 1049 353 1666 14685
subst 14559 1049 14545 14682 14686
subst 14558 353 14545 14687 1666
mp 14546 14556 14688
mp 11000 1666 14689
intro 14690
gen 14691
mp 14544 1666 14692
intro 14693
dne 14694
mp 37 1666 14695
intro 14696
gen 14697
mp 1067 1666 14698
intro 14699
dne 14700
intro 14701
mp 1075 1666 1666
intro 14703
intro 14704
mp 1077 1666 14705
intro 14706
dne 14707
mp 1075 14702 14708
intro 14709
mp 247 1666 1666
intro 14711
intro 14712
mp 1077 1666 14713
intro 14714
dne 14715
mp 247 14710 14716
intro 14717
mp 1078 14718 1666
intro 14719
mp 1068 1666 1666
intro 14721
intro 14722
mp 1070 1666 14723
intro 14724
dne 14725
mp 1068 14720 14726
intro 14727
mp 1063 1666 1666
intro 14729
intro 14730
mp 1070 1666 14731
intro 14732
dne 14733
mp 1063 14728 14734
intro 14735
mp 1071 14736 1666
intro 14737
intro 14738
gen 14739
gen 14740
gen 14741
gen 14742
mp 1084 14542 14743
intro 14744
s 14557
+ 14746 1
= 14747 14557
imp 14748 89
all 14749
imp 14750 89
spec 196 1046 1666
+ 14571 1
= 14753 14557
imp 14754 89
all 14755
imp 14756 89
= 14747 14571
imp 14758 89
all 14759
imp 14760 89
+ 11751 353
s 14762
+ 14763 1
* 1246 17
+ 14765 142
= 14764 14766
imp 14767 89
all 14768
imp 14769 89
+ 14766 1
= 14771 5
imp 14772 89
all 14773
imp 14774 89
= 14764 5
imp 14776 89
all 14777
imp 14778 89
imp 14775 14779
imp 14770 14780
* 3198 142
+ 14782 516
s 14783
+ 14784 1
= 14785 17
imp 14786 89
all 14787
imp 14788 89
= 14785 5
imp 14790 89
all 14791
imp 14792 89
imp 123 14793
imp 14789 14794
all 14795
s 1046
spec 140 14797 1666
spec 14796 1049 14798
spec 14781 1046 14799
+ 11002 1040
+ 14801 1
= 14802 14571
imp 14803 89
all 14804
imp 14805 89
= 14747 14801
imp 14807 89
all 14808
imp 14809 89
+ 11751 1246
= 14764 14811
imp 14812 89
all 14813
imp 14814 89
+ 14811 1
= 14816 5
imp 14817 89
all 14818
imp 14819 89
imp 14820 14779
imp 14815 14821
+ 1045 647
spec 14796 14823 14798
spec 14822 1049 14824
+ 11002 647
+ 14826 1
= 14827 14801
imp 14828 89
all 14829
imp 14830 89
= 14747 14826
imp 14832 89
all 14833
imp 14834 89
+ 11751 1040
= 14764 14836
imp 14837 89
all 14838
imp 14839 89
+ 14836 1
= 14841 5
imp 14842 89
all 14843
imp 14844 89
imp 14845 14779
imp 14840 14846
+ 1045 243
spec 14796 14848 14798
spec 14847 14823 14849
= 14797 14848
= 14746 1
imp 14852 14779
spec 125 14797 1666
spec 14853 14848 14854
= 1 14826
addS 1045 127
law 14857
refl 14848
law 14859
subst 14856 14848 14797 14858 14860
mp 14851 14855 14861
mp 14835 14850 14862
+ 11002 1
= 14864 11002
imp 14865 89
all 14866
imp 14867 89
+ 11751 1
= 14869 11751
imp 14870 89
all 14871
imp 14872 89
+ 11751 5
= 14841 14874
imp 14875 89
all 14876
imp 14877 89
imp 1760 14878
imp 14873 14879
+ 14782 1
= 14881 14782
imp 14882 89
all 14883
imp 14884 89
+ 14782 17
+ 14886 1
+ 14782 5
= 14887 14888
imp 14889 89
all 14890
imp 14891 89
imp 123 14892
imp 14885 14893
all 14894
+ 12788 1
= 14896 127
imp 14897 89
all 14898
imp 14899 89
+ 12788 17
+ 14901 1
= 14902 150
imp 14903 89
all 14904
imp 14905 89
imp 123 14906
imp 14900 14907
all 14908
all 14909
spec 159 1045 1666
spec 14910 1045 14911
spec 14895 243 14912
spec 14880 647 14913
spec 107 1045 1666
mp 14868 14914 14915
mp 1044 14916 1666
mp 14831 14863 14917
mp 14810 14825 14918
+ 1349 1
= 14920 14571
imp 14921 89
all 14922
imp 14923 89
= 14802 1349
imp 14925 89
all 14926
imp 14927 89
= 14816 14765
imp 14929 89
all 14930
imp 14931 89
+ 14765 1
= 14933 5
imp 14934 89
all 14935
imp 14936 89
imp 14937 14820
imp 14932 14938
+ 14782 3198
+ 14940 1
= 14941 17
imp 14942 89
all 14943
imp 14944 89
= 14941 5
imp 14946 89
all 14947
imp 14948 89
imp 123 14949
imp 14945 14950
all 14951
spec 140 14823 1666
spec 14952 1048 14953
spec 14939 1049 14954
* 1040 183
+ 14956 1
= 14957 1349
imp 14958 89
all 14959
imp 14960 89
= 14802 14956
imp 14962 89
all 14963
imp 14964 89
* 1246 243
= 14816 14966
imp 14967 89
all 14968
imp 14969 89
+ 14966 1
= 14971 5
imp 14972 89
all 14973
imp 14974 89
imp 14975 14820
imp 14970 14976
* 647 6
spec 14952 14978 14953
spec 14977 1048 14979
= 14823 14978
= 14801 1
imp 14982 14820
spec 125 14823 1666
spec 14983 14978 14984
= 1 14956
mulS 647 5
law 14987
refl 14978
law 14989
subst 14986 14978 14823 14988 14990
mp 14981 14985 14991
mp 14965 14980 14992
= 14971 1489
imp 14994 89
all 14995
imp 14996 89
imp 1696 14997
imp 11750 14998
= 12674 3198
imp 15000 89
all 15001
imp 15002 89
* 3198 17
+ 15004 1
= 15005 3199
imp 15006 89
all 15007
imp 15008 89
imp 123 15009
imp 15003 15010
all 15011
= 12687 127
imp 15013 89
all 15014
imp 15015 89
* 9793 17
+ 15017 1
= 15018 163
imp 15019 89
all 15020
imp 15021 89
imp 123 15022
imp 15016 15023
all 15024
all 15025
spec 172 647 1666
spec 15026 647 15027
spec 15012 6 15028
spec 14999 1 15029
mp 11745 15030 11785
mp 201 15031 1666
mp 14961 14993 15032
mp 14928 14955 15033
= 1049 1049
spec 14922 17 1666
mp 15035 15036 14685
intro 15037
mp 14924 15034 15038
mp 14806 14919 15039
mp 14761 14800 15040
= 1049 1046
= 14571 1
imp 15043 14775
spec 125 1049 1666
spec 15044 1046 15045
= 1 14557
refl 1046
law 15048
subst 15047 1046 353 1666 15049
subst 15043 353 1046 15050 1666
mp 15042 15046 15051
mp 14757 15041 15052
mp 14751 14752 15053
intro 15054
imp 219 89
spec 440 5 1768
mp 15056 15057 1666
mp 201 15055 15058
intro 15059
dne 15060
intro 15061
intro 15062
intro 15063
gen 15064
gen 15065
gen 15066
gen 15067
gen 15068
gen 15069
mp 1059 14745 15070
intro 15071
+ 5 734
= 15073 142
spec 13936 734 1666
* 5 911
+ 17 15076
= 15077 1
spec 1907 734 1908
subst 15078 735 142 14517 15079
mp 15074 15075 15080
intro 15081
mp 13938 1666 15082
intro 15083
gen 15084
mp 738 14509 15085
intro 15086
dne 15087
intro 15088
gen 15089
gen 15090
gen 15091
gen 15092
mp 1039 15072 15093
intro 15094
* 6 353
s 15096
* 15097 1
* 13778 17
s 15099
= 15098 15100
imp 15101 89
all 15102
imp 15103 89
imp 3489 15104
all 15105
imp 15106 89
all 15107
imp 219 859
imp 235 15109
all 15110
* 6 516
s 15112
* 15113 1
* 12383 17
s 15115
= 15114 15116
imp 15117 89
all 15118
imp 15119 89
imp 265 15120
all 15121
imp 15122 89
all 15123
imp 15124 89
imp 15111 15125
imp 851 15126
spec 925 17 1666
spec 15127 5 15128
mp 976 15129 1666
mp 983 15130 1666
+ 13783 127
= 5 15132
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 14372 15137
imp 15138 89
imp 1176 13421
imp 1160 15140
all 15141
all 15142
imp 15143 89
imp 15139 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
s 14511
* 910 353
+ 15151 17
* 15150 15152
+ 353 15153
= 15154 945
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 943 15159
imp 15160 89
* 13809 127
s 15162
* 13808 1001
+ 15164 142
* 15163 15165
+ 1001 15166
= 15167 1003
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 1000 15172
imp 15173 89
imp 1010 15174
imp 994 15175
all 15176
all 15177
imp 15178 89
imp 15161 15179
imp 15180 89
s 812
* 728 142
+ 15183 5
* 15182 15184
+ 142 15185
spec 15147 15186 1666
= 25 910
imp 15188 89
all 15189
imp 15190 89
imp 136 3747
spec 190 5 1666
spec 15192 728 15193
= 143 910
imp 15195 89
all 15196
imp 15197 89
= 25 142
imp 15199 89
all 15200
imp 15201 89
= 128 353
imp 15203 89
all 15204
imp 15205 89
imp 9827 136
imp 15206 15207
= 143 17
imp 15209 89
all 15210
imp 15211 89
imp 123 1112
imp 15212 15213
all 15214
spec 140 5 1666
spec 15215 127 15216
spec 15208 728 15217
mp 15202 15218 1666
+ 12282 1
= 15220 910
imp 15221 89
all 15222
imp 15223 89
= 143 12282
imp 15225 89
all 15226
imp 15227 89
* 51 353
= 9823 15229
imp 15230 89
all 15231
imp 15232 89
+ 15229 1
= 15234 5
imp 15235 89
all 15236
imp 15237 89
imp 15238 9827
imp 15233 15239
= 13220 17
imp 15241 89
all 15242
imp 15243 89
imp 123 13224
imp 15244 15245
all 15246
spec 140 127 1666
spec 15247 2946 15248
spec 15240 728 15249
= 127 2946
imp 11001 9827
spec 125 127 1666
spec 15252 2946 15253
= 1 12282
spec 56 127 1666
refl 2946
law 15257
subst 15255 2946 127 15256 15258
mp 15251 15254 15259
mp 15228 15250 15260
= 143 142
imp 15262 89
all 15263
imp 15264 89
= 15234 1045
imp 15266 89
all 15267
imp 15268 89
imp 9827 15269
imp 11334 15270
= 231 1040
imp 15272 89
all 15273
imp 15274 89
+ 2527 1
= 15276 1349
imp 15277 89
all 15278
imp 15279 89
imp 123 15280
imp 15275 15281
all 15282
= 15276 163
imp 15284 89
all 15285
imp 15286 89
imp 123 15287
imp 976 15288
all 15289
all 15290
spec 172 51 1666
spec 15291 183 15292
spec 15283 127 15293
spec 15271 127 15294
mp 11330 15295 11343
spec 107 127 1666
mp 15265 15296 15297
mp 15224 15261 15298
mp 15198 15219 15299
mp 15191 15194 15300
mp 943 1666 15301
* 1 15184
+ 15303 142
* 15304 729
+ 15305 5
= 15186 15306
spec 15156 15304 1666
s 953
* 15309 15152
+ 353 15310
* 1 15152
+ 15312 353
* 15313 911
+ 15314 17
= 15311 15315
s 14373
* 13777 516
+ 15318 5
* 15317 15319
+ 516 15320
* 1 15319
+ 15322 516
* 15323 13778
+ 15324 5
= 15321 15325
all 15326
s 14396
* 13808 17
+ 15329 5
* 15328 15330
+ 17 15331
* 1 15330
+ 15333 17
* 15334 13809
+ 15335 5
= 15332 15336
all 15337
all 15338
spec 938 728 1666
spec 15339 142 15340
spec 15327 5 15341
spec 15316 1 15342
mp 15307 15308 15343
intro 15344
mp 15158 15302 15345
intro 15346
mp 15161 1666 15347
= 14451 15166
imp 15349 89
all 15350
imp 15351 89
* 12949 1
= 15353 5
imp 15354 89
all 15355
imp 15356 89
+ 1167 5
= 15358 12986
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 12985 15363
imp 15364 89
imp 15357 15365
imp 12993 15366
+ 15318 127
* 15100 15368
= 184 12995
imp 15370 89
all 15371
imp 15372 89
+ 13000 17
= 1200 15374
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 15373 15379
imp 15380 89
* 12995 1
= 15382 5
imp 15383 89
all 15384
imp 15385 89
+ 1200 5
= 15387 15374
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 15373 15392
imp 15393 89
imp 15386 15394
imp 15381 15395
all 15396
= 184 13549
imp 15398 89
all 15399
imp 15400 89
+ 13554 17
= 5183 15402
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 15401 15407
imp 15408 89
* 13549 1
= 15410 5
imp 15411 89
all 15412
imp 15413 89
+ 5183 5
= 15415 15402
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 15401 15420
imp 15421 89
imp 15414 15422
imp 15409 15423
all 15424
all 15425
= 9828 945
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 943 15431
imp 15432 89
+ 9828 5
= 15434 945
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 943 15439
imp 15440 89
imp 957 15441
imp 15433 15442
all 15443
all 15444
all 15445
spec 971 516 1666
spec 15446 353 15447
spec 15426 5 15448
spec 15397 1 15449
spec 15367 15369 15450
mp 1010 15451 1666
= 14451 15163
imp 15453 89
all 15454
imp 15455 89
* 1246 1001
s 15457
* 15458 142
s 15459
= 15353 15460
imp 15461 89
all 15462
imp 15463 89
* 15460 5
= 15353 15465
imp 15466 89
all 15467
imp 15468 89
imp 15464 15469
= 15382 17
imp 15471 89
all 15472
imp 15473 89
= 15382 69
imp 15475 89
all 15476
imp 15477 89
imp 15474 15478
all 15479
spec 792 15097 1666
spec 15480 15100 15481
spec 15470 15368 15482
= 7 516
imp 15484 89
all 15485
imp 15486 89
* 6 1001
s 15488
* 15489 1
= 15490 15460
imp 15491 89
all 15492
imp 15493 89
imp 15487 15494
spec 15495 5 1666
mp 994 15496 1666
mp 15456 15483 15497
mp 15352 15452 15498
intro 15499
intro 15500
gen 15501
gen 15502
mp 15178 15348 15503
intro 15504
mp 15181 15187 15505
intro 15506
mp 15149 1666 15507
intro 15508
gen 15509
mp 15108 15131 15510
intro 15511
dne 15512
intro 15513
intro 15514
intro 15515
gen 15516
gen 15517
gen 15518
gen 15519
mp 1034 15095 15520
intro 15521
mp 943 1666 1666
intro 15523
intro 15524
mp 951 1666 15525
intro 15526
dne 15527
mp 943 1666 15528
mp 949 1666 1666
intro 15530
intro 15531
mp 951 1666 15532
intro 15533
dne 15534
+ 516 17
= 15536 15132
imp 15537 89
all 15538
imp 15539 89
= 14373 17
imp 15541 89
all 15542
+ 13814 142
= 9898 15544
imp 15545 89
all 15546
imp 15547 89
* 8 13778
+ 15549 127
= 15536 15550
spec 15546 8 1666
* 18 13809
+ 15553 142
= 13475 15554
* 5 13778
+ 15556 127
= 1 1001
refl 516
law 15559
subst 15558 516 15557 1666 15560
* 17 13809
+ 15562 142
+ 15563 1
= 15564 15554
* 13809 5
= 1 15566
refl 14373
law 15568
subst 15567 14373 17 1666 15569
subst 11004 17 14373 15570 11012
+ 15563 15566
= 15572 1
* 142 353
* 1 15574
* 5 15574
* 5 353
+ 15577 127
+ 15576 15578
+ 5 15579
+ 10563 15580
+ 15575 15581
+ 1 15582
= 1 15554
= 15554 1
+ 15576 15577
+ 5 15586
+ 10563 15587
+ 15575 15588
+ 1 15589
+ 15590 127
* 353 516
* 5 15592
* 5 516
* 17 15592
* 17 516
+ 15595 15596
+ 17 15597
+ 15594 15598
+ 15593 15599
+ 5 15600
+ 15601 142
= 15602 1
+ 15589 127
+ 1 15604
+ 15600 142
+ 5 15606
= 15607 8
= 15606 1
+ 15588 127
+ 15575 15610
+ 15599 142
+ 15593 15612
+ 15593 1
= 15613 15614
= 15612 1
+ 15587 127
+ 10563 15617
+ 15598 142
+ 15594 15619
+ 15594 1
= 15620 15621
= 15619 1
+ 15586 127
+ 5 15624
+ 15597 142
+ 17 15626
= 15627 25
+ 15597 1
+ 15596 1
+ 15595 15630
= 15629 15631
* 516 1001
* 127 15633
+ 15634 5
+ 15635 1
+ 15634 8
= 15636 15637
all 15638
spec 23 15576 1666
spec 15639 15577 15640
spec 15632 127 15641
refl 15625
law 15643
subst 15628 15624 15579 15642 15644
+ 15598 1
+ 17 15629
= 15646 15647
spec 1917 15586 1918
spec 15648 127 15649
subst 15623 15625 15580 15645 15650
refl 15618
law 15652
subst 15622 15617 15580 15651 15653
+ 15599 1
+ 15594 15646
= 15655 15656
* 17 1001
+ 15658 5
+ 15659 1
+ 15658 8
= 15660 15661
all 15662
spec 23 10563 1666
spec 15663 15587 15664
spec 15657 127 15665
subst 15616 15618 15581 15654 15666
refl 15611
law 15668
subst 15615 15610 15581 15667 15669
+ 15600 1
+ 15593 15655
= 15671 15672
* 17 15633
+ 15674 5
+ 15675 1
+ 15674 8
= 15676 15677
all 15678
spec 23 15575 1666
spec 15679 15588 15680
spec 15673 127 15681
subst 15609 15611 15582 15670 15682
refl 15605
law 15684
subst 15608 15604 15582 15683 15685
+ 15601 1
+ 5 15671
= 15687 15688
spec 23 1 1666
spec 22 15589 15690
spec 15689 127 15691
subst 15603 15605 15583 15686 15692
= 15554 10459
= 15553 1
+ 15574 353
+ 51 15696
* 13 15697
+ 5 17
+ 15592 516
+ 51 15700
* 15699 15701
= 15702 1
+ 15575 10563
+ 1 15704
+ 15705 15587
+ 15593 15594
+ 5 15707
+ 15708 15598
= 15709 1
+ 15704 15587
+ 1 15711
+ 15707 15598
+ 5 15713
= 15714 8
+ 15707 1
+ 15593 15621
= 15716 15717
spec 15679 10563 15680
spec 15718 15587 15719
refl 15712
law 15721
subst 15715 15711 15589 15720 15722
+ 15708 1
+ 5 15716
= 15724 15725
spec 22 15704 15690
spec 15726 15587 15727
subst 15710 15712 15590 15723 15728
* 1 15697
* 5 15697
+ 15730 15731
* 5 15701
* 17 15701
+ 15733 15734
= 15735 1
+ 15705 15731
+ 15708 15734
= 15738 15724
= 15734 1
* 5 15696
+ 10675 15741
* 17 15700
+ 3039 15743
= 15744 1
+ 5 15741
+ 17 15743
= 15747 25
+ 15592 1
* 17 15749
+ 15595 70
= 15750 15751
* 127 8
+ 163 317
= 15753 15754
all 15755
spec 74 5 1666
spec 15756 15574 15757
spec 15752 353 15758
refl 15746
law 15760
subst 15748 15741 15586 15759 15761
+ 1 15743
= 15744 15763
spec 53 5 1666
refl 15742
law 15766
subst 15764 10675 5 15765 15767
subst 15745 15746 15587 15762 15768
* 17 231
+ 3039 70
= 15770 15771
spec 15756 51 15757
spec 15772 15696 15773
subst 15740 15742 15587 15769 15774
refl 15737
law 15776
subst 15739 15731 15587 15775 15777
+ 1 15734
= 15735 15779
= 15733 1
* 1 15696
+ 52 15782
* 5 15700
+ 10675 15784
= 15785 1
+ 1 15782
+ 5 15784
= 15788 8
* 5 15749
+ 15593 59
= 15790 15791
spec 73 15574 10685
spec 15792 353 15793
refl 15787
law 15795
subst 15789 15782 15704 15794 15796
+ 1 15784
= 15785 15798
refl 15783
law 15800
subst 15799 52 1 10693 15801
subst 15786 15787 15705 15797 15802
spec 10700 15696 10701
subst 15781 15783 15705 15803 15804
refl 15732
law 15806
subst 15780 15730 15705 15805 15807
subst 15736 15737 15706 15778 15808
* 15699 1
+ 59 70
= 15810 15811
spec 80 1 1666
spec 79 5 15813
spec 15812 15697 15814
subst 15703 15732 15706 15809 15815
subst 15703 15706 15590 15729 15816
* 13 13778
* 15699 13809
= 15819 15810
= 13809 1
+ 15696 51
+ 15700 51
= 15823 1
+ 51 353
+ 15574 15825
+ 15592 231
+ 51 15749
= 15827 15828
+ 15633 8
+ 15633 1
+ 5 15831
= 15830 15832
all 15833
spec 34 15574 1666
spec 15834 51 15835
spec 15829 353 15836
+ 15574 10621
+ 516 51
+ 15592 15839
= 15840 15749
+ 1 516
= 13220 15842
spec 15 353 1666
spec 15843 51 15844
refl 15838
law 15846
subst 15841 10621 15825 15845 15847
+ 15700 1
+ 15592 13220
= 15849 15850
+ 15633 5
+ 15852 1
= 15853 15830
all 15854
spec 23 15574 1666
spec 15855 353 15856
spec 15851 51 15857
subst 15824 15838 15826 15848 15858
subst 15824 15826 15697 15837 15859
s 15696
= 1 15823
+ 15696 0
s 15863
+ 15700 0
s 15865
= 15866 208
add0 15696
law 15868
refl 15864
law 15870
subst 15867 15863 15696 15869 15871
addS 15696 0
law 15873
subst 15824 15864 15861 15872 15874
refl 15822
law 15876
subst 15862 15822 15861 15875 15877
= 13809 208
= 13808 1
* 10609 353
* 15825 516
= 15882 1
+ 353 15574
spec 15843 15574 15844
+ 15229 15574
* 51 516
+ 15887 15592
+ 1 15592
= 15888 15889
spec 56 353 1666
refl 15886
law 15892
subst 15890 15229 353 15891 15893
* 15825 1
+ 55 357
= 15895 15896
spec 2584 142 2585
spec 15897 353 15898
subst 15883 15886 15884 15894 15899
subst 15883 15884 15696 15885 15900
* 1 516
= 13808 15902
= 1040 1
= 1 10621
= 10621 1
+ 142 0
s 15907
= 10200 208
add0 142
law 15910
refl 15908
law 15912
subst 15909 15907 142 15911 15913
addS 142 0
law 15915
subst 15906 15908 647 15914 15916
refl 10456
law 15918
subst 15905 10456 647 15917 15919
subst 15904 10456 10609 10627 15920
refl 13777
law 15922
subst 15903 647 10609 15921 15923
subst 15880 15881 15696 15901 15924
refl 13778
law 15926
subst 15879 13777 15696 15925 15927
subst 15821 15861 15822 15878 15928
subst 15821 15822 15697 15860 15929
refl 15818
law 15931
subst 15820 13778 15697 15930 15932
= 15553 13814
spec 1907 1 1908
refl 15549
law 15936
subst 15934 8 13 15935 15937
subst 15695 15818 15698 15933 15938
subst 15695 15698 15590 15817 15939
refl 15550
law 15941
subst 15694 15549 15590 15940 15942
subst 15585 15591 15583 15693 15943
subst 15584 15550 15583 15944 15942
+ 15580 15705
+ 15596 142
+ 15595 15947
+ 17 15948
+ 15949 15708
= 15950 1
+ 10563 15579
+ 15575 15952
+ 1 15953
+ 5 15954
+ 15594 15948
+ 15593 15956
+ 5 15957
+ 17 15958
= 15959 1
+ 5 15953
+ 1 15961
+ 17 15957
+ 5 15963
= 15964 8
= 15963 1
+ 5 15952
+ 15575 15967
+ 17 15956
+ 15593 15969
= 15970 15614
+ 17 15621
+ 15594 25
= 15972 15973
spec 1862 10563 1863
spec 15974 15579 15975
refl 15968
law 15977
subst 15971 15967 15581 15976 15978
+ 17 15614
+ 15593 25
= 15980 15981
spec 1862 15575 1863
spec 15982 15952 15983
subst 15966 15968 15582 15979 15984
refl 15962
law 15986
subst 15965 15961 15582 15985 15987
spec 1862 1 1863
spec 32 15953 15989
subst 15960 15962 15583 15988 15990
+ 15579 15705
+ 5 15992
+ 15948 15708
+ 17 15994
= 15995 25
= 15994 1
+ 10563 15578
+ 15575 15998
+ 1 15999
+ 15576 16000
+ 15594 15947
+ 15593 16002
+ 5 16003
+ 15595 16004
= 16005 1
+ 15576 15999
+ 1 16007
+ 15595 16003
+ 5 16009
= 16010 8
= 16009 1
+ 15576 15998
+ 15575 16013
+ 15595 16002
+ 15593 16015
= 16016 15614
+ 15595 15621
+ 15595 1
+ 15594 16019
= 16018 16020
+ 15634 1
+ 5 16022
= 15637 16023
all 16024
spec 34 15576 1666
spec 16025 10563 16026
spec 16021 15578 16027
refl 16014
law 16029
subst 16017 16013 15952 16028 16030
+ 15595 15614
+ 15593 16019
= 16032 16033
spec 16025 15575 16026
spec 16034 15998 16035
subst 16012 16014 15953 16031 16036
refl 16008
law 16038
subst 16011 16007 15953 16037 16039
+ 15595 8
+ 5 16019
= 16041 16042
spec 16025 1 16026
spec 16043 15999 16044
subst 16006 16008 15954 16040 16045
+ 15578 15705
+ 15576 16047
+ 15947 15708
+ 15595 16049
= 16050 16019
= 16049 1
+ 10563 127
+ 15575 16053
+ 1 16054
+ 15577 16055
+ 15594 142
+ 15593 16057
+ 5 16058
+ 15596 16059
= 16060 1
+ 15577 16054
+ 1 16062
+ 15596 16058
+ 5 16064
= 16065 8
= 16064 1
+ 15577 16053
+ 15575 16068
+ 15596 16057
+ 15593 16070
= 16071 15614
+ 15596 15621
+ 15594 15630
= 16073 16074
* 127 1001
+ 16076 8
+ 16076 1
+ 5 16078
= 16077 16079
all 16080
spec 34 15577 1666
spec 16081 10563 16082
spec 16075 127 16083
refl 16069
law 16085
subst 16072 16068 15998 16084 16086
+ 15596 15614
+ 15593 15630
= 16088 16089
spec 16081 15575 16082
spec 16090 16053 16091
subst 16067 16069 15999 16087 16092
refl 16063
law 16094
subst 16066 16062 15999 16093 16095
+ 15596 8
+ 5 15630
= 16097 16098
spec 16081 1 16082
spec 16099 16054 16100
subst 16061 16063 16000 16096 16101
+ 127 15705
+ 15577 16103
+ 142 15708
+ 15596 16105
= 16106 15630
= 16105 1
+ 127 15704
+ 1 16109
+ 142 15707
+ 5 16111
= 16112 8
= 16111 1
+ 127 10563
+ 15575 16115
+ 142 15594
+ 15593 16117
= 16118 15614
spec 10460 10563 10461
refl 16116
law 16121
subst 16119 16115 16053 16120 16122
+ 142 15614
+ 15593 143
= 16124 16125
spec 10514 15575 10515
spec 16126 10563 16127
subst 16114 16116 16054 16123 16128
refl 16110
law 16130
subst 16113 16109 16054 16129 16131
spec 10514 1 10515
spec 10616 15704 16133
subst 16108 16110 16055 16132 16134
refl 16104
law 16136
subst 16107 16103 16055 16135 16137
+ 15947 1
+ 15596 143
= 16139 16140
+ 16076 5
+ 16142 1
= 16143 16077
all 16144
spec 23 15577 1666
spec 16145 127 16146
spec 16141 15705 16147
subst 16052 16104 16056 16138 16148
subst 16052 16056 16000 16102 16149
refl 16048
law 16151
subst 16051 16047 16000 16150 16152
+ 15948 1
+ 15595 16139
= 16154 16155
spec 15639 15578 15640
spec 16156 15705 16157
subst 15997 16048 16001 16153 16158
subst 15997 16001 15954 16046 16159
refl 15993
law 16161
subst 15996 15992 15954 16160 16162
+ 15949 1
+ 17 16154
= 16164 16165
spec 1917 15579 1918
spec 16166 15705 16167
subst 15951 15993 15955 16163 16168
subst 15951 15955 15583 15991 16169
+ 15580 14373
+ 15949 15566
= 16172 16164
= 15566 1
* 15697 1
* 15701 5
= 16176 1
* 15696 1
+ 55 16178
* 15700 5
+ 709 16180
= 16181 1
+ 1 16178
+ 5 16180
= 16184 8
= 16180 1
* 15574 1
+ 16187 357
* 15592 5
+ 16189 517
= 16190 1
+ 15575 357
+ 15593 517
= 16193 15614
= 519 15902
spec 66 353 1666
spec 16195 1 16196
refl 16192
law 16198
subst 16194 357 10563 16197 16199
+ 1 517
= 16190 16201
= 16189 1
* 142 10563
* 353 15594
= 16205 1
* 10534 353
* 15577 1
* 5 357
= 16208 16209
spec 86 1 1666
spec 85 142 16211
spec 16210 353 16212
* 284 353
* 354 516
= 16215 15902
refl 16214
law 16217
subst 16216 284 10534 10566 16218
= 1 16215
* 354 1
* 353 59
= 16221 16222
* 517 1
* 516 59
= 16224 16225
all 16226
spec 86 142 1666
spec 16227 1 16228
spec 16223 353 16229
subst 16220 16214 16204 16230 16218
subst 16206 16214 16207 16219 16231
subst 16206 16207 15575 16213 16232
* 142 357
* 353 517
= 16235 357
refl 16234
law 16237
subst 16236 357 10563 16197 16238
* 15592 1
* 353 519
= 16240 16241
spec 16227 353 16228
spec 16242 1 16243
subst 16203 16234 16204 16239 16244
subst 16203 16204 15575 16233 16245
refl 16188
law 16247
subst 16202 16187 15575 16246 16248
subst 16191 16192 15704 16200 16249
* 15700 1
+ 16240 519
= 16251 16252
* 15852 1
* 15633 1
+ 16255 59
= 16254 16256
all 16257
spec 80 15574 1666
spec 16258 353 16259
spec 16253 1 16260
subst 16186 16188 15704 16250 16261
refl 16183
law 16263
subst 16185 16178 15704 16262 16264
+ 1 16180
= 16181 16266
refl 16179
law 16268
subst 16267 55 1 10594 16269
subst 16182 16183 15705 16265 16270
* 15701 1
+ 55 16251
= 16272 16273
spec 2584 15696 2585
spec 16274 1 16275
subst 16177 16179 15705 16271 16276
= 15566 64
subst 16278 13778 15697 15930 15569
subst 16174 16175 15705 16277 16279
refl 16171
law 16281
subst 16173 14373 15705 16280 16282
+ 1 15566
= 15572 16284
= 15563 1
= 15563 10459
= 15562 1
= 15562 70
refl 15556
law 16290
subst 16289 13778 15697 15930 16291
subst 16288 15731 15587 15775 16292
refl 15557
law 16294
subst 16287 15556 15587 16293 16295
subst 16286 15617 15580 15651 16296
+ 15557 14373
refl 16298
law 16299
subst 16285 15557 15580 16297 16300
subst 15573 16171 15946 16283 16301
subst 15573 15946 15583 16170 16302
subst 15573 15583 15550 15945 16303
subst 15565 14373 17 15571 16304
subst 15555 15557 516 15561 16305
mp 15551 15552 16306
intro 16307
mp 15548 1666 16308
intro 16309
gen 16310
mp 15543 1666 16311
intro 16312
dne 16313
mp 15540 1666 16314
intro 16315
gen 16316
mp 948 15535 16317
intro 16318
dne 16319
mp 962 15529 16320
intro 16321
intro 16322
intro 16323
gen 16324
gen 16325
gen 16326
gen 16327
gen 16328
mp 972 15522 16329
intro 16330
* 1143 281
+ 127 16332
= 16333 1
* 1 10559
* 1 502
* 127 127
* 17 16337
* 1 16338
+ 17 502
+ 5 16340
+ 16339 16341
+ 16336 16342
+ 16335 16343
+ 64 16344
* 5 281
+ 16346 127
* 16347 647
+ 16348 17
= 1 16349
= 16349 1
+ 16339 16340
+ 16336 16352
+ 16335 16353
+ 64 16354
+ 16355 5
* 5 500
* 127 142
* 5 16358
* 142 142
* 127 16360
* 5 16361
+ 127 16358
+ 16362 16363
+ 16359 16364
+ 16357 16365
+ 3541 16366
+ 16367 17
= 16368 1
+ 16354 5
+ 64 16370
+ 16366 17
+ 3541 16372
+ 3541 1
= 16373 16374
= 16372 1
+ 16353 5
+ 16335 16377
+ 16365 17
+ 16357 16379
+ 16357 1
= 16380 16381
= 16379 1
+ 16352 5
+ 16336 16384
+ 16364 17
+ 16359 16386
+ 16359 1
= 16387 16388
= 16386 1
+ 16340 5
+ 16339 16391
+ 16363 17
+ 16362 16393
+ 16362 1
= 16394 16395
= 16393 1
+ 5 502
+ 17 16398
+ 127 25
+ 17 128
= 16400 16401
spec 10617 5 10618
spec 16402 502 16403
+ 502 5
+ 17 16405
+ 16358 17
+ 127 16407
= 16408 128
+ 16358 1
+ 1 16358
= 16410 16411
spec 15 502 1666
spec 16412 5 16413
refl 16406
law 16415
subst 16409 16405 16398 16414 16416
+ 16363 1
+ 127 16410
= 16418 16419
spec 10636 502 10637
spec 16420 5 16421
subst 16397 16406 16399 16417 16422
subst 16397 16399 16341 16404 16423
refl 16392
law 16425
subst 16396 16391 16341 16424 16426
+ 16364 1
+ 16362 16418
= 16428 16429
* 353 353
* 142 16431
* 17 16432
+ 16433 5
+ 16434 1
+ 16433 8
= 16435 16436
all 16437
spec 23 16339 1666
spec 16438 16340 16439
spec 16430 5 16440
subst 16390 16392 16342 16427 16441
refl 16385
law 16443
subst 16389 16384 16342 16442 16444
+ 16365 1
+ 16359 16428
= 16446 16447
* 17 15574
+ 16449 5
+ 16450 1
+ 16449 8
= 16451 16452
all 16453
spec 23 16336 1666
spec 16454 16352 16455
spec 16448 5 16456
subst 16383 16385 16343 16445 16457
refl 16378
law 16459
subst 16382 16377 16343 16458 16460
+ 16366 1
+ 16357 16446
= 16462 16463
* 127 353
* 17 16465
+ 16466 5
+ 16467 1
+ 16466 8
= 16468 16469
all 16470
spec 23 16335 1666
spec 16471 16353 16472
spec 16464 5 16473
subst 16376 16378 16344 16461 16474
refl 16371
law 16476
subst 16375 16370 16344 16475 16477
+ 16367 1
+ 3541 16462
= 16479 16480
+ 16405 1
+ 502 8
= 16482 16483
all 16484
spec 23 64 1666
spec 16485 16354 16486
spec 16481 5 16487
subst 16369 16371 16345 16478 16488
= 16349 42
= 16348 1
+ 16336 17
+ 64 16492
* 16493 10451
+ 16359 127
+ 3541 16495
* 16496 10609
= 16497 1
+ 64 16335
+ 16499 16353
+ 3541 16357
+ 16501 1
+ 3541 16381
= 16502 16503
spec 16485 16335 16486
spec 16504 16353 16505
* 64 10451
* 16492 10451
+ 16507 16508
* 3541 10609
* 16495 10609
+ 16510 16511
= 16512 1
+ 16499 16508
+ 16501 16511
= 16515 16502
= 16511 1
+ 16336 16339
+ 16518 16340
+ 16359 16362
+ 16520 1
+ 16359 16395
= 16521 16522
spec 16454 16339 16455
spec 16523 16340 16524
* 16336 10451
* 17 10451
+ 16526 16527
* 16359 10609
* 127 10609
+ 16529 16530
= 16531 1
+ 16518 16527
+ 16520 16530
= 16534 16521
= 16530 1
+ 3039 502
+ 3042 16358
= 16538 16411
refl 16537
law 16540
subst 16539 3039 17 3083 16541
spec 3095 127 3101
subst 16536 16537 16340 16542 16543
refl 16533
law 16545
subst 16535 16527 16340 16544 16546
+ 1 16530
= 16531 16548
= 16529 1
* 16336 51
* 16336 127
+ 16551 16552
* 16359 51
* 16359 142
+ 16554 16555
= 16556 1
+ 16336 16552
+ 16359 16555
= 16559 16388
= 16555 1
* 502 127
* 1 16562
* 16358 142
* 5 16564
= 16565 59
* 16358 1
* 127 284
= 16567 16568
* 282 1
* 142 59
= 16570 16571
all 16572
spec 86 17 1666
spec 16573 127 16574
spec 16569 127 16575
refl 16563
law 16577
subst 16566 16562 16338 16576 16578
* 16359 1
* 5 16567
= 16580 16581
spec 85 502 16211
spec 16582 127 16583
subst 16561 16563 16339 16579 16584
refl 16558
law 16586
subst 16560 16552 16339 16585 16587
+ 1 16555
= 16556 16589
spec 53 16336 1666
refl 16553
law 16592
subst 16590 16551 16336 16591 16593
subst 16557 16558 16518 16588 16594
* 16359 231
+ 16554 16580
= 16596 16597
* 16449 8
* 16449 5
* 16449 1
+ 16600 16601
= 16599 16602
all 16603
spec 74 16336 1666
spec 16604 51 16605
spec 16598 127 16606
subst 16550 16553 16518 16595 16607
refl 16528
law 16609
subst 16549 16526 16518 16608 16610
subst 16532 16533 16519 16547 16611
* 16495 1
+ 16580 317
= 16613 16614
* 16450 1
+ 16601 59
= 16616 16617
all 16618
spec 80 16336 1666
spec 16619 17 16620
spec 16615 10451 16621
subst 16517 16528 16519 16612 16622
subst 16517 16519 16353 16525 16623
refl 16514
law 16625
subst 16516 16508 16353 16624 16626
+ 1 16511
= 16512 16628
= 16510 1
* 64 51
* 64 127
+ 16631 16632
* 3541 51
* 3541 142
+ 16634 16635
= 16636 1
+ 64 16632
+ 3541 16635
= 16639 16374
* 3541 1
* 5 70
= 16641 16642
spec 85 5 16211
spec 16643 127 16644
refl 16638
law 16646
subst 16640 16632 16335 16645 16647
+ 1 16635
= 16636 16649
spec 53 64 1666
refl 16633
law 16652
subst 16650 16631 64 16651 16653
subst 16637 16638 16499 16648 16654
* 3541 231
+ 16634 16641
= 16656 16657
* 502 8
* 502 5
* 502 1
+ 16660 16661
= 16659 16662
all 16663
spec 74 64 1666
spec 16664 51 16665
spec 16658 127 16666
subst 16630 16633 16499 16655 16667
refl 16509
law 16669
subst 16629 16507 16499 16668 16670
subst 16513 16514 16500 16627 16671
* 16496 1
+ 16641 16613
= 16673 16674
* 16405 1
+ 16661 59
= 16676 16677
all 16678
spec 80 64 1666
spec 16679 16492 16680
spec 16675 10451 16681
subst 16498 16509 16500 16672 16682
subst 16498 16500 16355 16506 16683
* 16493 243
* 16496 647
= 16686 16673
= 647 1
= 1 10456
= 10456 1
+ 127 0
s 16691
= 15908 208
add0 127
law 16694
refl 16692
law 16696
subst 16693 16691 127 16695 16697
addS 127 0
law 16699
subst 16690 16692 243 16698 16700
refl 10454
law 16702
subst 16689 10454 243 16701 16703
subst 16688 10454 10451 10462 16704
refl 16685
law 16706
subst 16687 243 10451 16705 16707
* 1 647
= 16348 16709
= 16347 1
+ 64 16336
+ 16712 17
+ 3541 16359
+ 16714 1
+ 3541 16388
= 16715 16716
spec 16485 16336 16486
spec 16717 17 16718
= 16347 13475
= 16346 1
* 1 16398
* 5 25
+ 3541 59
= 16723 16724
spec 73 5 10685
spec 16725 502 16726
= 16346 59
= 281 1
= 281 42
= 284 10534
spec 66 127 1666
spec 16731 17 16732
refl 928
law 16734
subst 16730 486 502 16733 16735
subst 16729 16405 16398 16414 16736
refl 931
law 16738
subst 16728 928 16398 16737 16739
subst 16721 16722 16712 16727 16740
refl 932
law 16742
subst 16720 931 16712 16741 16743
subst 16711 16713 16493 16719 16744
refl 933
law 16746
subst 16710 932 16493 16745 16747
subst 16491 16685 16494 16708 16748
subst 16491 16494 16355 16684 16749
refl 934
law 16751
subst 16490 933 16355 16750 16752
subst 16351 16356 16345 16489 16753
subst 16350 934 16345 16754 16752
+ 16339 16398
+ 16336 16756
+ 16335 16757
+ 64 16758
+ 17 16759
+ 17 16358
+ 16362 16761
+ 16359 16762
+ 16357 16763
+ 3541 16764
+ 127 16765
= 16766 1
+ 17 16758
+ 64 16768
+ 127 16764
+ 3541 16770
= 16771 16374
= 16770 1
+ 17 16757
+ 16335 16774
+ 127 16763
+ 16357 16776
= 16777 16381
= 16776 1
+ 17 16756
+ 16336 16780
+ 127 16762
+ 16359 16782
= 16783 16388
= 16782 1
+ 16339 16399
+ 127 16761
+ 16362 16787
= 16788 16395
refl 16786
law 16790
subst 16789 16399 16341 16404 16791
+ 127 16395
+ 16362 128
= 16793 16794
spec 10617 16339 10618
spec 16795 16398 16796
subst 16785 16786 16342 16792 16797
refl 16781
law 16799
subst 16784 16780 16342 16798 16800
+ 127 16388
+ 16359 128
= 16802 16803
spec 10617 16336 10618
spec 16804 16756 16805
subst 16779 16781 16343 16801 16806
refl 16775
law 16808
subst 16778 16774 16343 16807 16809
+ 127 16381
+ 16357 128
= 16811 16812
spec 10617 16335 10618
spec 16813 16757 16814
subst 16773 16775 16344 16810 16815
refl 16769
law 16817
subst 16772 16768 16344 16816 16818
+ 127 16374
+ 3541 128
= 16820 16821
spec 10617 64 10618
spec 16822 16758 16823
subst 16767 16769 16345 16819 16824
= 16333 128
= 16332 1
+ 1 3031
+ 51 16828
* 16829 16398
* 5 142
+ 5 16831
+ 51 16832
* 16833 16761
= 16834 1
+ 16335 16518
+ 64 16836
+ 16398 16837
+ 16357 16520
+ 3541 16839
+ 16761 16840
= 16841 1
+ 16339 502
+ 16336 16843
+ 16335 16844
+ 64 16845
+ 5 16846
+ 16362 16358
+ 16359 16848
+ 16357 16849
+ 3541 16850
+ 17 16851
= 16852 1
+ 5 16845
+ 64 16854
+ 17 16850
+ 3541 16856
= 16857 16374
= 16856 1
+ 5 16844
+ 16335 16860
+ 17 16849
+ 16357 16862
= 16863 16381
= 16862 1
+ 5 16843
+ 16336 16866
+ 17 16848
+ 16359 16868
= 16869 16388
+ 17 16395
+ 16362 25
= 16871 16872
spec 1862 16339 1863
spec 16873 502 16874
refl 16867
law 16876
subst 16870 16866 16756 16875 16877
+ 17 16388
+ 16359 25
= 16879 16880
spec 1862 16336 1863
spec 16881 16843 16882
subst 16865 16867 16757 16878 16883
refl 16861
law 16885
subst 16864 16860 16757 16884 16886
+ 17 16381
+ 16357 25
= 16888 16889
spec 1862 16335 1863
spec 16890 16844 16891
subst 16859 16861 16758 16887 16892
refl 16855
law 16894
subst 16858 16854 16758 16893 16895
+ 17 16374
+ 3541 25
= 16897 16898
spec 1862 64 1863
spec 16899 16845 16900
subst 16853 16855 16759 16896 16901
+ 502 16837
+ 5 16903
+ 16358 16840
+ 17 16905
= 16906 25
= 16905 1
+ 502 16836
+ 64 16909
+ 16358 16839
+ 3541 16911
= 16912 16374
= 16911 1
+ 502 16518
+ 16335 16915
+ 16358 16520
+ 16357 16917
= 16918 16381
= 16917 1
+ 502 16339
+ 16336 16921
+ 16358 16362
+ 16359 16923
= 16924 16388
spec 16412 16339 16413
refl 16922
law 16927
subst 16925 16921 16843 16926 16928
+ 16358 16388
+ 16359 16410
= 16930 16931
+ 15574 8
+ 15574 1
+ 5 16934
= 16933 16935
all 16936
spec 34 502 1666
spec 16937 16336 16938
spec 16932 16339 16939
subst 16920 16922 16844 16929 16940
refl 16916
law 16942
subst 16919 16915 16844 16941 16943
+ 16358 16381
+ 16357 16410
= 16945 16946
spec 16937 16335 16938
spec 16947 16518 16948
subst 16914 16916 16845 16944 16949
refl 16910
law 16951
subst 16913 16909 16845 16950 16952
+ 16358 16374
+ 3541 16410
= 16954 16955
spec 16937 64 16938
spec 16956 16836 16957
subst 16908 16910 16846 16953 16958
refl 16904
law 16960
subst 16907 16903 16846 16959 16961
+ 16761 1
+ 17 16410
= 16963 16964
spec 1917 502 1918
spec 16965 16837 16966
subst 16842 16904 16847 16962 16967
subst 16842 16847 16759 16902 16968
* 51 16398
* 16828 16398
+ 16970 16971
* 51 16761
* 16832 16761
+ 16973 16974
= 16975 1
+ 16398 16971
+ 16761 16974
= 16978 16963
= 16974 1
+ 16335 16339
+ 16712 16981
+ 16357 16362
+ 16714 16983
= 16984 1
+ 16336 16981
+ 64 16986
+ 16359 16983
+ 3541 16988
= 16989 16374
+ 16359 16381
+ 16357 16388
= 16991 16992
+ 16449 1
+ 5 16994
= 16452 16995
all 16996
spec 34 16336 1666
spec 16997 16335 16998
spec 16993 16339 16999
refl 16987
law 17001
subst 16990 16986 16836 17000 17002
spec 16717 16981 16718
subst 16985 16987 16837 17003 17004
* 3031 16398
+ 16722 17006
* 5 16761
* 16831 16761
+ 17008 17009
= 17010 1
+ 16712 17006
+ 16714 17009
= 17013 16715
= 17009 1
* 3031 5
* 3031 502
+ 17016 17017
* 16831 17
* 16831 16358
+ 17019 17020
= 17021 1
+ 16335 17017
+ 16357 17020
= 17024 16381
= 17020 1
* 127 502
* 1 17027
* 142 16358
* 5 17029
= 17030 59
= 17029 1
* 486 127
* 280 142
= 17034 10534
refl 17033
law 17036
subst 17035 486 502 16733 17037
= 1 17034
* 280 1
* 142 317
= 17040 17041
all 16223
spec 86 127 1666
spec 17043 17 17044
spec 17042 127 17045
subst 17039 17033 17027 17046 17037
subst 17032 17033 16562 17038 17047
subst 17032 16562 16338 16576 17048
refl 17028
law 17050
subst 17031 17027 16338 17049 17051
* 16831 1
* 5 284
= 17053 17054
spec 85 127 16211
spec 17055 502 17056
subst 17026 17028 16339 17052 17057
refl 17023
law 17059
subst 17025 17017 16339 17058 17060
+ 1 17020
= 17021 17062
= 17019 1
* 1 163
* 5 161
= 17066 59
spec 16731 5 16732
refl 17065
law 17069
subst 17067 163 10559 17068 17070
spec 17055 5 17056
subst 17064 17065 16335 17071 17072
refl 17018
law 17074
subst 17063 17016 16335 17073 17075
subst 17022 17023 16981 17061 17076
* 16831 25
+ 17019 17053
= 17078 17079
* 17 353
* 17081 8
* 17081 5
* 17081 1
+ 17083 17084
= 17082 17085
all 17086
spec 74 3031 1666
spec 17087 5 17088
spec 17080 502 17089
subst 17015 17018 16981 17077 17090
refl 17012
law 17092
subst 17014 17006 16981 17091 17093
+ 1 17009
= 17010 17095
refl 17007
law 17097
subst 17096 16722 16712 16727 17098
subst 17011 17012 16982 17094 17099
* 16832 1
+ 59 17053
= 17101 17102
spec 79 3031 15813
spec 17103 16398 17104
subst 16980 17007 16982 17100 17105
subst 16980 16982 16837 17005 17106
refl 16977
law 17108
subst 16979 16971 16837 17107 17109
+ 1 16974
= 16975 17111
= 16973 1
* 51 502
+ 709 17114
* 51 16358
+ 2527 17116
= 17117 1
+ 5 17114
+ 17 17116
= 17120 25
spec 56 502 1666
refl 17119
law 17123
subst 17121 17114 502 17122 17124
+ 1 17116
= 17117 17126
refl 17115
law 17128
subst 17127 709 5 2568 17129
subst 17118 17119 16398 17125 17130
* 51 25
+ 2527 55
= 17132 17133
spec 2839 5 2840
spec 17134 502 17135
subst 17113 17115 16398 17131 17136
refl 16972
law 17138
subst 17112 16970 16398 17137 17139
subst 16976 16977 16838 17110 17140
* 16833 1
+ 55 17101
= 17142 17143
spec 2584 16828 2585
spec 17144 16398 17145
subst 16835 16972 16838 17141 17146
subst 16835 16838 16759 16969 17147
* 16829 928
* 16833 281
= 17150 17142
refl 17149
law 17152
subst 17151 928 16398 16737 17153
* 1 281
= 16332 17155
= 1143 1
+ 16828 51
+ 16832 51
= 17159 1
+ 51 3031
+ 1 17161
+ 5 231
= 17163 1970
spec 34 1 1666
spec 33 51 17165
spec 17164 3031 17166
+ 3031 51
+ 1 17168
+ 16831 51
+ 5 17170
= 17171 8
+ 16831 1
+ 1 16831
= 17173 17174
spec 15 3031 1666
spec 17175 51 17176
refl 17169
law 17178
subst 17172 17168 17161 17177 17179
+ 16832 1
+ 5 17173
= 17181 17182
spec 22 3031 15690
spec 17183 51 17184
subst 17160 17169 17162 17180 17185
subst 17160 17162 16829 17167 17186
s 16828
= 1 17159
+ 16828 0
s 17190
+ 16832 0
s 17192
= 17193 208
add0 16828
law 17195
refl 17191
law 17197
subst 17194 17190 16828 17196 17198
addS 16828 0
law 17200
subst 17160 17191 17188 17199 17201
refl 17158
law 17203
subst 17189 17158 17188 17202 17204
= 1143 208
= 1045 1
* 10451 1
* 10609 5
= 17209 1
+ 55 317
+ 709 282
= 17212 1
+ 1 317
+ 5 282
= 17215 8
spec 16731 1 16732
refl 17214
law 17218
subst 17216 317 3031 17217 17219
+ 1 282
= 17212 17221
refl 17211
law 17223
subst 17222 55 1 10594 17224
subst 17213 17214 16828 17220 17225
* 10609 1
+ 55 284
= 17227 17228
spec 2584 127 2585
spec 17229 1 17230
subst 17210 17211 16828 17226 17231
= 1045 64
refl 248
law 17234
subst 17233 243 10451 16705 17235
subst 17207 17208 16828 17232 17236
refl 927
law 17238
subst 17206 248 16828 17237 17239
subst 17157 17188 17158 17205 17240
subst 17157 17158 16829 17187 17241
refl 929
law 17243
subst 17156 927 16829 17242 17244
subst 16827 17149 16830 17154 17245
subst 16827 16830 16759 17148 17246
refl 930
law 17248
subst 16826 929 16759 17247 17249
subst 16334 16760 16345 16825 17250
subst 16334 16345 934 16755 17251
gen 17252
gen 17253
gen 17254
gen 17255
mp 939 16331 17256
intro 17257
imp 265 15104
all 17259
imp 17260 89
all 17261
imp 17262 89
imp 219 17263
all 17264
spec 17264 1 1666
spec 107 1 1666
mp 107 17266 17267
intro 17268
imp 247 15104
all 17270
imp 17271 89
all 17272
imp 17273 89
imp 439 17274
imp 17264 17275
all 17276
imp 3347 917
all 17278
imp 17279 89
all 17280
imp 17281 89
imp 112 17282
ind 17264
* 6 127
s 17285
* 17286 1
* 729 0
s 17288
= 17287 17289
imp 17290 89
all 17291
imp 17292 89
imp 3347 17293
all 17294
spec 17280 0 1666
mp 17295 17296 3371
intro 17297
intro 17298
mp 17283 17284 17299
spec 14332 5 14333
mp 117 17301 14335
mp 439 17302 1666
mp 219 1666 17303
= 7 647
imp 17305 89
all 17306
imp 17307 89
* 13809 17
s 17309
= 15114 17310
imp 17311 89
all 17312
imp 17313 89
imp 17308 17314
all 17315
imp 17316 89
all 17317
imp 17318 89
* 871 5
= 17320 15317
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
all 17325
= 128 127
imp 17327 89
all 17328
imp 17329 89
* 996 5
= 17331 15328
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 3489 17338
imp 15265 17339
imp 13807 17340
imp 9752 17341
imp 13359 13857
imp 235 17343
all 17344
* 1162 5
s 15353
= 17346 17347
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 439 17354
imp 13938 17355
imp 17345 17356
imp 13853 17357
all 17358
= 231 1001
imp 17360 89
all 17361
imp 17362 89
= 59 1167
imp 17364 89
all 17365
imp 17366 89
imp 855 17367
imp 235 17368
all 17369
* 1195 5
* 13069 1
s 17372
= 17371 17373
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 439 17380
imp 866 17381
imp 17370 17382
imp 17363 17383
all 17384
all 17385
spec 887 127 1666
spec 17386 17 17387
spec 17359 17 17388
spec 17342 5 17389
mp 851 17390 1666
mp 862 17391 1666
spec 107 17 1666
mp 17330 17392 17393
mp 456 17394 1666
= 7 1040
imp 17396 89
all 17397
imp 17398 89
* 15458 17
s 17400
= 15490 17401
imp 17402 89
all 17403
imp 17404 89
imp 17399 17405
all 17406
imp 17407 89
all 17408
imp 17409 89
= 7 1246
imp 17411 89
all 17412
imp 17413 89
* 14082 1
* 14113 17
s 17416
= 17415 17417
imp 17418 89
all 17419
imp 17420 89
imp 17414 17421
all 17422
imp 17423 89
all 17424
imp 17425 89
* 142 17401
+ 17427 17
* 15458 17428
s 17429
= 15490 17430
imp 17431 89
all 17432
imp 17433 89
imp 17399 17434
all 17435
* 17 15317
+ 17437 1
spec 17424 17438 1666
* 1195 1
= 17440 5
imp 17441 89
all 17442
imp 17443 89
s 15566
* 15163 17445
* 127 17445
+ 17447 5
* 13809 17448
s 17449
= 1 17430
* 15458 1
s 17452
* 142 17453
+ 17454 1
* 15458 17455
s 17456
* 15460 17453
= 17457 17458
* 14113 1
s 17460
* 5 17461
+ 17462 1
* 14113 17463
s 17464
* 14113 5
s 17466
* 17467 17461
= 17465 17468
all 17469
spec 898 13809 1666
spec 17470 127 17471
spec 17459 5 17472
refl 17450
law 17474
subst 17451 17450 17446 17473 17475
= 1 142
imp 17477 89
* 15460 17401
= 15490 17479
imp 17480 89
all 17481
imp 17482 89
* 14113 353
s 17484
= 17440 17485
imp 17486 89
all 17487
imp 17488 89
* 17485 5
= 17440 17490
imp 17491 89
all 17492
imp 17493 89
imp 17489 17494
= 15410 17
imp 17496 89
all 17497
imp 17498 89
= 15410 69
imp 17500 89
all 17501
imp 17502 89
imp 17499 17503
all 17504
* 208 516
s 17506
spec 792 17507 1666
spec 17505 15163 17508
spec 17495 17445 17509
= 7 353
imp 17511 89
all 17512
imp 17513 89
= 17415 17485
imp 17515 89
all 17516
imp 17517 89
imp 15487 17518
spec 17519 1 1666
spec 225 1 1666
spec 224 142 17521
spec 589 1 1666
spec 588 142 17523
mp 17399 17524 1666
mp 13216 17522 17525
mp 17478 17526 1666
mp 17514 17520 17527
mp 15494 17510 17528
mp 17483 1666 17529
intro 17530
* 14113 127
s 17532
* 17485 17533
= 17415 17534
imp 17535 89
all 17536
imp 17537 89
subst 602 1 142 1666 10861
* 1246 1167
s 17540
* 17541 1
= 17542 5
imp 17543 89
all 17544
imp 17545 89
* 17445 15163
= 1 17479
* 15460 1
* 1 15460
= 17549 17550
spec 66 15163 1666
spec 17551 17445 17552
refl 17446
law 17554
subst 17548 17446 17547 17553 17555
* 13039 1
= 17557 17401
imp 17558 89
all 17559
imp 17560 89
= 17542 17533
imp 17562 89
all 17563
imp 17564 89
* 17533 5
= 17542 17566
imp 17567 89
all 17568
imp 17569 89
imp 17565 17570
* 3198 1200
s 17572
* 17573 1
= 17574 17
imp 17575 89
all 17576
imp 17577 89
= 17574 69
imp 17579 89
all 17580
imp 17581 89
imp 17578 17582
all 17583
spec 792 13010 1666
spec 17584 17445 17585
spec 17571 15163 17586
* 13010 17
= 17588 17445
spec 17559 17 1666
mp 17589 17590 1666
intro 17591
mp 17561 17587 17592
subst 17546 17547 17446 17556 17593
subst 17538 142 1 17539 17594
mp 17483 1666 17595
intro 17596
mp 17478 17531 17597
intro 17598
dne 17599
subst 17444 17446 17450 17476 17600
intro 17601
gen 17602
mp 17436 17439 17603
intro 17604
mp 17426 1666 17605
intro 17606
gen 17607
mp 17323 1666 17608
intro 17609
dne 17610
mp 17410 1666 17611
intro 17612
gen 17613
mp 17326 17395 17614
intro 17615
dne 17616
mp 17319 1666 17617
intro 17618
gen 17619
mp 17262 17304 17620
intro 17621
dne 17622
intro 17623
intro 17624
gen 17625
mp 17277 17300 17626
mp 17265 17269 17627
intro 17628
intro 17629
gen 17630
gen 17631
mp 926 17258 17632
intro 17633
s 163
* 17 17635
+ 17636 5
* 127 17637
s 17638
= 17639 1
* 17 17
* 5 17641
* 1 17642
+ 2649 3541
+ 17643 17644
+ 51 17645
s 486
* 17647 17635
= 1 17648
= 17648 1
+ 51 3541
+ 51 2649
* 17651 17652
+ 51 502
+ 51 10559
* 17654 17655
= 17656 1
+ 17643 3541
+ 17652 17658
* 5 16338
+ 17660 502
+ 17655 17661
= 17662 1
+ 2649 17658
+ 51 17664
+ 10559 17661
+ 51 17666
= 17667 231
+ 17660 1
+ 10559 17669
+ 17660 10561
= 17670 17671
+ 500 8
+ 500 1
+ 5 17674
= 17673 17675
all 17676
spec 34 2649 1666
spec 17677 17643 17678
spec 17672 3541 17679
refl 17665
law 17681
subst 17668 17664 17645 17680 17682
+ 17655 1
+ 51 10561
= 17684 17685
spec 1972 2649 1973
spec 17686 17658 17687
subst 17663 17665 17646 17683 17688
* 51 17652
* 3541 17652
+ 17690 17691
* 51 17655
* 502 17655
+ 17693 17694
= 17695 1
+ 17652 17691
+ 17655 17694
= 17698 17684
= 17694 1
+ 3541 17643
+ 502 1
+ 1 502
= 17702 17703
spec 15 3541 1666
spec 17704 17643 17705
* 3541 2649
+ 16634 17707
* 502 51
* 502 10559
+ 17709 17710
= 17711 1
+ 3541 17707
+ 502 17710
= 17714 17702
= 17710 1
* 1 17641
* 5 17717
* 5 16337
* 17 17719
= 17720 1
* 64 17641
spec 16643 17641 16644
* 59 17641
* 69 16337
* 1 16337
= 17725 17726
= 70 2649
spec 66 5 1666
spec 17728 1 17729
refl 17724
law 17731
subst 17727 59 64 17730 17732
= 1 17725
* 163 1
* 127 59
= 17735 17736
all 17737
spec 86 5 1666
spec 17738 1 17739
spec 84 17641 17740
subst 17734 17724 17718 17741 17732
subst 17721 17724 17722 17733 17742
subst 17721 17722 17643 17723 17743
* 17 2649
* 5 17745
* 127 10559
* 17 17747
= 17748 70
= 17747 1
* 2649 17
* 10559 1
* 5 317
= 17752 17753
spec 85 17 16211
spec 17754 17 17755
* 70 17
* 163 127
= 17758 3031
refl 17757
law 17760
subst 17759 70 2649 10572 17761
= 1 17758
spec 16573 1 16574
spec 17737 17 17764
subst 17763 17757 17745 17765 17761
subst 17750 17757 17751 17762 17766
subst 17750 17751 17717 17756 17767
refl 17746
law 17769
subst 17749 17745 17717 17768 17770
* 17 317
= 16661 17772
spec 17738 17 17739
spec 17773 2649 17774
subst 17716 17746 17718 17771 17775
subst 17716 17718 17643 17744 17776
refl 17713
law 17778
subst 17715 17707 17643 17777 17779
+ 1 17710
= 17711 17781
spec 53 3541 1666
refl 17708
law 17784
subst 17782 16634 3541 17783 17785
subst 17712 17713 17701 17780 17786
* 502 231
+ 17709 16661
= 17788 17789
* 16358 8
* 16358 5
+ 17792 16567
= 17791 17793
all 17794
spec 74 3541 1666
spec 17795 51 17796
spec 17790 2649 17797
subst 17700 17708 17701 17787 17798
subst 17700 17701 17658 17706 17799
refl 17697
law 17801
subst 17699 17691 17658 17800 17802
+ 1 17694
= 17695 17804
= 17693 1
* 51 2649
+ 2817 17807
* 51 10559
+ 2817 17809
= 17810 1
+ 51 17807
+ 51 17809
= 17813 231
spec 56 2649 1666
refl 17812
law 17816
subst 17814 17807 2649 17815 17817
+ 1 17809
= 17810 17819
refl 17808
law 17821
subst 17820 2817 51 2828 17822
subst 17811 17812 17652 17818 17823
spec 2835 2649 2841
subst 17806 17808 17652 17824 17825
refl 17692
law 17827
subst 17805 17690 17652 17826 17828
subst 17696 17697 17659 17803 17829
* 17654 1
+ 55 16661
= 17831 17832
spec 2584 3541 2585
spec 17833 17652 17834
subst 17657 17692 17659 17830 17835
subst 17657 17659 17646 17689 17836
* 17651 889
* 17654 17635
= 17839 17831
= 17635 1
+ 2649 51
+ 1 10559
= 10561 17843
spec 15 2649 1666
spec 17844 51 17845
s 2649
+ 10559 51
= 1 17848
= 17848 1
+ 2649 0
s 17851
+ 10559 0
s 17853
= 17854 208
add0 2649
law 17856
refl 17852
law 17858
subst 17855 17851 2649 17857 17859
addS 2649 0
law 17861
subst 17850 17852 17847 17860 17862
refl 17842
law 17864
subst 17849 17842 17847 17863 17865
= 17635 208
refl 889
law 17868
subst 17867 70 2649 10572 17869
subst 17841 17847 17842 17866 17870
subst 17841 17842 17652 17846 17871
refl 17838
law 17873
subst 17840 889 17652 17872 17874
* 1 17635
= 17648 17876
= 17647 1
+ 3541 51
spec 17704 51 17705
s 3541
+ 502 51
= 1 17882
= 17882 1
+ 3541 0
s 17885
+ 502 0
s 17887
= 17888 208
add0 3541
law 17890
refl 17886
law 17892
subst 17889 17885 3541 17891 17893
addS 3541 0
law 17895
subst 17884 17886 17881 17894 17896
refl 17879
law 17898
subst 17883 17879 17881 17897 17899
= 17647 208
refl 894
law 17902
subst 17901 69 3541 3549 17903
subst 17878 17881 17879 17900 17904
subst 17878 17879 17651 17880 17905
refl 895
law 17907
subst 17877 894 17651 17906 17908
subst 17650 17838 17653 17875 17909
subst 17650 17653 17646 17837 17910
subst 17649 895 17646 17911 17908
+ 17645 51
+ 10559 502
+ 17660 17914
+ 17915 51
= 17916 1
+ 51 17644
+ 17643 17918
+ 17660 231
+ 51 17669
= 17920 17921
* 17 16361
+ 17923 8
+ 17923 1
+ 5 17925
= 17924 17926
all 17927
spec 34 17643 1666
spec 17928 51 17929
spec 17922 17644 17930
+ 17644 51
+ 17643 17932
+ 17914 51
+ 17660 17934
= 17935 17669
= 17934 1
+ 2649 17651
+ 10559 231
= 17939 17685
spec 17677 51 17678
spec 17940 3541 17941
+ 2649 17879
+ 10559 17882
= 17944 10561
refl 17943
law 17946
subst 17945 17879 17651 17880 17947
+ 17914 1
+ 10559 17702
= 17949 17950
+ 500 5
+ 17952 1
= 17953 17673
all 17954
spec 23 2649 1666
spec 17955 3541 17956
spec 17951 51 17957
subst 17937 17943 17938 17948 17958
subst 17937 17938 17918 17942 17959
refl 17933
law 17961
subst 17936 17932 17918 17960 17962
+ 17915 1
+ 17660 17949
= 17964 17965
+ 17923 5
+ 17967 1
= 17968 17924
all 17969
spec 23 17643 1666
spec 17970 17644 17971
spec 17966 51 17972
subst 17917 17933 17919 17963 17973
subst 17917 17919 17646 17931 17974
s 17645
= 1 17916
+ 17645 0
s 17978
+ 17915 0
s 17980
= 17981 208
add0 17645
law 17983
refl 17979
law 17985
subst 17982 17978 17645 17984 17986
addS 17645 0
law 17988
subst 17917 17979 17976 17987 17989
refl 17913
law 17991
subst 17977 17913 17976 17990 17992
= 17639 208
= 17638 1
* 1 3541
+ 17996 5
+ 1 17997
* 17 17998
* 5 502
+ 18000 17
+ 5 18001
* 127 18002
= 18003 1
* 17 17997
+ 70 18005
* 127 18001
+ 163 18007
= 18008 1
+ 2649 18005
+ 10559 18007
= 18011 10561
= 18007 1
* 17 17996
+ 18014 69
* 127 18000
+ 18016 486
= 18017 1
+ 17643 69
+ 17660 486
= 18020 17669
refl 18019
law 18022
subst 18021 69 3541 3549 18023
+ 1 486
= 18017 18025
= 18016 1
* 17 3541
* 1 18028
* 5 17027
= 18030 59
= 17027 1
* 3541 17
spec 17773 17 17774
* 69 17
= 17033 3031
refl 18035
law 18037
subst 18036 69 3541 3549 18038
= 1 17033
* 486 1
* 127 70
= 18041 18042
spec 16573 5 16574
spec 18043 17 18044
subst 18040 18035 18028 18045 18038
subst 18032 18035 18033 18039 18046
subst 18032 18033 17642 18034 18047
refl 18029
law 18049
subst 18031 18028 17642 18048 18050
* 2649 3541
spec 17754 3541 17755
* 70 3541
* 163 502
= 18055 16336
refl 18054
law 18057
subst 18056 70 2649 10572 18058
= 1 18055
spec 17737 3541 17764
subst 18060 18054 18014 18061 18058
subst 18027 18054 18052 18059 18062
subst 18027 18052 18029 18053 18063
subst 18027 18029 17643 18051 18064
refl 18015
law 18066
subst 18026 18014 17643 18065 18067
subst 18018 18019 17658 18024 18068
+ 18000 1
* 127 18070
+ 18016 317
= 18071 18072
spec 3099 17996 3100
spec 18073 5 18074
subst 18013 18015 17658 18069 18075
refl 18010
law 18077
subst 18012 18005 17658 18076 18078
+ 1 18007
= 18008 18080
refl 18006
law 18082
subst 18081 70 2649 10572 18083
subst 18009 18010 17664 18079 18084
spec 3099 1 3100
spec 15755 17997 18086
subst 18004 18006 17664 18085 18087
subst 18004 17664 17645 17680 18088
= 17638 317
= 17637 1
+ 17997 1
+ 18001 5
= 18093 1
+ 17996 13
+ 18000 8
+ 5 18070
= 18096 18097
* 17 16358
+ 18099 8
+ 18099 1
+ 5 18101
= 18100 18102
all 18103
spec 34 17996 1666
spec 18104 1 18105
spec 18098 5 18106
+ 17996 8
+ 18000 18
= 18109 18070
refl 18108
law 18111
subst 18110 8 13 15935 18112
+ 18001 1
+ 18000 25
= 18114 18115
+ 18099 5
+ 18117 1
= 18118 18100
all 18119
spec 23 17996 1666
spec 18120 5 18121
spec 18116 1 18122
subst 18094 18108 18095 18113 18123
subst 18094 18095 17998 18107 18124
= 17637 13
= 17636 1
* 5 17652
* 17 17655
= 18129 1
+ 5 17996
spec 1907 17996 1908
* 5 2649
+ 10675 18133
* 17 10559
+ 3039 18135
= 18136 1
+ 5 18133
+ 17 18135
= 18139 25
= 18135 1
* 64 17
spec 16643 17 16644
* 59 17
* 69 127
= 18145 3031
refl 18144
law 18147
subst 18146 59 64 17730 18148
= 1 18145
spec 84 17 17740
subst 18150 18144 18133 18151 18148
subst 18141 18144 18142 18149 18152
subst 18141 18142 17996 18143 18153
refl 18138
law 18155
subst 18140 18133 17996 18154 18156
+ 1 18135
= 18136 18158
refl 18134
law 18160
subst 18159 10675 5 15765 18161
subst 18137 18138 18131 18157 18162
spec 15772 2649 15773
subst 18130 18134 18131 18163 18164
subst 18130 18131 17997 18132 18165
= 17636 70
refl 890
law 18168
subst 18167 889 17652 17872 18169
subst 18127 18128 17997 18166 18170
refl 891
law 18172
subst 18126 890 17997 18171 18173
subst 18091 18092 17998 18125 18174
refl 892
law 18176
subst 18090 891 17998 18175 18177
subst 17995 17999 17645 18089 18178
refl 893
law 18180
subst 17994 892 17645 18179 18181
subst 17640 17976 17913 17993 18182
subst 17640 17913 17646 17975 18183
subst 17640 17646 895 17912 18184
gen 18185
gen 18186
gen 18187
mp 899 17634 18188
intro 18189
* 12383 5
* 13010 1
s 18192
= 18191 18193
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
= 58 353
imp 18201 89
all 18202
spec 13806 208 1666
spec 241 1 1666
mp 241 18204 18205
= 128 142
imp 18207 89
all 18208
imp 18209 89
imp 1112 201
imp 13661 18211
spec 3360 17 3361
spec 18212 127 18213
+ 208 5
= 18215 17
spec 263 5 1666
+ 6 17
= 18218 1
+ 51 13
+ 183 5
= 1 18221
= 18221 1
+ 2268 5
= 18224 1
+ 51 18
= 18226 231
refl 1970
law 18228
subst 18227 8 13 15935 18229
spec 2748 1 2749
subst 18225 1970 18220 18230 18231
= 18221 13
refl 7
law 18234
subst 18233 6 1899 2926 18235
subst 18223 1969 18220 18232 18236
subst 18222 7 18220 18237 18235
+ 231 5
spec 1972 1 1973
spec 1971 5 18240
= 18218 42
= 6 1
spec 15 1 1666
spec 14 51 18244
= 1 1902
= 1902 1
s 3450
= 2911 208
add0 1
law 18250
refl 18248
law 18252
subst 18249 3450 1 18251 18253
addS 1 0
law 18255
subst 18247 18248 208 18254 18256
refl 2013
law 18258
subst 18246 2013 208 18257 18259
subst 18243 2013 231 18245 18260
refl 18215
law 18262
subst 18242 208 231 18261 18263
subst 18219 18239 18220 18241 18264
subst 18219 18220 7 18238 18265
subst 18219 7 17 1666 18266
mp 18216 18217 18267
intro 18268
mp 265 18214 18269
mp 18210 18270 1666
mp 3489 18206 18271
* 13960 5
s 17557
= 18273 18274
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
* 12383 1
* 12382 12382
* 12382 18283
s 18284
= 18282 18285
imp 18286 89
all 18287
= 231 12382
imp 18289 89
all 18290
imp 18291 89
spec 839 867 1666
spec 11340 353 11341
mp 11330 18294 11343
mp 13853 18295 1666
mp 18292 18293 18296
* 1040 1167
s 18298
* 18299 5
s 17542
= 18300 18301
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
* 647 17
* 647 13959
* 18309 18310
+ 18311 5
* 13960 18312
= 18313 18274
imp 18314 89
all 18315
imp 18316 89
* 243 12382
* 10102 18318
+ 18319 1
spec 18306 18320 1666
* 12383 18320
* 13010 18319
s 18323
= 18322 18324
spec 18315 18319 1666
= 18313 1
* 12383 18319
+ 18328 18282
* 13960 18311
+ 18330 18273
= 18331 1
+ 18328 18285
* 13959 13959
* 13959 18334
s 18335
+ 18330 18336
= 18337 1
* 995 18319
s 18339
+ 18328 18340
* 12948 18311
s 18342
+ 18330 18343
= 18344 1
+ 12383 995
* 18346 18319
s 18347
+ 13960 12948
* 18349 18311
s 18350
* 1 18311
s 18352
= 18351 18353
= 1 13039
= 13039 1
+ 243 183
* 18357 516
s 18358
+ 647 243
* 18360 1001
s 18361
= 18362 1
+ 12382 995
s 18364
= 1 18349
+ 13960 1
+ 13959 1
s 18368
= 18367 18369
spec 11 12382 1666
spec 18370 995 18371
refl 18346
law 18373
subst 18366 18346 18365 18372 18374
= 18362 208
* 18360 1
+ 1048 248
= 18377 18378
+ 1040 5
* 18380 1
+ 10988 59
= 18381 18382
all 18383
spec 80 243 1666
spec 18384 183 18385
spec 18379 516 18386
refl 18359
law 18388
subst 18376 18358 18364 18387 18389
subst 18363 18365 18346 18375 18390
* 1 1001
s 18392
= 13039 18393
+ 243 17
s 18395
= 1 18360
addS 243 17
law 18398
refl 18357
law 18400
subst 18397 18357 18396 18399 18401
= 1040 208
+ 647 127
= 1 18404
refl 18395
law 18406
subst 18405 18395 142 1666 18407
refl 647
law 18409
subst 18403 142 18395 18408 18410
subst 15904 18396 18357 18402 18411
refl 13010
law 18413
subst 18394 647 18357 18412 18414
subst 18356 18359 18346 18391 18415
subst 18355 13010 18346 18416 18414
refl 18348
law 18418
subst 18354 18346 13010 18417 18419
+ 18328 18339
s 18421
+ 18330 18342
s 18423
= 18424 208
= 1 18350
* 18349 1
* 13960 1
* 12948 1
+ 18428 18429
= 18427 18430
+ 18299 5
* 18432 1
* 18299 1
+ 18434 59
= 18433 18435
all 18436
spec 80 12383 1666
spec 18437 995 18438
spec 18431 18319 18439
refl 18347
law 18441
subst 18426 18347 18421 18440 18442
refl 18422
law 18444
subst 18425 18421 18347 18443 18445
addS 18328 18339
law 18447
subst 18345 18422 18348 18446 18448
subst 18345 18348 18324 18420 18449
+ 18330 208
= 18337 18451
= 1 18342
= 18342 1
* 183 10102
* 516 18318
* 18455 18456
* 1001 18310
* 1 18458
= 18459 18335
* 243 18309
= 1 18461
= 18461 1
* 243 743
* 647 12133
= 18465 1048
refl 18464
law 18467
subst 18466 743 516 1666 18468
+ 18000 10559
+ 3541 18470
+ 5 18471
= 1 18465
= 18465 1
+ 5 3541
* 10451 18475
* 10609 16340
= 18477 1
+ 18475 18470
+ 16340 1
+ 17 17702
= 18480 18481
spec 1917 3541 1918
spec 18482 18470 18483
* 51 18475
* 127 18475
+ 18485 18486
* 51 16340
* 142 16340
+ 18488 18489
= 18490 1
+ 18475 18486
+ 16340 18489
= 18493 18480
= 18489 1
+ 10559 18000
+ 1 500
= 17674 18497
spec 15 10559 1666
spec 18498 18000 18499
* 127 3541
+ 163 18501
* 142 502
+ 161 18503
= 18504 1
+ 10559 18501
+ 500 18503
= 18507 17674
= 18503 1
* 5 486
* 17 280
= 18511 70
refl 18510
law 18513
subst 18512 486 502 16733 18514
* 10559 17
* 500 1
* 17 284
= 18517 18518
spec 17738 127 17739
spec 18519 17 18520
* 163 17
* 161 127
= 18523 3031
refl 18522
law 18525
subst 18524 163 10559 17068 18526
= 1 18523
* 161 1
* 142 70
= 18529 18530
spec 17043 5 17044
spec 18531 17 18532
subst 18528 18522 18501 18533 18526
subst 18509 18522 18516 18527 18534
subst 18509 18516 18510 18521 18535
subst 18509 18510 18000 18515 18536
refl 18506
law 18538
subst 18508 18501 18000 18537 18539
+ 1 18503
= 18504 18541
refl 18502
law 18543
subst 18542 163 10559 17068 18544
subst 18505 18506 18496 18540 18545
* 142 25
+ 161 284
= 18547 18548
* 353 8
+ 354 357
= 18550 18551
all 18552
spec 74 127 1666
spec 18553 5 18554
spec 18549 3541 18555
subst 18495 18502 18496 18546 18556
subst 18495 18496 18470 18500 18557
refl 18492
law 18559
subst 18494 18486 18470 18558 18560
+ 1 18489
= 18490 18562
= 18488 1
* 51 3541
+ 709 18565
+ 2527 17114
= 18567 1
+ 5 18565
+ 17 17114
= 18570 25
spec 56 3541 1666
refl 18569
law 18573
subst 18571 18565 3541 18572 18574
+ 1 17114
= 18567 18576
refl 18566
law 18578
subst 18577 709 5 2568 18579
subst 18568 18569 18475 18575 18580
spec 17134 3541 17135
subst 18564 18566 18475 18581 18582
refl 18487
law 18584
subst 18563 18485 18475 18583 18585
subst 18491 18492 18479 18561 18586
spec 17229 18475 17230
subst 18478 18487 18479 18587 18588
subst 18478 18479 18472 18484 18589
* 10451 743
* 10609 12133
= 18592 17227
= 12133 1
* 2268 5
* 10451 17
= 18596 1
+ 709 69
+ 2527 486
= 18599 1
+ 5 69
+ 17 486
= 18602 25
refl 18601
law 18604
subst 18603 69 3541 3549 18605
= 18599 18025
refl 18598
law 18608
subst 18607 709 5 2568 18609
subst 18600 18601 18475 18606 18610
= 17208 17211
spec 2584 17 2585
spec 18612 5 18613
subst 18597 18598 18475 18611 18614
= 12133 2649
= 243 1
spec 13476 51 13477
= 1 10454
= 10454 1
= 16692 208
refl 2913
law 18622
subst 18621 2912 17 10269 18623
addS 17 0
law 18625
subst 18620 2913 183 18624 18626
refl 1904
law 18628
subst 18619 1904 183 18627 18629
subst 18617 1904 2268 18618 18630
refl 743
law 18632
subst 18616 183 2268 18631 18633
subst 18594 18595 18475 18615 18634
refl 18591
law 18636
subst 18593 743 18475 18635 18637
* 1 12133
= 18465 18639
subst 18640 243 10451 16705 18468
subst 18474 18591 18476 18638 18641
subst 18474 18476 18472 18590 18642
subst 18473 18464 18472 18643 18468
+ 5 10559
* 2268 18645
+ 17 500
* 10451 18647
= 18648 1
+ 3541 18000
+ 18645 18650
+ 502 18099
+ 18647 18652
= 18653 1
+ 10559 18650
+ 5 18655
+ 500 18652
+ 17 18657
= 18658 25
= 18657 1
+ 3541 18496
+ 500 18099
+ 502 18662
= 18663 17702
refl 18661
law 18665
subst 18664 18496 18470 18500 18666
+ 500 17702
+ 502 17674
= 18668 18669
+ 16465 8
+ 16465 1
+ 5 18672
= 18671 18673
all 18674
spec 34 10559 1666
spec 18675 3541 18676
spec 18670 18000 18677
subst 18660 18661 18471 18667 18678
refl 18656
law 18680
subst 18659 18655 18471 18679 18681
+ 18647 1
+ 17 17674
= 18683 18684
spec 1917 10559 1918
spec 18685 18650 18686
subst 18654 18656 18472 18682 18687
* 51 18645
* 17 18645
+ 18689 18690
* 51 18647
* 127 18647
+ 18692 18693
= 18694 1
+ 18645 18690
+ 18647 18693
= 18697 18683
= 18693 1
+ 69 18135
* 127 500
+ 486 18701
= 18702 1
+ 3541 18135
+ 502 18701
= 18705 17702
= 18701 1
* 3541 127
spec 17773 127 17774
* 486 142
= 18710 10534
refl 18145
law 18712
subst 18711 69 3541 3549 18713
= 1 18710
spec 18043 127 18044
subst 18715 18145 18135 18716 18713
subst 18707 18145 18708 18714 18717
subst 18707 18708 18000 18709 18718
refl 18704
law 18720
subst 18706 18135 18000 18719 18721
+ 1 18701
= 18702 18723
refl 18700
law 18725
subst 18724 69 3541 3549 18726
subst 18703 18704 18650 18722 18727
* 127 25
+ 486 317
= 18729 18730
spec 3099 5 3100
spec 18731 10559 18732
subst 18699 18700 18650 18728 18733
refl 18696
law 18735
subst 18698 18690 18650 18734 18736
+ 1 18693
= 18694 18738
= 18692 1
+ 709 17809
* 51 500
+ 2527 18742
= 18743 1
+ 5 17809
+ 17 18742
= 18746 25
spec 56 10559 1666
refl 18745
law 18749
subst 18747 17809 10559 18748 18750
+ 1 18742
= 18743 18752
refl 18741
law 18754
subst 18753 709 5 2568 18755
subst 18744 18745 18645 18751 18756
spec 17134 10559 17135
subst 18740 18741 18645 18757 18758
refl 18691
law 18760
subst 18739 18689 18645 18759 18761
subst 18695 18696 18651 18737 18762
spec 18612 18645 18613
subst 18649 18691 18651 18763 18764
subst 18649 18651 18472 18688 18765
* 2268 10102
* 10451 18309
= 18768 17208
= 18309 1
* 10451 5
* 10609 17
= 18772 1
+ 709 163
+ 2527 161
= 18775 1
+ 5 163
+ 17 161
= 18778 25
refl 18777
law 18780
subst 18779 163 10559 17068 18781
+ 1 161
= 18775 18783
refl 18774
law 18785
subst 18784 709 5 2568 18786
subst 18776 18777 18645 18782 18787
spec 17229 5 17230
subst 18773 18774 18645 18788 18789
= 18309 2649
refl 10102
law 18792
subst 18791 243 10451 16705 18793
subst 18770 18771 18645 18790 18794
refl 18767
law 18796
subst 18769 10102 18645 18795 18797
* 1 18309
= 18461 18799
refl 18455
law 18801
subst 18800 183 2268 18631 18802
subst 18463 18767 18646 18798 18803
subst 18463 18646 18472 18766 18804
subst 18463 18472 18464 18644 18805
subst 18463 18464 12382 18469 18806
subst 18462 18455 12382 18807 18802
* 13959 1
= 18809 18335
= 1 18458
= 18458 1
* 516 243
* 18813 12382
* 1001 647
* 18815 13959
* 1 13959
= 18816 18817
* 1001 1
= 18819 18392
spec 66 516 1666
spec 18820 243 18821
refl 18814
law 18823
subst 18818 18813 12382 18822 18824
= 1 18816
* 18815 1
* 1001 1048
= 18827 18828
* 1167 5
* 18830 1
* 1167 59
= 18831 18832
all 18833
spec 86 516 1666
spec 18834 243 18835
spec 18829 12382 18836
subst 18826 18814 18456 18837 18824
subst 18812 18814 18283 18825 18838
refl 18456
law 18840
subst 18811 18456 18283 18839 18841
refl 18284
law 18843
subst 18810 18283 18456 18842 18844
subst 18460 12382 18455 18808 18845
* 18309 1
* 12948 18847
* 18461 18819
= 18848 18849
* 12994 59
* 1167 1
* 1045 18852
= 18851 18853
all 18854
* 11002 59
* 1349 70
= 18856 18857
all 18858
all 18859
spec 846 183 1666
spec 18860 516 18861
spec 18855 10102 18862
spec 18850 18318 18863
subst 18454 18457 18284 18846 18864
refl 18339
law 18866
subst 18453 18339 18284 18865 18867
refl 18333
law 18869
subst 18452 18284 18339 18868 18870
subst 18338 18341 18324 18450 18871
+ 18330 1
= 18331 18873
refl 18329
law 18875
subst 18874 18282 18285 1666 18876
subst 18332 18333 18324 18872 18877
+ 18311 1
* 13960 18879
+ 18330 18428
= 18880 18881
* 18299 8
+ 18300 18434
= 18883 18884
all 18885
spec 74 12383 1666
spec 18886 18319 18887
spec 18882 1 18888
subst 18327 18329 18324 18878 18889
mp 18325 18326 18890
intro 18891
mp 18317 18321 18892
intro 18893
mp 18308 1666 18894
intro 18895
gen 18896
mp 18288 18297 18897
intro 18898
dne 18899
mp 18281 1666 18900
intro 18901
gen 18902
mp 18203 18272 18903
intro 18904
dne 18905
mp 18200 1666 18906
intro 18907
gen 18908
mp 438 1666 18909
intro 18910
dne 18911
intro 18912
intro 18913
intro 18914
intro 18915
gen 18916
gen 18917
gen 18918
gen 18919
mp 888 18190 18920
intro 18921
* 280 69
= 18923 1
* 127 83
* 127 69
* 142 18926
= 18927 1
* 127 16642
* 161 163
= 1 18930
spec 18531 70 18532
refl 842
law 18933
subst 18931 842 18929 18932 18934
= 18927 284
= 18926 1
* 17 163
= 1 18938
= 18938 1
= 18938 70
refl 16642
law 18942
subst 18941 70 2649 10572 18943
subst 18940 18133 17996 18154 18944
subst 18939 16642 17996 18945 18943
* 17 64
= 18501 1
* 1 69
= 18510 59
refl 18949
law 18951
subst 18950 69 3541 3549 18952
* 2649 5
spec 17754 5 17755
* 70 5
= 18522 2649
refl 18956
law 18958
subst 18957 70 2649 10572 18959
= 1 18522
spec 17737 5 17764
subst 18961 18956 18947 18962 18959
subst 18948 18956 18954 18960 18963
subst 18948 18954 18949 18955 18964
subst 18948 18949 17996 18953 18965
= 18926 317
refl 83
law 18968
subst 18967 59 64 17730 18969
subst 18937 18947 17996 18966 18970
subst 18937 17996 16642 18946 18971
refl 18925
law 18973
subst 18936 83 16642 18972 18974
subst 18928 18929 842 18935 18975
spec 17042 59 17045
subst 18924 18925 842 18976 18977
gen 18978
gen 18979
gen 18980
gen 18981
mp 847 18922 18982
intro 18983
mp 235 1702 1666
* 17 17641
s 18986
= 1376 18987
imp 18988 89
all 18989
imp 18990 89
s 59
* 6 18992
= 18993 834
spec 18989 18992 1666
s 64
* 208 18996
* 1 1
* 1 18998
s 18999
= 18997 19000
subst 10527 5 208 1666 10529
* 6 5
s 19003
* 12625 19004
= 19005 1
+ 18998 18999
+ 18998 19007
+ 18998 19008
+ 1 19009
+ 1 19010
+ 1 19011
+ 51 19012
+ 51 19013
* 208 208
* 208 19015
s 19016
* 6 6
* 6 19018
s 19019
= 1 19020
= 19020 1
+ 19013 51
+ 832 833
+ 832 19024
+ 832 19025
+ 5 19026
+ 5 19027
+ 5 19028
+ 51 19029
+ 19030 51
= 19031 1
+ 19012 51
+ 51 19033
+ 19029 51
+ 51 19035
= 19036 231
= 19035 1
+ 51 19011
+ 1 19039
spec 17164 19011 17166
+ 19011 51
+ 1 19042
+ 19028 51
+ 5 19044
= 19045 8
= 19044 1
+ 51 19010
+ 1 19048
spec 17164 19010 17166
+ 19010 51
+ 1 19051
+ 19027 51
+ 5 19053
= 19054 8
= 19053 1
+ 51 19009
+ 1 19057
spec 17164 19009 17166
+ 19009 51
+ 1 19060
+ 19026 51
+ 5 19062
= 19063 8
= 19062 1
+ 51 19008
+ 18998 19066
+ 832 231
+ 832 1
+ 51 19069
= 19068 19070
+ 17641 8
+ 17641 1
+ 5 19073
= 19072 19074
all 19075
spec 34 18998 1666
spec 19076 51 19077
spec 19071 19008 19078
+ 19008 51
+ 18998 19080
+ 19025 51
+ 832 19082
= 19083 19069
= 19082 1
+ 51 19007
+ 18998 19086
spec 19071 19007 19078
+ 19007 51
+ 18998 19089
+ 19024 51
+ 832 19091
= 19092 19069
= 19091 1
+ 51 18999
+ 18998 19095
spec 19071 18999 19078
+ 18999 51
+ 18998 19098
+ 833 51
+ 832 19100
= 19101 19069
+ 833 1
+ 1 833
= 19103 19104
spec 15 18999 1666
spec 19105 51 19106
refl 19099
law 19108
subst 19102 19098 19095 19107 19109
+ 19024 1
+ 832 19103
= 19111 19112
+ 17641 5
+ 19114 1
= 19115 19072
all 19116
spec 23 18998 1666
spec 19117 18999 19118
spec 19113 51 19119
subst 19094 19099 19096 19110 19120
subst 19094 19096 19086 19097 19121
refl 19090
law 19123
subst 19093 19089 19086 19122 19124
+ 19025 1
+ 832 19111
= 19126 19127
spec 19117 19007 19118
spec 19128 51 19129
subst 19085 19090 19087 19125 19130
subst 19085 19087 19066 19088 19131
refl 19081
law 19133
subst 19084 19080 19066 19132 19134
+ 19026 1
+ 832 19126
= 19136 19137
spec 19117 19008 19118
spec 19138 51 19139
subst 19065 19081 19067 19135 19140
subst 19065 19067 19057 19079 19141
refl 19061
law 19143
subst 19064 19060 19057 19142 19144
+ 19027 1
+ 5 19136
= 19146 19147
spec 22 19009 15690
spec 19148 51 19149
subst 19056 19061 19058 19145 19150
subst 19056 19058 19048 19059 19151
refl 19052
law 19153
subst 19055 19051 19048 19152 19154
+ 19028 1
+ 5 19146
= 19156 19157
spec 22 19010 15690
spec 19158 51 19159
subst 19047 19052 19049 19155 19160
subst 19047 19049 19039 19050 19161
refl 19043
law 19163
subst 19046 19042 19039 19162 19164
+ 19029 1
+ 5 19156
= 19166 19167
spec 22 19011 15690
spec 19168 51 19169
subst 19038 19043 19040 19165 19170
subst 19038 19040 19013 19041 19171
refl 19034
law 19173
subst 19037 19033 19013 19172 19174
+ 19030 1
+ 51 19166
= 19176 19177
spec 1972 19012 1973
spec 19178 51 19179
subst 19032 19034 19014 19175 19180
s 19013
= 1 19031
+ 19013 0
s 19184
+ 19030 0
s 19186
= 19187 208
add0 19013
law 19189
refl 19185
law 19191
subst 19188 19184 19013 19190 19192
addS 19013 0
law 19194
subst 19032 19185 19182 19193 19195
refl 19023
law 19197
subst 19183 19023 19182 19196 19198
= 19020 208
= 19019 1
+ 1 18998
+ 1 19202
+ 51 19203
* 231 19204
+ 5 832
+ 5 19206
+ 51 19207
* 1899 19208
= 19209 1
+ 1 19008
+ 19204 19211
+ 5 19025
+ 19208 19213
= 19214 1
+ 19203 19211
+ 51 19216
+ 19207 19213
+ 51 19218
= 19219 231
= 19218 1
+ 19202 19211
+ 1 19222
+ 19206 19213
+ 5 19224
= 19225 8
= 19224 1
+ 18998 19211
+ 1 19228
+ 832 19213
+ 5 19230
= 19231 8
+ 832 8
+ 5 19069
= 19233 19234
spec 19076 1 19077
spec 19235 19008 19236
refl 19229
law 19238
subst 19232 19228 19010 19237 19239
+ 19206 1
= 19241 19234
spec 22 18998 15690
spec 19242 19211 19243
subst 19227 19229 19011 19240 19244
refl 19223
law 19246
subst 19226 19222 19011 19245 19247
+ 19207 1
+ 5 19241
= 19249 19250
spec 22 19202 15690
spec 19251 19211 19252
subst 19221 19223 19012 19248 19253
refl 19217
law 19255
subst 19220 19216 19012 19254 19256
+ 19208 1
+ 51 19249
= 19258 19259
spec 1972 19203 1973
spec 19260 19211 19261
subst 19215 19217 19013 19257 19262
* 51 19204
* 1 19204
+ 19264 19265
* 51 19208
* 5 19208
+ 19267 19268
= 19269 1
+ 19204 19265
+ 19208 19268
= 19272 19258
= 19268 1
* 1 19203
+ 52 19275
* 5 19207
+ 10675 19277
= 19278 1
+ 1 19275
+ 5 19277
= 19281 8
= 19277 1
* 1 19202
+ 18998 19284
* 5 19206
+ 832 19286
= 19287 19069
* 5 8
+ 832 59
= 19289 19290
spec 73 1 10685
spec 19291 18998 19292
refl 19285
law 19294
subst 19288 19284 19007 19293 19295
spec 19291 19202 19292
subst 19283 19285 19008 19296 19297
refl 19280
law 19299
subst 19282 19275 19008 19298 19300
+ 1 19277
= 19278 19302
refl 19276
law 19304
subst 19303 52 1 10693 19305
subst 19279 19280 19211 19301 19306
spec 10700 19203 10701
subst 19274 19276 19211 19307 19308
refl 19271
law 19310
subst 19273 19265 19211 19309 19311
+ 1 19268
= 19269 19313
= 19267 1
* 51 19203
+ 2817 19316
* 51 19207
+ 2817 19318
= 19319 1
+ 51 19316
+ 51 19318
= 19322 231
= 19318 1
* 51 19202
+ 55 19325
* 51 19206
+ 709 19327
= 19328 1
+ 1 19325
+ 5 19327
= 19331 8
= 19327 1
* 51 18998
+ 55 19334
* 51 832
+ 709 19336
= 19337 1
+ 1 19334
+ 5 19336
= 19340 8
spec 56 18998 1666
refl 19339
law 19343
subst 19341 19334 18998 19342 19344
+ 1 19336
= 19337 19346
refl 19335
law 19348
subst 19347 55 1 10594 19349
subst 19338 19339 19202 19345 19350
spec 2839 1 2840
spec 2838 18998 19352
subst 19333 19335 19202 19351 19353
refl 19330
law 19355
subst 19332 19325 19202 19354 19356
+ 1 19327
= 19328 19358
refl 19326
law 19360
subst 19359 55 1 10594 19361
subst 19329 19330 19203 19357 19362
spec 2838 19202 19352
subst 19324 19326 19203 19363 19364
refl 19321
law 19366
subst 19323 19316 19203 19365 19367
+ 1 19318
= 19319 19369
refl 19317
law 19371
subst 19370 2817 51 2828 19372
subst 19320 19321 19204 19368 19373
spec 2835 19203 2841
subst 19315 19317 19204 19374 19375
refl 19266
law 19377
subst 19314 19264 19204 19376 19378
subst 19270 19271 19212 19312 19379
spec 2584 1 2585
spec 2583 19204 19381
subst 19210 19266 19212 19380 19382
subst 19210 19212 19013 19263 19383
* 231 19015
* 1899 19018
= 19386 2581
= 19018 1
* 231 231
* 1899 1899
= 19390 1
+ 231 19202
spec 1971 19202 18240
* 1 231
+ 2833 19394
* 5 1899
+ 2752 19396
= 19397 1
+ 231 19394
+ 1899 19396
= 19400 1969
= 19396 1
+ 52 18998
+ 10675 832
+ 1 832
= 19404 19405
refl 19403
law 19407
subst 19406 52 1 10693 19408
spec 10700 1 10701
subst 19402 19403 19202 19409 19410
refl 19399
law 19412
subst 19401 19394 19202 19411 19413
+ 1 19396
= 19397 19415
= 2752 1
= 2818 1
+ 51 55
= 2821 231
refl 19419
law 19421
subst 19420 55 1 10594 19422
+ 1 709
= 2818 19424
refl 2834
law 19426
subst 19425 2817 51 2828 19427
subst 19418 19419 231 19423 19428
spec 2835 1 2841
subst 19417 2834 231 19429 19430
refl 19395
law 19432
subst 19416 2833 231 19431 19433
subst 19398 19399 19392 19414 19434
spec 2583 231 19381
subst 19391 19395 19392 19435 19436
subst 19391 19392 19204 19393 19437
* 231 208
* 1899 6
= 19440 2581
refl 19439
law 19442
subst 19441 208 231 18261 19443
* 1 6
= 19018 19445
refl 19015
law 19447
subst 19446 208 231 18261 19448
subst 19388 19439 19389 19444 19449
subst 19388 19389 19204 19438 19450
refl 19385
law 19452
subst 19387 19015 19204 19451 19453
* 1 19018
= 19019 19455
refl 19016
law 19457
subst 19456 208 231 18261 19458
subst 19201 19385 19205 19454 19459
subst 19201 19205 19013 19384 19460
refl 19017
law 19462
subst 19200 19016 19013 19461 19463
subst 19022 19182 19023 19199 19464
subst 19022 19023 19014 19181 19465
subst 19021 19017 19014 19466 19463
+ 51 19202
* 2408 19468
+ 51 19206
* 2263 19470
= 19471 1
+ 1 19211
+ 51 19473
+ 19468 19474
+ 5 19213
+ 51 19476
+ 19470 19477
= 19478 1
+ 19202 19474
+ 51 19480
+ 19206 19477
+ 51 19482
= 19483 231
= 19482 1
+ 18998 19474
+ 1 19486
+ 832 19477
+ 5 19488
= 19489 8
= 19488 1
+ 18998 19473
+ 51 19492
+ 832 19476
+ 51 19494
= 19495 231
= 19494 1
spec 19235 19211 19236
subst 19497 19229 19011 19240 19498
refl 19493
law 19500
subst 19496 19492 19011 19499 19501
spec 19071 19473 19078
subst 19491 19493 19039 19502 19503
refl 19487
law 19505
subst 19490 19486 19039 19504 19506
spec 19242 19474 19243
subst 19485 19487 19040 19507 19508
subst 19485 19040 19013 19041 19509
refl 19481
law 19511
subst 19484 19480 19013 19510 19512
+ 19470 1
+ 51 19241
= 19514 19515
spec 1972 19202 1973
spec 19516 19474 19517
subst 19479 19481 19014 19513 19518
* 51 19468
* 231 19468
+ 19520 19521
* 51 19470
* 1899 19470
+ 19523 19524
= 19525 1
+ 19468 19521
+ 19470 19524
= 19528 19514
= 19524 1
+ 1 19007
+ 19468 19531
+ 5 19024
+ 19470 19533
= 19534 1
+ 19202 19531
+ 51 19536
+ 19206 19533
+ 51 19538
= 19539 231
= 19538 1
+ 18998 19531
+ 1 19542
+ 832 19533
+ 5 19544
= 19545 8
spec 19235 19007 19236
refl 19543
law 19548
subst 19546 19542 19211 19547 19549
spec 19242 19531 19243
subst 19541 19543 19473 19550 19551
refl 19537
law 19553
subst 19540 19536 19473 19552 19554
spec 19516 19531 19517
subst 19535 19537 19474 19555 19556
* 1 19468
+ 19520 19558
* 5 19470
+ 19523 19560
= 19561 1
+ 19468 19558
+ 19470 19560
= 19564 19514
= 19560 1
+ 52 19284
+ 10675 19286
= 19568 1
+ 1 19284
+ 5 19286
= 19571 8
refl 19570
law 19573
subst 19572 19284 19007 19293 19574
+ 1 19286
= 19568 19576
refl 19567
law 19578
subst 19577 52 1 10693 19579
subst 19569 19570 19531 19575 19580
spec 10700 19202 10701
subst 19566 19567 19531 19581 19582
refl 19563
law 19584
subst 19565 19558 19531 19583 19585
+ 1 19560
= 19561 19587
= 19523 1
+ 2817 19325
+ 2817 19327
= 19591 1
+ 51 19325
+ 51 19327
= 19594 231
refl 19593
law 19596
subst 19595 19325 19202 19354 19597
= 19591 19358
refl 19590
law 19600
subst 19599 2817 51 2828 19601
subst 19592 19593 19468 19598 19602
spec 2835 19202 2841
subst 19589 19590 19468 19603 19604
refl 19559
law 19606
subst 19588 19520 19468 19605 19607
subst 19562 19563 19532 19586 19608
spec 2583 19468 19381
subst 19530 19559 19532 19609 19610
subst 19530 19532 19474 19557 19611
refl 19527
law 19613
subst 19529 19521 19474 19612 19614
+ 1 19524
= 19525 19616
refl 19522
law 19618
subst 19617 19520 19468 19605 19619
subst 19526 19527 19475 19615 19620
* 2263 1
+ 55 2581
= 19622 19623
spec 2584 231 2585
spec 19624 19468 19625
subst 19472 19522 19475 19621 19626
subst 19472 19475 19014 19519 19627
* 208 1
s 19629
* 2408 19630
* 2263 19004
= 19632 19622
= 19004 1
+ 19202 51
+ 19206 51
= 19636 1
+ 51 18998
+ 1 19638
spec 17164 18998 17166
+ 18998 51
+ 1 19641
+ 832 51
+ 5 19643
= 19644 8
= 19069 19405
spec 15 18998 1666
spec 19646 51 19647
refl 19642
law 19649
subst 19645 19641 19638 19648 19650
spec 19242 51 19243
subst 19637 19642 19639 19651 19652
subst 19637 19639 19468 19640 19653
s 19202
= 1 19636
+ 19202 0
s 19657
+ 19206 0
s 19659
= 19660 208
add0 19202
law 19662
refl 19658
law 19664
subst 19661 19657 19202 19663 19665
addS 19202 0
law 19667
subst 19637 19658 19655 19666 19668
refl 19635
law 19670
subst 19656 19635 19655 19669 19671
= 19004 208
= 19003 1
* 231 1
* 1899 5
= 19676 1
+ 55 18998
+ 709 832
= 19679 19405
refl 19678
law 19681
subst 19680 55 1 10594 19682
spec 2583 1 19381
subst 19677 19678 19202 19683 19684
= 19003 64
refl 19629
law 19687
subst 19686 208 231 18261 19688
subst 19674 19675 19202 19685 19689
refl 19630
law 19691
subst 19673 19629 19202 19690 19692
subst 19634 19655 19635 19672 19693
subst 19634 19635 19468 19654 19694
refl 19631
law 19696
subst 19633 19630 19468 19695 19697
* 1 19004
= 19005 19699
s 208
= 12625 1
+ 231 51
+ 1899 51
= 19704 1
+ 51 2013
= 2341 231
refl 19706
law 19708
subst 19707 2013 231 18245 19709
spec 1971 51 18240
subst 19705 19706 2408 19710 19711
s 231
= 1 19704
+ 231 0
s 19715
+ 1899 0
s 19717
= 19718 208
add0 231
law 19720
refl 19716
law 19722
subst 19719 19715 231 19721 19723
addS 231 0
law 19725
subst 19705 19716 19713 19724 19726
refl 19703
law 19728
subst 19714 19703 19713 19727 19729
= 12625 208
refl 19701
law 19732
subst 19731 208 231 18261 19733
subst 19702 19713 19703 19730 19734
subst 19702 19703 2408 19712 19735
* 19701 19630
refl 19737
law 19738
subst 19700 19701 2408 19736 19739
subst 19006 19631 19469 19698 19740
subst 19006 19469 19014 19628 19741
subst 19006 19014 19017 19467 19742
subst 19001 208 5 19002 19743
mp 18994 18995 19744
intro 19745
mp 18991 1666 19746
intro 19747
gen 19748
mp 211 18985 19749
intro 19750
dne 19751
intro 19752
gen 19753
mp 840 18984 19754
intro 19755
imp 820 89
all 19757
= 14353 17
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 1093 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
* 208 5
spec 260 19769 1666
spec 19768 17 19770
imp 1101 89
all 19772
imp 19773 89
spec 19772 1 1666
imp 14360 1101
* 868 1
+ 19777 5
= 19778 516
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 12098 19783
imp 19784 89
imp 19785 12107
all 19786
= 813 1001
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 733 19792
imp 19793 89
= 1001 735
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 733 19799
imp 19800 89
imp 19794 19801
all 19802
all 19803
spec 824 127 1666
spec 19804 17 19805
spec 19787 5 19806
spec 19776 1 19807
mp 820 19808 1666
mp 742 19775 19809
intro 19810
mp 19774 1666 19811
intro 19812
gen 19813
mp 19758 19771 19814
intro 19815
dne 19816
gen 19817
gen 19818
gen 19819
mp 831 19756 19820
intro 19821
mp 819 1666 14499
intro 19823
dne 19824
mp 733 1666 19825
mp 817 1666 1666
intro 19827
intro 19828
mp 819 1666 19829
intro 19830
dne 19831
spec 947 1 1666
= 353 1
= 1 14512
subst 19835 813 142 1666 14523
subst 19834 813 735 14524 19836
mp 736 19833 19837
intro 19838
mp 949 1666 19839
intro 19840
gen 19841
mp 816 19832 19842
intro 19843
dne 19844
mp 739 19826 19845
intro 19846
intro 19847
gen 19848
gen 19849
gen 19850
gen 19851
mp 825 19822 19852
intro 19853
= 8 243
imp 19855 89
all 19856
imp 19857 89
imp 19858 599
imp 235 19859
all 19860
imp 19861 801
imp 19862 89
imp 19863 89
imp 235 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 809 19869
all 19870
imp 314 599
imp 235 19872
all 19873
imp 19874 215
imp 19875 89
imp 19876 89
imp 235 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
ind 809
= 59 183
imp 19884 89
all 19885
imp 19886 89
imp 314 19887
imp 235 19888
all 19889
imp 117 89
imp 19890 19891
imp 19892 89
imp 19893 89
imp 241 19894
imp 19895 89
spec 19880 208 1666
mp 241 1666 18205
= 231 0
imp 19899 89
all 19900
imp 19901 89
spec 196 0 1666
spec 3237 1 3238
spec 3236 0 19904
mp 235 19905 1666
mp 314 19906 1666
mp 19902 19903 19907
intro 19908
dne 19909
intro 19910
intro 19911
gen 19912
mp 19890 1666 19913
mp 117 19914 14335
intro 19915
mp 19893 19898 19916
intro 19917
mp 19896 19897 19918
intro 19919
mp 19882 19883 19920
= 8 647
imp 19922 89
all 19923
imp 19924 89
imp 19925 599
imp 235 19926
all 19927
imp 1112 89
imp 19928 19929
imp 19930 89
imp 19931 89
imp 235 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
* 5 183
= 231 19938
imp 19939 89
all 19940
imp 19941 89
* 17 243
= 59 19943
imp 19944 89
all 19945
imp 19946 89
imp 19858 19947
imp 235 19948
all 19949
= 128 19938
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 19950 19955
imp 19956 89
imp 19957 89
imp 19942 19958
imp 19959 89
spec 19935 19445 1666
= 231 183
imp 19962 89
all 19963
imp 19964 89
spec 784 1 1666
spec 783 6 19966
mp 235 19967 1666
spec 241 5 1666
mp 19965 19968 19969
mp 19942 1666 19970
= 1 183
imp 19972 89
= 70 163
imp 19974 89
all 19975
imp 19976 89
imp 3534 19977
spec 791 5 3164
spec 19978 183 19979
imp 855 903
imp 235 19981
spec 19982 1 1666
mp 235 19983 1666
spec 588 17 17523
spec 224 183 17521
mp 19858 19986 1666
mp 19973 19987 1666
mp 247 19985 19988
mp 797 19984 19989
mp 599 19980 19990
mp 19947 1666 19991
intro 19992
= 64 19938
spec 19945 5 1666
= 2649 19943
subst 602 1 183 1666 10861
* 1 243
= 248 19998
spec 66 183 1666
spec 19999 5 20000
subst 19996 183 1 19997 20001
mp 19994 19995 20002
intro 20003
mp 19947 1666 20004
intro 20005
mp 19973 19993 20006
intro 20007
dne 20008
intro 20009
intro 20010
gen 20011
mp 19950 1666 20012
= 8 19938
imp 20014 89
all 20015
imp 20016 89
spec 13468 1 13469
spec 15214 19445 20018
mp 136 20019 1666
spec 301 1 1666
spec 300 6 20021
mp 19965 20022 19969
mp 20017 20020 20023
mp 19954 20013 20024
intro 20025
mp 19957 19971 20026
intro 20027
mp 19960 19961 20028
intro 20029
intro 20030
mp 136 1666 1666
intro 20032
intro 20033
mp 802 1666 20034
intro 20035
dne 20036
mp 136 20031 20037
intro 20038
mp 800 1666 1666
intro 20040
intro 20041
mp 802 1666 20042
intro 20043
dne 20044
mp 800 20039 20045
intro 20046
mp 803 1666 1666
intro 20048
intro 20049
mp 805 1666 20050
intro 20051
dne 20052
mp 803 20047 20053
intro 20054
mp 805 1666 13639
intro 20056
dne 20057
mp 235 20055 20058
intro 20059
mp 806 20060 1666
mp 19937 1666 20061
intro 20062
gen 20063
mp 808 1666 20064
intro 20065
dne 20066
intro 20067
gen 20068
mp 19871 19921 20069
gen 20070
mp 811 19854 20071
intro 20072
= 284 486
imp 20074 89
all 20075
imp 20076 89
* 127 64
= 20078 69
spec 20075 64 1666
* 142 3541
= 20081 1
* 317 5
* 282 17
= 20084 2649
refl 20083
law 20086
subst 20085 317 17 1666 20087
= 1 20084
spec 17043 1 17044
spec 16572 5 20090
subst 20089 20083 20078 20091 20087
subst 20082 20083 69 20088 20092
mp 20079 20080 20093
intro 20094
mp 20077 1666 20095
intro 20096
gen 20097
mp 320 1666 20098
intro 20099
dne 20100
intro 20101
gen 20102
gen 20103
gen 20104
mp 793 20073 20105
intro 20106
+ 2817 1
= 20108 69
imp 20109 89
all 20110
imp 20111 89
= 231 2817
imp 20113 89
all 20114
imp 20115 89
= 20108 5
imp 20117 89
all 20118
imp 20119 89
imp 20120 235
imp 20116 20121
spec 3237 2817 3238
spec 20122 59 20123
= 51 2817
imp 4066 235
spec 125 51 1666
spec 20126 2817 20127
= 1 2817
refl 2817
law 20130
subst 20129 2817 51 2828 20131
mp 20125 20128 20132
mp 20116 20124 20133
= 20108 163
imp 20135 89
all 20136
imp 20137 89
imp 235 20138
imp 976 20139
= 15276 282
imp 20141 89
all 20142
imp 20143 89
imp 123 20144
imp 851 20145
all 20146
spec 15291 5 15292
spec 20147 51 20148
spec 20140 1 20149
mp 656 20150 1666
mp 235 20151 1666
mp 20112 20134 20152
intro 20153
intro 20154
gen 20155
gen 20156
mp 785 20107 20157
intro 20158
= 51 716
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
imp 714 20164
imp 20165 89
= 51 735
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 733 20171
imp 20172 89
= 51 754
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
imp 752 20178
imp 20179 89
imp 20173 20180
imp 727 20181
all 20182
all 20183
imp 20166 89
imp 20184 20185
imp 20186 89
imp 20187 89
imp 20166 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
spec 775 51 1666
s 2817
= 591 20195
imp 20196 89
all 20197
imp 20198 89
* 1 20195
+ 20200 51
= 51 20201
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
imp 20199 20206
imp 20207 89
* 183 51
s 20209
= 7 20210
imp 20211 89
all 20212
imp 20213 89
* 1 20210
+ 20215 5
= 51 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20214 20221
imp 20222 89
* 746 51
s 20224
= 745 20225
imp 20226 89
all 20227
imp 20228 89
* 1 20225
+ 20230 743
= 51 20231
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
imp 20229 20236
imp 20237 89
imp 20223 20238
imp 727 20239
all 20240
all 20241
imp 20208 89
imp 20242 20243
imp 20244 89
imp 20245 89
imp 20208 20246
imp 20247 89
spec 20191 51 1666
+ 554 0
= 20250 20195
spec 20197 0 1666
= 20250 1
= 1 20195
= 20195 1
= 20195 208
refl 20195
law 20257
subst 20256 2817 51 2828 20258
subst 20255 554 2016 2499 20259
subst 20254 20195 2016 20260 20258
= 20250 3450
refl 20250
law 20263
subst 20262 554 2016 2499 20264
subst 20253 2469 2016 2473 20265
subst 20253 2016 20195 20261 20266
mp 20251 20252 20267
intro 20268
mp 20199 1666 20269
* 0 20195
+ 20271 51
= 51 20272
spec 20203 0 1666
= 1 20272
= 20272 1
= 20272 2013
= 20271 1
= 20271 48
refl 20271
law 20280
subst 20279 20195 2016 20260 20281
subst 20278 7464 0 7465 20282
refl 20272
law 20284
subst 20277 20271 0 20283 20285
subst 20276 7231 51 7232 20286
subst 20275 20272 51 20287 20285
mp 20273 20274 20288
intro 20289
mp 20205 20270 20290
intro 20291
mp 20208 1666 20292
mp 20242 1666 13738
mp 20208 20294 20292
intro 20295
mp 20245 20293 20296
intro 20297
mp 20248 20249 20298
intro 20299
mp 20193 20194 20300
intro 20301
mp 777 20159 20302
intro 20303
imp 439 707
all 20305
all 20306
imp 3333 707
spec 20306 208 1666
spec 20308 1 20309
mp 3329 20310 3337
gen 20311
intro 20312
all 20308
imp 20306 20314
all 20315
imp 3347 707
all 20317
ind 20306
mp 20318 20319 3371
= 591 554
imp 20321 89
all 20322
imp 20323 89
imp 595 595
imp 20324 20325
spec 3391 554 3392
spec 20326 1 20327
= 20250 554
spec 20322 0 1666
subst 20253 2016 554 6909 20266
mp 20329 20330 20331
intro 20332
mp 20324 20328 20333
= 7 555
imp 20335 89
all 20336
imp 20337 89
= 567 9438
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
all 20343
imp 20344 89
imp 20345 219
imp 20338 20346
all 20347
spec 691 555 1666
spec 20348 1 20349
spec 20347 554 20350
mp 8743 20351 8756
mp 583 20352 1666
mp 595 20334 20353
mp 595 3373 20354
mp 684 20355 3465
intro 20356
dne 20357
mp 609 20358 1666
imp 903 698
imp 20360 89
imp 20361 89
imp 608 20362
imp 20363 89
imp 20364 89
all 20365
imp 20366 89
imp 980 698
imp 20368 89
imp 20369 89
imp 608 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 3489 707
spec 20376 1 1666
mp 265 20377 1666
+ 161 556
= 20379 559
imp 20380 89
all 20381
imp 20382 89
imp 20383 89
all 20384
imp 20385 89
+ 142 556
= 20387 559
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 20395 583
imp 20386 20396
spec 586 5 1666
spec 20397 1 20398
subst 583 17 59 3517 1666
mp 566 20399 20400
mp 575 20401 1666
mp 583 20378 20402
imp 859 698
imp 20404 89
imp 20405 89
imp 608 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
spec 20409 1 1666
mp 583 3557 1666
intro 20413
mp 20369 3262 20414
intro 20415
mp 20372 20412 20416
intro 20417
intro 20418
mp 699 1666 9645
intro 20420
dne 20421
mp 583 20419 20422
intro 20423
mp 699 1666 3572
intro 20425
dne 20426
mp 599 20424 20427
intro 20428
mp 700 1666 1666
intro 20430
intro 20431
mp 702 1666 20432
intro 20433
dne 20434
mp 700 20429 20435
intro 20436
mp 702 1666 3295
intro 20438
dne 20439
mp 608 20437 20440
intro 20441
mp 703 20442 1666
mp 20411 1666 20443
intro 20444
gen 20445
mp 705 20403 20446
intro 20447
dne 20448
mp 20375 1666 20449
intro 20450
spec 20376 5 1666
mp 456 20452 1666
mp 574 20453 1666
mp 583 3624 1666
intro 20455
mp 20369 3262 20456
intro 20457
mp 20372 20412 20458
intro 20459
intro 20460
mp 20360 1666 9645
intro 20462
dne 20463
mp 583 20461 20464
intro 20465
mp 20360 1666 3639
intro 20467
dne 20468
mp 903 20466 20469
intro 20470
mp 20361 1666 1666
intro 20472
intro 20473
mp 20363 1666 20474
intro 20475
dne 20476
mp 20361 20471 20477
intro 20478
mp 20363 1666 3295
intro 20480
dne 20481
mp 608 20479 20482
intro 20483
mp 20364 20484 1666
mp 20411 1666 20485
intro 20486
gen 20487
mp 20366 20454 20488
intro 20489
dne 20490
mp 20375 1666 20491
intro 20492
mp 575 20451 20493
intro 20494
dne 20495
intro 20496
mp 596 20497 3676
intro 20498
mp 265 20499 3684
intro 20500
mp 671 20501 3692
intro 20502
mp 456 20503 3700
intro 20504
mp 674 20505 1666
mp 20375 1666 20506
intro 20507
gen 20508
mp 676 1666 20509
intro 20510
dne 20511
mp 20367 1666 20512
intro 20513
gen 20514
mp 679 20359 20515
intro 20516
dne 20517
mp 706 1666 20518
intro 20519
imp 92 698
imp 20521 89
imp 20522 89
imp 608 20523
imp 20524 89
spec 704 1 1666
mp 583 3725 1666
intro 20527
mp 20522 3262 20528
intro 20529
mp 20525 20526 20530
intro 20531
mp 706 1666 20532
intro 20533
mp 609 20520 20534
intro 20535
dne 20536
intro 20537
intro 20538
mp 265 20377 3752
intro 20540
gen 20541
mp 20306 20539 20542
intro 20543
gen 20544
intro 20545
gen 20546
mp 20316 20320 20547
mp 20307 20313 20548
mp 708 20304 20549
intro 20550
= 357 127
imp 20552 89
all 20553
imp 20554 89
= 16571 17
spec 20553 59 1666
* 353 69
= 20558 1
* 353 17
* 20560 5
= 20561 1
= 20561 64
refl 16570
law 20564
subst 20563 282 127 1666 20565
subst 20562 317 17 1666 20566
= 1 20561
* 20560 1
* 353 70
= 20569 20570
spec 16227 5 16228
spec 20571 1 20572
subst 20568 16570 16571 20573 20565
subst 20559 16570 17 20567 20574
mp 20556 20557 20575
intro 20576
mp 20555 1666 20577
intro 20578
gen 20579
mp 320 1666 20580
intro 20581
dne 20582
mp 9724 1666 20583
intro 20584
gen 20585
mp 320 1666 20586
intro 20587
dne 20588
intro 20589
intro 20590
gen 20591
gen 20592
gen 20593
mp 697 20551 20594
intro 20595
+ 282 1
= 20597 127
imp 20598 89
imp 17514 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
spec 3789 17 3790
imp 201 235
imp 19965 20608
spec 3237 208 3238
spec 20609 17 20610
imp 112 241
spec 190 0 1666
spec 20612 1 20613
mp 112 20614 3365
mp 241 20611 20615
mp 265 20616 1666
mp 976 20607 20617
= 388 127
spec 18208 282 1666
+ 127 20560
= 20621 1
+ 282 17
+ 20560 127
= 20624 1
+ 20560 1
= 20624 20626
subst 602 1 17 1666 10861
refl 20623
law 20629
subst 20627 17 1 20628 20630
subst 20625 20597 127 1666 20631
+ 16831 17
= 1 20624
= 20624 13475
spec 10564 5 10565
subst 20635 282 16831 20636 20630
subst 20634 20623 20633 20637 20630
+ 17 16831
spec 13476 16831 13477
= 20621 128
refl 388
law 20642
subst 20641 282 16831 20636 20643
subst 20622 20639 20633 20640 20644
subst 20622 20633 20623 20638 20645
subst 20622 20623 127 20632 20646
mp 20619 20620 20647
intro 20648
intro 20649
= 1142 353
imp 20651 89
all 20652
imp 20653 89
+ 17 517
= 20655 520
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
* 1001 5
+ 127 20663
+ 17 18819
= 20664 20665
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
all 20670
imp 20671 89
imp 15487 119
imp 1160 20673
imp 20672 20674
+ 127 18830
+ 17 18852
= 20676 20677
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
= 7 1001
imp 20685 89
all 20686
imp 20687 89
imp 20688 119
imp 1345 20689
imp 20684 20690
all 20691
spec 461 142 1666
spec 20692 1 20693
spec 20675 17 20694
+ 353 519
= 20655 20696
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
+ 516 18819
= 20664 20704
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
+ 516 20663
= 20712 20665
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
all 20717
imp 20718 89
imp 20719 20672
imp 20711 20720
+ 142 18830
+ 127 18852
= 20722 20723
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
all 20728
imp 20729 89
= 20722 20677
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 20684 20737
imp 20730 20738
all 20739
* 1200 5
+ 142 20741
* 1200 1
+ 127 20743
= 20742 20744
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
+ 127 20741
+ 17 20743
= 20752 20753
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
= 20742 20753
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
all 20765
imp 20766 89
imp 20760 20767
imp 20751 20768
all 20769
all 20770
spec 483 142 1666
spec 20771 1 20772
spec 20740 127 20773
spec 20721 17 20774
= 518 529
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
+ 17 20663
= 20783 20704
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
all 20788
imp 20789 89
imp 20719 20790
+ 17 18830
= 20792 20723
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 20684 20799
all 20800
spec 399 142 1666
spec 20801 127 20802
spec 20791 1 20803
+ 127 18819
= 20783 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
* 1001 142
+ 20813 17
+ 20814 20663
= 20815 20665
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
* 1167 127
+ 20823 17
+ 20824 18830
= 20825 20677
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
all 20832
spec 294 142 1666
spec 20833 5 20834
spec 20822 1 20835
subst 20812 20597 127 1666 20836
mp 20782 20804 20837
mp 20703 20775 20838
mp 527 20839 1666
mp 20662 20695 20840
mp 17514 20841 1666
mp 20654 20842 1666
mp 10527 20650 20843
intro 20844
mp 20598 1666 1666
intro 20846
intro 20847
mp 20600 1666 20848
intro 20849
dne 20850
mp 20598 20845 20851
intro 20852
mp 17514 1666 1666
intro 20854
intro 20855
mp 20600 1666 20856
intro 20857
dne 20858
mp 17514 20853 20859
intro 20860
mp 20601 20861 1666
mp 18210 1666 20862
intro 20863
gen 20864
mp 20603 1666 20865
intro 20866
dne 20867
mp 866 1666 20868
intro 20869
gen 20870
mp 20606 20618 20871
intro 20872
dne 20873
intro 20874
intro 20875
gen 20876
gen 20877
gen 20878
mp 692 20596 20879
intro 20880
spec 645 1 1666
mp 595 20882 1666
mp 609 20883 1666
imp 3489 901
imp 20885 89
imp 20886 89
imp 13661 20887
imp 20888 89
imp 20889 89
all 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 17514 978
imp 20896 89
imp 20897 89
imp 994 20898
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 3489 3532
imp 20907 89
imp 20908 89
imp 13126 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
spec 20904 5 1666
spec 20912 1 1666
+ 710 1
= 20917 127
imp 20918 89
all 20919
imp 20920 89
= 7 710
imp 20922 89
all 20923
imp 20924 89
= 184 11474
imp 20926 89
all 20927
imp 20928 89
+ 11474 1
= 20930 5
imp 20931 89
all 20932
imp 20933 89
imp 20934 201
imp 20929 20935
s 55
spec 3360 20937 3361
spec 20936 17 20938
= 208 20937
imp 18243 201
spec 125 208 1666
spec 20941 20937 20942
= 1 710
= 710 1
= 710 208
refl 20937
law 20947
subst 20946 55 1 10594 20948
subst 20945 208 2013 18260 20949
subst 20945 2013 231 18245 20950
subst 20944 20937 231 20951 20948
subst 18243 231 20937 20952 18261
mp 20940 20943 20953
mp 20925 20939 20954
all 268
imp 20956 89
= 20917 69
imp 20958 89
all 20959
imp 20960 89
= 20930 486
imp 20962 89
all 20963
imp 20964 89
+ 486 1
= 20966 5
imp 20967 89
all 20968
imp 20969 89
imp 20970 20934
imp 20965 20971
+ 11878 1
= 20973 17
imp 20974 89
all 20975
imp 20976 89
= 20973 5
imp 20978 89
all 20979
imp 20980 89
imp 123 20981
imp 20977 20982
all 20983
spec 140 20937 1666
spec 20984 59 20985
spec 20972 17 20986
= 20930 163
imp 20988 89
all 20989
imp 20990 89
imp 123 20991
imp 656 20992
imp 3850 20993
= 591 142
imp 20995 89
all 20996
imp 20997 89
= 20930 282
imp 20999 89
all 21000
imp 21001 89
imp 123 21002
imp 656 21003
imp 20998 21004
all 21005
all 20994
all 21007
spec 668 51 1666
spec 21008 5 21009
spec 21006 1 21010
spec 20994 1 21011
mp 3388 21012 1666
spec 633 1 1666
spec 632 17 21014
= 64 17
spec 901 5 1666
= 3541 1
subst 3514 59 64 17730 3516
subst 21018 59 17 1666 21019
mp 21016 21017 21020
intro 21021
mp 903 21015 21022
spec 5273 17 5274
spec 3234 17 3239
mp 3232 21025 3241
mp 3850 21026 1666
mp 976 21024 21027
subst 11004 17 0 1666 11012
mp 7337 21028 21029
intro 21030
mp 3844 21023 21031
mp 206 21032 4095
intro 21033
mp 4087 4092 21034
mp 235 21013 21035
mp 107 21036 17267
mp 20961 20987 21037
= 69 1
imp 21039 20970
spec 125 59 1666
spec 21040 17 21041
mp 596 21042 1666
mp 20957 21038 21043
mp 20921 20955 21044
mp 265 1666 21045
mp 596 21046 1666
intro 21047
mp 671 3695 21048
intro 21049
mp 674 20916 21050
intro 21051
mp 20914 20915 21052
intro 21053
mp 20906 1666 21054
intro 21055
gen 21056
mp 598 1666 21057
intro 21058
dne 21059
intro 21060
mp 439 1666 1666
intro 21062
intro 21063
mp 636 1666 21064
intro 21065
dne 21066
mp 439 21061 21067
intro 21068
mp 636 1666 3245
intro 21070
dne 21071
mp 595 21069 21072
intro 21073
mp 637 1666 1666
intro 21075
intro 21076
mp 639 1666 21077
intro 21078
dne 21079
mp 637 21074 21080
intro 21081
mp 639 1666 3572
intro 21083
dne 21084
mp 599 21082 21085
intro 21086
mp 640 21087 1666
mp 20895 1666 21088
intro 21089
gen 21090
mp 642 20884 21091
intro 21092
dne 21093
intro 21094
mp 681 1666 21095
imp 601 10527
imp 903 21097
all 21098
imp 21099 89
imp 3388 21100
imp 21101 89
imp 21102 89
imp 601 11004
imp 980 21104
all 21105
imp 21106 89
imp 3850 21107
imp 21108 89
imp 21109 89
spec 204 1 1666
spec 203 17 21111
mp 265 21112 1666
= 64 5
= 5 17
imp 1696 12610
spec 204 5 1666
spec 21116 17 21117
mp 456 21118 1666
imp 11850 89
mp 21106 1666 1666
intro 21121
intro 21122
mp 21108 1666 21123
intro 21124
dne 21125
spec 21105 5 21126
spec 3532 1 1666
mp 596 21128 1666
intro 21129
mp 3534 21127 21130
mp 21120 21131 1666
mp 21115 21119 21132
intro 21133
dne 21134
subst 10527 5 51 21135 10529
subst 21114 51 5 21136 10594
subst 3514 59 1 21137 3516
subst 119 59 17 1666 21138
mp 10527 21113 21139
intro 21140
intro 21141
mp 596 21142 3676
intro 21143
mp 265 21144 3684
intro 21145
mp 671 21146 3692
intro 21147
mp 456 21148 3700
intro 21149
mp 674 21150 1666
mp 21110 1666 21151
intro 21152
gen 21153
mp 676 1666 21154
intro 21155
dne 21156
mp 21103 1666 21157
intro 21158
gen 21159
mp 679 1666 21160
intro 21161
dne 21162
intro 21163
mp 682 21096 21164
intro 21165
intro 21166
gen 21167
mp 687 20881 21168
intro 21169
+ 18309 1
= 21171 163
imp 21172 89
all 21173
imp 21174 89
= 658 18309
imp 21176 89
all 21177
imp 21178 89
s 537
+ 21180 1
= 21181 11997
imp 21182 89
all 21183
imp 21184 89
+ 11997 1
= 21186 5
imp 21187 89
all 21188
imp 21189 89
= 21181 5
imp 21191 89
all 21192
imp 21193 89
imp 21190 21194
imp 21185 21195
* 516 142
s 21197
+ 21198 1
= 21199 17
imp 21200 89
all 21201
imp 21202 89
= 21199 5
imp 21204 89
all 21205
imp 21206 89
imp 123 21207
imp 21203 21208
all 21209
spec 140 17635 1666
spec 21210 10102 21211
spec 21196 70 21212
+ 161 51
+ 21214 1
= 21215 18309
imp 21216 89
all 21217
imp 21218 89
= 658 21214
imp 21220 89
all 21221
imp 21222 89
+ 537 51
= 21181 21224
imp 21225 89
all 21226
imp 21227 89
+ 21224 1
= 21229 5
imp 21230 89
all 21231
imp 21232 89
imp 21233 21194
imp 21228 21234
+ 163 51
spec 21210 21236 21211
spec 21235 10102 21237
= 17635 21236
= 657 1
imp 21240 21194
spec 125 17635 1666
spec 21241 21236 21242
= 1 21214
= 21214 1
spec 18498 51 18499
= 21214 2013
refl 21236
law 21248
subst 21247 163 10559 17068 21249
subst 21245 17848 17655 21246 21250
subst 21244 21236 17655 21251 21249
s 10559
+ 500 51
= 1 21254
= 21254 1
+ 500 0
s 21257
= 21258 208
add0 10559
law 21260
refl 17854
law 21262
subst 21259 17853 10559 21261 21263
addS 10559 0
law 21265
subst 21256 17854 21253 21264 21266
refl 17848
law 21268
subst 21255 17848 21253 21267 21269
= 657 208
refl 17635
law 21272
subst 21271 163 10559 17068 21273
subst 21240 21253 17848 21270 21274
subst 21240 17848 17655 21246 21275
subst 21240 17655 21236 21252 21276
mp 21239 21243 21277
mp 21223 21238 21278
+ 161 17
+ 21280 1
= 21281 18309
imp 21282 89
all 21283
imp 21284 89
= 21215 21280
imp 21286 89
all 21287
imp 21288 89
+ 537 127
= 21229 21290
imp 21291 89
all 21292
imp 21293 89
+ 21290 1
= 21295 5
imp 21296 89
all 21297
imp 21298 89
imp 21299 21233
imp 21294 21300
+ 21197 51
+ 21302 1
= 21303 17
imp 21304 89
all 21305
imp 21306 89
= 21303 5
imp 21308 89
all 21309
imp 21310 89
imp 123 21311
imp 21307 21312
all 21313
+ 163 5
spec 140 21236 1666
spec 21314 21315 21316
spec 21301 10102 21317
= 162 161
imp 21319 89
all 21320
imp 21321 89
+ 537 1
= 21323 537
imp 21324 89
all 21325
imp 21326 89
+ 537 5
= 21229 21328
imp 21329 89
all 21330
imp 21331 89
imp 235 21332
imp 21327 21333
+ 21197 1
= 21335 21197
imp 21336 89
all 21337
imp 21338 89
+ 21197 17
+ 21340 1
+ 21197 5
= 21341 21342
imp 21343 89
all 21344
imp 21345 89
imp 123 21346
imp 21339 21347
all 21348
* 1001 353
+ 21350 1
= 21351 127
imp 21352 89
all 21353
imp 21354 89
+ 21350 17
+ 21356 1
= 21357 150
imp 21358 89
all 21359
imp 21360 89
imp 123 21361
imp 21355 21362
all 21363
all 21364
spec 159 163 1666
spec 21365 163 21366
spec 21349 51 21367
spec 21334 5 21368
spec 107 163 1666
mp 21322 21369 21370
mp 656 21371 1666
mp 21289 21318 21372
= 21315 10102
= 21280 1
imp 21375 21299
spec 125 21315 1666
spec 21376 10102 21377
= 1 18309
subst 21379 10102 18645 18795 18793
+ 10559 5
spec 18498 5 18499
= 21280 42
refl 21315
law 21384
subst 21383 163 10559 17068 21385
subst 21375 21381 18645 21382 21386
subst 21375 18645 10102 21380 21387
mp 21374 21378 21388
mp 21285 21373 21389
mp 21219 21279 21390
mp 21179 21213 21391
= 1756 142
imp 21393 89
all 21394
imp 21395 89
= 21186 282
imp 21397 89
all 21398
imp 21399 89
imp 136 21400
imp 21396 21401
= 11746 353
imp 21403 89
all 21404
imp 21405 89
= 14933 354
imp 21407 89
all 21408
imp 21409 89
imp 123 21410
imp 21406 21411
all 21412
= 12674 127
imp 21414 89
all 21415
imp 21416 89
= 15005 163
imp 21418 89
all 21419
imp 21420 89
imp 123 21421
imp 21417 21422
all 21423
all 21424
spec 172 243 1666
spec 21425 17 21426
spec 21413 5 21427
spec 21402 1 21428
mp 652 21429 1666
mp 123 21430 1666
mp 21175 21392 21431
intro 21432
intro 21433
intro 21434
gen 21435
gen 21436
gen 21437
gen 21438
mp 669 21170 21439
intro 21440
spec 621 1 1666
mp 595 21442 1666
mp 609 21443 1666
imp 265 89
imp 595 21445
imp 21446 89
imp 21447 89
imp 903 21448
imp 21449 89
imp 21450 89
all 21451
imp 21452 89
spec 21451 1 1666
spec 632 5 21014
mp 599 21455 1666
= 0 5
spec 5273 5 5274
spec 3234 5 3239
mp 3232 21459 3241
mp 3388 21460 1666
mp 656 21458 21461
mp 21457 21462 11266
intro 21463
mp 630 21456 21464
mp 206 21465 4095
intro 21466
mp 4087 4092 21467
mp 235 4071 21468
mp 4067 21469 4077
mp 595 1666 21470
spec 224 5 17521
mp 630 11261 21464
mp 219 21472 21473
mp 610 21474 1666
mp 439 21471 21475
intro 21476
mp 637 3570 21477
intro 21478
mp 640 21454 21479
intro 21480
intro 21481
mp 610 1666 1666
intro 21483
intro 21484
mp 612 1666 21485
intro 21486
dne 21487
mp 610 21482 21488
intro 21489
mp 601 1666 1666
intro 21491
intro 21492
mp 612 1666 21493
intro 21494
dne 21495
mp 601 21490 21496
intro 21497
mp 613 1666 1666
intro 21499
intro 21500
mp 615 1666 21501
intro 21502
dne 21503
mp 613 21498 21504
intro 21505
mp 615 1666 3572
intro 21507
dne 21508
mp 599 21506 21509
intro 21510
mp 616 21511 1666
mp 21453 1666 21512
intro 21513
gen 21514
mp 618 21444 21515
intro 21516
dne 21517
intro 21518
intro 21519
gen 21520
mp 646 21441 21521
intro 21522
mp 206 1666 11290
intro 21524
intro 21525
intro 21526
gen 21527
gen 21528
mp 634 21523 21529
intro 21530
spec 49 1 1666
* 0 5
= 1 21533
refl 48
law 21535
subst 21534 48 5 1666 21536
subst 10231 48 0 21532 21537
mp 629 1666 21538
intro 21539
gen 21540
mp 625 1666 21541
intro 21542
dne 21543
intro 21544
gen 21545
mp 628 21531 21546
intro 21547
imp 10527 89
imp 21549 89
imp 601 21550
imp 21551 89
imp 21552 89
imp 903 21553
imp 21554 89
imp 21555 89
all 21556
imp 21557 89
spec 21556 1 1666
mp 610 21491 1666
intro 21560
mp 613 3570 21561
intro 21562
mp 616 21559 21563
intro 21564
mp 21558 1666 21565
intro 21566
dne 21567
intro 21568
intro 21569
gen 21570
mp 605 3243 21571
intro 21572
mp 608 1666 21573
intro 21574
dne 21575
intro 21576
intro 21577
gen 21578
mp 622 21548 21579
intro 21580
+ 1904 1
= 21582 1902
imp 21583 89
all 21584
imp 21585 89
= 10634 18
imp 21587 89
all 21588
imp 21589 89
imp 21590 15212
all 21591
spec 181 5 1666
spec 21592 1 21593
spec 179 51 21594
= 184 1902
imp 21596 89
all 21597
imp 21598 89
= 21582 183
imp 21600 89
all 21601
imp 21602 89
+ 10454 1
= 21604 243
imp 21605 89
all 21606
imp 21607 89
= 21604 5
imp 21609 89
all 21610
imp 21611 89
imp 1696 21612
imp 21608 21613
+ 10456 1
= 21615 17
imp 21616 89
all 21617
imp 21618 89
= 21615 5
imp 21620 89
all 21621
imp 21622 89
imp 123 21623
imp 21619 21624
all 21625
spec 140 1902 1666
spec 21626 6 21627
spec 21614 2013 21628
= 1902 6
imp 2909 21612
spec 125 1902 1666
spec 21631 6 21632
refl 6
law 21634
subst 19972 6 1899 2926 21635
subst 2909 1899 6 21636 1909
mp 21630 21633 21637
mp 21603 21629 21638
= 7 1902
imp 21640 89
all 21641
imp 21642 89
= 1142 183
imp 21644 89
all 21645
imp 21646 89
imp 201 1696
imp 21647 21648
spec 11591 208 11592
spec 21649 2013 21650
mp 188 21651 1666
= 208 2013
spec 20941 2013 20942
subst 18246 2013 231 18245 18259
subst 18243 231 2013 21655 18261
mp 21653 21654 21656
mp 21643 21652 21657
mp 21599 21639 21658
mp 21586 21595 21659
intro 21660
gen 21661
gen 21662
mp 590 21581 21663
intro 21664
+ 556 1
= 21666 127
imp 21667 89
imp 20338 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
all 21674
spec 3789 555 3790
mp 8407 21676 8419
= 21666 142
imp 21678 89
imp 20338 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
imp 21684 89
all 21685
spec 3823 555 3824
mp 8407 21687 8419
+ 353 556
= 21689 559
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
+ 516 556
= 21697 559
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
= 1142 555
imp 21705 89
all 21706
imp 21707 89
= 648 555
imp 21709 89
all 21710
imp 21711 89
imp 3932 1711
imp 21712 21713
spec 3902 555 3903
spec 21714 17 21715
mp 21708 21716 1666
mp 3857 21717 1666
mp 3880 3881 21718
intro 21719
dne 21720
intro 21721
mp 3857 21722 6733
mp 21704 1666 21723
intro 21724
= 184 555
imp 21726 89
all 21727
imp 21728 89
imp 3932 201
imp 21729 21730
spec 3360 555 3361
spec 21731 1 21732
mp 20338 21733 1666
mp 3932 21734 1666
mp 195 3351 21735
intro 21736
dne 21737
intro 21738
mp 3932 21739 4058
mp 21704 1666 21740
intro 21741
+ 1001 556
= 21743 559
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
all 21748
imp 21749 89
+ 1167 556
= 21751 9438
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
+ 353 558
= 576 21759
imp 21760 89
all 21761
imp 21762 89
imp 21763 89
all 21764
imp 21765 89
* 555 516
+ 21767 17
+ 21768 556
= 21769 9438
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
spec 9446 127 9447
spec 21776 17 21777
subst 21766 9436 353 1666 21778
subst 21758 17 554 1666 21779
mp 21750 1666 21780
intro 21781
dne 21782
mp 21704 1666 21783
intro 21784
mp 3928 21742 21785
intro 21786
dne 21787
intro 21788
mp 595 21789 4078
mp 21704 1666 21790
intro 21791
mp 601 21792 21785
intro 21793
dne 21794
intro 21795
mp 235 21796 4098
mp 21704 1666 21797
intro 21798
mp 207 21799 21785
intro 21800
dne 21801
mp 21704 1666 21802
intro 21803
mp 3852 21725 21804
intro 21805
dne 21806
intro 21807
mp 3850 21808 7027
mp 21704 1666 21809
intro 21810
= 21743 9438
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
all 21816
imp 21817 89
+ 127 558
= 576 21819
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
all 21824
imp 21825 89
* 555 142
+ 21827 17
+ 21828 556
= 21829 9438
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
spec 9446 5 9447
spec 21836 1 21837
subst 21826 21666 142 1666 21838
subst 21818 1 554 1666 21839
mp 21704 1666 21840
intro 21841
mp 3928 21742 21842
intro 21843
dne 21844
intro 21845
mp 595 21846 4078
mp 21704 1666 21847
intro 21848
= 51 554
spec 7169 554 7170
mp 20324 21851 20333
+ 51 556
= 21853 559
imp 21854 89
all 21855
imp 21856 89
imp 21857 89
all 21858
imp 21859 89
= 21853 9438
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
imp 20338 4066
imp 7946 21868
imp 21867 21869
imp 20338 119
imp 21729 21871
imp 20345 21872
all 21873
spec 461 555 1666
spec 21874 51 21875
spec 21870 554 21876
+ 51 558
= 21853 21878
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
all 21883
imp 21884 89
imp 21867 21867
imp 21885 21886
= 21853 21819
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 20345 21867
imp 21894 21895
all 21896
= 20387 21819
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
= 20387 9438
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
all 21909
imp 21910 89
imp 20345 21911
imp 21904 21912
all 21913
all 21914
spec 483 555 1666
spec 21915 51 21916
spec 21897 51 21917
spec 21887 554 21918
= 576 21878
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
imp 21867 21926
imp 20345 21826
all 21928
spec 399 555 1666
spec 21929 51 21930
spec 21927 51 21931
+ 6691 51
= 21933 1
= 21933 2013
refl 21933
law 21936
subst 21935 6691 0 6700 21937
subst 21934 7231 51 7232 21938
+ 6691 17
+ 21940 556
= 21941 9438
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
all 21946
imp 21947 89
spec 9446 0 9447
spec 21948 51 21949
subst 21926 21933 51 21939 21950
mp 21885 21932 21951
mp 21885 21919 21952
+ 4924 556
= 21954 559
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
all 21959
imp 21960 89
+ 4924 558
= 21853 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
all 21967
imp 21968 89
+ 4941 558
= 21853 21970
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
+ 4941 556
= 21978 9438
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 21867
imp 21977 21986
spec 21897 4970 21917
spec 21987 554 21988
= 21954 21878
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
= 576 21970
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
all 22001
imp 22002 89
imp 21985 22003
spec 21929 4970 21930
spec 22004 51 22005
= 21697 21878
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
= 21743 21878
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
= 21751 21878
imp 22021 89
all 22022
imp 22023 89
imp 22024 89
all 22025
imp 22026 89
+ 2527 558
= 21978 22028
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
imp 21818 22035
imp 22027 22036
+ 1200 556
= 22038 21878
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
+ 5171 556
= 22046 22028
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 20345 22053
imp 22045 22054
all 22055
+ 5183 556
+ 142 558
= 22057 22058
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
+ 5193 556
+ 161 558
= 22066 22067
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 20345 22074
imp 22065 22075
all 22076
all 22077
= 21689 22058
imp 22079 89
all 22080
imp 22081 89
imp 22082 89
all 22083
imp 22084 89
+ 537 556
= 22086 22067
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
imp 20345 22093
imp 22085 22094
all 22095
all 22096
all 22097
spec 552 555 1666
spec 22098 353 22099
spec 22078 51 22100
spec 22056 142 22101
spec 22037 51 22102
subst 21758 17 51 1666 21779
mp 22020 22103 22104
subst 21818 1 51 1666 21839
mp 22013 22105 22106
subst 21985 2817 51 2828 22107
mp 21996 22006 22108
mp 21969 21989 22109
mp 21961 22110 1666
mp 21860 21953 22111
mp 21860 21877 22112
mp 7946 22113 7962
mp 8743 22114 8756
mp 21850 21852 22115
intro 22116
dne 22117
mp 21704 1666 22118
intro 22119
mp 601 21849 22120
intro 22121
dne 22122
intro 22123
mp 235 22124 4098
mp 21704 1666 22125
intro 22126
= 0 554
spec 5273 554 5274
= 2016 554
spec 3230 51 1666
mp 22130 22131 6909
intro 22132
mp 3232 22129 22133
+ 0 556
= 22135 559
imp 22136 89
all 22137
imp 22138 89
imp 22139 89
all 22140
imp 22141 89
= 22135 9438
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 20338 4086
imp 8407 22150
imp 22149 22151
spec 21874 0 21875
spec 22152 554 22153
+ 0 558
= 22135 22155
imp 22156 89
all 22157
imp 22158 89
imp 22159 89
all 22160
imp 22161 89
imp 22149 22149
imp 22162 22163
= 22135 21819
imp 22165 89
all 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 20345 22149
imp 22171 22172
all 22173
spec 21915 0 21916
spec 22174 0 22175
spec 22164 554 22176
= 576 22155
imp 22178 89
all 22179
imp 22180 89
imp 22181 89
all 22182
imp 22183 89
imp 22149 22184
spec 21929 0 21930
spec 22185 0 22186
+ 6691 0
= 22188 1
= 22188 3450
refl 22188
law 22191
subst 22190 6691 0 6700 22192
subst 22189 6049 0 6051 22193
spec 21948 0 21949
subst 22184 22188 0 22194 22195
mp 22162 22187 22196
mp 22162 22177 22197
= 22135 21962
imp 22199 89
all 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
= 22135 21970
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
imp 21985 22149
imp 22212 22213
spec 22174 4970 22175
spec 22214 554 22215
= 21954 22155
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
spec 22004 0 22005
= 21697 22155
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
all 22229
imp 22230 89
spec 22037 0 22102
mp 22020 22232 22104
subst 21818 1 0 1666 21839
mp 22231 22233 22234
subst 21985 7309 0 7311 22235
mp 22223 22224 22236
mp 22205 22216 22237
mp 21961 22238 1666
mp 22142 22198 22239
mp 22142 22154 22240
mp 8407 22241 8419
mp 8743 22242 8756
mp 22128 22134 22243
intro 22244
dne 22245
mp 21704 1666 22246
intro 22247
mp 207 22127 22248
intro 22249
dne 22250
mp 21704 1666 22251
intro 22252
mp 3846 21811 22253
intro 22254
dne 22255
intro 22256
mp 976 22257 7349
mp 21704 1666 22258
intro 22259
= 21743 22155
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
= 21751 22155
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
all 22272
imp 22273 89
+ 7376 558
= 21978 22275
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
imp 21818 22282
imp 22274 22283
= 22038 22155
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
all 22289
imp 22290 89
= 22046 22275
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 20345 22298
imp 22291 22299
all 22300
spec 22078 0 22100
spec 22301 142 22302
spec 22284 51 22303
subst 21758 17 0 1666 21779
mp 22267 22304 22305
mp 22013 22306 22106
subst 21985 7494 0 7495 22307
mp 22223 22224 22308
mp 22205 22216 22309
mp 21961 22310 1666
mp 22142 22198 22311
mp 22142 22154 22312
mp 8407 22313 8419
mp 8743 22314 8756
mp 22128 22134 22315
intro 22316
dne 22317
mp 21704 1666 22318
intro 22319
mp 601 21849 22320
intro 22321
dne 22322
intro 22323
mp 235 22324 4098
mp 21704 1666 22325
intro 22326
spec 22284 0 22303
mp 22267 22328 22305
mp 22231 22329 22234
subst 21985 7519 0 7521 22330
mp 22223 22224 22331
mp 22205 22216 22332
mp 21961 22333 1666
mp 22142 22198 22334
mp 22142 22154 22335
mp 8407 22336 8419
mp 8743 22337 8756
mp 22128 22134 22338
intro 22339
dne 22340
mp 21704 1666 22341
intro 22342
mp 207 22327 22343
intro 22344
dne 22345
mp 21704 1666 22346
intro 22347
mp 3844 22260 22348
intro 22349
dne 22350
intro 22351
mp 21678 1666 1666
intro 22353
intro 22354
mp 21680 1666 22355
intro 22356
dne 22357
mp 21678 22352 22358
intro 22359
mp 20338 1666 1666
intro 22361
intro 22362
mp 21680 1666 22363
intro 22364
dne 22365
mp 20338 22360 22366
intro 22367
mp 21681 22368 1666
mp 21704 1666 22369
intro 22370
gen 22371
mp 21683 1666 22372
intro 22373
dne 22374
mp 21696 1666 22375
intro 22376
gen 22377
mp 21686 21688 22378
intro 22379
dne 22380
intro 22381
mp 21667 1666 1666
intro 22383
intro 22384
mp 21669 1666 22385
intro 22386
dne 22387
mp 21667 22382 22388
intro 22389
mp 21669 1666 22363
intro 22391
dne 22392
mp 20338 22390 22393
intro 22394
mp 21670 22395 1666
mp 20394 1666 22396
intro 22397
gen 22398
mp 21672 1666 22399
intro 22400
dne 22401
mp 574 1666 22402
intro 22403
gen 22404
mp 21675 21677 22405
intro 22406
dne 22407
intro 22408
intro 22409
gen 22410
gen 22411
mp 587 21665 22412
intro 22413
+ 280 517
= 22415 539
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
+ 280 519
= 538 22423
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
+ 21197 20663
+ 4970 18819
= 22431 22432
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
+ 4970 20663
= 22440 20665
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
= 22431 20665
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
all 22452
imp 22453 89
imp 22447 22454
imp 22439 22455
+ 21350 18830
= 22457 20723
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
= 22457 20677
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
imp 20684 22471
imp 22464 22472
all 22473
spec 20771 163 20772
spec 22474 69 22475
spec 22456 70 22476
+ 353 18819
= 20712 22478
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
all 22483
imp 22484 89
* 516 17
+ 22486 20663
+ 20560 18819
= 22487 22488
imp 22489 89
all 22490
imp 22491 89
imp 22492 89
all 22493
imp 22494 89
imp 22485 22495
+ 1001 18830
= 22497 20723
imp 22498 89
all 22499
imp 22500 89
imp 22501 89
all 22502
imp 22503 89
* 1001 17
+ 22505 18830
+ 486 18852
= 22506 22507
imp 22508 89
all 22509
imp 22510 89
imp 22511 89
all 22512
imp 22513 89
imp 22504 22514
all 22515
+ 161 20741
+ 486 20743
= 22517 22518
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
imp 20751 22525
all 22526
all 22527
spec 498 142 1666
spec 22528 127 22529
spec 22516 17 22530
spec 22496 5 22531
mp 527 22532 1666
mp 22430 22477 22533
+ 142 20663
= 22535 20805
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
+ 500 20663
+ 502 18819
= 22543 22544
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 22542 22551
+ 353 18830
= 22553 20723
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
+ 17081 18830
+ 502 18852
= 22561 22562
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
all 22567
imp 22568 89
imp 22560 22569
all 22570
+ 500 20741
+ 502 20743
= 22572 22573
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 20751 22580
all 22581
all 22582
spec 514 142 1666
spec 22583 5 22584
spec 22571 1 22585
spec 22552 17 22586
mp 536 22587 1666
mp 22422 22534 22588
intro 22589
intro 22590
gen 22591
gen 22592
gen 22593
gen 22594
gen 22595
mp 553 22414 22596
intro 22597
+ 16465 517
+ 16358 519
= 22599 22600
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
* 142 516
+ 22608 20663
+ 15574 18819
= 22609 22610
imp 22611 89
all 22612
imp 22613 89
imp 22614 89
all 22615
imp 22616 89
* 516 486
+ 16465 22618
= 22619 22600
imp 22620 89
all 22621
imp 22622 89
spec 22615 69 1666
+ 500 20558
+ 502 20570
= 22625 22626
spec 22621 70 1666
= 22619 1
* 17 366
+ 353 22486
* 127 22631
= 22632 1
* 17 367
+ 142 517
* 127 22635
= 22636 1
* 1 17081
+ 22638 502
* 516 163
+ 16358 22640
= 1 22641
= 22641 1
+ 502 22638
spec 16412 22638 16413
= 22641 16410
= 22640 1
* 353 2649
* 516 10559
= 22649 1
* 1 20560
* 516 127
* 5 22652
= 22653 59
spec 16195 17 16196
refl 22651
law 22656
subst 22654 20560 17081 22655 22657
* 10563 17
* 15594 1
* 5 519
= 22660 22661
spec 85 353 16211
spec 22662 17 22663
* 357 17
* 517 127
= 22666 3031
refl 22665
law 22668
subst 22667 357 10563 16197 22669
= 1 22666
* 20663 1
* 1001 59
= 22672 22673
all 22674
spec 86 353 1666
spec 22675 1 22676
spec 16226 17 22677
subst 22671 22665 22648 22678 22669
subst 22650 22665 22659 22670 22679
subst 22650 22659 22651 22664 22680
subst 22650 22651 22638 22658 22681
= 22640 519
refl 20570
law 22684
subst 22683 70 2649 10572 22685
subst 22647 22648 22638 22682 22686
refl 22626
law 22688
subst 22646 20570 22638 22687 22689
subst 22643 22644 22639 22645 22690
subst 22642 22626 22639 22691 22689
* 17 16053
* 127 16057
= 22694 1
* 17 10563
+ 22696 502
* 127 15594
+ 22698 16358
= 22699 16411
= 22698 1
* 2649 353
spec 17754 353 17755
* 70 353
* 163 516
= 22705 15902
refl 22704
law 22707
subst 22706 70 2649 10572 22708
= 1 22705
spec 17737 353 17764
subst 22710 22704 22696 22711 22708
subst 22701 22704 22702 22709 22712
subst 22701 22702 22638 22703 22713
refl 22697
law 22715
subst 22700 22696 22638 22714 22716
* 127 15621
+ 22698 317
= 22718 22719
spec 3099 10563 3100
spec 22720 127 22721
subst 22695 22697 22639 22717 22722
= 22636 317
= 22635 1
= 22635 143
refl 367
law 22727
subst 22726 357 10563 16197 22728
subst 22725 16115 16053 16120 22729
refl 22634
law 22731
subst 22724 367 16053 22730 22732
subst 22637 22693 22639 22723 22733
subst 22637 22639 22626 22692 22734
= 22632 317
refl 22630
law 22737
subst 22736 366 367 1666 22738
subst 22633 22634 22626 22735 22739
* 5 17081
+ 22741 500
= 1 22632
+ 15577 142
* 17 22744
+ 15596 353
* 127 22746
= 22747 1
* 17 15577
+ 22749 500
* 127 15596
+ 22751 16465
+ 1 16465
= 22752 22753
= 22751 1
* 3541 353
spec 17773 353 17774
* 69 353
* 486 516
= 22759 15902
refl 22758
law 22761
subst 22760 69 3541 3549 22762
= 1 22759
spec 18043 353 18044
subst 22764 22758 22749 22765 22762
subst 22755 22758 22756 22763 22766
subst 22755 22756 22741 22757 22767
refl 22750
law 22769
subst 22754 22749 22741 22768 22770
* 127 15630
+ 22751 317
= 22772 22773
spec 3099 15577 3100
spec 22774 142 22775
subst 22748 22750 22742 22771 22776
= 22631 1
+ 142 15577
spec 10625 15577 10626
= 22631 9823
spec 16195 5 16196
refl 366
law 22783
subst 22781 354 15577 22782 22784
subst 22778 22779 22744 22780 22785
subst 22736 366 22744 22786 22738
subst 22633 22745 22742 22777 22787
subst 22743 22630 22742 22788 22738
+ 500 22741
= 18672 22753
spec 15 500 1666
spec 22791 22741 22792
= 22619 18672
= 22618 1
* 353 3541
* 516 502
= 22797 1
* 5 20560
* 17 22652
= 22800 70
refl 22799
law 22802
subst 22801 20560 17081 22655 22803
* 15577 17
* 15596 1
* 17 519
= 22806 22807
spec 17738 353 17739
spec 22808 17 22809
* 354 17
* 22486 127
= 22812 3031
refl 22811
law 22814
subst 22813 354 15577 22782 22815
= 1 22812
* 22486 1
* 516 70
= 22818 22819
spec 22675 5 22676
spec 22820 17 22821
subst 22817 22811 22796 22822 22815
subst 22798 22811 22805 22816 22823
subst 22798 22805 22799 22810 22824
subst 22798 22799 22741 22804 22825
= 22618 519
refl 20558
law 22828
subst 22827 69 3541 3549 22829
subst 22795 22796 22741 22826 22830
refl 22625
law 22832
subst 22794 20558 22741 22831 22833
subst 22629 22790 22742 22793 22834
subst 22629 22742 22630 22789 22835
subst 22629 22630 22626 22740 22836
mp 22627 22628 22837
intro 22838
mp 22623 22624 22839
intro 22840
mp 22617 1666 22841
intro 22842
gen 22843
mp 370 1666 22844
intro 22845
dne 22846
mp 22607 1666 22847
intro 22848
gen 22849
mp 373 1666 22850
intro 22851
dne 22852
intro 22853
gen 22854
gen 22855
gen 22856
gen 22857
mp 515 22598 22858
intro 22859
+ 537 22618
= 22861 22423
imp 22862 89
all 22863
imp 22864 89
spec 22437 69 1666
+ 161 20558
+ 486 20570
= 22867 22868
spec 22863 70 1666
= 22861 1
* 366 17
* 22631 127
= 22873 1
* 367 17
* 22635 127
= 22876 1
+ 280 22640
= 1 22878
= 22878 1
+ 1 22640
= 22878 22881
refl 22868
law 22883
subst 22882 486 502 16733 22884
subst 22880 22626 22644 22690 22885
subst 22880 22644 22639 22645 22886
subst 22879 22868 22639 22887 22884
* 16053 17
* 16057 127
= 22890 1
+ 22659 486
* 15594 127
+ 22893 280
= 22894 1
+ 22638 486
* 127 516
* 5 22897
+ 22898 280
+ 22898 1
= 22899 22900
refl 22896
law 22902
subst 22901 486 502 16733 22903
+ 1 280
= 22894 22905
= 22893 1
subst 22907 22651 22638 22658 22664
refl 22892
law 22909
subst 22906 22659 22638 22908 22910
subst 22895 22896 22639 22904 22911
* 16057 1
+ 22660 284
= 22913 22914
* 15659 1
* 15658 1
+ 22917 59
= 22916 22918
all 22919
spec 80 10563 1666
spec 22920 127 22921
spec 22915 17 22922
subst 22891 22892 22639 22912 22923
= 22876 3031
refl 22875
law 22926
subst 22925 367 16053 22730 22927
subst 22877 22889 22639 22924 22928
subst 22877 22639 22868 22888 22929
= 22873 3031
refl 22872
law 22932
subst 22931 366 367 1666 22933
subst 22874 22875 22868 22930 22934
= 1 22873
* 22744 17
* 22746 127
= 22938 1
+ 22805 161
* 15596 127
+ 22941 537
= 22942 1
+ 22741 161
* 17 22897
+ 22945 537
+ 22945 1
= 22946 22947
spec 10564 17 10565
refl 22944
law 22950
subst 22948 161 500 22949 22951
+ 1 537
= 22942 22953
= 22941 1
subst 22955 22799 22741 22804 22810
refl 22940
law 22957
subst 22954 22805 22741 22956 22958
subst 22943 22944 22742 22952 22959
* 22746 1
+ 22806 357
= 22961 22962
* 16142 1
* 16076 1
+ 22965 59
= 22964 22966
all 22967
spec 80 15577 1666
spec 22968 142 22969
spec 22963 17 22970
subst 22939 22940 22742 22960 22971
subst 22931 366 22744 22786 22933
subst 22874 22937 22742 22972 22973
subst 22936 22872 22742 22974 22933
+ 1 22618
= 22861 22976
refl 22867
law 22978
subst 22977 161 500 22949 22979
subst 22871 22625 22790 22834 22980
subst 22871 22790 22742 22793 22981
subst 22871 22742 22872 22975 22982
subst 22871 22872 22868 22935 22983
mp 22869 22870 22984
intro 22985
mp 22865 22866 22986
intro 22987
mp 22439 1666 22988
intro 22989
gen 22990
mp 370 1666 22991
intro 22992
dne 22993
mp 22430 1666 22994
intro 22995
gen 22996
mp 373 1666 22997
intro 22998
dne 22999
intro 23000
gen 23001
gen 23002
gen 23003
gen 23004
mp 499 22860 23005
intro 23006
+ 127 519
= 518 23008
imp 23009 89
all 23010
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
+ 142 18819
= 20712 23016
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
+ 353 20663
= 23024 23016
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
all 23029
+ 353 18852
= 22497 23031
imp 23032 89
all 23033
imp 23034 89
imp 23035 89
all 23036
imp 23037 89
+ 1167 20741
+ 516 20743
= 23039 23040
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
all 23045
imp 23046 89
* 1167 148
+ 1001 23048
= 23049 23031
imp 23050 89
all 23051
imp 23052 89
spec 23045 150 1666
* 1001 150
+ 516 23055
* 1001 25
+ 142 23057
= 23056 23058
spec 23051 25 1666
= 23049 1
* 1001 127
+ 516 23062
+ 23063 20663
* 1167 142
+ 1001 23065
* 1167 17
+ 23066 23067
= 23068 1
+ 353 22505
+ 23070 20663
+ 516 20823
+ 23072 23067
= 23073 1
+ 23024 22505
+ 516 23067
+ 23076 20823
= 23077 1
+ 23016 22505
+ 22553 20823
= 23080 1
+ 15658 142
+ 18392 23082
* 1167 150
+ 353 23084
= 1 23085
= 23085 1
+ 18392 15658
+ 142 23088
* 5 1167
* 127 1167
+ 23090 23091
+ 353 23092
= 23093 1
+ 142 15658
+ 18392 23095
+ 353 23091
+ 23090 23097
+ 23090 1
= 23098 23099
spec 10625 15658 10626
refl 23096
law 23102
subst 23100 23095 23082 23101 23103
+ 353 23099
+ 23090 9823
= 23105 23106
+ 516 8
+ 5 13220
= 23108 23109
all 23110
spec 34 142 1666
spec 23111 18392 23112
spec 23107 15658 23113
subst 23094 23096 23083 23104 23114
= 23085 9823
= 23084 1
* 1001 42
* 1167 443
= 23119 1
+ 18819 22505
+ 18830 20823
= 23122 1
+ 18392 22505
+ 23090 20823
= 23125 23099
* 1 1167
= 18852 23127
spec 66 1001 1666
spec 23128 17 23129
refl 23124
law 23131
subst 23126 22505 15658 23130 23132
+ 1 20823
= 23122 23134
spec 23128 1 23129
refl 23121
law 23137
subst 23135 18819 18392 23136 23138
subst 23123 23124 23088 23133 23139
* 1167 8
+ 18830 18852
= 23141 23142
* 1200 8
+ 20741 20743
= 23144 23145
all 23146
spec 74 1001 1666
spec 23147 1 23148
spec 23143 17 23149
subst 23120 23121 23088 23140 23150
= 23084 18852
spec 13476 1 13477
refl 23057
law 23154
subst 23152 25 42 23153 23155
subst 23117 23118 23088 23151 23156
refl 23058
law 23158
subst 23116 23057 23088 23157 23159
subst 23087 23089 23083 23115 23160
subst 23086 23058 23083 23161 23159
+ 18392 142
+ 23163 15658
+ 23090 353
+ 23165 23091
= 23166 1
+ 23165 1
= 23168 23106
* 17 1200
+ 23170 5
+ 23171 1
+ 23170 8
= 23172 23173
all 23174
spec 23 18392 1666
spec 23175 142 23176
spec 23169 15658 23177
subst 23167 23096 23083 23104 23178
+ 23163 22505
+ 23165 20823
= 23181 23168
refl 23180
law 23183
subst 23182 22505 15658 23130 23184
= 23080 23134
= 22553 1
+ 142 18392
spec 10625 18392 10626
= 22553 9823
refl 23016
law 23191
subst 23190 18819 18392 23136 23192
subst 23187 23188 23163 23189 23193
refl 23079
law 23195
subst 23186 23016 23163 23194 23196
subst 23081 23180 23164 23185 23197
subst 23081 23164 23083 23179 23198
subst 23081 23083 23058 23162 23199
= 23077 23134
refl 23075
law 23202
subst 23201 23024 23016 1666 23203
subst 23078 23079 23058 23200 23204
* 5 1001
+ 15658 353
+ 23206 23207
= 1 23077
+ 23206 353
+ 23210 15658
* 17 1167
+ 23212 516
+ 23213 23091
= 23214 1
+ 353 15658
+ 23206 23216
+ 516 23091
+ 23212 23218
+ 23212 1
= 23219 23220
spec 15843 15658 15844
refl 23217
law 23223
subst 23221 23216 23207 23222 23224
+ 23213 1
+ 23212 13220
= 23226 23227
* 127 1200
+ 23229 5
+ 23230 1
+ 23229 8
= 23231 23232
all 23233
spec 23 23206 1666
spec 23234 353 23235
spec 23228 15658 23236
subst 23215 23217 23208 23225 23237
+ 23210 22505
+ 23213 20823
= 23240 23226
refl 23239
law 23242
subst 23241 22505 15658 23130 23243
= 23076 1
+ 353 23206
spec 15843 23206 15844
= 23076 13220
spec 23128 5 23129
refl 23024
law 23250
subst 23248 20663 23206 23249 23251
subst 23245 23246 23210 23247 23252
subst 23201 23024 23210 23253 23203
subst 23078 23239 23211 23244 23254
subst 23078 23211 23208 23238 23255
subst 23209 23075 23208 23256 23203
+ 23207 23206
+ 23091 516
+ 23259 23212
= 23260 1
+ 15658 23210
+ 23091 23220
+ 23091 1
+ 23212 23264
= 23263 23265
* 142 1200
+ 23267 8
+ 23267 1
+ 5 23269
= 23268 23270
all 23271
spec 34 15658 1666
spec 23272 23206 23273
spec 23266 353 23274
+ 15658 23246
+ 516 23212
+ 23091 23277
= 23278 23264
refl 23276
law 23280
subst 23279 23246 23210 23247 23281
+ 23259 1
+ 23091 13220
= 23283 23284
+ 23267 5
+ 23286 1
= 23287 23268
all 23288
spec 23 15658 1666
spec 23289 353 23290
spec 23285 23206 23291
subst 23261 23276 23262 23282 23292
subst 23261 23262 23208 23275 23293
+ 23207 20663
+ 23259 23067
= 23296 23283
refl 23295
law 23298
subst 23297 20663 23206 23249 23299
+ 1 23067
= 23073 23301
= 23072 1
= 23072 13220
refl 23070
law 23305
subst 23304 22505 15658 23130 23306
subst 23303 23216 23207 23222 23307
refl 23071
law 23309
subst 23302 23070 23207 23308 23310
subst 23074 23295 23258 23300 23311
subst 23074 23258 23208 23294 23312
subst 23074 23208 23075 23257 23313
subst 23074 23075 23058 23205 23314
= 23068 23301
refl 23064
law 23317
subst 23316 23063 23070 1666 23318
subst 23069 23071 23058 23315 23319
+ 16076 516
+ 23206 23321
= 1 23068
+ 23321 23206
* 142 1167
+ 23325 1001
+ 23326 23212
= 23327 1
+ 23206 516
+ 16076 23329
+ 23325 23220
+ 23325 1
+ 23212 23332
= 23331 23333
* 353 1200
+ 23335 8
+ 23335 1
+ 5 23337
= 23336 23338
all 23339
spec 34 16076 1666
spec 23340 23206 23341
spec 23334 516 23342
+ 516 23206
+ 16076 23344
+ 1001 23212
+ 23325 23346
= 23347 23332
+ 1 1001
= 11569 23349
spec 15 516 1666
spec 23350 23206 23351
refl 23345
law 23353
subst 23348 23344 23329 23352 23354
+ 23326 1
+ 23325 11569
= 23356 23357
+ 23335 5
+ 23359 1
= 23360 23336
all 23361
spec 23 16076 1666
spec 23362 516 23363
spec 23358 23206 23364
subst 23328 23345 23330 23355 23365
subst 23328 23330 23322 23343 23366
+ 23321 20663
+ 23326 23067
= 23369 23356
refl 23368
law 23371
subst 23370 20663 23206 23249 23372
= 23066 1
+ 516 16076
spec 23350 16076 23351
= 23066 11569
spec 23128 127 23129
refl 23063
law 23379
subst 23377 23062 16076 23378 23380
subst 23374 23375 23321 23376 23381
subst 23316 23063 23321 23382 23318
subst 23069 23368 23324 23373 23383
subst 23069 23324 23322 23367 23384
subst 23323 23064 23322 23385 23318
+ 23206 16076
+ 516 23387
+ 23212 23325
+ 1001 23389
= 23390 1
+ 23206 23375
+ 1001 23325
+ 23212 23393
= 23394 23220
refl 23392
law 23396
subst 23395 23375 23321 23376 23397
+ 1001 23220
+ 23212 11569
= 23399 23400
+ 1167 8
+ 5 11578
= 23402 23403
all 23404
spec 34 516 1666
spec 23405 23206 23406
spec 23401 16076 23407
subst 23391 23392 23322 23398 23408
= 23049 11569
= 23048 1
* 1001 443
* 1167 352
= 23413 1
+ 20663 23062
+ 23067 23065
= 23416 1
+ 23206 23062
+ 23212 23065
= 23419 23220
refl 23418
law 23421
subst 23420 23062 16076 23378 23422
+ 1 23065
= 23416 23424
refl 23415
law 23426
subst 23425 20663 23206 23249 23427
subst 23417 23418 23387 23423 23428
* 1167 25
+ 23067 18852
= 23430 23431
spec 23147 5 23148
spec 23432 127 23433
subst 23414 23415 23387 23429 23434
= 23048 18852
refl 23055
law 23437
subst 23436 150 443 10492 23438
subst 23411 23412 23387 23435 23439
refl 23056
law 23441
subst 23410 23055 23387 23440 23442
subst 23061 23388 23322 23409 23443
subst 23061 23322 23064 23386 23444
subst 23061 23064 23058 23320 23445
mp 23059 23060 23446
intro 23447
mp 23053 23054 23448
intro 23449
mp 23047 1666 23450
intro 23451
gen 23452
mp 23027 1666 23453
intro 23454
dne 23455
mp 23038 1666 23456
intro 23457
gen 23458
mp 23030 1666 23459
intro 23460
dne 23461
mp 23023 1666 23462
intro 23463
gen 23464
mp 370 1666 23465
intro 23466
dne 23467
mp 23015 1666 23468
intro 23469
gen 23470
mp 373 1666 23471
intro 23472
dne 23473
intro 23474
intro 23475
gen 23476
gen 23477
gen 23478
gen 23479
mp 484 23007 23480
intro 23481
+ 5 142
= 1142 23483
imp 23484 89
all 23485
imp 23486 89
imp 23487 136
imp 478 23488
+ 5 353
= 184 23490
imp 23491 89
all 23492
imp 23493 89
imp 23494 123
imp 536 23495
all 23496
spec 451 17 1666
spec 23497 5 23498
spec 23489 1 23499
mp 387 23500 1666
= 128 443
imp 23502 89
all 23503
imp 23504 89
imp 1112 1696
imp 13126 23506
spec 11591 17 11592
spec 23507 42 23508
mp 456 23509 1666
spec 23503 1 1666
mp 1907 23511 23153
intro 23512
mp 23505 23510 23513
mp 447 23501 23514
mp 123 11251 23515
= 7 356
imp 23517 89
all 23518
imp 23519 89
= 184 23483
imp 23521 89
all 23522
imp 23523 89
imp 23524 123
imp 471 23525
spec 23497 1 23498
spec 23526 5 23527
+ 17 354
+ 142 357
= 23529 23530
imp 23531 89
all 23532
imp 23533 89
imp 23534 89
all 23535
imp 23536 89
imp 478 23537
= 20655 23008
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 536 23545
all 23546
spec 399 17 1666
spec 23547 5 23548
spec 23538 1 23549
mp 387 23550 1666
mp 396 23528 23551
= 128 356
imp 23553 89
all 23554
imp 23555 89
spec 18212 15699 18213
mp 265 23557 1666
= 18 15699
spec 23554 5 1666
spec 13476 5 13477
mp 23559 23560 23561
intro 23562
mp 23556 23558 23563
mp 23520 23552 23564
mp 219 23516 23565
intro 23566
intro 23567
intro 23568
gen 23569
gen 23570
gen 23571
mp 462 23482 23572
intro 23573
+ 443 1
= 23575 17
imp 23576 89
all 23577
imp 23578 89
= 1142 352
imp 23580 89
all 23581
imp 23582 89
= 10466 5
imp 23584 89
all 23585
imp 23586 89
imp 23587 1696
imp 23583 23588
spec 11591 42 11592
spec 23589 5 23590
mp 447 23591 1666
imp 201 23587
imp 471 23593
+ 13472 1
= 23595 5
imp 23596 89
all 23597
imp 23598 89
imp 201 23599
imp 536 23600
all 23601
spec 434 17 1666
spec 23602 1 23603
spec 23594 5 23604
mp 396 23605 23551
imp 801 265
spec 441 5 1666
spec 23607 1 23608
mp 215 23609 1666
mp 439 23606 23610
mp 23579 23592 23611
mp 13719 13720 23612
intro 23613
dne 23614
intro 23615
intro 23616
gen 23617
gen 23618
gen 23619
mp 452 23574 23620
intro 23621
imp 801 797
spec 221 5 1666
spec 23623 1 23624
mp 215 23625 1666
mp 219 21472 23626
imp 10231 136
spec 125 5 1666
spec 23628 1 23629
subst 602 1 5 1666 10861
mp 119 23630 23631
mp 123 1666 23632
intro 23633
mp 610 23627 23634
intro 23635
gen 23636
gen 23637
mp 442 23622 23638
intro 23639
= 128 243
imp 23641 89
all 23642
imp 23643 89
imp 1696 136
imp 23644 23645
spec 15215 6 15216
spec 23646 1 23647
spec 117 5 1666
mp 14330 23648 23649
mp 201 23650 1666
+ 127 142
+ 23652 1
= 23653 17
imp 23654 89
all 23655
imp 23656 89
= 174 17
imp 23658 89
all 23659
imp 23660 89
= 23653 150
imp 23662 89
all 23663
imp 23664 89
+ 142 353
+ 23666 1
= 23667 148
imp 23668 89
all 23669
imp 23670 89
= 149 5
imp 23672 89
all 23673
imp 23674 89
= 23667 5
imp 23676 89
all 23677
imp 23678 89
imp 23675 23679
imp 23671 23680
+ 353 516
+ 23682 1
= 23683 17
imp 23684 89
all 23685
imp 23686 89
= 23683 5
imp 23688 89
all 23689
imp 23690 89
imp 123 23691
imp 23687 23692
all 23693
spec 140 356 1666
spec 23694 25 23695
spec 23681 5 23696
= 23667 10580
imp 23698 89
all 23699
imp 23700 89
imp 9827 23701
imp 15265 23702
= 9823 353
imp 23704 89
all 23705
imp 23706 89
= 13164 958
imp 23708 89
all 23709
imp 23710 89
imp 123 23711
imp 23707 23712
all 23713
= 13220 127
imp 23715 89
all 23716
imp 23717 89
+ 15536 1
= 23719 150
imp 23720 89
all 23721
imp 23722 89
imp 123 23723
imp 23718 23724
all 23725
all 23726
spec 159 17 1666
spec 23727 17 23728
spec 23714 127 23729
spec 23703 1 23730
mp 17330 23731 17393
imp 207 9827
imp 9732 23733
spec 309 127 1666
spec 23734 1 23735
+ 148 357
= 366 23737
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 23744 3610
imp 3610 23744
imp 23746 89
imp 23745 23747
+ 13163 519
= 518 23749
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 9732
imp 9732 23756
imp 23758 89
imp 23757 23759
imp 23760 89
+ 409 18819
= 20664 23762
imp 23763 89
all 23764
imp 23765 89
imp 23766 89
all 23767
imp 23768 89
imp 23769 9742
imp 9742 23769
imp 23771 89
imp 23770 23772
imp 23773 89
all 23774
spec 424 127 1666
spec 23775 17 23776
spec 23761 1 23777
mp 23745 1666 1666
intro 23779
intro 23780
mp 23748 23778 23781
intro 23782
dne 23783
= 1 150
refl 25
law 23786
subst 23785 25 5 1666 23787
subst 20782 5 25 23788 1666
mp 23744 23784 23789
mp 3610 23736 23790
mp 207 23791 1666
mp 1112 23732 23792
mp 23665 23697 23793
= 150 1
imp 23795 23675
spec 125 25 1666
spec 23796 5 23797
mp 120 23798 1666
mp 23661 23794 23799
intro 23800
imp 11875 89
imp 1711 23802
spec 204 17 1666
spec 23803 5 23804
mp 3357 23805 1666
= 16691 1
= 16691 128
refl 2912
law 23809
subst 23808 0 1 11285 23810
subst 23807 25 5 1666 23811
= 1 16691
subst 23813 2912 17 10269 23810
subst 11875 2912 5 23812 23814
mp 37 23806 23815
intro 23816
mp 207 23801 23817
mp 23657 1666 23818
intro 23819
gen 23820
mp 122 23651 23821
intro 23822
dne 23823
intro 23824
intro 23825
gen 23826
gen 23827
gen 23828
mp 435 23640 23829
intro 23830
+ 0 284
= 388 23832
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
all 23837
imp 23838 89
+ 0 357
= 23529 23840
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
all 23845
imp 23846 89
imp 23847 3610
spec 350 17 1666
spec 23848 1 23849
+ 409 282
+ 16691 284
= 23851 23852
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
+ 356 354
+ 2912 357
= 23860 23861
imp 23862 89
all 23863
imp 23864 89
imp 23865 89
all 23866
imp 23867 89
= 463 23840
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23868 23875
+ 352 517
+ 356 519
= 23877 23878
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
= 22635 23008
imp 23886 89
all 23887
imp 23888 89
imp 23889 89
all 23890
imp 23891 89
imp 23885 23892
all 23893
+ 352 20663
+ 356 18819
= 23895 23896
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 23903 22542
all 23904
all 23905
spec 378 17 1666
spec 23906 1 23907
spec 23894 0 23908
spec 23876 5 23909
+ 142 127
+ 23911 354
= 23912 464
imp 23913 89
all 23914
imp 23915 89
imp 23916 89
all 23917
imp 23918 89
= 1 2912
refl 2910
law 23921
subst 23920 2910 5 2916 23922
refl 8
law 23924
spec 23538 8 23549
mp 417 23926 1666
subst 23537 8 8 23925 23927
subst 23919 5 2910 23923 23928
mp 23859 23910 23929
mp 23839 23850 23930
intro 23931
mp 418 1666 23932
= 23851 389
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
+ 23911 357
= 23529 23941
imp 23942 89
all 23943
imp 23944 89
imp 23945 89
all 23946
imp 23947 89
imp 23919 23948
spec 23547 8 23548
spec 23949 5 23950
+ 15907 357
= 23529 23952
imp 23953 89
all 23954
imp 23955 89
imp 23956 89
all 23957
imp 23958 89
imp 23875 23868
imp 23892 23885
all 23961
imp 22542 23903
all 23963
all 23964
spec 404 17 1666
spec 23965 1 23966
spec 23962 0 23967
spec 23960 5 23968
imp 3610 23847
spec 407 17 1666
spec 23970 1 23971
mp 329 23972 1666
mp 23839 23969 23973
subst 23959 8 8 23925 23974
subst 23919 2910 5 2916 23975
mp 23940 23951 23976
intro 23977
mp 419 23933 23978
intro 23979
gen 23980
gen 23981
gen 23982
mp 425 23831 23983
intro 23984
= 380 23832
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
all 23990
imp 23991 89
* 127 0
+ 17 23993
= 23994 341
imp 23995 89
all 23996
imp 23997 89
spec 23990 0 1666
* 17 0
+ 5 24000
+ 0 70
= 24001 24002
spec 23996 1 1666
= 23994 1
= 163 1
+ 0 163
= 1 24007
= 24007 1
+ 0 2649
spec 3 2649 1666
= 24007 2
refl 24002
law 24013
subst 24012 70 2649 10572 24014
subst 24009 24010 2649 24011 24015
subst 24008 24002 2649 24016 24014
subst 24006 2649 24002 24017 10572
= 1 163
refl 70
law 24020
subst 24019 70 5 1666 24021
subst 10231 70 24002 24018 24022
= 23994 25
mul0 17
law 24025
refl 24001
law 24027
subst 24024 24000 0 24026 24028
subst 24005 2910 5 2916 24029
subst 24005 5 24002 24023 24030
mp 24003 24004 24031
intro 24032
mp 23998 23999 24033
intro 24034
mp 23992 1666 24035
intro 24036
gen 24037
mp 305 1666 24038
intro 24039
dne 24040
intro 24041
gen 24042
gen 24043
mp 408 23985 24044
intro 24045
+ 10542 517
+ 23652 519
= 24047 24048
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
+ 142 516
+ 24056 20663
+ 23666 18819
= 24057 24058
imp 24059 89
all 24060
imp 24061 89
imp 24062 89
all 24063
imp 24064 89
+ 10542 22486
= 24066 24048
imp 24067 89
all 24068
imp 24069 89
spec 24063 5 1666
spec 24068 1 1666
= 24066 1
+ 17 366
+ 127 22631
= 24075 1
+ 17 367
+ 127 22635
= 24078 1
+ 10563 356
+ 23652 517
= 1 24081
= 24081 1
+ 356 10563
+ 23652 15594
= 24085 1
+ 17 16053
+ 127 15621
+ 15594 128
= 24088 24089
spec 10617 10563 10618
spec 24090 127 24091
+ 17 16115
+ 127 16117
= 24094 128
refl 24093
law 24096
subst 24095 16115 16053 16120 24097
+ 127 143
= 23653 24099
spec 10636 127 10637
spec 24100 10563 24101
subst 24086 24093 24087 24098 24102
subst 24086 24087 24080 24092 24103
= 24081 23653
refl 358
law 24106
subst 24105 357 10563 16197 24107
subst 24083 24084 24080 24104 24108
subst 24082 358 24080 24109 24107
= 24078 128
refl 24077
law 24112
subst 24111 367 16053 22730 24113
subst 24079 24087 24080 24092 24114
subst 24079 24080 358 24110 24115
= 24075 128
refl 24074
law 24118
subst 24117 366 367 1666 24119
subst 24076 24077 358 24116 24120
+ 15577 352
= 1 24075
+ 17 22744
+ 127 15630
+ 15596 128
= 24125 24126
spec 10617 15577 10618
spec 24127 142 24128
subst 24117 366 22744 22786 24119
subst 24076 24124 24122 24129 24130
subst 24123 24074 24122 24131 24119
+ 352 15577
+ 10542 15596
= 24134 1
+ 17 22779
+ 353 15596
+ 127 24137
= 24138 128
refl 24136
law 24140
subst 24139 22779 22744 22780 24141
spec 10633 15577 10638
subst 24135 24136 24124 24142 24143
subst 24135 24124 24122 24129 24144
= 24066 10631
refl 355
law 24147
subst 24146 354 15577 22782 24148
subst 24073 24133 24122 24145 24149
subst 24073 24122 24074 24132 24150
subst 24073 24074 358 24121 24151
mp 359 24072 24152
intro 24153
mp 24070 24071 24154
intro 24155
mp 24065 1666 24156
intro 24157
gen 24158
mp 370 1666 24159
intro 24160
dne 24161
mp 24055 1666 24162
intro 24163
gen 24164
mp 373 1666 24165
intro 24166
dne 24167
intro 24168
gen 24169
gen 24170
gen 24171
gen 24172
mp 405 24046 24173
intro 24174
= 463 23530
imp 24176 89
all 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
= 22635 20696
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
all 24187
imp 24188 89
spec 24187 1 1666
= 285 380
spec 24177 5 1666
+ 142 20560
= 1 24193
refl 380
law 24195
subst 24194 380 285 1666 24196
mp 24191 24192 24197
intro 24198
mp 24179 24190 24199
intro 24200
mp 24189 1666 24201
intro 24202
gen 24203
mp 383 1666 24204
intro 24205
dne 24206
mp 24182 1666 24207
intro 24208
gen 24209
mp 386 1666 24210
intro 24211
dne 24212
intro 24213
gen 24214
gen 24215
gen 24216
mp 400 24175 24217
intro 24218
= 22631 520
imp 24220 89
all 24221
imp 24222 89
spec 22483 5 1666
spec 24221 1 1666
= 24074 24077
+ 1 22631
+ 1 22635
= 24227 24228
= 22631 22635
imp 24229 24230
+ 1 23063
= 24232 13
= 23063 5
imp 24233 24234
all 24235
spec 46 366 1666
spec 24236 367 24237
spec 24231 17 24238
= 1 24078
subst 24240 24077 24080 24115 24113
subst 24083 24080 24077 24241 24109
subst 24073 358 24077 24242 1666
= 1 24066
subst 24244 355 24122 24150 24148
subst 24076 24122 355 24245 24131
subst 24076 355 24077 24243 24246
mp 24226 24239 24247
mp 368 24225 24248
intro 24249
mp 24223 24224 24250
intro 24251
mp 22485 1666 24252
intro 24253
gen 24254
mp 361 1666 24255
intro 24256
dne 24257
mp 527 1666 24258
intro 24259
gen 24260
mp 364 1666 24261
intro 24262
dne 24263
intro 24264
gen 24265
gen 24266
gen 24267
gen 24268
mp 379 24219 24269
intro 24270
+ 127 161
= 284 24272
imp 24273 89
all 24274
imp 24275 89
= 284 161
imp 24277 89
all 24278
imp 24279 89
= 357 10580
imp 24281 89
all 24282
imp 24283 89
= 357 142
imp 24285 89
all 24286
imp 24287 89
imp 24284 24288
imp 9732 24289
= 519 18
imp 24291 89
all 24292
imp 24293 89
imp 24294 9738
imp 9742 24295
all 24296
spec 338 127 1666
spec 24297 17 24298
spec 24290 163 24299
= 163 163
spec 24278 5 1666
refl 163
law 24303
mp 24301 24302 24304
intro 24305
mp 24280 24300 24306
= 317 340
spec 24274 1 1666
= 1 24272
refl 340
law 24311
subst 24310 340 341 1666 24312
+ 0 282
= 1 24314
= 24314 1
+ 0 3031
spec 3 3031 1666
= 24314 2
refl 341
law 24320
subst 24319 317 3031 17217 24321
subst 24316 24317 3031 24318 24322
subst 24315 341 3031 24323 24321
subst 11181 3031 341 24324 17217
subst 11181 341 340 24313 24325
mp 24308 24309 24326
intro 24327
mp 24276 24307 24328
mp 11179 1666 24329
intro 24330
gen 24331
mp 344 1666 24332
intro 24333
dne 24334
mp 321 1666 24335
intro 24336
gen 24337
mp 347 1666 24338
intro 24339
dne 24340
intro 24341
gen 24342
gen 24343
mp 351 24271 24344
intro 24345
= 317 15699
imp 24347 89
all 24348
imp 24349 89
= 284 18
imp 24351 89
all 24352
imp 24353 89
imp 24354 3610
imp 9724 24355
= 357 18
imp 24357 89
all 24358
imp 24359 89
imp 24360 9732
imp 9728 24361
all 24362
spec 333 17 1666
spec 24363 1 24364
spec 24356 5 24365
mp 329 24366 1666
subst 3610 8 13 15935 1666
mp 24350 24367 24368
intro 24369
intro 24370
gen 24371
gen 24372
gen 24373
mp 339 24346 24374
intro 24375
= 284 409
imp 24377 89
all 24378
+ 23911 1
= 24380 142
imp 24381 89
all 24382
imp 24383 89
spec 102 142 1666
subst 9742 0 17 21029 24385
intro 24386
= 128 0
imp 24388 89
all 24389
imp 24390 89
spec 315 17 1666
+ 0 142
= 23653 24393
imp 24394 89
all 24395
imp 24396 89
+ 0 5
= 10634 24398
imp 24399 89
all 24400
imp 24401 89
= 143 0
imp 24403 89
all 24404
imp 24405 89
imp 24402 24406
+ 958 1
= 24408 18
imp 24409 89
all 24410
imp 24411 89
imp 24412 13465
all 24413
spec 181 17 1666
spec 24414 0 24415
spec 24407 127 24416
= 24380 24393
imp 24418 89
all 24419
imp 24420 89
= 23653 23911
imp 24422 89
all 24423
imp 24424 89
+ 353 142
= 23667 24426
imp 24427 89
all 24428
imp 24429 89
+ 24426 1
= 24431 5
imp 24432 89
all 24433
imp 24434 89
imp 24435 23679
imp 24430 24436
+ 0 127
spec 23694 409 23695
spec 24437 24438 24439
= 356 409
= 23652 1
imp 24442 23679
spec 125 356 1666
spec 24443 409 24444
= 1 23911
spec 10460 17 10461
refl 409
law 24448
subst 24446 409 356 24447 24449
mp 24441 24445 24450
mp 24425 24440 24451
= 143 24393
imp 24453 89
all 24454
imp 24455 89
= 24431 353
imp 24457 89
all 24458
imp 24459 89
imp 9827 24435
imp 24460 24461
+ 516 353
+ 24463 1
= 24464 17
imp 24465 89
all 24466
imp 24467 89
= 24464 5
imp 24469 89
all 24470
imp 24471 89
imp 123 24472
imp 24468 24473
all 24474
spec 140 409 1666
spec 24475 127 24476
spec 24462 24438 24477
mp 24384 24478 1666
= 127 24438
spec 15252 24438 15253
= 1 24393
spec 3 127 1666
refl 24438
law 24484
subst 24482 24438 127 24483 24485
mp 24480 24481 24486
mp 24456 24479 24487
mp 24421 24452 24488
mp 24397 24417 24489
mp 24391 24392 24490
mp 3843 24387 24491
intro 24492
+ 354 1
= 24494 142
imp 24495 89
all 24496
imp 24497 89
= 24380 354
imp 24499 89
all 24500
imp 24501 89
= 24431 22486
imp 24503 89
all 24504
imp 24505 89
+ 22486 1
= 24507 5
imp 24508 89
all 24509
imp 24510 89
imp 24511 24435
imp 24506 24512
spec 24475 284 24476
spec 24513 127 24514
= 409 284
= 23911 1
imp 24517 24435
spec 125 409 1666
spec 24518 284 24519
= 1 354
refl 284
law 24522
subst 24521 284 409 1666 24523
mp 24516 24520 24524
mp 24502 24515 24525
= 20626 142
imp 24527 89
all 24528
imp 24529 89
= 24494 20560
imp 24531 89
all 24532
imp 24533 89
= 24507 22652
imp 24535 89
all 24536
imp 24537 89
+ 22652 1
= 24539 5
imp 24540 89
all 24541
imp 24542 89
imp 24543 24511
imp 24538 24544
+ 23062 1
= 24546 17
imp 24547 89
all 24548
imp 24549 89
= 24546 5
imp 24551 89
all 24552
imp 24553 89
imp 123 24554
imp 24550 24555
all 24556
spec 140 284 1666
spec 24557 282 24558
spec 24545 127 24559
= 13220 516
imp 24561 89
all 24562
imp 24563 89
= 24507 517
imp 24565 89
all 24566
imp 24567 89
imp 123 24568
imp 24564 24569
= 11569 1001
imp 24571 89
all 24572
imp 24573 89
+ 22505 1
= 24575 20663
imp 24576 89
all 24577
imp 24578 89
imp 123 24579
imp 24574 24580
all 24581
= 11578 127
imp 24583 89
all 24584
imp 24585 89
+ 23067 1
= 24587 163
imp 24588 89
all 24589
imp 24590 89
imp 123 24591
imp 24586 24592
all 24593
all 24594
spec 172 142 1666
spec 24595 142 24596
spec 24582 1 24597
spec 24570 5 24598
spec 107 142 1666
mp 23707 24599 24600
mp 219 24601 23626
mp 24534 24560 24602
= 282 127
= 20560 1
imp 24605 24543
spec 125 282 1666
spec 24606 127 24607
mp 24604 24608 1666
mp 24530 24603 24609
mp 24498 24526 24610
mp 24384 24493 24611
mp 20555 1666 24612
intro 24613
= 519 142
imp 24615 89
all 24616
imp 24617 89
spec 24616 1 1666
= 23530 23911
= 16201 10459
= 517 142
imp 24621 24622
+ 1 22505
= 24624 13
= 22505 5
imp 24625 24626
all 24627
spec 46 357 1666
spec 24628 127 24629
spec 24623 142 24630
= 518 1
+ 20560 357
+ 22652 517
= 24634 1
* 353 25
* 516 150
= 24637 1
= 24637 519
refl 24636
law 24640
subst 24639 25 5 1666 24641
subst 24638 354 23911 1666 24642
= 1 24637
* 516 128
+ 22652 519
= 24645 24646
* 1001 8
+ 20663 18819
= 24648 24649
all 24650
spec 74 353 1666
spec 24651 17 24652
spec 24647 1 24653
subst 24644 24636 24633 24654 24641
subst 24635 24636 23911 24643 24655
= 518 16201
= 1 22652
refl 20560
law 24659
subst 24658 20560 142 1666 24660
refl 23530
law 24662
subst 24657 142 20560 24661 24663
subst 24632 24633 23911 24656 24664
mp 24620 24631 24665
mp 20552 24619 24666
intro 24667
mp 24618 1666 24668
intro 24669
gen 24670
mp 122 1666 24671
intro 24672
dne 24673
mp 20555 1666 24674
intro 24675
mp 215 24614 24676
intro 24677
dne 24678
mp 20555 1666 24679
intro 24680
gen 24681
mp 24379 1666 24682
intro 24683
dne 24684
mp 9724 1666 24685
intro 24686
gen 24687
mp 320 1666 24688
intro 24689
dne 24690
intro 24691
intro 24692
gen 24693
gen 24694
gen 24695
mp 334 24376 24696
intro 24697
spec 229 1 1666
spec 228 0 24699
mp 314 24700 1666
mp 112 24701 3365
intro 24702
gen 24703
mp 316 24698 24704
intro 24705
+ 163 1
= 24707 17
imp 24708 89
all 24709
imp 24710 89
= 128 163
imp 24712 89
all 24713
imp 24714 89
= 143 161
imp 24716 89
all 24717
imp 24718 89
= 162 5
imp 24720 89
all 24721
imp 24722 89
imp 24723 1112
imp 24719 24724
spec 13468 70 13469
spec 24725 5 24726
= 143 282
imp 24728 89
all 24729
imp 24730 89
imp 235 24731
spec 301 17 1666
spec 24732 1 24733
mp 235 24734 4098
mp 24715 24727 24735
imp 24006 24723
spec 125 70 1666
spec 24737 5 24738
mp 303 24739 1666
mp 24711 24736 24740
intro 24741
= 163 317
subst 24743 1 0 1666 24021
subst 24006 24000 0 24026 24744
subst 10231 70 0 24745 24022
mp 629 1666 24746
intro 24747
mp 207 24742 24748
mp 132 1666 24749
intro 24750
gen 24751
mp 305 1666 24752
intro 24753
dne 24754
intro 24755
intro 24756
gen 24757
gen 24758
mp 310 24706 24759
intro 24760
+ 3039 1
= 24762 69
imp 24763 89
all 24764
imp 24765 89
= 25 3039
imp 24767 89
all 24768
imp 24769 89
= 128 3042
imp 24771 89
all 24772
imp 24773 89
+ 3042 1
= 24775 5
imp 24776 89
all 24777
imp 24778 89
imp 24779 136
imp 24774 24780
spec 15215 10675 15216
spec 24781 59 24782
= 5 10675
spec 23628 10675 23629
= 1 3039
refl 10675
law 24787
subst 24786 10675 5 15765 24788
mp 24784 24785 24789
mp 24770 24783 24790
= 24775 163
imp 24792 89
all 24793
imp 24794 89
imp 235 24795
imp 17330 24796
= 162 282
imp 24798 89
all 24799
imp 24800 89
imp 123 24801
imp 15265 24802
all 24803
= 9823 127
imp 24805 89
all 24806
imp 24807 89
= 20626 163
imp 24809 89
all 24810
imp 24811 89
imp 123 24812
imp 24808 24813
all 24814
all 24815
spec 172 5 1666
spec 24816 5 24817
spec 24804 51 24818
spec 24797 1 24819
mp 13674 24820 13676
mp 235 24821 1666
mp 24766 24791 24822
intro 24823
gen 24824
gen 24825
mp 302 24761 24826
intro 24827
+ 928 23993
+ 5 317
= 24829 24830
imp 24831 89
all 24832
imp 24833 89
spec 290 0 1666
+ 266 24000
+ 1 69
= 24836 24837
spec 24832 5 1666
= 24829 1
+ 1 3541
+ 5 486
= 1 24842
= 24842 8
refl 24837
law 24845
subst 24844 69 3541 3549 24846
subst 24843 24837 24841 24847 24846
+ 24841 0
add0 24841
law 24850
+ 24841 24000
+ 16398 23993
+ 16398 1
= 24853 24854
refl 24852
law 24856
subst 24855 24000 0 24026 24857
+ 1 23993
= 24829 24859
= 928 1
spec 17704 1 17705
= 928 13
refl 266
law 24864
subst 24863 69 3541 3549 24865
subst 24861 16374 24841 24862 24866
refl 24836
law 24868
subst 24860 266 24841 24867 24869
subst 24840 24852 24849 24858 24870
subst 24840 24849 24841 24851 24871
subst 24840 24841 24837 24848 24872
mp 24838 24839 24873
intro 24874
mp 24834 24835 24875
intro 24876
gen 24877
gen 24878
gen 24879
mp 295 24828 24880
intro 24881
= 24707 142
imp 24883 89
imp 3489 24884
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
all 24890
imp 24891 89
+ 1376 5
= 24893 142
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
imp 3333 24898
imp 24899 89
imp 24900 89
all 24901
spec 260 1 1666
spec 259 17 24903
+ 10102 1
= 24905 353
imp 24906 89
imp 17308 24907
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
imp 24912 89
all 24913
imp 24914 89
+ 1045 1
= 24916 516
imp 24917 89
imp 17399 24918
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
all 24924
imp 24925 89
spec 24924 1 1666
imp 1063 24895
imp 24928 89
spec 24910 5 1666
mp 24894 14729 1666
intro 24931
mp 24929 24930 24932
intro 24933
mp 24912 24927 24934
intro 24935
mp 24926 1666 24936
intro 24937
gen 24938
mp 24896 1666 24939
intro 24940
dne 24941
intro 24942
mp 24897 1666 1666
intro 24944
intro 24945
mp 24899 1666 24946
intro 24947
dne 24948
mp 24897 24943 24949
intro 24950
mp 3333 1666 1666
intro 24952
intro 24953
mp 24899 1666 24954
intro 24955
dne 24956
mp 3333 24951 24957
intro 24958
mp 24900 24959 1666
mp 24915 1666 24960
intro 24961
gen 24962
mp 24902 24904 24963
intro 24964
dne 24965
subst 3822 208 5 19002 24966
mp 24892 1666 24967
intro 24968
gen 24969
mp 211 18985 24970
intro 24971
dne 24972
intro 24973
gen 24974
gen 24975
mp 279 24882 24976
intro 24977
= 249 183
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
imp 247 24983
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
imp 259 24988
all 24989
= 24893 0
imp 24991 89
all 24992
imp 24993 89
imp 24994 89
imp 3333 24995
imp 24996 89
imp 24997 89
all 24998
imp 24999 89
ind 259
+ 58 0
= 25002 0
imp 25003 89
all 25004
imp 25005 89
imp 25006 89
imp 241 25007
imp 25008 89
spec 24998 0 1666
* 208 0
+ 25011 0
= 25012 0
spec 25004 0 1666
* 6 0
+ 25015 0
= 25016 1
mul0 208
law 25018
add0 25011
law 25020
subst 25017 25011 0 25019 25021
mp 25013 25014 25022
intro 25023
mp 25006 19898 25024
intro 25025
mp 25009 25010 25026
intro 25027
mp 25000 25001 25028
+ 1048 5
= 25030 243
imp 25031 89
all 25032
imp 25033 89
imp 25034 89
imp 17308 25035
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
mp 253 1666 1666
intro 25041
intro 25042
mp 255 1666 25043
intro 25044
dne 25045
+ 10988 5
= 25047 647
imp 25048 89
all 25049
imp 25050 89
imp 25051 89
imp 17399 25052
imp 25053 89
imp 25054 89
all 25055
imp 25056 89
= 6 243
imp 25058 89
= 12322 647
imp 25060 89
all 25061
imp 25062 89
+ 1048 183
= 25064 243
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
imp 25063 25069
imp 25070 89
spec 25055 6 1666
imp 2907 89
= 12327 5
imp 25074 89
all 25075
imp 25076 89
imp 25073 25077
imp 1696 25078
spec 225 6 1666
spec 25079 243 25080
mp 13682 25081 1666
mp 25059 25082 1666
mp 25063 1666 25083
+ 248 6
= 25085 183
spec 25066 1 1666
+ 1045 183
= 25088 1
s 249
s 14545
= 25091 208
refl 25090
law 25093
subst 25092 249 17 1666 25094
addS 248 5
law 25096
subst 25089 25090 183 25095 25097
mp 25086 25087 25098
intro 25099
mp 25068 25084 25100
intro 25101
mp 25071 25072 25102
intro 25103
mp 25057 1666 25104
intro 25105
+ 1048 0
= 25107 243
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
imp 11334 25112
imp 25113 89
spec 25055 0 1666
spec 241 127 1666
mp 11334 1666 25116
* 243 208
+ 25118 0
= 25119 183
spec 25109 208 1666
+ 14978 0
= 25122 1
+ 248 243
= 14823 1
+ 64 1
+ 64 183
= 25126 25127
= 1 647
subst 19972 6 243 1666 21635
refl 243
law 25131
subst 25129 243 6 25130 25132
+ 58 6
refl 25134
law 25135
subst 25128 6 243 25133 25136
subst 25125 25085 183 25098 25137
mulS 243 1
law 25139
add0 25118
law 25141
subst 25123 25118 25124 25140 25142
subst 25123 25124 183 25138 25143
mp 25120 25121 25144
intro 25145
mp 25111 25117 25146
intro 25147
mp 25114 25115 25148
intro 25149
mp 25057 1666 25150
intro 25151
mp 25059 25106 25152
intro 25153
dne 25154
mp 25057 1666 25155
intro 25156
gen 25157
mp 252 25046 25158
intro 25159
dne 25160
intro 25161
mp 255 1666 14713
intro 25163
dne 25164
mp 247 25162 25165
mp 25040 1666 25166
intro 25167
gen 25168
mp 258 1666 25169
intro 25170
dne 25171
intro 25172
gen 25173
mp 24990 25029 25174
gen 25175
mp 261 24978 25176
intro 25177
gen 20615
mp 242 25178 25179
intro 25180
spec 213 1 1666
spec 5273 1 5274
mp 235 25183 1666
mp 4086 25184 11285
intro 25185
mp 207 25182 25186
intro 25187
gen 25188
mp 237 25181 25189
intro 25190
spec 11591 1 11592
spec 3359 5 25192
spec 12612 1 12613
mp 123 25194 1666
mp 202 25195 1666
mp 201 25193 25196
mp 219 25197 1666
mp 13719 13720 25198
intro 25199
dne 25200
intro 25201
intro 25202
gen 25203
gen 25204
mp 230 25191 25205
intro 25206
mp 207 25182 1666
spec 650 1 1666
+ 647 5
= 25210 1
= 1 148
refl 150
law 25213
subst 25212 150 17 1666 25214
subst 11004 17 150 25215 11012
= 25210 143
+ 51 13475
+ 127 208
+ 142 6
= 1 25220
= 25220 1
+ 142 1899
= 25223 1
+ 51 10580
= 25225 231
spec 10460 1 10461
refl 10612
law 25228
subst 25226 128 13475 25227 25229
spec 10510 1 10516
subst 25224 10612 25218 25230 25231
= 25220 143
refl 25219
law 25234
subst 25233 208 231 18261 25235
subst 25222 10611 25218 25232 25236
subst 25221 25219 25218 25237 25235
+ 10451 1
+ 10609 5
= 25240 1
+ 10609 1
= 25242 10509
spec 1972 127 1973
spec 25243 1 25244
subst 25241 10612 25218 25230 25245
= 25210 13
refl 1142
law 25248
subst 25247 243 10451 16705 25249
subst 25211 25239 25218 25246 25250
subst 25211 25218 25219 25238 25251
subst 25217 208 5 19002 25252
subst 25211 150 17 25216 25253
mp 3354 25209 25254
intro 25255
mp 652 1666 25256
intro 25257
gen 25258
mp 211 25208 25259
intro 25260
dne 25261
mp 3357 1666 25262
intro 25263
= 127 128
subst 25265 0 1 11285 23814
subst 11875 25 5 1666 25266
mp 37 1666 25267
intro 25268
dne 25269
mp 3357 1666 25270
intro 25271
mp 207 25264 25272
intro 25273
dne 25274
mp 3357 1666 25275
intro 25276
gen 25277
mp 122 1666 25278
intro 25279
dne 25280
intro 25281
intro 25282
gen 25283
gen 25284
mp 226 25207 25285
intro 25286
imp 201 89
= 8 183
imp 25289 89
all 25290
imp 25291 89
imp 25288 25292
all 25293
imp 221 25294
all 25295
imp 112 89
imp 25297 314
all 25298
ind 221
mp 112 1666 3365
intro 25301
dne 25302
intro 25303
gen 25304
mp 25299 25300 25305
= 25 243
imp 25307 89
all 25308
imp 25309 89
spec 190 1 1666
spec 189 17 25311
imp 19929 855
spec 25313 1 1666
= 648 6
imp 25315 89
all 25316
imp 25317 89
imp 1112 25318
spec 190 17 1666
spec 25319 1 25320
mp 136 25321 1666
subst 1711 208 5 19002 25322
mp 3357 1666 25323
intro 25324
mp 801 25314 25325
mp 797 25312 25326
subst 19925 208 5 19002 25327
mp 25310 1666 25328
intro 25329
gen 25330
mp 211 25208 25331
intro 25332
dne 25333
mp 25292 1666 25334
intro 25335
spec 112 6 1666
subst 19858 0 1 11285 25337
mp 25292 1666 25338
intro 25339
mp 207 25336 25340
intro 25341
dne 25342
intro 25343
gen 25344
intro 25345
gen 25346
mp 25296 25306 25347
mp 222 25287 25348
intro 25349
= 208 0
imp 25351 89
= 6 208
imp 25353 89
all 25354
imp 25355 89
imp 25352 25356
imp 213 25357
all 25358
= 0 0
imp 25360 89
= 0 208
imp 25362 89
all 25363
imp 25364 89
imp 25361 25365
ind 213
mp 25360 1666 4094
intro 25368
dne 25369
intro 25370
mp 25366 25367 25371
= 208 208
spec 25354 1 1666
refl 208
law 25375
mp 25373 25374 25376
intro 25377
intro 25378
intro 25379
gen 25380
mp 25359 25372 25381
mp 214 25350 25382
intro 25383
mp 201 25193 1666
spec 125 1 1666
spec 124 5 25386
subst 10527 5 1 1666 10529
mp 602 25387 25388
mp 219 25385 25389
mp 13719 13720 25390
intro 25391
intro 25392
gen 25393
gen 25394
mp 205 25384 25395
intro 25396
nz 1
law 25398
+ 5 208
= 25400 2910
+ 1 6
= 25402 3450
= 6 0
imp 25403 25404
+ 1 183
= 25406 13
= 183 5
imp 25407 25408
all 25409
spec 46 208 1666
spec 25410 0 25411
spec 25405 5 25412
+ 17 6
= 25414 1
subst 18223 5 2910 23923 1666
+ 17 1899
= 25417 1
spec 1858 1 1864
subst 25418 1970 18220 18230 25419
= 25414 25
refl 25400
law 25422
subst 25421 208 231 18261 25423
subst 25415 17163 18220 25420 25424
subst 25415 18220 7 18238 25425
subst 25415 7 2910 25416 25426
mp 25401 25413 25427
mp 25351 25399 25428
mp 89 1666 25429
intro 25430
gen 25431
mp 194 1666 25432
intro 25433
dne 25434
intro 25435
gen 25436
mp 197 25397 25437
intro 25438
spec 21645 1 1666
+ 243 5
= 25441 208
subst 10527 5 25 23788 10529
= 25441 1
+ 51 42
s 25
= 1 10442
= 10442 1
+ 42 51
= 10448 1
+ 1 2268
spec 17164 17 17166
+ 1 1904
= 10455 8
refl 25453
law 25455
subst 25454 1904 2268 18618 25456
= 23575 1860
spec 22 17 15690
spec 25458 51 25459
subst 25450 25453 25451 25457 25460
subst 25450 25451 25445 25452 25461
s 42
= 1 10448
+ 42 0
s 25465
= 10476 208
add0 42
law 25468
refl 25466
law 25470
subst 25467 25465 42 25469 25471
addS 42 0
law 25473
subst 25450 25466 25463 25472 25474
refl 25449
law 25476
subst 25464 25449 25463 25475 25477
= 10442 208
refl 25446
law 25480
subst 25479 25 42 23153 25481
subst 25448 25463 25449 25478 25482
subst 25448 25449 25445 25462 25483
subst 25447 25446 25445 25484 25481
+ 10451 5
= 25486 1
= 10502 231
refl 1857
law 25489
subst 25488 25 42 23153 25490
= 25239 10612
spec 1972 17 1973
spec 25492 1 25493
subst 25487 1857 25445 25491 25494
= 25441 13
refl 184
law 25497
subst 25496 183 2268 18631 25498
subst 25444 2747 25445 25495 25499
subst 25444 25445 25446 25485 25500
subst 25442 25 5 25443 25501
mp 185 25440 25502
intro 25503
mp 21647 1666 25504
intro 25505
gen 25506
mp 122 1666 25507
intro 25508
dne 25509
intro 25510
gen 25511
gen 25512
mp 191 25439 25513
intro 25514
spec 145 1 1666
+ 128 5
= 25517 18
= 10634 128
= 10580 127
imp 25519 25520
= 13164 8
= 13163 5
imp 25522 25523
all 25524
spec 40 128 1666
spec 25525 17 25526
spec 25521 5 25527
+ 10580 17
= 25529 1
+ 1 443
+ 148 5
= 1 25532
= 25532 1
+ 352 5
= 25535 1
+ 5 13475
spec 32 127 15989
+ 17 10580
= 25539 25
refl 1860
law 25541
subst 25540 128 13475 25227 25542
spec 10468 1 10469
subst 25536 1860 25537 25543 25544
subst 25536 25537 25531 25538 25545
= 25532 13
refl 174
law 25548
subst 25547 150 443 10492 25549
subst 25534 23575 25531 25546 25550
subst 25533 174 25531 25551 25549
+ 13475 5
+ 23483 17
= 25554 1
+ 1 150
+ 5 148
= 25557 8
refl 25556
law 25559
subst 25558 150 443 10492 25560
+ 23483 1
= 25562 10615
spec 22 127 15690
spec 25563 5 25564
subst 25555 25556 25531 25561 25565
= 25529 42
refl 25517
law 25568
subst 25567 128 13475 25227 25569
subst 25530 25553 25531 25566 25570
subst 25530 25531 174 25552 25571
subst 25530 174 18 1666 25572
mp 25518 25528 25573
mp 129 25516 25574
intro 25575
mp 147 1666 25576
intro 25577
gen 25578
mp 177 1666 25579
intro 25580
dne 25581
intro 25582
gen 25583
gen 25584
gen 25585
mp 182 25515 25586
intro 25587
= 21323 161
imp 25589 89
all 25590
imp 25591 89
= 21335 537
imp 25593 89
all 25594
imp 25595 89
+ 10559 284
+ 537 25597
= 25598 161
spec 25594 25597 1666
+ 500 64
+ 21197 25601
= 25602 3031
= 1 15536
refl 958
law 25605
subst 25604 958 142 1666 25606
subst 14514 142 958 25607 14516
* 15536 5
+ 500 25609
+ 21197 25610
* 15536 1
= 25611 25612
= 1 10580
refl 128
law 25615
subst 25614 128 17 1666 25616
subst 11004 17 128 25617 11012
= 25611 1
+ 10559 16465
+ 10563 25620
+ 64 25621
* 958 128
* 15536 10580
= 1 25624
= 25624 1
* 23490 13475
+ 17 516
* 25628 23483
= 25629 1
+ 64 10559
+ 10563 16465
+ 25631 25632
+ 3541 500
+ 15594 22608
+ 25634 25635
= 25636 1
+ 10559 25632
+ 64 25638
+ 500 25635
+ 3541 25640
= 25641 16374
+ 500 15621
+ 15594 17674
= 25643 25644
spec 18675 10563 18676
spec 25645 16465 25646
refl 25639
law 25648
subst 25642 25638 25621 25647 25649
+ 25634 1
+ 3541 17674
= 25651 25652
spec 16485 10559 16486
spec 25653 25632 25654
subst 25637 25639 25622 25650 25655
* 5 13475
* 353 13475
+ 25657 25658
* 17 23483
* 516 23483
+ 25660 25661
= 25662 1
+ 25631 25658
+ 25634 25661
= 25665 25651
= 25661 1
+ 357 537
+ 517 21197
= 25669 1
+ 10563 537
+ 15594 21197
= 25672 15621
spec 16195 127 16196
refl 25671
law 25675
subst 25673 537 16465 25674 25676
+ 1 21197
= 25669 25678
refl 25668
law 25680
subst 25679 357 10563 16197 25681
subst 25670 25671 25632 25677 25682
* 516 8
+ 517 519
= 25684 25685
spec 24651 1 24652
spec 25686 127 25687
subst 25667 25668 25632 25683 25688
refl 25664
law 25690
subst 25666 25658 25632 25689 25691
+ 1 25661
= 25662 25693
= 25660 1
+ 59 10559
+ 69 500
= 25697 18497
refl 25696
law 25699
subst 25698 59 64 17730 25700
spec 15756 1 15757
spec 72 127 25702
subst 25695 25696 25631 25701 25703
refl 25659
law 25705
subst 25694 25657 25631 25704 25706
subst 25663 25664 25633 25692 25707
* 25628 1
+ 70 519
= 25709 25710
* 150 1
+ 317 59
= 25712 25713
all 25714
spec 80 5 1666
spec 25715 353 25716
spec 25711 13475 25717
subst 25630 25659 25633 25708 25718
subst 25630 25633 25622 25656 25719
* 23490 128
* 25628 10580
= 25722 25709
refl 25721
law 25724
subst 25723 128 13475 25227 25725
* 1 10580
= 25624 25727
spec 15843 5 15844
refl 25623
law 25730
subst 25728 958 23490 25729 25731
subst 25626 25721 25627 25726 25732
subst 25626 25627 25622 25720 25733
subst 25625 25623 25622 25734 25731
+ 10563 10559
+ 64 25736
+ 16465 25737
+ 15594 500
+ 3541 25739
+ 22608 25740
= 25741 1
+ 16465 25736
+ 64 25743
+ 22608 25739
+ 3541 25745
= 25746 16374
= 25745 1
+ 16465 10559
+ 10563 25749
+ 22608 500
+ 15594 25751
= 25752 15621
+ 22608 1
+ 1 22608
= 25754 25755
spec 15 16465 1666
spec 25756 10559 25757
refl 25750
law 25759
subst 25753 25749 25620 25758 25760
+ 22608 15621
+ 15594 25754
= 25762 25763
* 353 1001
+ 25765 8
+ 25765 1
+ 5 25767
= 25766 25768
all 25769
spec 34 16465 1666
spec 25770 10563 25771
spec 25764 10559 25772
subst 25748 25750 25621 25761 25773
refl 25744
law 25775
subst 25747 25743 25621 25774 25776
+ 22608 16374
+ 3541 25754
= 25778 25779
spec 25770 64 25771
spec 25780 25736 25781
subst 25742 25744 25622 25777 25782
* 958 1
+ 10559 25784
+ 16465 25785
+ 22608 25610
= 25787 25754
= 25610 1
+ 64 10563
+ 10559 25790
+ 3541 15594
+ 500 25792
= 25793 1
+ 10559 10563
+ 64 25795
+ 500 15594
+ 3541 25797
= 25798 16374
spec 18498 10563 18499
refl 25796
law 25801
subst 25799 25795 25736 25800 25802
+ 500 16374
= 25804 25652
spec 18675 64 18676
spec 25805 10563 25806
subst 25794 25796 25737 25803 25807
= 25610 17674
= 25609 1
* 23490 1
* 25628 5
= 25812 1
+ 59 357
+ 69 517
= 25815 1
+ 64 357
+ 3541 517
= 25818 16374
refl 25817
law 25820
subst 25819 357 10563 16197 25821
= 25815 16201
refl 25814
law 25824
subst 25823 59 64 17730 25825
subst 25816 25817 25790 25822 25826
spec 25711 1 25717
subst 25813 25814 25790 25827 25828
= 25609 64
refl 25784
law 25831
subst 25830 958 23490 25729 25832
subst 25810 25811 25790 25829 25833
refl 25785
law 25835
subst 25809 25784 25790 25834 25836
subst 25789 25791 25737 25808 25837
refl 25786
law 25839
subst 25788 25785 25737 25838 25840
+ 1 25610
= 25611 25842
+ 537 25785
refl 25844
law 25845
subst 25843 537 16465 25674 25846
subst 25619 25786 25738 25841 25847
subst 25619 25738 25622 25783 25848
subst 25619 25622 25623 25735 25849
subst 25613 128 17 25618 25850
subst 25603 958 142 25608 25851
mp 25599 25600 25852
intro 25853
mp 25596 1666 25854
intro 25855
gen 25856
mp 131 1666 25857
intro 25858
dne 25859
mp 25592 1666 25860
intro 25861
gen 25862
mp 146 1666 25863
intro 25864
dne 25865
intro 25866
intro 25867
gen 25868
gen 25869
gen 25870
gen 25871
mp 173 25588 25872
intro 25873
+ 10428 1
= 25875 148
imp 25876 89
all 25877
imp 25878 89
+ 1447 1
= 25880 10428
imp 25881 89
all 25882
imp 25883 89
+ 10428 8
= 25885 148
spec 25882 8 1666
+ 1447 18
= 25888 13475
= 25888 23719
= 25888 1
+ 5 10542
+ 1 25892
+ 958 128
+ 15536 10580
= 1 25895
= 25895 1
+ 23490 13475
+ 25628 23483
= 25899 1
+ 1 10542
+ 5 25901
spec 32 10542 15989
+ 353 13475
+ 5 25904
+ 516 23483
+ 17 25906
= 25907 25
= 25906 1
+ 1 10428
+ 5 1447
= 25911 8
spec 15843 127 15844
refl 25910
law 25914
subst 25912 10428 10542 25913 25915
+ 1001 8
+ 5 11569
= 25917 25918
all 25919
spec 34 353 1666
spec 25920 1 25921
spec 23110 127 25922
subst 25909 25910 25901 25916 25923
refl 25905
law 25925
subst 25908 25904 25901 25924 25926
+ 25628 1
+ 17 13220
= 25928 25929
spec 1917 353 1918
spec 25930 13475 25931
subst 25900 25905 25902 25927 25932
subst 25900 25902 25893 25903 25933
+ 23490 128
+ 25628 10580
= 25936 25928
refl 25935
law 25938
subst 25937 128 13475 25227 25939
+ 1 10580
= 25895 25941
refl 25894
law 25943
subst 25942 958 23490 25729 25944
subst 25897 25935 25898 25940 25945
subst 25897 25898 25893 25934 25946
subst 25896 25894 25893 25947 25944
+ 10542 13
+ 24056 15699
= 25950 1
+ 1 23490
+ 127 25952
+ 5 25628
+ 142 25954
= 25955 1
+ 127 23490
+ 1 25957
+ 142 25628
+ 5 25959
= 25960 8
+ 142 25
= 25962 10467
spec 10514 5 10515
spec 25963 353 25964
refl 25958
law 25966
subst 25961 25957 25892 25965 25967
spec 10616 23490 16133
subst 25956 25958 25893 25968 25969
+ 353 13
+ 127 25971
+ 516 15699
+ 142 25973
= 25974 143
= 25973 1
+ 1 958
+ 5 15536
= 25978 8
refl 25977
law 25980
subst 25979 958 23490 25729 25981
spec 23110 5 25922
subst 25976 25977 25952 25982 25983
refl 25972
law 25985
subst 25975 25971 25952 25984 25986
+ 24056 1
+ 142 13220
= 25988 25989
= 24408 10511
all 25991
spec 23 127 1666
spec 25992 353 25993
spec 25990 13 25994
subst 25951 25972 25953 25987 25995
subst 25951 25953 25893 25970 25996
+ 10542 8
+ 24056 18
= 25999 25988
refl 25998
law 26001
subst 26000 8 13 15935 26002
+ 1 18
= 25888 26004
refl 25885
law 26006
subst 26005 10428 10542 25913 26007
subst 25891 25998 25949 26003 26008
subst 25891 25949 25893 25997 26009
subst 25891 25893 25894 25948 26010
subst 25890 128 17 25618 26011
subst 25889 958 142 25608 26012
mp 25886 25887 26013
intro 26014
mp 25884 1666 26015
intro 26016
gen 26017
mp 131 1666 26018
intro 26019
dne 26020
mp 25879 1666 26021
intro 26022
gen 26023
mp 146 1666 26024
intro 26025
dne 26026
intro 26027
intro 26028
gen 26029
gen 26030
gen 26031
gen 26032
mp 160 25874 26033
intro 26034
= 10614 17
spec 24806 8 1666
+ 353 18
= 26038 1
= 26038 13
= 1 13163
subst 26041 10580 127 1666 13298
refl 127
law 26043
subst 17477 127 10580 26042 26044
+ 1 23483
+ 13163 5
= 1 26047
= 26047 1
+ 13472 5
= 26050 1
+ 5 10459
spec 32 142 15989
+ 17 958
= 26054 25
spec 10625 1 10626
refl 10615
law 26057
subst 26055 143 10459 26056 26058
+ 17 9823
= 23595 26060
spec 1917 142 1918
spec 26061 1 26062
subst 26051 10615 26052 26059 26063
subst 26051 26052 26046 26053 26064
= 26047 13
spec 10625 5 10626
refl 10634
law 26068
subst 26066 10580 23483 26067 26069
subst 26049 25562 26046 26065 26070
subst 26048 10634 26046 26071 26069
+ 142 13
+ 353 15699
= 26074 1
+ 5 13163
= 26076 8
refl 25941
law 26078
subst 26077 10580 23483 26067 26079
spec 23111 1 23112
spec 10513 5 26081
subst 26075 25941 26046 26080 26082
= 26038 9823
refl 10614
law 26085
subst 26084 8 13 15935 26086
subst 26039 26073 26046 26083 26087
subst 26039 26046 10634 26072 26088
subst 26040 10580 127 26045 26089
subst 26039 128 17 25618 26090
mp 26036 26037 26091
intro 26092
mp 24808 1666 26093
intro 26094
gen 26095
mp 131 1666 26096
intro 26097
dne 26098
mp 15212 1666 26099
intro 26100
gen 26101
mp 131 1666 26102
intro 26103
dne 26104
intro 26105
intro 26106
gen 26107
gen 26108
gen 26109
mp 141 26035 26110
intro 26111
= 2910 1
spec 121 0 1666
= 2912 1
subst 26115 5 1 1666 2916
mp 26113 26114 26116
intro 26117
intro 26118
gen 26119
gen 26120
mp 126 26112 26121
intro 26122
= 2013 208
spec 115 51 1666
= 1 6
subst 26126 208 231 18261 25376
subst 18247 231 208 26127 18245
mp 26124 26125 26128
intro 26129
gen 26130
mp 118 26123 26131
intro 26132
spec 110 1 1666
spec 3 1 1666
mp 3 26134 26135
intro 26136
gen 26137
mp 113 26133 26138
intro 26139
= 3450 1
spec 105 0 1666
mp 26141 26142 18251
intro 26143
gen 26144
mp 108 26140 26145
intro 26146
= 5941 0
spec 100 0 1666
mul0 1
law 26150
mp 26148 26149 26151
intro 26152
gen 26153
mp 103 26147 26154
intro 26155
spec 95 1 1666
mp 56 26157 10594
intro 26158
gen 26159
mp 98 26156 26160
intro 26161
spec 90 51 1666
mp 53 26163 10693
intro 26164
gen 26165
mp 93 26162 26166
intro 26167
* 69 208
* 5 208
* 17 26170
= 26169 26171
imp 84 26172
all 26173
* 59 0
* 5 5941
= 26175 26176
ind 84
* 69 0
= 26179 1
* 5 0
= 24000 70
= 1 26181
refl 5941
law 26184
subst 26183 5941 0 26151 26185
refl 26181
law 26187
subst 26182 0 5941 26186 26188
= 1 24000
mul0 5
law 26191
subst 26190 26181 0 26192 26188
subst 4086 26181 26176 26189 26193
mul0 59
law 26195
subst 26180 0 26176 26194 26196
mp 26177 26178 26197
* 486 6
= 26199 1
+ 82 69
* 486 5
+ 26202 486
= 26203 1
+ 83 69
+ 18926 486
= 26206 1
+ 59 5
* 17 26208
+ 69 17
* 127 26210
= 26211 317
* 17 6
= 1 26213
mulS 5 1
law 26215
refl 26170
law 26217
subst 26214 26170 26208 26216 26218
refl 26209
law 26220
subst 26212 26208 26170 26219 26221
= 1 26211
* 127 266
+ 18926 317
= 26224 26225
spec 3099 59 3100
spec 26226 5 26227
subst 26223 26209 26205 26228 26221
subst 26207 26209 26171 26222 26229
= 26203 18025
refl 26201
law 26232
subst 26231 82 83 1666 26233
subst 26204 26205 26171 26230 26234
mulS 69 1
law 26236
subst 26200 26201 26171 26235 26237
intro 26238
gen 26239
mp 26174 26198 26240
gen 26241
gen 26242
mp 87 26168 26243
intro 26244
* 409 5
= 26246 1
* 1 18
* 5 409
= 26249 1
+ 2649 64
+ 10559 3541
= 26252 1
+ 70 64
+ 163 3541
= 26255 24707
spec 66 1 1666
spec 65 5 26257
refl 26254
law 26259
subst 26256 64 59 26258 26260
= 26252 24841
spec 65 17 26257
refl 26251
law 26264
subst 26262 2649 70 26263 26265
subst 26253 26254 77 26261 26266
spec 10684 5 10686
subst 26250 26251 77 26267 26268
* 409 1
* 1 409
= 26270 26271
spec 66 18 1666
spec 26272 1 26273
subst 26247 26248 77 26269 26274
gen 26275
gen 26276
gen 26277
mp 81 26245 26278
intro 26279
* 17 25400
* 17 208
+ 69 26282
= 26281 26283
imp 72 26284
all 26285
* 5 3450
+ 59 26181
= 26287 26288
ind 72
* 17 2910
= 26291 1
+ 59 0
+ 69 0
= 26294 266
refl 26293
law 26296
subst 26295 0 26181 26193 26297
= 1 26294
add0 59
law 26300
subst 26299 26293 59 26301 26297
subst 21039 26293 26288 26298 26302
= 26291 70
refl 26287
law 26305
subst 26304 3450 1 18251 26306
subst 26292 59 26288 26303 26307
mp 26289 26290 26308
* 127 25414
= 26310 1
* 17 9
s 18
* 127 26313
= 26314 1
+ 68 17
* 127 18
+ 26317 127
= 26318 1
+ 71 17
+ 486 163
+ 26321 127
= 26322 1
+ 70 17
+ 69 26324
+ 163 127
+ 486 26326
= 26327 20966
* 127 6
= 1 26329
mulS 17 1
law 26331
refl 26282
law 26333
subst 26330 26282 26324 26332 26334
refl 26325
law 26336
subst 26328 26324 26282 26335 26337
+ 26321 1
+ 486 24707
= 26339 26340
+ 280 5
+ 26342 1
+ 280 8
= 26343 26344
all 26345
spec 23 69 1666
spec 26346 70 26347
spec 26341 17 26348
subst 26323 26325 26283 26338 26349
= 26318 13475
refl 26316
law 26352
subst 26351 68 71 1666 26353
subst 26319 26320 26283 26350 26354
mulS 17 8
law 26356
subst 26315 26316 26283 26355 26357
= 26310 317
addS 5 1
law 26360
refl 26281
law 26362
subst 26359 25400 9 26361 26363
subst 26311 26312 26283 26358 26364
intro 26365
gen 26366
mp 26286 26309 26367
gen 26368
gen 26369
mp 75 26280 26370
intro 26371
= 26170 19769
imp 65 26373
all 26374
= 5941 48
ind 65
= 26181 1
subst 21534 48 0 21532 21536
subst 26378 0 48 26379 26151
mp 26376 26377 26380
= 26213 1
= 26210 1
+ 64 5
= 1 12622
spec 62 1 1666
spec 61 5 26386
refl 19769
law 26388
subst 26385 19769 26384 26387 26389
= 26210 42
refl 26208
law 26392
subst 26391 59 64 1666 26393
subst 26383 26384 19769 26390 26394
subst 26382 26208 19769 26395 26216
intro 26396
gen 26397
mp 26375 26381 26398
gen 26399
mp 67 26372 26400
intro 26401
* 6 208
+ 26170 208
= 26403 26404
imp 61 26405
all 26406
+ 5941 0
= 25011 26408
ind 61
= 25015 1
+ 26181 0
= 1 26412
add0 5941
law 26414
refl 26408
law 26416
subst 26413 26408 5941 26415 26417
subst 4086 5941 26408 26418 26186
subst 26411 0 26408 26419 25019
mp 26409 26410 26420
* 183 6
= 26422 1
+ 743 183
= 26424 1
+ 60 6
+ 69 5
+ 26427 183
= 26428 1
+ 60 5
s 26430
+ 26427 17
s 26432
= 26433 1
+ 26208 1
s 26435
+ 26210 5
s 26437
= 26438 1
+ 26208 208
+ 26210 6
= 26441 25402
refl 26440
law 26443
subst 26442 26208 26170 26219 26444
= 1 26441
addS 26208 1
law 26447
subst 26446 26440 26436 26448 26444
subst 26439 26440 26404 26445 26449
= 26433 208
+ 26427 1
+ 266 5
= 26452 26453
+ 928 1
+ 20966 5
= 26455 26456
all 26457
spec 29 59 1666
spec 26458 1 26459
spec 26454 5 26460
refl 26431
law 26462
subst 26451 26430 26435 26461 26463
subst 26434 26436 26404 26450 26464
addS 60 5
law 26466
subst 26429 26431 26404 26465 26467
= 26424 25406
subst 26469 58 60 1666 25136
subst 26425 26426 26404 26468 26470
mulS 6 1
law 26472
subst 26423 25134 26404 26471 26473
intro 26474
gen 26475
mp 26407 26421 26476
gen 26477
mp 63 26402 26478
intro 26479
* 51 208
= 26481 208
imp 56 26482
all 26483
= 7309 0
ind 56
mp 26485 26486 7311
* 51 6
= 26488 1
+ 55 51
+ 709 51
= 26491 1
+ 55 0
s 26493
+ 709 0
s 26495
= 26496 1
subst 20946 55 1 1666 20948
= 26496 208
add0 55
law 26500
refl 26494
law 26502
subst 26499 26493 55 26501 26503
subst 26497 20937 208 26498 26504
addS 55 0
law 26506
subst 26492 26494 208 26505 26507
mulS 51 1
law 26509
subst 26489 26490 208 26508 26510
intro 26511
gen 26512
mp 26484 26487 26513
mp 57 26480 26514
intro 26515
= 10675 1
+ 5941 1
+ 26181 5
= 26519 1
= 26519 13
refl 26518
law 26522
subst 26521 5941 0 26151 26523
subst 26520 2 1 26135 26524
mulS 1 0
law 26526
subst 26517 26518 1 26525 26527
gen 26528
mp 54 26516 26529
intro 26530
* 0 208
= 26532 0
imp 49 26533
all 26534
= 7519 0
ind 49
mp 26536 26537 7521
* 0 6
= 26539 1
+ 48 0
+ 21533 0
= 26542 1
add0 48
law 26544
subst 26543 48 0 1666 26545
mulS 0 1
law 26547
subst 26540 26541 0 26546 26548
intro 26549
gen 26550
mp 26535 26538 26551
mp 50 26531 26552
intro 26553
= 128 25
imp 26555 11000
= 143 8
= 142 5
imp 26557 26558
all 26559
spec 40 17 1666
spec 26560 5 26561
spec 26556 1 26562
= 443 1
spec 14 5 18244
subst 26564 13 8 26565 1666
subst 23795 42 8 26566 23153
mp 36 26563 26567
intro 26568
gen 26569
gen 26570
gen 26571
mp 47 26554 26572
intro 26573
+ 17 208
= 26575 25400
imp 26576 37
imp 38 26577
all 26578
= 2910 3450
imp 26580 119
ind 38
subst 26115 3450 1 18251 1666
subst 10231 2910 1 26583 23923
intro 26584
mp 26581 26582 26585
= 25446 9
inj 25 8
law 26588
= 10441 1
subst 26590 25400 9 26361 1666
= 1 10441
addS 17 1
law 26593
refl 26575
law 26595
subst 26592 26575 25446 26594 26596
subst 25448 26575 9 26591 26597
mp 26587 26589 26598
mp 36 1666 26599
intro 26600
intro 26601
gen 26602
mp 26579 26586 26603
gen 26604
gen 26605
mp 41 26574 26606
intro 26607
+ 127 18
= 26609 1
+ 409 5
= 26611 1
+ 15699 1
= 426 16401
spec 1917 17 1918
spec 26614 1 26615
= 26611 13
refl 19
law 26618
subst 26617 18 15699 23561 26619
subst 26612 26613 31 26616 26620
= 1 26611
+ 409 1
= 26623 16400
spec 10636 5 10637
spec 26624 1 26625
subst 26622 19 20 26626 26619
subst 26610 19 31 26621 26627
gen 26628
gen 26629
gen 26630
mp 35 26608 26631
intro 26632
+ 17 13
+ 150 17
= 1 26635
spec 10636 1 10637
spec 1916 5 26637
refl 26
law 26639
subst 26636 26 26634 26638 26640
= 26609 128
refl 20
law 26643
subst 26642 8 13 15935 26644
subst 26610 26634 26 26641 26645
subst 26612 20 26 26646 26626
gen 26647
gen 26648
gen 26649
mp 30 26633 26650
intro 26651
+ 18 208
+ 17 25400
= 26653 26654
imp 21 26655
all 26656
+ 8 0
+ 5 3450
= 26658 26659
ind 21
+ 18 0
= 26662 1
= 18 25
= 1 2910
refl 3450
law 26666
subst 26665 3450 1 18251 26667
subst 26664 1 3450 26668 23925
add0 8
law 26670
subst 26663 8 26659 26669 26671
mp 26660 26661 26672
+ 409 6
= 26674 1
s 19
s 26611
= 26677 1
s 20
s 26609
= 26680 1
+ 17 9
+ 127 26313
= 26683 128
= 1 25414
subst 26685 25400 9 26361 25423
refl 26682
law 26687
subst 26684 9 25400 26686 26688
= 1 26683
addS 17 8
law 26691
subst 26690 26682 26679 26692 26688
subst 26681 26682 26654 26689 26693
= 26677 208
refl 26676
law 26696
subst 26695 19 20 1666 26697
subst 26678 26679 26654 26694 26698
addS 18 1
law 26700
subst 26675 26676 26654 26699 26701
intro 26702
gen 26703
mp 26657 26673 26704
gen 26705
gen 26706
mp 24 26652 26707
intro 26708
= 25400 18215
imp 14 26710
all 26711
= 3450 2
ind 14
= 1 24398
refl 2
law 26716
subst 26715 2 1 26135 26717
subst 26113 1 2 26718 18251
mp 26713 26714 26719
= 26313 1
s 13
= 1 18218
spec 11 1 1666
spec 10 5 26724
subst 26723 18215 26722 26725 18263
= 26313 208
refl 9
law 26728
subst 26727 8 13 1666 26729
subst 26721 26722 18215 26726 26730
subst 25415 9 18215 26731 26361
intro 26732
gen 26733
mp 26712 26720 26734
gen 26735
mp 16 26709 26736
intro 26737
+ 6 208
s 25400
= 26739 26740
imp 10 26741
all 26742
+ 208 0
= 26744 18248
ind 10
+ 6 0
= 26747 1
subst 25353 1 3450 26668 25376
add0 208
law 26750
subst 26748 208 18248 26749 26751
mp 26745 26746 26752
+ 183 6
= 26754 1
s 7
s 18221
= 26757 1
s 9
s 26313
= 26760 208
refl 26759
law 26762
subst 26761 9 25400 26686 26763
= 26757 208
refl 26756
law 26766
subst 26765 7 9 1666 26767
subst 26758 26759 26740 26764 26768
addS 6 1
law 26770
subst 26755 26756 26740 26769 26771
intro 26772
gen 26773
mp 26743 26753 26774
gen 26775
mp 12 26738 26776
intro 26777
+ 0 208
= 26779 208
imp 3 26780
all 26781
= 6049 0
ind 3
mp 26783 26784 6051
+ 0 6
= 26786 1
s 2
s 24398
= 26789 208
refl 26788
law 26791
subst 26790 2 1 1666 26792
addS 0 1
law 26794
subst 26787 26788 208 26793 26795
intro 26796
gen 26797
mp 26782 26785 26798
mp 4 26778 26799"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))) → False)) → False) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))) → False) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))))) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))))) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))))) → False) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2))))) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3)))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3))))))))))))))))) :=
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
