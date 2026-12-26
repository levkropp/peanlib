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
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n7
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n5
v n3
+ 28 28
s 29
= 27 30
* 5 3
= 32 27
imp 33 7
all 34
imp 35 7
imp 36 7
v n4
v n2
+ 39 39
s 40
= 38 41
+ 1 3
* 1 11
s 44
= 43 45
imp 46 7
all 47
imp 48 7
* 3 45
+ 50 0
= 39 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 49 56
imp 57 7
s 38
+ 59 3
s 5
* 61 11
s 62
= 60 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 38
= 39 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
s 28
+ 77 3
v n9
= 78 79
imp 80 7
all 81
imp 82 7
s 39
+ 84 3
* 77 38
s 86
= 85 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 39
= 27 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
s 11
+ 101 3
s 77
* 103 38
s 104
= 102 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 11
= 27 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
v n11
= 119 0
= 3 0
imp 120 121
v n12
= 43 123
imp 124 7
all 125
imp 126 7
v n13
= 102 128
imp 129 7
all 130
imp 131 7
* 123 11
+ 133 3
* 59 119
= 134 135
imp 136 7
imp 132 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 127 142
imp 143 7
imp 122 144
imp 145 7
+ 39 3
= 11 147
imp 148 7
imp 146 149
imp 150 7
imp 151 7
all 152
imp 153 7
imp 118 154
imp 100 155
imp 83 156
all 157
all 158
all 159
imp 160 7
imp 76 161
imp 162 7
imp 163 7
imp 58 164
imp 165 7
imp 166 7
all 167
imp 168 7
imp 169 7
all 170
imp 171 7
v n8
= 85 173
imp 174 7
all 175
imp 176 7
* 84 28
s 178
= 102 179
imp 180 7
all 181
imp 182 7
* 3 179
+ 184 11
= 38 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 183 190
imp 191 7
v n10
= 193 0
* 79 84
= 3 195
imp 194 196
= 43 119
imp 198 7
all 199
imp 200 7
= 102 119
imp 202 7
all 203
imp 204 7
* 119 3
+ 206 11
* 193 77
= 207 208
imp 209 7
all 210
imp 211 7
imp 212 7
imp 205 213
imp 214 7
imp 201 215
imp 216 7
imp 197 217
imp 218 7
s 79
+ 220 3
= 221 11
imp 222 7
all 223
imp 224 7
imp 225 7
imp 219 226
imp 227 7
imp 228 7
all 229
imp 230 7
s 101
+ 232 3
s 84
* 234 28
s 235
= 233 236
imp 237 7
all 238
imp 239 7
* 3 236
+ 241 101
= 38 242
imp 243 7
all 244
imp 245 7
imp 246 7
imp 240 247
imp 248 7
imp 231 249
imp 231 7
= 102 236
imp 252 7
all 253
imp 254 7
+ 241 11
= 38 256
imp 257 7
all 258
imp 259 7
imp 260 7
imp 255 261
imp 262 7
imp 251 263
imp 264 7
imp 250 265
imp 266 7
imp 192 267
imp 177 268
all 269
all 270
= 78 63
imp 272 7
all 273
imp 274 7
+ 68 28
= 39 276
imp 277 7
all 278
imp 279 7
imp 280 7
imp 275 281
imp 282 7
imp 283 7
imp 271 284
imp 285 7
imp 286 7
imp 58 287
imp 288 7
imp 289 7
all 290
imp 291 7
imp 292 7
all 293
imp 294 7
* 2 11
+ 28 296
* 2 3
+ 39 298
= 297 299
imp 300 7
all 301
imp 302 7
imp 303 7
all 304
imp 305 7
imp 295 306
imp 172 307
imp 42 308
imp 37 309
imp 31 310
imp 26 311
all 312
all 313
all 314
all 315
all 316
all 317"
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
* 183 720
s 747
= 7 748
imp 749 89
all 750
imp 751 89
v n9
* 1 748
+ 754 5
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
imp 762 558
imp 541 763
all 764
all 765
= 184 127
imp 767 89
all 768
imp 769 89
= 394 673
imp 771 89
all 772
imp 773 89
imp 774 89
imp 671 775
imp 776 89
imp 777 558
imp 770 778
imp 766 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
= 542 0
* 394 183
= 1 789
imp 788 790
= 246 549
imp 792 89
all 793
imp 794 89
= 7 549
imp 796 89
all 797
imp 798 89
* 549 1
+ 800 5
* 542 313
= 801 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 795 809
imp 810 89
imp 791 811
imp 812 89
= 8 394
imp 814 89
all 815
imp 816 89
= 1 6
imp 817 818
+ 593 1
= 820 5
imp 821 89
all 822
imp 823 89
+ 1 6
= 825 542
imp 824 826
imp 827 89
imp 819 828
imp 829 89
imp 830 89
imp 813 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 409 839
all 840
= 720 0
* 549 183
= 1 843
imp 842 844
= 246 753
imp 846 89
all 847
imp 848 89
= 7 753
imp 850 89
all 851
imp 852 89
* 753 1
+ 854 5
* 720 313
= 855 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 853 861
imp 862 89
imp 849 863
imp 864 89
imp 845 865
imp 866 89
= 8 549
imp 868 89
all 869
imp 870 89
imp 871 818
s 549
+ 873 1
= 874 5
imp 875 89
all 876
imp 877 89
= 825 720
imp 878 879
imp 880 89
imp 872 881
imp 882 89
imp 883 89
imp 867 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 355 889
imp 541 890
all 891
all 892
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 841 899
all 900
all 901
all 902
all 903
+ 69 1
= 905 127
imp 906 89
imp 453 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 259 915
all 916
all 917
= 17 0
= 1 127
imp 919 920
+ 268 5
= 922 142
imp 923 89
all 924
imp 925 89
imp 926 89
imp 453 927
imp 928 89
imp 523 929
imp 930 89
imp 921 931
imp 932 89
imp 909 933
all 934
all 935
all 936
all 937
= 5 0
= 1 17
imp 939 940
+ 70 5
= 942 127
imp 943 89
all 944
imp 945 89
imp 946 89
imp 409 947
imp 948 89
imp 255 949
imp 950 89
imp 941 951
imp 952 89
imp 953 89
all 954
imp 955 89
all 956
all 957
s 51
+ 959 1
= 960 5
imp 961 89
all 962
imp 963 89
= 1 51
imp 965 89
= 1 5
imp 966 967
imp 298 968
all 969
imp 970 89
imp 964 971
imp 972 89
imp 973 259
all 974
= 70 5
imp 976 89
all 977
imp 978 89
imp 207 123
imp 979 980
all 981
all 982
imp 231 89
all 984
imp 985 89
imp 986 206
all 987
imp 298 298
imp 102 989
all 990
imp 991 89
imp 92 992
imp 993 89
imp 994 89
imp 102 995
imp 996 89
all 997
imp 446 298
imp 527 999
all 1000
imp 1001 89
imp 298 1002
imp 1003 89
imp 1004 89
imp 446 1005
imp 1006 89
imp 527 298
imp 446 1008
all 1009
imp 1010 89
imp 446 1011
imp 1012 89
imp 1013 89
imp 298 1014
imp 1015 89
imp 1007 1016
all 1017
all 1018
all 1019
= 268 18
imp 1021 89
all 1022
imp 1023 89
= 268 5
imp 1025 89
all 1026
imp 1027 89
imp 1024 1028
imp 272 1029
all 1030
all 1031
all 1032
imp 1024 272
imp 1028 1034
all 1035
all 1036
all 1037
+ 17 163
+ 0 268
= 1039 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 979
all 1048
all 1049
* 394 5
+ 142 1051
* 394 1
+ 127 1053
= 1052 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
+ 127 1051
+ 17 1053
= 1062 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 1052 1063
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1070 1077
imp 1061 1078
all 1079
all 1080
all 1081
all 1082
* 142 5
+ 127 1084
* 142 1
+ 17 1086
= 1085 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
+ 17 1084
+ 127 1086
= 1095 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1094 1103
all 1104
all 1105
all 1106
= 1086 127
imp 1108 89
all 1109
imp 1110 89
imp 1094 1070
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
imp 979 1047
all 1118
all 1119
imp 398 298
imp 527 1121
all 1122
imp 1123 89
imp 527 1124
imp 1125 89
imp 1126 89
imp 446 1127
imp 1128 89
imp 446 1121
all 1130
imp 1131 89
imp 527 1132
imp 1133 89
imp 1134 89
imp 298 1135
imp 1136 89
imp 1129 1137
imp 1061 1138
all 1139
all 1140
all 1141
all 1142
imp 919 939
= 7 142
imp 1145 89
all 1146
imp 1147 89
+ 378 1
= 1149 142
imp 1150 89
imp 1148 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 523 1156
imp 1157 89
imp 1144 1158
imp 1159 89
imp 909 1160
all 1161
all 1162
all 1163
all 1164
imp 939 206
imp 255 912
imp 1167 89
imp 1166 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
all 1173
all 1174
= 695 394
imp 1176 89
all 1177
imp 1178 89
* 142 127
+ 1180 17
= 1181 394
imp 1182 89
imp 1179 1183
imp 1184 89
= 7 394
imp 1186 89
all 1187
imp 1188 89
+ 1084 1
= 1190 394
imp 1191 89
imp 1189 1192
imp 1193 89
= 127 5
= 17 1
imp 1196 89
imp 1195 1197
imp 1198 89
imp 1194 1199
imp 1185 1200
all 1201
all 1202
all 1203
all 1204
all 1205
all 1206
imp 933 909
imp 1160 1208
imp 523 1209
all 1210
all 1211
all 1212
all 1213
imp 933 906
imp 1160 1215
all 1216
all 1217
all 1218
all 1219
+ 142 268
= 1039 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 953 1228
all 1229
all 1230
all 1231
= 127 0
= 5 17
imp 1233 1234
= 184 142
imp 1236 89
all 1237
imp 1238 89
+ 1086 17
= 1240 127
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
imp 389 1247
imp 1248 89
imp 1235 1249
imp 1250 89
imp 398 1008
all 1252
imp 1253 89
imp 446 1254
imp 1255 89
imp 1256 89
imp 527 1257
imp 1258 89
imp 1137 1259
imp 1251 1260
all 1261
all 1262
all 1263
all 1264
imp 1007 89
all 1266
imp 1267 89
imp 405 1268
all 1269
all 1270
all 1271
all 1268
all 1273
imp 979 1028
imp 272 1275
all 1276
all 1277
all 1278
* 378 1
= 1280 163
imp 1281 89
all 1282
imp 1283 89
imp 979 1284
all 1285
all 1286
all 1287
imp 919 89
imp 1284 979
imp 1289 1290
all 1291
all 1292
all 1293
= 268 394
imp 1295 89
all 1296
imp 1297 89
= 268 142
imp 1299 89
all 1300
imp 1301 89
= 59 542
imp 1303 89
all 1304
imp 1305 89
imp 398 527
imp 1306 1307
all 1308
imp 1309 89
imp 1302 1310
imp 1311 89
imp 1312 89
imp 1298 1313
imp 1314 89
* 17 394
= 59 1316
imp 1317 89
all 1318
imp 1319 89
* 17 142
= 59 1321
imp 1322 89
all 1323
imp 1324 89
* 17 127
= 59 1326
imp 1327 89
all 1328
imp 1329 89
imp 1325 1330
imp 1320 1331
imp 1315 1332
all 1333
all 1334
all 1335
all 1336
all 1337
imp 119 979
all 1339
all 1340
imp 298 965
imp 446 1342
all 1343
= 55 17
imp 1345 89
all 1346
imp 1347 89
= 59 51
imp 1349 89
all 1350
imp 1351 89
imp 298 1352
imp 446 1353
all 1354
imp 1355 89
imp 97 1356
imp 1357 89
imp 1358 89
imp 1348 1359
imp 1360 89
imp 1344 1361
all 1362
all 1363
imp 446 965
imp 298 1365
all 1366
= 59 378
imp 1368 89
all 1369
imp 1370 89
imp 1371 446
imp 446 1371
imp 1373 89
imp 1372 1374
imp 1375 89
imp 1367 1376
all 1377
all 1378
all 1379
imp 527 965
imp 298 1381
all 1382
imp 1371 298
imp 298 1371
imp 1385 89
imp 1384 1386
imp 1387 89
imp 1383 1388
all 1389
all 1390
all 1391
= 960 394
imp 1393 89
all 1394
imp 1395 89
= 1 394
imp 966 1397
imp 1306 1398
all 1399
imp 1400 89
imp 1396 1401
imp 1402 89
+ 17 17
s 1404
= 142 1405
= 1053 142
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
= 142 0
* 127 6
= 1 1413
imp 1412 1414
= 246 394
imp 1416 89
all 1417
imp 1418 89
+ 1053 5
* 142 183
= 1420 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1189 1426
imp 1427 89
imp 1419 1428
imp 1429 89
imp 1415 1430
imp 1431 89
imp 1432 207
imp 770 1433
imp 1411 1434
imp 1406 1435
imp 1403 1436
all 1437
all 1438
all 1439
all 1440
all 1441
= 960 142
imp 1443 89
all 1444
imp 1445 89
= 1 142
imp 966 1447
imp 398 1448
all 1449
imp 1450 89
imp 1446 1451
imp 1452 89
+ 5 5
s 1454
= 127 1455
imp 1111 89
= 394 0
= 1 1421
imp 1458 1459
= 246 542
imp 1461 89
all 1462
imp 1463 89
= 7 542
imp 1465 89
all 1466
imp 1467 89
* 542 1
+ 1469 5
* 394 313
= 1470 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1468 1476
imp 1477 89
imp 1464 1478
imp 1479 89
imp 1460 1480
imp 1481 89
imp 393 818
= 592 5
imp 1484 89
all 1485
imp 1486 89
= 825 394
imp 1487 1488
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1492 89
imp 1482 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 409 1501
imp 1457 1502
imp 1456 1503
imp 1453 1504
all 1505
all 1506
all 1507
all 1508
imp 1498 453
imp 770 1510
imp 1411 1511
imp 1406 1512
imp 1403 1513
all 1514
all 1515
all 1516
all 1517
all 1518
+ 17 142
+ 1520 1051
+ 17 127
+ 1522 1053
= 1521 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 1061
all 1531
all 1532
all 1533
all 1534
imp 1061 1530
all 1536
all 1537
all 1538
all 1539
+ 127 17
+ 1541 1086
= 1085 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 1028
imp 1028 1549
imp 1551 89
imp 1550 1552
imp 1553 89
all 1554
all 1555
all 1556
+ 1522 1
= 1558 5
imp 1559 89
all 1560
imp 1561 89
imp 201 1562
imp 1094 1563
all 1564
all 1565
all 1566
+ 5 127
= 184 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 123
imp 1094 1573
all 1574
all 1575
all 1576
imp 453 119
imp 770 1578
imp 1094 1579
all 1580
all 1581
all 1582
= 1086 5
imp 1584 89
all 1585
imp 1586 89
imp 1061 1587
imp 1587 1061
imp 1589 89
imp 1588 1590
imp 1591 89
imp 120 1592
all 1593
all 1594
all 1595
all 1596
* 127 394
* 542 5
+ 1598 1599
* 127 142
+ 1601 1469
= 1600 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
= 1469 163
imp 1610 89
all 1611
imp 1612 89
imp 1613 979
all 1614
+ 394 69
+ 142 70
= 1616 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1615 1624
imp 1609 1625
all 1626
all 1627
all 1628
all 1629
all 1630
imp 398 1342
all 1632
+ 1321 1051
+ 1326 1053
= 1634 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 1061
imp 1633 1643
all 1644
all 1645
all 1646
all 1647
+ 17 268
= 1039 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
all 1656
all 1657
* 0 5
+ 127 1659
+ 17 48
= 1660 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 119
imp 119 1668
imp 1670 89
imp 1669 1671
imp 1672 89
all 1673
all 1674
= 5 127
imp 1412 1676
+ 1053 17
= 1678 142
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 541 1683
imp 1684 89
imp 1419 1685
imp 1686 89
imp 1677 1687
imp 1688 89
imp 1412 940
= 1420 127
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1189 1695
imp 1696 89
imp 1419 1697
imp 1698 89
imp 1690 1699
imp 1700 89
+ 394 1599
+ 142 1469
= 1702 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 119
imp 119 1710
imp 1712 89
imp 1711 1713
imp 1714 89
imp 1701 1715
imp 1689 1716
all 1717
all 1718
all 1719
all 1720
all 1721
+ 148 1051
+ 1541 1053
= 1723 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1061 1731
all 1732
all 1733
all 1734
all 1735
+ 127 1599
+ 17 1469
= 1737 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
+ 394 127
+ 1746 1599
+ 148 1469
= 1747 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1745 1755
imp 1710 1756
all 1757
all 1758
all 1759
all 1760
all 1761
+ 17 69
+ 0 70
= 1763 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
all 1771
= 960 542
imp 1773 89
all 1774
imp 1775 89
= 59 549
imp 1777 89
all 1778
imp 1779 89
= 1 542
imp 966 1781
imp 1780 1782
all 1783
imp 1784 89
imp 1776 1785
imp 1786 89
+ 127 127
s 1788
= 394 1789
= 1469 394
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
= 695 142
imp 1796 89
all 1797
imp 1798 89
= 1 1471
imp 788 1800
* 542 591
= 801 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 799 1807
imp 1808 89
imp 795 1809
imp 1810 89
imp 1801 1811
imp 1812 89
imp 1813 831
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 836 37
imp 1818 1819
imp 1239 1820
imp 1799 1821
imp 1795 1822
imp 1790 1823
imp 1787 1824
all 1825
all 1826
all 1827
all 1828
all 1829
all 1830
= 960 127
imp 1832 89
all 1833
imp 1834 89
imp 966 920
imp 527 1836
all 1837
imp 1838 89
imp 1835 1839
imp 1840 89
+ 1 1
s 1842
= 17 1843
imp 272 89
= 549 0
* 542 183
= 1 1847
imp 1846 1848
= 246 720
imp 1850 89
all 1851
imp 1852 89
= 7 720
imp 1854 89
all 1855
imp 1856 89
* 720 1
+ 1858 5
* 549 313
= 1859 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1857 1865
imp 1866 89
imp 1853 1867
imp 1868 89
imp 1849 1869
imp 1870 89
= 8 542
imp 1872 89
all 1873
imp 1874 89
imp 1875 818
s 542
+ 1877 1
= 1878 5
imp 1879 89
all 1880
imp 1881 89
= 825 549
imp 1882 1883
imp 1884 89
imp 1876 1885
imp 1886 89
imp 1887 89
imp 1871 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 355 1893
imp 541 1894
all 1895
all 1896
imp 355 1189
imp 541 1898
all 1899
all 1900
= 695 542
imp 1902 89
all 1903
imp 1904 89
imp 777 37
imp 654 1906
imp 713 1907
imp 1905 1908
all 1909
all 1910
all 1911
imp 1912 89
imp 1901 1913
imp 1914 89
imp 1915 89
imp 1897 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1845 1924
imp 1844 1925
imp 1841 1926
all 1927
all 1928
all 1929
= 7 414
imp 1931 89
all 1932
imp 1933 89
* 1 414
+ 1935 5
= 542 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
imp 1943 210
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 409 1951
all 1952
* 313 549
s 1954
= 7 1955
imp 1956 89
all 1957
imp 1958 89
* 1 1955
+ 1960 5
= 720 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1959 1966
imp 1967 89
imp 1968 210
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 355 1973
imp 541 1974
all 1975
all 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1953 1983
all 1984
all 1985
all 1986
all 1983
all 1988
all 1989
imp 818 89
all 1991
imp 1992 89
imp 409 1993
all 1994
imp 355 818
imp 541 1996
all 1997
all 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 1995 2005
all 2006
all 2005
* 51 5
s 2009
= 246 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 0
= 17 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
= 7 0
imp 2024 89
all 2025
imp 2026 89
* 313 542
s 2028
= 7 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 5
= 549 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
s 18
+ 2043 1
s 313
* 2045 142
s 2046
= 2044 2047
imp 2048 89
all 2049
imp 2050 89
* 1 2047
+ 2052 18
= 394 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2051 2058
imp 2059 89
imp 2060 89
imp 2042 2061
imp 2062 89
imp 2063 89
imp 499 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2027 2072
all 2073
imp 2074 89
imp 2023 2075
imp 2076 89
imp 2077 89
imp 2023 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
all 2086
all 2087
* 593 5
s 2089
= 592 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 142
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
* 313 753
s 2104
= 7 2105
imp 2106 89
all 2107
imp 2108 89
v n10
* 1 2105
+ 2111 5
= 2110 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2109 2117
imp 2118 89
imp 2119 2061
imp 2120 89
imp 2121 89
imp 499 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1468 2130
all 2131
imp 2132 89
imp 2103 2133
imp 2134 89
imp 2135 89
imp 2023 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
+ 142 127
s 2145
+ 2146 1
s 593
* 2148 5
s 2149
= 2147 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 2145
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
= 7 1877
imp 2164 89
all 2165
imp 2166 89
imp 2167 2130
all 2168
imp 2169 89
imp 2163 2170
imp 2171 89
imp 2172 89
imp 2023 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 654 2181
imp 2144 2182
all 2183
all 2184
all 2185
all 2186
all 2187
* 313 720
s 2189
= 7 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 5
= 753 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
imp 2203 2061
imp 2204 89
imp 2205 89
imp 499 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 1189 2214
all 2215
imp 2216 89
imp 709 2217
imp 2218 89
imp 2219 89
imp 2023 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
all 2231
all 2232
all 2233
imp 1731 1061
all 2235
all 2236
all 2237
all 2238
= 695 2010
imp 2240 89
all 2241
imp 2242 89
+ 2015 127
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 1968 2061
imp 2252 89
imp 2253 89
imp 499 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2027 2262
all 2263
imp 2264 89
imp 2251 2265
imp 2266 89
imp 2267 89
imp 2023 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 206
all 2277
all 2278
all 2279
s 591
* 2281 5
s 2282
= 695 2283
imp 2284 89
all 2285
imp 2286 89
* 1 2283
+ 2288 127
= 17 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
= 7 593
imp 2297 89
all 2298
imp 2299 89
imp 2300 2214
all 2301
imp 2302 89
imp 2296 2303
imp 2304 89
imp 2305 89
imp 2023 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
* 1877 5
s 2315
= 592 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 142
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
* 313 2110
s 2330
= 7 2331
imp 2332 89
all 2333
imp 2334 89
v n11
* 1 2331
+ 2337 5
= 2336 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2335 2343
imp 2344 89
imp 2345 2061
imp 2346 89
imp 2347 89
imp 499 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 799 2356
all 2357
imp 2358 89
imp 2329 2359
imp 2360 89
imp 2361 89
imp 2023 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
* 591 394
s 2371
= 7 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 5
= 542 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
= 17 8
imp 2386 89
imp 2385 2387
imp 2388 89
imp 2389 89
imp 2370 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2314 2398
all 2399
all 2400
all 2401
all 2402
imp 1179 940
+ 394 1
= 2405 127
imp 2406 89
all 2407
imp 2408 89
= 1 183
imp 2409 2410
imp 2411 89
imp 2404 2412
imp 2413 89
* 6 542
s 2415
= 184 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 17
= 549 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2414 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 409 2438
all 2439
= 695 549
imp 2441 89
all 2442
imp 2443 89
imp 2444 940
+ 549 1
= 2446 127
imp 2447 89
all 2448
imp 2449 89
imp 2450 2410
imp 2451 89
imp 2445 2452
imp 2453 89
* 6 720
s 2455
= 184 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 17
= 753 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
imp 2469 89
imp 2454 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 355 2475
imp 541 2476
all 2477
all 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2440 2485
all 2486
all 2487
all 2488
all 2489
imp 201 89
imp 2491 219
all 2492
all 2493
imp 770 967
imp 132 818
imp 2496 89
imp 2495 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
all 2502
all 2503
imp 1799 1234
= 5 183
imp 147 2506
imp 2507 89
imp 2505 2508
imp 2509 89
imp 1799 940
imp 147 2410
imp 2512 89
imp 2511 2513
imp 2514 89
imp 2515 119
imp 2510 2516
all 2517
all 2518
all 2519
all 2520
imp 2444 1234
imp 2450 2506
imp 2523 89
imp 2522 2524
imp 2525 89
imp 654 762
imp 2526 2527
imp 1905 2528
all 2529
all 2530
all 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
all 2538
all 2539
all 2540
all 2541
= 592 549
imp 2543 89
all 2544
imp 2545 89
imp 2546 1676
= 2446 142
imp 2548 89
all 2549
imp 2550 89
= 5 313
imp 2551 2552
imp 2553 89
imp 2547 2554
imp 2555 89
imp 1905 940
+ 542 1
= 2558 127
imp 2559 89
all 2560
imp 2561 89
imp 2562 2410
imp 2563 89
imp 2557 2564
imp 2565 89
imp 2566 89
imp 762 2567
imp 2568 89
imp 2569 89
imp 2556 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 409 2581
all 2582
= 592 753
imp 2584 89
all 2585
imp 2586 89
imp 2587 1676
+ 753 1
= 2589 142
imp 2590 89
all 2591
imp 2592 89
imp 2593 2552
imp 2594 89
imp 2588 2595
imp 2596 89
* 183 2110
s 2598
= 7 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 5
= 2336 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
= 695 720
imp 2613 89
all 2614
imp 2615 89
imp 2616 940
+ 720 1
= 2618 127
imp 2619 89
all 2620
imp 2621 89
imp 2622 2410
imp 2623 89
imp 2617 2624
imp 2625 89
imp 2626 89
imp 2612 2627
imp 2628 89
imp 2629 89
imp 2597 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 355 2638
imp 541 2639
all 2640
all 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2583 2648
all 2649
all 2650
all 2651
all 2652
all 2653
imp 967 89
imp 136 209
imp 2656 89
imp 1578 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2655 2662
all 2663
all 2664
imp 940 89
imp 2499 2666
all 2667
all 2668
all 2669
= 695 5
imp 2671 89
all 2672
imp 2673 89
imp 2674 188
imp 188 2674
imp 2676 89
imp 2675 2677
imp 2678 89
imp 2510 2679
imp 665 2680
all 2681
all 2682
all 2683
all 2684
imp 1799 2506
= 17 127
imp 2687 939
= 592 127
imp 2689 89
all 2690
imp 2691 89
imp 2692 1234
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 2686 2697
imp 2698 89
imp 1799 2410
imp 2687 206
imp 2692 940
imp 2702 89
imp 2701 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 119
imp 2699 2709
all 2710
all 2711
all 2712
all 2713
= 6 208
imp 453 2715
= 6 0
imp 940 2717
= 6 1
imp 2674 2719
imp 2720 89
imp 2718 2721
imp 2722 89
imp 2723 89
imp 2716 2724
imp 2725 89
imp 2499 2726
all 2727
all 2728
all 2729
imp 1239 967
= 143 17
imp 2732 89
all 2733
imp 2734 89
imp 2735 818
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 37
imp 2515 2740
all 2741
all 2742
all 2743
all 2744
* 591 720
s 2746
= 695 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 127
= 753 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
= 592 542
imp 2761 89
all 2762
imp 2763 89
imp 2764 1676
= 2558 142
imp 2766 89
all 2767
imp 2768 89
imp 2769 2552
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2612 2414
imp 2773 2774
imp 2760 2775
imp 2546 2776
all 2777
all 2778
all 2779
all 2780
= 184 593
imp 2782 89
all 2783
imp 2784 89
imp 762 2300
imp 2785 2786
all 2787
all 2788
= 695 1877
imp 2790 89
all 2791
imp 2792 89
= 184 1877
imp 2794 89
all 2795
imp 2796 89
* 183 753
s 2798
= 7 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 5
= 2110 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 37
imp 2119 2813
imp 2797 2814
imp 2793 2815
all 2816
all 2817
all 2818
imp 2819 89
imp 2789 2820
imp 2821 89
imp 558 1189
imp 541 2823
all 2824
all 2825
imp 729 37
imp 1968 2827
imp 713 2828
imp 1905 2829
all 2830
all 2831
all 2832
imp 2833 89
imp 2826 2834
imp 2835 89
imp 2822 2836
imp 2781 2837
imp 294 2838
imp 405 2839
all 2840
all 2841
all 2842
all 2843
all 2844
all 2845
all 2846
imp 558 2300
imp 2785 2848
all 2849
all 2850
imp 2797 2828
imp 2793 2852
all 2853
all 2854
all 2855
imp 2856 89
imp 2851 2857
imp 2858 89
= 184 549
imp 2860 89
all 2861
imp 2862 89
imp 355 799
imp 2863 2864
all 2865
all 2866
= 184 720
imp 2868 89
all 2869
imp 2870 89
imp 2871 1907
imp 2616 2872
all 2873
all 2874
all 2875
imp 2876 89
imp 2867 2877
imp 2878 89
* 591 542
s 2880
= 695 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 127
= 549 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
= 695 2372
imp 2895 89
all 2896
imp 2897 89
+ 2377 127
= 542 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2898 2904
imp 2905 89
= 592 720
imp 2907 89
all 2908
imp 2909 89
imp 2910 1676
= 2618 142
imp 2912 89
all 2913
imp 2914 89
imp 2915 2552
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2612 2454
imp 2919 2920
imp 2906 2921
imp 2587 2922
all 2923
all 2924
all 2925
all 2926
imp 2927 89
imp 2894 2928
imp 2929 89
imp 2930 89
imp 2879 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2859 2939
imp 777 2940
imp 294 2941
imp 405 2942
all 2943
all 2944
all 2945
all 2946
all 2947
= 184 753
imp 2949 89
all 2950
imp 2951 89
= 7 411
imp 2953 89
all 2954
imp 2955 89
* 1 411
+ 2957 5
= 542 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 729
imp 2952 2966
all 2967
all 2968
s 753
* 2970 5
s 2971
= 592 2972
imp 2973 89
all 2974
imp 2975 89
* 1 2972
+ 2977 142
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2976 2983
imp 2984 89
= 7 2110
imp 2986 89
all 2987
imp 2988 89
imp 2989 2356
all 2990
imp 2991 89
imp 2985 2992
imp 2993 89
imp 2994 89
imp 2023 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
= 695 2972
imp 3004 89
all 3005
imp 3006 89
+ 2977 127
= 17 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 2989 2214
all 3016
imp 3017 89
imp 3015 3018
imp 3019 89
imp 3020 89
imp 2023 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 119
imp 3003 3030
imp 2969 3031
all 3032
all 3033
all 3034
all 3035
all 3036
all 3037
all 3038
= 143 753
imp 3040 89
all 3041
imp 3042 89
* 591 549
s 3044
= 695 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 127
= 720 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
v n12
= 695 3059
imp 3060 89
all 3061
imp 3062 89
imp 2203 2612
imp 2526 3064
imp 3063 3065
all 3066
all 3067
all 3068
s 2336
s 3070
* 3071 5
s 3072
= 592 3073
imp 3074 89
all 3075
imp 3076 89
* 1 3073
+ 3078 142
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3077 3084
imp 3085 89
s 3059
= 7 3087
imp 3088 89
all 3089
imp 3090 89
* 313 3059
s 3092
= 7 3093
imp 3094 89
all 3095
imp 3096 89
v n13
* 1 3093
+ 3099 5
= 3098 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3097 3105
imp 3106 89
imp 3107 2061
imp 3108 89
imp 3109 89
imp 499 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3091 3118
all 3119
imp 3120 89
imp 3086 3121
imp 3122 89
imp 3123 89
imp 2023 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
* 3070 5
s 3133
= 695 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 127
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
= 7 3059
imp 3148 89
all 3149
imp 3150 89
imp 3151 2356
all 3152
imp 3153 89
imp 3147 3154
imp 3155 89
imp 3156 89
imp 2023 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 5 25
imp 3165 3166
imp 3132 3167
imp 3069 3168
imp 3058 3169
imp 3043 3170
all 3171
all 3172
all 3173
all 3174
all 3175
all 3176
all 3177
all 3178
all 3179
v n14
* 183 3181
s 3182
= 7 3183
imp 3184 89
all 3185
imp 3186 89
v n15
* 1 3183
+ 3189 5
= 3188 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3187 3195
imp 3196 89
imp 2203 3197
imp 2510 3198
imp 1179 3199
all 3200
all 3201
all 3202
* 183 2336
s 3204
= 7 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 5
= 3059 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 2414
imp 2773 3219
imp 3058 3220
imp 2764 3221
all 3222
all 3223
all 3224
all 3225
imp 2965 1148
imp 1239 3227
all 3228
all 3229
imp 558 37
imp 2042 3231
imp 541 3232
imp 1179 3233
all 3234
all 3235
all 3236
imp 3237 89
imp 3230 3238
imp 3239 89
= 695 593
imp 3241 89
all 3242
imp 3243 89
= 184 2331
imp 3245 89
all 3246
imp 3247 89
+ 2337 17
= 2336 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 3107 3197
imp 3256 3257
imp 3244 3258
all 3259
all 3260
all 3261
= 184 2029
imp 3263 89
all 3264
imp 3265 89
+ 2034 17
= 549 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
imp 3107 762
imp 3274 3275
imp 1179 3276
all 3277
all 3278
all 3279
imp 3262 3280
imp 3240 3281
imp 3226 3282
imp 3203 3283
all 3284
all 3285
all 3286
all 3287
all 3288
all 3289
all 3290
all 3291
all 3292
all 3293
all 3294
all 3295
= 184 2336
imp 3297 89
all 3298
imp 3299 89
= 7 2336
imp 3301 89
all 3302
imp 3303 89
imp 2965 3304
imp 3300 3305
all 3306
all 3307
= 184 3059
imp 3309 89
all 3310
imp 3311 89
imp 3312 3232
imp 3063 3313
all 3314
all 3315
all 3316
imp 3317 89
imp 3308 3318
imp 3319 89
imp 3274 3064
imp 3063 3321
all 3322
all 3323
all 3324
= 592 3134
imp 3326 89
all 3327
imp 3328 89
+ 3139 142
= 17 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
imp 3151 3118
all 3338
imp 3339 89
imp 3337 3340
imp 3341 89
imp 3342 89
imp 2023 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3165 119
imp 3351 3352
imp 3325 3353
imp 3320 3354
all 3355
all 3356
all 3357
all 3358
all 3359
all 3360
all 3361
all 3362
all 3363
imp 762 453
imp 770 3365
all 3366
all 3367
imp 1239 2814
imp 1799 3369
all 3370
all 3371
all 3372
imp 3373 89
imp 3368 3374
imp 3375 89
imp 2119 210
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 558 3381
imp 770 3382
all 3383
all 3384
imp 777 818
imp 770 3386
all 3387
all 3388
= 184 2105
imp 3390 89
all 3391
imp 3392 89
+ 2111 17
= 2110 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
imp 1968 2965
imp 3401 3402
imp 1799 3403
all 3404
all 3405
all 3406
imp 3389 3407
imp 3385 3408
imp 3376 3409
all 3410
all 3411
all 3412
all 3413
all 3414
all 3415
all 3416
imp 919 206
+ 163 1
= 3419 142
imp 3420 89
imp 1148 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 523 3426
imp 3427 89
imp 3418 3428
imp 3429 89
imp 3430 119
imp 1160 3431
all 3432
all 3433
all 3434
all 3435
= 7 2047
imp 3437 89
all 3438
imp 3439 89
+ 2052 5
= 394 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3440 3446
imp 3447 89
= 2110 0
imp 3449 206
= 246 2336
imp 3451 89
all 3452
imp 3453 89
* 2336 5
+ 3455 1
* 591 2110
= 3456 3457
imp 3458 89
imp 3151 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3454 3464
imp 3465 89
imp 3450 3466
imp 3467 89
imp 3166 89
imp 3468 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3448 3474
imp 499 3475
imp 2616 3476
all 3477
all 3478
all 3479
imp 3480 89
imp 2103 3481
imp 3482 89
imp 3483 89
imp 2023 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
= 695 2090
imp 3493 89
all 3494
imp 3495 89
+ 2095 127
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3496 3502
imp 3503 89
imp 3504 3481
imp 3505 89
imp 3506 89
imp 2023 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 119
imp 3492 3516
all 3517
all 3518
all 3519
all 3520
all 3521
= 695 0
imp 3523 89
all 3524
imp 3525 89
imp 1846 206
* 720 5
+ 3528 1
= 3529 3044
imp 3530 89
imp 853 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 1853 3536
imp 3537 89
imp 3527 3538
imp 3539 89
imp 3540 3469
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3448 3545
imp 499 3546
imp 3526 3547
all 3548
all 3549
all 3550
imp 3551 89
imp 2023 3552
imp 3553 89
imp 3554 89
imp 2023 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
all 3563
all 3564
= 184 0
imp 3566 89
all 3567
imp 3568 89
imp 878 89
imp 867 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
s 6
+ 3576 1
s 183
* 3578 127
s 3579
= 3577 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 6
= 142 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
imp 3575 3593
imp 3575 89
= 7 3580
imp 3596 89
all 3597
imp 3598 89
+ 3585 5
= 142 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3599 3605
imp 3606 89
imp 3595 3607
imp 3608 89
imp 3594 3609
imp 3610 89
imp 355 3611
imp 3569 3612
all 3613
all 3614
imp 2251 89
imp 3615 3616
imp 3617 89
imp 3618 89
imp 2023 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 206
all 3628
all 3629
all 3630
all 3631
imp 1458 206
+ 1599 1
= 3634 2371
imp 3635 89
imp 799 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 1464 3641
imp 3642 89
imp 3633 3643
imp 3644 89
imp 3645 3469
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
= 695 2150
imp 3651 89
all 3652
imp 3653 89
+ 2155 127
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
s 720
= 695 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 3476
all 3668
all 3669
all 3670
imp 3671 89
imp 3662 3672
imp 3673 89
imp 3674 89
imp 2023 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3650 3683
imp 3492 3684
all 3685
all 3686
all 3687
all 3688
all 3689
= 753 0
imp 3691 206
= 246 2110
imp 3693 89
all 3694
imp 3695 89
* 2110 5
+ 3697 1
* 591 753
= 3698 3699
imp 3700 89
imp 3304 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3696 3706
imp 3707 89
imp 3692 3708
imp 3709 89
imp 3710 3469
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3448 3715
imp 499 3716
imp 2444 3717
all 3718
all 3719
all 3720
imp 3721 89
imp 709 3722
imp 3723 89
imp 3724 89
imp 2023 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
all 3736
all 3737
all 3738
imp 1882 89
imp 1871 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 3593
imp 3745 89
imp 3747 3607
imp 3748 89
imp 3746 3749
imp 3750 89
imp 355 3751
imp 3569 3752
all 3753
all 3754
imp 2023 89
imp 3755 3756
imp 3757 89
imp 3758 89
imp 2023 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
all 3767
all 3768
all 3769
* 720 183
= 1 3771
imp 3691 3772
* 2110 1
+ 3774 5
* 753 313
= 3775 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 2989 3781
imp 3782 89
imp 3696 3783
imp 3784 89
imp 3773 3785
imp 3786 89
+ 3663 1
= 3788 5
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3787 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 3593
imp 3798 89
imp 3800 3607
imp 3801 89
imp 3799 3802
imp 3803 89
imp 355 3804
imp 713 3805
all 3806
all 3807
imp 709 89
imp 3808 3809
imp 3810 89
imp 3811 89
imp 2023 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 1487 89
imp 1482 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 2797 3805
all 3828
all 3829
imp 2296 89
imp 3830 3831
imp 3832 89
imp 3833 89
imp 2023 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3827 3842
imp 3820 3843
all 3844
all 3845
all 3846
all 3847
all 3848
+ 2045 1
= 3850 2283
imp 3851 89
all 3852
imp 3853 89
+ 2288 313
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
imp 3830 3863
imp 3864 89
imp 3865 89
imp 2023 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3826 3874
imp 3820 3875
all 3876
all 3877
all 3878
all 3879
all 3880
imp 3820 89
all 3882
imp 3883 89
all 3884
all 3885
all 3886
all 3887
* 753 183
= 1 3889
imp 3449 3890
* 2336 1
+ 3892 5
* 2110 313
= 3893 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3304 3899
imp 3900 89
imp 3454 3901
imp 3902 89
imp 3891 3903
imp 3904 89
+ 2970 1
= 3906 5
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 3593
imp 3916 89
imp 3918 3607
imp 3919 89
imp 3917 3920
imp 3921 89
imp 355 3922
imp 2863 3923
all 3924
all 3925
imp 3504 89
imp 3926 3927
imp 3928 89
imp 3929 89
imp 2023 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 824 89
imp 1813 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 209
imp 3944 89
imp 3946 119
imp 3947 89
imp 3945 3948
imp 3949 89
imp 3950 89
imp 3938 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3842 3956
all 3957
all 3958
all 3959
all 3960
all 3961
imp 2103 89
imp 3926 3963
imp 3964 89
imp 3965 89
imp 2023 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3938 119
imp 3974 3975
all 3976
all 3977
all 3978
all 3979
all 3980
all 3981
= 184 873
imp 3983 89
all 3984
imp 3985 89
imp 3986 3923
all 3987
all 3988
imp 3662 89
imp 3989 3990
imp 3991 89
imp 3992 89
imp 2023 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 3944 818
imp 3946 967
imp 4003 89
imp 4002 4004
imp 4005 89
imp 4001 4006
imp 3974 4007
all 4008
all 4009
all 4010
all 4011
all 4012
all 4013
+ 161 1051
+ 378 1053
= 4015 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 1061 4023
all 4024
all 4025
all 4026
all 4027
imp 1061 1642
all 4029
all 4030
all 4031
all 4032
* 394 127
+ 4034 1599
+ 161 1469
= 4035 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 1745 4043
imp 1710 4044
all 4045
all 4046
all 4047
all 4048
all 4049
imp 919 1676
+ 268 17
= 4052 142
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 770 4057
imp 4058 89
imp 523 4059
imp 4060 89
imp 4051 4061
imp 4062 89
imp 933 119
imp 4063 4064
all 4065
all 4066
all 4067
all 4068
= 960 549
imp 4070 89
all 4071
imp 4072 89
= 59 720
imp 4074 89
all 4075
imp 4076 89
= 1 549
imp 966 4078
imp 4077 4079
all 4080
imp 4081 89
imp 4073 4082
imp 4083 89
+ 142 142
s 4085
= 542 4086
= 800 542
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
= 1 802
imp 1846 4093
* 549 591
= 1859 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 1857 4100
imp 4101 89
imp 1853 4102
imp 4103 89
imp 4094 4104
imp 4105 89
imp 1875 2410
+ 1 183
= 4108 549
imp 1882 4109
imp 4110 89
imp 4107 4111
imp 4112 89
imp 4113 89
imp 4106 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 788 206
* 549 5
+ 4121 1
= 4122 802
imp 4123 89
imp 1857 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 795 4129
imp 4130 89
imp 4120 4131
imp 4132 89
imp 4106 3740
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
* 959 5
+ 591 4139
+ 17 313
+ 4141 51
* 959 1
+ 4142 4143
= 4140 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4138 4151
imp 4138 89
+ 4141 4143
= 4140 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4153 4161
imp 4162 89
imp 4152 4163
imp 4164 89
imp 4133 4165
imp 4119 4166
imp 1790 4167
imp 4092 4168
imp 4087 4169
imp 4084 4170
all 4171
all 4172
all 4173
all 4174
all 4175
all 4176
all 4177
= 960 2110
imp 4179 89
all 4180
imp 4181 89
= 59 2336
imp 4183 89
all 4184
imp 4185 89
= 1 2110
imp 966 4187
imp 4186 4188
all 4189
imp 4190 89
imp 4182 4191
imp 4192 89
+ 549 549
s 4194
= 753 4195
= 3774 753
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
+ 542 542
s 4202
= 720 4203
= 184 2110
imp 4205 89
all 4206
imp 4207 89
= 3059 0
* 2336 183
= 1 4210
imp 4209 4211
= 246 3098
imp 4213 89
all 4214
imp 4215 89
= 7 3098
imp 4217 89
all 4218
imp 4219 89
* 3098 1
+ 4221 5
* 3059 313
= 4222 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4220 4228
imp 4229 89
imp 4216 4230
imp 4231 89
imp 4212 4232
imp 4233 89
= 8 2336
imp 4235 89
all 4236
imp 4237 89
imp 4238 818
+ 3070 1
= 4240 5
imp 4241 89
all 4242
imp 4243 89
= 825 3059
imp 4244 4245
imp 4246 89
imp 4239 4247
imp 4248 89
imp 4249 89
imp 4234 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 729 4255
imp 4208 4256
all 4257
all 4258
imp 2203 210
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 2965 4264
imp 4208 4265
all 4266
all 4267
imp 4208 1996
all 4269
all 4270
= 2405 3098
imp 4272 89
all 4273
imp 4274 89
* 873 5
s 4276
= 1878 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 542
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
= 695 2110
imp 4291 89
all 4292
imp 4293 89
v n20
= 4295 0
imp 4296 206
v n21
= 246 4298
imp 4299 89
all 4300
imp 4301 89
v n22
= 7 4303
imp 4304 89
all 4305
imp 4306 89
* 4298 5
+ 4308 1
* 591 4295
= 4309 4310
imp 4311 89
imp 4307 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4302 4317
imp 4318 89
imp 4297 4319
imp 4320 89
imp 4321 3469
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 3448 4326
imp 499 4327
imp 4294 4328
all 4329
all 4330
all 4331
imp 4332 89
imp 4290 4333
imp 4334 89
imp 4335 89
imp 2023 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
v n19
= 4345 0
v n18
* 4347 183
= 1 4348
imp 4346 4349
= 246 4295
imp 4351 89
all 4352
imp 4353 89
= 7 4295
imp 4355 89
all 4356
imp 4357 89
* 4295 1
+ 4359 5
* 4345 313
= 4360 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4358 4366
imp 4367 89
imp 4354 4368
imp 4369 89
imp 4350 4370
imp 4371 89
s 4347
+ 4373 1
= 4374 5
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4372 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 3593
imp 4384 89
imp 4386 3607
imp 4387 89
imp 4385 4388
imp 4389 89
imp 355 4390
imp 2952 4391
all 4392
all 4393
= 820 4277
imp 4395 89
all 4396
imp 4397 89
+ 4282 394
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4406 89
imp 4394 4407
imp 4408 89
imp 4409 89
imp 2023 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
= 592 4277
imp 4419 89
all 4420
imp 4421 89
+ 4282 142
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
* 313 2336
s 4431
= 7 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 5
= 3059 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
imp 4445 2061
imp 4446 89
imp 4447 89
imp 499 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 1857 4456
all 4457
imp 4458 89
imp 4430 4459
imp 4460 89
imp 4461 89
imp 2023 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
= 695 4277
imp 4471 89
all 4472
imp 4473 89
+ 4282 127
= 17 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
* 313 3098
s 4483
= 7 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 5
= 3181 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
imp 4497 2061
imp 4498 89
imp 4499 89
imp 499 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 1857 4508
all 4509
imp 4510 89
imp 4482 4511
imp 4512 89
imp 4513 89
imp 2023 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
+ 127 4139
+ 394 17
+ 4524 142
+ 4525 4143
= 4523 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4522 4533
imp 4470 4534
imp 4418 4535
imp 4344 4536
imp 4275 4537
all 4538
all 4539
all 4540
all 4541
all 4542
imp 4271 4543
imp 4268 4544
imp 4259 4545
imp 4204 4546
imp 4201 4547
imp 4196 4548
imp 4193 4549
all 4550
all 4551
all 4552
all 4553
all 4554
all 4555
all 4556
all 4557
all 4558
all 4559
= 8 753
imp 4561 89
all 4562
imp 4563 89
imp 4564 818
= 825 2110
imp 3910 4566
imp 4567 89
imp 4565 4568
imp 4569 89
imp 4570 89
imp 3905 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 355 4576
imp 2871 4577
all 4578
all 4579
imp 355 1857
imp 2871 4581
all 4582
all 4583
= 695 753
imp 4585 89
all 4586
imp 4587 89
imp 2952 1907
imp 4588 4589
all 4590
all 4591
all 4592
imp 4593 89
imp 4584 4594
imp 4595 89
imp 4596 89
imp 4580 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
= 542 1843
= 2336 0
* 2110 183
= 1 4607
imp 4606 4608
= 246 3059
imp 4610 89
all 4611
imp 4612 89
* 3059 1
+ 4614 5
* 2336 313
= 4615 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 3151 4621
imp 4622 89
imp 4613 4623
imp 4624 89
imp 4609 4625
imp 4626 89
= 825 2336
imp 1882 4628
imp 4629 89
imp 1876 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 355 4638
imp 541 4639
all 4640
all 4641
imp 4642 1916
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4092 4650
imp 4605 4651
imp 4084 4652
= 960 720
imp 4654 89
all 4655
imp 4656 89
= 59 753
imp 4658 89
all 4659
imp 4660 89
= 1 720
imp 966 4662
imp 4661 4663
all 4664
imp 4665 89
imp 4657 4666
imp 4667 89
= 549 1843
= 1858 17
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4209 1848
= 4222 1860
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4220 4680
imp 4681 89
imp 4216 4682
imp 4683 89
imp 4675 4684
imp 4685 89
imp 1882 4245
imp 4687 89
imp 1876 4688
imp 4689 89
imp 4690 89
imp 4686 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 355 4696
imp 541 4697
all 4698
all 4699
imp 4700 1916
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4674 4708
imp 4669 4709
imp 4668 4710
all 4711
hyp
spec 1929 394 4713
spec 4712 142 4714
spec 4653 127 4715
mp 1787 4716 4713
mp 1790 4717 4713
mp 1795 4718 4713
+ 142 4139
+ 127 4143
= 4720 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
+ 394 4139
+ 142 4143
= 4729 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 2042 210
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 355 4742
imp 4208 4743
all 4744
all 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
= 753 1961
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 1959 4756
imp 4757 89
imp 4758 210
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 355 4763
imp 541 4764
all 4765
all 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
all 4773
spec 1989 5 4713
spec 4774 1 4775
spec 1983 394 4776
+ 542 4139
+ 394 4143
= 4778 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
+ 549 4139
+ 542 4143
= 4787 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 3312 1996
all 4796
all 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
spec 2005 549 4713
+ 720 4139
+ 549 4143
= 4805 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
+ 753 4139
+ 720 4143
= 4814 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
s 3098
* 4823 5
s 4824
= 695 4825
imp 4826 89
all 4827
imp 4828 89
* 1 4825
+ 4830 127
= 17 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4829 4836
imp 4837 89
= 7 3181
imp 4839 89
all 4840
imp 4841 89
imp 4842 2262
all 4843
imp 4844 89
imp 4838 4845
imp 4846 89
imp 4847 89
imp 2023 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
= 2110 2196
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 2194 4863
imp 4864 89
imp 4865 2061
imp 4866 89
imp 4867 89
imp 499 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 1189 4876
all 4877
imp 4878 89
imp 709 4879
imp 4880 89
imp 4881 89
imp 2023 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
all 4893
spec 2233 5 4713
spec 4894 1 4895
spec 2231 753 4896
+ 2110 4139
+ 753 4143
= 4898 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
s 3181
* 4907 5
s 4908
= 695 4909
imp 4910 89
all 4911
imp 4912 89
* 1 4909
+ 4914 127
= 17 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4913 4920
imp 4921 89
= 7 3188
imp 4923 89
all 4924
imp 4925 89
imp 4926 2356
all 4927
imp 4928 89
imp 4922 4929
imp 4930 89
imp 4931 89
imp 2023 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 1189 4456
all 4943
imp 4944 89
imp 709 4945
imp 4946 89
imp 4947 89
imp 2023 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
= 3098 2196
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 2194 4964
imp 4965 89
imp 4966 2061
imp 4967 89
imp 4968 89
imp 499 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 1189 4977
all 4978
imp 4979 89
imp 709 4980
imp 4981 89
imp 4982 89
imp 2023 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
all 4994
spec 2233 142 4713
spec 4995 127 4996
spec 4959 2110 4997
+ 2336 4139
+ 2110 4143
= 4999 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
+ 2336 2110
+ 5008 4139
+ 2110 2110
+ 5010 4143
= 5009 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
+ 3059 17
+ 5019 4139
+ 2336 17
+ 5021 4143
= 5020 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
+ 3059 4139
+ 2336 4143
= 5030 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5029 5038
+ 3098 17
+ 5040 4139
+ 1541 4143
= 5041 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
+ 3098 4139
= 5050 4721
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5049 5057
all 5058
+ 148 4139
= 5060 5042
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 4728
all 5068
all 5069
spec 2238 959 4713
spec 5070 753 5071
spec 5059 720 5072
spec 5039 720 5073
+ 0 4139
= 5075 5011
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
+ 0 4143
= 5009 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
+ 3059 2336
+ 5091 4139
= 5092 5083
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
+ 17 4143
= 5075 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
= 5092 5100
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5107 5114
imp 5099 5115
+ 720 720
+ 3098 3059
+ 5118 4139
= 5119 4721
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
= 4523 5100
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
= 5119 5100
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5133 5140
imp 5126 5141
all 5142
= 4720 5100
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5133 5150
imp 4728 5151
all 5152
all 5153
+ 753 720
spec 1082 959 4713
spec 5154 5155 5156
spec 5143 0 5157
spec 5116 5117 5158
+ 5008 4143
= 5075 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
+ 17 4139
= 5168 5083
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5107 5175
= 5168 4721
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5133 5183
all 5184
spec 1106 959 4713
spec 5185 0 5186
spec 5176 5155 5187
+ 17 0
+ 5189 4139
+ 17 5008
+ 5191 4143
= 5190 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
+ 17 5091
+ 5200 4143
= 5190 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
+ 5091 4143
= 5075 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5208 5216
+ 1522 4143
= 5190 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
= 5075 4721
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5225 5232
all 5233
+ 1520 4139
= 5235 5218
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 4728
all 5243
all 5244
spec 1534 959 4713
spec 5245 0 5246
spec 5234 5155 5247
spec 5217 1 5248
+ 127 0
+ 5250 4139
= 5251 5100
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
+ 2589 720
+ 1 5155
+ 2110 5
+ 5261 753
= 5262 1
+ 720 753
+ 1 5264
+ 2110 753
+ 5 5266
= 1 5267
= 5267 8
+ 2110 1
+ 1 2110
= 5270 5271
spec 15 753 4713
spec 5272 720 5273
refl 5260
law 5275
subst 5269 5155 5264 5274 5276
subst 5268 5260 5265 5277 5276
+ 1 753
+ 5279 720
+ 5 2110
+ 5281 753
= 5282 1
+ 5281 1
+ 5 5270
= 5284 5285
spec 23 1 4713
spec 22 753 5287
spec 5286 720 5288
subst 5283 5260 5265 5277 5289
= 5262 5279
spec 5272 1 5273
refl 5259
law 5293
subst 5291 2589 5279 5292 5294
subst 5263 5280 5265 5290 5295
subst 5263 5265 5260 5278 5296
+ 3059 127
+ 5298 2336
+ 5299 4143
= 5168 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
+ 1 0
+ 5 0
= 1 5309
= 592 4909
imp 5311 89
all 5312
imp 5313 89
+ 4914 142
= 17 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5314 5320
imp 5321 89
imp 4926 2214
all 5323
imp 5324 89
imp 5322 5325
imp 5326 89
imp 5327 89
imp 2023 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
= 695 3188
imp 5337 89
all 5338
imp 5339 89
imp 2203 558
imp 3256 5341
imp 5340 5342
all 5343
all 5344
all 5345
= 184 3181
imp 5347 89
all 5348
imp 5349 89
imp 2812 4842
imp 5350 5351
all 5352
all 5353
= 184 3188
imp 5355 89
all 5356
imp 5357 89
imp 2612 37
imp 2345 5359
imp 5358 5360
imp 5340 5361
all 5362
all 5363
all 5364
imp 5365 89
imp 5354 5366
imp 5367 89
imp 2612 4926
imp 5358 5369
all 5370
all 5371
v n16
= 695 5373
imp 5374 89
all 5375
imp 5376 89
= 184 5373
imp 5378 89
all 5379
imp 5380 89
imp 3218 37
imp 4445 5382
imp 5381 5383
imp 5377 5384
all 5385
all 5386
all 5387
imp 5388 89
imp 5372 5389
imp 5390 89
= 184 4432
imp 5392 89
all 5393
imp 5394 89
+ 4437 17
= 3059 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 2119 729
imp 5403 5404
imp 5377 5405
all 5406
all 5407
all 5408
s 3188
* 5410 5
s 5411
= 820 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 394
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
= 7 5373
imp 5426 89
all 5427
imp 5428 89
imp 5429 2130
all 5430
imp 5431 89
imp 5425 5432
imp 5433 89
imp 5434 89
imp 2023 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
= 695 5412
imp 5444 89
all 5445
imp 5446 89
+ 5417 127
= 17 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5447 5453
imp 5454 89
imp 5429 4456
all 5456
imp 5457 89
imp 5455 5458
imp 5459 89
imp 5460 89
imp 2023 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 1196
imp 5443 5470
imp 5409 5471
imp 5391 5472
imp 3218 5429
imp 5381 5474
all 5475
all 5476
v n17
= 695 5478
imp 5479 89
all 5480
imp 5481 89
= 184 5478
imp 5483 89
all 5484
imp 5485 89
* 183 3059
s 5487
= 7 5488
imp 5489 89
all 5490
imp 5491 89
* 1 5488
+ 5493 5
= 3098 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5492 5499
imp 5500 89
imp 5501 37
imp 3107 5502
imp 5486 5503
imp 5482 5504
all 5505
all 5506
all 5507
imp 5508 89
imp 5477 5509
imp 5510 89
= 184 3093
imp 5512 89
all 5513
imp 5514 89
+ 3099 17
= 3098 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5515 5521
imp 5522 89
imp 2345 762
imp 5523 5524
imp 5482 5525
all 5526
all 5527
all 5528
s 5373
* 5530 5
s 5531
= 592 5532
imp 5533 89
all 5534
imp 5535 89
* 1 5532
+ 5537 142
= 17 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5536 5543
imp 5544 89
= 7 5478
imp 5546 89
all 5547
imp 5548 89
imp 5549 2356
all 5550
imp 5551 89
imp 5545 5552
imp 5553 89
imp 5554 89
imp 2023 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
= 695 5532
imp 5564 89
all 5565
imp 5566 89
+ 5537 127
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5549 3118
all 5576
imp 5577 89
imp 5575 5578
imp 5579 89
imp 5580 89
imp 2023 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 119
imp 5563 5590
imp 5529 5591
imp 5511 5592
all 5593
= 3098 2958
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 2956 5599
imp 5600 89
imp 5601 5549
imp 5486 5602
all 5603
all 5604
= 695 4347
imp 5606 89
all 5607
imp 5608 89
= 184 4347
imp 5610 89
all 5611
imp 5612 89
= 3181 2035
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 2033 5618
imp 5619 89
= 3181 551
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 548 5625
imp 5626 89
imp 5627 37
imp 5620 5628
imp 5613 5629
imp 5609 5630
all 5631
all 5632
all 5633
imp 5634 89
imp 5605 5635
imp 5636 89
= 3181 3267
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 3266 5642
imp 5643 89
imp 4445 2812
imp 5644 5645
imp 5609 5646
all 5647
all 5648
all 5649
s 5478
* 5651 5
s 5652
= 592 5653
imp 5654 89
all 5655
imp 5656 89
* 1 5653
+ 5658 142
= 17 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5657 5664
imp 5665 89
= 7 4347
imp 5667 89
all 5668
imp 5669 89
imp 5670 4456
all 5671
imp 5672 89
imp 5666 5673
imp 5674 89
imp 5675 89
imp 2023 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
= 695 5653
imp 5685 89
all 5686
imp 5687 89
+ 5658 127
= 17 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5688 5694
imp 5695 89
imp 5670 4508
all 5697
imp 5698 89
imp 5696 5699
imp 5700 89
imp 5701 89
imp 2023 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 119
imp 5684 5711
imp 5650 5712
imp 5637 5713
all 5714
all 5715
imp 2965 5670
imp 5613 5717
all 5718
all 5719
= 695 4345
imp 5721 89
all 5722
imp 5723 89
= 184 4345
imp 5725 89
all 5726
imp 5727 89
imp 5728 3232
imp 5724 5729
all 5730
all 5731
all 5732
imp 5733 89
imp 5720 5734
imp 5735 89
imp 3107 2612
imp 3274 5737
imp 5724 5738
all 5739
all 5740
all 5741
* 4373 5
s 5743
= 592 5744
imp 5745 89
all 5746
imp 5747 89
* 1 5744
+ 5749 142
= 17 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5748 5755
imp 5756 89
= 7 4345
imp 5758 89
all 5759
imp 5760 89
imp 5761 3118
all 5762
imp 5763 89
imp 5757 5764
imp 5765 89
imp 5766 89
imp 2023 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
= 695 5744
imp 5776 89
all 5777
imp 5778 89
+ 5749 127
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
* 313 3181
s 5788
= 7 5789
imp 5790 89
all 5791
imp 5792 89
* 1 5789
+ 5794 5
= 3188 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5793 5800
imp 5801 89
imp 5802 2061
imp 5803 89
imp 5804 89
imp 499 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5761 5813
all 5814
imp 5815 89
imp 5787 5816
imp 5817 89
imp 5818 89
imp 2023 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 119
imp 5775 5828
imp 5742 5829
imp 5736 5830
all 5831
all 5832
all 5833
imp 2965 5761
imp 5728 5835
all 5836
all 5837
= 695 4295
imp 5839 89
all 5840
imp 5841 89
= 184 4295
imp 5843 89
all 5844
imp 5845 89
imp 5846 3232
imp 5842 5847
all 5848
all 5849
all 5850
imp 5851 89
imp 5838 5852
imp 5853 89
= 3181 2196
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 2194 5859
imp 5860 89
imp 5861 3218
imp 3274 5862
imp 5842 5863
all 5864
all 5865
all 5866
s 4345
* 5868 5
s 5869
= 592 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 142
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 4358 4508
all 5884
imp 5885 89
imp 5883 5886
imp 5887 89
imp 5888 89
imp 2023 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
= 695 5870
imp 5898 89
all 5899
imp 5900 89
+ 5875 127
= 17 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5901 5907
imp 5908 89
= 5373 2338
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 2335 5914
imp 5915 89
imp 5916 2061
imp 5917 89
imp 5918 89
imp 499 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 4358 5927
all 5928
imp 5929 89
imp 5909 5930
imp 5931 89
imp 5932 89
imp 2023 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 119
imp 5897 5942
imp 5867 5943
imp 5854 5944
all 5945
all 5946
all 5947
all 5948
imp 2965 4358
imp 5846 5950
all 5951
all 5952
= 695 4298
imp 5954 89
all 5955
imp 5956 89
= 184 4298
imp 5958 89
all 5959
imp 5960 89
imp 5961 3232
imp 5957 5962
all 5963
all 5964
all 5965
imp 5966 89
imp 5953 5967
imp 5968 89
imp 2203 5501
imp 3274 5970
imp 5957 5971
all 5972
all 5973
all 5974
s 4295
* 5976 5
s 5977
= 592 5978
imp 5979 89
all 5980
imp 5981 89
* 1 5978
+ 5983 142
= 17 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
= 7 4298
imp 5992 89
all 5993
imp 5994 89
imp 5995 5813
all 5996
imp 5997 89
imp 5991 5998
imp 5999 89
imp 6000 89
imp 2023 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
= 695 5978
imp 6010 89
all 6011
imp 6012 89
+ 5983 127
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 5995 2356
all 6022
imp 6023 89
imp 6021 6024
imp 6025 89
imp 6026 89
imp 2023 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 119
imp 6009 6036
imp 5975 6037
imp 5969 6038
all 6039
all 6040
all 6041
all 6042
all 6043
imp 2965 5995
imp 5961 6045
all 6046
all 6047
= 695 4303
imp 6049 89
all 6050
imp 6051 89
= 184 4303
imp 6053 89
all 6054
imp 6055 89
imp 6056 3232
imp 6052 6057
all 6058
all 6059
all 6060
imp 6061 89
imp 6048 6062
imp 6063 89
= 3181 2605
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 2603 6069
imp 6070 89
imp 2203 6071
imp 3274 6072
imp 6052 6073
all 6074
all 6075
all 6076
s 4298
* 6078 5
s 6079
= 592 6080
imp 6081 89
all 6082
imp 6083 89
* 1 6080
+ 6085 142
= 17 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6084 6091
imp 6092 89
= 5373 3100
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 3097 6098
imp 6099 89
imp 6100 2061
imp 6101 89
imp 6102 89
imp 499 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 4307 6111
all 6112
imp 6113 89
imp 6093 6114
imp 6115 89
imp 6116 89
imp 2023 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
= 695 6080
imp 6126 89
all 6127
imp 6128 89
+ 6085 127
= 17 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6129 6135
imp 6136 89
imp 4307 2356
all 6138
imp 6139 89
imp 6137 6140
imp 6141 89
imp 6142 89
imp 2023 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 119
imp 6125 6152
imp 6077 6153
imp 6064 6154
all 6155
all 6156
all 6157
all 6158
all 6159
all 6160
imp 2965 4307
imp 6056 6162
all 6163
all 6164
v n23
= 695 6166
imp 6167 89
all 6168
imp 6169 89
= 184 6166
imp 6171 89
all 6172
imp 6173 89
imp 6174 3232
imp 6170 6175
all 6176
all 6177
all 6178
imp 6179 89
imp 6165 6180
imp 6181 89
imp 6170 3321
all 6183
all 6184
all 6185
s 4303
* 6187 5
s 6188
= 592 6189
imp 6190 89
all 6191
imp 6192 89
* 1 6189
+ 6194 142
= 17 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6193 6200
imp 6201 89
= 7 6166
imp 6203 89
all 6204
imp 6205 89
imp 6206 3118
all 6207
imp 6208 89
imp 6202 6209
imp 6210 89
imp 6211 89
imp 2023 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
= 695 6189
imp 6221 89
all 6222
imp 6223 89
+ 6194 127
= 17 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
imp 6206 2356
all 6233
imp 6234 89
imp 6232 6235
imp 6236 89
imp 6237 89
imp 2023 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 119
imp 6220 6247
imp 6186 6248
imp 6182 6249
all 6250
all 6251
all 6252
all 6253
all 6254
all 6255
all 6256
spec 3363 2336 4713
spec 6257 127 6258
spec 6161 17 6259
spec 6044 394 6260
spec 5949 142 6261
spec 5834 549 6262
spec 5716 542 6263
spec 5594 5 6264
spec 5473 1 6265
mp 5368 6266 4713
imp 2965 818
imp 5350 6268
all 6269
all 6270
imp 2345 210
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 729 6276
imp 5350 6277
all 6278
all 6279
imp 2612 453
imp 770 6281
all 6282
all 6283
imp 1239 5383
imp 1799 6285
all 6286
all 6287
all 6288
imp 6289 89
imp 6284 6290
imp 6291 89
imp 4445 210
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 762 6297
imp 770 6298
all 6299
all 6300
imp 558 818
imp 770 6302
all 6303
all 6304
imp 1799 5405
all 6306
all 6307
all 6308
imp 6305 6309
imp 6301 6310
imp 6292 6311
imp 3218 453
imp 770 6313
all 6314
all 6315
imp 1239 5503
imp 1799 6317
all 6318
all 6319
all 6320
imp 6321 89
imp 6316 6322
imp 6323 89
imp 3107 210
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 2812 6329
imp 770 6330
all 6331
all 6332
= 720 673
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 671 6338
imp 6339 89
imp 6340 818
imp 770 6341
all 6342
all 6343
= 753 2958
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 2956 6349
imp 6350 89
imp 2345 6351
imp 5523 6352
imp 1799 6353
all 6354
all 6355
all 6356
imp 6344 6357
imp 6333 6358
imp 6324 6359
all 6360
imp 5501 453
imp 770 6362
all 6363
all 6364
* 183 3098
s 6366
= 7 6367
imp 6368 89
all 6369
imp 6370 89
* 1 6367
+ 6372 5
= 3181 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6371 6378
imp 6379 89
imp 6380 37
imp 4497 6381
imp 1239 6382
imp 1799 6383
all 6384
all 6385
all 6386
imp 6387 89
imp 6365 6388
imp 6389 89
imp 4497 210
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 2612 6395
imp 770 6396
all 6397
all 6398
= 184 4484
imp 6400 89
all 6401
imp 6402 89
+ 4489 17
= 3181 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6403 6409
imp 6410 89
imp 4445 2965
imp 6411 6412
imp 1799 6413
all 6414
all 6415
all 6416
imp 3389 6417
imp 6399 6418
imp 6390 6419
all 6420
all 6421
imp 6380 453
imp 770 6423
all 6424
all 6425
imp 3197 37
imp 5802 6427
imp 1239 6428
imp 1799 6429
all 6430
all 6431
all 6432
imp 6433 89
imp 6426 6434
imp 6435 89
= 3059 551
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 548 6441
imp 6442 89
imp 5802 210
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6443 6448
imp 770 6449
all 6450
all 6451
= 184 5789
imp 6453 89
all 6454
imp 6455 89
+ 5794 17
= 3188 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6456 6462
imp 6463 89
= 3098 1961
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 1959 6469
imp 6470 89
imp 6471 2965
imp 6464 6472
imp 1799 6473
all 6474
all 6475
all 6476
imp 3389 6477
imp 6452 6478
imp 6436 6479
all 6480
all 6481
all 6482
imp 3197 453
imp 770 6484
all 6485
all 6486
* 313 3188
s 6488
= 7 6489
imp 6490 89
all 6491
imp 6492 89
* 1 6489
+ 6494 5
= 5373 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6493 6500
imp 6501 89
* 183 3188
s 6503
= 7 6504
imp 6505 89
all 6506
imp 6507 89
* 1 6504
+ 6509 5
= 5373 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6508 6515
imp 6516 89
imp 6517 37
imp 6502 6518
imp 1239 6519
imp 1799 6520
all 6521
all 6522
all 6523
imp 6524 89
imp 6487 6525
imp 6526 89
imp 6502 210
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 558 6532
imp 770 6533
all 6534
all 6535
= 184 6489
imp 6537 89
all 6538
imp 6539 89
+ 6494 17
= 5373 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
imp 6548 3402
imp 1799 6549
all 6550
all 6551
all 6552
imp 3389 6553
imp 6536 6554
imp 6527 6555
all 6556
all 6557
all 6558
all 6559
= 5373 755
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 752 6565
imp 6566 89
imp 6567 453
imp 770 6568
all 6569
all 6570
= 5478 2112
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 2109 6576
imp 6577 89
= 5478 2805
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 2803 6583
imp 6584 89
imp 6585 37
imp 6578 6586
imp 1239 6587
imp 1799 6588
all 6589
all 6590
all 6591
imp 6592 89
imp 6571 6593
imp 6594 89
imp 6578 210
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 558 6600
imp 770 6601
all 6602
all 6603
= 5478 3394
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 3393 6609
imp 6610 89
imp 6611 3402
imp 1799 6612
all 6613
all 6614
all 6615
imp 3389 6616
imp 6604 6617
imp 6595 6618
all 6619
all 6620
all 6621
all 6622
all 6623
spec 3416 549 4713
spec 6624 542 6625
spec 6560 394 6626
spec 6483 142 6627
spec 6422 127 6628
spec 6361 17 6629
spec 6312 2336 6630
mp 5368 6631 4713
mp 6280 6632 4713
mp 6271 6633 4713
mp 5346 6267 6634
mp 5336 6635 4713
mp 4940 6636 4713
refl 5
law 6638
subst 940 5 1 6637 6639
add0 1
law 6641
refl 5308
law 6643
subst 5310 5308 1 6642 6644
subst 5310 1 5 6640 6645
= 4347 0
* 5478 183
= 1 6648
imp 6647 6649
= 246 4345
imp 6651 89
all 6652
imp 6653 89
* 4345 1
+ 6655 5
* 4347 313
= 6656 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 5761 6662
imp 6663 89
imp 6654 6664
imp 6665 89
imp 6650 6666
imp 6667 89
+ 5651 1
= 6669 5
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 3593
imp 6679 89
imp 6681 3607
imp 6682 89
imp 6680 6683
imp 6684 89
imp 355 6685
imp 5381 6686
all 6687
all 6688
= 4240 4909
imp 6690 89
all 6691
imp 6692 89
+ 4914 2336
= 17 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6693 6699
imp 6700 89
imp 6701 89
imp 6689 6702
imp 6703 89
imp 6704 89
imp 2023 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
+ 3087 1
= 6714 4909
imp 6715 89
all 6716
imp 6717 89
+ 4914 3059
= 17 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6718 6724
imp 6725 89
imp 4346 206
* 4295 5
+ 6728 1
* 591 4345
= 6729 6730
imp 6731 89
imp 5995 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 4354 6737
imp 6738 89
imp 6727 6739
imp 6740 89
imp 6741 3469
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 3448 6746
imp 499 6747
imp 5482 6748
all 6749
all 6750
all 6751
imp 6752 89
imp 6726 6753
imp 6754 89
imp 6755 89
imp 2023 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
+ 3059 1
= 6765 3059
imp 6766 89
all 6767
imp 6768 89
+ 3098 1
= 6770 3098
imp 6771 89
all 6772
imp 6773 89
+ 4823 1
= 6775 5412
imp 6776 89
all 6777
imp 6778 89
+ 5417 3098
= 17 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6779 6785
imp 6786 89
imp 5609 4328
all 6788
all 6789
all 6790
imp 6791 89
imp 6787 6792
imp 6793 89
imp 6794 89
imp 2023 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 5486 4391
all 6804
all 6805
= 6714 5412
imp 6807 89
all 6808
imp 6809 89
+ 5417 3059
= 17 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6810 6816
imp 6817 89
imp 6818 89
imp 6806 6819
imp 6820 89
imp 6821 89
imp 2023 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
+ 5019 2336
+ 6831 4143
= 4720 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 5469 6839
imp 5443 6840
imp 6830 6841
imp 6803 6842
imp 6774 6843
+ 3181 1
= 6845 3181
imp 6846 89
all 6847
imp 6848 89
+ 4907 1
= 6850 5532
imp 6851 89
all 6852
imp 6853 89
+ 5537 3181
= 17 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6854 6860
imp 6861 89
= 4298 0
imp 6863 206
= 246 4303
imp 6865 89
all 6866
imp 6867 89
* 4303 5
+ 6869 1
* 591 4298
= 6870 6871
imp 6872 89
imp 6206 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6868 6878
imp 6879 89
imp 6864 6880
imp 6881 89
imp 6882 3469
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 3448 6887
imp 499 6888
imp 5724 6889
all 6890
all 6891
all 6892
imp 6893 89
imp 6862 6894
imp 6895 89
imp 6896 89
imp 2023 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
* 4345 183
= 1 6906
imp 4296 6907
* 4298 1
+ 6909 5
* 4295 313
= 6910 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 5995 6916
imp 6917 89
imp 4302 6918
imp 6919 89
imp 6908 6920
imp 6921 89
+ 5868 1
= 6923 5
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6922 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 3593
imp 6933 89
imp 6935 3607
imp 6936 89
imp 6934 6937
imp 6938 89
imp 355 6939
imp 5613 6940
all 6941
all 6942
= 6775 5532
imp 6944 89
all 6945
imp 6946 89
+ 5537 3098
= 17 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6947 6953
imp 6954 89
imp 6955 89
imp 6943 6956
imp 6957 89
imp 6958 89
imp 2023 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
+ 5040 3059
+ 6968 4143
= 4523 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 5589 6976
imp 5563 6977
imp 6967 6978
imp 6905 6979
imp 6849 6980
all 6981
+ 3188 1
= 6983 3188
imp 6984 89
all 6985
imp 6986 89
+ 5410 1
= 6988 5653
imp 6989 89
all 6990
imp 6991 89
+ 5658 3188
= 17 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6992 6998
imp 6999 89
= 4303 0
imp 7001 206
= 246 6166
imp 7003 89
all 7004
imp 7005 89
v n24
= 7 7007
imp 7008 89
all 7009
imp 7010 89
* 6166 5
+ 7012 1
* 591 4303
= 7013 7014
imp 7015 89
imp 7011 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7006 7021
imp 7022 89
imp 7002 7023
imp 7024 89
imp 7025 3469
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 3448 7030
imp 499 7031
imp 5842 7032
all 7033
all 7034
all 7035
imp 7036 89
imp 7000 7037
imp 7038 89
imp 7039 89
imp 2023 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
* 4295 183
= 1 7049
imp 6863 7050
* 4303 1
+ 7052 5
* 4298 313
= 7053 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 4307 7059
imp 7060 89
imp 6868 7061
imp 7062 89
imp 7051 7063
imp 7064 89
+ 5976 1
= 7066 5
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 3593
imp 7076 89
imp 7078 3607
imp 7079 89
imp 7077 7080
imp 7081 89
imp 355 7082
imp 5728 7083
all 7084
all 7085
= 820 5653
imp 7087 89
all 7088
imp 7089 89
+ 5658 394
= 17 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
imp 7098 89
imp 7086 7099
imp 7100 89
imp 7101 89
imp 2023 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
+ 3181 17
+ 7111 142
+ 7112 4143
= 4523 7113
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 5710 7120
imp 5684 7121
imp 7110 7122
imp 7048 7123
imp 6987 7124
all 7125
all 7126
+ 5373 1
= 7128 5373
imp 7129 89
all 7130
imp 7131 89
= 1878 5744
imp 7133 89
all 7134
imp 7135 89
+ 5749 542
= 17 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7136 7142
imp 7143 89
= 6166 0
imp 7145 206
= 246 7007
imp 7147 89
all 7148
imp 7149 89
v n25
= 7 7151
imp 7152 89
all 7153
imp 7154 89
* 7007 5
+ 7156 1
* 591 6166
= 7157 7158
imp 7159 89
imp 7155 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7150 7165
imp 7166 89
imp 7146 7167
imp 7168 89
imp 7169 3469
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 3448 7174
imp 499 7175
imp 5957 7176
all 7177
all 7178
all 7179
imp 7180 89
imp 7144 7181
imp 7182 89
imp 7183 89
imp 2023 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
* 4298 183
= 1 7193
imp 7001 7194
* 6166 1
+ 7196 5
* 4303 313
= 7197 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 6206 7203
imp 7204 89
imp 7006 7205
imp 7206 89
imp 7195 7207
imp 7208 89
+ 6078 1
= 7210 5
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7209 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 3593
imp 7220 89
imp 7222 3607
imp 7223 89
imp 7221 7224
imp 7225 89
imp 355 7226
imp 5846 7227
all 7228
all 7229
= 820 5744
imp 7231 89
all 7232
imp 7233 89
+ 5749 394
= 17 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7234 7240
imp 7241 89
imp 7242 89
imp 7230 7243
imp 7244 89
imp 7245 89
imp 2023 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 5827 4533
imp 5775 7255
imp 7254 7256
imp 7192 7257
imp 7132 7258
all 7259
all 7260
all 7261
= 2405 5478
imp 7263 89
all 7264
imp 7265 89
= 7007 0
imp 7267 206
= 246 7151
imp 7269 89
all 7270
imp 7271 89
v n26
= 7 7273
imp 7274 89
all 7275
imp 7276 89
* 7151 5
+ 7278 1
* 591 7007
= 7279 7280
imp 7281 89
imp 7277 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7272 7287
imp 7288 89
imp 7268 7289
imp 7290 89
imp 7291 3469
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 3448 7296
imp 499 7297
imp 4294 7298
all 7299
all 7300
all 7301
imp 7302 89
imp 4290 7303
imp 7304 89
imp 7305 89
imp 2023 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
* 4303 183
= 1 7315
imp 7145 7316
* 7007 1
+ 7318 5
* 6166 313
= 7319 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7011 7325
imp 7326 89
imp 7150 7327
imp 7328 89
imp 7317 7329
imp 7330 89
+ 6187 1
= 7332 5
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7331 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 3593
imp 7342 89
imp 7344 3607
imp 7345 89
imp 7343 7346
imp 7347 89
imp 355 7348
imp 2952 7349
all 7350
all 7351
imp 7352 4407
imp 7353 89
imp 7354 89
imp 2023 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 4430 4511
imp 7364 89
imp 7365 89
imp 2023 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 6502 2061
imp 7375 89
imp 7376 89
imp 499 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 1857 7385
all 7386
imp 7387 89
imp 4482 7388
imp 7389 89
imp 7390 89
imp 2023 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 4533
imp 7374 7400
imp 7363 7401
imp 7314 7402
imp 7266 7403
all 7404
all 7405
all 7406
all 7407
= 5373 0
* 3188 183
= 1 7410
imp 7409 7411
= 246 5478
imp 7413 89
all 7414
imp 7415 89
* 5478 1
+ 7417 5
* 5373 313
= 7418 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 5549 7424
imp 7425 89
imp 7416 7426
imp 7427 89
imp 7412 7428
imp 7429 89
= 8 3188
imp 7431 89
all 7432
imp 7433 89
imp 7434 818
= 6988 5
imp 7436 89
all 7437
imp 7438 89
= 825 5373
imp 7439 7440
imp 7441 89
imp 7435 7442
imp 7443 89
imp 7444 89
imp 7430 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 2812 7450
imp 5350 7451
all 7452
all 7453
s 5010
= 3059 7455
* 3181 1
= 7457 3098
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
+ 2336 2336
s 7463
= 3098 7464
= 960 3181
imp 7466 89
all 7467
imp 7468 89
= 59 3188
imp 7470 89
all 7471
imp 7472 89
= 1 3181
imp 966 7474
imp 7473 7475
all 7476
imp 7477 89
imp 7469 7478
imp 7479 89
= 960 3188
imp 7481 89
all 7482
imp 7483 89
= 59 5373
imp 7485 89
all 7486
imp 7487 89
= 1 3188
imp 966 7489
imp 7488 7490
all 7491
imp 7492 89
imp 7484 7493
imp 7494 89
+ 3059 3059
s 7496
= 3181 7497
* 3188 1
= 7499 3181
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
= 5478 0
* 5373 183
= 1 7506
imp 7505 7507
= 246 4347
imp 7509 89
all 7510
imp 7511 89
* 4347 1
+ 7513 5
* 5478 313
= 7514 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 5670 7520
imp 7521 89
imp 7512 7522
imp 7523 89
imp 7508 7524
imp 7525 89
= 8 5373
imp 7527 89
all 7528
imp 7529 89
imp 7530 818
+ 5530 1
= 7532 5
imp 7533 89
all 7534
imp 7535 89
= 825 5478
imp 7536 7537
imp 7538 89
imp 7531 7539
imp 7540 89
imp 7541 89
imp 7526 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 2612 7547
imp 5358 7548
all 7549
all 7550
imp 5358 6298
all 7552
all 7553
= 549 348
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 337 7559
imp 7560 89
imp 7561 818
imp 5358 7562
all 7563
all 7564
= 2405 4347
imp 7566 89
all 7567
imp 7568 89
= 7151 0
imp 7570 206
= 246 7273
imp 7572 89
all 7573
imp 7574 89
v n27
= 7 7576
imp 7577 89
all 7578
imp 7579 89
* 7273 5
+ 7581 1
* 591 7151
= 7582 7583
imp 7584 89
imp 7580 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7575 7590
imp 7591 89
imp 7571 7592
imp 7593 89
imp 7594 3469
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 3448 7599
imp 499 7600
imp 4294 7601
all 7602
all 7603
all 7604
imp 7605 89
imp 4290 7606
imp 7607 89
imp 7608 89
imp 2023 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
* 6166 183
= 1 7618
imp 7267 7619
* 7151 1
+ 7621 5
* 7007 313
= 7622 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7155 7628
imp 7629 89
imp 7272 7630
imp 7631 89
imp 7620 7632
imp 7633 89
s 6166
+ 7635 1
= 7636 5
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 3593
imp 7646 89
imp 7648 3607
imp 7649 89
imp 7647 7650
imp 7651 89
imp 355 7652
imp 2952 7653
all 7654
all 7655
imp 7656 4407
imp 7657 89
imp 7658 89
imp 2023 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
= 3188 4438
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 4436 7672
imp 7673 89
imp 7674 2061
imp 7675 89
imp 7676 89
imp 499 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 1857 7685
all 7686
imp 7687 89
imp 4430 7688
imp 7689 89
imp 7690 89
imp 2023 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
* 313 5373
s 7700
= 7 7701
imp 7702 89
all 7703
imp 7704 89
* 1 7701
+ 7706 5
= 5478 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
imp 7714 2061
imp 7715 89
imp 7716 89
imp 499 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 1857 7725
all 7726
imp 7727 89
imp 4482 7728
imp 7729 89
imp 7730 89
imp 2023 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 4533
imp 7699 7740
imp 7667 7741
imp 7617 7742
imp 7569 7743
all 7744
all 7745
all 7746
all 7747
all 7748
imp 7565 7749
imp 7554 7750
imp 7551 7751
imp 7465 7752
imp 7504 7753
imp 7498 7754
imp 7495 7755
= 960 5373
imp 7757 89
all 7758
imp 7759 89
= 59 5478
imp 7761 89
all 7762
imp 7763 89
= 1 5373
imp 966 7765
imp 7764 7766
all 7767
imp 7768 89
imp 7760 7769
imp 7770 89
+ 3098 3098
s 7772
= 3188 7773
* 5373 1
= 7775 3188
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
= 8 5478
imp 7781 89
all 7782
imp 7783 89
imp 7784 818
= 825 4347
imp 6673 7786
imp 7787 89
imp 7785 7788
imp 7789 89
imp 7790 89
imp 6668 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 3218 7796
imp 5381 7797
all 7798
all 7799
imp 5381 6330
all 7801
all 7802
imp 5381 1996
all 7804
all 7805
= 2405 4345
imp 7807 89
all 7808
imp 7809 89
= 7273 0
imp 7811 206
= 246 7576
imp 7813 89
all 7814
imp 7815 89
v n28
= 7 7817
imp 7818 89
all 7819
imp 7820 89
* 7576 5
+ 7822 1
* 591 7273
= 7823 7824
imp 7825 89
imp 7821 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7816 7831
imp 7832 89
imp 7812 7833
imp 7834 89
imp 7835 3469
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 3448 7840
imp 499 7841
imp 4294 7842
all 7843
all 7844
all 7845
imp 7846 89
imp 4290 7847
imp 7848 89
imp 7849 89
imp 2023 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
* 7007 183
= 1 7859
imp 7570 7860
* 7273 1
+ 7862 5
* 7151 313
= 7863 7864
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7277 7869
imp 7870 89
imp 7575 7871
imp 7872 89
imp 7861 7873
imp 7874 89
s 7007
+ 7876 1
= 7877 5
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7875 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 3593
imp 7887 89
imp 7889 3607
imp 7890 89
imp 7888 7891
imp 7892 89
imp 355 7893
imp 2952 7894
all 7895
all 7896
imp 7897 4407
imp 7898 89
imp 7899 89
imp 2023 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
* 313 5478
s 7909
= 7 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 5
= 4347 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
imp 7923 2061
imp 7924 89
imp 7925 89
imp 499 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 1857 7934
all 7935
imp 7936 89
imp 4482 7937
imp 7938 89
imp 7939 89
imp 2023 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 4533
imp 4470 7949
imp 7908 7950
imp 7858 7951
imp 7810 7952
all 7953
all 7954
all 7955
all 7956
all 7957
imp 7806 7958
imp 7803 7959
imp 7800 7960
imp 7498 7961
imp 7780 7962
imp 7774 7963
imp 7771 7964
all 7965
= 960 5478
imp 7967 89
all 7968
imp 7969 89
= 59 4347
imp 7971 89
all 7972
imp 7973 89
= 1 5478
imp 966 7975
imp 7974 7976
all 7977
imp 7978 89
imp 7970 7979
imp 7980 89
+ 3181 3181
s 7982
= 5373 7983
= 7417 5373
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
= 8 4347
imp 7990 89
all 7991
imp 7992 89
imp 7993 818
= 825 4345
imp 4378 7995
imp 7996 89
imp 7994 7997
imp 7998 89
imp 7999 89
imp 4372 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 5501 8005
imp 5486 8006
all 8007
all 8008
= 2336 2958
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 2956 8014
imp 8015 89
imp 8016 6395
imp 5486 8017
all 8018
all 8019
imp 5486 1996
all 8021
all 8022
= 2405 4295
imp 8024 89
all 8025
imp 8026 89
= 7576 0
imp 8028 206
= 246 7817
imp 8030 89
all 8031
imp 8032 89
v n29
= 7 8034
imp 8035 89
all 8036
imp 8037 89
* 7817 5
+ 8039 1
* 591 7576
= 8040 8041
imp 8042 89
imp 8038 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8033 8048
imp 8049 89
imp 8029 8050
imp 8051 89
imp 8052 3469
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 3448 8057
imp 499 8058
imp 4294 8059
all 8060
all 8061
all 8062
imp 8063 89
imp 4290 8064
imp 8065 89
imp 8066 89
imp 2023 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
* 7151 183
= 1 8076
imp 7811 8077
* 7576 1
+ 8079 5
* 7273 313
= 8080 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 7580 8086
imp 8087 89
imp 7816 8088
imp 8089 89
imp 8078 8090
imp 8091 89
s 7151
+ 8093 1
= 8094 5
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8092 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 3593
imp 8104 89
imp 8106 3607
imp 8107 89
imp 8105 8108
imp 8109 89
imp 355 8110
imp 2952 8111
all 8112
all 8113
imp 8114 4407
imp 8115 89
imp 8116 89
imp 2023 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
= 4345 4490
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 4488 8130
imp 8131 89
imp 8132 2061
imp 8133 89
imp 8134 89
imp 499 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 1857 8143
all 8144
imp 8145 89
imp 4482 8146
imp 8147 89
imp 8148 89
imp 2023 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 4533
imp 4470 8158
imp 8125 8159
imp 8075 8160
imp 8027 8161
all 8162
all 8163
all 8164
all 8165
all 8166
imp 8023 8167
imp 8020 8168
imp 8009 8169
imp 7774 8170
imp 7989 8171
imp 7984 8172
imp 7981 8173
all 8174
all 8175
= 960 4347
imp 8177 89
all 8178
imp 8179 89
= 59 4345
imp 8181 89
all 8182
imp 8183 89
= 1 4347
imp 966 8185
imp 8184 8186
all 8187
imp 8188 89
imp 8180 8189
imp 8190 89
+ 3188 3188
s 8192
= 5478 8193
= 7513 5478
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
= 8 4345
imp 8200 89
all 8201
imp 8202 89
imp 8203 818
= 825 4295
imp 6927 8205
imp 8206 89
imp 8204 8207
imp 8208 89
imp 8209 89
imp 6922 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 6380 8215
imp 5613 8216
all 8217
all 8218
imp 2965 6448
imp 5613 8220
all 8221
all 8222
imp 5613 1996
all 8224
all 8225
= 2405 4298
imp 8227 89
all 8228
imp 8229 89
= 7817 0
imp 8231 206
= 246 8034
imp 8233 89
all 8234
imp 8235 89
v n30
= 7 8237
imp 8238 89
all 8239
imp 8240 89
* 8034 5
+ 8242 1
* 591 7817
= 8243 8244
imp 8245 89
imp 8241 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8236 8251
imp 8252 89
imp 8232 8253
imp 8254 89
imp 8255 3469
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 3448 8260
imp 499 8261
imp 4294 8262
all 8263
all 8264
all 8265
imp 8266 89
imp 4290 8267
imp 8268 89
imp 8269 89
imp 2023 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
* 7273 183
= 1 8279
imp 8028 8280
* 7817 1
+ 8282 5
* 7576 313
= 8283 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 7821 8289
imp 8290 89
imp 8033 8291
imp 8292 89
imp 8281 8293
imp 8294 89
s 7273
+ 8296 1
= 8297 5
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 3593
imp 8307 89
imp 8309 3607
imp 8310 89
imp 8308 8311
imp 8312 89
imp 355 8313
imp 2952 8314
all 8315
all 8316
imp 8317 4407
imp 8318 89
imp 8319 89
imp 2023 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 4535
imp 8278 8329
imp 8230 8330
all 8331
all 8332
all 8333
all 8334
all 8335
imp 8226 8336
imp 8223 8337
imp 8219 8338
imp 7984 8339
imp 8199 8340
imp 8194 8341
imp 8191 8342
all 8343
all 8344
all 8345
= 960 4345
imp 8347 89
all 8348
imp 8349 89
= 59 4295
imp 8351 89
all 8352
imp 8353 89
= 1 4345
imp 966 8355
imp 8354 8356
all 8357
imp 8358 89
imp 8350 8359
imp 8360 89
+ 5373 5373
s 8362
= 4347 8363
= 6655 4347
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
= 3188 722
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 719 8374
imp 8375 89
= 8 4295
imp 8377 89
all 8378
imp 8379 89
imp 8380 818
= 825 4298
imp 7070 8382
imp 8383 89
imp 8381 8384
imp 8385 89
imp 8386 89
imp 7065 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8376 8392
imp 5728 8393
all 8394
all 8395
= 5373 2196
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 2194 8401
imp 8402 89
imp 8403 210
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 2965 8408
imp 5728 8409
all 8410
all 8411
imp 5728 1996
all 8413
all 8414
= 2405 4303
imp 8416 89
all 8417
imp 8418 89
= 8034 0
imp 8420 206
= 246 8237
imp 8422 89
all 8423
imp 8424 89
v n31
= 7 8426
imp 8427 89
all 8428
imp 8429 89
* 8237 5
+ 8431 1
* 591 8034
= 8432 8433
imp 8434 89
imp 8430 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8425 8440
imp 8441 89
imp 8421 8442
imp 8443 89
imp 8444 3469
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 3448 8449
imp 499 8450
imp 4294 8451
all 8452
all 8453
all 8454
imp 8455 89
imp 4290 8456
imp 8457 89
imp 8458 89
imp 2023 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
* 7576 183
= 1 8468
imp 8231 8469
* 8034 1
+ 8471 5
* 7817 313
= 8472 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8038 8478
imp 8479 89
imp 8236 8480
imp 8481 89
imp 8470 8482
imp 8483 89
s 7576
+ 8485 1
= 8486 5
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8484 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 3593
imp 8496 89
imp 8498 3607
imp 8499 89
imp 8497 8500
imp 8501 89
imp 355 8502
imp 2952 8503
all 8504
all 8505
imp 8506 4407
imp 8507 89
imp 8508 89
imp 2023 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 4535
imp 8467 8518
imp 8419 8519
all 8520
all 8521
all 8522
all 8523
all 8524
imp 8415 8525
imp 8412 8526
imp 8396 8527
imp 8194 8528
imp 8369 8529
imp 8364 8530
imp 8361 8531
all 8532
all 8533
all 8534
all 8535
= 960 4295
imp 8537 89
all 8538
imp 8539 89
= 59 4298
imp 8541 89
all 8542
imp 8543 89
= 1 4295
imp 966 8545
imp 8544 8546
all 8547
imp 8548 89
imp 8540 8549
imp 8550 89
+ 5478 5478
s 8552
= 4345 8553
= 4359 4345
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
= 8 4298
imp 8560 89
all 8561
imp 8562 89
imp 8563 818
= 825 4303
imp 7214 8565
imp 8566 89
imp 8564 8567
imp 8568 89
imp 8569 89
imp 7209 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 729 8575
imp 5846 8576
all 8577
all 8578
imp 5846 4265
all 8580
all 8581
imp 5846 1996
all 8583
all 8584
= 2405 6166
imp 8586 89
all 8587
imp 8588 89
= 8237 0
imp 8590 206
= 246 8426
imp 8592 89
all 8593
imp 8594 89
v n32
= 7 8596
imp 8597 89
all 8598
imp 8599 89
* 8426 5
+ 8601 1
* 591 8237
= 8602 8603
imp 8604 89
imp 8600 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8595 8610
imp 8611 89
imp 8591 8612
imp 8613 89
imp 8614 3469
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 3448 8619
imp 499 8620
imp 4294 8621
all 8622
all 8623
all 8624
imp 8625 89
imp 4290 8626
imp 8627 89
imp 8628 89
imp 2023 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
* 7817 183
= 1 8638
imp 8420 8639
* 8237 1
+ 8641 5
* 8034 313
= 8642 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8241 8648
imp 8649 89
imp 8425 8650
imp 8651 89
imp 8640 8652
imp 8653 89
s 7817
+ 8655 1
= 8656 5
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8654 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 3593
imp 8666 89
imp 8668 3607
imp 8669 89
imp 8667 8670
imp 8671 89
imp 355 8672
imp 2952 8673
all 8674
all 8675
imp 8676 4407
imp 8677 89
imp 8678 89
imp 2023 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 4535
imp 8637 8688
imp 8589 8689
all 8690
all 8691
all 8692
all 8693
all 8694
imp 8585 8695
imp 8582 8696
imp 8579 8697
imp 8364 8698
imp 8559 8699
imp 8554 8700
imp 8551 8701
all 8702
all 8703
all 8704
all 8705
all 8706
= 960 4298
imp 8708 89
all 8709
imp 8710 89
= 59 4303
imp 8712 89
all 8713
imp 8714 89
= 1 4298
imp 966 8716
imp 8715 8717
all 8718
imp 8719 89
imp 8711 8720
imp 8721 89
+ 4347 4347
s 8723
= 4295 8724
= 6909 4295
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
= 4345 4203
= 8 4303
imp 8732 89
all 8733
imp 8734 89
imp 8735 818
= 825 6166
imp 7336 8737
imp 8738 89
imp 8736 8739
imp 8740 89
imp 8741 89
imp 7331 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 729 8747
imp 5961 8748
all 8749
all 8750
imp 5961 4265
all 8752
all 8753
imp 5961 1996
all 8755
all 8756
= 2405 7007
imp 8758 89
all 8759
imp 8760 89
= 8426 0
imp 8762 206
= 246 8596
imp 8764 89
all 8765
imp 8766 89
v n33
= 7 8768
imp 8769 89
all 8770
imp 8771 89
* 8596 5
+ 8773 1
* 591 8426
= 8774 8775
imp 8776 89
imp 8772 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8767 8782
imp 8783 89
imp 8763 8784
imp 8785 89
imp 8786 3469
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 3448 8791
imp 499 8792
imp 4294 8793
all 8794
all 8795
all 8796
imp 8797 89
imp 4290 8798
imp 8799 89
imp 8800 89
imp 2023 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
* 8034 183
= 1 8810
imp 8590 8811
* 8426 1
+ 8813 5
* 8237 313
= 8814 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8430 8820
imp 8821 89
imp 8595 8822
imp 8823 89
imp 8812 8824
imp 8825 89
s 8034
+ 8827 1
= 8828 5
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 3593
imp 8838 89
imp 8840 3607
imp 8841 89
imp 8839 8842
imp 8843 89
imp 355 8844
imp 2952 8845
all 8846
all 8847
imp 8848 4407
imp 8849 89
imp 8850 89
imp 2023 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 4535
imp 8809 8860
imp 8761 8861
all 8862
all 8863
all 8864
all 8865
all 8866
imp 8757 8867
imp 8754 8868
imp 8751 8869
imp 8731 8870
imp 8730 8871
imp 8725 8872
imp 8722 8873
all 8874
all 8875
all 8876
all 8877
all 8878
all 8879
= 960 4303
imp 8881 89
all 8882
imp 8883 89
= 59 6166
imp 8885 89
all 8886
imp 8887 89
= 1 4303
imp 966 8889
imp 8888 8890
all 8891
imp 8892 89
imp 8884 8893
imp 8894 89
= 4298 4195
= 7052 4298
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
= 4295 4203
= 825 7007
imp 4244 8903
imp 8904 89
imp 4239 8905
imp 8906 89
imp 8907 89
imp 7634 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 729 8913
imp 4208 8914
all 8915
all 8916
= 8596 0
imp 8918 206
= 246 8768
imp 8920 89
all 8921
imp 8922 89
v n34
= 7 8924
imp 8925 89
all 8926
imp 8927 89
* 8768 5
+ 8929 1
* 591 8596
= 8930 8931
imp 8932 89
imp 8928 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8923 8938
imp 8939 89
imp 8919 8940
imp 8941 89
imp 8942 3469
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 3448 8947
imp 499 8948
imp 4294 8949
all 8950
all 8951
all 8952
imp 8953 89
imp 4290 8954
imp 8955 89
imp 8956 89
imp 2023 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
* 8237 183
= 1 8966
imp 8762 8967
* 8596 1
+ 8969 5
* 8426 313
= 8970 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8600 8976
imp 8977 89
imp 8767 8978
imp 8979 89
imp 8968 8980
imp 8981 89
imp 8982 4379
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 3593
imp 8987 89
imp 8989 3607
imp 8990 89
imp 8988 8991
imp 8992 89
imp 355 8993
imp 2952 8994
all 8995
all 8996
imp 8997 4407
imp 8998 89
imp 8999 89
imp 2023 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 4535
imp 8965 9009
imp 4275 9010
all 9011
all 9012
all 9013
all 9014
all 9015
imp 4271 9016
imp 4268 9017
imp 8917 9018
imp 8902 9019
imp 8901 9020
imp 8896 9021
imp 8895 9022
all 9023
all 9024
all 9025
all 9026
all 9027
all 9028
all 9029
= 960 6166
imp 9031 89
all 9032
imp 9033 89
= 59 7007
imp 9035 89
all 9036
imp 9037 89
= 1 6166
imp 966 9039
imp 9038 9040
all 9041
imp 9042 89
imp 9034 9043
imp 9044 89
= 4303 4195
= 7196 753
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 7570 4211
= 7863 4223
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 7277 9057
imp 9058 89
imp 7575 9059
imp 9060 89
imp 9052 9061
imp 9062 89
= 825 7151
imp 4244 9064
imp 9065 89
imp 4239 9066
imp 9067 89
imp 9068 89
imp 9063 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 729 9074
imp 4208 9075
all 9076
all 9077
= 8768 0
imp 9079 206
= 246 8924
imp 9081 89
all 9082
imp 9083 89
v n35
= 7 9085
imp 9086 89
all 9087
imp 9088 89
* 8924 5
+ 9090 1
= 9091 4310
imp 9092 89
imp 9089 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9084 9098
imp 9099 89
imp 9080 9100
imp 9101 89
imp 9102 3469
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 3448 9107
imp 499 9108
imp 4294 9109
all 9110
all 9111
all 9112
imp 9113 89
imp 4290 9114
imp 9115 89
imp 9116 89
imp 2023 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 8918 4349
* 8768 1
+ 9127 5
= 9128 4361
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 8772 9133
imp 9134 89
imp 8923 9135
imp 9136 89
imp 9126 9137
imp 9138 89
imp 9139 4379
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 3593
imp 9144 89
imp 9146 3607
imp 9147 89
imp 9145 9148
imp 9149 89
imp 355 9150
imp 2952 9151
all 9152
all 9153
imp 9154 4407
imp 9155 89
imp 9156 89
imp 2023 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 4535
imp 9125 9166
imp 4275 9167
all 9168
all 9169
all 9170
all 9171
all 9172
imp 4271 9173
imp 4268 9174
imp 9078 9175
imp 4204 9176
imp 9051 9177
imp 9046 9178
imp 9045 9179
all 9180
all 9181
all 9182
all 9183
all 9184
all 9185
all 9186
all 9187
spec 4559 3098 4713
spec 9188 3059 9189
spec 9030 2336 9190
spec 8880 2110 9191
spec 8707 549 9192
spec 8536 542 9193
spec 8346 394 9194
spec 8176 142 9195
spec 7966 127 9196
spec 7756 17 9197
mp 7480 9198 4713
mp 7465 9199 4713
mp 7462 9200 4713
mp 7456 9201 4713
mp 7454 9202 4713
mp 6280 9203 4713
mp 6271 9204 4713
spec 7408 2336 9205
spec 7262 753 9206
spec 7127 720 9207
spec 6982 5 9208
spec 6844 1 9209
spec 107 2336 4713
mp 6769 9210 9211
mp 6764 9212 4713
mp 6713 9213 4713
mp 5336 9214 4713
mp 4940 9215 4713
subst 5307 5 5308 6646 9216
subst 5258 5259 5260 5297 9217
mp 5199 5249 9218
mp 5167 5188 9219
mp 5090 5159 9220
* 959 753
+ 0 9222
+ 753 753
+ 9224 4143
= 9223 9225
imp 9226 89
all 9227
imp 9228 89
spec 5080 720 4713
* 959 720
+ 0 9231
* 959 0
+ 5117 9233
= 9232 9234
spec 9227 0 4713
= 9223 1
+ 9224 9233
= 1 9238
= 9238 1
+ 5117 0
add0 5117
law 9242
+ 9224 1
= 9238 9244
= 9233 1
+ 51 51
* 9247 0
mul0 9247
law 9249
* 1 0
= 9233 9251
= 1 9247
= 9247 1
+ 51 0
s 9255
= 9256 208
add0 51
law 9258
refl 9256
law 9260
subst 9257 9255 51 9259 9261
addS 51 0
law 9263
subst 9254 9256 959 9262 9264
refl 9247
law 9266
subst 9253 9247 959 9265 9267
refl 9233
law 9269
subst 9252 959 9247 9268 9270
subst 9246 9248 0 9250 9271
refl 9234
law 9273
subst 9245 9233 0 9272 9274
subst 9240 9241 5117 9243 9275
subst 9239 9234 5117 9276 9274
+ 0 5117
spec 3 5117 4713
= 9223 2
= 9222 1
* 9247 720
* 9247 753
= 9283 1
* 51 720
+ 9285 9285
* 51 753
+ 9287 9287
= 9288 1
+ 720 9285
+ 753 9287
= 9291 2589
spec 56 720 4713
refl 9290
law 9294
subst 9292 9285 720 9293 9295
+ 1 9287
= 9288 9297
refl 9286
law 9299
subst 9298 9285 720 9293 9300
subst 9289 9290 5117 9296 9301
* 9247 1
+ 55 55
= 9303 9304
+ 51 5
* 9306 1
+ 55 59
= 9307 9308
all 9309
spec 80 51 4713
spec 9310 51 9311
spec 9305 720 9312
subst 9284 9286 5117 9302 9313
* 1 753
= 9222 9315
refl 9231
law 9317
subst 9316 959 9247 9268 9318
subst 9281 9282 5117 9314 9319
refl 9232
law 9321
subst 9280 9231 5117 9320 9322
subst 9237 9278 5117 9279 9323
subst 9237 5117 9234 9277 9324
mp 9235 9236 9325
intro 9326
mp 9229 9230 9327
intro 9328
mp 5082 9221 9329
mp 5018 5074 9330
mp 5007 4713 9331
intro 9332
gen 9333
mp 4942 4998 9334
intro 9335
dne 9336
mp 4906 4713 9337
intro 9338
gen 9339
mp 4858 4897 9340
intro 9341
dne 9342
mp 4822 4713 9343
intro 9344
gen 9345
mp 4800 4713 9346
intro 9347
dne 9348
mp 4813 4713 9349
intro 9350
gen 9351
mp 4803 4804 9352
intro 9353
dne 9354
mp 4795 4713 9355
intro 9356
gen 9357
mp 4748 4713 9358
intro 9359
dne 9360
mp 4786 4713 9361
intro 9362
gen 9363
mp 4751 4777 9364
intro 9365
dne 9366
intro 9367
mp 4596 4713 4713
intro 9369
intro 9370
mp 4598 4713 9371
intro 9372
dne 9373
mp 4596 9368 9374
intro 9375
mp 4580 4713 4713
intro 9377
intro 9378
mp 4598 4713 9379
intro 9380
dne 9381
mp 4580 9376 9382
intro 9383
mp 4599 9384 4713
mp 4737 4713 9385
intro 9386
gen 9387
mp 4601 4713 9388
intro 9389
dne 9390
mp 4728 4713 9391
intro 9392
gen 9393
mp 4604 4719 9394
intro 9395
dne 9396
intro 9397
intro 9398
intro 9399
intro 9400
intro 9401
intro 9402
gen 9403
gen 9404
gen 9405
gen 9406
gen 9407
gen 9408
intro 9409
= 820 3098
imp 9411 89
all 9412
imp 9413 89
s 873
* 9415 5
s 9416
= 1878 9417
imp 9418 89
all 9419
imp 9420 89
* 1 9417
+ 9422 542
= 17 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9421 9428
imp 9429 89
s 2110
= 695 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 4328
all 9436
all 9437
all 9438
imp 9439 89
imp 9430 9440
imp 9441 89
imp 9442 89
imp 2023 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
= 184 2970
imp 9452 89
all 9453
imp 9454 89
imp 9455 4391
all 9456
all 9457
= 820 9417
imp 9459 89
all 9460
imp 9461 89
+ 9422 394
= 17 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 9462 9468
imp 9469 89
imp 9470 89
imp 9458 9471
imp 9472 89
imp 9473 89
imp 2023 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
= 592 9417
imp 9483 89
all 9484
imp 9485 89
+ 9422 142
= 17 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
= 7 3663
imp 9495 89
all 9496
imp 9497 89
imp 9498 4456
all 9499
imp 9500 89
imp 9494 9501
imp 9502 89
imp 9503 89
imp 2023 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
= 695 9417
imp 9513 89
all 9514
imp 9515 89
+ 9422 127
= 17 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9516 9522
imp 9523 89
imp 9498 4508
all 9525
imp 9526 89
imp 9524 9527
imp 9528 89
imp 9529 89
imp 2023 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 4533
imp 9512 9539
imp 9482 9540
imp 9451 9541
imp 9414 9542
all 9543
all 9544
all 9545
all 9546
imp 4542 9547
all 9548
= 2 3059
imp 9550 89
all 9551
imp 9552 89
= 1878 2010
imp 9554 89
all 9555
imp 9556 89
+ 2015 542
= 17 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 3526 6748
all 9566
all 9567
all 9568
imp 9569 89
imp 9565 9570
imp 9571 89
imp 9572 89
imp 2023 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 3569 6686
all 9582
all 9583
= 820 2010
imp 9585 89
all 9586
imp 9587 89
+ 2015 394
= 17 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 9588 9594
imp 9595 89
imp 9596 89
imp 9584 9597
imp 9598 89
imp 9599 89
imp 2023 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
= 592 2010
imp 9609 89
all 9610
imp 9611 89
+ 2015 142
= 17 9613
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9612 9618
imp 9619 89
imp 2027 2356
all 9621
imp 9622 89
imp 9620 9623
imp 9624 89
imp 9625 89
imp 2023 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 2027 3118
all 9635
imp 9636 89
imp 2251 9637
imp 9638 89
imp 9639 89
imp 2023 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 4533
imp 9634 9649
imp 9608 9650
imp 9581 9651
imp 9553 9652
all 9653
all 9654
all 9655
all 9656
ind 4542
+ 1522 394
+ 9659 4143
= 4720 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 2023 9570
imp 9668 89
imp 9669 89
imp 2023 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
= 874 2010
imp 9679 89
all 9680
imp 9681 89
+ 2015 549
= 17 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9682 9688
imp 9689 89
imp 3526 4328
all 9691
all 9692
all 9693
imp 9694 89
imp 9690 9695
imp 9696 89
imp 9697 89
imp 2023 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 2251 9695
imp 9707 89
imp 9708 89
imp 2023 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
= 142 1
imp 9717 9718
imp 9706 9719
imp 3526 6889
all 9721
all 9722
all 9723
imp 9724 89
imp 9620 9725
imp 9726 89
imp 9727 89
imp 2023 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 2251 9725
imp 9737 89
imp 9738 89
imp 2023 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 119
imp 9736 9748
all 9749
imp 2616 7032
all 9751
all 9752
all 9753
imp 9754 89
imp 2103 9755
imp 9756 89
imp 9757 89
imp 2023 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 3504 9755
imp 9767 89
imp 9768 89
imp 2023 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 119
imp 9766 9778
all 9779
all 9780
= 7157 3457
imp 9782 89
imp 7155 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 7150 9788
imp 9789 89
imp 7146 9790
imp 9791 89
imp 9792 3469
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 3448 9797
imp 499 9798
imp 2616 9799
all 9800
all 9801
all 9802
imp 9803 89
imp 2103 9804
imp 9805 89
imp 9806 89
imp 2023 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 3504 9804
imp 9816 89
imp 9817 89
imp 2023 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 119
imp 9815 9827
all 9828
all 9829
all 9830
spec 3521 3098 4713
spec 9831 3059 9832
spec 9781 0 9833
spec 9750 127 9834
spec 9720 0 9835
mp 9581 9836 4713
= 4309 3044
imp 9838 89
imp 4307 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 4302 9844
imp 9845 89
imp 4297 9846
imp 9847 89
imp 9848 3469
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 3448 9853
imp 499 9854
imp 3526 9855
all 9856
all 9857
all 9858
imp 9859 89
imp 2023 9860
imp 9861 89
imp 9862 89
imp 2023 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
spec 3564 3098 4713
spec 9871 3059 9872
mp 9678 9837 9873
refl 127
law 9875
subst 1447 127 0 9874 9876
+ 0 127
+ 9878 17
+ 9879 4143
= 4720 9880
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 3569 4391
all 9888
all 9889
imp 9890 3616
imp 9891 89
imp 9892 89
imp 2023 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 206
imp 6922 3570
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 3593
imp 9907 89
imp 9909 3607
imp 9910 89
imp 9908 9911
imp 9912 89
imp 355 9913
imp 3569 9914
all 9915
all 9916
imp 9917 3616
imp 9918 89
imp 9919 89
imp 2023 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 206
all 9929
imp 6863 844
= 7053 856
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 4307 9936
imp 9937 89
imp 6868 9938
imp 9939 89
imp 9931 9940
imp 9941 89
imp 9942 3570
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 3593
imp 9947 89
imp 9949 3607
imp 9950 89
imp 9948 9951
imp 9952 89
imp 355 9953
imp 3569 9954
all 9955
all 9956
imp 9957 3616
imp 9958 89
imp 9959 89
imp 2023 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 206
all 9969
all 9970
spec 3631 3098 4713
spec 9971 3059 9972
spec 9930 2336 9973
spec 9902 17 9974
mp 9608 9975 4713
refl 17
law 9977
subst 920 17 0 9976 9978
+ 9878 0
+ 9980 4143
= 5168 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 2027 4456
all 9989
imp 9990 89
imp 2251 9991
imp 9992 89
imp 9993 89
imp 2023 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 206
imp 6471 2061
imp 10004 89
imp 10005 89
imp 499 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 2027 10014
all 10015
imp 10016 89
imp 2251 10017
imp 10018 89
imp 10019 89
imp 2023 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 206
all 10029
spec 2279 394 4713
spec 10030 142 10031
spec 10003 5 10032
mp 9634 10033 4713
subst 940 5 0 10034 6639
+ 0 17
+ 10036 0
+ 10037 4143
= 5075 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 2027 4508
all 10046
imp 10047 89
imp 2251 10048
imp 10049 89
imp 10050 89
imp 2023 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 206
= 3188 1961
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 1959 10065
imp 10066 89
imp 10067 2061
imp 10068 89
imp 10069 89
imp 499 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 2027 10078
all 10079
imp 10080 89
imp 2251 10081
imp 10082 89
imp 10083 89
imp 2023 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 206
all 10093
spec 2279 549 4713
spec 10094 542 10095
spec 10060 1 10096
mp 9648 10097 4713
refl 1
law 10099
subst 967 1 0 10098 10100
+ 0 0
+ 10102 0
= 1 10103
= 10103 1
add0 0
law 10106
= 10103 5308
refl 10103
law 10109
subst 10108 10102 0 10107 10110
subst 10105 10102 0 10107 10111
subst 10104 10103 0 10112 10110
= 5168 5100
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
spec 1657 959 4713
spec 10120 0 10121
subst 5107 0 10103 10113 10122
subst 10045 0 1 10101 10123
subst 9988 0 5 10035 10124
subst 9887 0 17 9979 10125
subst 9667 0 127 9877 10126
intro 10127
intro 10128
intro 10129
intro 10130
intro 10131
gen 10132
gen 10133
gen 10134
gen 10135
mp 9657 9658 10136
* 3663 5
s 10138
= 695 10139
imp 10140 89
all 10141
imp 10142 89
* 1 10139
+ 10144 127
= 17 10145
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
imp 10143 10150
imp 10151 89
= 695 2336
imp 10153 89
all 10154
imp 10155 89
imp 10156 6889
all 10157
all 10158
all 10159
imp 10160 89
imp 10152 10161
imp 10162 89
imp 10163 89
imp 2023 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 2444 7032
all 10175
all 10176
all 10177
imp 10178 89
imp 709 10179
imp 10180 89
imp 10181 89
imp 2023 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
= 7157 3699
imp 10194 89
imp 7155 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 7150 10200
imp 10201 89
imp 7146 10202
imp 10203 89
imp 10204 3469
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 3448 10209
imp 499 10210
imp 2444 10211
all 10212
all 10213
all 10214
imp 10215 89
imp 709 10216
imp 10217 89
imp 10218 89
imp 2023 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
all 10230
spec 3738 3181 4713
spec 10231 3098 10232
spec 10193 142 10233
+ 542 127
+ 10235 394
+ 10236 4143
= 4720 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 7409 206
* 5478 5
+ 10246 1
* 5373 873
= 10247 10248
imp 10249 89
imp 5670 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 7416 10255
imp 10256 89
imp 10245 10257
imp 10258 89
imp 10259 89
all 10260
* 5478 3663
= 905 10262
imp 10263 89
imp 453 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 255 10269
imp 10270 89
imp 1166 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
* 3181 593
spec 1174 10277 4713
spec 10276 3188 10278
+ 549 142
+ 10280 542
+ 10281 4143
= 4729 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 3312 7227
all 10290
all 10291
* 9431 5
s 10293
= 695 10294
imp 10295 89
all 10296
imp 10297 89
* 1 10294
+ 10299 127
= 17 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10298 10305
imp 10306 89
imp 10307 89
imp 10292 10308
imp 10309 89
imp 10310 89
imp 2023 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 713 7349
all 10322
all 10323
imp 10324 3809
imp 10325 89
imp 10326 89
imp 2023 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 7634 3793
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 3593
imp 10343 89
imp 10345 3607
imp 10346 89
imp 10344 10347
imp 10348 89
imp 355 10349
imp 713 10350
all 10351
all 10352
imp 10353 3809
imp 10354 89
imp 10355 89
imp 2023 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
all 10367
imp 7570 3772
= 7863 3776
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 7277 10374
imp 10375 89
imp 7575 10376
imp 10377 89
imp 10369 10378
imp 10379 89
imp 10380 3793
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 3593
imp 10385 89
imp 10387 3607
imp 10388 89
imp 10386 10389
imp 10390 89
imp 355 10391
imp 713 10392
all 10393
all 10394
imp 10395 3809
imp 10396 89
imp 10397 89
imp 2023 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
all 10409
all 10410
spec 3887 5373 4713
spec 10411 3188 10412
spec 10368 3181 10413
spec 10338 542 10414
+ 720 394
+ 10416 549
+ 10417 4143
= 4778 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
* 3087 5
s 10426
= 592 10427
imp 10428 89
all 10429
imp 10430 89
* 1 10427
+ 10432 142
= 17 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10431 10438
imp 10439 89
imp 4220 7725
all 10441
imp 10442 89
imp 10440 10443
imp 10444 89
imp 10445 89
imp 2023 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
* 9431 2336
s 10455
= 7 10456
imp 10457 89
all 10458
imp 10459 89
* 1 10456
+ 10461 5
= 3059 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10460 10467
imp 10468 89
= 542 8
imp 10470 89
imp 10469 10471
imp 10472 89
imp 10473 89
imp 10454 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
s 9431
* 10482 5
s 10483
= 874 10484
imp 10485 89
all 10486
imp 10487 89
* 1 10484
+ 10489 549
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10488 10495
imp 10496 89
= 7 3070
imp 10498 89
all 10499
imp 10500 89
imp 10501 5813
all 10502
imp 10503 89
imp 10497 10504
imp 10505 89
imp 10506 89
imp 2023 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
= 695 3073
imp 10516 89
all 10517
imp 10518 89
+ 3078 127
= 17 10520
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 10519 10525
imp 10526 89
imp 3091 7385
all 10528
imp 10529 89
imp 10527 10530
imp 10531 89
imp 10532 89
imp 2023 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
= 592 4825
imp 10542 89
all 10543
imp 10544 89
+ 4830 142
= 17 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10545 10551
imp 10552 89
imp 4842 7934
all 10554
imp 10555 89
imp 10553 10556
imp 10557 89
imp 10558 89
imp 2023 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
* 3070 3059
s 10568
= 7 10569
imp 10570 89
all 10571
imp 10572 89
* 1 10569
+ 10574 5
= 3098 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10573 10580
imp 10581 89
imp 10582 2387
imp 10583 89
imp 10584 89
imp 10567 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10541 10593
imp 2300 7725
all 10595
imp 10596 89
imp 2296 10597
imp 10598 89
imp 10599 89
imp 2023 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
* 313 4347
s 10609
= 7 10610
imp 10611 89
all 10612
imp 10613 89
* 1 10610
+ 10615 5
= 4345 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 10614 10621
imp 10622 89
imp 10623 2061
imp 10624 89
imp 10625 89
imp 499 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 799 10634
all 10635
imp 10636 89
imp 2329 10637
imp 10638 89
imp 10639 89
imp 2023 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
* 591 3098
s 10649
= 7 10650
imp 10651 89
all 10652
imp 10653 89
* 1 10650
+ 10655 5
= 3181 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10654 10661
imp 10662 89
imp 10663 2387
imp 10664 89
imp 10665 89
imp 10648 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10608 10674
all 10675
= 4347 2196
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 2194 10681
imp 10682 89
imp 10683 2061
imp 10684 89
imp 10685 89
imp 499 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 2300 10694
all 10695
imp 10696 89
imp 2296 10697
imp 10698 89
imp 10699 89
imp 2023 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
= 4295 2338
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 2335 10713
imp 10714 89
imp 10715 2061
imp 10716 89
imp 10717 89
imp 499 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 799 10726
all 10727
imp 10728 89
imp 2329 10729
imp 10730 89
imp 10731 89
imp 2023 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
= 3188 2378
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 2376 10745
imp 10746 89
imp 10747 2387
imp 10748 89
imp 10749 89
imp 10740 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10708 10758
all 10759
all 10760
spec 2402 753 4713
spec 10761 720 10762
spec 10676 549 10763
spec 10594 142 10764
mp 10515 10765 4713
+ 753 542
+ 10767 720
+ 10768 4143
= 4787 10769
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
+ 2110 549
+ 10777 753
+ 10778 4143
= 4805 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
* 313 4295
s 10787
= 7 10788
imp 10789 89
all 10790
imp 10791 89
* 1 10788
+ 10793 5
= 4298 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
imp 10801 2061
imp 10802 89
imp 10803 89
imp 499 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 4926 10812
all 10813
imp 10814 89
imp 5322 10815
imp 10816 89
imp 10817 89
imp 2023 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
* 3087 3188
s 10827
= 7 10828
imp 10829 89
all 10830
imp 10831 89
* 1 10828
+ 10833 5
= 5373 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10832 10839
imp 10840 89
= 549 8
imp 10842 89
imp 10841 10843
imp 10844 89
imp 10845 89
imp 10826 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
s 3087
* 10854 5
s 10855
= 3788 10856
imp 10857 89
all 10858
imp 10859 89
* 1 10856
+ 10861 720
= 17 10862
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10860 10867
imp 10868 89
= 7 4823
imp 10870 89
all 10871
imp 10872 89
imp 10873 10634
all 10874
imp 10875 89
imp 10869 10876
imp 10877 89
imp 10878 89
imp 2023 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
s 4823
* 10888 5
s 10889
= 695 10890
imp 10891 89
all 10892
imp 10893 89
* 1 10890
+ 10895 127
= 17 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10894 10901
imp 10902 89
= 7 4907
imp 10904 89
all 10905
imp 10906 89
* 313 4345
s 10908
= 7 10909
imp 10910 89
all 10911
imp 10912 89
* 1 10909
+ 10914 5
= 4295 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10913 10920
imp 10921 89
imp 10922 2061
imp 10923 89
imp 10924 89
imp 499 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10907 10933
all 10934
imp 10935 89
imp 10903 10936
imp 10937 89
imp 10938 89
imp 2023 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
= 592 5412
imp 10948 89
all 10949
imp 10950 89
+ 5417 142
= 17 10952
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10951 10957
imp 10958 89
* 313 4298
s 10960
= 7 10961
imp 10962 89
all 10963
imp 10964 89
* 1 10961
+ 10966 5
= 4303 10967
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 10965 10972
imp 10973 89
imp 10974 2061
imp 10975 89
imp 10976 89
imp 499 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 5429 10985
all 10986
imp 10987 89
imp 10959 10988
imp 10989 89
imp 10990 89
imp 2023 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
* 4823 5373
s 11000
= 7 11001
imp 11002 89
all 11003
imp 11004 89
* 1 11001
+ 11006 5
= 5478 11007
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 11005 11012
imp 11013 89
imp 11014 2387
imp 11015 89
imp 11016 89
imp 10999 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 10947 11025
imp 2300 10812
all 11027
imp 11028 89
imp 2296 11029
imp 11030 89
imp 11031 89
imp 2023 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
* 313 4303
s 11041
= 7 11042
imp 11043 89
all 11044
imp 11045 89
* 1 11042
+ 11047 5
= 6166 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11046 11053
imp 11054 89
imp 11055 2061
imp 11056 89
imp 11057 89
imp 499 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 799 11066
all 11067
imp 11068 89
imp 2329 11069
imp 11070 89
imp 11071 89
imp 2023 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
* 591 5478
s 11081
= 7 11082
imp 11083 89
all 11084
imp 11085 89
* 1 11082
+ 11087 5
= 4347 11088
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 11086 11093
imp 11094 89
imp 11095 2387
imp 11096 89
imp 11097 89
imp 11080 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11040 11106
all 11107
= 4303 2196
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 2194 11113
imp 11114 89
imp 11115 2061
imp 11116 89
imp 11117 89
imp 499 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 2300 11126
all 11127
imp 11128 89
imp 2296 11129
imp 11130 89
imp 11131 89
imp 2023 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
= 7007 2338
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 2335 11145
imp 11146 89
imp 11147 2061
imp 11148 89
imp 11149 89
imp 499 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 799 11158
all 11159
imp 11160 89
imp 2329 11161
imp 11162 89
imp 11163 89
imp 2023 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
= 4345 2378
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 2376 11177
imp 11178 89
imp 11179 2387
imp 11180 89
imp 11181 89
imp 11172 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11140 11190
all 11191
all 11192
spec 2402 3098 4713
spec 11193 3059 11194
spec 11108 753 11195
spec 11026 394 11196
mp 10887 11197 4713
+ 2336 720
+ 11199 2110
+ 11200 4143
= 4814 11201
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
+ 3059 753
+ 11209 2336
+ 11210 4143
= 4898 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
* 4823 4347
s 11219
= 7 11220
imp 11221 89
all 11222
imp 11223 89
* 1 11220
+ 11225 5
= 4345 11226
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11224 11231
imp 11232 89
imp 11233 210
imp 11234 89
imp 11235 89
all 11236
= 6714 4295
imp 11238 89
all 11239
imp 11240 89
= 6775 4298
imp 11242 89
all 11243
imp 11244 89
* 4907 4345
s 11246
= 7 11247
imp 11248 89
all 11249
imp 11250 89
* 1 11247
+ 11252 5
= 4295 11253
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 11251 11258
imp 11259 89
imp 11260 210
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11014 11265
imp 11245 11266
* 183 5478
s 11268
= 7 11269
imp 11270 89
all 11271
imp 11272 89
* 1 11269
+ 11274 5
= 4347 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11273 11280
imp 11281 89
imp 10801 210
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11282 11287
imp 6056 11288
all 11289
spec 11290 2336 4713
spec 11267 1 11291
mp 11241 11292 4713
mp 10841 11293 4713
+ 3098 2110
+ 11295 3059
+ 11296 4143
= 4999 11297
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
* 4303 4823
= 1 11305
imp 7145 11306
* 6166 4907
= 7319 11308
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
imp 7011 11313
imp 11314 89
imp 7150 11315
imp 11316 89
imp 11307 11317
imp 11318 89
imp 11319 7337
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
+ 17 2336
+ 11326 3098
+ 11327 4143
= 5030 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
+ 549 542
= 1 3059
s 5266
+ 11338 1
s 5410
* 11340 5
s 11341
= 11339 11342
imp 11343 89
all 11344
imp 11345 89
* 1 11342
+ 11347 5266
= 17 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11346 11353
imp 11354 89
= 695 4373
imp 11356 89
all 11357
imp 11358 89
imp 11359 8262
all 11360
all 11361
all 11362
imp 11363 89
imp 11355 11364
imp 11365 89
imp 11366 89
imp 2023 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
= 6850 11342
imp 11376 89
all 11377
imp 11378 89
+ 11347 3181
= 17 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 11379 11385
imp 11386 89
imp 11387 11364
imp 11388 89
imp 11389 89
imp 2023 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
s 5530
* 11399 5
s 11400
= 6988 11401
imp 11402 89
all 11403
imp 11404 89
* 1 11401
+ 11406 3188
= 17 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 11405 11412
imp 11413 89
= 695 5868
imp 11415 89
all 11416
imp 11417 89
imp 11418 8451
all 11419
all 11420
all 11421
imp 11422 89
imp 11414 11423
imp 11424 89
imp 11425 89
imp 2023 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
= 695 11401
imp 11435 89
all 11436
imp 11437 89
+ 11406 127
= 17 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11438 11444
imp 11445 89
imp 11446 11423
imp 11447 89
imp 11448 89
imp 2023 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
= 3059 1
imp 11457 11458
imp 11434 11459
s 5651
* 11461 5
s 11462
= 592 11463
imp 11464 89
all 11465
imp 11466 89
* 1 11463
+ 11468 142
= 17 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11467 11474
imp 11475 89
= 695 5976
imp 11477 89
all 11478
imp 11479 89
imp 11480 8621
all 11481
all 11482
all 11483
imp 11484 89
imp 11476 11485
imp 11486 89
imp 11487 89
imp 2023 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
= 695 11463
imp 11497 89
all 11498
imp 11499 89
+ 11468 127
= 17 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 11508 11485
imp 11509 89
imp 11510 89
imp 2023 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 119
imp 11496 11520
all 11521
imp 2616 8793
all 11523
all 11524
all 11525
imp 11526 89
imp 2103 11527
imp 11528 89
imp 11529 89
imp 2023 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 3504 11527
imp 11539 89
imp 11540 89
imp 2023 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11549 119
imp 11538 11550
all 11551
all 11552
= 8930 3457
imp 11554 89
imp 8928 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 8923 11560
imp 11561 89
imp 8919 11562
imp 11563 89
imp 11564 3469
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 3448 11569
imp 499 11570
imp 2616 11571
all 11572
all 11573
all 11574
imp 11575 89
imp 2103 11576
imp 11577 89
imp 11578 89
imp 2023 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 3504 11576
imp 11588 89
imp 11589 89
imp 2023 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 119
imp 11587 11599
all 11600
all 11601
all 11602
spec 3521 4303 4713
spec 11603 4298 11604
spec 11553 3087 11605
spec 11522 2336 11606
spec 11460 11336 11607
mp 11398 11608 4713
* 4907 6166
= 7157 11610
imp 11611 89
imp 7155 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 7150 11617
imp 11618 89
imp 7146 11619
imp 11620 89
+ 720 549
= 11622 2618
imp 11623 89
imp 11621 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
+ 9431 1
= 11630 5412
imp 11631 89
all 11632
imp 11633 89
+ 5417 2110
= 17 11635
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
imp 11634 11640
imp 11641 89
imp 5609 8262
all 11643
all 11644
all 11645
imp 11646 89
imp 11642 11647
imp 11648 89
imp 11649 89
imp 2023 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
= 4240 5532
imp 11659 89
all 11660
imp 11661 89
+ 5537 2336
= 17 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11662 11668
imp 11669 89
imp 5724 8451
all 11671
all 11672
all 11673
imp 11674 89
imp 11670 11675
imp 11676 89
imp 11677 89
imp 2023 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
* 5410 7007
= 7279 11687
imp 11688 89
imp 7277 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 7272 11694
imp 11695 89
imp 7268 11696
imp 11697 89
= 5 2589
imp 11699 89
imp 11698 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 11457
imp 11686 11706
imp 5842 8621
all 11708
all 11709
all 11710
imp 11711 89
imp 5666 11712
imp 11713 89
imp 11714 89
imp 2023 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
* 5530 7151
= 7582 11724
imp 11725 89
imp 7580 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 7575 11731
imp 11732 89
imp 7571 11733
imp 11734 89
imp 11735 3469
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 11519
imp 11723 11741
all 11742
imp 3667 8793
all 11744
all 11745
all 11746
imp 11747 89
imp 3662 11748
imp 11749 89
imp 11750 89
imp 2023 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 7840 11759
imp 11538 11760
all 11761
all 11762
= 8040 2371
imp 11764 89
imp 8038 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 8033 11770
imp 11771 89
imp 8029 11772
imp 11773 89
imp 11774 3469
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 3667 11571
all 11780
all 11781
all 11782
imp 11783 89
imp 3662 11784
imp 11785 89
imp 11786 89
imp 2023 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11779 11795
imp 11587 11796
all 11797
all 11798
all 11799
spec 3689 4303 4713
spec 11800 4298 11801
spec 11763 3059 11802
spec 11743 549 11803
spec 11707 11336 11804
mp 11658 11805 4713
imp 7001 788
* 6166 549
+ 11808 1
* 4823 4303
= 11809 11810
imp 11811 89
imp 7011 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 7006 11817
imp 11818 89
imp 11807 11819
imp 11820 89
= 11336 11336
imp 11822 89
imp 11821 11823
imp 11824 89
spec 11627 542 4713
imp 7145 1846
* 7007 720
+ 11828 1
= 11829 5
imp 11830 89
imp 7155 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 7150 11836
imp 11837 89
imp 11827 11838
imp 11839 89
* 4298 3087
* 3087 4298
= 11305 1
* 3059 4298
+ 11844 4298
= 1 11810
= 11810 1
+ 51 3059
* 11848 4298
+ 51 3098
* 11850 4303
= 11851 1
+ 4298 11844
+ 4303 1
+ 1 4303
= 11854 11855
spec 15 4298 4713
spec 11856 11844 11857
* 51 4298
+ 11859 11844
* 51 4303
* 3098 4303
+ 11861 11862
+ 1 11862
= 11863 11864
spec 56 4298 4713
refl 11860
law 11867
subst 11865 11859 4298 11866 11868
* 11850 1
+ 55 4221
= 11870 11871
spec 9310 3059 9311
spec 11872 4298 11873
subst 11852 11860 11853 11869 11874
subst 11852 11853 11845 11858 11875
* 1 4303
= 11810 11877
= 4823 1
+ 3059 51
+ 1 3098
= 6770 11881
spec 15 3059 4713
spec 11882 51 11883
+ 3098 51
= 1 11885
= 11885 1
+ 3059 0
s 11888
+ 3098 0
s 11890
= 11891 208
add0 3059
law 11893
refl 11889
law 11895
subst 11892 11888 3059 11894 11896
addS 3059 0
law 11898
subst 11887 11889 3087 11897 11899
refl 11880
law 11901
subst 11886 11880 3087 11900 11902
subst 11879 11880 11848 11884 11903
refl 11842
law 11905
subst 11878 3087 11848 11904 11906
subst 11847 11849 11845 11876 11907
subst 11846 11842 11845 11908 11906
* 4298 11848
* 4303 11850
= 11911 1
* 4298 51
* 4298 3059
+ 11913 11914
* 4303 51
* 4303 3098
+ 11916 11917
= 11918 1
+ 4298 11914
+ 4303 11917
= 11921 11854
= 7052 11877
spec 66 4298 4713
spec 11923 3059 11924
refl 11920
law 11926
subst 11922 11914 11844 11925 11927
+ 1 11917
= 11918 11929
spec 53 4298 4713
refl 11915
law 11932
subst 11930 11913 4298 11931 11933
subst 11919 11920 11853 11928 11934
* 4303 246
+ 11916 7052
= 11936 11937
* 6166 8
+ 7012 7196
= 11939 11940
all 11941
spec 74 4298 4713
spec 11942 51 11943
spec 11938 3059 11944
subst 11912 11915 11853 11935 11945
subst 11912 11853 11845 11858 11946
= 11305 7052
refl 11841
law 11949
subst 11948 3087 11848 11904 11950
subst 11843 11910 11845 11947 11951
subst 11843 11845 11842 11909 11952
subst 11840 11841 11842 11953 4713
mp 11821 4713 11954
refl 11336
law 11956
mp 11822 11955 11957
intro 11958
mp 11825 11826 11959
intro 11960
mp 11629 11806 11961
mp 11375 11609 11962
refl 2336
law 11964
subst 11337 2336 11336 11963 11965
+ 5266 2336
+ 11967 17
+ 11968 4143
= 5030 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
= 1 2336
= 2110 593
imp 11324 11978
= 2110 394
imp 11325 11980
imp 11981 89
imp 11979 11982
= 184 5651
imp 11984 89
all 11985
imp 11986 89
imp 11987 8314
all 11988
all 11989
= 6775 11342
imp 11991 89
all 11992
imp 11993 89
+ 11347 3098
= 17 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11994 12000
imp 12001 89
imp 12002 89
imp 11990 12003
imp 12004 89
imp 12005 89
imp 2023 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 5486 8314
all 12015
all 12016
= 3788 5412
imp 12018 89
all 12019
imp 12020 89
+ 5417 720
= 17 12022
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 12021 12027
imp 12028 89
imp 12029 89
imp 12017 12030
imp 12031 89
imp 12032 89
imp 2023 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 5613 8503
all 12042
all 12043
= 3906 5532
imp 12045 89
all 12046
imp 12047 89
+ 5537 753
= 17 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12048 12054
imp 12055 89
imp 12056 89
imp 12044 12057
imp 12058 89
imp 12059 89
imp 2023 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
= 184 4373
imp 12069 89
all 12070
imp 12071 89
imp 12072 8503
all 12073
all 12074
imp 11446 89
imp 12075 12076
imp 12077 89
imp 12078 89
imp 2023 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
= 1 11308
imp 7267 12088
* 7007 5410
= 7622 12090
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 7155 12095
imp 12096 89
imp 7272 12097
imp 12098 89
imp 12089 12099
imp 12100 89
imp 12101 7641
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
= 1 1877
imp 12106 12107
imp 12106 89
imp 12109 1781
imp 12110 89
imp 12108 12111
imp 12112 89
imp 12087 12113
imp 12068 12114
imp 5728 8673
all 12116
all 12117
imp 5666 89
imp 12118 12119
imp 12120 89
imp 12121 89
imp 2023 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
= 184 5868
imp 12131 89
all 12132
imp 12133 89
imp 12134 8673
all 12135
all 12136
imp 11508 89
imp 12137 12138
imp 12139 89
imp 12140 89
imp 2023 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
= 1 12090
imp 7570 12150
* 7151 5530
= 7863 12152
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 7277 12157
imp 12158 89
imp 7575 12159
imp 12160 89
imp 12151 12161
imp 12162 89
imp 12163 7882
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 818
imp 12168 89
imp 12170 967
imp 12171 89
imp 12169 12172
imp 12173 89
imp 12149 12174
imp 12130 12175
all 12176
imp 2863 8845
all 12178
all 12179
imp 12180 3963
imp 12181 89
imp 12182 89
imp 2023 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 3986 8845
all 12192
all 12193
imp 12194 3990
imp 12195 89
imp 12196 89
imp 2023 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
= 1 7864
imp 7811 12206
* 7273 591
= 8080 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 7580 12213
imp 12214 89
imp 7816 12215
imp 12216 89
imp 12207 12217
imp 12218 89
imp 12219 8099
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 818
imp 12224 89
imp 12226 967
imp 12227 89
imp 12225 12228
imp 12229 89
imp 12205 12230
imp 12191 12231
all 12232
all 12233
imp 8982 3911
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 3593
imp 12239 89
imp 12241 3607
imp 12242 89
imp 12240 12243
imp 12244 89
imp 355 12245
imp 2863 12246
all 12247
all 12248
imp 12249 3963
imp 12250 89
imp 12251 89
imp 2023 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 3986 12246
all 12261
all 12262
imp 12263 3990
imp 12264 89
imp 12265 89
imp 2023 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
= 1 8081
imp 8028 12275
* 7576 591
= 8283 12277
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 7821 12282
imp 12283 89
imp 8033 12284
imp 12285 89
imp 12276 12286
imp 12287 89
imp 12288 3939
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12293 818
imp 12293 89
imp 12295 967
imp 12296 89
imp 12294 12297
imp 12298 89
imp 12274 12299
imp 12260 12300
all 12301
all 12302
all 12303
imp 8918 3890
= 9128 3894
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 8772 12310
imp 12311 89
imp 8923 12312
imp 12313 89
imp 12305 12314
imp 12315 89
imp 12316 3911
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 3593
imp 12321 89
imp 12323 3607
imp 12324 89
imp 12322 12325
imp 12326 89
imp 355 12327
imp 2863 12328
all 12329
all 12330
imp 12331 3963
imp 12332 89
imp 12333 89
imp 2023 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 3986 12328
all 12343
all 12344
imp 12345 3990
imp 12346 89
imp 12347 89
imp 2023 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 8231 1800
= 8472 1802
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 8038 12362
imp 12363 89
imp 8236 12364
imp 12365 89
imp 12357 12366
imp 12367 89
imp 12368 3939
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 818
imp 12373 89
imp 12375 967
imp 12376 89
imp 12374 12377
imp 12378 89
imp 12356 12379
imp 12342 12380
all 12381
all 12382
all 12383
all 12384
spec 4013 4303 4713
spec 12385 4298 12386
spec 12304 4295 12387
spec 12234 3059 12388
spec 12177 394 12389
spec 12115 2110 12390
mp 12041 12391 4713
mp 12014 12392 4713
mp 11981 4713 4713
intro 12394
intro 12395
mp 11983 12393 12396
intro 12397
dne 12398
mp 11325 12399 4713
refl 2110
law 12401
subst 11977 2110 394 12400 12402
+ 11967 720
+ 12404 4143
= 5168 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
refl 753
law 12413
subst 4187 753 2145 4713 12414
+ 11336 4139
+ 5266 17
+ 12417 720
+ 12418 4143
= 12416 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
= 1 753
refl 720
law 12428
subst 12427 720 18 4713 12429
+ 549 17
+ 12431 4139
+ 394 142
+ 5266 12433
+ 12434 720
+ 12435 4143
= 12432 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
* 4823 3181
s 12444
= 592 12445
imp 12446 89
all 12447
imp 12448 89
* 1 12445
+ 12450 142
= 3188 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12449 12456
imp 12457 89
= 6850 4303
imp 12459 89
all 12460
imp 12461 89
* 4907 3188
s 12463
= 7 12464
imp 12465 89
all 12466
imp 12467 89
* 1 12464
+ 12469 5
= 5373 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12468 12475
imp 12476 89
= 1 4823
imp 12477 12478
imp 12462 12479
* 183 5373
s 12481
= 7 12482
imp 12483 89
all 12484
imp 12485 89
* 1 12482
+ 12487 5
= 5478 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 12486 12493
imp 12494 89
imp 12495 818
imp 6174 12496
all 12497
spec 12498 3059 4713
spec 12480 127 12499
mp 11245 12500 4713
mp 12458 12501 4713
subst 1447 127 3087 12502 9876
+ 549 5410
+ 12504 4139
+ 5266 4524
+ 12506 720
+ 12507 4143
= 12505 12508
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
subst 940 5 208 4713 6639
= 12505 5100
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
+ 12431 394
+ 542 208
+ 12524 12525
+ 17 208
+ 11336 12527
+ 12528 394
+ 720 127
+ 12530 542
+ 549 6
+ 12531 12532
= 12533 1
+ 542 549
+ 394 12535
+ 17 12536
+ 1 12537
+ 51 12538
+ 127 6
+ 11622 12540
+ 12541 542
= 1 12542
= 12542 1
+ 17 12535
+ 1 12545
+ 51 12546
+ 12547 394
+ 549 720
+ 127 12549
+ 5 12550
+ 51 12551
+ 12552 542
= 12553 1
+ 12546 394
+ 51 12555
+ 12551 542
+ 51 12557
= 12558 246
= 12557 1
+ 12545 394
+ 1 12561
+ 12550 542
+ 5 12563
= 12564 8
= 12563 1
+ 12535 394
+ 17 12567
+ 12549 542
+ 127 12569
= 12570 128
= 12569 1
+ 394 549
+ 542 12573
+ 549 2558
+ 542 2446
= 12575 12576
+ 720 8
+ 5 2618
= 12578 12579
all 12580
spec 34 542 4713
spec 12581 394 12582
spec 12577 549 12583
+ 549 394
+ 542 12585
+ 720 542
+ 549 12587
= 12588 2446
+ 1 720
= 2618 12590
spec 15 549 4713
spec 12591 394 12592
refl 12586
law 12594
subst 12589 12585 12573 12593 12595
+ 12549 1
+ 549 2618
= 12597 12598
+ 720 5
+ 12600 1
= 12601 12578
all 12602
spec 23 542 4713
spec 12603 549 12604
spec 12599 394 12605
subst 12572 12586 12574 12596 12606
subst 12572 12574 12536 12584 12607
refl 12568
law 12609
subst 12571 12567 12536 12608 12610
+ 12550 1
+ 127 12597
= 12612 12613
+ 142 5
+ 12615 1
+ 142 8
= 12616 12617
all 12618
spec 23 17 4713
spec 12619 12535 12620
spec 12614 394 12621
subst 12566 12568 12537 12611 12622
refl 12562
law 12624
subst 12565 12561 12537 12623 12625
+ 12551 1
+ 5 12612
= 12627 12628
spec 22 12545 5287
spec 12629 394 12630
subst 12560 12562 12538 12626 12631
refl 12556
law 12633
subst 12559 12555 12538 12632 12634
+ 12552 1
+ 51 12627
= 12636 12637
+ 9306 1
+ 51 8
= 12639 12640
all 12641
spec 23 51 4713
spec 12642 12546 12643
spec 12638 394 12644
subst 12554 12556 12539 12635 12645
+ 1 542
= 12542 12647
= 12541 1
+ 51 42
+ 12535 12650
+ 51 1568
+ 12549 12652
= 12653 1
+ 17 549
+ 1 12655
+ 51 12656
+ 542 12657
+ 127 720
+ 5 12659
+ 51 12660
+ 549 12661
= 12662 1
+ 542 12656
+ 51 12664
+ 549 12660
+ 51 12666
= 12667 246
= 12666 1
+ 542 12655
+ 1 12670
+ 549 12659
+ 5 12672
= 12673 8
+ 549 128
+ 127 2446
= 12675 12676
spec 12581 17 12582
spec 12677 549 12678
refl 12671
law 12680
subst 12674 12670 12545 12679 12681
+ 549 8
+ 5 2446
= 12683 12684
spec 12581 1 12582
spec 12685 12655 12686
subst 12669 12671 12546 12682 12687
refl 12665
law 12689
subst 12668 12664 12546 12688 12690
+ 549 246
+ 51 2446
= 12692 12693
spec 12581 51 12582
spec 12694 12656 12695
subst 12663 12665 12547 12691 12696
+ 549 12650
+ 542 12698
+ 720 12652
+ 549 12700
= 12701 2446
= 12700 1
+ 549 42
+ 51 12704
+ 720 1568
+ 51 12706
= 12707 246
= 12706 1
+ 1 12431
+ 5 12530
= 12711 8
spec 12591 17 12592
refl 12710
law 12714
subst 12712 12431 12655 12713 12715
+ 753 8
+ 5 2589
= 12717 12718
all 12719
spec 34 549 4713
spec 12720 1 12721
spec 12580 17 12722
subst 12709 12710 12656 12716 12723
refl 12705
law 12725
subst 12708 12704 12656 12724 12726
+ 720 246
+ 51 2618
= 12728 12729
spec 12720 51 12721
spec 12730 42 12731
subst 12703 12705 12657 12727 12732
refl 12699
law 12734
subst 12702 12698 12657 12733 12735
spec 12599 12650 12605
subst 12654 12699 12658 12736 12737
subst 12654 12658 12547 12697 12738
+ 12535 12527
+ 12549 12540
= 12741 12597
= 12540 1
+ 17 246
+ 127 9306
= 12745 1
+ 51 25
+ 51 150
= 12748 246
+ 1 127
= 128 12750
spec 15 17 4713
spec 12751 1 12752
refl 12747
law 12754
subst 12749 25 42 12753 12755
+ 127 246
+ 51 128
= 12757 12758
+ 5 143
= 12617 12760
all 12761
spec 34 17 4713
spec 12762 51 12763
spec 12759 1 12764
subst 12746 12747 12650 12756 12765
= 12540 128
+ 1 51
spec 15 1 4713
spec 14 51 12769
+ 5 51
= 1 12771
= 12771 1
s 5308
s 5309
= 12775 208
refl 12774
law 12777
subst 12776 5308 1 6642 12778
addS 1 0
law 12780
subst 12773 12774 208 12779 12781
refl 12768
law 12783
subst 12772 12768 208 12782 12784
subst 2719 12768 246 12770 12785
refl 12527
law 12787
subst 12767 208 246 12786 12788
subst 12743 12744 12650 12766 12789
refl 12740
law 12791
subst 12742 12527 12650 12790 12792
+ 1 12540
= 12541 12794
spec 12591 542 12592
refl 12528
law 12797
subst 12795 11336 12535 12796 12798
subst 12649 12740 12651 12793 12799
subst 12649 12651 12547 12739 12800
refl 12529
law 12802
subst 12648 12528 12547 12801 12803
subst 12544 12548 12539 12646 12804
subst 12543 12529 12539 12805 12803
+ 17 12573
+ 51 12647
+ 12807 12808
+ 542 720
+ 127 12810
+ 5 549
+ 51 12812
+ 12811 12813
= 12814 1
+ 1 12536
+ 51 12816
+ 17 12817
+ 542 12549
+ 5 12819
+ 51 12820
+ 127 12821
= 12822 1
+ 17 12816
+ 51 12824
+ 127 12820
+ 51 12826
= 12827 246
+ 127 8
+ 5 128
= 12829 12830
spec 12762 1 12763
spec 12831 12536 12832
refl 12825
law 12834
subst 12828 12824 12538 12833 12835
spec 12759 12816 12764
subst 12823 12825 12539 12836 12837
+ 12573 12808
+ 17 12839
+ 12810 12813
+ 127 12841
= 12842 128
= 12841 1
+ 1 12535
+ 51 12845
+ 394 12846
+ 5 12549
+ 51 12848
+ 542 12849
= 12850 1
+ 394 12845
+ 51 12852
+ 542 12848
+ 51 12854
= 12855 246
+ 542 8
+ 5 2558
= 12857 12858
all 12685
spec 34 394 4713
spec 12860 1 12861
spec 12859 12535 12862
refl 12853
law 12864
subst 12856 12852 12816 12863 12865
+ 542 246
+ 51 2558
= 12867 12868
spec 12860 51 12861
spec 12869 12845 12870
subst 12851 12853 12817 12866 12871
+ 549 12808
+ 394 12873
+ 720 12813
+ 542 12875
= 12876 2558
= 12875 1
+ 549 12647
+ 51 12879
+ 720 12812
+ 51 12881
= 12882 246
= 12881 1
+ 1 11336
+ 5 11622
= 12886 8
refl 12885
law 12888
subst 12887 11336 12535 12796 12889
spec 12580 542 12722
subst 12884 12885 12845 12890 12891
refl 12880
law 12893
subst 12883 12879 12845 12892 12894
spec 12730 12647 12731
subst 12878 12880 12846 12895 12896
refl 12874
law 12898
subst 12877 12873 12846 12897 12899
+ 12810 1
+ 542 2618
= 12901 12902
+ 549 5
+ 12904 1
= 12905 12683
all 12906
spec 23 394 4713
spec 12907 549 12908
spec 12903 12808 12909
subst 12844 12874 12847 12900 12910
subst 12844 12847 12817 12872 12911
refl 12840
law 12913
subst 12843 12839 12817 12912 12914
+ 12811 1
+ 127 12901
= 12916 12917
spec 12619 12573 12620
spec 12918 12808 12919
subst 12815 12840 12818 12915 12920
subst 12815 12818 12539 12838 12921
+ 12807 12525
+ 12811 12532
= 12924 12916
= 12532 1
+ 549 9306
= 12927 1
+ 51 12904
= 12929 246
+ 1 549
= 2446 12931
spec 15 542 4713
spec 12932 1 12933
refl 12868
law 12935
subst 12930 2558 12647 12934 12936
spec 12694 1 12695
subst 12928 12868 12808 12937 12938
= 12532 2446
refl 12525
law 12941
subst 12940 208 246 12786 12942
subst 12926 12867 12808 12939 12943
refl 12923
law 12945
subst 12925 12525 12808 12944 12946
+ 1 12532
= 12533 12948
= 12531 1
+ 12655 394
+ 12659 542
= 12952 1
+ 17 12585
+ 127 12587
= 12955 128
refl 12954
law 12957
subst 12956 12585 12573 12593 12958
+ 12659 1
+ 127 2618
= 12960 12961
spec 12619 549 12620
spec 12962 394 12963
subst 12953 12954 12807 12959 12964
= 12531 12647
refl 12524
law 12967
subst 12966 12431 12655 12713 12968
subst 12950 12951 12807 12965 12969
refl 12526
law 12971
subst 12949 12524 12807 12970 12972
subst 12534 12923 12809 12947 12973
subst 12534 12809 12539 12922 12974
subst 12534 12539 12529 12806 12975
+ 2110 394
+ 12977 720
+ 753 313
+ 12978 12979
+ 12980 4143
= 5168 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
+ 142 3087
refl 12989
law 12990
+ 4907 4139
+ 720 183
+ 12993 4143
= 12992 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
+ 753 142
+ 13002 549
+ 13003 4143
= 4778 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
+ 12978 4143
= 4787 13012
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
+ 5410 4139
= 13020 5100
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
+ 12978 17
+ 13028 4143
= 12505 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13027 13036
imp 13019 13037
+ 2336 542
+ 13039 753
+ 13040 4143
= 4805 13041
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
+ 12530 4139
+ 13040 17
+ 13050 4143
= 13049 13051
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 5133 13058
imp 13048 13059
all 13060
= 4814 4730
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
+ 753 127
+ 13069 4139
+ 148 4143
= 13070 13071
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 5133 13078
imp 13068 13079
all 13080
all 13081
+ 1746 4139
= 13083 13071
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 5133 13090
imp 4737 13091
all 13092
all 13093
all 13094
spec 1761 959 4713
spec 13095 142 13096
spec 13082 12524 13097
spec 13061 3087 13098
spec 13038 12525 13099
imp 5425 10988
imp 13101 89
imp 13102 89
imp 2023 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
= 874 5412
imp 13112 89
all 13113
imp 13114 89
+ 5417 549
= 17 13116
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 13115 13121
imp 13122 89
imp 5429 10933
all 13124
imp 13125 89
imp 13123 13126
imp 13127 89
imp 13128 89
imp 2023 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
= 6770 4298
imp 13138 89
all 13139
imp 13140 89
= 6845 4303
imp 13142 89
all 13143
imp 13144 89
= 3788 5532
imp 13146 89
all 13147
imp 13148 89
+ 5537 720
= 17 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13149 13155
imp 13156 89
imp 5549 10812
all 13158
imp 13159 89
imp 13157 13160
imp 13161 89
imp 13162 89
imp 2023 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 5549 11066
all 13172
imp 13173 89
imp 5575 13174
imp 13175 89
imp 13176 89
imp 2023 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
+ 2110 17
+ 13186 720
+ 13187 4143
= 4787 13188
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13185 13195
imp 13171 13196
imp 12068 13197
imp 11686 13198
imp 13145 13199
= 6983 6166
imp 13201 89
all 13202
imp 13203 89
= 6714 5653
imp 13205 89
all 13206
imp 13207 89
+ 5658 3059
= 17 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13208 13214
imp 13215 89
imp 13216 11712
imp 13217 89
imp 13218 89
imp 2023 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
= 11630 5653
imp 13228 89
all 13229
imp 13230 89
+ 5658 2110
= 17 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13231 13237
imp 13238 89
imp 13239 89
imp 12118 13240
imp 13241 89
imp 13242 89
imp 2023 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 5670 10985
all 13252
imp 13253 89
imp 5666 13254
imp 13255 89
imp 13256 89
imp 2023 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
* 313 6166
s 13266
= 7 13267
imp 13268 89
all 13269
imp 13270 89
* 1 13267
+ 13272 5
= 7007 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 13271 13278
imp 13279 89
imp 13280 2061
imp 13281 89
imp 13282 89
imp 499 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 5670 13291
all 13292
imp 13293 89
imp 5696 13294
imp 13295 89
imp 13296 89
imp 2023 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
+ 5021 753
+ 13306 4143
= 4523 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13305 13314
imp 13265 13315
imp 13251 13316
imp 13227 13317
imp 13204 13318
all 13319
= 7128 7007
imp 13321 89
all 13322
imp 13323 89
= 6775 5744
imp 13325 89
all 13326
imp 13327 89
+ 5749 3098
= 17 13329
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 13328 13334
imp 13335 89
imp 5957 8793
all 13337
all 13338
all 13339
imp 13340 89
imp 13336 13341
imp 13342 89
imp 13343 89
imp 2023 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 5846 8845
all 13353
all 13354
imp 13355 7243
imp 13356 89
imp 13357 89
imp 2023 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 5761 11066
all 13367
imp 13368 89
imp 5757 13369
imp 13370 89
imp 13371 89
imp 2023 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
* 313 7007
s 13381
= 7 13382
imp 13383 89
all 13384
imp 13385 89
* 1 13382
+ 13387 5
= 7151 13388
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13386 13393
imp 13394 89
imp 13395 2061
imp 13396 89
imp 13397 89
imp 499 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 5761 13406
all 13407
imp 13408 89
imp 5787 13409
imp 13410 89
imp 13411 89
imp 2023 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
+ 5019 142
+ 13421 4143
= 4523 13422
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13420 13429
imp 13380 13430
imp 13366 13431
imp 13352 13432
imp 13324 13433
all 13434
all 13435
+ 5478 1
= 13437 7151
imp 13438 89
all 13439
imp 13440 89
= 1878 5870
imp 13442 89
all 13443
imp 13444 89
+ 5875 542
= 17 13446
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 13445 13451
imp 13452 89
imp 6052 8949
all 13454
all 13455
all 13456
imp 13457 89
imp 13453 13458
imp 13459 89
imp 13460 89
imp 2023 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
s 8237
+ 13470 1
= 13471 5
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 8982 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 3593
imp 13481 89
imp 13483 3607
imp 13484 89
imp 13482 13485
imp 13486 89
imp 355 13487
imp 5961 13488
all 13489
all 13490
= 820 5870
imp 13492 89
all 13493
imp 13494 89
+ 5875 394
= 17 13496
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13495 13501
imp 13502 89
imp 13503 89
imp 13491 13504
imp 13505 89
imp 13506 89
imp 2023 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 4358 13291
all 13516
imp 13517 89
imp 5883 13518
imp 13519 89
imp 13520 89
imp 2023 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
* 313 7151
s 13530
= 7 13531
imp 13532 89
all 13533
imp 13534 89
* 1 13531
+ 13536 5
= 7273 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13535 13542
imp 13543 89
imp 13544 2061
imp 13545 89
imp 13546 89
imp 499 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 4358 13555
all 13556
imp 13557 89
imp 5909 13558
imp 13559 89
imp 13560 89
imp 2023 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 4533
imp 13529 13570
imp 13515 13571
imp 13469 13572
imp 13441 13573
all 13574
all 13575
all 13576
spec 13577 549 4713
spec 13436 394 13578
spec 13320 142 13579
spec 13200 17 13580
= 6770 4823
imp 13582 89
all 13583
imp 13584 89
= 6845 4907
imp 13586 89
all 13587
imp 13588 89
= 6850 5
imp 13590 89
all 13591
imp 13592 89
= 6845 5
imp 13594 89
all 13595
imp 13596 89
imp 13593 13597
imp 13589 13598
= 6983 17
imp 13600 89
all 13601
imp 13602 89
= 6983 5
imp 13604 89
all 13605
imp 13606 89
imp 123 13607
imp 13603 13608
all 13609
spec 140 3059 4713
spec 13610 3087 13611
spec 13599 4295 13612
spec 117 3059 4713
mp 13585 13613 13614
mp 11245 13615 4713
mp 13141 13581 13616
mp 11658 13617 4713
mp 12041 13618 4713
mp 13137 13619 4713
mp 13111 13620 4713
mp 13011 13100 13621
+ 12993 51
+ 13623 4143
= 12992 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 11324 13631
imp 11325 13001
imp 13633 89
imp 13632 13634
= 11809 11305
imp 13636 89
imp 7011 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 7006 13642
imp 13643 89
imp 11807 13644
imp 13645 89
imp 11319 8742
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
+ 4345 4345
s 13652
= 4298 13653
= 7196 4303
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
+ 4295 4295
s 13660
= 4303 13661
= 960 7007
imp 13663 89
all 13664
imp 13665 89
= 59 7151
imp 13667 89
all 13668
imp 13669 89
= 1 7007
imp 966 13671
imp 13670 13672
all 13673
imp 13674 89
imp 13666 13675
imp 13676 89
+ 4298 4298
s 13678
= 6166 13679
= 7318 6166
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
= 8 6166
imp 13686 89
all 13687
imp 13688 89
imp 13689 2410
= 4108 7007
imp 7640 13691
imp 13692 89
imp 13690 13693
imp 13694 89
imp 13695 89
imp 12101 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
= 7157 11308
imp 13702 89
imp 7155 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 7150 13708
imp 13709 89
imp 7146 13710
imp 13711 89
= 13020 4144
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 12106 13719
= 13020 4154
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 12109 13727
imp 13728 89
imp 13720 13729
imp 13730 89
imp 13712 13731
imp 13701 13732
imp 13662 13733
imp 13685 13734
imp 13680 13735
imp 13677 13736
= 960 7151
imp 13738 89
all 13739
imp 13740 89
= 59 7273
imp 13742 89
all 13743
imp 13744 89
= 1 7151
imp 966 13746
imp 13745 13747
all 13748
imp 13749 89
imp 13741 13750
imp 13751 89
+ 4303 4303
s 13753
= 7007 13754
= 7621 7007
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
= 8 7007
imp 13761 89
all 13762
imp 13763 89
imp 13764 2410
= 4108 7151
imp 7881 13766
imp 13767 89
imp 13765 13768
imp 13769 89
imp 13770 89
imp 12163 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
= 7279 12090
imp 13777 89
imp 7277 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 7272 13783
imp 13784 89
imp 7268 13785
imp 13786 89
+ 5530 4139
= 13788 4144
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 12168 13795
= 13788 4154
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 12170 13803
imp 13804 89
imp 13796 13805
imp 13806 89
imp 13787 13807
imp 13776 13808
imp 13680 13809
imp 13760 13810
imp 13755 13811
imp 13752 13812
all 13813
= 960 7273
imp 13815 89
all 13816
imp 13817 89
= 59 7576
imp 13819 89
all 13820
imp 13821 89
= 1 7273
imp 966 13823
imp 13822 13824
all 13825
imp 13826 89
imp 13818 13827
imp 13828 89
+ 6166 6166
s 13830
= 7151 13831
= 7862 7151
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
= 8 7151
imp 13838 89
all 13839
imp 13840 89
imp 13841 2410
= 4108 7273
imp 8098 13843
imp 13844 89
imp 13842 13845
imp 13846 89
imp 13847 89
imp 12219 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
= 7582 7864
imp 13854 89
imp 7580 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 7575 13860
imp 13861 89
imp 7571 13862
imp 13863 89
imp 12224 4151
imp 12226 4161
imp 13866 89
imp 13865 13867
imp 13868 89
imp 13864 13869
imp 13853 13870
imp 13755 13871
imp 13837 13872
imp 13832 13873
imp 13829 13874
all 13875
all 13876
= 960 7576
imp 13878 89
all 13879
imp 13880 89
= 59 7817
imp 13882 89
all 13883
imp 13884 89
= 1 7576
imp 966 13886
imp 13885 13887
all 13888
imp 13889 89
imp 13881 13890
imp 13891 89
+ 7007 7007
s 13893
= 7273 13894
= 8079 7273
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
= 7151 1789
= 8 7273
imp 13902 89
all 13903
imp 13904 89
imp 13905 2410
= 4108 7576
imp 8301 13907
imp 13908 89
imp 13906 13909
imp 13910 89
imp 13911 89
imp 12288 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
= 7823 8081
imp 13918 89
imp 7821 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 7816 13924
imp 13925 89
imp 7812 13926
imp 13927 89
imp 12288 8302
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13933 4151
imp 13933 89
imp 13935 4161
imp 13936 89
imp 13934 13937
imp 13938 89
imp 13928 13939
imp 13917 13940
imp 13901 13941
imp 13900 13942
imp 13895 13943
imp 13892 13944
all 13945
all 13946
all 13947
= 960 7817
imp 13949 89
all 13950
imp 13951 89
= 59 8034
imp 13953 89
all 13954
imp 13955 89
= 1 7817
imp 966 13957
imp 13956 13958
all 13959
imp 13960 89
imp 13952 13961
imp 13962 89
= 7576 4086
= 8282 7576
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
= 7273 1789
= 1 8284
imp 8231 13971
* 7817 591
= 8472 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 8038 13978
imp 13979 89
imp 8236 13980
imp 13981 89
imp 13972 13982
imp 13983 89
= 4108 7817
imp 1882 13985
imp 13986 89
imp 4107 13987
imp 13988 89
imp 13989 89
imp 13984 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
= 8040 8284
imp 13996 89
imp 8038 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 8033 14002
imp 14003 89
imp 8029 14004
imp 14005 89
imp 13984 3740
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 14011 4151
imp 14011 89
imp 14013 4161
imp 14014 89
imp 14012 14015
imp 14016 89
imp 14006 14017
imp 13995 14018
imp 13970 14019
imp 13969 14020
imp 13964 14021
imp 13963 14022
all 14023
all 14024
all 14025
all 14026
= 960 8034
imp 14028 89
all 14029
imp 14030 89
= 59 8237
imp 14032 89
all 14033
imp 14034 89
= 1 8034
imp 966 14036
imp 14035 14037
all 14038
imp 14039 89
imp 14031 14040
imp 14041 89
= 7817 4086
= 8471 542
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 8420 4093
= 8642 4095
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 8241 14054
imp 14055 89
imp 8425 14056
imp 14057 89
imp 14049 14058
imp 14059 89
= 4108 8034
imp 1882 14061
imp 14062 89
imp 4107 14063
imp 14064 89
imp 14065 89
imp 14060 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
= 8243 802
imp 14072 89
imp 8241 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 8236 14078
imp 14079 89
imp 8232 14080
imp 14081 89
imp 14060 3740
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 4151
imp 14087 89
imp 14089 4161
imp 14090 89
imp 14088 14091
imp 14092 89
imp 14082 14093
imp 14071 14094
imp 1790 14095
imp 14048 14096
imp 14043 14097
imp 14042 14098
all 14099
all 14100
all 14101
all 14102
all 14103
spec 4177 4303 4713
spec 14104 4298 14105
spec 14027 4295 14106
spec 13948 4345 14107
spec 13877 3059 14108
spec 13814 1 14109
spec 13737 542 14110
mp 9045 14111 4713
mp 13662 14112 4713
mp 13659 14113 4713
mp 13654 14114 4713
imp 13689 818
imp 7640 8903
imp 14117 89
imp 14116 14118
imp 14119 89
imp 14120 89
imp 12101 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 11260 14126
imp 12462 14127
* 183 4295
s 14129
= 7 14130
imp 14131 89
all 14132
imp 14133 89
* 1 14130
+ 14135 5
= 4298 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14134 14141
imp 14142 89
imp 13764 818
imp 7881 9064
imp 14145 89
imp 14144 14146
imp 14147 89
imp 14148 89
imp 7875 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
imp 14143 14154
imp 6174 14155
all 14156
spec 14157 3059 4713
spec 14128 1 14158
mp 11245 14159 4713
mp 11233 14160 4713
mp 13651 14115 14161
mp 13646 14162 4713
mp 13633 4713 4713
intro 14164
intro 14165
mp 13635 14163 14166
intro 14167
dne 14168
mp 11325 14169 4713
mp 13001 13622 14170
subst 12988 12989 12989 12991 14171
subst 12523 12526 12529 12976 14172
subst 12515 208 5 12516 14173
subst 12443 3087 127 12503 14174
subst 12426 18 720 12430 14175
subst 12412 2145 753 12415 14176
subst 11976 394 2110 12403 14177
subst 11335 11336 2336 11966 14178
mp 11304 4713 14179
intro 14180
mp 11979 4713 4713
intro 14182
intro 14183
mp 11983 12393 14184
intro 14185
dne 14186
mp 11324 14187 4713
subst 11977 2110 593 14188 12402
+ 11967 3663
+ 14190 4143
= 5168 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
+ 12417 3663
+ 14199 4143
= 12416 14200
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
+ 12434 3663
+ 14208 4143
= 12432 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
+ 12506 3663
+ 14217 4143
= 12505 14218
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
+ 12525 51
+ 12524 14226
+ 12528 593
+ 12532 51
+ 12531 14229
= 14230 1
+ 51 12539
+ 12541 1877
= 1 14233
= 14233 1
+ 51 394
+ 12547 14236
+ 51 542
+ 12552 14238
= 14239 1
+ 12546 14236
+ 51 14241
+ 12551 14238
+ 51 14243
= 14244 246
= 14243 1
+ 51 12537
+ 1 14247
+ 5 246
= 14249 12640
spec 34 1 4713
spec 33 51 14251
spec 14250 12537 14252
+ 12545 14236
+ 1 14254
+ 12550 14238
+ 5 14256
= 14257 8
= 14256 1
+ 51 12536
+ 17 14260
spec 12759 12536 12764
+ 12535 14236
+ 17 14263
+ 12549 14238
+ 127 14265
= 14266 128
= 14265 1
+ 51 12573
+ 542 14269
+ 51 12810
+ 549 14271
= 14272 1
+ 51 12574
+ 549 12810
+ 51 14275
= 14276 246
refl 14274
law 14278
subst 14277 12574 12536 12584 14279
spec 12694 12573 12695
subst 14273 14274 14260 14280 14281
+ 549 14236
+ 542 14283
+ 720 14238
+ 549 14285
= 14286 2446
= 14285 1
+ 51 12585
+ 51 12587
= 14290 246
refl 14289
law 14292
subst 14291 12585 12573 12593 14293
spec 12730 394 12731
subst 14288 14289 14269 14294 14295
refl 14284
law 14297
subst 14287 14283 14269 14296 14298
spec 12599 14236 12605
subst 14268 14284 14270 14299 14300
subst 14268 14270 14260 14282 14301
refl 14264
law 14303
subst 14267 14263 14260 14302 14304
spec 12614 14236 12621
subst 14259 14264 14261 14305 14306
subst 14259 14261 14247 14262 14307
refl 14255
law 14309
subst 14258 14254 14247 14308 14310
spec 12629 14236 12630
subst 14246 14255 14248 14311 14312
subst 14246 14248 12539 14253 14313
refl 14242
law 14315
subst 14245 14241 12539 14314 14316
spec 12638 14236 12644
subst 14240 14242 14232 14317 14318
+ 12547 593
+ 12552 1877
= 14321 12636
= 1877 1
+ 394 51
= 2558 12647
spec 15 394 4713
spec 14325 51 14326
+ 542 51
= 1 14328
= 14328 1
+ 394 0
s 14331
+ 542 0
s 14333
= 14334 208
add0 394
law 14336
refl 14332
law 14338
subst 14335 14331 394 14337 14339
addS 394 0
law 14341
subst 14330 14332 593 14340 14342
refl 14324
law 14344
subst 14329 14324 593 14343 14345
subst 14323 14324 14236 14327 14346
refl 14320
law 14348
subst 14322 593 14236 14347 14349
+ 1 1877
= 14233 14351
refl 14228
law 14353
subst 14352 12528 12547 12801 14354
subst 14235 14320 14237 14350 14355
subst 14235 14237 14232 14319 14356
subst 14234 14228 14232 14357 14354
+ 51 12808
+ 12807 14359
+ 51 12813
+ 12811 14361
= 14362 1
+ 51 12817
+ 17 14364
+ 51 12821
+ 127 14366
= 14367 1
+ 51 12818
+ 51 12822
= 14370 246
refl 14369
law 14372
subst 14371 12818 12539 12838 14373
spec 12759 12817 12764
subst 14368 14369 14232 14374 14375
+ 12573 14359
+ 17 14377
+ 12810 14361
+ 127 14379
= 14380 128
= 14379 1
+ 51 12846
+ 394 14383
+ 51 12849
+ 542 14385
= 14386 1
+ 51 12847
+ 51 12850
= 14389 246
refl 14388
law 14391
subst 14390 12847 12817 12872 14392
spec 12869 12846 12870
subst 14387 14388 14364 14393 14394
+ 549 14359
+ 394 14396
+ 720 14361
+ 542 14398
= 14399 2558
= 14398 1
+ 51 12873
+ 51 12875
= 14403 246
refl 14402
law 14405
subst 14404 12873 12846 12897 14406
spec 12730 12808 12731
subst 14401 14402 14383 14407 14408
refl 14397
law 14410
subst 14400 14396 14383 14409 14411
spec 12903 14359 12909
subst 14382 14397 14384 14412 14413
subst 14382 14384 14364 14395 14414
refl 14378
law 14416
subst 14381 14377 14364 14415 14417
spec 12918 14359 12919
subst 14363 14378 14365 14418 14419
subst 14363 14365 14232 14376 14420
+ 12807 14226
+ 12811 14229
= 14423 12916
= 14229 1
+ 12808 51
+ 12813 51
= 14427 1
+ 12647 51
+ 51 14429
+ 12812 51
+ 51 14431
= 14432 246
= 14431 1
+ 1 14238
spec 14250 542 14252
+ 1 14328
+ 549 51
+ 5 14438
= 14439 8
spec 12932 51 12933
refl 14437
law 14442
subst 14440 14328 14238 14441 14443
+ 12812 1
= 14445 12684
spec 22 542 5287
spec 14446 51 14447
subst 14434 14437 14435 14444 14448
subst 14434 14435 12808 14436 14449
refl 14430
law 14451
subst 14433 14429 12808 14450 14452
+ 12813 1
+ 51 14445
= 14454 14455
spec 12642 12647 12643
spec 14456 51 14457
subst 14428 14430 14359 14453 14458
= 14229 12768
refl 14226
law 14461
subst 14460 12525 12808 12944 14462
subst 14425 14426 14359 14459 14463
refl 14422
law 14465
subst 14424 14226 14359 14464 14466
+ 1 14229
= 14230 14468
refl 14227
law 14470
subst 14469 12524 12807 12970 14471
subst 14231 14422 14360 14467 14472
subst 14231 14360 14232 14421 14473
subst 14231 14232 14228 14358 14474
+ 12979 51
+ 12978 14476
+ 14477 4143
= 5168 14478
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
spec 13038 14226 13099
mp 13011 14486 13621
mp 13632 4713 4713
intro 14488
intro 14489
mp 13635 14163 14490
intro 14491
dne 14492
mp 11324 14493 4713
mp 13631 14487 14494
subst 14485 12989 12989 12991 14495
subst 12523 14227 14228 14475 14496
subst 14225 208 5 12516 14497
subst 14216 3087 127 12503 14498
subst 14207 18 720 12430 14499
subst 14198 2145 753 12415 14500
subst 11976 593 2110 14189 14501
subst 11335 11336 2336 11966 14502
mp 11304 4713 14503
intro 14504
mp 11325 14181 14505
intro 14506
dne 14507
intro 14508
mp 209 4713 4713
intro 14510
intro 14511
mp 11234 4713 14512
intro 14513
dne 14514
mp 209 14509 14515
intro 14516
mp 11233 4713 4713
intro 14518
intro 14519
mp 11234 4713 14520
intro 14521
dne 14522
mp 11233 14517 14523
intro 14524
mp 11235 14525 4713
mp 11304 4713 14526
intro 14527
gen 14528
mp 11237 11294 14529
intro 14530
dne 14531
intro 14532
mp 10842 4713 4713
intro 14534
intro 14535
mp 10844 4713 14536
intro 14537
dne 14538
mp 10842 14533 14539
intro 14540
mp 10841 4713 4713
intro 14542
intro 14543
mp 10844 4713 14544
intro 14545
dne 14546
mp 10841 14541 14547
intro 14548
mp 10845 4713 4713
intro 14550
intro 14551
mp 10847 4713 14552
intro 14553
dne 14554
mp 10845 14549 14555
intro 14556
mp 10826 4713 4713
intro 14558
intro 14559
mp 10847 4713 14560
intro 14561
dne 14562
mp 10826 14557 14563
intro 14564
mp 10848 14565 4713
mp 11218 4713 14566
intro 14567
gen 14568
mp 10850 4713 14569
intro 14570
dne 14571
mp 11208 4713 14572
intro 14573
gen 14574
mp 10853 11198 14575
intro 14576
dne 14577
intro 14578
mp 10470 4713 4713
intro 14580
intro 14581
mp 10472 4713 14582
intro 14583
dne 14584
mp 10470 14579 14585
intro 14586
mp 10469 4713 4713
intro 14588
intro 14589
mp 10472 4713 14590
intro 14591
dne 14592
mp 10469 14587 14593
intro 14594
mp 10473 4713 4713
intro 14596
intro 14597
mp 10475 4713 14598
intro 14599
dne 14600
mp 10473 14595 14601
intro 14602
mp 10454 4713 4713
intro 14604
intro 14605
mp 10475 4713 14606
intro 14607
dne 14608
mp 10454 14603 14609
intro 14610
mp 10476 14611 4713
mp 10786 4713 14612
intro 14613
gen 14614
mp 10478 4713 14615
intro 14616
dne 14617
mp 10776 4713 14618
intro 14619
gen 14620
mp 10481 10766 14621
intro 14622
dne 14623
mp 10425 4713 14624
intro 14625
gen 14626
mp 10321 10415 14627
intro 14628
dne 14629
mp 10289 4713 14630
intro 14631
gen 14632
mp 10261 10279 14633
intro 14634
dne 14635
mp 10244 4713 14636
intro 14637
gen 14638
mp 10174 10234 14639
intro 14640
dne 14641
intro 14642
intro 14643
intro 14644
intro 14645
intro 14646
gen 14647
gen 14648
gen 14649
gen 14650
intro 14651
gen 14652
mp 9549 10137 14653
intro 14654
intro 14655
intro 14656
intro 14657
intro 14658
intro 14659
intro 14660
gen 14661
gen 14662
gen 14663
gen 14664
gen 14665
gen 14666
gen 14667
gen 14668
gen 14669
gen 14670
mp 4560 9410 14671
intro 14672
= 1 4095
imp 842 14674
* 720 593
= 855 14676
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
imp 853 14681
imp 14682 89
imp 849 14683
imp 14684 89
imp 14675 14685
imp 14686 89
imp 14687 3570
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
+ 593 4139
+ 127 591
+ 14694 51
+ 14695 4143
= 14693 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14692 14703
imp 14692 89
+ 14694 4143
= 14693 14706
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14705 14713
imp 14714 89
imp 14704 14715
imp 14716 89
imp 1875 89
+ 1541 4139
= 14719 14696
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
= 14693 5042
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
+ 1877 4139
+ 2145 4143
= 14734 14735
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
+ 2145 4139
= 14743 5100
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
= 14734 5100
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14750 14757
imp 14742 14758
+ 5 183
+ 14760 51
+ 873 4139
= 14762 4721
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
= 14762 5100
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 5133 14776
imp 14769 14777
all 14778
spec 5154 313 5156
spec 14779 8 14780
spec 14759 14761 14781
+ 14676 4139
= 14783 5042
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
+ 14676 4143
= 14693 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
* 753 1877
+ 14799 4143
= 14734 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
+ 14799 4139
= 14808 5100
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 14757
imp 14807 14816
spec 14779 802 14780
spec 14817 8 14818
+ 593 4143
= 14783 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
= 5168 14800
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14815 14834
spec 5185 802 5186
spec 14835 313 14836
* 51 313
* 51 591
= 14839 1
+ 51 127
= 1 591
= 591 1
+ 127 51
+ 1 142
= 143 14845
spec 15 127 4713
spec 14846 51 14847
+ 142 51
= 1 14849
= 14849 1
s 5250
+ 142 0
s 14853
= 14854 208
add0 127
law 14856
refl 14852
law 14858
subst 14855 5250 127 14857 14859
addS 127 0
law 14861
subst 14851 14852 313 14860 14862
refl 14844
law 14864
subst 14850 14844 313 14863 14865
subst 14843 14844 14841 14848 14866
refl 313
law 14868
subst 14842 313 14841 14867 14869
* 51 14841
+ 51 142
* 51 14872
= 14873 1
* 51 51
* 51 127
+ 14875 14876
* 51 142
+ 14875 14878
= 14879 1
+ 51 14876
+ 51 14878
= 14882 246
spec 56 127 4713
refl 14881
law 14885
subst 14883 14876 127 14884 14886
+ 1 14878
= 14879 14888
spec 56 51 4713
refl 14877
law 14891
subst 14889 14875 51 14890 14892
subst 14880 14881 14841 14887 14893
* 51 246
+ 14875 55
= 14895 14896
* 51 8
+ 2009 55
= 14898 14899
all 14900
spec 74 51 4713
spec 14901 51 14902
spec 14897 127 14903
subst 14874 14877 14841 14894 14904
= 14839 55
refl 14838
law 14907
subst 14906 313 14841 14867 14908
subst 14840 14871 14841 14905 14909
subst 14840 14841 313 14870 14910
* 51 1877
+ 14912 4143
= 5168 14913
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
refl 802
law 14921
= 14693 14820
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
+ 51 4143
= 4805 14930
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
= 4814 14930
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
* 51 17
+ 14945 4143
= 14808 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14757 14953
imp 14944 14954
= 4898 14930
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
* 2110 127
+ 14963 4139
= 14964 14946
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 5133 14971
imp 14962 14972
all 14973
= 4999 4730
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
* 2336 127
+ 14982 4139
+ 161 4143
= 14983 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 5133 14991
imp 14981 14992
all 14993
all 14994
+ 4034 4139
= 14996 14984
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 5133 15003
imp 4737 15004
all 15005
all 15006
all 15007
spec 4049 959 4713
spec 15008 542 15009
spec 14995 51 15010
spec 14974 313 15011
spec 14955 313 15012
+ 549 9233
= 15014 14930
imp 15015 89
all 15016
imp 15017 89
spec 14935 0 4713
+ 542 9233
* 959 142
+ 51 15021
= 15020 15022
spec 15016 142 4713
= 15014 1
= 549 1
+ 394 394
s 15027
= 15028 1
+ 51 4085
* 959 394
+ 51 15031
= 1 15032
= 15032 246
= 15031 1
* 9247 142
* 9247 394
= 15037 1
+ 14878 14878
* 51 394
+ 15040 15040
= 15041 1
+ 142 14878
+ 394 15040
= 15044 2405
spec 56 142 4713
refl 15043
law 15047
subst 15045 14878 142 15046 15048
+ 1 15040
= 15041 15050
refl 15039
law 15052
subst 15051 14878 142 15046 15053
subst 15042 15043 4085 15049 15054
spec 9305 142 9312
subst 15038 15039 4085 15055 15056
* 1 394
= 15031 15058
refl 15021
law 15060
subst 15059 959 9247 9268 15061
subst 15035 15036 4085 15057 15062
refl 15022
law 15064
subst 15034 15021 4085 15063 15065
subst 15033 15022 15030 15066 15065
+ 4085 51
+ 15027 51
= 15069 1
+ 142 14872
+ 394 246
+ 51 2405
= 15072 15073
all 12859
spec 34 142 4713
spec 15075 51 15076
spec 15074 142 15077
+ 142 14849
+ 394 14324
= 15080 2405
+ 1 394
= 2405 15082
spec 15 142 4713
spec 15083 51 15084
refl 15079
law 15086
subst 15081 14849 14872 15085 15087
+ 15027 1
+ 394 2405
= 15089 15090
+ 542 5
+ 15092 1
= 15093 12857
all 15094
spec 23 142 4713
spec 15095 142 15096
spec 15091 51 15097
subst 15070 15079 15071 15088 15098
subst 15070 15071 15030 15078 15099
= 1 15069
+ 4085 0
s 15102
+ 15027 0
s 15104
= 15105 208
add0 4085
law 15107
refl 15103
law 15109
subst 15106 15102 4085 15108 15110
addS 4085 0
law 15112
subst 15070 15103 4086 15111 15113
refl 15068
law 15115
subst 15101 15068 4086 15114 15116
subst 15029 15068 15030 15100 15117
subst 15029 15030 15022 15067 15118
subst 15026 4086 15022 15119 4713
add0 542
law 15121
= 15014 2446
refl 15020
law 15124
subst 15123 9233 0 9272 15125
subst 15025 14333 542 15122 15126
subst 15025 542 15022 15120 15127
mp 15023 15024 15128
intro 15129
mp 15018 15019 15130
intro 15131
mp 14937 15013 15132
spec 10120 313 10121
mp 14929 15133 15134
subst 14920 802 802 14922 15135
subst 14815 14838 313 14911 15136
mp 14827 14837 15137
mp 14798 14819 15138
= 5168 14735
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 1846 939
* 720 17
+ 15148 1
= 15149 4095
imp 15150 89
imp 853 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 1853 15156
imp 15157 89
imp 15147 15158
imp 15159 89
imp 842 919
* 753 127
+ 15162 1
= 15163 14676
imp 15164 89
imp 2989 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 849 15170
imp 15171 89
imp 15161 15172
imp 15173 89
imp 14687 15150
imp 15174 15175
imp 3691 939
* 2110 17
+ 15178 1
= 15179 14799
imp 15180 89
imp 3304 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 3696 15186
imp 15187 89
imp 15177 15188
imp 15189 89
= 1 14676
imp 3691 15191
= 3775 14799
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 2989 15197
imp 15198 89
imp 3696 15199
imp 15200 89
imp 15192 15201
imp 15202 89
* 753 5
+ 15204 1
= 15205 14676
imp 15203 15206
imp 15190 15207
all 15208
* 2110 873
= 1149 15210
imp 15211 89
imp 1148 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 523 15217
imp 15218 89
imp 1144 15219
imp 15220 89
= 1 14799
imp 919 15222
= 922 15210
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 453 15228
imp 15229 89
imp 523 15230
imp 15231 89
imp 15223 15232
imp 15233 89
= 905 14799
imp 15234 15235
imp 15221 15236
all 15237
all 15238
spec 1219 802 4713
spec 15239 549 15240
spec 15209 5 15241
spec 15176 1 15242
mp 15160 15243 4713
mp 4106 15244 4713
+ 15162 4139
= 15246 4721
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
* 2110 142
+ 15254 4139
= 15255 4730
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
+ 15254 127
+ 15263 4139
= 15264 13071
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 5133 15271
imp 15262 15272
* 2336 394
+ 15274 4139
= 15275 4779
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
+ 15274 127
+ 15283 4139
+ 4524 4143
= 15284 15285
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 5133 15292
imp 15282 15293
all 15294
* 3059 542
+ 15296 4139
= 15297 4730
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
all 15302
imp 15303 89
+ 15296 127
+ 15305 4139
= 15306 13071
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 5133 15313
imp 15304 15314
all 15315
all 15316
spec 13095 4121 13096
spec 15317 5 15318
spec 15295 1 15319
spec 15273 1 15320
= 15255 5100
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
spec 56 5 4713
+ 14878 4143
= 5168 15330
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
refl 4121
law 15338
= 4523 4721
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
= 15255 14946
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 5150 15353
imp 14962 15354
= 4999 14930
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
= 14983 14946
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 5133 15369
imp 15362 15370
all 15371
= 5030 4730
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
* 3059 127
+ 15380 4139
= 15381 14984
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 5133 15388
imp 15379 15389
all 15390
all 15391
spec 15008 549 15009
spec 15392 51 15393
spec 15372 5 15394
spec 15355 5 15395
+ 720 9233
= 15397 14930
imp 15398 89
all 15399
imp 15400 89
spec 14942 0 4713
= 15014 15032
spec 15399 394 4713
= 15397 1
= 720 1
= 4203 1
+ 51 15027
* 959 542
+ 51 15409
= 1 15410
= 15410 246
= 15409 1
* 9247 542
= 15414 1
* 51 542
+ 15416 15416
= 15417 1
+ 542 15416
= 15419 2558
spec 56 394 4713
refl 15044
law 15422
subst 15420 15040 394 15421 15423
+ 1 15416
= 15417 15425
refl 15041
law 15427
subst 15426 15040 394 15421 15428
subst 15418 15044 15027 15424 15429
spec 9305 394 9312
subst 15415 15041 15027 15430 15431
* 1 542
= 15409 15433
refl 15031
law 15435
subst 15434 959 9247 9268 15436
subst 15413 15037 15027 15432 15437
refl 15032
law 15439
subst 15412 15031 15027 15438 15440
subst 15411 15032 15408 15441 15440
+ 4202 51
= 15443 1
+ 394 14236
spec 12869 394 12870
+ 542 14328
= 15447 2558
refl 15080
law 15449
subst 15448 14324 14236 14327 15450
+ 4202 1
+ 542 2558
= 15452 15453
spec 12907 394 12908
spec 15454 51 15455
subst 15444 15080 15445 15451 15456
subst 15444 15445 15408 15446 15457
= 1 15443
+ 4202 0
s 15460
= 15461 208
add0 15027
law 15463
refl 15105
law 15465
subst 15462 15104 15027 15464 15466
addS 15027 0
law 15468
subst 15444 15105 15028 15467 15469
refl 15069
law 15471
subst 15459 15069 15028 15470 15472
subst 15407 15069 15408 15458 15473
subst 15407 15408 15032 15442 15474
subst 15406 15028 15032 15475 4713
+ 549 0
add0 549
law 15478
= 15397 2618
refl 15014
law 15481
subst 15480 9233 0 9272 15482
subst 15405 15477 549 15479 15483
subst 15405 549 15032 15476 15484
mp 15403 15404 15485
intro 15486
mp 15401 15402 15487
intro 15488
mp 14944 15396 15489
spec 10120 5 10121
mp 15346 15490 15491
subst 15337 4121 4121 15339 15492
subst 15328 2009 5 15329 15493
mp 15253 15321 15494
spec 10120 1 10121
mp 10120 15495 15496
subst 15146 4122 802 15245 15497
mp 14790 15139 15498
mp 14733 14782 15499
+ 183 51
+ 5 15501
+ 313 51
+ 17 15503
= 15504 1
+ 5 17
+ 51 15506
+ 51 15507
= 1 4142
= 4142 1
+ 15507 51
+ 51 1522
+ 15512 51
= 15513 1
+ 15506 51
+ 51 15515
+ 1522 51
+ 51 15517
= 15518 246
= 15517 1
+ 51 17
+ 5 15521
= 12744 12747
all 12831
spec 34 5 4713
spec 15524 51 15525
spec 15523 17 15526
+ 17 51
+ 5 15528
+ 17 14844
= 15530 25
spec 12751 51 12752
refl 15529
law 15533
subst 15531 15528 15521 15532 15534
+ 17 128
= 1558 15536
= 174 12829
all 15538
spec 23 5 4713
spec 15539 17 15540
spec 15537 51 15541
subst 15520 15529 15522 15535 15542
subst 15520 15522 15507 15527 15543
refl 15516
law 15545
subst 15519 15515 15507 15544 15546
+ 15512 1
+ 51 1558
= 15548 15549
spec 12642 15506 12643
spec 15550 51 15551
subst 15514 15516 15508 15547 15552
= 4142 12768
= 4141 1
= 4141 25
= 313 1
= 1 14844
= 14844 1
s 5189
= 14852 208
add0 17
law 15562
refl 15560
law 15564
subst 15561 5189 17 15563 15565
addS 17 0
law 15567
subst 15559 15560 183 15566 15568
refl 15528
law 15570
subst 15558 15528 183 15569 15571
subst 15557 15528 15521 15532 15572
refl 14760
law 15574
subst 15556 183 15521 15573 15575
subst 15555 15522 15507 15527 15576
refl 14761
law 15578
subst 15554 14760 15507 15577 15579
subst 15510 15511 15508 15553 15580
subst 15509 14761 15508 15581 15579
+ 51 15521
+ 5 15583
+ 51 14841
+ 17 15585
= 15586 1
+ 51 15522
+ 17 14841
+ 51 15589
= 15590 246
refl 15588
law 15592
subst 15591 15522 15507 15527 15593
spec 15523 15521 15526
subst 15587 15588 15508 15594 15595
= 15504 25
= 15503 1
+ 15521 51
+ 14841 51
= 15600 1
+ 51 15528
+ 51 14844
= 15603 246
refl 15602
law 15605
subst 15604 15528 15521 15532 15606
+ 14841 1
= 15608 12758
spec 12642 17 12643
spec 15609 51 15610
subst 15601 15602 15583 15607 15611
= 15503 12768
refl 15501
law 15614
subst 15613 183 15521 15573 15615
subst 15598 15599 15583 15612 15616
refl 15502
law 15618
subst 15597 15501 15583 15617 15619
subst 15505 15584 15508 15596 15620
subst 15505 15508 14761 15582 15621
+ 591 51
+ 15623 4143
= 5168 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
= 4720 4730
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
= 14743 13071
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 5133 15645
imp 15638 15646
= 4729 4779
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
= 13083 15285
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 5133 15661
imp 15654 15662
all 15663
= 4778 4730
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
+ 10235 4139
= 15672 13071
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 5133 15679
imp 15671 15680
all 15681
all 15682
spec 13095 5 13096
spec 15683 5 15684
spec 15664 1 15685
spec 15647 15501 15686
mp 15346 15687 15491
+ 17 591
+ 15689 4139
+ 15623 591
+ 15691 4143
= 15690 15692
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
+ 593 51
+ 15700 17
+ 15701 4143
= 14719 15702
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
+ 15700 4143
= 4523 15710
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15709 15717
spec 5070 1 5071
spec 5069 15501 15719
spec 15718 183 15720
= 4814 15692
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
= 15690 4899
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
+ 127 593
+ 15736 4139
= 15737 5000
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
= 4898 5100
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
= 15737 5100
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 15751 15758
imp 15744 15759
+ 15501 183
+ 142 1877
+ 15762 4139
= 15763 4721
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
= 15763 5100
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 5133 15777
imp 15770 15778
all 15779
spec 5154 4108 5156
spec 15780 549 15781
spec 15760 15761 15782
mp 1882 4713 4713
spec 10120 4108 10121
subst 15758 4108 549 15784 15785
mp 15735 15783 15786
+ 51 4139
= 15788 15692
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
= 15788 5100
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 15802 15751
imp 14962 15803
= 4999 4721
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
= 4999 5100
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 5133 15818
imp 15811 15819
all 15820
spec 5154 549 5156
spec 15821 51 15822
spec 15804 15761 15823
mp 14944 15824 15489
* 959 313
+ 51 15826
+ 15503 313
+ 15828 4143
= 15827 15829
imp 15830 89
all 15831
imp 15832 89
spec 15793 183 4713
* 959 183
+ 51 15835
+ 15761 9233
= 15836 15837
spec 15831 0 4713
= 15827 1
+ 51 1404
+ 51 15841
+ 51 15842
+ 15828 9233
= 1 15844
= 15844 1
+ 15843 0
add0 15843
law 15848
+ 15843 9233
+ 51 1788
+ 51 15851
+ 51 15852
+ 15853 9233
+ 15853 1
= 15854 15855
refl 15850
law 15857
subst 15856 9233 0 9272 15858
+ 1 9233
= 15844 15860
= 15828 1
+ 15583 15521
+ 15585 14841
= 15864 1
+ 15521 15521
+ 51 15866
+ 14841 14841
+ 51 15868
= 15869 246
= 15868 1
+ 17 15521
+ 51 15872
+ 127 14841
+ 51 15874
= 15875 246
spec 12759 17 12764
refl 15873
law 15878
subst 15876 15872 15841 15877 15879
spec 15609 15521 15610
subst 15871 15873 15842 15880 15881
refl 15867
law 15883
subst 15870 15866 15842 15882 15884
+ 15585 1
+ 51 15608
= 15886 15887
spec 12642 15521 12643
spec 15888 15521 15889
subst 15865 15867 15843 15885 15890
+ 15583 183
+ 15585 313
= 15893 15886
refl 15892
law 15895
subst 15894 183 15521 15573 15896
+ 1 313
= 15828 15898
refl 15761
law 15900
subst 15899 15501 15583 15617 15901
subst 15862 15892 15863 15897 15902
subst 15862 15863 15843 15891 15903
refl 15837
law 15905
subst 15861 15761 15843 15904 15906
subst 15846 15850 15847 15859 15907
subst 15846 15847 15843 15849 15908
subst 15845 15837 15843 15909 15906
= 15827 246
= 15826 1
* 9247 15521
* 9247 14841
= 15914 1
* 51 15521
+ 15916 15916
+ 14871 14871
= 15918 1
+ 15521 15916
+ 14841 14871
= 15921 15608
= 14871 1
+ 14875 14945
= 14877 1
+ 51 14945
= 14881 246
spec 56 17 4713
refl 15926
law 15929
subst 15927 14945 17 15928 15930
+ 1 14876
= 14877 15932
refl 15924
law 15934
subst 15933 14875 51 14890 15935
subst 15925 15926 15521 15931 15936
spec 14897 17 14903
subst 15923 15924 15521 15937 15938
refl 15920
law 15940
subst 15922 15916 15521 15939 15941
+ 1 14871
= 15918 15943
refl 15917
law 15945
subst 15944 15916 15521 15939 15946
subst 15919 15920 15866 15942 15947
spec 9305 15521 9312
subst 15915 15917 15866 15948 15949
subst 15915 15866 15842 15882 15950
* 9247 183
* 9247 313
= 15953 9303
refl 15952
law 15955
subst 15954 183 15521 15573 15956
* 1 313
= 15826 15958
refl 15835
law 15960
subst 15959 959 9247 9268 15961
subst 15912 15952 15913 15957 15962
subst 15912 15913 15842 15951 15963
refl 15836
law 15965
subst 15911 15835 15842 15964 15966
subst 15840 15843 15837 15910 15967
mp 15838 15839 15968
intro 15969
mp 15833 15834 15970
intro 15971
mp 15795 15825 15972
mp 15728 15787 15973
mp 15699 15721 15974
mp 15631 15688 15975
subst 14750 15502 14761 15622 15976
mp 14726 15500 15977
intro 15978
mp 14704 4713 15979
spec 14690 1 4713
mp 4106 4713 4713
mp 1882 15982 4713
intro 15983
mp 4135 15981 15984
intro 15985
mp 14692 4713 15986
intro 15987
dne 15988
intro 15989
mp 14714 15980 15990
intro 15991
intro 15992
spec 589 1 4713
spec 588 394 15994
mp 14718 15995 4713
mp 1882 15993 15996
mp 14717 4713 15997
intro 15998
= 874 549
imp 16000 89
all 16001
imp 16002 89
spec 196 542 4713
= 25 549
imp 16005 89
all 16006
imp 16007 89
= 874 17
imp 16009 89
all 16010
imp 16011 89
= 3788 127
imp 16013 89
all 16014
imp 16015 89
imp 136 3792
imp 16016 16017
= 3906 17
imp 16019 89
all 16020
imp 16021 89
imp 123 3910
imp 16022 16023
all 16024
spec 140 1877 4713
spec 16025 5 16026
spec 16018 542 16027
= 5 4095
imp 842 16029
+ 854 17
= 16031 14676
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
imp 2952 16036
imp 16037 89
imp 849 16038
imp 16039 89
imp 16030 16040
imp 16041 89
= 5 14676
imp 3691 16043
+ 3774 17
= 16045 14799
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
imp 4208 16050
imp 16051 89
imp 3696 16052
imp 16053 89
imp 16044 16054
imp 16055 89
imp 15203 119
imp 16056 16057
= 5 14799
imp 3449 16059
+ 3892 17
= 16061 15210
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
imp 3300 16066
imp 16067 89
imp 3454 16068
imp 16069 89
imp 16060 16070
imp 16071 89
imp 3449 15222
= 3893 15210
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 3304 16078
imp 16079 89
imp 3454 16080
imp 16081 89
imp 16073 16082
imp 16083 89
imp 16084 119
imp 16072 16085
all 16086
= 5 15210
imp 919 16088
* 2336 3663
= 4052 16090
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 770 16095
imp 16096 89
imp 523 16097
imp 16098 89
imp 16089 16099
imp 16100 89
= 1 15210
imp 919 16102
= 922 16090
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
imp 453 16108
imp 16109 89
imp 523 16110
imp 16111 89
imp 16103 16112
imp 16113 89
imp 16114 119
imp 16101 16115
all 16116
all 16117
spec 4068 4095 4713
spec 16118 720 16119
spec 16087 1 16120
spec 16058 5 16121
mp 14687 16122 4713
mp 16042 16123 4713
subst 3792 1 5 16124 4713
mp 16012 16028 16125
mp 16008 16126 4713
mp 16003 16004 16127
intro 16128
mp 878 4713 4713
intro 16130
intro 16131
mp 14688 4713 16132
intro 16133
dne 16134
mp 878 16129 16135
intro 16136
mp 14687 4713 4713
intro 16138
intro 16139
mp 14688 4713 16140
intro 16141
dne 16142
mp 14687 16137 16143
intro 16144
mp 14689 16145 4713
mp 89 4713 16146
intro 16147
gen 16148
mp 14691 4713 16149
intro 16150
dne 16151
intro 16152
mp 14692 16153 4713
intro 16154
dne 16155
intro 16156
mp 14704 4713 16157
= 14734 13071
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
mp 1875 4713 4713
subst 16165 1 183 16166 15499
intro 16167
mp 14714 16158 16168
intro 16169
mp 14717 4713 16170
intro 16171
mp 14718 15999 16172
intro 16173
dne 16174
intro 16175
mp 4110 4713 4713
intro 16177
intro 16178
mp 4112 4713 16179
intro 16180
dne 16181
mp 4110 16176 16182
intro 16183
mp 4107 4713 4713
intro 16185
intro 16186
mp 4112 4713 16187
intro 16188
dne 16189
mp 4107 16184 16190
intro 16191
mp 4113 4713 4713
intro 16193
intro 16194
mp 4115 4713 16195
intro 16196
dne 16197
mp 4113 16192 16198
intro 16199
intro 15982
intro 16201
mp 4115 4713 16202
intro 16203
dne 16204
mp 4106 16200 16205
intro 16206
mp 4116 16207 4713
mp 14717 4713 16208
intro 16209
gen 16210
mp 4118 4713 16211
intro 16212
dne 16213
intro 16214
intro 16215
intro 16216
intro 16217
intro 16218
intro 16219
gen 16220
gen 16221
gen 16222
gen 16223
gen 16224
gen 16225
gen 16226
mp 4178 14673 16227
intro 16228
imp 1799 4054
imp 16230 89
= 1240 394
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 1239 16236
imp 16237 89
= 127 17
imp 1179 16233
imp 16240 89
imp 16239 89
imp 119 16242
= 592 394
imp 16244 89
all 16245
imp 16246 89
+ 1084 127
= 16248 394
imp 16249 89
imp 16247 16250
imp 16251 89
= 820 542
imp 16253 89
all 16254
imp 16255 89
* 394 17
+ 16257 142
= 16258 542
imp 16259 89
imp 16256 16260
imp 16261 89
+ 1051 1
= 16263 542
imp 16264 89
imp 1468 16265
imp 16266 89
imp 9718 89
imp 37 16268
imp 16269 89
imp 16267 16270
imp 16262 16271
= 1878 549
imp 16273 89
all 16274
imp 16275 89
* 542 127
+ 16277 394
= 16278 549
imp 16279 89
imp 16276 16280
imp 16281 89
= 3634 549
imp 16283 89
imp 799 16284
imp 16285 89
= 394 1
imp 16287 89
imp 1195 16288
imp 16289 89
imp 16286 16290
imp 16282 16291
all 16292
* 549 142
+ 16294 17
= 16295 720
imp 16296 89
imp 2616 16297
imp 16298 89
= 4122 720
imp 16300 89
imp 1857 16301
imp 16302 89
= 142 5
imp 16304 1197
imp 16305 89
imp 16303 16306
imp 16299 16307
all 16308
all 16309
* 720 127
+ 16311 17
= 16312 753
imp 16313 89
imp 4588 16314
imp 16315 89
= 3529 753
imp 16317 89
imp 853 16318
imp 16319 89
imp 16320 1199
imp 16316 16321
all 16322
all 16323
all 16324
= 1181 2110
imp 16326 89
imp 1179 16327
imp 16328 89
= 1190 2110
imp 16330 89
imp 1189 16331
imp 16332 89
imp 16333 1199
imp 16329 16334
all 16335
all 16336
all 16337
all 16338
spec 1206 394 4713
spec 16339 142 16340
spec 16325 5 16341
spec 16310 127 16342
spec 16293 1 16343
spec 16272 17 16344
mp 16252 16345 4713
mp 16241 16346 4713
mp 16239 4713 4713
intro 16348
intro 16349
mp 16243 16347 16350
intro 16351
dne 16352
intro 16353
mp 1179 4713 4713
mp 16232 16355 4713
intro 16356
mp 16241 16354 16357
mp 16239 4713 16358
intro 16359
gen 16360
mp 16234 4713 16361
intro 16362
dne 16363
intro 16364
mp 16235 4713 4713
intro 16366
intro 16367
mp 16237 4713 16368
intro 16369
dne 16370
mp 16235 16365 16371
intro 16372
mp 1239 4713 4713
intro 16374
intro 16375
mp 16237 4713 16376
intro 16377
dne 16378
mp 1239 16373 16379
intro 16380
= 5 142
imp 1233 16382
imp 389 16238
imp 16384 89
imp 16383 16385
mp 16384 4713 4713
intro 16387
intro 16388
mp 16386 4713 16389
intro 16390
dne 16391
= 0 127
imp 16393 89
= 2 142
imp 16395 89
all 16396
imp 16397 89
= 0 1
imp 16399 89
imp 16400 259
imp 112 16401
spec 225 0 4713
spec 16402 127 16403
spec 112 127 4713
mp 16398 16404 16405
refl 0
law 16407
subst 206 0 127 4713 16408
mp 1233 4713 16409
intro 16410
mp 16394 16406 16411
mp 389 16392 16412
mp 16238 16381 16413
intro 16414
mp 1799 4713 4713
mp 4053 16416 4713
intro 16417
mp 16231 16415 16418
mp 37 4713 16419
intro 16420
gen 16421
mp 4055 4713 16422
intro 16423
dne 16424
intro 16425
mp 4056 4713 4713
intro 16427
intro 16428
mp 4058 4713 16429
intro 16430
dne 16431
mp 4056 16426 16432
intro 16433
mp 770 4713 4713
intro 16435
intro 16436
mp 4058 4713 16437
intro 16438
dne 16439
mp 770 16434 16440
intro 16441
mp 4060 4713 4713
intro 16443
intro 16444
mp 4062 4713 16445
intro 16446
dne 16447
= 0 17
imp 16449 89
= 2 127
imp 16451 89
all 16452
imp 16453 89
spec 16402 17 16403
spec 112 17 4713
mp 16454 16455 16456
subst 206 0 17 4713 16408
mp 919 4713 16458
intro 16459
mp 16450 16457 16460
mp 523 16448 16461
mp 4059 16442 16462
mp 119 4713 16463
intro 16464
mp 921 4713 4713
intro 16466
intro 16467
mp 932 4713 16468
intro 16469
dne 16470
mp 919 16471 4713
subst 967 1 127 16472 10100
mp 4051 4713 4713
intro 16474
intro 16475
mp 4062 4713 16476
intro 16477
dne 16478
mp 919 16479 4713
subst 1196 127 1 16473 16480
mp 119 4713 16481
intro 16482
mp 1289 16465 16483
intro 16484
dne 16485
intro 16486
intro 16487
gen 16488
gen 16489
gen 16490
gen 16491
mp 4069 16229 16492
intro 16493
+ 1180 1599
= 16495 4036
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
+ 1180 1469
= 4035 16503
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
* 542 142
+ 16511 4121
* 394 142
+ 16513 800
= 16512 16514
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
+ 16513 4121
+ 17 800
= 16522 16523
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
= 16512 16523
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16530 16537
imp 16521 16538
* 549 394
+ 16540 3528
+ 127 1858
= 16541 16542
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
+ 127 3528
+ 17 1858
= 16550 16551
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
= 16541 16551
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16558 16565
imp 16549 16566
all 16567
+ 142 15204
+ 127 854
= 16569 16570
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
+ 127 15204
+ 17 854
= 16578 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
= 16569 16579
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16586 16593
imp 16577 16594
all 16595
all 16596
spec 1082 142 4713
spec 16597 163 16598
spec 16568 69 16599
spec 16539 70 16600
+ 542 4121
+ 394 800
= 16602 16603
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
all 16608
imp 16609 89
* 542 17
+ 16611 4121
+ 16257 800
= 16612 16613
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
imp 16610 16620
+ 549 3528
= 16622 16542
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
* 549 17
+ 16630 3528
+ 378 1858
= 16631 16632
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16629 16639
all 16640
+ 161 15204
+ 378 854
= 16642 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 16577 16650
all 16651
all 16652
spec 4027 142 4713
spec 16653 127 16654
spec 16641 17 16655
spec 16621 5 16656
mp 1710 16657 4713
mp 16510 16601 16658
+ 142 4121
+ 127 800
= 16660 16661
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
+ 1321 4121
+ 1326 800
= 16669 16670
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 16668 16677
+ 394 3528
= 16679 16542
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
+ 1316 3528
+ 1326 1858
= 16687 16688
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16686 16695
all 16696
+ 1321 15204
+ 1326 854
= 16698 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16577 16706
all 16707
all 16708
spec 4032 142 4713
spec 16709 5 16710
spec 16697 1 16711
spec 16678 17 16712
mp 1745 16713 4713
mp 16502 16659 16714
intro 16715
intro 16716
gen 16717
gen 16718
gen 16719
gen 16720
gen 16721
mp 4050 16494 16722
intro 16723
* 142 542
+ 16725 4121
* 142 394
+ 16727 800
= 16726 16728
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
* 542 378
+ 1598 16736
= 16737 1602
imp 16738 89
all 16739
imp 16740 89
spec 16733 69 4713
* 394 69
+ 1321 16743
* 394 70
+ 1326 16745
= 16744 16746
spec 16739 70 4713
= 16737 1
* 17 1052
+ 394 16611
* 127 16751
= 16752 1
* 17 1054
+ 142 1599
* 127 16755
= 16756 1
* 1 1316
+ 16758 1326
* 542 163
+ 1601 16760
= 1 16761
= 16761 1
+ 1326 16758
+ 1601 1
+ 1 1601
= 16765 16766
spec 15 1326 4713
spec 16767 16758 16768
= 16761 16765
= 16760 1
* 1 17
* 394 16772
* 5 127
* 542 16774
= 16775 1
* 1 16257
* 5 16277
= 16778 59
= 1469 15433
spec 66 394 4713
spec 16780 17 16781
refl 16777
law 16783
subst 16779 16257 1316 16782 16784
* 15058 17
* 5 542
* 16787 1
* 5 1469
= 16788 16789
spec 86 1 4713
spec 85 394 16791
spec 16790 17 16792
* 1053 17
* 1599 127
* 1 127
= 16795 16796
spec 16780 1 16781
refl 16794
law 16799
subst 16797 1053 15058 16798 16800
= 1 16795
* 1599 1
* 542 59
= 16803 16804
* 4121 1
* 549 59
= 16806 16807
all 16808
spec 86 394 4713
spec 16809 1 16810
spec 16805 17 16811
subst 16802 16794 16773 16812 16800
subst 16776 16794 16786 16801 16813
subst 16776 16786 16777 16793 16814
subst 16776 16777 16758 16785 16815
= 16760 1469
= 268 16796
spec 66 17 4713
spec 16818 1 16819
refl 16745
law 16821
subst 16817 70 16772 16820 16822
subst 16771 16773 16758 16816 16823
refl 16746
law 16825
subst 16770 16745 16758 16824 16826
subst 16763 16764 16759 16769 16827
subst 16762 16746 16759 16828 16826
+ 15058 127
* 17 16830
+ 16787 142
* 127 16832
= 16833 1
* 17 15058
+ 16835 1326
* 127 16787
+ 16837 1601
= 16838 16766
= 16837 1
* 16772 394
* 16774 1
* 5 268
= 16842 16843
spec 85 17 16791
spec 16844 394 16845
* 70 394
* 163 542
= 16848 15433
refl 16847
law 16850
subst 16849 70 16772 16820 16851
= 1 16848
* 163 1
* 127 59
= 16854 16855
* 1084 1
* 142 59
= 16857 16858
all 16859
spec 86 17 4713
spec 16860 1 16861
spec 16856 394 16862
subst 16853 16847 16835 16863 16851
subst 16840 16847 16841 16852 16864
subst 16840 16841 16758 16846 16865
refl 16836
law 16867
subst 16839 16835 16758 16866 16868
+ 16787 1
* 127 16870
+ 16837 268
= 16871 16872
* 142 8
+ 1084 1086
= 16874 16875
all 16876
spec 74 17 4713
spec 16877 15058 16878
spec 16873 127 16879
subst 16834 16836 16759 16869 16880
= 16756 268
= 16755 1
+ 127 15058
spec 14846 15058 14847
= 16755 143
refl 1054
law 16887
subst 16886 1053 15058 16798 16888
subst 16883 16884 16830 16885 16889
refl 16754
law 16891
subst 16882 1054 16830 16890 16892
subst 16757 16831 16759 16881 16893
subst 16757 16759 16746 16829 16894
= 16752 268
refl 16750
law 16897
subst 16896 1052 1054 4713 16898
subst 16753 16754 16746 16895 16899
* 5 1316
+ 16901 1321
= 1 16752
* 5 394
+ 16904 142
* 17 16905
* 17 542
+ 16907 394
* 127 16908
= 16909 1
* 17 16904
+ 16911 1321
* 127 16907
+ 16913 1598
+ 1 1598
= 16914 16915
= 16913 1
* 5 17
* 16918 394
* 1326 1
* 17 268
= 16920 16921
all 16856
spec 86 5 4713
spec 16923 17 16924
spec 16922 394 16925
* 69 394
* 378 542
= 16928 15433
spec 16818 5 16819
refl 16927
law 16931
subst 16929 69 16918 16930 16932
= 1 16928
* 127 70
= 1280 16935
spec 16860 5 16861
spec 16936 394 16937
subst 16934 16927 16911 16938 16932
subst 16917 16927 16919 16933 16939
subst 16917 16919 16901 16926 16940
refl 16912
law 16942
subst 16916 16911 16901 16941 16943
+ 16907 1
* 127 16945
+ 16913 268
= 16946 16947
spec 16877 16904 16878
spec 16948 142 16949
subst 16910 16912 16902 16944 16950
= 16751 1
+ 142 16904
spec 15083 16904 15084
= 16751 2405
spec 16780 5 16781
refl 1052
law 16957
subst 16955 1051 16904 16956 16958
subst 16952 16953 16905 16954 16959
subst 16896 1052 16905 16960 16898
subst 16753 16906 16902 16951 16961
subst 16903 16750 16902 16962 16898
+ 1321 16901
+ 1598 1
= 16965 16915
spec 15 1321 4713
spec 16966 16901 16967
= 16737 16965
= 16736 1
* 394 16918
* 542 1326
= 16972 1
* 5 16257
* 17 16277
= 16975 70
refl 16974
law 16977
subst 16976 16257 1316 16782 16978
* 16904 17
* 16907 1
* 17 1469
= 16981 16982
spec 16923 394 16924
spec 16983 17 16984
* 1051 17
* 16611 127
= 16987 16796
refl 16986
law 16989
subst 16988 1051 16904 16956 16990
= 1 16987
* 16611 1
* 542 70
= 16993 16994
spec 16809 5 16810
spec 16995 17 16996
subst 16992 16986 16971 16997 16990
subst 16973 16986 16980 16991 16998
subst 16973 16980 16974 16985 16999
subst 16973 16974 16901 16979 17000
= 16736 1469
refl 16743
law 17003
subst 17002 69 16918 16930 17004
subst 16970 16971 16901 17001 17005
refl 16744
law 17007
subst 16969 16743 16901 17006 17008
subst 16749 16964 16902 16968 17009
subst 16749 16902 16750 16963 17010
subst 16749 16750 16746 16900 17011
mp 16747 16748 17012
intro 17013
mp 16741 16742 17014
intro 17015
mp 16735 4713 17016
intro 17017
gen 17018
mp 1057 4713 17019
intro 17020
dne 17021
mp 1609 4713 17022
intro 17023
gen 17024
mp 1060 4713 17025
intro 17026
dne 17027
intro 17028
gen 17029
gen 17030
gen 17031
gen 17032
mp 4033 16724 17033
intro 17034
+ 4034 16736
= 17036 16503
imp 17037 89
all 17038
imp 17039 89
spec 16519 69 4713
+ 161 16743
+ 378 16745
= 17042 17043
spec 17038 70 4713
= 17036 1
* 1052 17
* 16751 127
= 17048 1
* 1054 17
* 16755 127
= 17051 1
+ 1180 16760
= 1 17053
= 17053 1
+ 1 16760
= 17053 17056
* 1 142
= 1086 17058
spec 66 127 4713
spec 17059 17 17060
refl 17043
law 17062
subst 17057 378 1326 17061 17063
subst 17055 16746 16764 16827 17064
subst 17055 16764 16759 16769 17065
subst 17054 17043 16759 17066 17063
* 16830 17
* 16832 127
= 17069 1
+ 16786 378
* 16787 127
+ 17072 1180
= 17073 1
+ 16758 378
* 127 542
* 5 17076
+ 17077 1180
+ 17077 1
= 17078 17079
refl 17075
law 17081
subst 17080 378 1326 17061 17082
+ 1 1180
= 17073 17084
= 17072 1
subst 17086 16777 16758 16785 16793
refl 17071
law 17088
subst 17085 16786 16758 17087 17089
subst 17074 17075 16759 17083 17090
* 16832 1
+ 16788 1086
= 17092 17093
* 17 549
+ 17095 5
* 17096 1
* 17095 1
+ 17098 59
= 17097 17099
all 17100
spec 80 15058 4713
spec 17101 127 17102
spec 17094 17 17103
subst 17070 17071 16759 17091 17104
= 17051 16796
refl 17050
law 17107
subst 17106 1054 16830 16890 17108
subst 17052 17068 16759 17105 17109
subst 17052 16759 17043 17067 17110
= 17048 16796
refl 17047
law 17113
subst 17112 1052 1054 4713 17114
subst 17049 17050 17043 17111 17115
= 1 17048
* 16905 17
* 16908 127
= 17119 1
+ 16980 161
* 16907 127
+ 17122 4034
= 17123 1
+ 16901 161
* 17 17076
+ 17126 4034
+ 17126 1
= 17127 17128
= 1053 15058
spec 66 142 4713
spec 17130 17 17131
refl 17125
law 17133
subst 17129 161 1321 17132 17134
+ 1 4034
= 17123 17136
= 17122 1
subst 17138 16974 16901 16979 16985
refl 17121
law 17140
subst 17137 16980 16901 17139 17141
subst 17124 17125 16902 17135 17142
* 16908 1
+ 16981 1053
= 17144 17145
* 127 549
+ 17147 5
* 17148 1
* 17147 1
+ 17150 59
= 17149 17151
all 17152
spec 80 16904 4713
spec 17153 142 17154
spec 17146 17 17155
subst 17120 17121 16902 17143 17156
subst 17112 1052 16905 16960 17114
subst 17049 17118 16902 17157 17158
subst 17117 17047 16902 17159 17114
+ 1 16736
= 17036 17161
refl 17042
law 17163
subst 17162 161 1321 17132 17164
subst 17046 16744 16964 17009 17165
subst 17046 16964 16902 16968 17166
subst 17046 16902 17047 17160 17167
subst 17046 17047 17043 17116 17168
mp 17044 17045 17169
intro 17170
mp 17040 17041 17171
intro 17172
mp 16521 4713 17173
intro 17174
gen 17175
mp 1057 4713 17176
intro 17177
dne 17178
mp 16510 4713 17179
intro 17180
gen 17181
mp 1060 4713 17182
intro 17183
dne 17184
intro 17185
gen 17186
gen 17187
gen 17188
gen 17189
mp 4028 17035 17190
intro 17191
+ 2281 1
= 17193 2150
imp 17194 89
all 17195
imp 17196 89
+ 2155 591
= 17 17198
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
imp 17197 17203
imp 17204 89
imp 17205 89
imp 3989 17206
imp 17207 89
imp 17208 89
imp 2023 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
= 184 3663
imp 17218 89
all 17219
imp 17220 89
= 11630 5
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
imp 4627 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 17231 3593
imp 17231 89
imp 17233 3607
imp 17234 89
imp 17232 17235
imp 17236 89
imp 355 17237
imp 17221 17238
all 17239
all 17240
s 1877
* 17242 5
s 17243
= 592 17244
imp 17245 89
all 17246
imp 17247 89
* 1 17244
+ 17249 142
= 17 17250
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
imp 17248 17255
imp 17256 89
imp 17257 89
imp 17241 17258
imp 17259 89
imp 17260 89
imp 2023 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
= 695 17244
imp 17270 89
all 17271
imp 17272 89
+ 17249 127
= 17 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17273 17279
imp 17280 89
imp 17281 89
imp 17241 17282
imp 17283 89
imp 17284 89
imp 2023 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17293 119
imp 17269 17294
imp 4244 89
imp 4234 17296
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 17301 3593
imp 17301 89
imp 17303 3607
imp 17304 89
imp 17302 17305
imp 17306 89
imp 355 17307
imp 9455 17308
all 17309
all 17310
imp 9494 89
imp 17311 17312
imp 17313 89
imp 17314 89
imp 2023 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 9524 89
imp 17311 17324
imp 17325 89
imp 17326 89
imp 2023 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 17335 119
imp 17323 17336
all 17337
= 3098 0
* 3059 183
= 1 17340
imp 17339 17341
= 246 3181
imp 17343 89
all 17344
imp 17345 89
+ 7457 5
* 3098 313
= 17347 17348
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
imp 4842 17353
imp 17354 89
imp 17346 17355
imp 17356 89
imp 17342 17357
imp 17358 89
= 6714 5
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
imp 17359 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17369 3593
imp 17369 89
imp 17371 3607
imp 17372 89
imp 17370 17373
imp 17374 89
imp 355 17375
imp 2863 17376
all 17377
all 17378
imp 17379 3963
imp 17380 89
imp 17381 89
imp 2023 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17379 3927
imp 17391 89
imp 17392 89
imp 2023 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 17401 119
imp 17390 17402
all 17403
all 17404
= 3181 0
* 3098 183
= 1 17407
imp 17406 17408
= 246 3188
imp 17410 89
all 17411
imp 17412 89
+ 7499 5
* 3181 313
= 17414 17415
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 4926 17420
imp 17421 89
imp 17413 17422
imp 17423 89
imp 17409 17424
imp 17425 89
imp 17426 3911
imp 17427 89
imp 17428 89
all 17429
imp 17430 89
imp 17431 3593
imp 17431 89
imp 17433 3607
imp 17434 89
imp 17432 17435
imp 17436 89
imp 355 17437
imp 2863 17438
all 17439
all 17440
imp 17441 3963
imp 17442 89
imp 17443 89
imp 2023 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 17441 3927
imp 17453 89
imp 17454 89
imp 2023 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17463 119
imp 17452 17464
all 17465
all 17466
all 17467
= 3188 0
imp 17469 3890
= 246 5373
imp 17471 89
all 17472
imp 17473 89
+ 7775 5
= 17475 3894
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 5429 17480
imp 17481 89
imp 17474 17482
imp 17483 89
imp 17470 17484
imp 17485 89
imp 17486 3911
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 3593
imp 17491 89
imp 17493 3607
imp 17494 89
imp 17492 17495
imp 17496 89
imp 355 17497
imp 2863 17498
all 17499
all 17500
imp 17501 3963
imp 17502 89
imp 17503 89
imp 2023 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17501 3927
imp 17513 89
imp 17514 89
imp 2023 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 17523 119
imp 17512 17524
all 17525
all 17526
all 17527
all 17528
spec 3981 394 4713
spec 17529 142 17530
spec 17468 127 17531
spec 17405 183 17532
spec 17338 1 17533
spec 17295 6 17534
mp 4001 17535 4713
imp 2871 17238
all 17537
all 17538
= 695 2316
imp 17540 89
all 17541
imp 17542 89
+ 2321 127
= 17 17544
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
imp 17543 17549
imp 17550 89
imp 17551 89
imp 17539 17552
imp 17553 89
imp 17554 89
imp 2023 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
= 1 1802
imp 1846 17564
* 549 593
= 1859 17566
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
imp 1857 17571
imp 17572 89
imp 1853 17573
imp 17574 89
imp 17565 17575
imp 17576 89
imp 17577 3740
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
= 3850 17244
imp 17583 89
all 17584
imp 17585 89
+ 17249 313
= 17 17587
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
imp 17586 17592
imp 17593 89
imp 17594 89
imp 17241 17595
imp 17596 89
imp 17597 89
imp 2023 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17582 17606
imp 17563 17607
imp 713 17308
all 17609
all 17610
imp 17611 3809
imp 17612 89
imp 17613 89
imp 2023 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 2797 17308
all 17623
all 17624
imp 17625 3863
imp 17626 89
imp 17627 89
imp 2023 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 3575 17636
imp 17622 17637
all 17638
imp 17359 3793
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 17644 3593
imp 17644 89
imp 17646 3607
imp 17647 89
imp 17645 17648
imp 17649 89
imp 355 17650
imp 713 17651
all 17652
all 17653
imp 17654 3809
imp 17655 89
imp 17656 89
imp 2023 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 3787 3821
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 2797 17651
all 17671
all 17672
imp 17673 3863
imp 17674 89
imp 17675 89
imp 2023 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
imp 17670 17684
imp 17665 17685
all 17686
all 17687
imp 17406 3772
= 17414 3776
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 4926 17694
imp 17695 89
imp 17413 17696
imp 17697 89
imp 17689 17698
imp 17699 89
imp 17700 3793
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 3593
imp 17705 89
imp 17707 3607
imp 17708 89
imp 17706 17709
imp 17710 89
imp 355 17711
imp 713 17712
all 17713
all 17714
imp 17715 3809
imp 17716 89
imp 17717 89
imp 2023 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
imp 3449 1459
= 3893 1471
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 3304 17732
imp 17733 89
imp 3454 17734
imp 17735 89
imp 17727 17736
imp 17737 89
imp 17738 3821
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 2797 17712
all 17744
all 17745
imp 17746 3863
imp 17747 89
imp 17748 89
imp 2023 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 17743 17757
imp 17726 17758
all 17759
all 17760
all 17761
spec 3880 394 4713
spec 17762 142 17763
spec 17688 127 17764
spec 17639 17 17765
spec 17608 5 17766
mp 3974 17767 4713
mp 3944 17768 4713
mp 17217 17536 17769
intro 17770
mp 4002 4713 17771
= 592 2150
imp 17773 89
all 17774
imp 17775 89
+ 2155 142
= 17 17777
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
imp 17776 17782
imp 17783 89
imp 17784 89
imp 3989 17785
imp 17786 89
imp 17787 89
imp 2023 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
spec 17295 5 17534
mp 4001 17797 4713
imp 17582 89
imp 17799 17293
imp 17563 17800
imp 17625 3831
imp 17802 89
imp 17803 89
imp 2023 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 3595 17812
imp 17622 17813
all 17814
imp 17670 89
imp 17673 3831
imp 17817 89
imp 17818 89
imp 2023 17819
imp 17820 89
imp 17821 89
all 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 17816 17827
imp 17665 17828
all 17829
all 17830
imp 17743 89
imp 17746 3831
imp 17833 89
imp 17834 89
imp 2023 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17832 17843
imp 17726 17844
all 17845
all 17846
all 17847
spec 3848 394 4713
spec 17848 142 17849
spec 17831 127 17850
spec 17815 17 17851
spec 17801 5 17852
mp 3974 17853 4713
mp 3946 17854 4713
mp 17796 17798 17855
intro 17856
mp 4003 17772 17857
intro 17858
intro 17859
intro 17860
gen 17861
gen 17862
gen 17863
gen 17864
gen 17865
gen 17866
mp 4014 17192 17867
intro 17868
imp 4001 119
imp 17796 17870
all 17871
all 17872
imp 3978 17873
all 17874
imp 3569 3805
all 17876
all 17877
imp 9620 89
imp 17878 17879
imp 17880 89
imp 17881 89
imp 2023 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17878 3616
imp 17891 89
imp 17892 89
imp 2023 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 119
imp 17890 17902
all 17903
all 17904
ind 3978
imp 3569 3923
all 17907
all 17908
imp 17909 3616
imp 17910 89
imp 17911 89
imp 2023 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 206
imp 4627 3570
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17926 3593
imp 17926 89
imp 17928 3607
imp 17929 89
imp 17927 17930
imp 17931 89
imp 355 17932
imp 3569 17933
all 17934
all 17935
imp 17936 3616
imp 17937 89
imp 17938 89
imp 2023 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 17947 206
all 17948
imp 4209 844
= 4222 856
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 4220 17955
imp 17956 89
imp 4216 17957
imp 17958 89
imp 17950 17959
imp 17960 89
imp 17961 3570
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 3593
imp 17966 89
imp 17968 3607
imp 17969 89
imp 17967 17970
imp 17971 89
imp 355 17972
imp 3569 17973
all 17974
all 17975
imp 17976 3616
imp 17977 89
imp 17978 89
imp 2023 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 206
all 17988
all 17989
spec 3631 142 4713
spec 17990 127 17991
spec 17949 17 17992
spec 17921 1 17993
mp 17901 17994 4713
subst 967 1 0 17995 10100
spec 17921 5 17993
mp 17890 17997 4713
subst 1196 0 1 17996 17998
intro 17999
intro 18000
gen 18001
gen 18002
mp 17905 17906 18003
= 17 208
imp 17582 18005
imp 17799 1196
imp 18007 89
imp 18006 18008
imp 18009 89
imp 18010 89
imp 17563 18011
imp 18012 89
imp 18013 89
all 18014
imp 2952 17308
all 18016
all 18017
imp 4482 89
imp 18018 18019
imp 18020 89
imp 18021 89
imp 2023 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
= 1 17566
imp 842 18031
* 720 1877
= 855 18033
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 853 18038
imp 18039 89
imp 849 18040
imp 18041 89
imp 18032 18042
imp 18043 89
imp 18044 3570
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18049 209
imp 18049 89
imp 18051 119
imp 18052 89
imp 18050 18053
imp 18054 89
imp 18055 89
imp 18030 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 17293 18061
= 1 856
imp 3691 18063
* 753 591
= 3775 18065
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
imp 2989 18070
imp 18071 89
imp 3696 18072
imp 18073 89
imp 18064 18074
imp 18075 89
imp 18076 3793
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18081 209
imp 18081 89
imp 18083 119
imp 18084 89
imp 18082 18085
imp 18086 89
imp 18087 89
imp 17401 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
imp 17812 18093
all 18094
= 1 3776
imp 3449 18096
* 2110 591
= 3893 18098
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 3304 18103
imp 18104 89
imp 3454 18105
imp 18106 89
imp 18097 18107
imp 18108 89
imp 18109 3939
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 209
imp 18114 89
imp 18116 119
imp 18117 89
imp 18115 18118
imp 18119 89
imp 18120 89
imp 17463 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 17827 18126
all 18127
all 18128
imp 4606 1800
= 4615 1802
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 3151 18135
imp 18136 89
imp 4613 18137
imp 18138 89
imp 18130 18139
imp 18140 89
imp 18141 3939
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 209
imp 18146 89
imp 18148 119
imp 18149 89
imp 18147 18150
imp 18151 89
imp 18152 89
imp 17523 18153
imp 18154 89
imp 18155 89
all 18156
imp 18157 89
imp 17843 18158
all 18159
all 18160
all 18161
spec 3961 394 4713
spec 18162 142 18163
spec 18129 127 18164
spec 18095 17 18165
spec 18062 5 18166
mp 17796 18167 4713
imp 18049 18005
imp 18051 1196
imp 18170 89
imp 18169 18171
imp 18172 89
imp 18173 89
imp 18030 18174
imp 18175 89
imp 18176 89
all 18177
imp 4208 17376
all 18179
all 18180
imp 10152 89
imp 18181 18182
imp 18183 89
imp 18184 89
imp 2023 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
= 1 18033
imp 3691 18194
* 753 873
= 3775 18196
imp 18197 89
all 18198
imp 18199 89
imp 18200 89
imp 2989 18201
imp 18202 89
imp 3696 18203
imp 18204 89
imp 18195 18205
imp 18206 89
imp 18207 3793
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 209
imp 18212 89
imp 18214 119
imp 18215 89
imp 18213 18216
imp 18217 89
imp 18218 89
imp 18193 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 17335 18224
imp 2797 17376
all 18226
all 18227
imp 18228 3831
imp 18229 89
imp 18230 89
imp 2023 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
= 6775 5
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 17426 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 18249 3593
imp 18249 89
imp 18251 3607
imp 18252 89
imp 18250 18253
imp 18254 89
imp 355 18255
imp 2863 18256
all 18257
all 18258
imp 18259 3927
imp 18260 89
imp 18261 89
imp 2023 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18109 3911
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 18275 209
imp 18275 89
imp 18277 119
imp 18278 89
imp 18276 18279
imp 18280 89
imp 18281 89
imp 18270 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 18239 18287
all 18288
imp 17426 3793
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
imp 18294 3593
imp 18294 89
imp 18296 3607
imp 18297 89
imp 18295 18298
imp 18299 89
imp 355 18300
imp 2797 18301
all 18302
all 18303
imp 18304 3831
imp 18305 89
imp 18306 89
imp 2023 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
* 3181 183
= 1 18316
imp 17469 18317
* 3188 313
= 17475 18319
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
imp 5429 18324
imp 18325 89
imp 17474 18326
imp 18327 89
imp 18318 18328
imp 18329 89
imp 18330 3911
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
imp 18335 3593
imp 18335 89
imp 18337 3607
imp 18338 89
imp 18336 18339
imp 18340 89
imp 355 18341
imp 2863 18342
all 18343
all 18344
imp 18345 3927
imp 18346 89
imp 18347 89
imp 2023 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
= 1 3894
imp 4606 18357
* 2336 591
= 4615 18359
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
imp 3151 18364
imp 18365 89
imp 4613 18366
imp 18367 89
imp 18358 18368
imp 18369 89
imp 18370 3939
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 209
imp 18375 89
imp 18377 119
imp 18378 89
imp 18376 18379
imp 18380 89
imp 18381 89
imp 18356 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 18315 18387
all 18388
all 18389
imp 17469 3772
= 17475 3776
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
imp 5429 18396
imp 18397 89
imp 17474 18398
imp 18399 89
imp 18391 18400
imp 18401 89
imp 18402 3793
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
imp 18407 3593
imp 18407 89
imp 18409 3607
imp 18410 89
imp 18408 18411
imp 18412 89
imp 355 18413
imp 2797 18414
all 18415
all 18416
imp 18417 3831
imp 18418 89
imp 18419 89
imp 2023 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
all 18426
imp 18427 89
imp 7409 3890
= 7418 3894
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
imp 5549 18434
imp 18435 89
imp 7416 18436
imp 18437 89
imp 18429 18438
imp 18439 89
imp 18440 3911
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18445 3593
imp 18445 89
imp 18447 3607
imp 18448 89
imp 18446 18449
imp 18450 89
imp 355 18451
imp 2863 18452
all 18453
all 18454
imp 18455 3927
imp 18456 89
imp 18457 89
imp 2023 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 4209 1800
= 4222 1802
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
imp 4220 18472
imp 18473 89
imp 4216 18474
imp 18475 89
imp 18467 18476
imp 18477 89
imp 18478 3939
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
imp 18483 209
imp 18483 89
imp 18485 119
imp 18486 89
imp 18484 18487
imp 18488 89
imp 18489 89
imp 18466 18490
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
imp 18428 18495
all 18496
all 18497
all 18498
spec 3961 542 4713
spec 18499 394 18500
spec 18390 142 18501
spec 18289 127 18502
spec 18225 5 18503
mp 17269 18504 4713
mp 18170 4713 4713
intro 18506
intro 18507
mp 18172 4713 18508
intro 18509
dne 18510
mp 18051 18511 4713
subst 920 17 1 18512 9978
imp 4430 89
imp 18018 18514
imp 18515 89
imp 18516 89
imp 2023 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
= 820 10139
imp 18526 89
all 18527
imp 18528 89
+ 10144 394
= 17 18530
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
imp 18529 18535
imp 18536 89
imp 18537 89
imp 18181 18538
imp 18539 89
imp 18540 89
imp 2023 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18193 1196
imp 18549 18550
imp 3300 18256
all 18552
all 18553
imp 2985 89
imp 18554 18555
imp 18556 89
imp 18557 89
imp 2023 18558
imp 18559 89
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 3015 89
imp 18554 18567
imp 18568 89
imp 18569 89
imp 2023 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 119
imp 18566 18579
all 18580
spec 18581 5 4713
spec 18551 1 18582
mp 18525 18583 4713
mp 18030 18584 4713
subst 1196 1 17 18513 18585
= 127 6
imp 18049 18587
imp 18051 1195
imp 18589 89
imp 18588 18590
mp 18589 4713 4713
intro 18592
intro 18593
mp 18591 4713 18594
intro 18595
dne 18596
mp 18051 18597 4713
subst 9718 5 17 18586 18598
mp 16239 4713 18599
intro 18600
= 183 1
mp 18169 4713 4713
intro 18603
intro 18604
mp 18172 4713 18605
intro 18606
dne 18607
mp 18049 18608 4713
subst 920 17 208 18609 9978
= 183 208
refl 6
law 18612
subst 18611 5 1 18585 18613
subst 18602 208 17 18610 18614
mp 18588 4713 4713
intro 18616
intro 18617
mp 18591 4713 18618
intro 18619
dne 18620
mp 18049 18621 4713
subst 9718 6 17 18615 18622
mp 16239 4713 18623
intro 18624
mp 18051 18601 18625
intro 18626
dne 18627
intro 18628
mp 18173 4713 4713
intro 18630
intro 18631
mp 18175 4713 18632
intro 18633
dne 18634
mp 18173 18629 18635
intro 18636
mp 18030 4713 4713
intro 18638
intro 18639
mp 18175 4713 18640
intro 18641
dne 18642
mp 18030 18637 18643
intro 18644
mp 18176 18645 4713
mp 16239 4713 18646
intro 18647
gen 18648
mp 18178 18505 18649
intro 18650
dne 18651
intro 18652
mp 18010 4713 4713
intro 18654
intro 18655
mp 18012 4713 18656
intro 18657
dne 18658
mp 18010 18653 18659
intro 18660
mp 17563 4713 4713
intro 18662
intro 18663
mp 18012 4713 18664
intro 18665
dne 18666
mp 17563 18661 18667
intro 18668
mp 18013 18669 4713
mp 37 4713 18670
intro 18671
gen 18672
mp 18015 18168 18673
intro 18674
dne 18675
intro 18676
intro 18677
gen 18678
gen 18679
intro 18680
gen 18681
mp 17875 18004 18682
gen 18683
gen 18684
gen 18685
mp 3982 17869 18686
intro 18687
imp 18015 89
= 127 208
imp 18049 18690
= 127 1
imp 18051 18692
imp 18693 89
imp 18691 18694
imp 18695 89
imp 18696 89
imp 18030 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
* 593 17
s 18703
= 7 18704
imp 18705 89
all 18706
imp 18707 89
* 1 18704
+ 18709 5
= 127 18710
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
imp 18708 18715
imp 18716 89
imp 18717 89
all 18718
= 394 348
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
imp 337 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
all 18729
spec 365 5 4713
spec 18730 1 18731
spec 363 127 18732
= 142 208
imp 18212 18734
imp 18214 9718
imp 18736 89
imp 18735 18737
imp 18738 89
imp 18739 89
imp 18193 18740
imp 18741 89
imp 18742 89
all 18743
imp 18744 89
spec 18743 1 4713
= 142 2016
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
imp 2014 18751
imp 18752 89
= 542 348
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
imp 337 18758
imp 18759 89
= 542 3586
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
imp 3584 18765
imp 18766 89
imp 17231 18767
= 542 3600
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
imp 3599 18773
imp 18774 89
imp 17233 18775
imp 18776 89
imp 18768 18777
imp 18778 89
imp 18760 18779
imp 2871 18780
all 18781
all 18782
= 184 2316
imp 18784 89
all 18785
imp 18786 89
+ 2321 17
= 142 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 18787 18793
imp 18794 89
imp 18795 89
imp 18783 18796
imp 18797 89
imp 18798 89
imp 18753 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
spec 18028 17 4713
s 14945
= 246 18806
imp 18807 89
all 18808
imp 18809 89
* 1 18806
+ 18811 0
= 127 18812
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
imp 18810 18817
imp 18818 89
* 3578 142
s 18820
= 3577 18821
imp 18822 89
all 18823
imp 18824 89
* 1 18821
+ 18826 6
= 394 18827
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
imp 18825 18832
imp 18833 89
imp 3916 18834
= 7 18821
imp 18836 89
all 18837
imp 18838 89
+ 18826 5
= 394 18840
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
imp 18839 18845
imp 18846 89
imp 3918 18847
imp 18848 89
imp 18835 18849
imp 18850 89
imp 777 18851
imp 2863 18852
all 18853
all 18854
imp 18855 18718
imp 18856 89
imp 18857 89
imp 18819 18858
imp 18859 89
spec 18802 5 4713
mp 18819 4713 4713
imp 18370 17226
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
* 2045 394
s 18868
= 3577 18869
imp 18870 89
all 18871
imp 18872 89
* 1 18869
+ 18874 6
= 542 18875
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
imp 18873 18880
imp 18881 89
imp 18867 18882
imp 18867 89
= 7 18869
imp 18885 89
all 18886
imp 18887 89
+ 18874 5
= 542 18889
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
imp 18888 18894
imp 18895 89
imp 18884 18896
imp 18897 89
imp 18883 18898
imp 18899 89
imp 1943 18900
imp 3667 18901
* 3578 542
s 18903
= 3577 18904
imp 18905 89
all 18906
imp 18907 89
* 1 18904
+ 18909 6
= 549 18910
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 18908 18915
imp 18916 89
imp 17301 18917
= 7 18904
imp 18919 89
all 18920
imp 18921 89
+ 18909 5
= 549 18923
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
imp 18922 18928
imp 18929 89
imp 17303 18930
imp 18931 89
imp 18918 18932
imp 18933 89
imp 558 18934
imp 9455 18935
all 18936
spec 18937 5 4713
spec 18902 1 18938
= 2446 873
imp 18940 89
all 18941
imp 18942 89
= 2618 5
imp 18944 89
all 18945
imp 18946 89
imp 18947 2674
imp 2616 18948
= 592 17
imp 18950 89
all 18951
imp 18952 89
imp 123 1487
imp 18953 18954
all 18955
spec 140 6 4713
spec 18956 542 18957
spec 18949 1877 18958
mp 2863 18959 4713
spec 117 542 4713
mp 18943 18960 18961
mp 3986 18939 18962
mp 777 18963 4713
intro 18964
intro 18965
gen 18966
gen 18967
mp 18855 4713 18968
mp 18717 18969 4713
intro 18970
mp 18857 18862 18971
intro 18972
mp 18860 18861 18973
intro 18974
mp 18804 18805 18975
intro 18976
mp 18030 4713 18977
* 2148 17
s 18979
= 3577 18980
imp 18981 89
all 18982
imp 18983 89
* 1 18980
+ 18985 6
= 127 18986
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18984 18991
imp 18992 89
= 592 18980
imp 18994 89
all 18995
imp 18996 89
+ 18985 142
= 127 18998
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
imp 18997 19003
imp 19004 89
* 17242 127
s 19006
= 820 19007
imp 19008 89
all 19009
imp 19010 89
* 1 19007
+ 19012 394
= 142 19013
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
imp 19011 19018
imp 19019 89
= 7 19007
imp 19021 89
all 19022
imp 19023 89
+ 19012 5
= 142 19025
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
imp 19024 19030
imp 19031 89
imp 19032 9718
imp 19020 19033
* 9415 142
s 19035
= 184 19036
imp 19037 89
all 19038
imp 19039 89
* 1 19036
+ 19041 17
= 394 19042
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
imp 19040 19047
imp 19048 89
= 7 19036
imp 19050 89
all 19051
imp 19052 89
+ 19041 5
= 394 19054
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 19053 19059
imp 19060 89
imp 19061 119
imp 19049 19062
all 19063
= 184 414
imp 19065 89
all 19066
imp 19067 89
+ 1935 17
= 542 19069
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
imp 19068 19074
imp 19075 89
imp 1943 119
imp 19076 19077
all 19078
all 19079
= 549 492
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 490 19085
imp 19086 89
= 549 647
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 646 19092
imp 19093 89
imp 19094 119
imp 19087 19095
all 19096
all 19097
all 19098
spec 660 17 4713
spec 19099 5 19100
spec 19080 591 19101
spec 19064 127 19102
spec 19034 208 19103
mp 19005 19104 4713
imp 18049 18993
= 7 18980
imp 19107 89
all 19108
imp 19109 89
+ 18985 5
= 127 19111
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
imp 19110 19116
imp 19117 89
imp 18051 19118
imp 19119 89
imp 19106 19120
= 820 593
imp 19122 89
all 19123
imp 19124 89
= 1878 1877
imp 19126 89
all 19127
imp 19128 89
* 1877 127
s 19130
= 7 19131
imp 19132 89
all 19133
imp 19134 89
* 1 19131
+ 19136 5
= 142 19137
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
imp 19135 19142
imp 19143 89
= 3577 19007
imp 19145 89
all 19146
imp 19147 89
+ 19012 6
= 142 19149
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 19148 19154
imp 19155 89
imp 18212 19156
imp 18214 19032
imp 19158 89
imp 19157 19159
imp 19160 89
imp 19144 19161
imp 19129 19162
imp 3986 18852
all 19164
spec 19165 142 4713
spec 19163 1 19166
spec 107 591 4713
mp 19125 19167 19168
mp 18717 19169 4713
mp 19106 4713 4713
intro 19171
intro 19172
mp 19121 19170 19173
intro 19174
dne 19175
mp 18049 19176 4713
mp 18993 19105 19177
intro 19178
mp 18691 4713 19179
spec 19034 1 19103
mp 19005 19181 4713
mp 19119 4713 4713
intro 19183
intro 19184
mp 19121 19170 19185
intro 19186
dne 19187
mp 18051 19188 4713
mp 19118 19182 19189
intro 19190
mp 18693 19180 19191
intro 19192
mp 18696 18978 19193
intro 19194
mp 18699 18746 19195
intro 19196
mp 18745 4713 19197
intro 19198
gen 19199
mp 18719 18733 19200
intro 19201
dne 19202
intro 19203
mp 2296 4713 4713
intro 19205
intro 19206
mp 3832 4713 19207
intro 19208
dne 19209
mp 2296 19204 19210
intro 19211
mp 3830 4713 4713
intro 19213
intro 19214
mp 3832 4713 19215
intro 19216
dne 19217
mp 3830 19212 19218
intro 19219
mp 3833 4713 4713
intro 19221
intro 19222
mp 3835 4713 19223
intro 19224
dne 19225
mp 3833 19220 19226
intro 19227
mp 2023 4713 4713
intro 19229
intro 19230
mp 3835 4713 19231
intro 19232
dne 19233
mp 2023 19228 19234
intro 19235
mp 3836 19236 4713
mp 18702 4713 19237
intro 19238
gen 19239
mp 3838 4713 19240
intro 19241
dne 19242
mp 18689 4713 19243
intro 19244
gen 19245
mp 3841 4713 19246
intro 19247
dne 19248
intro 19249
gen 19250
gen 19251
gen 19252
gen 19253
gen 19254
mp 3962 18688 19255
intro 19256
imp 3842 89
all 19258
imp 19259 89
imp 3884 19260
all 19261
imp 3627 89
all 19263
imp 19264 89
ind 3884
spec 19263 0 4713
imp 867 3740
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 3593
imp 19272 89
imp 19274 3607
imp 19275 89
imp 19273 19276
imp 19277 89
imp 355 19278
imp 3569 19279
all 19280
all 19281
imp 19282 3756
imp 19283 89
imp 19284 89
imp 2023 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 3691 1848
= 3775 1860
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
imp 2989 19299
imp 19300 89
imp 3696 19301
imp 19302 89
imp 19294 19303
imp 19304 89
imp 19305 3740
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 19310 3593
imp 19310 89
imp 19312 3607
imp 19313 89
imp 19311 19314
imp 19315 89
imp 355 19316
imp 3569 19317
all 19318
all 19319
imp 19320 3756
imp 19321 89
imp 19322 89
imp 2023 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
all 19331
spec 3769 17 4713
spec 19332 5 19333
spec 19293 1 19334
mp 3767 19267 19335
intro 19336
mp 19265 19266 19337
imp 4001 89
all 19339
imp 19340 89
spec 19339 1 4713
imp 3946 4001
imp 3938 19343
imp 713 17238
all 19345
all 19346
imp 19347 3809
imp 19348 89
imp 19349 89
imp 2023 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
imp 2797 17238
all 19359
all 19360
imp 19361 3831
imp 19362 89
imp 19363 89
imp 2023 19364
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
imp 3747 19372
imp 19358 19373
all 19374
imp 4234 3793
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 3593
imp 19380 89
imp 19382 3607
imp 19383 89
imp 19381 19384
imp 19385 89
imp 355 19386
imp 713 19387
all 19388
all 19389
imp 19390 3809
imp 19391 89
imp 19392 89
imp 2023 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 867 3821
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
imp 2797 19387
all 19408
all 19409
imp 19410 3831
imp 19411 89
imp 19412 89
imp 2023 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19407 19421
imp 19401 19422
all 19423
all 19424
imp 17339 3772
= 17347 3776
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
imp 4842 19431
imp 19432 89
imp 17346 19433
imp 19434 89
imp 19426 19435
imp 19436 89
imp 19437 3793
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 3593
imp 19442 89
imp 19444 3607
imp 19445 89
imp 19443 19446
imp 19447 89
imp 355 19448
imp 713 19449
all 19450
all 19451
imp 19452 3809
imp 19453 89
imp 19454 89
imp 2023 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
imp 3691 1459
= 3775 1471
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
imp 2989 19469
imp 19470 89
imp 3696 19471
imp 19472 89
imp 19464 19473
imp 19474 89
imp 19475 3821
imp 19476 89
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
imp 2797 19449
all 19482
all 19483
imp 19484 3831
imp 19485 89
imp 19486 89
imp 2023 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 19481 19495
imp 19463 19496
all 19497
all 19498
all 19499
spec 3848 142 4713
spec 19500 127 19501
spec 19425 17 19502
spec 19375 5 19503
spec 19344 1 19504
mp 3820 19505 4713
mp 3827 19506 4713
mp 3842 19342 19507
intro 19508
mp 19341 4713 19509
intro 19510
spec 19339 208 4713
= 3850 2150
imp 19513 89
all 19514
imp 19515 89
+ 2155 313
= 17 19517
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
imp 19516 19522
imp 19523 89
imp 19524 89
imp 3989 19525
imp 19526 89
imp 19527 89
imp 2023 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 3944 19536
imp 3938 19537
imp 19361 3863
imp 19539 89
imp 19540 89
imp 2023 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 3745 19549
imp 19358 19550
all 19551
imp 19410 3863
imp 19553 89
imp 19554 89
imp 2023 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19406 19563
imp 19401 19564
all 19565
all 19566
imp 19484 3863
imp 19568 89
imp 19569 89
imp 2023 19570
imp 19571 89
imp 19572 89
all 19573
imp 19574 89
imp 19575 89
all 19576
imp 19577 89
imp 19480 19578
imp 19463 19579
all 19580
all 19581
all 19582
spec 3880 142 4713
spec 19583 127 19584
spec 19567 17 19585
spec 19552 5 19586
spec 19538 1 19587
mp 3820 19588 4713
mp 3826 19589 4713
mp 3874 19512 19590
intro 19591
mp 19341 4713 19592
intro 19593
mp 3827 19511 19594
intro 19595
dne 19596
mp 19341 4713 19597
intro 19598
gen 19599
mp 3883 4713 19600
intro 19601
dne 19602
intro 19603
gen 19604
mp 19262 19338 19605
gen 19606
gen 19607
gen 19608
mp 3888 19257 19609
intro 19610
+ 2148 1
= 19612 17244
imp 19613 89
all 19614
imp 19615 89
+ 17249 593
= 17 19617
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
imp 19616 19622
imp 19623 89
imp 19624 89
imp 17241 19625
imp 19626 89
imp 19627 89
imp 2023 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 2965 355
imp 17221 19637
all 19638
all 19639
imp 19640 89
imp 19624 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
all 19647
imp 558 355
imp 9455 19649
all 19650
all 19651
imp 19652 89
imp 9524 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
= 753 722
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
imp 719 19666
imp 19667 89
imp 19668 355
imp 713 19669
all 19670
all 19671
imp 19672 89
imp 709 19673
imp 19674 89
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
all 19679
imp 19680 89
all 19681
all 19682
spec 745 5 4713
spec 19683 1 19684
spec 743 313 19685
spec 19661 183 19686
+ 17242 1
= 19688 9417
imp 19689 89
all 19690
imp 19691 89
+ 9422 1877
= 17 19693
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
imp 19692 19698
imp 19699 89
imp 19700 89
imp 17311 19701
imp 19702 89
imp 19703 89
imp 2023 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
= 184 9431
imp 19713 89
all 19714
imp 19715 89
imp 19716 17376
all 19717
all 19718
+ 9415 1
s 3663
* 19721 5
s 19722
= 19720 19723
imp 19724 89
all 19725
imp 19726 89
* 1 19723
+ 19728 873
= 17 19729
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
imp 19727 19734
imp 19735 89
imp 19736 89
imp 19719 19737
imp 19738 89
imp 19739 89
imp 2023 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
imp 18212 19624
= 820 17244
imp 19750 89
all 19751
imp 19752 89
+ 17249 394
= 17 19754
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
imp 19753 19759
imp 19760 89
imp 18214 19761
imp 19762 89
imp 19749 19763
imp 19764 89
= 127 2016
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
imp 2014 19770
imp 19771 89
= 394 3586
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 3584 19777
imp 19778 89
imp 17301 19779
= 394 3600
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 3599 19785
imp 19786 89
imp 17303 19787
imp 19788 89
imp 19780 19789
imp 19790 89
imp 18726 19791
imp 9455 19792
all 19793
all 19794
= 127 19693
imp 19796 89
all 19797
imp 19798 89
imp 19799 89
imp 19692 19800
imp 19801 89
imp 19802 89
imp 19795 19803
imp 19804 89
imp 19805 89
imp 19772 19806
imp 19807 89
imp 19808 89
all 19809
imp 19810 89
spec 19746 5 4713
spec 19809 1 4713
s 14876
= 246 19814
imp 19815 89
all 19816
imp 19817 89
* 1 19814
+ 19819 0
= 142 19820
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 19818 19825
imp 19826 89
= 246 1877
imp 19828 89
all 19829
imp 19830 89
= 246 873
imp 19832 89
all 19833
imp 19834 89
s 14878
= 7 19836
imp 19837 89
all 19838
imp 19839 89
* 1 19836
+ 19841 5
= 394 19842
imp 19843 89
all 19844
imp 19845 89
imp 19846 89
imp 19840 19847
imp 19848 89
= 7 18806
imp 19850 89
all 19851
imp 19852 89
+ 18811 5
= 127 19854
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
imp 19853 19859
imp 19860 89
imp 19849 19861
imp 19835 19862
spec 19639 0 4713
spec 19863 0 19864
spec 250 394 4713
mp 19831 19865 19866
mp 19827 19867 4713
mp 2023 4713 19868
= 5 549
imp 19870 89
* 3578 394
s 19872
= 3577 19873
imp 19874 89
all 19875
imp 19876 89
* 1 19873
+ 19878 6
= 542 19879
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
imp 19877 19884
imp 19885 89
+ 3578 1
= 19887 3663
imp 19888 89
all 19889
imp 19890 89
= 3850 2970
imp 19892 89
all 19893
imp 19894 89
* 2045 542
s 19896
= 7 19897
imp 19898 89
all 19899
imp 19900 89
* 1 19897
+ 19902 5
= 549 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 19901 19908
imp 19909 89
imp 19910 3448
imp 19895 19911
imp 729 2965
imp 19716 19913
all 19914
spec 19915 6 4713
spec 19912 208 19916
= 3850 6
imp 19918 89
all 19919
imp 19920 89
imp 2674 19921
spec 190 6 4713
spec 19922 549 19923
mp 2871 19924 4713
mp 19891 19917 19925
imp 17231 19886
= 7 19873
imp 19928 89
all 19929
imp 19930 89
+ 19878 5
= 542 19932
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
imp 19931 19937
imp 19938 89
imp 17233 19939
imp 19940 89
imp 19927 19941
= 1 4616
imp 4209 19943
* 3059 591
= 4222 19945
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
imp 4220 19950
imp 19951 89
imp 4216 19952
imp 19953 89
imp 19944 19954
imp 19955 89
imp 19956 17296
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
= 3577 19897
imp 19962 89
all 19963
imp 19964 89
+ 19902 6
= 549 19966
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 19965 19971
imp 19972 89
imp 19961 19973
imp 19961 89
imp 19975 19910
imp 19976 89
imp 19974 19977
imp 19978 89
imp 2042 19979
imp 4588 19980
* 3578 549
s 19982
= 3577 19983
imp 19984 89
all 19985
imp 19986 89
* 1 19983
+ 19988 6
= 720 19989
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
imp 19987 19994
imp 19995 89
imp 17369 19996
= 7 19983
imp 19998 89
all 19999
imp 20000 89
+ 19988 5
= 720 20002
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
imp 20001 20007
imp 20008 89
imp 17371 20009
imp 20010 89
imp 19997 20011
imp 20012 89
imp 729 20013
imp 4208 20014
all 20015
spec 20016 5 4713
spec 19981 1 20017
mp 2871 20018 4713
all 19915
= 184 3070
imp 20021 89
all 20022
imp 20023 89
imp 20024 763
all 20025
all 20026
= 695 2970
imp 20028 89
all 20029
imp 20030 89
imp 654 2042
imp 20031 20032
imp 20027 20033
= 184 3087
imp 20035 89
all 20036
imp 20037 89
imp 2812 729
imp 20038 20039
all 20040
all 20041
imp 19716 2966
imp 20042 20043
all 20044
imp 2612 762
imp 541 20046
all 20047
all 20048
imp 558 762
imp 770 20050
imp 20049 20051
all 20052
all 20053
= 2110 551
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
imp 548 20059
imp 20060 89
imp 3218 20061
imp 541 20062
all 20063
all 20064
imp 6340 2812
imp 770 20066
imp 20065 20067
all 20068
all 20069
all 20070
imp 5501 558
imp 541 20072
all 20073
all 20074
imp 777 2612
imp 770 20076
imp 20075 20077
all 20078
all 20079
all 20080
all 20081
= 3181 755
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
imp 752 20087
imp 20088 89
imp 20089 558
imp 541 20090
all 20091
all 20092
imp 777 6443
imp 770 20094
imp 20093 20095
all 20096
all 20097
all 20098
all 20099
all 20100
spec 786 394 4713
spec 20101 142 20102
spec 20082 127 20103
spec 20071 17 20104
spec 20054 873 20105
spec 20045 5 20106
spec 20034 1 20107
mp 20020 20108 4713
mp 17221 20109 4713
mp 355 20110 4713
mp 2965 20019 20111
mp 19927 4713 4713
intro 20113
intro 20114
mp 19942 20112 20115
intro 20116
dne 20117
mp 17231 20118 4713
mp 19886 19926 20119
intro 20120
mp 17232 4713 20121
spec 19912 1 19916
mp 19891 20123 19925
mp 19940 4713 4713
intro 20125
intro 20126
mp 19942 20112 20127
intro 20128
dne 20129
mp 17233 20130 4713
mp 19939 20124 20131
intro 20132
mp 17234 20122 20133
intro 20134
intro 20135
= 25 720
imp 20137 89
all 20138
imp 20139 89
imp 1197 2674
imp 136 20141
spec 225 5 4713
spec 20142 549 20143
= 695 6
imp 20145 89
all 20146
imp 20147 89
imp 20148 136
spec 282 5 4713
spec 20149 549 20150
mp 17221 20151 4713
mp 20140 20144 20152
mp 19871 20153 4713
mp 2871 20136 20154
mp 17237 4713 20155
intro 20156
* 2336 6
= 1 20158
imp 4209 20159
= 4222 17340
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
imp 4220 20165
imp 20166 89
imp 4216 20167
imp 20168 89
imp 20160 20169
imp 20170 89
imp 20171 17296
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
* 3576 142
s 20177
= 19887 20178
imp 20179 89
all 20180
imp 20181 89
* 1 20178
+ 20183 183
= 394 20184
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
imp 20182 20189
imp 20190 89
imp 20176 20191
imp 20176 89
= 184 20178
imp 20194 89
all 20195
imp 20196 89
+ 20183 17
= 394 20198
imp 20199 89
all 20200
imp 20201 89
imp 20202 89
imp 20197 20203
imp 20204 89
imp 20193 20205
imp 20206 89
imp 20192 20207
imp 20208 89
subst 940 5 549 4713 6639
* 2336 2970
= 1 20211
imp 4209 20212
* 3059 9431
= 4222 20214
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
imp 4220 20219
imp 20220 89
imp 4216 20221
imp 20222 89
imp 20213 20223
imp 20224 89
imp 20225 17296
imp 20226 89
imp 20227 89
all 20228
imp 20229 89
s 2970
* 20231 142
s 20232
= 3577 20233
imp 20234 89
all 20235
imp 20236 89
* 1 20233
+ 20238 6
= 394 20239
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
imp 20237 20244
imp 20245 89
imp 20230 20246
imp 20230 89
= 7 20233
imp 20249 89
all 20250
imp 20251 89
+ 20238 5
= 394 20253
imp 20254 89
all 20255
imp 20256 89
imp 20257 89
imp 20252 20258
imp 20259 89
imp 20248 20260
imp 20261 89
imp 20247 20262
imp 20263 89
* 3663 127
s 20265
= 7 20266
imp 20267 89
all 20268
imp 20269 89
* 1 20266
+ 20271 5
= 142 20272
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
imp 20270 20277
imp 20278 89
= 874 20266
imp 20280 89
all 20281
imp 20282 89
+ 20271 549
= 142 20284
imp 20285 89
all 20286
imp 20287 89
imp 20288 89
imp 20283 20289
imp 20290 89
* 2970 142
s 20292
= 3788 20293
imp 20294 89
all 20295
imp 20296 89
* 1 20293
+ 20298 720
= 394 20299
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
imp 20297 20304
imp 20305 89
= 7 20293
imp 20307 89
all 20308
imp 20309 89
+ 20298 5
= 394 20311
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 20310 20316
imp 20317 89
imp 20318 15026
imp 20306 20319
* 9431 394
s 20321
= 184 20322
imp 20323 89
all 20324
imp 20325 89
* 1 20322
+ 20327 17
= 542 20328
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
imp 20326 20333
imp 20334 89
= 7 20322
imp 20336 89
all 20337
imp 20338 89
+ 20327 5
= 542 20340
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
imp 20339 20345
imp 20346 89
imp 20347 119
imp 20335 20348
all 20349
imp 2042 119
imp 3274 20351
all 20352
all 20353
= 720 492
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 490 20359
imp 20360 89
= 720 647
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
imp 646 20366
imp 20367 89
imp 20368 119
imp 20361 20369
all 20370
all 20371
all 20372
spec 660 127 4713
spec 20373 17 20374
spec 20354 549 20375
spec 20350 542 20376
spec 20320 1 20377
* 3663 394
s 20379
= 874 20380
imp 20381 89
all 20382
imp 20383 89
* 1 20380
+ 20385 549
= 542 20386
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 20384 20391
imp 20392 89
= 3788 3663
imp 20394 89
all 20395
imp 20396 89
= 3906 2970
imp 20398 89
all 20399
imp 20400 89
* 2970 542
s 20402
= 7 20403
imp 20404 89
all 20405
imp 20406 89
* 1 20403
+ 20408 5
= 549 20409
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20407 20414
imp 20415 89
imp 20416 20318
imp 20401 20417
spec 19915 549 4713
spec 20418 542 20419
spec 107 873 4713
mp 20397 20420 20421
mp 20393 20422 4713
mp 20291 20378 20423
= 184 455
imp 20425 89
all 20426
imp 20427 89
* 1 455
+ 20429 17
= 394 20430
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
imp 20428 20435
imp 20436 89
subst 20437 5 549 4713 4713
mp 20279 20424 20438
subst 20264 542 1 20439 4713
subst 20209 549 5 20210 20440
mp 17237 4713 20441
intro 20442
mp 19871 20157 20443
intro 20444
dne 20445
intro 20446
intro 20447
gen 20448
gen 20449
mp 17241 4713 20450
mp 19624 20451 4713
intro 20452
mp 19627 19869 20453
intro 20454
mp 19630 19813 20455
intro 20456
mp 19811 19812 20457
intro 20458
intro 20459
intro 4713
mp 19749 4713 20461
mp 18212 4713 4713
intro 20463
dne 20464
intro 20465
mp 19762 20462 20466
intro 20467
mp 19765 20460 20468
intro 20469
mp 19640 4713 4713
intro 20471
intro 20472
mp 19642 4713 20473
intro 20474
dne 20475
mp 19640 20470 20476
intro 20477
mp 19624 4713 4713
intro 20479
intro 20480
mp 19642 4713 20481
intro 20482
dne 20483
mp 19624 20478 20484
intro 20485
mp 19643 20486 4713
mp 19748 4713 20487
intro 20488
gen 20489
mp 19645 4713 20490
intro 20491
dne 20492
mp 19712 4713 20493
intro 20494
gen 20495
mp 19648 19687 20496
intro 20497
dne 20498
intro 20499
mp 709 4713 4713
intro 20501
intro 20502
mp 3810 4713 20503
intro 20504
dne 20505
mp 709 20500 20506
intro 20507
mp 3808 4713 4713
intro 20509
intro 20510
mp 3810 4713 20511
intro 20512
dne 20513
mp 3808 20508 20514
intro 20515
mp 3811 4713 4713
intro 20517
intro 20518
mp 3813 4713 20519
intro 20520
dne 20521
mp 3811 20516 20522
intro 20523
mp 3813 4713 19231
intro 20525
dne 20526
mp 2023 20524 20527
intro 20528
mp 3814 20529 4713
mp 19636 4713 20530
intro 20531
gen 20532
mp 3816 4713 20533
intro 20534
dne 20535
mp 17217 4713 20536
intro 20537
gen 20538
mp 3819 4713 20539
intro 20540
dne 20541
intro 20542
intro 20543
gen 20544
gen 20545
gen 20546
gen 20547
gen 20548
mp 3881 19611 20549
intro 20550
imp 19761 89
imp 17241 20552
imp 20553 89
imp 20554 89
imp 2023 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
imp 19761 19641
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
all 20569
spec 19661 17 19686
imp 9430 89
imp 17311 20572
imp 20573 89
imp 20574 89
imp 2023 20575
imp 20576 89
imp 20577 89
all 20578
imp 20579 89
imp 20580 89
all 20581
imp 20582 89
= 874 19723
imp 20584 89
all 20585
imp 20586 89
+ 19728 549
= 17 20588
imp 20589 89
all 20590
imp 20591 89
imp 20592 89
imp 20587 20593
imp 20594 89
imp 20595 89
imp 19719 20596
imp 20597 89
imp 20598 89
imp 2023 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
= 127 9423
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
imp 9421 20612
imp 20613 89
imp 20614 89
imp 19795 20615
imp 20616 89
imp 20617 89
imp 19772 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
spec 20605 5 4713
spec 20621 1 4713
mp 19761 20451 4713
intro 20626
mp 20554 19869 20627
intro 20628
mp 20557 20625 20629
intro 20630
mp 20623 20624 20631
intro 20632
intro 20633
mp 19749 4713 20466
mp 19762 20635 20461
intro 20636
mp 19765 20634 20637
intro 20638
mp 20564 4713 20473
intro 20640
dne 20641
mp 19640 20639 20642
intro 20643
mp 19761 4713 4713
intro 20645
intro 20646
mp 20564 4713 20647
intro 20648
dne 20649
mp 19761 20644 20650
intro 20651
mp 20565 20652 4713
mp 20607 4713 20653
intro 20654
gen 20655
mp 20567 4713 20656
intro 20657
dne 20658
mp 20583 4713 20659
intro 20660
gen 20661
mp 20570 20571 20662
intro 20663
dne 20664
intro 20665
mp 709 20666 20506
intro 20667
mp 3808 20668 20514
intro 20669
mp 3811 20670 20522
intro 20671
mp 2023 20672 20527
intro 20673
mp 3814 20674 4713
mp 20563 4713 20675
intro 20676
gen 20677
mp 3816 4713 20678
intro 20679
dne 20680
mp 17796 4713 20681
intro 20682
gen 20683
mp 3819 4713 20684
intro 20685
dne 20686
intro 20687
intro 20688
gen 20689
gen 20690
gen 20691
gen 20692
gen 20693
mp 3849 20551 20694
intro 20695
= 0 2016
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
imp 2014 20701
imp 20702 89
= 0 348
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 337 20708
imp 20709 89
imp 813 3939
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
= 0 3586
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 3584 20720
imp 20721 89
imp 20715 20722
imp 20715 89
= 0 3600
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 3599 20729
imp 20730 89
imp 20724 20731
imp 20732 89
imp 20723 20733
imp 20734 89
imp 20710 20735
imp 3569 20736
all 20737
all 20738
imp 20703 89
imp 20739 20740
imp 20741 89
imp 20742 89
imp 20703 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
spec 3765 0 4713
* 51 0
s 20750
= 246 20751
imp 20752 89
all 20753
imp 20754 89
* 1 20751
+ 20756 0
= 0 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 20755 20762
imp 20763 89
* 183 0
s 20765
= 7 20766
imp 20767 89
all 20768
imp 20769 89
* 1 20766
+ 20771 5
= 0 20772
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
imp 20770 20777
imp 20778 89
* 3578 0
s 20780
= 3577 20781
imp 20782 89
all 20783
imp 20784 89
* 1 20781
+ 20786 6
= 0 20787
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
imp 20785 20792
imp 20793 89
imp 3826 20794
= 7 20781
imp 20796 89
all 20797
imp 20798 89
+ 20786 5
= 0 20800
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
imp 20799 20805
imp 20806 89
imp 3827 20807
imp 20808 89
imp 20795 20809
imp 20810 89
imp 20779 20811
imp 3569 20812
all 20813
all 20814
imp 20764 89
imp 20815 20816
imp 20817 89
imp 20818 89
imp 20764 20819
imp 20820 89
spec 20746 0 4713
= 9255 20751
spec 20753 0 4713
= 9255 1
= 1 20751
= 20751 208
mul0 51
law 20828
refl 20751
law 20830
subst 20827 20750 0 20829 20831
subst 20826 20751 51 20832 20831
subst 20825 51 20751 20833 9259
mp 20823 20824 20834
intro 20835
mp 20755 4713 20836
* 0 20751
+ 20838 0
= 0 20839
spec 20759 0 4713
= 1 20839
= 20839 1
= 20839 5308
= 20838 1
* 0 51
spec 49 51 4713
= 20838 48
refl 20838
law 20849
subst 20848 20751 51 20832 20850
subst 20845 20846 0 20847 20851
refl 20839
law 20853
subst 20844 20838 0 20852 20854
subst 20843 10102 0 10107 20855
subst 20842 20839 0 20856 20854
mp 20840 20841 20857
intro 20858
mp 20761 20837 20859
intro 20860
mp 20764 4713 20861
= 184 17
imp 20863 89
all 20864
imp 20865 89
spec 196 5 4713
= 2 17
imp 20868 89
all 20869
imp 20870 89
imp 112 2674
imp 3526 20872
spec 18956 0 18957
spec 20873 5 20874
mp 3569 20875 4713
spec 112 5 4713
mp 20871 20876 20877
mp 20866 20867 20878
intro 20879
dne 20880
intro 20881
intro 20882
gen 20883
gen 20884
mp 20815 4713 20885
mp 20764 20886 20861
intro 20887
mp 20818 20862 20888
intro 20889
mp 20821 20822 20890
intro 20891
mp 20748 20749 20892
intro 20893
gen 20894
gen 20895
gen 20896
mp 3770 20696 20897
intro 20898
= 695 873
imp 20900 89
all 20901
imp 20902 89
imp 20903 3717
all 20904
all 20905
all 20906
imp 20907 89
imp 2296 20908
imp 20909 89
imp 20910 89
imp 2023 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
all 20920
imp 20921 89
imp 3736 20922
all 20923
imp 842 206
= 15205 2746
imp 20926 89
imp 2989 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
imp 849 20932
imp 20933 89
imp 20925 20934
imp 20935 89
imp 20936 3469
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
imp 3448 20941
imp 499 20942
imp 3526 20943
all 20944
all 20945
all 20946
imp 20947 89
imp 2251 20948
imp 20949 89
imp 20950 89
imp 2023 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
all 20957
imp 20958 89
imp 20959 89
all 20960
imp 20961 89
ind 3736
spec 20960 0 4713
= 15205 3044
imp 20965 89
imp 2989 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 849 20971
imp 20972 89
imp 20925 20973
imp 20974 89
imp 20975 3469
imp 20976 89
imp 20977 89
all 20978
imp 20979 89
imp 3448 20980
imp 499 20981
imp 3526 20982
all 20983
all 20984
all 20985
imp 20986 89
imp 2023 20987
imp 20988 89
imp 20989 89
imp 2023 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
spec 3564 5 4713
spec 20998 1 20999
mp 3563 20964 21000
intro 21001
mp 20962 20963 21002
imp 3683 89
all 21004
imp 21005 89
imp 1412 206
= 16263 457
imp 21008 89
imp 1468 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
imp 1419 21014
imp 21015 89
imp 21007 21016
imp 21017 89
imp 21018 89
all 21019
= 905 2371
imp 21021 89
imp 453 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
imp 255 21027
imp 21028 89
imp 1166 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
* 6 17
spec 1174 21035 4713
spec 21034 127 21036
imp 4606 206
* 3059 5
+ 21039 1
* 591 2336
= 21040 21041
imp 21042 89
imp 4220 21043
imp 21044 89
imp 21045 89
all 21046
imp 21047 89
imp 4613 21048
imp 21049 89
imp 21038 21050
imp 21051 89
imp 21052 3469
imp 21053 89
imp 21054 89
all 21055
imp 21056 89
imp 3448 21057
imp 499 21058
imp 20031 21059
all 21060
all 21061
all 21062
imp 21063 89
imp 17281 21064
imp 21065 89
imp 21066 89
imp 2023 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 2163 3672
imp 21079 89
imp 21080 89
imp 2023 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
all 21087
imp 21088 89
spec 21076 8 4713
= 18 25
imp 21091 89
imp 3645 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
= 820 2316
imp 21098 89
all 21099
imp 21100 89
+ 2321 394
= 17 21102
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
imp 21101 21107
imp 21108 89
imp 4588 21059
all 21110
all 21111
all 21112
imp 21113 89
imp 21109 21114
imp 21115 89
imp 21116 89
imp 2023 21117
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
all 21123
imp 21124 89
* 593 542
= 4122 21126
imp 21127 89
imp 1857 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 795 21133
imp 21134 89
imp 4120 21135
imp 21136 89
= 5 128
imp 21138 89
imp 21137 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 21144 21075
imp 21125 21145
imp 4209 206
* 3098 5
+ 21148 1
* 591 3059
= 21149 21150
imp 21151 89
imp 4842 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
imp 4216 21157
imp 21158 89
imp 21147 21159
imp 21160 89
imp 21161 3469
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
imp 3448 21166
imp 499 21167
imp 4294 21168
all 21169
all 21170
all 21171
imp 21172 89
imp 4430 21173
imp 21174 89
imp 21175 89
imp 2023 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
* 1877 549
= 3529 21185
imp 21186 89
imp 853 21187
imp 21188 89
imp 21189 89
all 21190
imp 21191 89
imp 1853 21192
imp 21193 89
imp 3527 21194
imp 21195 89
imp 21196 3469
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 9435 21168
all 21202
all 21203
all 21204
imp 21205 89
imp 9524 21206
imp 21207 89
imp 21208 89
imp 2023 21209
imp 21210 89
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
all 21215
imp 21216 89
imp 21201 21217
imp 21184 21218
all 21219
imp 17339 206
* 3181 5
+ 21222 1
= 21223 10649
imp 21224 89
imp 4926 21225
imp 21226 89
imp 21227 89
all 21228
imp 21229 89
imp 17346 21230
imp 21231 89
imp 21221 21232
imp 21233 89
imp 21234 3469
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
imp 3448 21239
imp 499 21240
imp 2616 21241
all 21242
all 21243
all 21244
imp 21245 89
imp 2103 21246
imp 21247 89
imp 21248 89
imp 2023 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 3667 21241
all 21258
all 21259
all 21260
imp 21261 89
imp 3662 21262
imp 21263 89
imp 21264 89
imp 2023 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 20941 21273
imp 21257 21274
all 21275
all 21276
imp 17406 206
* 3188 5
+ 21279 1
= 21280 3457
imp 21281 89
imp 5429 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 17413 21287
imp 21288 89
imp 21278 21289
imp 21290 89
imp 21291 3469
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 3448 21296
imp 499 21297
imp 2616 21298
all 21299
all 21300
all 21301
imp 21302 89
imp 2103 21303
imp 21304 89
imp 21305 89
imp 2023 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
= 3698 2371
imp 21315 89
imp 3304 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 3696 21321
imp 21322 89
imp 3692 21323
imp 21324 89
imp 21325 3469
imp 21326 89
imp 21327 89
all 21328
imp 21329 89
imp 3667 21298
all 21331
all 21332
all 21333
imp 21334 89
imp 3662 21335
imp 21336 89
imp 21337 89
imp 2023 21338
imp 21339 89
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
all 21344
imp 21345 89
imp 21330 21346
imp 21314 21347
all 21348
all 21349
all 21350
spec 3689 142 4713
spec 21351 127 21352
spec 21277 17 21353
spec 21220 5 21354
spec 21146 8 21355
mp 3492 21356 4713
= 8 8
imp 21358 89
imp 21018 21359
imp 21360 89
spec 21095 1 4713
mp 21018 4713 4713
refl 8
law 21364
mp 21358 21363 21365
intro 21366
mp 21361 21362 21367
intro 21368
mp 21097 21357 21369
mp 21089 21090 21370
intro 21371
mp 21078 4713 21372
intro 21373
gen 21374
mp 21020 21037 21375
intro 21376
dne 21377
mp 21006 4713 21378
intro 21379
gen 21380
mp 3735 4713 21381
intro 21382
dne 21383
intro 21384
gen 21385
mp 20924 21003 21386
gen 21387
gen 21388
mp 3739 20899 21389
intro 21390
imp 17257 21064
imp 21392 89
imp 21393 89
imp 2023 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 9470 21206
imp 21403 89
imp 21404 89
imp 2023 21405
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
imp 21410 89
all 21411
imp 21412 89
imp 9455 19637
all 21414
all 21415
imp 21416 89
imp 9470 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 21422 89
all 21423
= 695 19723
imp 21425 89
all 21426
imp 21427 89
+ 19728 127
= 17 21429
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
imp 21428 21434
imp 21435 89
imp 19716 19649
all 21437
all 21438
imp 21439 89
imp 21436 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
spec 743 591 19685
spec 21448 17 21449
= 1878 19723
imp 21451 89
all 21452
imp 21453 89
+ 19728 542
= 17 21455
imp 21456 89
all 21457
imp 21458 89
imp 21459 89
imp 21454 21460
imp 21461 89
= 695 3070
imp 21463 89
all 21464
imp 21465 89
imp 21466 21241
all 21467
all 21468
all 21469
imp 21470 89
imp 21462 21471
imp 21472 89
imp 21473 89
imp 2023 21474
imp 21475 89
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
all 21480
imp 21481 89
* 20231 5
s 21483
= 874 21484
imp 21485 89
all 21486
imp 21487 89
* 1 21484
+ 21489 549
= 17 21490
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
imp 21488 21495
imp 21496 89
= 695 3087
imp 21498 89
all 21499
imp 21500 89
* 591 3181
= 21280 21502
imp 21503 89
imp 5429 21504
imp 21505 89
imp 21506 89
all 21507
imp 21508 89
imp 17413 21509
imp 21510 89
imp 21278 21511
imp 21512 89
imp 21513 3469
imp 21514 89
imp 21515 89
all 21516
imp 21517 89
imp 3448 21518
imp 499 21519
imp 21501 21520
all 21521
all 21522
all 21523
imp 21524 89
imp 21497 21525
imp 21526 89
imp 21527 89
imp 2023 21528
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
= 127 21455
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
imp 21454 21541
imp 21542 89
= 542 492
imp 21544 89
all 21545
imp 21546 89
imp 21547 89
imp 490 21548
imp 21549 89
= 542 3441
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
imp 3440 21555
imp 21556 89
imp 21557 21239
imp 21550 21558
imp 21466 21559
all 21560
all 21561
all 21562
imp 21563 89
imp 21543 21564
imp 21565 89
imp 21566 89
imp 19772 21567
imp 21568 89
imp 21569 89
all 21570
imp 21571 89
spec 21534 5 4713
spec 21570 1 4713
= 246 3663
imp 21575 89
all 21576
imp 21577 89
imp 21578 19862
spec 21415 0 4713
spec 21579 0 21580
spec 250 542 4713
mp 19835 21581 21582
mp 19827 21583 4713
mp 2023 4713 21584
mp 9470 4713 4713
= 17 753
imp 21587 89
= 592 2336
imp 21589 89
all 21590
imp 21591 89
* 2281 549
s 21593
= 7 21594
imp 21595 89
all 21596
imp 21597 89
* 1 21594
+ 21599 5
= 720 21600
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
imp 21598 21605
imp 21606 89
* 593 3098
= 21223 21608
imp 21609 89
imp 4926 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 17346 21615
imp 21616 89
imp 21221 21617
imp 21618 89
imp 21619 21139
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 21607 21624
imp 3058 21625
imp 21592 21626
= 820 3059
imp 21628 89
all 21629
imp 21630 89
* 593 720
s 21632
= 184 21633
imp 21634 89
all 21635
imp 21636 89
* 1 21633
+ 21638 17
= 753 21639
imp 21640 89
all 21641
imp 21642 89
imp 21643 89
imp 21637 21644
imp 21645 89
* 2148 720
s 21647
= 7 21648
imp 21649 89
all 21650
imp 21651 89
* 1 21648
+ 21653 5
= 753 21654
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
imp 21652 21659
imp 21660 89
* 1877 3181
= 21280 21662
imp 21663 89
imp 5429 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
imp 17413 21669
imp 21670 89
imp 21278 21671
imp 21672 89
imp 21673 3469
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
imp 21661 21678
imp 21646 21679
imp 21631 21680
all 21681
= 695 3098
imp 21683 89
all 21684
imp 21685 89
* 2045 753
s 21687
= 7 21688
imp 21689 89
all 21690
imp 21691 89
* 1 21688
+ 21693 5
= 2110 21694
imp 21695 89
all 21696
imp 21697 89
imp 21698 89
imp 21692 21699
imp 21700 89
imp 17469 206
* 5373 5
+ 21703 1
* 591 3188
= 21704 21705
imp 21706 89
imp 5549 21707
imp 21708 89
imp 21709 89
all 21710
imp 21711 89
imp 17474 21712
imp 21713 89
imp 21702 21714
imp 21715 89
imp 21716 3469
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21701 21721
imp 3401 21722
imp 21686 21723
all 21724
all 21725
spec 21726 17 4713
spec 21682 5 21727
spec 21627 1 21728
mp 4294 21729 4713
imp 20038 763
all 21731
all 21732
= 184 4823
imp 21734 89
all 21735
imp 21736 89
imp 21737 20039
all 21738
all 21739
= 592 3070
imp 21741 89
all 21742
imp 21743 89
= 7 3045
imp 21745 89
all 21746
imp 21747 89
+ 3050 5
= 720 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 21748 21754
imp 21755 89
imp 2385 21756
imp 21744 21757
imp 21740 21758
= 184 4907
imp 21760 89
all 21761
imp 21762 89
imp 21763 20046
all 21764
all 21765
imp 20038 20050
imp 21766 21767
all 21768
imp 3218 2812
imp 541 21770
all 21771
all 21772
imp 729 2812
imp 770 21774
imp 21773 21775
all 21776
all 21777
= 2336 551
imp 21779 89
all 21780
imp 21781 89
imp 21782 89
imp 548 21783
imp 21784 89
imp 5501 21785
imp 541 21786
all 21787
all 21788
= 753 673
imp 21790 89
all 21791
imp 21792 89
imp 21793 89
imp 671 21794
imp 21795 89
imp 21796 2612
imp 770 21797
imp 21789 21798
all 21799
all 21800
all 21801
imp 6380 558
imp 541 21803
all 21804
all 21805
imp 777 3218
imp 770 21807
imp 21806 21808
all 21809
all 21810
all 21811
all 21812
= 3188 755
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
imp 752 21818
imp 21819 89
imp 21820 558
imp 541 21821
all 21822
all 21823
= 3098 551
imp 21825 89
all 21826
imp 21827 89
imp 21828 89
imp 548 21829
imp 21830 89
imp 777 21831
imp 770 21832
imp 21824 21833
all 21834
all 21835
all 21836
all 21837
all 21838
spec 786 542 4713
spec 21839 394 21840
spec 21813 142 21841
spec 21802 127 21842
spec 21778 2970 21843
spec 21769 17 21844
spec 21759 5 21845
mp 21733 21846 4713
= 5270 9431
imp 21848 89
all 21849
imp 21850 89
+ 2336 1
= 21852 5
imp 21853 89
all 21854
imp 21855 89
imp 21856 1487
imp 21592 21857
= 820 17
imp 21859 89
all 21860
imp 21861 89
imp 123 824
imp 21862 21863
all 21864
spec 140 183 4713
spec 21865 753 21866
spec 21858 2970 21867
mp 4294 21868 4713
spec 117 753 4713
mp 21851 21869 21870
mp 9435 21847 21871
mp 499 21872 4713
mp 3274 21730 21873
= 3850 9431
imp 21875 89
all 21876
imp 21877 89
= 17193 3070
imp 21879 89
all 21880
imp 21881 89
* 2281 394
s 21883
= 7 21884
imp 21885 89
all 21886
imp 21887 89
* 1 21884
+ 21889 5
= 542 21890
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
imp 21888 21895
imp 21896 89
imp 21897 21607
imp 21882 21898
imp 21740 21899
spec 21769 183 21844
spec 21900 1 21901
mp 21733 21902 4713
= 17193 6
imp 21904 89
all 21905
imp 21906 89
imp 1487 21907
spec 190 183 4713
spec 21908 753 21909
mp 4294 21910 4713
mp 21878 21903 21911
mp 3448 21912 4713
mp 19910 21874 21913
intro 21914
= 128 2110
imp 21916 89
all 21917
imp 21918 89
imp 18692 89
imp 21920 1487
imp 665 21921
spec 225 17 4713
spec 21922 753 21923
= 592 6
imp 21925 89
all 21926
imp 21927 89
imp 21928 665
spec 282 17 4713
spec 21929 753 21930
mp 9435 21931 4713
mp 21919 21924 21932
mp 21588 21933 4713
mp 4294 21915 21934
mp 21166 4713 21935
intro 21936
* 9431 142
s 21938
= 184 21939
imp 21940 89
all 21941
imp 21942 89
* 1 21939
+ 21944 17
= 394 21945
imp 21946 89
all 21947
imp 21948 89
imp 21949 89
imp 21943 21950
imp 21951 89
= 21223 6366
imp 21953 89
imp 4926 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 17346 21959
imp 21960 89
imp 21221 21961
imp 21962 89
= 17 128
imp 21964 89
imp 21963 21965
imp 21966 89
imp 21967 89
all 21968
imp 21969 89
subst 920 17 753 4713 9978
* 3087 3098
= 21223 21972
imp 21973 89
imp 4926 21974
imp 21975 89
imp 21976 89
all 21977
imp 21978 89
imp 17346 21979
imp 21980 89
imp 21221 21981
imp 21982 89
imp 21983 21139
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
* 10482 142
s 21989
= 7 21990
imp 21991 89
all 21992
imp 21993 89
* 1 21990
+ 21995 5
= 394 21996
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
imp 21994 22001
imp 22002 89
= 3788 21990
imp 22004 89
all 22005
imp 22006 89
+ 21995 720
= 394 22008
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
imp 22007 22013
imp 22014 89
* 3071 394
s 22016
= 3906 22017
imp 22018 89
all 22019
imp 22020 89
* 1 22017
+ 22022 753
= 542 22023
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
imp 22021 22028
imp 22029 89
= 7 22017
imp 22031 89
all 22032
imp 22033 89
+ 22022 5
= 542 22035
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
imp 22034 22040
imp 22041 89
imp 22042 15406
imp 22030 22043
* 10854 542
s 22045
= 184 22046
imp 22047 89
all 22048
imp 22049 89
* 1 22046
+ 22051 17
= 549 22052
imp 22053 89
all 22054
imp 22055 89
imp 22056 89
imp 22050 22057
imp 22058 89
= 7 22046
imp 22060 89
all 22061
imp 22062 89
+ 22051 5
= 549 22064
imp 22065 89
all 22066
imp 22067 89
imp 22068 89
imp 22063 22069
imp 22070 89
imp 22071 119
imp 22059 22072
all 22073
= 184 1955
imp 22075 89
all 22076
imp 22077 89
+ 1960 17
= 720 22079
imp 22080 89
all 22081
imp 22082 89
imp 22083 89
imp 22078 22084
imp 22085 89
imp 1968 119
imp 22086 22087
all 22088
all 22089
= 753 492
imp 22091 89
all 22092
imp 22093 89
imp 22094 89
imp 490 22095
imp 22096 89
= 753 647
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
imp 646 22102
imp 22103 89
imp 22104 119
imp 22097 22105
all 22106
all 22107
all 22108
spec 660 142 4713
spec 22109 127 22110
spec 22090 2970 22111
spec 22074 549 22112
spec 22044 1 22113
mp 22015 22114 4713
* 3576 394
s 22116
= 184 22117
imp 22118 89
all 22119
imp 22120 89
* 1 22117
+ 22122 17
= 542 22123
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
imp 22121 22128
imp 22129 89
subst 22130 17 753 4713 4713
mp 22003 22115 22131
= 753 8
imp 22133 89
imp 21983 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
= 3906 21939
imp 22140 89
all 22141
imp 22142 89
+ 21944 753
= 394 22144
imp 22145 89
all 22146
imp 22147 89
imp 22148 89
imp 22143 22149
imp 22150 89
* 3070 394
s 22152
= 11630 22153
imp 22154 89
all 22155
imp 22156 89
* 1 22153
+ 22158 2110
= 542 22159
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
imp 22157 22164
imp 22165 89
= 7 22153
imp 22167 89
all 22168
imp 22169 89
+ 22158 5
= 542 22171
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
imp 22170 22176
imp 22177 89
= 753 1
imp 22178 22179
imp 22166 22180
* 3087 542
s 22182
= 184 22183
imp 22184 89
all 22185
imp 22186 89
* 1 22183
+ 22188 17
= 549 22189
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 22187 22194
imp 22195 89
= 7 22183
imp 22197 89
all 22198
imp 22199 89
+ 22188 5
= 549 22201
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
imp 22200 22206
imp 22207 89
imp 22208 119
imp 22196 22209
all 22210
spec 22090 753 22111
spec 22211 720 22212
spec 22181 5 22213
* 9431 542
s 22215
= 3906 22216
imp 22217 89
all 22218
imp 22219 89
* 1 22216
+ 22221 753
= 549 22222
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
imp 22220 22227
imp 22228 89
= 11630 9431
imp 22230 89
all 22231
imp 22232 89
= 4240 3070
imp 22234 89
all 22235
imp 22236 89
* 3070 549
s 22238
= 7 22239
imp 22240 89
all 22241
imp 22242 89
* 1 22239
+ 22244 5
= 720 22245
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
imp 22243 22250
imp 22251 89
imp 22252 22178
imp 22237 22253
spec 21732 753 4713
spec 22254 720 22255
spec 107 2970 4713
mp 22233 22256 22257
mp 22229 22258 4713
mp 22151 22214 22259
mp 21952 22260 4713
subst 22139 720 5 22261 4713
subst 21988 549 1 22132 22262
subst 21970 753 17 21971 22263
intro 22264
* 6 394
s 22266
= 695 22267
imp 22268 89
all 22269
imp 22270 89
* 1 22267
+ 22272 127
= 542 22273
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
imp 22271 22278
imp 22279 89
subst 22280 17 753 4713 4713
mp 21952 22265 22281
mp 21166 4713 22282
intro 22283
mp 21588 21937 22284
intro 22285
dne 22286
intro 22287
intro 22288
intro 22289
gen 22290
gen 22291
gen 22292
mp 21205 21586 22293
intro 22294
mp 21404 21585 22295
intro 22296
mp 21407 21574 22297
intro 22298
mp 21572 21573 22299
intro 22300
intro 22301
mp 21416 4713 4713
intro 22303
intro 22304
mp 21418 4713 22305
intro 22306
dne 22307
mp 21416 22302 22308
intro 22309
intro 21586
intro 22311
mp 21418 4713 22312
intro 22313
dne 22314
mp 9470 22310 22315
intro 22316
mp 21419 22317 4713
mp 21536 4713 22318
intro 22319
gen 22320
mp 21421 4713 22321
intro 22322
dne 22323
mp 21482 4713 22324
intro 22325
gen 22326
mp 21424 21450 22327
intro 22328
dne 22329
intro 22330
mp 3480 4713 4713
intro 22332
intro 22333
mp 3482 4713 22334
intro 22335
dne 22336
mp 3480 22331 22337
intro 22338
mp 2103 4713 4713
intro 22340
intro 22341
mp 3482 4713 22342
intro 22343
dne 22344
mp 2103 22339 22345
intro 22346
mp 3483 4713 4713
intro 22348
intro 22349
mp 3485 4713 22350
intro 22351
dne 22352
mp 3483 22347 22353
intro 22354
mp 3485 4713 19231
intro 22356
dne 22357
mp 2023 22355 22358
intro 22359
mp 3486 22360 4713
mp 21413 4713 22361
intro 22362
gen 22363
mp 3488 4713 22364
intro 22365
dne 22366
mp 21402 4713 22367
intro 22368
gen 22369
mp 3491 4713 22370
intro 22371
dne 22372
intro 22373
intro 22374
gen 22375
gen 22376
gen 22377
gen 22378
gen 22379
mp 3690 21391 22380
intro 22381
= 592 18806
imp 22383 89
all 22384
imp 22385 89
+ 18811 142
= 127 22387
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
imp 22386 22392
imp 22393 89
imp 19861 18692
imp 22394 22395
= 184 19814
imp 22397 89
all 22398
imp 22399 89
+ 19819 17
= 142 22401
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
imp 22400 22406
imp 22407 89
= 7 19814
imp 22409 89
all 22410
imp 22411 89
+ 19819 5
= 142 22413
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
imp 22412 22418
imp 22419 89
imp 22420 119
imp 22408 22421
all 22422
= 542 647
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
imp 646 22428
imp 22429 89
imp 22430 119
imp 21550 22431
all 22432
all 22433
all 22434
spec 660 5 4713
spec 22435 1 22436
spec 658 0 22437
spec 22423 17 22438
spec 22396 0 22439
mp 2251 22440 4713
mp 2023 22441 4713
intro 22442
mp 2251 4713 4713
intro 22444
intro 22445
mp 3617 4713 22446
intro 22447
dne 22448
mp 2251 22443 22449
intro 22450
mp 3615 4713 4713
intro 22452
intro 22453
mp 3617 4713 22454
intro 22455
dne 22456
mp 3615 22451 22457
intro 22458
mp 3618 4713 4713
intro 22460
intro 22461
mp 3620 4713 22462
intro 22463
dne 22464
mp 3618 22459 22465
intro 22466
mp 3620 4713 19231
intro 22468
dne 22469
mp 2023 22467 22470
intro 22471
mp 3621 22472 4713
mp 919 4713 22473
intro 22474
gen 22475
mp 3623 4713 22476
intro 22477
dne 22478
mp 939 4713 22479
intro 22480
gen 22481
mp 3626 4713 22482
intro 22483
dne 22484
intro 22485
gen 22486
gen 22487
gen 22488
gen 22489
mp 3632 22382 22490
intro 22491
= 0 492
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
imp 490 22497
imp 22498 89
= 0 3441
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
imp 3440 22504
imp 22505 89
= 4122 2880
imp 22507 89
imp 1857 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 795 22513
imp 22514 89
imp 4120 22515
imp 22516 89
imp 22517 3469
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
imp 22506 22522
imp 22499 22523
imp 3526 22524
all 22525
all 22526
all 22527
imp 22528 89
imp 20703 22529
imp 22530 89
imp 22531 89
imp 20703 22532
imp 22533 89
imp 22534 89
all 22535
imp 22536 89
spec 3561 0 4713
* 313 0
s 22539
= 184 22540
imp 22541 89
all 22542
imp 22543 89
* 1 22540
+ 22545 17
= 0 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22544 22551
imp 22552 89
* 2045 0
s 22554
= 7 22555
imp 22556 89
all 22557
imp 22558 89
* 1 22555
+ 22560 5
= 0 22561
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
imp 22559 22566
imp 22567 89
imp 22568 3650
imp 22553 22569
imp 3526 22570
all 22571
all 22572
all 22573
imp 22574 89
imp 20764 22575
imp 22576 89
imp 22577 89
imp 20764 22578
imp 22579 89
spec 22535 0 4713
= 695 127
imp 22582 89
all 22583
imp 22584 89
spec 196 17 4713
= 592 0
imp 22587 89
all 22588
imp 22589 89
imp 112 1487
imp 22590 22591
spec 21865 0 21866
spec 22592 17 22593
mp 3526 22594 4713
mp 16454 22595 16456
mp 22585 22586 22596
intro 22597
dne 22598
intro 22599
intro 22600
intro 22601
gen 22602
gen 22603
gen 22604
mp 22574 20862 22605
intro 22606
mp 22577 20862 22607
intro 22608
mp 22580 22581 22609
intro 22610
mp 22537 22538 22611
intro 22612
gen 22613
gen 22614
mp 3565 22492 22615
intro 22616
imp 4406 21173
imp 22618 89
imp 22619 89
imp 2023 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
all 22626
= 142 127
= 394 142
* 873 127
s 22630
= 1878 22631
imp 22632 89
all 22633
imp 22634 89
* 1 22631
+ 22636 542
= 142 22637
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 22635 22642
imp 22643 89
= 2446 549
imp 22645 89
all 22646
imp 22647 89
= 2618 720
imp 22649 89
all 22650
imp 22651 89
* 3663 142
s 22653
= 874 22654
imp 22655 89
all 22656
imp 22657 89
* 1 22654
+ 22659 549
= 394 22660
imp 22661 89
all 22662
imp 22663 89
imp 22664 89
imp 22658 22665
imp 22666 89
* 3663 17
s 22668
= 7 22669
imp 22670 89
all 22671
imp 22672 89
* 1 22669
+ 22674 5
= 127 22675
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
imp 22673 22680
imp 22681 89
= 542 1
imp 22682 22683
imp 22667 22684
imp 22652 22685
= 2589 753
imp 22687 89
all 22688
imp 22689 89
* 2970 394
s 22691
= 184 22692
imp 22693 89
all 22694
imp 22695 89
* 1 22692
+ 22697 17
= 542 22698
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
imp 22696 22703
imp 22704 89
* 2970 127
s 22706
= 7 22707
imp 22708 89
all 22709
imp 22710 89
* 1 22707
+ 22712 5
= 142 22713
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 22711 22718
imp 22719 89
imp 22720 119
imp 22705 22721
imp 22690 22722
all 22723
imp 3274 655
imp 21919 22725
all 22726
all 22727
= 184 19897
imp 22729 89
all 22730
imp 22731 89
+ 19902 17
= 549 22733
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
imp 22732 22738
imp 22739 89
imp 3448 119
imp 22740 22741
imp 4294 22742
all 22743
all 22744
imp 22728 22745
all 22746
= 2 753
imp 22748 89
all 22749
imp 22750 89
s 15040
= 184 22752
imp 22753 89
all 22754
imp 22755 89
* 1 22752
+ 22757 17
= 542 22758
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
imp 22756 22763
imp 22764 89
imp 22765 22421
imp 22751 22766
all 22767
all 22768
ind 22728
= 184 19836
imp 22771 89
all 22772
imp 22773 89
+ 19841 17
= 394 22775
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
imp 22774 22780
imp 22781 89
imp 19849 119
imp 22782 22783
= 7 22752
imp 22785 89
all 22786
imp 22787 89
+ 22757 5
= 542 22789
imp 22790 89
all 22791
imp 22792 89
imp 22793 89
imp 22788 22794
imp 22795 89
imp 22796 119
imp 22765 22797
all 22798
spec 20354 0 20375
spec 22799 1 22800
spec 22784 0 22801
mp 22420 22802 4713
mp 19827 22803 4713
subst 967 1 0 22804 10100
= 246 22752
imp 22806 89
all 22807
imp 22808 89
+ 22757 0
= 542 22810
imp 22811 89
all 22812
imp 22813 89
imp 22814 89
imp 22809 22815
imp 22816 89
s 15416
= 695 22818
imp 22819 89
all 22820
imp 22821 89
* 1 22818
+ 22823 127
= 549 22824
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
imp 22822 22829
imp 22830 89
= 7 22818
imp 22832 89
all 22833
imp 22834 89
+ 22823 5
= 549 22836
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
imp 22835 22841
imp 22842 89
imp 22843 1196
imp 22831 22844
* 51 549
s 22846
= 184 22847
imp 22848 89
all 22849
imp 22850 89
* 1 22847
+ 22852 17
= 720 22853
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 22851 22858
imp 22859 89
= 7 22847
imp 22861 89
all 22862
imp 22863 89
+ 22852 5
= 720 22865
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
imp 22864 22870
imp 22871 89
imp 22872 119
imp 22860 22873
all 22874
= 184 2190
imp 22876 89
all 22877
imp 22878 89
+ 2195 17
= 753 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 22879 22885
imp 22886 89
imp 2203 119
imp 22887 22888
all 22889
all 22890
= 2110 492
imp 22892 89
all 22893
imp 22894 89
imp 22895 89
imp 490 22896
imp 22897 89
= 2110 647
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
imp 646 22903
imp 22904 89
imp 22905 119
imp 22898 22906
all 22907
all 22908
all 22909
spec 660 394 4713
spec 22910 142 22911
spec 22891 0 22912
spec 22875 5 22913
spec 22845 0 22914
mp 22765 22915 4713
mp 22817 22916 4713
subst 1196 0 1 22805 22917
intro 22918
intro 22919
intro 22920
gen 22921
gen 22922
mp 22769 22770 22923
imp 21756 89
all 22925
imp 762 89
all 22927
imp 22928 89
= 2110 348
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
imp 337 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
all 22939
spec 365 542 4713
spec 22940 394 22941
spec 22929 17 22942
s 21126
= 7 22944
imp 22945 89
all 22946
imp 22947 89
* 1 22944
+ 22949 5
= 549 22950
imp 22951 89
all 22952
imp 22953 89
imp 22954 89
imp 22948 22955
imp 22956 89
imp 22957 89
all 22958
imp 729 89
all 22960
imp 22961 89
= 753 348
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
imp 337 22967
imp 22968 89
imp 22969 89
all 22970
imp 22971 89
all 22972
spec 365 394 4713
spec 22973 142 22974
spec 22962 127 22975
= 142 25
imp 22977 89
imp 21673 22978
imp 22979 89
imp 22980 89
all 22981
= 592 21648
imp 22983 89
all 22984
imp 22985 89
+ 21653 142
= 753 22987
imp 22988 89
all 22989
imp 22990 89
imp 22991 89
imp 22986 22992
imp 22993 89
= 1878 3098
imp 22995 89
all 22996
imp 22997 89
* 1877 753
s 22999
= 695 23000
imp 23001 89
all 23002
imp 23003 89
* 1 23000
+ 23005 127
= 2110 23006
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
imp 23004 23011
imp 23012 89
* 17242 753
s 23014
= 7 23015
imp 23016 89
all 23017
imp 23018 89
* 1 23015
+ 23020 5
= 2110 23021
imp 23022 89
all 23023
imp 23024 89
imp 23025 89
imp 23019 23026
imp 23027 89
* 873 3188
= 21704 23029
imp 23030 89
imp 5549 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 17474 23036
imp 23037 89
imp 21702 23038
imp 23039 89
imp 23040 21139
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 23028 23045
imp 23013 23046
imp 22998 23047
= 874 3181
imp 23049 89
all 23050
imp 23051 89
* 873 2110
s 23053
= 184 23054
imp 23055 89
all 23056
imp 23057 89
* 1 23054
+ 23059 17
= 2336 23060
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
imp 23058 23065
imp 23066 89
* 9415 2110
s 23068
= 7 23069
imp 23070 89
all 23071
imp 23072 89
* 1 23069
+ 23074 5
= 2336 23075
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
imp 23073 23080
imp 23081 89
* 3663 5373
= 10247 23083
imp 23084 89
imp 5670 23085
imp 23086 89
imp 23087 89
all 23088
imp 23089 89
imp 7416 23090
imp 23091 89
imp 10245 23092
imp 23093 89
imp 23094 3469
imp 23095 89
imp 23096 89
all 23097
imp 23098 89
imp 23082 23099
imp 23067 23100
imp 23052 23101
all 23102
* 2045 2336
s 23104
= 7 23105
imp 23106 89
all 23107
imp 23108 89
* 1 23105
+ 23110 5
= 3059 23111
imp 23112 89
all 23113
imp 23114 89
imp 23115 89
imp 23109 23116
imp 23117 89
imp 7505 206
* 4347 5
+ 23120 1
= 23121 11081
imp 23122 89
imp 5761 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
imp 7512 23128
imp 23129 89
imp 23119 23130
imp 23131 89
imp 23132 3469
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 23118 23137
imp 5403 23138
imp 5340 23139
all 23140
all 23141
spec 23142 142 4713
spec 23103 5 23143
spec 23048 127 23144
mp 21631 23145 4713
mp 21646 23146 4713
mp 22994 23147 4713
imp 23040 22978
imp 23149 89
imp 23150 89
all 23151
* 17242 549
s 23153
= 592 23154
imp 23155 89
all 23156
imp 23157 89
* 1 23154
+ 23159 142
= 720 23160
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
imp 23158 23165
imp 23166 89
s 21185
= 184 23168
imp 23169 89
all 23170
imp 23171 89
* 1 23168
+ 23173 17
= 720 23174
imp 23175 89
all 23176
imp 23177 89
imp 23178 89
imp 23172 23179
imp 23180 89
* 873 720
s 23182
= 695 23183
imp 23184 89
all 23185
imp 23186 89
* 1 23183
+ 23188 127
= 753 23189
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 23187 23194
imp 23195 89
* 9415 720
s 23197
= 7 23198
imp 23199 89
all 23200
imp 23201 89
* 1 23198
+ 23203 5
= 753 23204
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
imp 23202 23209
imp 23210 89
imp 23094 21139
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
imp 23211 23216
imp 23196 23217
imp 23052 23218
= 3788 3188
imp 23220 89
all 23221
imp 23222 89
* 3663 753
s 23224
= 184 23225
imp 23226 89
all 23227
imp 23228 89
* 1 23225
+ 23230 17
= 2110 23231
imp 23232 89
all 23233
imp 23234 89
imp 23235 89
imp 23229 23236
imp 23237 89
* 19721 753
s 23239
= 7 23240
imp 23241 89
all 23242
imp 23243 89
* 1 23240
+ 23245 5
= 2110 23246
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
imp 23244 23251
imp 23252 89
* 2970 5478
= 23121 23254
imp 23255 89
imp 5761 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
imp 7512 23261
imp 23262 89
imp 23119 23263
imp 23264 89
imp 23265 3469
imp 23266 89
imp 23267 89
all 23268
imp 23269 89
imp 23253 23270
imp 23238 23271
imp 23223 23272
all 23273
* 2045 2110
s 23275
= 7 23276
imp 23277 89
all 23278
imp 23279 89
* 1 23276
+ 23281 5
= 2336 23282
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
imp 23280 23287
imp 23288 89
imp 6647 206
* 4345 5
+ 23291 1
* 591 4347
= 23292 23293
imp 23294 89
imp 4358 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 6654 23300
imp 23301 89
imp 23290 23302
imp 23303 89
imp 23304 3469
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
imp 23289 23309
imp 3256 23310
imp 5377 23311
all 23312
all 23313
spec 23314 394 4713
spec 23274 5 23315
spec 23219 127 23316
mp 22998 23317 4713
mp 23181 23318 4713
mp 23167 23319 4713
= 148 1
= 1541 1
refl 142
law 23323
subst 1397 142 25 4713 23324
= 1541 128
imp 17469 939
* 5373 17
+ 23328 1
= 23329 23029
imp 23330 89
imp 5549 23331
imp 23332 89
imp 23333 89
all 23334
imp 23335 89
imp 17474 23336
imp 23337 89
imp 23327 23338
imp 23339 89
imp 7409 919
* 5478 127
+ 23342 1
= 23343 23083
imp 23344 89
imp 5670 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
imp 7416 23350
imp 23351 89
imp 23341 23352
imp 23353 89
imp 23094 1196
imp 23354 23355
imp 7505 939
* 4347 17
+ 23358 1
= 23359 23254
imp 23360 89
imp 5761 23361
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
imp 7512 23366
imp 23367 89
imp 23357 23368
imp 23369 89
imp 23265 119
imp 23370 23371
all 23372
* 9431 4347
= 1149 23374
imp 23375 89
imp 1148 23376
imp 23377 89
imp 23378 89
all 23379
imp 23380 89
imp 523 23381
imp 23382 89
imp 1144 23383
imp 23384 89
= 3419 23374
imp 23386 89
imp 1148 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 523 23392
imp 23393 89
imp 3418 23394
imp 23395 89
imp 23396 119
imp 23385 23397
all 23398
all 23399
spec 3435 21662 4713
spec 23400 3188 23401
spec 23373 5 23402
spec 23356 1 23403
mp 23340 23404 4713
mp 23040 23405 4713
refl 18
law 23407
subst 23326 5 1 23406 23408
subst 23322 25 142 23325 23409
= 148 42
= 592 23054
imp 23412 89
all 23413
imp 23414 89
+ 23059 142
= 2336 23416
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
imp 23415 23421
imp 23422 89
= 2446 3181
imp 23424 89
all 23425
imp 23426 89
= 2618 3188
imp 23428 89
all 23429
imp 23430 89
* 3663 2336
s 23432
= 820 23433
imp 23434 89
all 23435
imp 23436 89
* 1 23433
+ 23438 394
= 3059 23439
imp 23440 89
all 23441
imp 23442 89
imp 23443 89
imp 23437 23444
imp 23445 89
= 7 23225
imp 23447 89
all 23448
imp 23449 89
+ 23230 5
= 2110 23451
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
imp 23450 23456
imp 23457 89
imp 23458 9718
imp 23446 23459
imp 23431 23460
= 2589 5373
imp 23462 89
all 23463
imp 23464 89
* 2970 3059
s 23466
= 184 23467
imp 23468 89
all 23469
imp 23470 89
* 1 23467
+ 23472 17
= 3098 23473
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
imp 23471 23478
imp 23479 89
* 2970 2110
s 23481
= 7 23482
imp 23483 89
all 23484
imp 23485 89
* 1 23482
+ 23487 5
= 2336 23488
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
imp 23486 23493
imp 23494 89
imp 23495 119
imp 23480 23496
imp 23465 23497
all 23498
spec 23499 127 4713
spec 23461 17 23500
= 2618 3663
imp 23502 89
all 23503
imp 23504 89
imp 3792 18947
imp 23505 23506
= 2589 17
imp 23508 89
all 23509
imp 23510 89
= 2589 5
imp 23512 89
all 23513
imp 23514 89
imp 123 23515
imp 23511 23516
all 23517
spec 140 542 4713
spec 23518 1877 23519
spec 23507 3098 23520
mp 18943 23521 18961
mp 23052 23522 4713
mp 23427 23501 23523
mp 23423 23524 4713
mp 23196 23525 4713
refl 150
law 23527
subst 23411 127 17 23526 23528
subst 23321 18 142 23410 23529
subst 22683 150 142 23530 4713
intro 23531
mp 22977 4713 4713
intro 23533
intro 23534
mp 23149 4713 23535
intro 23536
dne 23537
mp 22977 23532 23538
intro 23539
mp 23040 4713 4713
intro 23541
intro 23542
mp 23149 4713 23543
intro 23544
dne 23545
mp 23040 23540 23546
intro 23547
mp 23150 23548 4713
mp 22629 4713 23549
intro 23550
gen 23551
mp 23152 23320 23552
intro 23553
dne 23554
intro 23555
mp 22979 4713 23535
intro 23557
dne 23558
mp 22977 23556 23559
intro 23560
mp 21673 4713 4713
intro 23562
intro 23563
mp 22979 4713 23564
intro 23565
dne 23566
mp 21673 23561 23567
intro 23568
mp 22980 23569 4713
mp 22628 4713 23570
intro 23571
gen 23572
mp 22982 23148 23573
intro 23574
dne 23575
mp 16239 4713 23576
intro 23577
gen 23578
mp 22959 22976 23579
intro 23580
dne 23581
mp 37 4713 23582
intro 23583
gen 23584
mp 22926 22943 23585
intro 23586
dne 23587
intro 23588
intro 23589
intro 23590
gen 23591
gen 23592
intro 23593
gen 23594
mp 22747 22924 23595
spec 22728 542 23596
spec 22724 394 23597
spec 22686 142 23598
spec 107 542 4713
mp 22648 23599 23600
mp 22644 23601 4713
mp 4406 23602 4713
intro 23603
mp 21172 4713 4713
intro 23605
intro 23606
mp 22618 4713 23607
intro 23608
dne 23609
mp 21172 23604 23610
intro 23611
mp 4406 4713 4713
intro 23613
intro 23614
mp 22618 4713 23615
intro 23616
dne 23617
mp 4406 23612 23618
intro 23619
mp 22619 4713 4713
intro 23621
intro 23622
mp 22621 4713 23623
intro 23624
dne 23625
mp 22619 23620 23626
intro 23627
mp 22621 4713 19231
intro 23629
dne 23630
mp 2023 23628 23631
intro 23632
mp 22622 23633 4713
mp 22629 4713 23634
intro 23635
gen 23636
mp 22624 4713 23637
intro 23638
dne 23639
mp 22628 4713 23640
intro 23641
gen 23642
mp 22627 4713 23643
intro 23644
dne 23645
intro 23646
mp 3480 23647 22337
intro 23648
mp 2103 23649 22345
intro 23650
mp 3483 23651 22353
intro 23652
mp 2023 23653 22358
intro 23654
mp 3486 23655 4713
mp 16239 4713 23656
intro 23657
gen 23658
mp 3488 4713 23659
intro 23660
dne 23661
mp 37 4713 23662
intro 23663
gen 23664
mp 3491 4713 23665
intro 23666
dne 23667
intro 23668
intro 23669
gen 23670
gen 23671
gen 23672
gen 23673
gen 23674
mp 3522 22617 23675
intro 23676
mp 1157 4713 4713
intro 23678
intro 23679
mp 1159 4713 23680
intro 23681
dne 23682
mp 523 23683 16461
= 162 394
imp 23685 89
imp 1189 23686
imp 23687 89
imp 23688 89
all 23689
imp 1233 939
imp 23690 89
imp 389 23692
imp 23693 89
imp 23691 23694
mp 23693 4713 4713
intro 23696
intro 23697
mp 23695 4713 23698
intro 23699
dne 23700
mp 389 23701 16412
imp 16239 202
+ 1180 5
= 23704 394
imp 23705 89
imp 541 23706
imp 23707 89
+ 16513 17
= 23709 542
imp 23710 89
imp 1905 23711
imp 23712 89
+ 4034 1
= 23714 542
imp 23715 89
imp 1468 23716
imp 23717 89
imp 22628 1197
imp 23719 89
imp 23718 23720
imp 23713 23721
* 542 394
+ 23723 127
= 23724 549
imp 23725 89
imp 2546 23726
imp 23727 89
= 394 5
imp 23729 21920
imp 23730 89
imp 16286 23731
imp 23728 23732
all 23733
* 549 542
+ 23735 17
= 23736 720
imp 23737 89
imp 2616 23738
imp 23739 89
= 542 5
imp 23741 1197
imp 23742 89
imp 16303 23743
imp 23740 23744
all 23745
all 23746
spec 16325 127 16341
spec 23747 5 23748
spec 23734 17 23749
spec 23722 1 23750
mp 23708 23751 4713
mp 23688 23752 4713
mp 23703 23753 16350
intro 23754
dne 23755
intro 23756
mp 23685 4713 4713
intro 23758
intro 23759
mp 23687 4713 23760
intro 23761
dne 23762
mp 23685 23757 23763
intro 23764
mp 1189 4713 4713
intro 23766
intro 23767
mp 23687 4713 23768
intro 23769
dne 23770
mp 1189 23765 23771
intro 23772
mp 23688 23773 4713
mp 16239 4713 23774
intro 23775
gen 23776
mp 23690 23702 23777
intro 23778
dne 23779
intro 23780
mp 1150 4713 4713
intro 23782
intro 23783
mp 1152 4713 23784
intro 23785
dne 23786
mp 1150 23781 23787
intro 23788
mp 1148 4713 4713
intro 23790
intro 23791
mp 1152 4713 23792
intro 23793
dne 23794
mp 1148 23789 23795
intro 23796
mp 1153 23797 4713
mp 37 4713 23798
intro 23799
gen 23800
mp 1155 23684 23801
intro 23802
dne 23803
mp 119 4713 23804
intro 23805
mp 3418 4713 4713
intro 23807
intro 23808
mp 3429 4713 23809
intro 23810
dne 23811
mp 919 23812 4713
subst 967 1 0 23813 10100
mp 1144 4713 4713
intro 23815
intro 23816
mp 1159 4713 23817
intro 23818
dne 23819
mp 919 23820 4713
subst 1196 0 1 23814 23821
mp 119 4713 23822
intro 23823
mp 1289 23806 23824
intro 23825
dne 23826
intro 23827
intro 23828
gen 23829
gen 23830
gen 23831
gen 23832
mp 3436 23677 23833
intro 23834
s 3457
= 7 23836
imp 23837 89
all 23838
imp 23839 89
* 1 23836
+ 23841 5
= 2336 23842
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
imp 23840 23847
imp 23848 89
imp 23849 210
imp 23850 89
imp 23851 89
all 23852
= 7 2747
imp 23854 89
all 23855
imp 23856 89
+ 2752 5
= 753 23858
imp 23859 89
all 23860
imp 23861 89
imp 23862 89
imp 23857 23863
imp 23864 89
* 593 2336
s 23866
= 7 23867
imp 23868 89
all 23869
imp 23870 89
* 1 23867
+ 23872 5
= 3059 23873
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
imp 23871 23878
imp 23879 89
imp 23880 210
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
imp 23865 23885
imp 16247 23886
imp 713 6330
all 23888
spec 23889 17 4713
spec 23887 1 23890
mp 1799 23891 4713
mp 1968 23892 4713
= 1 313
= 7 21633
imp 23895 89
all 23896
imp 23897 89
+ 21638 5
= 753 23899
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
imp 23898 23904
imp 23905 89
subst 920 17 6 4713 9978
= 591 208
subst 940 5 127 4713 6639
subst 23908 127 5 23909 14869
subst 14843 6 17 23907 23910
subst 119 313 17 23911 4713
subst 23906 1 17 23912 4713
intro 23913
= 820 549
imp 23915 89
all 23916
imp 23917 89
imp 23906 14842
imp 23918 23919
imp 2812 818
imp 2871 23921
all 23922
spec 23923 127 4713
spec 23920 1 23924
= 592 23867
imp 23926 89
all 23927
imp 23928 89
+ 23872 142
= 3059 23930
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 23929 23935
imp 23936 89
* 1877 3059
s 23938
= 7 23939
imp 23940 89
all 23941
imp 23942 89
* 1 23939
+ 23944 5
= 3098 23945
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
imp 23943 23950
imp 23951 89
imp 23952 799
imp 16276 23953
imp 6380 1857
imp 2871 23955
all 23956
spec 23957 142 4713
spec 23954 127 23958
mp 16256 23959 4713
mp 23937 23960 4713
mp 2764 23925 23961
mp 21756 23962 4713
mp 23894 23914 23963
mp 3058 4713 23964
intro 23965
gen 23966
mp 22926 22943 23967
intro 23968
dne 23969
intro 23970
= 695 23836
imp 23972 89
all 23973
imp 23974 89
+ 23841 127
= 2336 23976
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
imp 23975 23981
imp 23982 89
= 184 23867
imp 23984 89
all 23985
imp 23986 89
+ 23872 17
= 3059 23988
imp 23989 89
all 23990
imp 23991 89
imp 23992 89
imp 23987 23993
imp 23994 89
imp 23880 119
imp 23995 23996
= 184 23939
imp 23998 89
all 23999
imp 24000 89
+ 23944 17
= 3098 24002
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 24001 24007
imp 24008 89
imp 23952 119
imp 24009 24010
all 24011
imp 4497 119
imp 6411 24013
all 24014
all 24015
= 3188 492
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 490 24021
imp 24022 89
= 3188 647
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
imp 646 24028
imp 24029 89
imp 24030 119
imp 24023 24031
all 24032
all 24033
all 24034
spec 660 2110 4713
spec 24035 753 24036
spec 24016 127 24037
spec 24012 1 24038
spec 23997 17 24039
mp 23849 24040 4713
mp 23983 24041 4713
mp 940 23971 24042
intro 24043
mp 23850 4713 14512
intro 24045
dne 24046
mp 209 24044 24047
intro 24048
mp 23849 4713 4713
intro 24050
intro 24051
mp 23850 4713 24052
intro 24053
dne 24054
mp 23849 24049 24055
intro 24056
mp 23851 24057 4713
mp 3274 4713 24058
intro 24059
gen 24060
mp 23853 23893 24061
intro 24062
dne 24063
intro 24064
intro 24065
intro 24066
gen 24067
gen 24068
gen 24069
intro 24070
mp 3373 4713 4713
intro 24072
intro 24073
mp 3375 4713 24074
intro 24075
dne 24076
mp 3373 24071 24077
intro 24078
mp 3368 4713 4713
intro 24080
intro 24081
mp 3375 4713 24082
intro 24083
dne 24084
mp 3368 24079 24085
intro 24086
mp 3376 24087 4713
intro 24088
intro 24089
intro 24090
gen 24091
gen 24092
gen 24093
gen 24094
gen 24095
gen 24096
gen 24097
mp 3417 23835 24098
intro 24099
imp 2965 10501
imp 20024 24101
all 24102
all 24103
imp 20038 3232
imp 21501 24105
all 24106
all 24107
all 24108
imp 24109 89
imp 24104 24110
imp 24111 89
imp 21501 3321
all 24113
all 24114
all 24115
imp 3091 2356
all 24117
imp 24118 89
imp 10527 24119
imp 24120 89
imp 24121 89
imp 2023 24122
imp 24123 89
imp 24124 89
all 24125
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
imp 24130 119
imp 3132 24131
imp 24116 24132
imp 24112 24133
all 24134
all 24135
all 24136
all 24137
all 24138
all 24139
all 24140
all 24141
imp 3363 24142
all 24143
imp 2965 2027
imp 3569 24145
all 24146
all 24147
imp 3569 3232
imp 3526 24149
all 24150
all 24151
all 24152
imp 24153 89
imp 24148 24154
imp 24155 89
imp 3526 3321
all 24157
all 24158
all 24159
imp 9620 9637
imp 24161 89
imp 24162 89
imp 2023 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
imp 24168 89
all 24169
imp 24170 89
imp 2251 9623
imp 24172 89
imp 24173 89
imp 2023 24174
imp 24175 89
imp 24176 89
all 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
imp 24182 119
imp 24171 24183
imp 24160 24184
imp 24156 24185
all 24186
all 24187
all 24188
all 24189
all 24190
all 24191
all 24192
all 24193
ind 3363
spec 10003 1 10032
mp 24182 24196 4713
subst 967 1 0 24197 10100
spec 10060 5 10096
mp 24171 24199 4713
subst 1196 0 1 24198 24200
intro 24201
intro 24202
intro 24203
intro 24204
gen 24205
gen 24206
gen 24207
gen 24208
gen 24209
gen 24210
gen 24211
gen 24212
mp 24194 24195 24213
= 7 21939
imp 24215 89
all 24216
imp 24217 89
+ 21944 5
= 394 24219
imp 24220 89
all 24221
imp 24222 89
imp 24223 89
imp 24218 24224
imp 24225 89
imp 24226 89
all 24227
imp 2965 89
all 24229
imp 24230 89
imp 7561 89
all 24232
imp 24233 89
all 24234
spec 365 127 4713
spec 24235 17 24236
spec 24231 720 24237
= 8 2110
imp 24239 89
all 24240
imp 24241 89
imp 2812 89
all 24243
imp 2612 89
all 24245
imp 24246 89
= 3059 348
imp 24248 89
all 24249
imp 24250 89
imp 24251 89
imp 337 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
all 24257
spec 365 720 4713
spec 24258 549 24259
spec 24247 1 24260
imp 5429 5813
all 24262
imp 24263 89
imp 10959 24264
imp 24265 89
imp 24266 89
imp 2023 24267
imp 24268 89
imp 24269 89
all 24270
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
* 4823 753
s 24276
= 7 24277
imp 24278 89
all 24279
imp 24280 89
* 1 24277
+ 24282 5
= 2110 24283
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
imp 24281 24288
imp 24289 89
= 142 8
imp 24291 89
imp 24290 24292
imp 24293 89
imp 24294 89
imp 24275 24295
imp 24296 89
imp 24297 89
all 24298
imp 24299 89
imp 24300 89
all 24301
= 820 10890
imp 24303 89
all 24304
imp 24305 89
+ 10895 394
= 17 24307
imp 24308 89
all 24309
imp 24310 89
imp 24311 89
imp 24306 24312
imp 24313 89
imp 10907 3118
all 24315
imp 24316 89
imp 24314 24317
imp 24318 89
imp 24319 89
imp 2023 24320
imp 24321 89
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
s 4907
* 24329 5
s 24330
= 695 24331
imp 24332 89
all 24333
imp 24334 89
* 1 24331
+ 24336 127
= 17 24337
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
imp 24335 24342
imp 24343 89
= 7 5410
imp 24345 89
all 24346
imp 24347 89
imp 24348 4508
all 24349
imp 24350 89
imp 24344 24351
imp 24352 89
imp 24353 89
imp 2023 24354
imp 24355 89
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
imp 5549 7385
all 24363
imp 24364 89
imp 5545 24365
imp 24366 89
imp 24367 89
imp 2023 24368
imp 24369 89
imp 24370 89
all 24371
imp 24372 89
imp 24373 89
all 24374
imp 24375 89
* 4907 2110
s 24377
= 7 24378
imp 24379 89
all 24380
imp 24381 89
* 1 24378
+ 24383 5
= 2336 24384
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
imp 24382 24389
imp 24390 89
imp 24391 2387
imp 24392 89
imp 24393 89
imp 24376 24394
imp 24395 89
imp 24396 89
all 24397
imp 24398 89
imp 24399 89
all 24400
imp 24401 89
imp 24362 24402
imp 2300 5813
all 24404
imp 24405 89
imp 2296 24406
imp 24407 89
imp 24408 89
imp 2023 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
imp 24414 89
all 24415
imp 24416 89
imp 799 7725
all 24418
imp 24419 89
imp 2329 24420
imp 24421 89
imp 24422 89
imp 2023 24423
imp 24424 89
imp 24425 89
all 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
s 21041
= 7 24432
imp 24433 89
all 24434
imp 24435 89
* 1 24432
+ 24437 5
= 3059 24438
imp 24439 89
all 24440
imp 24441 89
imp 24442 89
imp 24436 24443
imp 24444 89
imp 24445 2387
imp 24446 89
imp 24447 89
imp 24431 24448
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
imp 24453 89
all 24454
imp 24455 89
imp 24417 24456
all 24457
imp 8403 2061
imp 24459 89
imp 24460 89
imp 499 24461
imp 24462 89
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 2300 24469
all 24470
imp 24471 89
imp 2296 24472
imp 24473 89
imp 24474 89
imp 2023 24475
imp 24476 89
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
= 4347 2338
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
imp 2335 24488
imp 24489 89
imp 24490 2061
imp 24491 89
imp 24492 89
imp 499 24493
imp 24494 89
imp 24495 89
all 24496
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
imp 799 24501
all 24502
imp 24503 89
imp 2329 24504
imp 24505 89
imp 24506 89
imp 2023 24507
imp 24508 89
imp 24509 89
all 24510
imp 24511 89
imp 24512 89
all 24513
imp 24514 89
= 3098 2378
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
imp 2376 24520
imp 24521 89
imp 24522 2387
imp 24523 89
imp 24524 89
imp 24515 24525
imp 24526 89
imp 24527 89
all 24528
imp 24529 89
imp 24530 89
all 24531
imp 24532 89
imp 24483 24533
all 24534
all 24535
spec 2402 549 4713
spec 24536 542 24537
spec 24458 2110 24538
spec 24403 17 24539
mp 24328 24540 4713
imp 4588 1234
= 2589 127
imp 24543 89
all 24544
imp 24545 89
imp 24546 2506
imp 24547 89
imp 24542 24548
imp 24549 89
imp 654 12495
imp 24550 24551
imp 5609 24552
all 24553
all 24554
all 24555
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
all 24560
imp 4294 1234
= 5270 127
imp 24563 89
all 24564
imp 24565 89
imp 24566 2506
imp 24567 89
imp 24562 24568
imp 24569 89
imp 654 11282
imp 24570 24571
imp 1905 24572
all 24573
all 24574
all 24575
imp 24576 89
all 24577
imp 24578 89
imp 24579 89
all 24580
imp 24581 89
* 183 4347
s 24583
= 7 24584
imp 24585 89
all 24586
imp 24587 89
* 1 24584
+ 24589 5
= 4345 24590
imp 24591 89
all 24592
imp 24593 89
imp 24594 89
imp 24588 24595
imp 24596 89
imp 654 24597
imp 2526 24598
imp 1905 24599
all 24600
all 24601
all 24602
imp 24603 89
all 24604
imp 24605 89
imp 24606 89
all 24607
imp 24608 89
all 24609
= 4295 755
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
imp 752 24615
imp 24616 89
imp 654 24617
imp 2526 24618
imp 1905 24619
all 24620
all 24621
all 24622
imp 24623 89
all 24624
imp 24625 89
imp 24626 89
all 24627
imp 24628 89
all 24629
all 24630
spec 2541 2336 4713
spec 24631 2110 24632
spec 24610 127 24633
spec 24582 3059 24634
= 542 394
= 549 542
imp 355 5761
imp 5728 24638
all 24639
all 24640
imp 5846 1907
imp 5842 24642
all 24643
all 24644
all 24645
imp 24646 89
imp 24641 24647
imp 24648 89
* 5651 2336
s 24650
= 3788 24651
imp 24652 89
all 24653
imp 24654 89
* 1 24651
+ 24656 720
= 3059 24657
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
imp 24655 24662
imp 24663 89
= 592 4298
imp 24665 89
all 24666
imp 24667 89
imp 24668 1676
+ 4298 1
= 24670 142
imp 24671 89
all 24672
imp 24673 89
imp 24674 2552
imp 24675 89
imp 24669 24676
imp 24677 89
imp 3063 940
= 6765 127
imp 24680 89
all 24681
imp 24682 89
imp 24683 2410
imp 24684 89
imp 24679 24685
imp 24686 89
imp 6517 24687
imp 24678 24688
imp 2906 24689
imp 24668 24690
all 24691
all 24692
all 24693
all 24694
imp 24695 89
imp 24664 24696
imp 24697 89
imp 24698 89
imp 24649 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
all 24705
= 7 5651
imp 24707 89
all 24708
imp 24709 89
imp 3218 24710
imp 11987 24711
all 24712
all 24713
imp 12072 5503
imp 11359 24715
all 24716
all 24717
all 24718
imp 24719 89
imp 24714 24720
imp 24721 89
* 5410 753
s 24723
= 1878 24724
imp 24725 89
all 24726
imp 24727 89
* 1 24724
+ 24729 542
= 2110 24730
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 24728 24735
imp 24736 89
= 2558 3188
imp 24738 89
all 24739
imp 24740 89
* 5530 2110
s 24742
= 7 24743
imp 24744 89
all 24745
imp 24746 89
* 1 24743
+ 24748 5
= 2336 24749
imp 24750 89
all 24751
imp 24752 89
imp 24753 89
imp 24747 24754
imp 24755 89
= 7 4373
imp 24757 89
all 24758
imp 24759 89
imp 5501 24760
imp 12072 24761
all 24762
all 24763
imp 12134 6382
imp 11418 24765
all 24766
all 24767
all 24768
imp 24769 89
imp 24764 24770
imp 24771 89
imp 355 4358
imp 5846 24773
all 24774
all 24775
imp 5961 1907
imp 5957 24777
all 24778
all 24779
all 24780
imp 24781 89
imp 24776 24782
imp 24783 89
* 4373 3059
s 24785
= 695 24786
imp 24787 89
all 24788
imp 24789 89
* 1 24786
+ 24791 127
= 3098 24792
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
imp 24790 24797
imp 24798 89
= 592 4303
imp 24800 89
all 24801
imp 24802 89
imp 24803 1676
= 11854 142
imp 24805 89
all 24806
imp 24807 89
imp 24808 2552
imp 24809 89
imp 24804 24810
imp 24811 89
imp 12495 2454
imp 24812 24813
imp 2906 24814
imp 24803 24815
all 24816
all 24817
all 24818
all 24819
imp 24820 89
imp 24799 24821
imp 24822 89
imp 24823 89
imp 24784 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
imp 24772 24832
imp 24756 24833
imp 7530 24834
imp 7132 24835
= 25 5478
imp 24837 89
all 24838
imp 24839 89
= 7 5868
imp 24841 89
all 24842
imp 24843 89
imp 6380 24844
imp 12134 24845
all 24846
all 24847
= 184 5976
imp 24849 89
all 24850
imp 24851 89
imp 24852 6428
imp 11480 24853
all 24854
all 24855
all 24856
imp 24857 89
imp 24848 24858
imp 24859 89
imp 355 5995
imp 5961 24861
all 24862
all 24863
imp 6056 1907
imp 6052 24865
all 24866
all 24867
all 24868
imp 24869 89
imp 24864 24870
imp 24871 89
= 695 10650
imp 24873 89
all 24874
imp 24875 89
+ 10655 127
= 3181 24877
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
imp 24876 24882
imp 24883 89
= 592 6166
imp 24885 89
all 24886
imp 24887 89
imp 11282 2454
imp 2919 24889
imp 2906 24890
imp 24888 24891
all 24892
all 24893
all 24894
all 24895
imp 24896 89
imp 24884 24897
imp 24898 89
imp 24899 89
imp 24872 24900
imp 24901 89
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
imp 24860 24908
imp 3218 24909
imp 7784 24910
imp 24840 24911
all 24912
imp 3197 2300
imp 2785 24914
all 24915
all 24916
imp 2797 6519
imp 2793 24918
all 24919
all 24920
all 24921
imp 24922 89
imp 24917 24923
imp 24924 89
s 21502
= 695 24926
imp 24927 89
all 24928
imp 24929 89
* 1 24926
+ 24931 127
= 3188 24932
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
imp 24930 24937
imp 24938 89
imp 24597 2454
imp 2919 24940
imp 2906 24941
imp 2587 24942
all 24943
all 24944
all 24945
all 24946
imp 24947 89
imp 24939 24948
imp 24949 89
imp 24950 89
imp 2879 24951
imp 24952 89
imp 24953 89
all 24954
imp 24955 89
imp 24956 89
all 24957
imp 24958 89
imp 24925 24959
imp 5501 24960
imp 294 24961
imp 405 24962
all 24963
all 24964
= 3181 673
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
imp 671 24970
imp 24971 89
= 5373 551
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
imp 548 24977
imp 24978 89
imp 24979 2300
imp 2785 24980
all 24981
all 24982
= 5478 1961
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
imp 1959 24988
imp 24989 89
= 5478 722
imp 24991 89
all 24992
imp 24993 89
imp 24994 89
imp 719 24995
imp 24996 89
imp 24997 37
imp 24990 24998
imp 2797 24999
imp 2793 25000
all 25001
all 25002
all 25003
imp 25004 89
imp 24983 25005
imp 25006 89
= 5373 2887
imp 25008 89
all 25009
imp 25010 89
imp 25011 89
imp 2885 25012
imp 25013 89
= 4295 2605
imp 25015 89
all 25016
imp 25017 89
imp 25018 89
imp 2603 25019
imp 25020 89
imp 25021 2454
imp 2919 25022
imp 2906 25023
imp 2587 25024
all 25025
all 25026
all 25027
all 25028
imp 25029 89
imp 25014 25030
imp 25031 89
imp 25032 89
imp 2879 25033
imp 25034 89
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
imp 25007 25041
imp 24972 25042
imp 294 25043
imp 405 25044
all 25045
all 25046
all 25047
spec 2947 753 4713
spec 25048 720 25049
spec 24965 3181 25050
spec 24913 3181 25051
spec 24836 394 25052
spec 107 3181 4713
mp 6987 25053 25054
mp 24741 25055 4713
mp 24737 25056 4713
mp 24722 25057 4713
= 720 549
= 753 720
imp 5995 2130
all 25061
imp 25062 89
imp 6021 25063
imp 25064 89
imp 25065 89
imp 2023 25066
imp 25067 89
imp 25068 89
all 25069
imp 25070 89
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 1189 2356
all 25077
imp 25078 89
imp 709 25079
imp 25080 89
imp 25081 89
imp 2023 25082
imp 25083 89
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
all 25091
imp 25092 89
= 3059 2196
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
imp 2194 25098
imp 25099 89
imp 25100 2061
imp 25101 89
imp 25102 89
imp 499 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
imp 25108 89
all 25109
imp 25110 89
imp 1189 25111
all 25112
imp 25113 89
imp 709 25114
imp 25115 89
imp 25116 89
imp 2023 25117
imp 25118 89
imp 25119 89
all 25120
imp 25121 89
imp 25122 89
all 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
all 25128
spec 2233 127 4713
spec 25129 17 25130
spec 25093 5373 25131
= 2110 753
s 5976
* 25134 5
s 25135
= 6775 25136
imp 25137 89
all 25138
imp 25139 89
* 1 25136
+ 25141 3098
= 17 25142
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
imp 25140 25147
imp 25148 89
= 7 6078
imp 25150 89
all 25151
imp 25152 89
imp 25153 10985
all 25154
imp 25155 89
imp 25149 25156
imp 25157 89
imp 25158 89
imp 2023 25159
imp 25160 89
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
imp 3063 1234
imp 24683 2506
imp 25169 89
imp 25168 25170
imp 25171 89
* 183 4345
s 25173
= 7 25174
imp 25175 89
all 25176
imp 25177 89
* 1 25174
+ 25179 5
= 4295 25180
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
imp 25178 25185
imp 25186 89
imp 1968 25187
imp 25172 25188
imp 5957 25189
all 25190
all 25191
all 25192
* 2970 5373
s 25194
= 3788 25195
imp 25196 89
all 25197
imp 25198 89
* 1 25195
+ 25200 720
= 5478 25201
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
imp 25199 25206
imp 25207 89
= 2589 4347
imp 25209 89
all 25210
imp 25211 89
= 5270 4345
imp 25213 89
all 25214
imp 25215 89
* 9431 5478
s 25217
= 3906 25218
imp 25219 89
all 25220
imp 25221 89
* 1 25218
+ 25223 753
= 4347 25224
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
imp 25222 25229
imp 25230 89
imp 21686 1234
= 6770 127
imp 25233 89
all 25234
imp 25235 89
imp 25236 2506
imp 25237 89
imp 25232 25238
imp 25239 89
imp 2203 14143
imp 25240 25241
imp 6052 25242
all 25243
all 25244
all 25245
s 6078
* 25247 5
s 25248
= 6850 25249
imp 25250 89
all 25251
imp 25252 89
* 1 25249
+ 25254 3181
= 17 25255
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 25253 25260
imp 25261 89
= 7 6187
imp 25263 89
all 25264
imp 25265 89
imp 25266 11066
all 25267
imp 25268 89
imp 25262 25269
imp 25270 89
imp 25271 89
imp 2023 25272
imp 25273 89
imp 25274 89
all 25275
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
= 2336 2618
imp 6151 25281
imp 25280 25282
imp 25246 25283
imp 25231 25284
imp 25216 25285
= 21852 4295
imp 25287 89
all 25288
imp 25289 89
* 3070 4347
s 25291
= 11630 25292
imp 25293 89
all 25294
imp 25295 89
* 1 25292
+ 25297 2110
= 4345 25298
imp 25299 89
all 25300
imp 25301 89
imp 25302 89
imp 25296 25303
imp 25304 89
= 695 3181
imp 25306 89
all 25307
imp 25308 89
imp 25309 1234
= 6845 127
imp 25311 89
all 25312
imp 25313 89
imp 25314 2506
imp 25315 89
imp 25310 25316
imp 25317 89
* 183 4298
s 25319
= 7 25320
imp 25321 89
all 25322
imp 25323 89
* 1 25320
+ 25325 5
= 4303 25326
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 25324 25331
imp 25332 89
imp 2119 25333
imp 25318 25334
imp 6170 25335
all 25336
all 25337
all 25338
s 6187
* 25340 5
s 25341
= 592 25342
imp 25343 89
all 25344
imp 25345 89
* 1 25342
+ 25347 142
= 17 25348
imp 25349 89
all 25350
imp 25351 89
imp 25352 89
imp 25346 25353
imp 25354 89
= 7 7635
imp 25356 89
all 25357
imp 25358 89
imp 25359 13291
all 25360
imp 25361 89
imp 25355 25362
imp 25363 89
imp 25364 89
imp 2023 25365
imp 25366 89
imp 25367 89
all 25368
imp 25369 89
imp 25370 89
all 25371
imp 25372 89
imp 6206 4456
all 25374
imp 25375 89
imp 6232 25376
imp 25377 89
imp 25378 89
imp 2023 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
all 25385
imp 25386 89
imp 25387 11699
imp 25373 25388
imp 25339 25389
imp 25305 25390
imp 25290 25391
all 25392
= 6765 4298
imp 25394 89
all 25395
imp 25396 89
* 3087 4345
s 25398
= 695 25399
imp 25400 89
all 25401
imp 25402 89
* 1 25399
+ 25404 127
= 4295 25405
imp 25406 89
all 25407
imp 25408 89
imp 25409 89
imp 25403 25410
imp 25411 89
= 695 7007
imp 25413 89
all 25414
imp 25415 89
imp 5340 1234
= 6983 127
imp 25418 89
all 25419
imp 25420 89
imp 25421 2506
imp 25422 89
imp 25417 25423
imp 25424 89
* 183 4303
s 25426
= 7 25427
imp 25428 89
all 25429
imp 25430 89
* 1 25427
+ 25432 5
= 6166 25433
imp 25434 89
all 25435
imp 25436 89
imp 25437 89
imp 25431 25438
imp 25439 89
imp 2345 25440
imp 25425 25441
imp 25416 25442
all 25443
all 25444
all 25445
s 7635
* 25447 5
s 25448
= 592 25449
imp 25450 89
all 25451
imp 25452 89
* 1 25449
+ 25454 142
= 17 25455
imp 25456 89
all 25457
imp 25458 89
imp 25459 89
imp 25453 25460
imp 25461 89
= 7 7876
imp 25463 89
all 25464
imp 25465 89
imp 25466 13406
all 25467
imp 25468 89
imp 25462 25469
imp 25470 89
imp 25471 89
imp 2023 25472
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
all 25478
imp 25479 89
* 7635 5
s 25481
= 695 25482
imp 25483 89
all 25484
imp 25485 89
* 1 25482
+ 25487 127
= 17 25488
imp 25489 89
all 25490
imp 25491 89
imp 25492 89
imp 25486 25493
imp 25494 89
imp 7011 3118
all 25496
imp 25497 89
imp 25495 25498
imp 25499 89
imp 25500 89
imp 2023 25501
imp 25502 89
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
all 25507
imp 25508 89
imp 25509 3166
imp 25480 25510
imp 25446 25511
imp 25412 25512
imp 25397 25513
all 25514
all 25515
= 143 4303
imp 25517 89
all 25518
imp 25519 89
s 4310
= 695 25521
imp 25522 89
all 25523
imp 25524 89
* 1 25521
+ 25526 127
= 4298 25527
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
imp 25525 25532
imp 25533 89
= 695 7151
imp 25535 89
all 25536
imp 25537 89
* 183 6166
s 25539
= 7 25540
imp 25541 89
all 25542
imp 25543 89
* 1 25540
+ 25545 5
= 7007 25546
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
imp 25544 25551
imp 25552 89
imp 4445 25553
imp 2526 25554
imp 25538 25555
all 25556
all 25557
all 25558
s 7876
* 25560 5
s 25561
= 592 25562
imp 25563 89
all 25564
imp 25565 89
* 1 25562
+ 25567 142
= 17 25568
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
imp 25566 25573
imp 25574 89
= 7 8093
imp 25576 89
all 25577
imp 25578 89
imp 25579 13555
all 25580
imp 25581 89
imp 25575 25582
imp 25583 89
imp 25584 89
imp 2023 25585
imp 25586 89
imp 25587 89
all 25588
imp 25589 89
imp 25590 89
all 25591
imp 25592 89
* 7876 5
s 25594
= 695 25595
imp 25596 89
all 25597
imp 25598 89
* 1 25595
+ 25600 127
= 17 25601
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
imp 25599 25606
imp 25607 89
imp 7155 4508
all 25609
imp 25610 89
imp 25608 25611
imp 25612 89
imp 25613 89
imp 2023 25614
imp 25615 89
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
all 25620
imp 25621 89
imp 25622 3166
imp 25593 25623
imp 25559 25624
imp 25534 25625
imp 25520 25626
all 25627
all 25628
all 25629
= 143 6166
imp 25631 89
all 25632
imp 25633 89
s 6871
= 695 25635
imp 25636 89
all 25637
imp 25638 89
* 1 25635
+ 25640 127
= 4303 25641
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
imp 25639 25646
imp 25647 89
= 695 7273
imp 25649 89
all 25650
imp 25651 89
* 183 7007
s 25653
= 7 25654
imp 25655 89
all 25656
imp 25657 89
* 1 25654
+ 25659 5
= 7151 25660
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
imp 25658 25665
imp 25666 89
imp 4966 25667
imp 2526 25668
imp 25652 25669
all 25670
all 25671
all 25672
s 8093
* 25674 5
s 25675
= 592 25676
imp 25677 89
all 25678
imp 25679 89
* 1 25676
+ 25681 142
= 17 25682
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
imp 25680 25687
imp 25688 89
= 7 8296
imp 25690 89
all 25691
imp 25692 89
* 313 7273
s 25694
= 7 25695
imp 25696 89
all 25697
imp 25698 89
* 1 25695
+ 25700 5
= 7576 25701
imp 25702 89
all 25703
imp 25704 89
imp 25705 89
imp 25699 25706
imp 25707 89
imp 25708 2061
imp 25709 89
imp 25710 89
imp 499 25711
imp 25712 89
imp 25713 89
all 25714
imp 25715 89
imp 25716 89
all 25717
imp 25718 89
imp 25693 25719
all 25720
imp 25721 89
imp 25689 25722
imp 25723 89
imp 25724 89
imp 2023 25725
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
imp 25730 89
all 25731
imp 25732 89
* 8093 5
s 25734
= 695 25735
imp 25736 89
all 25737
imp 25738 89
* 1 25735
+ 25740 127
= 17 25741
imp 25742 89
all 25743
imp 25744 89
imp 25745 89
imp 25739 25746
imp 25747 89
= 3188 2338
imp 25749 89
all 25750
imp 25751 89
imp 25752 89
imp 2335 25753
imp 25754 89
imp 25755 2061
imp 25756 89
imp 25757 89
imp 499 25758
imp 25759 89
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
all 25764
imp 25765 89
imp 7277 25766
all 25767
imp 25768 89
imp 25748 25769
imp 25770 89
imp 25771 89
imp 2023 25772
imp 25773 89
imp 25774 89
all 25775
imp 25776 89
imp 25777 89
all 25778
imp 25779 89
imp 25780 3166
imp 25733 25781
imp 25673 25782
imp 25648 25783
imp 25634 25784
all 25785
all 25786
all 25787
all 25788
= 143 7007
imp 25790 89
all 25791
imp 25792 89
s 7014
= 695 25794
imp 25795 89
all 25796
imp 25797 89
* 1 25794
+ 25799 127
= 6166 25800
imp 25801 89
all 25802
imp 25803 89
imp 25804 89
imp 25798 25805
imp 25806 89
= 695 7576
imp 25808 89
all 25809
imp 25810 89
* 183 7151
s 25812
= 7 25813
imp 25814 89
all 25815
imp 25816 89
* 1 25813
+ 25818 5
= 7273 25819
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
imp 25817 25824
imp 25825 89
imp 2203 25826
imp 2526 25827
imp 25811 25828
all 25829
all 25830
all 25831
s 8296
* 25833 5
s 25834
= 592 25835
imp 25836 89
all 25837
imp 25838 89
* 1 25835
+ 25840 142
= 17 25841
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
imp 25839 25846
imp 25847 89
= 7 8485
imp 25849 89
all 25850
imp 25851 89
* 313 7576
s 25853
= 7 25854
imp 25855 89
all 25856
imp 25857 89
* 1 25854
+ 25859 5
= 7817 25860
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
imp 25858 25865
imp 25866 89
imp 25867 2061
imp 25868 89
imp 25869 89
imp 499 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
imp 25852 25878
all 25879
imp 25880 89
imp 25848 25881
imp 25882 89
imp 25883 89
imp 2023 25884
imp 25885 89
imp 25886 89
all 25887
imp 25888 89
imp 25889 89
all 25890
imp 25891 89
* 8296 5
s 25893
= 695 25894
imp 25895 89
all 25896
imp 25897 89
* 1 25894
+ 25899 127
= 17 25900
imp 25901 89
all 25902
imp 25903 89
imp 25904 89
imp 25898 25905
imp 25906 89
imp 7580 2356
all 25908
imp 25909 89
imp 25907 25910
imp 25911 89
imp 25912 89
imp 2023 25913
imp 25914 89
imp 25915 89
all 25916
imp 25917 89
imp 25918 89
all 25919
imp 25920 89
imp 25921 3166
imp 25892 25922
imp 25832 25923
imp 25807 25924
imp 25793 25925
all 25926
all 25927
all 25928
all 25929
all 25930
= 143 7151
imp 25932 89
all 25933
imp 25934 89
= 7007 3051
imp 25936 89
all 25937
imp 25938 89
imp 25939 89
imp 3049 25940
imp 25941 89
= 695 7817
imp 25943 89
all 25944
imp 25945 89
= 7576 2605
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
imp 2603 25951
imp 25952 89
imp 2203 25953
imp 2526 25954
imp 25946 25955
all 25956
all 25957
all 25958
s 8485
* 25960 5
s 25961
= 592 25962
imp 25963 89
all 25964
imp 25965 89
* 1 25962
+ 25967 142
= 17 25968
imp 25969 89
all 25970
imp 25971 89
imp 25972 89
imp 25966 25973
imp 25974 89
= 7 8655
imp 25976 89
all 25977
imp 25978 89
= 8034 3100
imp 25980 89
all 25981
imp 25982 89
imp 25983 89
imp 3097 25984
imp 25985 89
imp 25986 2061
imp 25987 89
imp 25988 89
imp 499 25989
imp 25990 89
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
all 25995
imp 25996 89
imp 25979 25997
all 25998
imp 25999 89
imp 25975 26000
imp 26001 89
imp 26002 89
imp 2023 26003
imp 26004 89
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
all 26009
imp 26010 89
* 8485 5
s 26012
= 695 26013
imp 26014 89
all 26015
imp 26016 89
* 1 26013
+ 26018 127
= 17 26019
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
imp 26017 26024
imp 26025 89
imp 7821 2356
all 26027
imp 26028 89
imp 26026 26029
imp 26030 89
imp 26031 89
imp 2023 26032
imp 26033 89
imp 26034 89
all 26035
imp 26036 89
imp 26037 89
all 26038
imp 26039 89
imp 26040 3166
imp 26011 26041
imp 25959 26042
imp 25942 26043
imp 25935 26044
all 26045
all 26046
all 26047
all 26048
all 26049
all 26050
= 143 7273
imp 26052 89
all 26053
imp 26054 89
= 695 8034
imp 26056 89
all 26057
imp 26058 89
imp 26059 3065
all 26060
all 26061
all 26062
s 8655
* 26064 5
s 26065
= 592 26066
imp 26067 89
all 26068
imp 26069 89
* 1 26066
+ 26071 142
= 17 26072
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
imp 26070 26077
imp 26078 89
= 7 8827
imp 26080 89
all 26081
imp 26082 89
imp 26083 3118
all 26084
imp 26085 89
imp 26079 26086
imp 26087 89
imp 26088 89
imp 2023 26089
imp 26090 89
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
all 26095
imp 26096 89
* 8655 5
s 26098
= 695 26099
imp 26100 89
all 26101
imp 26102 89
* 1 26099
+ 26104 127
= 17 26105
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
imp 26103 26110
imp 26111 89
imp 8038 2356
all 26113
imp 26114 89
imp 26112 26115
imp 26116 89
imp 26117 89
imp 2023 26118
imp 26119 89
imp 26120 89
all 26121
imp 26122 89
imp 26123 89
all 26124
imp 26125 89
imp 26126 3166
imp 26097 26127
imp 26063 26128
imp 3058 26129
imp 26055 26130
all 26131
all 26132
all 26133
all 26134
all 26135
all 26136
all 26137
spec 3179 5478 4713
spec 26138 5373 26139
spec 26051 3188 26140
spec 25931 142 26141
spec 25789 127 26142
spec 25630 720 26143
spec 25516 549 26144
spec 25393 2110 26145
spec 25286 1 26146
mp 25212 26147 4713
mp 25208 26148 4713
mp 25193 26149 4713
mp 25167 26150 4713
mp 25074 26151 4713
subst 11977 2110 2446 26152 12402
= 12600 1
+ 542 394
subst 4187 753 26155 4713 12414
= 2618 11336
= 3906 5978
imp 26158 89
all 26159
imp 26160 89
+ 5983 753
= 17 26162
imp 26163 89
all 26164
imp 26165 89
imp 26166 89
imp 26161 26167
imp 26168 89
imp 5995 10933
all 26170
imp 26171 89
imp 26169 26172
imp 26173 89
imp 26174 89
imp 2023 26175
imp 26176 89
imp 26177 89
all 26178
imp 26179 89
imp 26180 89
all 26181
imp 26182 89
imp 7923 729
imp 19076 26184
imp 5957 26185
all 26186
all 26187
all 26188
imp 777 4358
imp 5846 26190
all 26191
all 26192
imp 2965 37
imp 1943 26194
imp 5961 26195
imp 5957 26196
all 26197
all 26198
all 26199
imp 26200 89
imp 26193 26201
imp 26202 89
imp 10623 762
imp 3274 26204
imp 6052 26205
all 26206
all 26207
all 26208
imp 6093 6140
imp 26210 89
imp 26211 89
imp 2023 26212
imp 26213 89
imp 26214 89
all 26215
imp 26216 89
imp 26217 89
all 26218
imp 26219 89
imp 4307 10812
all 26221
imp 26222 89
imp 6137 26223
imp 26224 89
imp 26225 89
imp 2023 26226
imp 26227 89
imp 26228 89
all 26229
imp 26230 89
imp 26231 89
all 26232
imp 26233 89
imp 26234 119
imp 26220 26235
imp 26209 26236
imp 6064 26237
imp 558 4307
imp 6056 26239
all 26240
all 26241
imp 6174 2828
imp 6170 26243
all 26244
all 26245
all 26246
imp 26247 89
imp 26242 26248
imp 26249 89
imp 10922 2812
imp 22086 26251
imp 6170 26252
all 26253
all 26254
all 26255
imp 6202 25376
imp 26257 89
imp 26258 89
imp 2023 26259
imp 26260 89
imp 26261 89
all 26262
imp 26263 89
imp 26264 89
all 26265
imp 26266 89
imp 6206 10985
all 26268
imp 26269 89
imp 6232 26270
imp 26271 89
imp 26272 89
imp 2023 26273
imp 26274 89
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
all 26279
imp 26280 89
imp 26281 119
imp 26267 26282
imp 26256 26283
imp 26250 26284
all 26285
= 720 2958
imp 26287 89
all 26288
imp 26289 89
imp 26290 89
imp 2956 26291
imp 26292 89
imp 26293 6206
imp 6174 26294
all 26295
all 26296
= 184 7007
imp 26298 89
all 26299
imp 26300 89
= 753 2035
imp 26302 89
all 26303
imp 26304 89
imp 26305 89
imp 2033 26306
imp 26307 89
= 753 551
imp 26309 89
all 26310
imp 26311 89
imp 26312 89
imp 548 26313
imp 26314 89
imp 26315 37
imp 26308 26316
imp 26301 26317
imp 25416 26318
all 26319
all 26320
all 26321
imp 26322 89
imp 26297 26323
imp 26324 89
= 753 3267
imp 26326 89
all 26327
imp 26328 89
imp 26329 89
imp 3266 26330
imp 26331 89
imp 10801 2612
imp 26332 26333
imp 25416 26334
all 26335
all 26336
all 26337
= 592 25482
imp 26339 89
all 26340
imp 26341 89
+ 25487 142
= 17 26343
imp 26344 89
all 26345
imp 26346 89
imp 26347 89
imp 26342 26348
imp 26349 89
imp 26350 25498
imp 26351 89
imp 26352 89
imp 2023 26353
imp 26354 89
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
all 26359
imp 26360 89
imp 7011 11066
all 26362
imp 26363 89
imp 25495 26364
imp 26365 89
imp 26366 89
imp 2023 26367
imp 26368 89
imp 26369 89
all 26370
imp 26371 89
imp 26372 89
all 26373
imp 26374 89
imp 26375 119
imp 26361 26376
imp 26338 26377
imp 26325 26378
all 26379
all 26380
imp 2965 7011
imp 26301 26382
all 26383
all 26384
= 184 7151
imp 26386 89
all 26387
imp 26388 89
imp 26389 3232
imp 25538 26390
all 26391
all 26392
all 26393
imp 26394 89
imp 26385 26395
imp 26396 89
imp 10974 3218
imp 3274 26398
imp 25538 26399
all 26400
all 26401
all 26402
= 592 25595
imp 26404 89
all 26405
imp 26406 89
+ 25600 142
= 17 26408
imp 26409 89
all 26410
imp 26411 89
imp 26412 89
imp 26407 26413
imp 26414 89
imp 26415 25611
imp 26416 89
imp 26417 89
imp 2023 26418
imp 26419 89
imp 26420 89
all 26421
imp 26422 89
imp 26423 89
all 26424
imp 26425 89
imp 7155 13291
all 26427
imp 26428 89
imp 25608 26429
imp 26430 89
imp 26431 89
imp 2023 26432
imp 26433 89
imp 26434 89
all 26435
imp 26436 89
imp 26437 89
all 26438
imp 26439 89
imp 26440 119
imp 26426 26441
imp 26403 26442
imp 26397 26443
all 26444
all 26445
all 26446
imp 2965 7155
imp 26389 26448
all 26449
all 26450
= 184 7273
imp 26452 89
all 26453
imp 26454 89
imp 26455 3232
imp 25652 26456
all 26457
all 26458
all 26459
imp 26460 89
imp 26451 26461
imp 26462 89
= 6166 2196
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
imp 2194 26468
imp 26469 89
imp 26470 5501
imp 3274 26471
imp 25652 26472
all 26473
all 26474
all 26475
= 592 25735
imp 26477 89
all 26478
imp 26479 89
+ 25740 142
= 17 26481
imp 26482 89
all 26483
imp 26484 89
imp 26485 89
imp 26480 26486
imp 26487 89
imp 7277 5813
all 26489
imp 26490 89
imp 26488 26491
imp 26492 89
imp 26493 89
imp 2023 26494
imp 26495 89
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
all 26500
imp 26501 89
= 7151 2338
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
imp 2335 26507
imp 26508 89
imp 26509 2061
imp 26510 89
imp 26511 89
imp 499 26512
imp 26513 89
imp 26514 89
all 26515
imp 26516 89
imp 26517 89
all 26518
imp 26519 89
imp 7277 26520
all 26521
imp 26522 89
imp 25748 26523
imp 26524 89
imp 26525 89
imp 2023 26526
imp 26527 89
imp 26528 89
all 26529
imp 26530 89
imp 26531 89
all 26532
imp 26533 89
imp 26534 119
imp 26502 26535
imp 26476 26536
imp 26463 26537
all 26538
all 26539
all 26540
all 26541
imp 2965 7277
imp 26455 26543
all 26544
all 26545
= 184 7576
imp 26547 89
all 26548
imp 26549 89
imp 26550 3232
imp 25811 26551
all 26552
all 26553
all 26554
imp 26555 89
imp 26546 26556
imp 26557 89
imp 2203 6380
imp 3274 26559
imp 25811 26560
all 26561
all 26562
all 26563
= 592 25894
imp 26565 89
all 26566
imp 26567 89
+ 25899 142
= 17 26569
imp 26570 89
all 26571
imp 26572 89
imp 26573 89
imp 26568 26574
imp 26575 89
imp 7580 7385
all 26577
imp 26578 89
imp 26576 26579
imp 26580 89
imp 26581 89
imp 2023 26582
imp 26583 89
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
imp 25921 119
imp 26590 26591
imp 26564 26592
imp 26558 26593
all 26594
all 26595
all 26596
all 26597
all 26598
imp 2965 7580
imp 26550 26600
all 26601
all 26602
= 184 7817
imp 26604 89
all 26605
imp 26606 89
imp 26607 3232
imp 25946 26608
all 26609
all 26610
all 26611
imp 26612 89
imp 26603 26613
imp 26614 89
= 3188 2605
imp 26616 89
all 26617
imp 26618 89
imp 26619 89
imp 2603 26620
imp 26621 89
imp 2203 26622
imp 3274 26623
imp 25946 26624
all 26625
all 26626
all 26627
= 592 26013
imp 26629 89
all 26630
imp 26631 89
+ 26018 142
= 17 26633
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
imp 26632 26638
imp 26639 89
= 5478 3100
imp 26641 89
all 26642
imp 26643 89
imp 26644 89
imp 3097 26645
imp 26646 89
imp 26647 2061
imp 26648 89
imp 26649 89
imp 499 26650
imp 26651 89
imp 26652 89
all 26653
imp 26654 89
imp 26655 89
all 26656
imp 26657 89
imp 7821 26658
all 26659
imp 26660 89
imp 26640 26661
imp 26662 89
imp 26663 89
imp 2023 26664
imp 26665 89
imp 26666 89
all 26667
imp 26668 89
imp 26669 89
all 26670
imp 26671 89
imp 26040 119
imp 26672 26673
imp 26628 26674
imp 26615 26675
all 26676
all 26677
all 26678
all 26679
all 26680
all 26681
imp 2965 7821
imp 26607 26683
all 26684
all 26685
= 184 8034
imp 26687 89
all 26688
imp 26689 89
imp 26690 3232
imp 26059 26691
all 26692
all 26693
all 26694
imp 26695 89
imp 26686 26696
imp 26697 89
imp 26059 3321
all 26699
all 26700
all 26701
= 592 26099
imp 26703 89
all 26704
imp 26705 89
+ 26104 142
= 17 26707
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
imp 26706 26712
imp 26713 89
imp 8038 3118
all 26715
imp 26716 89
imp 26714 26717
imp 26718 89
imp 26719 89
imp 2023 26720
imp 26721 89
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
all 26726
imp 26727 89
imp 26126 119
imp 26728 26729
imp 26702 26730
imp 26698 26731
all 26732
all 26733
all 26734
all 26735
all 26736
all 26737
all 26738
spec 26739 142 4713
spec 26682 127 26740
spec 26599 3181 26741
spec 26542 3098 26742
spec 26447 17 26743
spec 26381 5 26744
spec 26286 1 26745
spec 26238 542 26746
mp 26203 26747 4713
= 695 6078
imp 26749 89
all 26750
imp 26751 89
imp 7923 25187
imp 6548 26753
imp 26752 26754
all 26755
all 26756
all 26757
imp 21686 940
imp 25236 2410
imp 26760 89
imp 26759 26761
imp 26762 89
imp 12495 26763
imp 24812 26764
imp 2894 26765
imp 24803 26766
all 26767
all 26768
all 26769
all 26770
imp 2510 25241
imp 6052 26772
all 26773
all 26774
all 26775
imp 24888 1676
+ 6166 1
= 26778 142
imp 26779 89
all 26780
imp 26781 89
imp 26782 2552
imp 26783 89
imp 26777 26784
imp 26785 89
imp 11282 2414
imp 26786 26787
imp 3058 26788
imp 24888 26789
all 26790
all 26791
all 26792
all 26793
= 695 6187
imp 26795 89
all 26796
imp 26797 89
= 184 7701
imp 26799 89
all 26800
imp 26801 89
+ 7706 17
= 5478 26803
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
imp 26802 26808
imp 26809 89
imp 10623 14143
imp 26810 26811
imp 26798 26812
all 26813
all 26814
all 26815
imp 26816 26209
imp 6064 26817
imp 26794 26818
imp 26776 26819
imp 2510 25334
imp 1179 26821
all 26822
all 26823
all 26824
imp 24597 2414
imp 2773 26826
imp 2760 26827
imp 2764 26828
all 26829
all 26830
all 26831
all 26832
imp 558 1148
imp 1239 26834
all 26835
all 26836
imp 541 2828
imp 1179 26838
all 26839
all 26840
all 26841
imp 26842 89
imp 26837 26843
imp 26844 89
= 184 7910
imp 26846 89
all 26847
imp 26848 89
+ 7915 17
= 4347 26850
imp 26851 89
all 26852
imp 26853 89
imp 26854 89
imp 26849 26855
imp 26856 89
imp 10922 25333
imp 26857 26858
imp 3244 26859
all 26860
all 26861
all 26862
imp 1179 26252
all 26864
all 26865
all 26866
imp 26863 26867
imp 26845 26868
imp 26833 26869
imp 26825 26870
all 26871
imp 2510 25441
imp 1179 26873
all 26874
all 26875
all 26876
= 2110 3051
imp 26878 89
all 26879
imp 26880 89
imp 26881 89
imp 3049 26882
imp 26883 89
imp 25187 2414
imp 2773 26885
imp 26884 26886
imp 2764 26887
all 26888
all 26889
all 26890
all 26891
imp 26293 1148
imp 1239 26893
all 26894
all 26895
imp 541 26317
imp 1179 26897
all 26898
all 26899
all 26900
imp 26901 89
imp 26896 26902
imp 26903 89
= 184 10610
imp 26905 89
all 26906
imp 26907 89
+ 10615 17
= 4345 26909
imp 26910 89
all 26911
imp 26912 89
imp 26913 89
imp 26908 26914
imp 26915 89
imp 10801 25440
imp 26916 26917
imp 3244 26918
all 26919
all 26920
all 26921
imp 1179 26334
all 26923
all 26924
all 26925
imp 26922 26926
imp 26904 26927
imp 26892 26928
imp 26877 26929
all 26930
all 26931
imp 2510 25554
imp 1179 26933
all 26934
all 26935
all 26936
imp 14143 2414
imp 2773 26938
imp 3058 26939
imp 2764 26940
all 26941
all 26942
all 26943
all 26944
= 184 10909
imp 26946 89
all 26947
imp 26948 89
+ 10914 17
= 4295 26950
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
imp 26949 26955
imp 26956 89
imp 10974 25553
imp 26957 26958
imp 3244 26959
all 26960
all 26961
all 26962
imp 1179 26399
all 26964
all 26965
all 26966
imp 26963 26967
imp 3240 26968
imp 26945 26969
imp 26937 26970
all 26971
all 26972
all 26973
imp 2510 25668
imp 1179 26975
all 26976
all 26977
all 26978
imp 25333 2414
imp 2773 26980
imp 3058 26981
imp 2764 26982
all 26983
all 26984
all 26985
all 26986
= 184 10788
imp 26988 89
all 26989
imp 26990 89
+ 10793 17
= 4298 26992
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
imp 26991 26997
imp 26998 89
imp 11055 25667
imp 26999 27000
imp 3244 27001
all 27002
all 27003
all 27004
= 3098 755
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
imp 752 27010
imp 27011 89
imp 11055 27012
imp 3274 27013
imp 1179 27014
all 27015
all 27016
all 27017
imp 27005 27018
imp 3240 27019
imp 26987 27020
imp 26979 27021
all 27022
all 27023
all 27024
all 27025
imp 2510 25827
imp 1179 27027
all 27028
all 27029
all 27030
imp 25440 2414
imp 2773 27032
imp 3058 27033
imp 2764 27034
all 27035
all 27036
all 27037
all 27038
= 184 10961
imp 27040 89
all 27041
imp 27042 89
+ 10966 17
= 4303 27044
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
imp 27043 27049
imp 27050 89
imp 13280 25826
imp 27051 27052
imp 3244 27053
all 27054
all 27055
all 27056
imp 13280 762
imp 3274 27058
imp 1179 27059
all 27060
all 27061
all 27062
imp 27057 27063
imp 3240 27064
imp 27039 27065
imp 27031 27066
all 27067
all 27068
all 27069
all 27070
all 27071
* 183 7273
s 27073
= 7 27074
imp 27075 89
all 27076
imp 27077 89
* 1 27074
+ 27079 5
= 7576 27080
imp 27081 89
all 27082
imp 27083 89
imp 27084 89
imp 27078 27085
imp 27086 89
imp 2203 27087
imp 2510 27088
imp 1179 27089
all 27090
all 27091
all 27092
= 7007 3211
imp 27094 89
all 27095
imp 27096 89
imp 27097 89
imp 3209 27098
imp 27099 89
imp 27100 2414
imp 2773 27101
imp 3058 27102
imp 2764 27103
all 27104
all 27105
all 27106
all 27107
= 6166 3249
imp 27109 89
all 27110
imp 27111 89
imp 27112 89
imp 3248 27113
imp 27114 89
imp 13395 27087
imp 27115 27116
imp 3244 27117
all 27118
all 27119
all 27120
imp 13395 762
imp 3274 27122
imp 1179 27123
all 27124
all 27125
all 27126
imp 27121 27127
imp 3240 27128
imp 27108 27129
imp 27093 27130
all 27131
all 27132
all 27133
all 27134
all 27135
all 27136
* 183 7576
s 27138
= 7 27139
imp 27140 89
all 27141
imp 27142 89
* 1 27139
+ 27144 5
= 7817 27145
imp 27146 89
all 27147
imp 27148 89
imp 27149 89
imp 27143 27150
imp 27151 89
imp 2203 27152
imp 2510 27153
imp 1179 27154
all 27155
all 27156
all 27157
imp 13544 27152
imp 3256 27159
imp 3244 27160
all 27161
all 27162
all 27163
imp 13544 762
imp 3274 27165
imp 1179 27166
all 27167
all 27168
all 27169
imp 27164 27170
imp 3240 27171
imp 3226 27172
imp 27158 27173
all 27174
all 27175
all 27176
all 27177
all 27178
all 27179
all 27180
* 183 7817
s 27182
= 7 27183
imp 27184 89
all 27185
imp 27186 89
* 1 27183
+ 27188 5
= 8034 27189
imp 27190 89
all 27191
imp 27192 89
imp 27193 89
imp 27187 27194
imp 27195 89
imp 2203 27196
imp 2510 27197
imp 1179 27198
all 27199
all 27200
all 27201
= 7576 3100
imp 27203 89
all 27204
imp 27205 89
imp 27206 89
imp 3097 27207
imp 27208 89
imp 27209 27196
imp 3256 27210
imp 3244 27211
all 27212
all 27213
all 27214
imp 27209 762
imp 3274 27216
imp 1179 27217
all 27218
all 27219
all 27220
imp 27215 27221
imp 3240 27222
imp 3226 27223
imp 27202 27224
all 27225
all 27226
all 27227
all 27228
all 27229
all 27230
all 27231
all 27232
* 183 8034
s 27234
= 7 27235
imp 27236 89
all 27237
imp 27238 89
* 1 27235
+ 27240 5
= 8237 27241
imp 27242 89
all 27243
imp 27244 89
imp 27245 89
imp 27239 27246
imp 27247 89
imp 2203 27248
imp 2510 27249
imp 1179 27250
all 27251
all 27252
all 27253
imp 3107 27248
imp 3256 27255
imp 3244 27256
all 27257
all 27258
all 27259
imp 27260 3280
imp 3240 27261
imp 3226 27262
imp 27254 27263
all 27264
all 27265
all 27266
all 27267
all 27268
all 27269
all 27270
all 27271
all 27272
= 8426 3190
imp 27274 89
all 27275
imp 27276 89
imp 27277 89
imp 3187 27278
imp 27279 89
imp 2203 27280
imp 2510 27281
imp 1179 27282
all 27283
all 27284
all 27285
imp 3107 27280
imp 3256 27287
imp 3244 27288
all 27289
all 27290
all 27291
imp 27292 3280
imp 3240 27293
imp 3226 27294
imp 27286 27295
all 27296
all 27297
all 27298
all 27299
all 27300
all 27301
all 27302
all 27303
all 27304
all 27305
spec 3295 5373 4713
spec 27306 3188 27307
spec 27273 3181 27308
spec 27233 3098 27309
spec 27181 3059 27310
spec 27137 2336 27311
spec 27072 142 27312
spec 27026 127 27313
spec 26974 17 27314
spec 26932 5 27315
spec 26872 5478 27316
spec 26820 720 27317
mp 25193 27318 4713
mp 26771 27319 4713
mp 26203 27320 4713
mp 26758 27321 4713
mp 26189 26748 27322
mp 25074 27323 4713
mp 26183 27324 4713
subst 967 1 542 27325 10100
= 12931 11336
= 1878 25195
imp 27328 89
all 27329
imp 27330 89
+ 25200 542
= 5478 27332
imp 27333 89
all 27334
imp 27335 89
imp 27336 89
imp 27331 27337
imp 27338 89
= 7 25218
imp 27340 89
all 27341
imp 27342 89
+ 25223 5
= 4347 27344
imp 27345 89
all 27346
imp 27347 89
imp 27348 89
imp 27343 27349
imp 27350 89
imp 27351 15406
imp 25231 27352
= 184 25292
imp 27354 89
all 27355
imp 27356 89
+ 25297 17
= 4345 27358
imp 27359 89
all 27360
imp 27361 89
imp 27362 89
imp 27357 27363
imp 27364 89
= 7 25292
imp 27366 89
all 27367
imp 27368 89
+ 25297 5
= 4345 27370
imp 27371 89
all 27372
imp 27373 89
imp 27374 89
imp 27369 27375
imp 27376 89
imp 27377 119
imp 27365 27378
all 27379
imp 10922 119
imp 26957 27381
all 27382
all 27383
= 4298 492
imp 27385 89
all 27386
imp 27387 89
imp 27388 89
imp 490 27389
imp 27390 89
= 4298 647
imp 27392 89
all 27393
imp 27394 89
imp 27395 89
imp 646 27396
imp 27397 89
imp 27398 119
imp 27391 27399
all 27400
all 27401
all 27402
spec 660 5373 4713
spec 27403 3188 27404
spec 27384 720 27405
spec 27380 549 27406
spec 27353 394 27407
mp 25208 27408 4713
* 4373 3181
s 27410
= 1878 27411
imp 27412 89
all 27413
imp 27414 89
* 1 27411
+ 27416 542
= 3188 27417
imp 27418 89
all 27419
imp 27420 89
imp 27421 89
imp 27415 27422
imp 27423 89
= 3906 24786
imp 27425 89
all 27426
imp 27427 89
+ 24791 753
= 3098 27429
imp 27430 89
all 27431
imp 27432 89
imp 27433 89
imp 27428 27434
imp 27435 89
= 4374 4373
imp 27437 89
all 27438
imp 27439 89
= 6923 5868
imp 27441 89
all 27442
imp 27443 89
* 5868 3098
s 27445
= 11630 27446
imp 27447 89
all 27448
imp 27449 89
* 1 27446
+ 27451 2110
= 3181 27452
imp 27453 89
all 27454
imp 27455 89
imp 27456 89
imp 27450 27457
imp 27458 89
* 5868 3188
s 27460
= 7 27461
imp 27462 89
all 27463
imp 27464 89
* 1 27461
+ 27466 5
= 5373 27467
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
imp 27465 27472
imp 27473 89
imp 27474 27351
imp 27459 27475
imp 27444 27476
= 7066 5976
imp 27478 89
all 27479
imp 27480 89
* 5976 3181
s 27482
= 184 27483
imp 27484 89
all 27485
imp 27486 89
* 1 27483
+ 27488 17
= 3188 27489
imp 27490 89
all 27491
imp 27492 89
imp 27493 89
imp 27487 27494
imp 27495 89
* 5976 5373
s 27497
= 7 27498
imp 27499 89
all 27500
imp 27501 89
* 1 27498
+ 27503 5
= 5478 27504
imp 27505 89
all 27506
imp 27507 89
imp 27508 89
imp 27502 27509
imp 27510 89
imp 27511 24597
imp 27496 27512
imp 27481 27513
all 27514
spec 26757 5478 4713
spec 27515 720 27516
spec 27477 394 27517
spec 107 5651 4713
mp 27440 27518 27519
mp 27436 27520 4713
mp 27424 27521 4713
mp 27339 27409 27522
refl 549
law 27524
subst 4662 549 394 27523 27525
= 1 11336
+ 394 542
spec 12932 394 12933
refl 26155
law 27530
subst 27527 26155 27528 27529 27531
subst 27327 394 549 27526 27532
subst 26157 542 1 27326 27533
subst 26154 26155 753 26156 27534
subst 4187 2446 2110 26153 27535
mp 25133 4713 27536
intro 27537
gen 27538
mp 25076 25132 27539
intro 27540
dne 27541
intro 27542
mp 24695 4713 4713
intro 27544
intro 27545
mp 24697 4713 27546
intro 27547
dne 27548
mp 24695 27543 27549
intro 27550
mp 24664 4713 4713
intro 27552
intro 27553
mp 24697 4713 27554
intro 27555
dne 27556
mp 24664 27551 27557
intro 27558
mp 24698 27559 4713
intro 27560
mp 24698 4713 4713
intro 27562
intro 27563
mp 24700 4713 27564
intro 27565
dne 27566
mp 24698 27561 27567
intro 27568
mp 24649 4713 4713
intro 27570
intro 27571
mp 24700 4713 27572
intro 27573
dne 27574
mp 24649 27569 27575
intro 27576
mp 24701 27577 4713
mp 25060 4713 27578
intro 27579
gen 27580
mp 24703 4713 27581
intro 27582
dne 27583
mp 25059 4713 27584
intro 27585
gen 27586
mp 24706 25058 27587
intro 27588
dne 27589
mp 24637 4713 27590
intro 27591
gen 27592
mp 24558 4713 27593
intro 27594
dne 27595
mp 24636 4713 27596
intro 27597
gen 27598
mp 24561 24635 27599
intro 27600
dne 27601
intro 27602
mp 24291 4713 4713
intro 27604
intro 27605
mp 24293 4713 27606
intro 27607
dne 27608
mp 24291 27603 27609
intro 27610
mp 24290 4713 4713
intro 27612
intro 27613
mp 24293 4713 27614
intro 27615
dne 27616
mp 24290 27611 27617
intro 27618
mp 24294 4713 4713
intro 27620
intro 27621
mp 24296 4713 27622
intro 27623
dne 27624
mp 24294 27619 27625
intro 27626
mp 24275 4713 4713
intro 27628
intro 27629
mp 24296 4713 27630
intro 27631
dne 27632
mp 24275 27627 27633
intro 27634
mp 24297 27635 4713
mp 22629 4713 27636
intro 27637
gen 27638
mp 24299 4713 27639
intro 27640
dne 27641
mp 22628 4713 27642
intro 27643
gen 27644
mp 24302 24541 27645
intro 27646
dne 27647
mp 16239 4713 27648
intro 27649
gen 27650
mp 24244 24261 27651
intro 27652
dne 27653
intro 27654
= 7 9431
imp 27656 89
all 27657
imp 27658 89
spec 282 1 4713
spec 281 753 27660
imp 22178 10501
imp 22237 27662
imp 558 3091
imp 20038 27664
all 27665
spec 27666 753 4713
spec 27663 1 27667
mp 22233 27668 22257
mp 24226 27669 4713
mp 27659 27661 27670
mp 24242 27655 27671
mp 37 4713 27672
intro 27673
gen 27674
mp 24228 24238 27675
intro 27676
dne 27677
intro 27678
mp 24109 4713 4713
intro 27680
intro 27681
mp 24111 4713 27682
intro 27683
dne 27684
mp 24109 27679 27685
intro 27686
mp 24104 4713 4713
intro 27688
intro 27689
mp 24111 4713 27690
intro 27691
dne 27692
mp 24104 27687 27693
intro 27694
mp 24112 27695 4713
intro 27696
intro 27697
intro 27698
intro 27699
gen 27700
gen 27701
gen 27702
gen 27703
gen 27704
gen 27705
gen 27706
gen 27707
intro 27708
gen 27709
mp 24144 24214 27710
mp 3364 24100 27711
intro 27712
imp 24445 89
all 27714
imp 5501 89
all 27716
imp 27717 89
= 3181 348
imp 27719 89
all 27720
imp 27721 89
imp 27722 89
imp 337 27723
imp 27724 89
imp 27725 89
all 27726
imp 27727 89
all 27728
spec 365 2110 4713
spec 27729 753 27730
spec 27718 17 27731
imp 23849 89
all 27733
imp 3218 89
all 27735
imp 27736 89
= 3098 348
imp 27738 89
all 27739
imp 27740 89
imp 27741 89
imp 337 27742
imp 27743 89
imp 27744 89
all 27745
imp 27746 89
all 27747
spec 365 753 4713
spec 27748 720 27749
spec 27737 17 27750
= 695 12482
imp 27752 89
all 27753
imp 27754 89
+ 12487 127
= 5478 27756
imp 27757 89
all 27758
imp 27759 89
imp 27760 89
imp 27755 27761
imp 27762 89
imp 7923 119
imp 26857 27764
s 23293
= 184 27766
imp 27767 89
all 27768
imp 27769 89
* 1 27766
+ 27771 17
= 4345 27772
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
imp 27770 27777
imp 27778 89
= 7 27766
imp 27780 89
all 27781
imp 27782 89
+ 27771 5
= 4345 27784
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
imp 27783 27789
imp 27790 89
imp 27791 119
imp 27779 27792
all 27793
spec 27384 5 27405
spec 27794 1 27795
spec 27765 17 27796
= 820 720
imp 27798 89
all 27799
imp 27800 89
= 17 142
imp 23918 27802
= 2446 394
imp 27804 89
all 27805
imp 27806 89
= 17 591
imp 27807 27808
imp 27809 89
imp 27803 27810
imp 27811 89
imp 23880 7923
imp 27812 27813
imp 27801 27814
= 1878 753
imp 27816 89
all 27817
imp 27818 89
= 1878 720
imp 27820 89
all 27821
imp 27822 89
= 5 394
imp 27823 27824
= 2618 542
imp 27826 89
all 27827
imp 27828 89
= 5 593
imp 27829 27830
imp 27831 89
imp 27825 27832
imp 27833 89
imp 23952 24597
imp 27834 27835
imp 27819 27836
all 27837
imp 4497 25187
imp 24550 27839
imp 4294 27840
all 27841
all 27842
spec 27843 127 4713
spec 27838 5 27844
spec 27815 1 27845
mp 2546 27846 4713
mp 2773 27847 4713
mp 23849 27848 4713
mp 12495 27797 27849
* 593 3181
s 27851
= 695 27852
imp 27853 89
all 27854
imp 27855 89
* 1 27852
+ 27857 127
= 3188 27858
imp 27859 89
all 27860
imp 27861 89
imp 27862 89
imp 27856 27863
imp 27864 89
* 593 3059
s 27866
= 184 27867
imp 27868 89
all 27869
imp 27870 89
* 1 27867
+ 27872 17
= 3098 27873
imp 27874 89
all 27875
imp 27876 89
imp 27877 89
imp 27871 27878
imp 27879 89
= 820 873
imp 27881 89
all 27882
imp 27883 89
= 1878 3663
imp 27885 89
all 27886
imp 27887 89
* 1877 3098
s 27889
= 695 27890
imp 27891 89
all 27892
imp 27893 89
* 1 27890
+ 27895 127
= 3181 27896
imp 27897 89
all 27898
imp 27899 89
imp 27900 89
imp 27894 27901
imp 27902 89
* 1877 3188
s 27904
= 7 27905
imp 27906 89
all 27907
imp 27908 89
* 1 27905
+ 27910 5
= 5373 27911
imp 27912 89
all 27913
imp 27914 89
imp 27915 89
imp 27909 27916
imp 27917 89
imp 27918 7923
imp 27903 27919
imp 27888 27920
= 874 2970
imp 27922 89
all 27923
imp 27924 89
* 873 3181
s 27926
= 184 27927
imp 27928 89
all 27929
imp 27930 89
* 1 27927
+ 27932 17
= 3188 27933
imp 27934 89
all 27935
imp 27936 89
imp 27937 89
imp 27931 27938
imp 27939 89
* 873 5373
s 27941
= 7 27942
imp 27943 89
all 27944
imp 27945 89
* 1 27942
+ 27947 5
= 5478 27948
imp 27949 89
all 27950
imp 27951 89
imp 27952 89
imp 27946 27953
imp 27954 89
imp 27955 24597
imp 27940 27956
imp 27925 27957
all 27958
imp 9435 26754
all 27960
all 27961
spec 27962 142 4713
spec 27959 5 27963
spec 27921 17 27964
imp 18947 1882
imp 27823 27966
imp 123 878
imp 16012 27968
all 27969
spec 140 591 4713
spec 27970 542 27971
spec 27967 1877 27972
mp 23918 27973 4713
mp 18943 27974 18961
mp 27884 27965 27975
mp 27880 27976 4713
mp 27865 27977 4713
mp 27763 27850 27978
subst 23880 1 17 27979 4713
mp 23983 4713 27980
intro 27981
gen 27982
mp 27734 27751 27983
intro 27984
dne 27985
intro 27986
= 127 127
imp 2764 27988
= 127 313
imp 2769 27990
imp 27991 89
imp 27989 27992
imp 27993 89
= 592 21633
imp 27995 89
all 27996
imp 27997 89
+ 21638 142
= 753 27999
imp 28000 89
all 28001
imp 28002 89
imp 28003 89
imp 27998 28004
imp 28005 89
= 142 142
imp 23918 28007
= 142 591
imp 27807 28009
imp 28010 89
imp 28008 28011
imp 28012 89
= 7 27867
imp 28014 89
all 28015
imp 28016 89
+ 27872 5
= 3098 28018
imp 28019 89
all 28020
imp 28021 89
imp 28022 89
imp 28017 28023
imp 28024 89
imp 2764 920
imp 2769 23894
imp 28027 89
imp 28026 28028
imp 28029 89
imp 28025 28030
imp 28013 28031
imp 28006 28032
imp 23918 28033
= 820 23000
imp 28035 89
all 28036
imp 28037 89
+ 23005 394
= 2110 28039
imp 28040 89
all 28041
imp 28042 89
imp 28043 89
imp 28038 28044
imp 28045 89
imp 23918 1447
imp 27807 14842
imp 28048 89
imp 28047 28049
imp 28050 89
imp 6380 28051
imp 27834 28052
imp 28046 28053
imp 27823 28054
all 28055
= 874 753
imp 28057 89
all 28058
imp 28059 89
= 695 23054
imp 28061 89
all 28062
imp 28063 89
+ 23059 127
= 2336 28065
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
imp 28064 28070
imp 28071 89
= 5 542
imp 28060 28073
= 2589 549
imp 28075 89
all 28076
imp 28077 89
= 5 1877
imp 28078 28079
imp 28080 89
imp 28074 28081
imp 28082 89
imp 3197 2626
imp 28083 28084
imp 28072 28085
imp 28060 28086
all 28087
all 28088
= 592 2110
imp 28090 89
all 28091
imp 28092 89
= 695 24432
imp 28094 89
all 28095
imp 28096 89
+ 24437 127
= 3059 28098
imp 28099 89
all 28100
imp 28101 89
imp 28102 89
imp 28097 28103
imp 28104 89
imp 28093 1676
= 5270 142
imp 28107 89
all 28108
imp 28109 89
imp 28110 2552
imp 28111 89
imp 28106 28112
imp 28113 89
imp 4588 940
imp 24546 2410
imp 28116 89
imp 28115 28117
imp 28118 89
imp 6517 28119
imp 28114 28120
imp 28105 28121
imp 28093 28122
all 28123
all 28124
all 28125
spec 28126 127 4713
spec 28089 17 28127
spec 28056 127 28128
spec 28034 1 28129
mp 2764 28130 4713
mp 3058 28131 4713
intro 9876
mp 27989 4713 28133
= 592 142
imp 28135 89
all 28136
imp 28137 89
spec 196 127 4713
= 2446 5
imp 28140 89
all 28141
imp 28142 89
imp 28143 824
imp 23918 28144
= 1878 17
imp 28146 89
all 28147
imp 28148 89
imp 123 1882
imp 28149 28150
all 28151
spec 140 313 4713
spec 28152 394 28153
spec 28145 127 28154
mp 2764 28155 4713
mp 2769 28156 4713
mp 28138 28139 28157
intro 28158
dne 28159
intro 28160
mp 27991 28134 28161
intro 28162
mp 27994 28132 28163
mp 24445 28164 4713
mp 2414 27987 28165
mp 3401 4713 28166
intro 28167
gen 28168
mp 27715 27732 28169
intro 28170
dne 28171
intro 28172
imp 21756 1468
imp 2764 28174
imp 762 799
imp 2863 28176
all 28177
spec 28178 17 4713
spec 28175 5 28179
mp 1179 28180 4713
mp 3274 28181 4713
mp 541 28173 28182
intro 28183
intro 28184
intro 28185
gen 28186
gen 28187
gen 28188
intro 28189
mp 3237 4713 4713
intro 28191
intro 28192
mp 3239 4713 28193
intro 28194
dne 28195
mp 3237 28190 28196
intro 28197
mp 3230 4713 4713
intro 28199
intro 28200
mp 3239 4713 28201
intro 28202
dne 28203
mp 3230 28198 28204
intro 28205
mp 3240 28206 4713
intro 28207
intro 28208
intro 28209
intro 28210
gen 28211
gen 28212
gen 28213
gen 28214
gen 28215
gen 28216
gen 28217
gen 28218
gen 28219
gen 28220
gen 28221
gen 28222
mp 3296 27713 28223
intro 28224
= 143 2970
imp 28226 89
all 28227
imp 28228 89
imp 21501 3065
all 28230
all 28231
all 28232
s 3071
* 28234 5
s 28235
= 592 28236
imp 28237 89
all 28238
imp 28239 89
* 1 28236
+ 28241 142
= 17 28242
imp 28243 89
all 28244
imp 28245 89
imp 28246 89
imp 28240 28247
imp 28248 89
= 7 10854
imp 28250 89
all 28251
imp 28252 89
imp 28253 3118
all 28254
imp 28255 89
imp 28249 28256
imp 28257 89
imp 28258 89
imp 2023 28259
imp 28260 89
imp 28261 89
all 28262
imp 28263 89
imp 28264 89
all 28265
imp 28266 89
imp 24130 3166
imp 28267 28268
imp 28233 28269
imp 3058 28270
imp 28229 28271
all 28272
all 28273
all 28274
all 28275
all 28276
all 28277
all 28278
all 28279
imp 3179 28280
all 28281
= 143 0
imp 28283 89
all 28284
imp 28285 89
imp 3526 3065
all 28287
all 28288
all 28289
s 4139
= 592 28291
imp 28292 89
all 28293
imp 28294 89
* 1 28291
+ 28296 142
= 17 28297
imp 28298 89
all 28299
imp 28300 89
imp 28301 89
imp 28295 28302
imp 28303 89
= 7 51
imp 28305 89
all 28306
imp 28307 89
imp 28308 3118
all 28309
imp 28310 89
imp 28304 28311
imp 28312 89
imp 28313 89
imp 2023 28314
imp 28315 89
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
imp 24182 3166
imp 28322 28323
imp 28290 28324
imp 3058 28325
imp 28286 28326
all 28327
all 28328
all 28329
all 28330
all 28331
all 28332
all 28333
all 28334
ind 3179
imp 2027 5813
all 28337
imp 28338 89
imp 9620 28339
imp 28340 89
imp 28341 89
imp 2023 28342
imp 28343 89
imp 28344 89
all 28345
imp 28346 89
imp 28347 89
all 28348
imp 28349 89
s 9287
= 7 28351
imp 28352 89
all 28353
imp 28354 89
* 1 28351
+ 28356 5
= 2110 28357
imp 28358 89
all 28359
imp 28360 89
imp 28361 89
imp 28355 28362
imp 28363 89
= 127 8
imp 28365 89
imp 28364 28366
imp 28367 89
imp 28368 89
imp 28350 28369
imp 28370 89
imp 28371 89
all 28372
imp 28373 89
imp 28374 89
all 28375
= 695 28291
imp 28377 89
all 28378
imp 28379 89
+ 28296 127
= 17 28381
imp 28382 89
all 28383
imp 28384 89
imp 28385 89
imp 28380 28386
imp 28387 89
imp 28308 4508
all 28389
imp 28390 89
imp 28388 28391
imp 28392 89
imp 28393 89
imp 2023 28394
imp 28395 89
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
all 28400
imp 28401 89
imp 2027 7385
all 28403
imp 28404 89
imp 9620 28405
imp 28406 89
imp 28407 89
imp 2023 28408
imp 28409 89
imp 28410 89
all 28411
imp 28412 89
imp 28413 89
all 28414
imp 28415 89
* 51 2110
s 28417
= 7 28418
imp 28419 89
all 28420
imp 28421 89
* 1 28418
+ 28423 5
= 2336 28424
imp 28425 89
all 28426
imp 28427 89
imp 28428 89
imp 28422 28429
imp 28430 89
imp 28431 2387
imp 28432 89
imp 28433 89
imp 28416 28434
imp 28435 89
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
all 28440
imp 28441 89
imp 28402 28442
spec 24458 0 24538
spec 28443 5 28444
mp 28322 28445 4713
= 17 150
= 127 148
= 1 1746
subst 1447 127 8 4713 9876
= 13 1746
imp 2251 28405
imp 28452 89
imp 28453 89
imp 2023 28454
imp 28455 89
imp 28456 89
all 28457
imp 28458 89
imp 28459 89
all 28460
imp 28461 89
imp 28462 206
imp 24990 2061
imp 28464 89
imp 28465 89
imp 499 28466
imp 28467 89
imp 28468 89
all 28469
imp 28470 89
imp 28471 89
all 28472
imp 28473 89
imp 2027 28474
all 28475
imp 28476 89
imp 2251 28477
imp 28478 89
imp 28479 89
imp 2023 28480
imp 28481 89
imp 28482 89
all 28483
imp 28484 89
imp 28485 89
all 28486
imp 28487 89
imp 28488 206
all 28489
spec 2279 753 4713
spec 28490 720 28491
spec 28463 5 28492
mp 28350 28493 4713
subst 940 5 0 28494 6639
+ 0 5
= 28496 2405
imp 9596 9637
imp 28498 89
imp 28499 89
imp 2023 28500
imp 28501 89
imp 28502 89
all 28503
imp 28504 89
imp 28505 89
all 28506
imp 28507 89
spec 10060 17 10096
mp 28508 28509 4713
subst 920 17 0 28510 9978
= 2 14331
= 820 28351
imp 28513 89
all 28514
imp 28515 89
+ 28356 394
= 2110 28517
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
imp 28516 28522
imp 28523 89
= 184 28418
imp 28525 89
all 28526
imp 28527 89
+ 28423 17
= 2336 28529
imp 28530 89
all 28531
imp 28532 89
imp 28533 89
imp 28528 28534
imp 28535 89
imp 28431 119
imp 28536 28537
* 51 2336
s 28539
= 184 28540
imp 28541 89
all 28542
imp 28543 89
* 1 28540
+ 28545 17
= 3059 28546
imp 28547 89
all 28548
imp 28549 89
imp 28550 89
imp 28544 28551
imp 28552 89
= 7 28540
imp 28554 89
all 28555
imp 28556 89
+ 28545 5
= 3059 28558
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
imp 28557 28563
imp 28564 89
imp 28565 119
imp 28553 28566
all 28567
imp 3107 119
imp 5523 28569
all 28570
all 28571
= 3181 492
imp 28573 89
all 28574
imp 28575 89
imp 28576 89
imp 490 28577
imp 28578 89
= 3181 647
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
imp 646 28584
imp 28585 89
imp 28586 119
imp 28579 28587
all 28588
all 28589
all 28590
spec 660 753 4713
spec 28591 720 28592
spec 28572 0 28593
spec 28568 1 28594
spec 28538 142 28595
mp 28364 28596 4713
* 6 2110
s 28598
= 1878 28599
imp 28600 89
all 28601
imp 28602 89
* 1 28599
+ 28604 542
= 2336 28605
imp 28606 89
all 28607
imp 28608 89
imp 28609 89
imp 28603 28610
imp 28611 89
subst 28612 394 0 4713 4713
mp 28524 28597 28613
subst 967 1 142 28614 10100
+ 0 394
= 28616 1
= 1 14331
add0 142
law 28619
refl 14853
law 28621
subst 28618 14853 142 28620 28622
spec 3 142 4713
subst 28617 142 14853 28623 28624
subst 28512 142 1 28615 28625
subst 28497 0 17 28511 28626
subst 28451 0 5 28495 28627
subst 28449 8 127 28450 28628
intro 28629
mp 28365 4713 4713
intro 28631
intro 28632
mp 28367 4713 28633
intro 28634
dne 28635
mp 28365 28630 28636
intro 28637
mp 28364 4713 4713
intro 28639
intro 28640
mp 28367 4713 28641
intro 28642
dne 28643
mp 28364 28638 28644
intro 28645
mp 28368 4713 4713
intro 28647
intro 28648
mp 28370 4713 28649
intro 28650
dne 28651
mp 28368 28646 28652
intro 28653
mp 28350 4713 4713
intro 28655
intro 28656
mp 28370 4713 28657
intro 28658
dne 28659
mp 28350 28654 28660
intro 28661
mp 28371 28662 4713
mp 28448 4713 28663
intro 28664
gen 28665
mp 28373 4713 28666
intro 28667
dne 28668
mp 28447 4713 28669
intro 28670
gen 28671
mp 28376 28446 28672
intro 28673
dne 28674
intro 28675
= 2405 5
imp 28677 89
all 28678
imp 28679 89
imp 817 9718
imp 28680 28681
spec 229 127 4713
spec 28682 0 28683
mp 28286 28684 4713
mp 16398 28685 16405
mp 1233 28676 28686
intro 28687
intro 28688
intro 28689
intro 28690
intro 28691
gen 28692
gen 28693
gen 28694
gen 28695
gen 28696
gen 28697
gen 28698
gen 28699
mp 28335 28336 28700
= 127 3663
imp 28702 89
= 592 10890
imp 28704 89
all 28705
imp 28706 89
+ 10895 142
= 17 28708
imp 28709 89
all 28710
imp 28711 89
imp 28712 89
imp 28707 28713
imp 28714 89
imp 10907 5813
all 28716
imp 28717 89
imp 28715 28718
imp 28719 89
imp 28720 89
imp 2023 28721
imp 28722 89
imp 28723 89
all 28724
imp 28725 89
imp 28726 89
all 28727
imp 28728 89
* 3071 753
s 28730
= 7 28731
imp 28732 89
all 28733
imp 28734 89
* 1 28731
+ 28736 5
= 2110 28737
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
imp 28735 28742
imp 28743 89
imp 28744 28366
imp 28745 89
imp 28746 89
imp 28729 28747
imp 28748 89
imp 28749 89
all 28750
imp 28751 89
imp 28752 89
all 28753
s 10854
* 28755 5
s 28756
= 695 28757
imp 28758 89
all 28759
imp 28760 89
* 1 28757
+ 28762 127
= 17 28763
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
imp 28761 28768
imp 28769 89
= 7 10888
imp 28771 89
all 28772
imp 28773 89
imp 28774 4508
all 28775
imp 28776 89
imp 28770 28777
imp 28778 89
imp 28779 89
imp 2023 28780
imp 28781 89
imp 28782 89
all 28783
imp 28784 89
imp 28785 89
all 28786
imp 28787 89
= 592 24331
imp 28789 89
all 28790
imp 28791 89
+ 24336 142
= 17 28793
imp 28794 89
all 28795
imp 28796 89
imp 28797 89
imp 28792 28798
imp 28799 89
imp 24348 7385
all 28801
imp 28802 89
imp 28800 28803
imp 28804 89
imp 28805 89
imp 2023 28806
imp 28807 89
imp 28808 89
all 28809
imp 28810 89
imp 28811 89
all 28812
imp 28813 89
* 10854 2110
s 28815
= 7 28816
imp 28817 89
all 28818
imp 28819 89
* 1 28816
+ 28821 5
= 2336 28822
imp 28823 89
all 28824
imp 28825 89
imp 28826 89
imp 28820 28827
imp 28828 89
imp 28829 2387
imp 28830 89
imp 28831 89
imp 28814 28832
imp 28833 89
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
imp 28788 28840
spec 24458 3663 24538
spec 28841 5 28842
mp 28267 28843 4713
= 142 1746
+ 542 142
= 394 28846
= 1 12585
refl 394
law 28849
subst 1781 394 1541 4713 28850
= 2145 2446
subst 1397 142 8 4713 23324
+ 549 18
= 12750 28854
= 1878 11342
imp 28856 89
all 28857
imp 28858 89
+ 11347 542
= 17 28860
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
imp 28859 28865
imp 28866 89
= 7 5530
imp 28868 89
all 28869
imp 28870 89
imp 28871 7725
all 28872
imp 28873 89
imp 28867 28874
imp 28875 89
imp 28876 89
imp 2023 28877
imp 28878 89
imp 28879 89
all 28880
imp 28881 89
imp 28882 89
all 28883
imp 28884 89
imp 10156 1234
= 21852 127
imp 28887 89
all 28888
imp 28889 89
imp 28890 2506
imp 28891 89
imp 28886 28892
imp 28893 89
imp 28894 3257
imp 5377 28895
all 28896
all 28897
all 28898
= 874 23433
imp 28900 89
all 28901
imp 28902 89
+ 23438 549
= 3059 28904
imp 28905 89
all 28906
imp 28907 89
imp 28908 89
imp 28903 28909
imp 28910 89
= 2618 3098
imp 28912 89
all 28913
imp 28914 89
= 2589 3181
imp 28916 89
all 28917
imp 28918 89
= 3788 23467
imp 28920 89
all 28921
imp 28922 89
+ 23472 720
= 3098 28924
imp 28925 89
all 28926
imp 28927 89
imp 28928 89
imp 28923 28929
imp 28930 89
imp 4497 6517
imp 25172 28932
imp 5482 28933
all 28934
all 28935
all 28936
= 874 11401
imp 28938 89
all 28939
imp 28940 89
+ 11406 549
= 17 28942
imp 28943 89
all 28944
imp 28945 89
imp 28946 89
imp 28941 28947
imp 28948 89
imp 24710 7934
all 28950
imp 28951 89
imp 28949 28952
imp 28953 89
imp 28954 89
imp 2023 28955
imp 28956 89
imp 28957 89
all 28958
imp 28959 89
imp 28960 89
all 28961
imp 28962 89
imp 5575 24365
imp 28964 89
imp 28965 89
imp 2023 28966
imp 28967 89
imp 28968 89
all 28969
imp 28970 89
imp 28971 89
all 28972
imp 28973 89
= 142 2446
imp 28974 28975
imp 28963 28976
imp 28937 28977
imp 28931 28978
imp 28919 28979
= 5270 3188
imp 28981 89
all 28982
imp 28983 89
* 9431 3098
s 28985
= 3906 28986
imp 28987 89
all 28988
imp 28989 89
* 1 28986
+ 28991 753
= 3181 28992
imp 28993 89
all 28994
imp 28995 89
imp 28996 89
imp 28990 28997
imp 28998 89
imp 5802 12495
imp 25240 29000
imp 5609 29001
all 29002
all 29003
all 29004
imp 24760 10634
all 29006
imp 29007 89
imp 11476 29008
imp 29009 89
imp 29010 89
imp 2023 29011
imp 29012 89
imp 29013 89
all 29014
imp 29015 89
imp 29016 89
all 29017
imp 29018 89
imp 5670 7725
all 29020
imp 29021 89
imp 5696 29022
imp 29023 89
imp 29024 89
imp 2023 29025
imp 29026 89
imp 29027 89
all 29028
imp 29029 89
imp 29030 89
all 29031
imp 29032 89
= 5 2618
imp 29033 29034
imp 29019 29035
imp 29005 29036
imp 28999 29037
imp 28984 29038
all 29039
= 21852 5373
imp 29041 89
all 29042
imp 29043 89
* 3070 3181
s 29045
= 695 29046
imp 29047 89
all 29048
imp 29049 89
* 1 29046
+ 29051 127
= 3188 29052
imp 29053 89
all 29054
imp 29055 89
imp 29056 89
imp 29050 29057
imp 29058 89
imp 6502 11282
imp 25318 29060
imp 5724 29061
all 29062
all 29063
all 29064
s 4373
* 29066 5
s 29067
= 592 29068
imp 29069 89
all 29070
imp 29071 89
* 1 29068
+ 29073 142
= 17 29074
imp 29075 89
all 29076
imp 29077 89
imp 29078 89
imp 29072 29079
imp 29080 89
imp 24844 10933
all 29082
imp 29083 89
imp 29081 29084
imp 29085 89
imp 29086 89
imp 2023 29087
imp 29088 89
imp 29089 89
all 29090
imp 29091 89
imp 29092 89
all 29093
imp 29094 89
imp 5761 7934
all 29096
imp 29097 89
imp 5787 29098
imp 29099 89
imp 29100 89
imp 2023 29101
imp 29102 89
imp 29103 89
all 29104
imp 29105 89
imp 29106 89
all 29107
imp 29108 89
imp 29109 3166
imp 29095 29110
imp 29065 29111
imp 29059 29112
imp 29044 29113
all 29114
all 29115
= 143 5478
imp 29117 89
all 29118
imp 29119 89
s 21705
= 695 29121
imp 29122 89
all 29123
imp 29124 89
* 1 29121
+ 29126 127
= 5373 29127
imp 29128 89
all 29129
imp 29130 89
imp 29131 89
imp 29125 29132
imp 29133 89
imp 7714 24597
imp 2526 29135
imp 5842 29136
all 29137
all 29138
all 29139
s 5868
* 29141 5
s 29142
= 592 29143
imp 29144 89
all 29145
imp 29146 89
* 1 29143
+ 29148 142
= 17 29149
imp 29150 89
all 29151
imp 29152 89
imp 29153 89
imp 29147 29154
imp 29155 89
= 7 5976
imp 29157 89
all 29158
imp 29159 89
imp 29160 10812
all 29161
imp 29162 89
imp 29156 29163
imp 29164 89
imp 29165 89
imp 2023 29166
imp 29167 89
imp 29168 89
all 29169
imp 29170 89
imp 29171 89
all 29172
imp 29173 89
imp 4358 10634
all 29175
imp 29176 89
imp 5909 29177
imp 29178 89
imp 29179 89
imp 2023 29180
imp 29181 89
imp 29182 89
all 29183
imp 29184 89
imp 29185 89
all 29186
imp 29187 89
imp 29188 3166
imp 29174 29189
imp 29140 29190
imp 29134 29191
imp 29120 29192
all 29193
all 29194
all 29195
= 143 4347
imp 29197 89
all 29198
imp 29199 89
* 591 5373
s 29201
= 695 29202
imp 29203 89
all 29204
imp 29205 89
* 1 29202
+ 29207 127
= 5478 29208
imp 29209 89
all 29210
imp 29211 89
imp 29212 89
imp 29206 29213
imp 29214 89
imp 10683 25187
imp 2526 29216
imp 5957 29217
all 29218
all 29219
all 29220
= 592 25136
imp 29222 89
all 29223
imp 29224 89
+ 25141 142
= 17 29226
imp 29227 89
all 29228
imp 29229 89
imp 29230 89
imp 29225 29231
imp 29232 89
imp 29233 25156
imp 29234 89
imp 29235 89
imp 2023 29236
imp 29237 89
imp 29238 89
all 29239
imp 29240 89
imp 29241 89
all 29242
imp 29243 89
imp 5995 10726
all 29245
imp 29246 89
imp 6021 29247
imp 29248 89
imp 29249 89
imp 2023 29250
imp 29251 89
imp 29252 89
all 29253
imp 29254 89
imp 29255 89
all 29256
imp 29257 89
imp 29258 3166
imp 29244 29259
imp 29221 29260
imp 29215 29261
imp 29200 29262
all 29263
all 29264
all 29265
all 29266
= 143 4345
imp 29268 89
all 29269
imp 29270 89
= 695 11082
imp 29272 89
all 29273
imp 29274 89
+ 11087 127
= 4347 29276
imp 29277 89
all 29278
imp 29279 89
imp 29280 89
imp 29275 29281
imp 29282 89
imp 2526 25241
imp 6052 29284
all 29285
all 29286
all 29287
= 592 25249
imp 29289 89
all 29290
imp 29291 89
+ 25254 142
= 17 29293
imp 29294 89
all 29295
imp 29296 89
imp 29297 89
imp 29292 29298
imp 29299 89
imp 29300 25269
imp 29301 89
imp 29302 89
imp 2023 29303
imp 29304 89
imp 29305 89
all 29306
imp 29307 89
imp 29308 89
all 29309
imp 29310 89
imp 6151 3166
imp 29311 29312
imp 29288 29313
imp 29283 29314
imp 29271 29315
all 29316
all 29317
all 29318
all 29319
all 29320
= 143 4295
imp 29322 89
all 29323
imp 29324 89
= 4345 3051
imp 29326 89
all 29327
imp 29328 89
imp 29329 89
imp 3049 29330
imp 29331 89
= 4303 2605
imp 29333 89
all 29334
imp 29335 89
imp 29336 89
imp 2603 29337
imp 29338 89
imp 2203 29339
imp 2526 29340
imp 6170 29341
all 29342
all 29343
all 29344
= 7007 3100
imp 29346 89
all 29347
imp 29348 89
imp 29349 89
imp 3097 29350
imp 29351 89
imp 29352 2061
imp 29353 89
imp 29354 89
imp 499 29355
imp 29356 89
imp 29357 89
all 29358
imp 29359 89
imp 29360 89
all 29361
imp 29362 89
imp 25359 29363
all 29364
imp 29365 89
imp 25355 29366
imp 29367 89
imp 29368 89
imp 2023 29369
imp 29370 89
imp 29371 89
all 29372
imp 29373 89
imp 29374 89
all 29375
imp 29376 89
imp 6246 3166
imp 29377 29378
imp 29345 29379
imp 29332 29380
imp 29325 29381
all 29382
all 29383
all 29384
all 29385
all 29386
all 29387
= 143 4298
imp 29389 89
all 29390
imp 29391 89
imp 25416 3065
all 29393
all 29394
all 29395
imp 25466 3118
all 29397
imp 29398 89
imp 25462 29399
imp 29400 89
imp 29401 89
imp 2023 29402
imp 29403 89
imp 29404 89
all 29405
imp 29406 89
imp 29407 89
all 29408
imp 29409 89
imp 7011 2356
all 29411
imp 29412 89
imp 25495 29413
imp 29414 89
imp 29415 89
imp 2023 29416
imp 29417 89
imp 29418 89
all 29419
imp 29420 89
imp 29421 89
all 29422
imp 29423 89
imp 29424 3166
imp 29410 29425
imp 29396 29426
imp 3058 29427
imp 29392 29428
all 29429
all 29430
all 29431
all 29432
all 29433
all 29434
all 29435
spec 29436 2336 4713
spec 29388 2110 29437
spec 29321 753 29438
spec 29267 720 29439
spec 29196 549 29440
spec 29116 542 29441
spec 29040 127 29442
spec 28980 5 29443
= 3788 4823
imp 29445 89
all 29446
imp 29447 89
= 3906 6
imp 29449 89
all 29450
imp 29451 89
imp 29452 23515
spec 282 549 4713
spec 29453 3059 29454
= 549 3087
imp 29456 89
= 2618 4823
imp 29458 89
all 29459
imp 29460 89
imp 15406 89
imp 29462 3910
imp 23515 29463
spec 225 549 4713
spec 29464 3087 29465
mp 29461 29466 4713
mp 29456 4713 4713
intro 29468
mp 29457 29467 29469
mp 29448 29455 29470
mp 28915 29444 29471
mp 28911 29472 4713
= 695 5530
imp 29474 89
all 29475
imp 29476 89
= 592 5651
imp 29478 89
all 29479
imp 29480 89
= 592 3059
imp 29482 89
all 29483
imp 29484 89
imp 29485 2687
= 6765 142
imp 29487 89
all 29488
imp 29489 89
= 17 313
imp 29490 29491
imp 29492 89
imp 29486 29493
imp 29494 89
imp 10663 6502
imp 29495 29496
imp 29481 29497
= 820 4373
imp 29499 89
all 29500
imp 29501 89
imp 9414 16382
= 6770 394
imp 29504 89
all 29505
imp 29506 89
= 5 591
imp 29507 29508
imp 29509 89
imp 29503 29510
imp 29511 89
= 7 27852
imp 29513 89
all 29514
imp 29515 89
+ 27857 5
= 3188 29517
imp 29518 89
all 29519
imp 29520 89
imp 29521 89
imp 29516 29522
imp 29523 89
imp 29524 12495
imp 29512 29525
imp 29502 29526
all 29527
imp 11418 29061
all 29529
all 29530
spec 29531 17 4713
spec 29528 5 29532
spec 29498 1 29533
= 7128 5530
imp 29535 89
all 29536
imp 29537 89
= 592 5478
imp 29539 89
all 29540
imp 29541 89
= 13437 5
imp 29543 89
all 29544
imp 29545 89
imp 29546 1487
imp 29542 29547
spec 21865 3188 21866
spec 29548 5410 29549
mp 5377 29550 4713
spec 117 3188 4713
mp 29538 29551 29552
mp 29477 29534 29553
mp 28894 29554 4713
mp 3107 29555 4713
intro 29556
intro 29557
intro 29558
gen 29559
gen 29560
gen 29561
mp 28899 29473 29562
mp 28885 29563 4713
mp 24275 29564 4713
subst 1447 127 15092 29565 9876
+ 12431 1
= 29567 28854
* 10888 2336
s 29569
= 7 29570
imp 29571 89
all 29572
imp 29573 89
* 1 29570
+ 29575 5
= 3059 29576
imp 29577 89
all 29578
imp 29579 89
imp 29580 89
imp 29574 29581
imp 29582 89
= 695 29570
imp 29584 89
all 29585
imp 29586 89
+ 29575 127
= 3059 29588
imp 29589 89
all 29590
imp 29591 89
imp 29592 89
imp 29587 29593
imp 29594 89
* 24329 3059
s 29596
= 592 29597
imp 29598 89
all 29599
imp 29600 89
* 1 29597
+ 29602 142
= 3098 29603
imp 29604 89
all 29605
imp 29606 89
imp 29607 89
imp 29601 29608
imp 29609 89
= 7 29597
imp 29611 89
all 29612
imp 29613 89
+ 29602 5
= 3098 29615
imp 29616 89
all 29617
imp 29618 89
imp 29619 89
imp 29614 29620
imp 29621 89
imp 29622 18692
imp 29610 29623
* 11340 3098
s 29625
= 184 29626
imp 29627 89
all 29628
imp 29629 89
* 1 29626
+ 29631 17
= 3181 29632
imp 29633 89
all 29634
imp 29635 89
imp 29636 89
imp 29630 29637
imp 29638 89
= 7 29626
imp 29640 89
all 29641
imp 29642 89
+ 29631 5
= 3181 29644
imp 29645 89
all 29646
imp 29647 89
imp 29648 89
imp 29643 29649
imp 29650 89
imp 29651 119
imp 29639 29652
all 29653
imp 5802 119
imp 6464 29655
all 29656
all 29657
= 5373 492
imp 29659 89
all 29660
imp 29661 89
imp 29662 89
imp 490 29663
imp 29664 89
= 5373 647
imp 29666 89
all 29667
imp 29668 89
imp 29669 89
imp 646 29670
imp 29671 89
imp 29672 119
imp 29665 29673
all 29674
all 29675
all 29676
spec 660 2336 4713
spec 29677 2110 29678
spec 29658 3087 29679
spec 29654 17 29680
spec 29624 1 29681
mp 29595 29682 4713
= 6775 720
imp 29684 89
all 29685
imp 29686 89
= 3087 3059
imp 29687 29688
= 3087 3087
imp 28915 29690
imp 29691 89
imp 29689 29692
imp 29693 89
= 6775 4823
imp 29695 89
all 29696
imp 29697 89
= 6850 4907
imp 29699 89
all 29700
imp 29701 89
= 6850 753
imp 29703 89
all 29704
imp 29705 89
= 4823 3098
imp 29706 29707
= 4823 4823
imp 28919 29709
imp 29710 89
imp 29708 29711
imp 29712 89
imp 24391 29622
imp 29713 29714
imp 29702 29715
= 6988 5410
imp 29717 89
all 29718
imp 29719 89
= 6988 2110
imp 29721 89
all 29722
imp 29723 89
= 5 3181
imp 29724 29725
= 5 4907
imp 28984 29727
imp 29728 89
imp 29726 29729
imp 29730 89
* 5410 2336
s 29732
= 7 29733
imp 29734 89
all 29735
imp 29736 89
* 1 29733
+ 29738 5
= 3059 29739
imp 29740 89
all 29741
imp 29742 89
imp 29743 89
imp 29737 29744
imp 29745 89
imp 29746 6380
imp 29731 29747
imp 29720 29748
all 29749
imp 29477 28895
all 29751
all 29752
spec 29753 3059 4713
spec 29750 3087 29754
spec 29716 1 29755
spec 107 3087 4713
mp 29698 29756 29757
= 6775 3098
imp 29759 89
all 29760
imp 29761 89
spec 196 3059 4713
imp 23515 13593
imp 29706 29764
= 6988 17
imp 29766 89
all 29767
imp 29768 89
imp 123 7439
imp 29769 29770
all 29771
spec 140 3087 4713
spec 29772 549 29773
spec 29765 3059 29774
mp 29687 29775 4713
mp 28915 29776 29471
mp 29762 29763 29777
intro 29778
dne 29779
intro 29780
mp 29689 4713 29781
refl 3087
law 29783
intro 29784
mp 29691 29782 29785
intro 29786
mp 29694 29758 29787
mp 24290 29788 4713
mp 29583 29683 29789
subst 920 17 1 29790 9978
+ 12431 5
= 29792 1
+ 5 542
+ 1 29794
= 1 28854
= 28854 1
+ 542 13
+ 549 15506
= 29799 1
+ 1 15092
+ 5 12431
= 29802 8
spec 12932 5 12933
refl 29801
law 29805
subst 29803 15092 29794 29804 29806
spec 12685 5 12686
subst 29800 29801 29795 29807 29808
= 28854 2446
= 25 42
spec 15 5 4713
spec 29811 1 29812
refl 12857
law 29814
subst 29810 8 13 29813 29815
subst 29797 29798 29795 29809 29816
subst 29796 12857 29795 29817 29815
+ 29794 1
+ 12655 5
= 29820 1
+ 5 12647
spec 15524 1 15525
spec 32 542 29823
+ 17 12904
= 29825 25
refl 12858
law 29827
subst 29826 2558 12647 12934 29828
+ 12655 1
+ 17 2446
= 29830 29831
spec 15539 542 15540
spec 29832 1 29833
subst 29821 12858 29822 29829 29834
subst 29821 29822 29795 29824 29835
= 29792 13
refl 15093
law 29838
subst 29837 15092 29794 29804 29839
subst 29793 29819 29795 29836 29840
subst 29793 29795 12857 29818 29841
subst 29568 1 17 29791 29842
subst 28855 15092 127 29566 29843
subst 28852 8 142 28853 29844
subst 28848 1541 394 28851 29845
intro 29846
mp 24291 29847 27609
intro 29848
mp 24290 29849 27617
intro 29850
mp 24294 29851 27625
intro 29852
mp 24275 29853 27633
intro 29854
mp 24297 29855 4713
mp 28847 4713 29856
intro 29857
gen 29858
mp 24299 4713 29859
intro 29860
dne 29861
mp 28845 4713 29862
intro 29863
gen 29864
mp 24302 24541 29865
intro 29866
dne 29867
intro 29868
mp 28745 4713 28633
intro 29870
dne 29871
mp 28365 29869 29872
intro 29873
mp 28744 4713 4713
intro 29875
intro 29876
mp 28745 4713 29877
intro 29878
dne 29879
mp 28744 29874 29880
intro 29881
mp 28746 4713 4713
intro 29883
intro 29884
mp 28748 4713 29885
intro 29886
dne 29887
mp 28746 29882 29888
intro 29889
mp 28729 4713 4713
intro 29891
intro 29892
mp 28748 4713 29893
intro 29894
dne 29895
mp 28729 29890 29896
intro 29897
mp 28749 29898 4713
mp 28448 4713 29899
intro 29900
gen 29901
mp 28751 4713 29902
intro 29903
dne 29904
mp 28447 4713 29905
intro 29906
gen 29907
mp 28754 28844 29908
intro 29909
dne 29910
mp 3166 4713 29911
intro 29912
imp 2812 3218
imp 21737 29914
all 29915
all 29916
imp 2612 5501
imp 21763 29918
all 29919
all 29920
= 820 24331
imp 29922 89
all 29923
imp 29924 89
+ 24336 394
= 17 29926
imp 29927 89
all 29928
imp 29929 89
imp 29930 89
imp 29925 29931
imp 29932 89
imp 29933 28803
imp 29934 89
imp 29935 89
imp 2023 29936
imp 29937 89
imp 29938 89
all 29939
imp 29940 89
imp 29941 89
all 29942
imp 29943 89
imp 24362 1196
imp 29944 29945
imp 29921 29946
= 184 5410
imp 29948 89
all 29949
imp 29950 89
imp 3218 6380
imp 29951 29952
all 29953
all 29954
= 592 11342
imp 29956 89
all 29957
imp 29958 89
+ 11347 142
= 17 29960
imp 29961 89
all 29962
imp 29963 89
imp 29964 89
imp 29959 29965
imp 29966 89
imp 29967 28874
imp 29968 89
imp 29969 89
imp 2023 29970
imp 29971 89
imp 29972 89
all 29973
imp 29974 89
imp 29975 89
all 29976
imp 29977 89
= 695 11342
imp 29979 89
all 29980
imp 29981 89
+ 11347 127
= 17 29983
imp 29984 89
all 29985
imp 29986 89
imp 29987 89
imp 29982 29988
imp 29989 89
imp 28871 5813
all 29991
imp 29992 89
imp 29990 29993
imp 29994 89
imp 29995 89
imp 2023 29996
imp 29997 89
imp 29998 89
all 29999
imp 30000 89
imp 30001 89
all 30002
imp 30003 89
imp 30004 119
imp 29978 30005
imp 29955 30006
all 30007
= 184 5530
imp 30009 89
all 30010
imp 30011 89
imp 5601 3197
imp 30012 30013
all 30014
all 30015
= 592 11401
imp 30017 89
all 30018
imp 30019 89
+ 11406 142
= 17 30021
imp 30022 89
all 30023
imp 30024 89
imp 30025 89
imp 30020 30026
imp 30027 89
imp 30028 28952
imp 30029 89
imp 30030 89
imp 2023 30031
imp 30032 89
imp 30033 89
all 30034
imp 30035 89
imp 30036 89
all 30037
imp 30038 89
imp 24710 24469
all 30040
imp 30041 89
imp 11446 30042
imp 30043 89
imp 30044 89
imp 2023 30045
imp 30046 89
imp 30047 89
all 30048
imp 30049 89
imp 30050 89
all 30051
imp 30052 89
imp 30053 119
imp 30039 30054
imp 30016 30055
all 30056
all 30057
imp 2965 6517
imp 11987 30059
all 30060
all 30061
imp 24760 2214
all 30063
imp 30064 89
imp 11508 30065
imp 30066 89
imp 30067 89
imp 2023 30068
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
imp 30073 89
all 30074
imp 30075 89
imp 30076 119
imp 29019 30077
imp 30062 30078
all 30079
all 30080
all 30081
imp 2965 24997
imp 12072 30083
all 30084
all 30085
imp 24844 10726
all 30087
imp 30088 89
imp 29081 30089
imp 30090 89
imp 30091 89
imp 2023 30092
imp 30093 89
imp 30094 89
all 30095
imp 30096 89
imp 30097 89
all 30098
imp 30099 89
= 695 29068
imp 30101 89
all 30102
imp 30103 89
+ 29073 127
= 17 30105
imp 30106 89
all 30107
imp 30108 89
imp 30109 89
imp 30104 30110
imp 30111 89
imp 24844 2214
all 30113
imp 30114 89
imp 30112 30115
imp 30116 89
imp 30117 89
imp 2023 30118
imp 30119 89
imp 30120 89
all 30121
imp 30122 89
imp 30123 89
all 30124
imp 30125 89
imp 30126 119
imp 30100 30127
imp 30086 30128
all 30129
all 30130
all 30131
all 30132
imp 12134 2966
all 30134
all 30135
imp 29160 2356
all 30137
imp 30138 89
imp 29156 30139
imp 30140 89
imp 30141 89
imp 2023 30142
imp 30143 89
imp 30144 89
all 30145
imp 30146 89
imp 30147 89
all 30148
imp 30149 89
= 695 29143
imp 30151 89
all 30152
imp 30153 89
+ 29148 127
= 17 30155
imp 30156 89
all 30157
imp 30158 89
imp 30159 89
imp 30154 30160
imp 30161 89
imp 29160 2214
all 30163
imp 30164 89
imp 30162 30165
imp 30166 89
imp 30167 89
imp 2023 30168
imp 30169 89
imp 30170 89
all 30171
imp 30172 89
imp 30173 89
all 30174
imp 30175 89
imp 30176 119
imp 30150 30177
imp 30136 30178
all 30179
all 30180
all 30181
all 30182
all 30183
spec 3038 9431 4713
spec 30184 753 30185
spec 30133 720 30186
spec 30082 549 30187
spec 30058 542 30188
spec 30008 5 30189
spec 29947 17 30190
= 5 5
imp 2871 30192
= 2618 17
imp 30194 89
all 30195
imp 30196 89
= 5 6
imp 30197 30198
imp 30199 89
imp 30193 30200
imp 30201 89
= 695 4907
imp 30203 89
all 30204
imp 30205 89
= 17 17
imp 4588 30207
= 17 183
imp 24546 30209
imp 30210 89
imp 30208 30211
imp 30212 89
imp 2345 3107
imp 30213 30214
imp 30206 30215
= 592 5410
imp 30217 89
all 30218
imp 30219 89
imp 24445 6380
imp 28114 30221
imp 30220 30222
all 30223
spec 29753 5 4713
spec 30224 5 30225
spec 30216 1 30226
mp 21737 30227 4713
intro 6639
mp 30193 4713 30229
imp 23515 2674
imp 4588 30231
spec 18956 549 18957
spec 30232 5 30233
subst 4662 549 3087 4713 27525
subst 2674 3087 549 30235 4713
mp 2871 30234 30236
mp 30197 30237 4713
mp 20866 20867 30238
intro 30239
dne 30240
intro 30241
mp 30199 30230 30242
intro 30243
mp 30202 30228 30244
mp 2812 30245 4713
intro 30246
intro 30247
gen 30248
gen 30249
mp 29917 30191 30250
mp 28729 30251 4713
mp 24328 30252 4713
subst 940 5 17 30253 6639
= 128 1746
= 820 28731
imp 30256 89
all 30257
imp 30258 89
+ 28736 394
= 2110 30260
imp 30261 89
all 30262
imp 30263 89
imp 30264 89
imp 30259 30265
imp 30266 89
= 184 28816
imp 30268 89
all 30269
imp 30270 89
+ 28821 17
= 2336 30272
imp 30273 89
all 30274
imp 30275 89
imp 30276 89
imp 30271 30277
imp 30278 89
imp 28829 119
imp 30279 30280
= 184 29570
imp 30282 89
all 30283
imp 30284 89
+ 29575 17
= 3059 30286
imp 30287 89
all 30288
imp 30289 89
imp 30290 89
imp 30285 30291
imp 30292 89
imp 29583 119
imp 30293 30294
all 30295
spec 28572 9431 28593
spec 30296 1 30297
spec 30281 142 30298
mp 28744 30299 4713
subst 28612 394 9431 4713 4713
mp 30267 30300 30301
subst 967 1 142 30302 10100
spec 15083 17 15084
refl 148
law 30305
subst 28449 148 1520 30304 30306
subst 30255 142 1 30303 30307
subst 28451 17 5 30254 30308
subst 28449 8 127 28450 30309
intro 30310
mp 28365 30311 29872
intro 30312
mp 28744 30313 29880
intro 30314
mp 28746 30315 29888
intro 30316
mp 28729 30317 29896
intro 30318
mp 28749 30319 4713
mp 28448 4713 30320
intro 30321
gen 30322
mp 28751 4713 30323
intro 30324
dne 30325
mp 28447 4713 30326
intro 30327
gen 30328
mp 28754 28844 30329
intro 30330
dne 30331
mp 3166 4713 30332
intro 30333
mp 28703 29913 30334
intro 30335
dne 30336
intro 30337
intro 30338
intro 30339
intro 30340
intro 30341
gen 30342
gen 30343
gen 30344
gen 30345
gen 30346
gen 30347
gen 30348
gen 30349
intro 30350
gen 30351
mp 28282 28701 30352
mp 3180 28225 30353
intro 30354
imp 9455 2966
all 30356
all 30357
= 592 21484
imp 30359 89
all 30360
imp 30361 89
+ 21489 142
= 17 30363
imp 30364 89
all 30365
imp 30366 89
imp 30367 89
imp 30362 30368
imp 30369 89
imp 27659 2356
all 30371
imp 30372 89
imp 30370 30373
imp 30374 89
imp 30375 89
imp 2023 30376
imp 30377 89
imp 30378 89
all 30379
imp 30380 89
imp 30381 89
all 30382
imp 30383 89
= 695 21484
imp 30385 89
all 30386
imp 30387 89
+ 21489 127
= 17 30389
imp 30390 89
all 30391
imp 30392 89
imp 30393 89
imp 30388 30394
imp 30395 89
imp 27659 2214
all 30397
imp 30398 89
imp 30396 30399
imp 30400 89
imp 30401 89
imp 2023 30402
imp 30403 89
imp 30404 89
all 30405
imp 30406 89
imp 30407 89
all 30408
imp 30409 89
imp 30410 119
imp 30384 30411
imp 30358 30412
all 30413
all 30414
all 30415
all 30416
all 30417
all 30418
imp 3038 30419
all 30420
imp 3569 2966
all 30422
all 30423
imp 2027 2214
all 30425
imp 30426 89
imp 2251 30427
imp 30428 89
imp 30429 89
imp 2023 30430
imp 30431 89
imp 30432 89
all 30433
imp 30434 89
imp 30435 89
all 30436
imp 30437 89
imp 30438 119
imp 9634 30439
imp 30424 30440
all 30441
all 30442
all 30443
all 30444
all 30445
all 30446
ind 3038
imp 2027 2130
all 30449
imp 30450 89
imp 2251 30451
imp 30452 89
imp 30453 89
imp 2023 30454
imp 30455 89
imp 30456 89
all 30457
imp 30458 89
imp 30459 89
all 30460
imp 30461 89
imp 30462 206
= 2336 1961
imp 30464 89
all 30465
imp 30466 89
imp 30467 89
imp 1959 30468
imp 30469 89
imp 30470 2061
imp 30471 89
imp 30472 89
imp 499 30473
imp 30474 89
imp 30475 89
all 30476
imp 30477 89
imp 30478 89
all 30479
imp 30480 89
imp 2027 30481
all 30482
imp 30483 89
imp 2251 30484
imp 30485 89
imp 30486 89
imp 2023 30487
imp 30488 89
imp 30489 89
all 30490
imp 30491 89
imp 30492 89
all 30493
imp 30494 89
imp 30495 206
all 30496
spec 2279 127 4713
spec 30497 17 30498
spec 30463 1 30499
mp 30438 30500 4713
subst 967 1 0 30501 10100
subst 1196 0 1 30502 10034
intro 30503
intro 30504
intro 30505
gen 30506
gen 30507
gen 30508
gen 30509
gen 30510
gen 30511
mp 30447 30448 30512
* 2970 549
s 30514
= 7 30515
imp 30516 89
all 30517
imp 30518 89
* 1 30515
+ 30520 5
= 720 30521
imp 30522 89
all 30523
imp 30524 89
imp 30525 89
imp 30519 30526
imp 30527 89
imp 30528 28366
imp 30529 89
imp 30530 89
imp 3351 30531
imp 30532 89
imp 30533 89
all 30534
imp 30535 89
imp 30536 89
all 30537
= 695 10484
imp 30539 89
all 30540
imp 30541 89
+ 10489 127
= 17 30543
imp 30544 89
all 30545
imp 30546 89
imp 30547 89
imp 30542 30548
imp 30549 89
imp 10501 4456
all 30551
imp 30552 89
imp 30550 30553
imp 30554 89
imp 30555 89
imp 2023 30556
imp 30557 89
imp 30558 89
all 30559
imp 30560 89
imp 30561 89
all 30562
imp 30563 89
imp 4220 4508
all 30565
imp 30566 89
imp 10440 30567
imp 30568 89
imp 30569 89
imp 2023 30570
imp 30571 89
imp 30572 89
all 30573
imp 30574 89
imp 30575 89
all 30576
imp 30577 89
* 9431 720
s 30579
= 7 30580
imp 30581 89
all 30582
imp 30583 89
* 1 30580
+ 30585 5
= 753 30586
imp 30587 89
all 30588
imp 30589 89
imp 30590 89
imp 30584 30591
imp 30592 89
imp 30593 2387
imp 30594 89
imp 30595 89
imp 30578 30596
imp 30597 89
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
all 30602
imp 30603 89
imp 30564 30604
imp 2300 3118
all 30606
imp 30607 89
imp 2296 30608
imp 30609 89
imp 30610 89
imp 2023 30611
imp 30612 89
imp 30613 89
all 30614
imp 30615 89
imp 30616 89
all 30617
imp 30618 89
imp 799 5813
all 30620
imp 30621 89
imp 2329 30622
imp 30623 89
imp 30624 89
imp 2023 30625
imp 30626 89
imp 30627 89
all 30628
imp 30629 89
imp 30630 89
all 30631
imp 30632 89
s 3699
= 7 30634
imp 30635 89
all 30636
imp 30637 89
* 1 30634
+ 30639 5
= 2110 30640
imp 30641 89
all 30642
imp 30643 89
imp 30644 89
imp 30638 30645
imp 30646 89
imp 30647 2387
imp 30648 89
imp 30649 89
imp 30633 30650
imp 30651 89
imp 30652 89
all 30653
imp 30654 89
imp 30655 89
all 30656
imp 30657 89
imp 30619 30658
all 30659
imp 5861 2061
imp 30661 89
imp 30662 89
imp 499 30663
imp 30664 89
imp 30665 89
all 30666
imp 30667 89
imp 30668 89
all 30669
imp 30670 89
imp 2300 30671
all 30672
imp 30673 89
imp 2296 30674
imp 30675 89
imp 30676 89
imp 2023 30677
imp 30678 89
imp 30679 89
all 30680
imp 30681 89
imp 30682 89
all 30683
imp 30684 89
imp 799 5927
all 30686
imp 30687 89
imp 2329 30688
imp 30689 89
imp 30690 89
imp 2023 30691
imp 30692 89
imp 30693 89
all 30694
imp 30695 89
imp 30696 89
all 30697
imp 30698 89
= 2336 2378
imp 30700 89
all 30701
imp 30702 89
imp 30703 89
imp 2376 30704
imp 30705 89
imp 30706 2387
imp 30707 89
imp 30708 89
imp 30699 30709
imp 30710 89
imp 30711 89
all 30712
imp 30713 89
imp 30714 89
all 30715
imp 30716 89
imp 30685 30717
all 30718
all 30719
spec 2402 394 4713
spec 30720 142 30721
spec 30660 542 30722
spec 30605 5 30723
mp 30384 30724 4713
imp 4842 3118
all 30726
imp 30727 89
imp 10553 30728
imp 30729 89
imp 30730 89
imp 2023 30731
imp 30732 89
imp 30733 89
all 30734
imp 30735 89
imp 30736 89
all 30737
imp 30738 89
imp 22252 24292
imp 30740 89
imp 30741 89
imp 30739 30742
imp 30743 89
imp 30744 89
all 30745
imp 30746 89
imp 30747 89
all 30748
= 820 3073
imp 30750 89
all 30751
imp 30752 89
+ 3078 394
= 17 30754
imp 30755 89
all 30756
imp 30757 89
imp 30758 89
imp 30753 30759
imp 30760 89
imp 30761 24119
imp 30762 89
imp 30763 89
imp 2023 30764
imp 30765 89
imp 30766 89
all 30767
imp 30768 89
imp 30769 89
all 30770
imp 30771 89
= 695 10856
imp 30773 89
all 30774
imp 30775 89
+ 10861 127
= 17 30777
imp 30778 89
all 30779
imp 30780 89
imp 30781 89
imp 30776 30782
imp 30783 89
imp 10873 4456
all 30785
imp 30786 89
imp 30784 30787
imp 30788 89
imp 30789 89
imp 2023 30790
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
imp 30795 89
all 30796
imp 30797 89
imp 4926 4508
all 30799
imp 30800 89
imp 5322 30801
imp 30802 89
imp 30803 89
imp 2023 30804
imp 30805 89
imp 30806 89
all 30807
imp 30808 89
imp 30809 89
all 30810
imp 30811 89
* 3087 720
s 30813
= 7 30814
imp 30815 89
all 30816
imp 30817 89
* 1 30814
+ 30819 5
= 753 30820
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
imp 30818 30825
imp 30826 89
imp 30827 2387
imp 30828 89
imp 30829 89
imp 30812 30830
imp 30831 89
imp 30832 89
all 30833
imp 30834 89
imp 30835 89
all 30836
imp 30837 89
imp 30798 30838
spec 30660 720 30722
spec 30839 17 30840
mp 30772 30841 4713
= 2145 1
= 12750 18
= 1878 4825
imp 30845 89
all 30846
imp 30847 89
+ 4830 542
= 17 30849
imp 30850 89
all 30851
imp 30852 89
imp 30853 89
imp 30848 30854
imp 30855 89
imp 4842 5813
all 30857
imp 30858 89
imp 30856 30859
imp 30860 89
imp 30861 89
imp 2023 30862
imp 30863 89
imp 30864 89
all 30865
imp 30866 89
imp 30867 89
all 30868
imp 30869 89
= 184 3098
imp 30871 89
all 30872
imp 30873 89
imp 30874 29914
all 30875
all 30876
imp 5350 29918
all 30878
all 30879
= 874 4909
imp 30881 89
all 30882
imp 30883 89
+ 4914 549
= 17 30885
imp 30886 89
all 30887
imp 30888 89
imp 30889 89
imp 30884 30890
imp 30891 89
imp 4926 7385
all 30893
imp 30894 89
imp 30892 30895
imp 30896 89
imp 30897 89
imp 2023 30898
imp 30899 89
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
all 30904
imp 30905 89
imp 4922 30801
imp 30907 89
imp 30908 89
imp 2023 30909
imp 30910 89
imp 30911 89
all 30912
imp 30913 89
imp 30914 89
all 30915
imp 30916 89
imp 30917 9718
imp 30906 30918
imp 30880 30919
imp 5358 29952
all 30921
all 30922
imp 5429 7725
all 30924
imp 30925 89
imp 10959 30926
imp 30927 89
imp 30928 89
imp 2023 30929
imp 30930 89
imp 30931 89
all 30932
imp 30933 89
imp 30934 89
all 30935
imp 30936 89
imp 5455 24264
imp 30938 89
imp 30939 89
imp 2023 30940
imp 30941 89
imp 30942 89
all 30943
imp 30944 89
imp 30945 89
all 30946
imp 30947 89
imp 30948 119
imp 30937 30949
imp 30923 30950
all 30951
imp 5381 30013
all 30953
all 30954
imp 5549 7934
all 30956
imp 30957 89
imp 5545 30958
imp 30959 89
imp 30960 89
imp 2023 30961
imp 30962 89
imp 30963 89
all 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
imp 5549 24469
all 30970
imp 30971 89
imp 5575 30972
imp 30973 89
imp 30974 89
imp 2023 30975
imp 30976 89
imp 30977 89
all 30978
imp 30979 89
imp 30980 89
all 30981
imp 30982 89
imp 30983 119
imp 30969 30984
imp 30955 30985
all 30986
all 30987
imp 5486 30059
all 30989
all 30990
imp 5670 10634
all 30992
imp 30993 89
imp 5666 30994
imp 30995 89
imp 30996 89
imp 2023 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
all 31003
imp 31004 89
imp 5670 2214
all 31006
imp 31007 89
imp 5696 31008
imp 31009 89
imp 31010 89
imp 2023 31011
imp 31012 89
imp 31013 89
all 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
imp 31019 119
imp 31005 31020
imp 30991 31021
all 31022
all 31023
all 31024
imp 5613 30083
all 31026
all 31027
imp 5761 10726
all 31029
imp 31030 89
imp 5757 31031
imp 31032 89
imp 31033 89
imp 2023 31034
imp 31035 89
imp 31036 89
all 31037
imp 31038 89
imp 31039 89
all 31040
imp 31041 89
imp 5761 2214
all 31043
imp 31044 89
imp 5787 31045
imp 31046 89
imp 31047 89
imp 2023 31048
imp 31049 89
imp 31050 89
all 31051
imp 31052 89
imp 31053 89
all 31054
imp 31055 89
imp 31056 119
imp 31042 31057
imp 31028 31058
all 31059
all 31060
all 31061
all 31062
imp 5728 2966
all 31064
all 31065
imp 4358 2356
all 31067
imp 31068 89
imp 5883 31069
imp 31070 89
imp 31071 89
imp 2023 31072
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
imp 4358 2214
all 31081
imp 31082 89
imp 5909 31083
imp 31084 89
imp 31085 89
imp 2023 31086
imp 31087 89
imp 31088 89
all 31089
imp 31090 89
imp 31091 89
all 31092
imp 31093 89
imp 31094 119
imp 31080 31095
imp 31066 31096
all 31097
all 31098
all 31099
all 31100
all 31101
spec 31102 753 4713
spec 31063 720 31103
spec 31025 549 31104
spec 30988 542 31105
spec 30952 127 31106
spec 30920 5 31107
imp 30206 30214
spec 29954 5 4713
spec 31109 1 31110
imp 13597 2674
imp 25309 31112
spec 18956 3059 18957
spec 31113 3087 31114
mp 30874 31115 4713
mp 13585 31116 13614
mp 21737 31111 31117
mp 2812 31118 4713
intro 31119
intro 31120
gen 31121
gen 31122
mp 30877 31108 31123
mp 30870 31124 4713
mp 30739 31125 4713
subst 1447 127 5 31126 9876
= 25 18
* 3070 753
s 31129
= 7 31130
imp 31131 89
all 31132
imp 31133 89
* 1 31130
+ 31135 5
= 2110 31136
imp 31137 89
all 31138
imp 31139 89
imp 31140 89
imp 31134 31141
imp 31142 89
= 695 31130
imp 31144 89
all 31145
imp 31146 89
+ 31135 127
= 2110 31148
imp 31149 89
all 31150
imp 31151 89
imp 31152 89
imp 31147 31153
imp 31154 89
* 3087 2110
s 31156
= 592 31157
imp 31158 89
all 31159
imp 31160 89
* 1 31157
+ 31162 142
= 2336 31163
imp 31164 89
all 31165
imp 31166 89
imp 31167 89
imp 31161 31168
imp 31169 89
= 7 31157
imp 31171 89
all 31172
imp 31173 89
+ 31162 5
= 2336 31175
imp 31176 89
all 31177
imp 31178 89
imp 31179 89
imp 31174 31180
imp 31181 89
imp 31182 18692
imp 31170 31183
* 4823 2336
s 31185
= 184 31186
imp 31187 89
all 31188
imp 31189 89
* 1 31186
+ 31191 17
= 3059 31192
imp 31193 89
all 31194
imp 31195 89
imp 31196 89
imp 31190 31197
imp 31198 89
= 7 31186
imp 31200 89
all 31201
imp 31202 89
+ 31191 5
= 3059 31204
imp 31205 89
all 31206
imp 31207 89
imp 31208 89
imp 31203 31209
imp 31210 89
imp 31211 119
imp 31199 31212
all 31213
spec 28572 2110 28593
spec 31214 17 31215
spec 31184 1 31216
mp 31155 31217 4713
= 6714 3087
imp 31219 89
all 31220
imp 31221 89
imp 30827 31182
imp 31222 31223
spec 29916 2110 4713
spec 31224 1 31225
spec 107 9431 4713
mp 22237 31226 31227
mp 22252 31228 4713
mp 31143 31218 31229
subst 920 17 1 31230 9978
subst 31128 1 17 31231 21365
subst 30844 5 127 31127 31232
subst 30843 8 142 28853 31233
subst 1397 1541 394 28851 31234
intro 31235
mp 30740 4713 27606
intro 31237
dne 31238
mp 24291 31236 31239
intro 31240
mp 22252 4713 4713
intro 31242
intro 31243
mp 30740 4713 31244
intro 31245
dne 31246
mp 22252 31241 31247
intro 31248
mp 30741 4713 4713
intro 31250
intro 31251
mp 30743 4713 31252
intro 31253
dne 31254
mp 30741 31249 31255
intro 31256
mp 30739 4713 4713
intro 31258
intro 31259
mp 30743 4713 31260
intro 31261
dne 31262
mp 30739 31257 31263
intro 31264
mp 30744 31265 4713
mp 22629 4713 31266
intro 31267
gen 31268
mp 30746 4713 31269
intro 31270
dne 31271
mp 22628 4713 31272
intro 31273
gen 31274
mp 30749 30842 31275
intro 31276
dne 31277
intro 31278
mp 30529 4713 28633
intro 31280
dne 31281
mp 28365 31279 31282
intro 31283
mp 30528 4713 4713
intro 31285
intro 31286
mp 30529 4713 31287
intro 31288
dne 31289
mp 30528 31284 31290
intro 31291
mp 30530 4713 4713
intro 31293
intro 31294
mp 30532 4713 31295
intro 31296
dne 31297
mp 30530 31292 31298
intro 31299
mp 3351 4713 4713
intro 31301
intro 31302
mp 30532 4713 31303
intro 31304
dne 31305
mp 3351 31300 31306
intro 31307
mp 30533 31308 4713
mp 16239 4713 31309
intro 31310
gen 31311
mp 30535 4713 31312
intro 31313
dne 31314
mp 37 4713 31315
intro 31316
gen 31317
mp 30538 30725 31318
intro 31319
dne 31320
intro 31321
intro 31322
intro 31323
gen 31324
gen 31325
gen 31326
gen 31327
gen 31328
gen 31329
intro 31330
gen 31331
mp 30421 30513 31332
mp 3039 30355 31333
intro 31334
imp 2454 89
imp 2612 31336
imp 31337 89
imp 31338 89
imp 2919 31339
imp 31340 89
imp 31341 89
all 31342
imp 31343 89
imp 31344 89
all 31345
imp 31346 89
imp 355 31347
imp 2863 31348
all 31349
all 31350
imp 31351 89
all 31352
imp 31353 89
imp 31354 89
all 31355
imp 2414 89
imp 762 31357
imp 31358 89
imp 31359 89
imp 2773 31360
imp 31361 89
imp 31362 89
all 31363
imp 31364 89
imp 31365 89
all 31366
imp 31367 89
imp 31368 89
all 31369
imp 31370 89
imp 1148 31371
all 31372
imp 2812 2567
imp 31374 89
imp 31375 89
imp 2556 31376
imp 31377 89
imp 31378 89
all 31379
imp 31380 89
imp 31381 89
all 31382
imp 31383 89
imp 31384 89
all 31385
imp 31386 89
imp 409 31387
all 31388
imp 3218 2627
imp 31390 89
imp 31391 89
imp 2597 31392
imp 31393 89
imp 31394 89
all 31395
imp 31396 89
imp 31397 89
all 31398
imp 31399 89
imp 355 31400
imp 541 31401
all 31402
all 31403
imp 31404 89
all 31405
imp 31406 89
imp 31407 89
all 31408
imp 31409 89
imp 31389 31410
imp 2612 2567
imp 31412 89
imp 31413 89
imp 2919 31414
imp 31415 89
imp 31416 89
all 31417
imp 31418 89
imp 31419 89
all 31420
imp 31421 89
imp 31422 89
all 31423
imp 31424 89
imp 409 31425
all 31426
imp 5501 2627
imp 31428 89
imp 31429 89
imp 28114 31430
imp 31431 89
imp 31432 89
all 31433
imp 31434 89
imp 31435 89
all 31436
imp 31437 89
imp 355 31438
imp 541 31439
all 31440
all 31441
imp 31442 89
all 31443
imp 31444 89
imp 31445 89
all 31446
imp 31447 89
imp 31427 31448
all 31449
imp 3218 2567
imp 31451 89
imp 31452 89
imp 2556 31453
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 31458 89
all 31459
imp 31460 89
imp 31461 89
all 31462
imp 31463 89
imp 409 31464
all 31465
imp 6380 2627
imp 31467 89
imp 31468 89
imp 2597 31469
imp 31470 89
imp 31471 89
all 31472
imp 31473 89
imp 31474 89
all 31475
imp 31476 89
imp 355 31477
imp 541 31478
all 31479
all 31480
imp 31481 89
all 31482
imp 31483 89
imp 31484 89
all 31485
imp 31486 89
imp 31466 31487
all 31488
all 31489
imp 27012 2567
imp 31491 89
imp 31492 89
imp 2556 31493
imp 31494 89
imp 31495 89
all 31496
imp 31497 89
imp 31498 89
all 31499
imp 31500 89
imp 31501 89
all 31502
imp 31503 89
imp 409 31504
all 31505
imp 26622 2627
imp 31507 89
imp 31508 89
imp 2597 31509
imp 31510 89
imp 31511 89
all 31512
imp 31513 89
imp 31514 89
all 31515
imp 31516 89
imp 355 31517
imp 541 31518
all 31519
all 31520
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
all 31525
imp 31526 89
imp 31506 31527
all 31528
all 31529
all 31530
spec 2653 142 4713
spec 31531 127 31532
spec 31490 5 31533
spec 31450 1 31534
spec 31411 17 31535
imp 2739 89
all 31537
imp 541 967
= 2405 17
imp 31540 89
all 31541
imp 31542 89
imp 31543 818
imp 31544 89
imp 31539 31545
imp 31546 89
imp 31547 89
all 31548
imp 31549 89
spec 2503 17 4713
spec 31550 1 31551
imp 23918 16382
imp 27807 29508
imp 31554 89
imp 31553 31555
imp 31556 89
imp 31557 31376
imp 31558 89
imp 31559 89
all 31560
imp 31561 89
imp 31562 89
all 31563
imp 31564 89
imp 31565 89
all 31566
imp 31567 89
spec 22929 1 22942
imp 27834 31339
imp 31570 89
imp 31571 89
all 31572
imp 31573 89
imp 31574 89
all 31575
imp 31576 89
imp 31577 89
all 31578
imp 31579 89
imp 1189 119
imp 28680 209
imp 31582 89
imp 31581 31583
imp 31584 89
imp 31585 89
all 31586
imp 920 89
imp 1447 89
imp 1468 119
= 2558 5
imp 31591 89
all 31592
imp 31593 89
imp 31594 209
imp 31595 89
imp 31590 31596
imp 31597 89
imp 31598 89
all 31599
imp 31600 89
imp 31589 31601
spec 2664 127 4713
spec 31602 1 31603
imp 1179 1234
imp 2409 2506
imp 31606 89
imp 31605 31607
imp 31608 89
imp 1397 89
imp 28030 31610
imp 2863 967
= 2446 17
imp 31613 89
all 31614
imp 31615 89
imp 31616 818
imp 31617 89
imp 31612 31618
imp 31619 89
imp 1781 89
imp 31620 31621
all 31622
spec 2669 142 4713
spec 31623 17 31624
spec 31611 5 31625
mp 31609 31626 4713
* 593 549
s 31628
= 592 31629
imp 31630 89
all 31631
imp 31632 89
* 1 31629
+ 31634 142
= 720 31635
imp 31636 89
all 31637
imp 31638 89
imp 31639 89
imp 31633 31640
imp 31641 89
= 592 715
imp 31643 89
all 31644
imp 31645 89
+ 721 142
= 720 31647
imp 31648 89
all 31649
imp 31650 89
imp 31651 89
imp 31646 31652
imp 31653 89
= 820 1877
imp 31655 89
all 31656
imp 31657 89
= 1878 873
imp 31659 89
all 31660
imp 31661 89
* 1877 720
s 31663
= 7 31664
imp 31665 89
all 31666
imp 31667 89
* 1 31664
+ 31669 5
= 753 31670
imp 31671 89
all 31672
imp 31673 89
imp 31674 89
imp 31668 31675
imp 31676 89
= 17 394
imp 31677 31678
imp 2203 31679
imp 31662 31680
imp 20903 31681
= 592 3663
imp 31683 89
all 31684
imp 31685 89
imp 2812 1195
imp 30647 31687
imp 17221 31688
imp 31686 31689
all 31690
imp 9455 5360
imp 20031 31692
all 31693
all 31694
spec 31695 5 4713
spec 31691 142 31696
spec 31682 127 31697
imp 1905 2797
imp 2797 1905
imp 31700 89
imp 31699 31701
= 2405 542
imp 31703 89
all 31704
imp 31705 89
imp 2764 2687
imp 2769 29491
imp 31708 89
imp 31707 31709
imp 31710 89
imp 1487 20148
imp 20148 1487
imp 31713 89
imp 31712 31714
imp 31715 89
imp 31711 31716
imp 31594 31717
imp 824 188
imp 188 824
imp 31720 89
imp 31719 31721
imp 31722 89
imp 31557 31723
imp 28143 31724
all 31725
imp 2616 1234
imp 2622 2506
imp 31728 89
imp 31727 31729
imp 31730 89
imp 31731 2679
imp 18947 31732
all 31733
all 31734
spec 2684 142 4713
spec 31735 17 31736
spec 31726 5 31737
spec 31718 394 31738
mp 31706 31739 4713
mp 31609 31740 4713
mp 31699 4713 4713
intro 31742
intro 31743
mp 31702 31741 31744
intro 31745
dne 31746
mp 1905 31747 4713
mp 2797 31698 31748
= 1878 6
imp 31750 89
all 31751
imp 31752 89
imp 31594 31753
spec 190 142 4713
spec 31754 394 31755
mp 31706 31756 4713
mp 31658 31749 31757
subst 2203 1 127 4713 4713
mp 31654 31758 31759
mp 31642 31760 4713
mp 16382 31627 31761
intro 31762
mp 31588 31604 31763
imp 28083 31392
imp 31765 89
imp 31766 89
all 31767
imp 31768 89
imp 31769 89
all 31770
imp 31771 89
imp 31772 89
all 31773
imp 31774 89
spec 31773 1 4713
= 127 142
imp 23918 31777
= 127 591
imp 27807 31779
imp 31780 89
imp 31778 31781
imp 31782 89
imp 713 967
= 2558 17
imp 31785 89
all 31786
imp 31787 89
imp 31788 818
imp 31789 89
imp 31784 31790
imp 31791 89
imp 31792 89
imp 30647 31793
imp 31794 89
imp 31795 89
imp 31783 31796
imp 31797 89
imp 31798 89
all 31799
imp 31800 89
spec 31575 17 4713
imp 22887 31586
imp 31803 89
imp 31804 89
imp 31711 31805
imp 31806 89
spec 31799 5 4713
mp 31711 4713 4713
mp 22887 4713 4713
mp 31585 31810 4713
intro 31811
mp 31804 31809 31812
intro 31813
mp 31807 31808 31814
intro 31815
mp 31801 31802 31816
intro 31817
mp 31577 31776 31818
intro 31819
mp 31775 4713 31820
intro 31821
gen 31822
mp 31587 31764 31823
intro 31824
dne 31825
mp 31580 4713 31826
intro 31827
gen 31828
mp 22961 31569 31829
intro 31830
dne 31831
mp 31568 4713 31832
intro 31833
gen 31834
mp 31538 31552 31835
intro 31836
dne 31837
intro 31838
gen 31839
mp 31373 31536 31840
imp 3218 2626
imp 2597 31842
imp 2906 31843
imp 28093 31844
all 31845
all 31846
all 31847
all 31848
imp 31849 89
imp 31642 31850
imp 31851 89
imp 31852 89
imp 4596 31853
imp 31854 89
imp 31855 89
all 31856
imp 31857 89
imp 31858 89
all 31859
imp 31860 89
imp 355 853
imp 2952 31862
all 31863
all 31864
imp 4208 1907
imp 4294 31866
all 31867
all 31868
all 31869
imp 31870 89
imp 31865 31871
imp 31872 89
= 820 31664
imp 31874 89
all 31875
imp 31876 89
+ 31669 394
= 753 31878
imp 31879 89
all 31880
imp 31881 89
imp 31882 89
imp 31877 31883
imp 31884 89
imp 5501 28119
imp 28114 31886
imp 2906 31887
imp 21592 31888
all 31889
all 31890
all 31891
all 31892
imp 31893 89
imp 31885 31894
imp 31895 89
imp 31896 89
imp 31873 31897
imp 31898 89
imp 31899 89
all 31900
imp 31901 89
imp 31902 89
all 31903
imp 31904 89
imp 18726 1857
imp 2871 31906
all 31907
all 31908
= 542 673
imp 31910 89
all 31911
imp 31912 89
imp 31913 89
imp 671 31914
imp 31915 89
imp 31916 37
imp 22430 31917
imp 2952 31918
imp 4588 31919
all 31920
all 31921
all 31922
imp 31923 89
imp 31909 31924
imp 31925 89
= 549 2899
imp 31927 89
all 31928
imp 31929 89
imp 31930 89
imp 2898 31931
imp 31932 89
imp 31933 31843
imp 28093 31934
all 31935
all 31936
all 31937
all 31938
imp 31939 89
imp 31642 31940
imp 31941 89
imp 31942 89
imp 31926 31943
imp 31944 89
imp 31945 89
all 31946
imp 31947 89
spec 31903 5 4713
spec 31946 1 4713
= 7 873
imp 31951 89
all 31952
imp 31953 89
imp 762 31954
imp 3986 31955
all 31956
all 31957
imp 17221 2814
imp 3667 31959
all 31960
all 31961
all 31962
imp 31963 89
imp 31958 31964
imp 31965 89
= 128 394
imp 31967 89
all 31968
imp 31969 89
= 143 394
imp 31971 89
all 31972
imp 31973 89
imp 2597 3219
imp 2894 31975
imp 28093 31976
all 31977
all 31978
all 31979
all 31980
imp 2812 9498
imp 17221 31982
all 31983
all 31984
all 31695
imp 31986 89
imp 31985 31987
imp 31988 89
imp 777 1857
imp 2871 31990
all 31991
all 31992
imp 2952 26195
imp 4588 31994
all 31995
all 31996
all 31997
imp 31998 89
imp 31993 31999
imp 32000 89
imp 31989 32001
imp 31981 32002
imp 1875 32003
imp 31706 32004
imp 5501 2414
imp 2773 32006
imp 3058 32007
imp 21592 32008
all 32009
all 32010
all 32011
all 32012
= 7 2970
imp 32014 89
all 32015
imp 32016 89
imp 2612 32017
imp 9455 32018
all 32019
all 32020
imp 19716 5383
imp 9435 32022
all 32023
all 32024
all 32025
imp 32026 89
imp 32021 32027
imp 32028 89
imp 2965 853
imp 2952 32030
all 32031
all 32032
imp 4208 3232
imp 4294 32034
all 32035
all 32036
all 32037
imp 32038 89
imp 32033 32039
imp 32040 89
imp 32029 32041
imp 32013 32042
imp 871 32043
imp 16008 32044
all 32045
imp 6380 2414
imp 2773 32047
imp 2760 32048
imp 2546 32049
all 32050
all 32051
all 32052
all 32053
imp 3218 2300
imp 2785 32055
all 32056
all 32057
imp 2797 5503
imp 2793 32059
all 32060
all 32061
all 32062
imp 32063 89
imp 32058 32064
imp 32065 89
imp 32066 2836
imp 32054 32067
imp 294 32068
imp 405 32069
all 32070
all 32071
= 2110 2753
imp 32073 89
all 32074
imp 32075 89
imp 32076 89
imp 2751 32077
imp 32078 89
imp 3197 2414
imp 2773 32080
imp 32079 32081
imp 2546 32082
all 32083
all 32084
all 32085
all 32086
imp 5501 2300
imp 2785 32088
all 32089
all 32090
imp 2797 6382
imp 2793 32092
all 32093
all 32094
all 32095
imp 32096 89
imp 32091 32097
imp 32098 89
= 720 551
imp 32100 89
all 32101
imp 32102 89
imp 32103 89
imp 548 32104
imp 32105 89
imp 32106 1189
imp 541 32107
all 32108
all 32109
imp 19668 37
imp 4758 32111
imp 713 32112
imp 1905 32113
all 32114
all 32115
all 32116
imp 32117 89
imp 32110 32118
imp 32119 89
imp 32099 32120
imp 32087 32121
imp 294 32122
imp 405 32123
all 32124
all 32125
all 32126
imp 6517 2414
imp 2773 32128
imp 2760 32129
imp 2546 32130
all 32131
all 32132
all 32133
all 32134
imp 6380 2300
imp 2785 32136
all 32137
all 32138
imp 2797 6428
imp 2793 32140
all 32141
all 32142
all 32143
imp 32144 89
imp 32139 32145
imp 32146 89
imp 32147 2836
imp 32135 32148
imp 294 32149
imp 405 32150
all 32151
all 32152
all 32153
all 32154
= 5478 2605
imp 32156 89
all 32157
imp 32158 89
imp 32159 89
imp 2603 32160
imp 32161 89
imp 32162 2414
imp 2773 32163
imp 2760 32164
imp 2546 32165
all 32166
all 32167
all 32168
all 32169
imp 21820 2300
imp 2785 32171
all 32172
all 32173
= 5373 2112
imp 32175 89
all 32176
imp 32177 89
imp 32178 89
imp 2109 32179
imp 32180 89
= 5373 2805
imp 32182 89
all 32183
imp 32184 89
imp 32185 89
imp 2803 32186
imp 32187 89
imp 32188 37
imp 32181 32189
imp 2797 32190
imp 2793 32191
all 32192
all 32193
all 32194
imp 32195 89
imp 32174 32196
imp 32197 89
imp 32198 2836
imp 32170 32199
imp 294 32200
imp 405 32201
all 32202
all 32203
all 32204
all 32205
all 32206
spec 2846 542 4713
spec 32207 394 32208
spec 32155 5 32209
spec 32127 1 32210
spec 32072 142 32211
spec 32046 127 32212
spec 32005 17 32213
mp 31974 32214 4713
mp 31970 32215 4713
mp 2927 32216 4713
mp 31966 32217 4713
mp 2879 4713 32218
mp 2894 4713 4713
mp 2927 32220 4713
intro 32221
mp 2930 32219 32222
intro 32223
mp 2933 31950 32224
intro 32225
mp 31948 31949 32226
intro 32227
intro 32228
= 1878 2110
imp 32230 89
all 32231
imp 32232 89
imp 32233 27824
= 5270 542
imp 32235 89
all 32236
imp 32237 89
imp 32238 27830
imp 32239 89
imp 32234 32240
imp 32241 89
= 820 753
imp 32243 89
all 32244
imp 32245 89
imp 32246 1447
= 2589 394
imp 32248 89
all 32249
imp 32250 89
imp 32251 14842
imp 32252 89
imp 32247 32253
imp 32254 89
imp 32255 89
imp 5501 32256
imp 32257 89
imp 32258 89
imp 32242 32259
imp 32260 89
imp 32261 89
all 32262
imp 32263 89
imp 32264 89
all 32265
= 820 2110
imp 32267 89
all 32268
imp 32269 89
= 874 2336
imp 32271 89
all 32272
imp 32273 89
imp 32274 28073
= 21852 549
imp 32276 89
all 32277
imp 32278 89
imp 32279 28079
imp 32280 89
imp 32275 32281
imp 32282 89
imp 4294 940
imp 24566 2410
imp 32285 89
imp 32284 32286
imp 32287 89
imp 32288 89
imp 6380 32289
imp 32290 89
imp 32291 89
imp 32283 32292
imp 32293 89
imp 32294 89
all 32295
imp 32296 89
imp 32297 89
all 32298
imp 32299 89
imp 22957 32300
imp 32270 32301
imp 29485 1676
imp 29490 2552
imp 32304 89
imp 32303 32305
imp 32306 89
imp 10156 940
imp 28890 2410
imp 32309 89
imp 32308 32310
imp 32311 89
imp 32312 89
imp 3197 32313
imp 32314 89
imp 32315 89
imp 32307 32316
imp 32317 89
imp 32318 89
all 32319
imp 32320 89
imp 32321 89
all 32322
imp 32323 89
imp 729 32324
imp 3300 32325
all 32326
spec 32327 127 4713
spec 32302 17 32328
mp 2587 32329 4713
mp 2906 32330 4713
imp 32246 27802
imp 32251 27808
imp 32333 89
imp 32332 32334
imp 32335 89
imp 32233 1397
= 1 593
imp 32238 32338
imp 32339 89
imp 32337 32340
imp 32341 89
s 21150
= 695 32343
imp 32344 89
all 32345
imp 32346 89
* 1 32343
+ 32348 127
= 3098 32349
imp 32350 89
all 32351
imp 32352 89
imp 32353 89
imp 32347 32354
imp 32355 89
= 7 32343
imp 32357 89
all 32358
imp 32359 89
+ 32348 5
= 3098 32361
imp 32362 89
all 32363
imp 32364 89
imp 32365 89
imp 32360 32366
imp 32367 89
s 21608
= 184 32369
imp 32370 89
all 32371
imp 32372 89
* 1 32369
+ 32374 17
= 3181 32375
imp 32376 89
all 32377
imp 32378 89
imp 32379 89
imp 32373 32380
imp 32381 89
= 7 32369
imp 32383 89
all 32384
imp 32385 89
+ 32374 5
= 3181 32387
imp 32388 89
all 32389
imp 32390 89
imp 32391 89
imp 32386 32392
imp 32393 89
imp 32394 119
imp 32382 32395
s 21662
= 184 32397
imp 32398 89
all 32399
imp 32400 89
* 1 32397
+ 32402 17
= 3188 32403
imp 32404 89
all 32405
imp 32406 89
imp 32407 89
imp 32401 32408
imp 32409 89
= 7 32397
imp 32411 89
all 32412
imp 32413 89
+ 32402 5
= 3188 32415
imp 32416 89
all 32417
imp 32418 89
imp 32419 89
imp 32414 32420
imp 32421 89
imp 32422 119
imp 32410 32423
all 32424
imp 6502 119
imp 6548 32426
all 32427
all 32428
= 5478 492
imp 32430 89
all 32431
imp 32432 89
imp 32433 89
imp 490 32434
imp 32435 89
= 5478 647
imp 32437 89
all 32438
imp 32439 89
imp 32440 89
imp 646 32441
imp 32442 89
imp 32443 119
imp 32436 32444
all 32445
all 32446
all 32447
spec 660 3059 4713
spec 32448 2336 32449
spec 32429 127 32450
spec 32425 1 32451
spec 32396 17 32452
* 6 3098
s 32454
= 184 32455
imp 32456 89
all 32457
imp 32458 89
* 1 32455
+ 32460 17
= 3181 32461
imp 32462 89
all 32463
imp 32464 89
imp 32465 89
imp 32459 32466
imp 32467 89
= 127 394
imp 32233 32469
= 127 593
imp 32238 32471
imp 32472 89
imp 32470 32473
imp 32474 89
= 142 542
imp 32274 32476
= 142 1877
imp 32279 32478
imp 32479 89
imp 32477 32480
imp 32481 89
imp 32274 1781
imp 32279 12107
imp 32484 89
imp 32483 32485
imp 32486 89
imp 32487 9718
imp 32482 32488
= 3788 3059
imp 32490 89
all 32491
imp 32492 89
imp 32493 19870
= 6765 720
imp 32495 89
all 32496
imp 32497 89
= 5 873
imp 32498 32499
imp 32500 89
imp 32494 32501
imp 32502 89
imp 32493 4078
= 1 873
imp 32498 32505
imp 32506 89
imp 32504 32507
imp 32508 89
imp 32509 119
imp 32503 32510
all 32511
imp 26763 119
imp 25240 32513
all 32514
all 32515
spec 2520 753 4713
spec 32516 394 32517
spec 32512 127 32518
spec 32489 5 32519
mp 32475 32520 4713
mp 32242 32521 4713
subst 1447 127 5 32522 9876
subst 32468 5 127 32523 4713
mp 32368 32453 32524
mp 32356 32525 4713
subst 32342 1 17 32526 4713
intro 32527
mp 32255 4713 4713
intro 32529
intro 32530
mp 32257 4713 32531
intro 32532
dne 32533
mp 32255 32528 32534
intro 32535
mp 5501 4713 4713
intro 32537
intro 32538
mp 32257 4713 32539
intro 32540
dne 32541
mp 5501 32536 32542
intro 32543
mp 32258 4713 4713
intro 32545
intro 32546
mp 32260 4713 32547
intro 32548
dne 32549
mp 32258 32544 32550
intro 32551
mp 32242 4713 4713
intro 32553
intro 32554
mp 32260 4713 32555
intro 32556
dne 32557
mp 32242 32552 32558
intro 32559
mp 32261 32560 4713
mp 32336 4713 32561
intro 32562
gen 32563
mp 32263 4713 32564
intro 32565
dne 32566
mp 2919 4713 32567
intro 32568
gen 32569
mp 32266 32331 32570
intro 32571
dne 32572
intro 32573
intro 32574
intro 32575
intro 32576
gen 32577
gen 32578
gen 32579
gen 32580
mp 2927 32229 32581
mp 31905 4713 32582
intro 32583
gen 32584
mp 31353 4713 32585
intro 32586
dne 32587
mp 31861 4713 32588
intro 32589
gen 32590
mp 31356 31841 32591
intro 32592
dne 32593
intro 32594
mp 2856 4713 4713
intro 32596
intro 32597
mp 2858 4713 32598
intro 32599
dne 32600
mp 2856 32595 32601
intro 32602
mp 2851 4713 4713
intro 32604
intro 32605
mp 2858 4713 32606
intro 32607
dne 32608
mp 2851 32603 32609
intro 32610
mp 2859 32611 4713
intro 32612
intro 32613
intro 32614
intro 32615
gen 32616
gen 32617
gen 32618
gen 32619
gen 32620
mp 2948 31335 32621
intro 32622
all 31357
all 31793
imp 32625 89
spec 2503 127 4713
spec 32626 5 32627
spec 27737 1 27750
imp 2444 31954
imp 31954 2444
imp 32631 89
imp 32630 32632
= 2405 549
imp 32634 89
all 32635
imp 32636 89
imp 1487 188
imp 188 1487
imp 32639 89
imp 32638 32640
imp 32641 89
imp 2773 32642
imp 31594 32643
spec 31726 1 31737
spec 32644 542 32645
mp 32637 32646 4713
* 593 753
s 32648
= 592 32649
imp 32650 89
all 32651
imp 32652 89
* 1 32649
+ 32654 142
= 2110 32655
imp 32656 89
all 32657
imp 32658 89
imp 32659 89
imp 32653 32660
imp 32661 89
imp 4445 28030
imp 27812 32663
imp 32662 32664
imp 27801 32665
* 1877 2110
s 32667
= 820 32668
imp 32669 89
all 32670
imp 32671 89
* 1 32668
+ 32673 394
= 2336 32674
imp 32675 89
all 32676
imp 32677 89
imp 32678 89
imp 32672 32679
imp 32680 89
imp 5501 28051
imp 27834 32682
imp 32681 32683
imp 27819 32684
all 32685
= 874 2110
imp 32687 89
all 32688
imp 32689 89
* 873 2336
s 32691
= 695 32692
imp 32693 89
all 32694
imp 32695 89
* 1 32692
+ 32697 127
= 3059 32698
imp 32699 89
all 32700
imp 32701 89
imp 32702 89
imp 32696 32703
imp 32704 89
imp 6380 2626
imp 28083 32706
imp 32705 32707
imp 32690 32708
all 32709
all 32710
imp 3197 28119
imp 28114 32712
imp 32356 32713
imp 21592 32714
all 32715
all 32716
all 32717
spec 32718 127 4713
spec 32711 17 32719
spec 32686 5 32720
spec 32666 1 32721
mp 2546 32722 4713
mp 2760 32723 4713
mp 2773 32724 4713
mp 2612 32725 4713
mp 2414 32647 32726
mp 32631 4713 4713
intro 32728
intro 32729
mp 32633 32727 32730
intro 32731
dne 32732
imp 4445 9498
imp 3667 32734
imp 5501 32017
imp 9455 32736
all 32737
spec 32738 5 4713
spec 32735 1 32739
imp 2546 3986
imp 3986 2546
imp 32742 89
imp 32741 32743
= 2558 549
imp 32745 89
all 32746
imp 32747 89
imp 824 20148
imp 20148 824
imp 32750 89
imp 32749 32751
imp 32752 89
imp 27812 32753
imp 28143 32754
imp 1882 188
imp 188 1882
imp 32757 89
imp 32756 32758
imp 32759 89
imp 27834 32760
imp 18947 32761
all 32762
imp 24550 2679
imp 23515 32764
all 32765
all 32766
spec 2684 394 4713
spec 32767 127 32768
spec 32763 5 32769
spec 32755 542 32770
mp 32748 32771 4713
mp 2773 32772 4713
mp 32741 4713 4713
intro 32774
intro 32775
mp 32744 32773 32776
intro 32777
dne 32778
mp 2546 32779 4713
mp 3986 32740 32780
mp 2612 32781 4713
mp 31954 32733 32782
mp 2444 4713 32783
intro 32784
gen 32785
mp 24246 32629 32786
intro 32787
dne 32788
mp 713 4713 32789
intro 32790
gen 32791
mp 32624 32628 32792
intro 32793
dne 32794
intro 32795
intro 32796
gen 32797
gen 32798
mp 2826 4713 32799
imp 28030 89
all 32801
imp 31620 89
all 32803
imp 32804 89
spec 2503 142 4713
spec 32805 17 32806
imp 2546 920
imp 2551 23894
imp 32809 89
imp 32808 32810
imp 32811 89
imp 32812 89
all 32813
imp 2871 967
imp 30197 818
imp 32816 89
imp 32815 32817
imp 32818 89
imp 32819 89
all 32820
imp 32821 89
spec 2503 394 4713
spec 32822 17 32823
imp 3107 89
all 32825
imp 6380 89
all 32827
imp 32828 89
= 3188 348
imp 32830 89
all 32831
imp 32832 89
imp 32833 89
imp 337 32834
imp 32835 89
imp 32836 89
all 32837
imp 32838 89
all 32839
spec 365 2336 4713
spec 32840 2110 32841
spec 32829 5 32842
imp 4497 89
all 32844
imp 3197 89
all 32846
imp 32847 89
= 5373 348
imp 32849 89
all 32850
imp 32851 89
imp 32852 89
imp 337 32853
imp 32854 89
imp 32855 89
all 32856
imp 32857 89
all 32858
spec 365 3059 4713
spec 32859 2336 32860
spec 32848 5 32861
imp 27819 32469
= 2589 542
imp 32864 89
all 32865
imp 32866 89
imp 32867 32471
imp 32868 89
imp 32863 32869
imp 32870 89
= 127 542
imp 28060 32872
= 127 1877
imp 28078 32874
imp 32875 89
imp 32873 32876
imp 32877 89
= 3788 2110
imp 32879 89
all 32880
imp 32881 89
imp 32882 4078
= 5270 720
imp 32884 89
all 32885
imp 32886 89
imp 32887 32505
imp 32888 89
imp 32883 32889
imp 32890 89
imp 32690 1781
= 5270 549
imp 32893 89
all 32894
imp 32895 89
imp 32896 12107
imp 32897 89
imp 32892 32898
imp 32899 89
imp 32900 24637
imp 32891 32901
= 3906 2336
imp 32903 89
all 32904
imp 32905 89
imp 32906 4662
= 21852 753
imp 32908 89
all 32909
imp 32910 89
= 1 3663
imp 32911 32912
imp 32913 89
imp 32907 32914
imp 32915 89
imp 3300 967
= 21852 17
imp 32918 89
all 32919
imp 32920 89
imp 32921 818
imp 32922 89
imp 32917 32923
imp 32924 89
= 720 5
imp 32925 32926
imp 32916 32927
all 32928
imp 3312 967
= 6765 17
imp 32931 89
all 32932
imp 32933 89
imp 32934 818
imp 32935 89
imp 32930 32936
imp 32937 89
imp 32938 37
imp 24687 32939
all 32940
all 32941
spec 2744 720 4713
spec 32942 542 32943
spec 32929 394 32944
spec 32902 127 32945
mp 32878 32946 4713
= 184 10650
imp 32948 89
all 32949
imp 32950 89
+ 10655 17
= 3181 32952
imp 32953 89
all 32954
imp 32955 89
imp 32956 89
imp 32951 32957
imp 32958 89
= 592 9431
imp 32960 89
all 32961
imp 32962 89
= 820 3070
imp 32964 89
all 32965
imp 32966 89
= 7 24926
imp 32968 89
all 32969
imp 32970 89
+ 24931 5
= 3188 32972
imp 32973 89
all 32974
imp 32975 89
imp 32976 89
imp 32971 32977
imp 32978 89
imp 32979 22628
imp 29524 32980
imp 21744 32981
imp 32967 32982
= 1878 3087
imp 32984 89
all 32985
imp 32986 89
imp 6517 23729
imp 27918 32988
imp 20038 32989
imp 32987 32990
all 32991
= 695 4823
imp 32993 89
all 32994
imp 32995 89
imp 12495 37
imp 7714 32997
imp 21737 32998
imp 32996 32999
all 33000
all 33001
spec 33002 127 4713
spec 32992 17 33003
spec 32983 5 33004
imp 32690 32963
imp 32963 32690
imp 33007 89
imp 33006 33008
= 2589 2110
imp 33010 89
all 33011
imp 33012 89
= 5270 5
imp 33014 89
all 33015
imp 33016 89
= 142 549
imp 32882 33018
= 142 873
imp 32887 33020
imp 33021 89
imp 33019 33022
imp 33023 89
= 820 6
imp 33025 89
all 33026
imp 33027 89
imp 3792 33028
imp 33028 3792
imp 33030 89
imp 33029 33031
imp 33032 89
imp 33024 33033
imp 33017 33034
= 5 720
imp 32906 33036
= 5 3663
imp 32911 33038
imp 33039 89
imp 33037 33040
imp 33041 89
imp 3910 188
imp 188 3910
imp 33044 89
imp 33043 33045
imp 33046 89
imp 33042 33047
imp 21856 33048
all 33049
= 6765 5
imp 33051 89
all 33052
imp 33053 89
imp 25172 2679
imp 33054 33055
all 33056
all 33057
spec 2684 720 4713
spec 33058 542 33059
spec 33050 127 33060
spec 33035 753 33061
mp 33013 33062 4713
mp 32878 33063 4713
mp 33006 4713 4713
intro 33065
intro 33066
mp 33009 33064 33067
intro 33068
dne 33069
mp 32690 33070 4713
mp 32963 33005 33071
imp 32233 9435
imp 9435 32233
imp 33074 89
imp 33073 33075
imp 27819 31678
= 17 593
imp 32867 33078
imp 33079 89
imp 33077 33080
imp 33081 89
imp 32690 32872
imp 32896 32874
imp 33084 89
imp 33083 33085
imp 33086 89
imp 878 21928
imp 21928 878
imp 33089 89
imp 33088 33090
imp 33091 89
imp 33087 33092
imp 33017 33093
= 3788 2336
imp 33095 89
all 33096
imp 33097 89
imp 33098 19870
= 21852 720
imp 33100 89
all 33101
imp 33102 89
imp 33103 32499
imp 33104 89
imp 33099 33105
imp 33106 89
imp 3792 188
imp 188 3792
imp 33109 89
imp 33108 33110
imp 33111 89
imp 33107 33112
imp 21856 33113
all 33114
spec 33058 394 33059
spec 33115 17 33116
spec 33094 753 33117
mp 33013 33118 4713
mp 33082 33119 4713
mp 33073 4713 4713
intro 33121
intro 33122
mp 33076 33120 33123
intro 33124
dne 33125
mp 32233 33126 4713
mp 9435 33072 33127
mp 32959 33128 4713
imp 27801 1447
= 2618 394
imp 33131 89
all 33132
imp 33133 89
imp 33134 14842
imp 33135 89
imp 33130 33136
imp 33137 89
imp 27801 16382
imp 33134 29508
imp 33140 89
imp 33139 33141
imp 33142 89
imp 27819 1397
imp 32867 32338
imp 33145 89
imp 33144 33146
imp 33147 89
imp 33148 1196
imp 33082 33149
imp 32690 28073
imp 32896 28079
imp 33152 89
imp 33151 33153
imp 33154 89
imp 32900 119
imp 33155 33156
all 33157
imp 32312 119
imp 28894 33159
all 33160
all 33161
spec 2520 549 4713
spec 33162 142 33163
spec 33158 5 33164
spec 33150 1 33165
= 820 32692
imp 33167 89
all 33168
imp 33169 89
+ 32697 394
= 3059 33171
imp 33172 89
all 33173
imp 33174 89
imp 33175 89
imp 33170 33176
imp 33177 89
* 3663 3059
s 33179
= 1878 33180
imp 33181 89
all 33182
imp 33183 89
* 1 33180
+ 33185 542
= 3098 33186
imp 33187 89
all 33188
imp 33189 89
imp 33190 89
imp 33184 33191
imp 33192 89
imp 29524 33148
imp 33024 33194
imp 33193 33195
imp 33098 33196
= 3906 3059
imp 33198 89
all 33199
imp 33200 89
* 2970 3098
s 33202
= 874 33203
imp 33204 89
all 33205
imp 33206 89
* 1 33203
+ 33208 549
= 3181 33209
imp 33210 89
all 33211
imp 33212 89
imp 33213 89
imp 33207 33214
imp 33215 89
imp 6517 32900
imp 33042 33217
imp 33216 33218
imp 33201 33219
all 33220
= 11630 3098
imp 33222 89
all 33223
imp 33224 89
* 9431 3181
s 33226
= 695 33227
imp 33228 89
all 33229
imp 33230 89
* 1 33227
+ 33232 127
= 3188 33233
imp 33234 89
all 33235
imp 33236 89
imp 33237 89
imp 33231 33238
imp 33239 89
= 11630 3059
imp 33241 89
all 33242
imp 33243 89
= 5 753
imp 33244 33245
= 6765 2110
imp 33247 89
all 33248
imp 33249 89
= 5 2970
imp 33250 33251
imp 33252 89
imp 33246 33253
imp 33254 89
imp 12495 32312
imp 33255 33256
imp 33240 33257
imp 33225 33258
all 33259
all 33260
= 592 3181
imp 33262 89
all 33263
imp 33264 89
= 592 3098
imp 33266 89
all 33267
imp 33268 89
imp 33269 1676
= 6770 142
imp 33271 89
all 33272
imp 33273 89
imp 33274 2552
imp 33275 89
imp 33270 33276
imp 33277 89
imp 11282 24687
imp 33278 33279
imp 29134 33280
imp 33265 33281
all 33282
all 33283
all 33284
spec 33285 542 4713
spec 33261 142 33286
spec 33221 127 33287
spec 33197 5 33288
mp 32690 33289 4713
mp 33178 33290 4713
mp 32878 33291 4713
mp 32959 33292 4713
mp 33143 33166 33293
* 1877 2336
s 33295
= 820 33296
imp 33297 89
all 33298
imp 33299 89
* 1 33296
+ 33301 394
= 3059 33302
imp 33303 89
all 33304
imp 33305 89
imp 33306 89
imp 33300 33307
imp 33308 89
* 873 3059
s 33310
= 1878 33311
imp 33312 89
all 33313
imp 33314 89
* 1 33311
+ 33316 542
= 3098 33317
imp 33318 89
all 33319
imp 33320 89
imp 33321 89
imp 33315 33322
imp 33323 89
imp 32979 33148
imp 33087 33325
imp 33324 33326
imp 32274 33327
* 3663 3098
s 33329
= 874 33330
imp 33331 89
all 33332
imp 33333 89
* 1 33330
+ 33335 549
= 3181 33336
imp 33337 89
all 33338
imp 33339 89
imp 33340 89
imp 33334 33341
imp 33342 89
imp 33107 33217
imp 33343 33344
imp 32493 33345
all 33346
= 3906 3098
imp 33348 89
all 33349
imp 33350 89
* 2970 3181
s 33352
= 695 33353
imp 33354 89
all 33355
imp 33356 89
* 1 33353
+ 33358 127
= 3188 33359
imp 33360 89
all 33361
imp 33362 89
imp 33363 89
imp 33357 33364
imp 33365 89
imp 33201 33036
= 6765 753
imp 33368 89
all 33369
imp 33370 89
imp 33371 33038
imp 33372 89
imp 33367 33373
imp 33374 89
imp 33375 33256
imp 33366 33376
imp 33351 33377
all 33378
all 33379
spec 33285 394 4713
spec 33380 142 33381
spec 33347 17 33382
spec 33328 1 33383
mp 32233 33384 4713
mp 33309 33385 4713
mp 33082 33386 4713
mp 4497 33387 4713
mp 33138 33294 33388
subst 940 5 1 33389 6639
subst 32979 1 5 33390 4713
mp 6411 33129 33391
subst 1447 127 17 33392 9876
subst 32900 17 127 33393 4713
mp 32871 32947 33394
mp 24636 4713 33395
intro 33396
gen 33397
mp 32845 32862 33398
intro 33399
dne 33400
mp 22629 4713 33401
intro 33402
gen 33403
mp 32826 32843 33404
intro 33405
dne 33406
mp 22628 4713 33407
intro 33408
gen 33409
mp 32814 32824 33410
intro 33411
dne 33412
mp 16239 4713 33413
intro 33414
gen 33415
mp 32802 32807 33416
intro 33417
dne 33418
intro 33419
intro 33420
intro 33421
intro 33422
gen 33423
gen 33424
gen 33425
mp 2833 32800 33426
intro 33427
intro 33428
mp 2819 4713 4713
intro 33430
intro 33431
mp 2821 4713 33432
intro 33433
dne 33434
mp 2819 33429 33435
intro 33436
mp 2789 4713 4713
intro 33438
intro 33439
mp 2821 4713 33440
intro 33441
dne 33442
mp 2789 33437 33443
intro 33444
mp 2822 33445 4713
intro 33446
intro 33447
intro 33448
intro 33449
gen 33450
gen 33451
gen 33452
gen 33453
gen 33454
gen 33455
gen 33456
mp 2847 32623 33457
intro 33458
= 183 6
inj 17 5
law 33461
imp 1148 2715
imp 920 2717
imp 1487 2719
imp 33465 89
imp 33464 33466
imp 33467 89
imp 33468 89
imp 33463 33469
imp 33470 89
imp 1148 18611
= 183 0
imp 920 33473
imp 1487 18602
imp 33475 89
imp 33474 33476
imp 33477 89
imp 33478 89
imp 33472 33479
imp 33480 89
= 313 6
imp 541 33482
= 313 0
imp 16382 33484
= 313 5
imp 21862 33486
imp 33487 89
imp 33485 33488
imp 33489 89
imp 33490 89
imp 33483 33491
imp 33492 89
imp 541 818
imp 16382 206
imp 21862 967
imp 33496 89
imp 33495 33497
imp 33498 89
imp 33499 89
imp 33494 33500
imp 33501 89
imp 33502 15557
imp 33493 33503
imp 1905 2506
imp 31678 939
= 1878 127
imp 33507 89
all 33508
imp 33509 89
imp 33510 1234
imp 33511 89
imp 33506 33512
imp 33513 89
imp 33514 89
imp 33505 33515
imp 33516 89
imp 1905 2410
imp 31678 206
imp 33510 940
imp 33520 89
imp 33519 33521
imp 33522 89
imp 33523 89
imp 33518 33524
imp 33525 89
imp 33526 119
imp 33517 33527
all 33528
imp 2444 2506
= 17 542
imp 33531 939
= 874 127
imp 33533 89
all 33534
imp 33535 89
imp 33536 1234
imp 33537 89
imp 33532 33538
imp 33539 89
imp 33540 89
imp 33530 33541
imp 33542 89
imp 2444 2410
imp 33531 206
imp 33536 940
imp 33546 89
imp 33545 33547
imp 33548 89
imp 33549 89
imp 33544 33550
imp 33551 89
imp 33552 119
imp 33543 33553
all 33554
all 33555
spec 2713 127 4713
spec 33556 1 33557
spec 33529 183 33558
spec 33504 6 33559
imp 16247 920
= 2405 142
imp 33562 89
all 33563
imp 33564 89
imp 33565 23894
imp 33566 89
imp 33561 33567
imp 33568 89
= 313 208
imp 1189 33570
imp 1447 33484
imp 824 15557
imp 33573 89
imp 33572 33574
imp 33575 89
imp 33576 89
imp 33571 33577
imp 33578 89
imp 33569 33579
imp 1468 2715
imp 1397 2717
imp 1882 2719
imp 33583 89
imp 33582 33584
imp 33585 89
imp 33586 89
imp 33581 33587
imp 33588 89
imp 31792 33589
all 33590
spec 2729 127 4713
spec 33591 17 33592
spec 33580 1 33593
mp 2515 33594 4713
mp 33481 33560 33595
imp 1189 18611
imp 1447 33473
imp 824 18602
imp 33599 89
imp 33598 33600
imp 33601 89
imp 33602 89
imp 33597 33603
imp 33604 89
imp 2414 33605
spec 33591 5 33592
spec 33606 1 33607
mp 2739 33608 4713
mp 33471 33596 33609
mp 33460 33462 33610
intro 33611
intro 33612
gen 33613
gen 33614
gen 33615
gen 33616
mp 2745 33459 33617
intro 33618
imp 770 89
= 695 183
imp 33621 89
all 33622
imp 33623 89
mp 2496 4713 4713
intro 33625
intro 33626
mp 2498 4713 33627
intro 33628
dne 33629
mp 132 33630 4713
subst 967 1 6 33631 10100
= 6 17
imp 33633 2717
= 6 6
imp 33624 33635
imp 33636 89
imp 33634 33637
imp 33638 89
= 19887 127
imp 33640 89
all 33641
imp 33642 89
= 6 3576
imp 33643 33644
= 592 313
imp 33646 89
all 33647
imp 33648 89
imp 2674 1487
imp 33649 33650
spec 21865 6 21866
spec 33651 17 33652
mp 33624 33653 4713
= 184 3578
imp 33655 89
all 33656
imp 33657 89
= 695 2045
imp 33659 89
all 33660
imp 33661 89
= 3850 5
imp 33663 89
all 33664
imp 33665 89
imp 33666 2674
imp 33662 33667
spec 18956 3576 18957
spec 33668 17 33669
spec 117 6 4713
mp 33658 33670 33671
mp 33643 33672 4713
mp 770 33654 33673
mp 22585 22586 33674
intro 33675
dne 33676
intro 33677
mp 33645 4713 33678
= 17 6
imp 1487 21920
spec 204 17 4713
spec 33681 6 33682
mp 33624 33683 4713
subst 2410 6 17 4713 18613
mp 33680 33684 33685
intro 33686
dne 33687
intro 33688
mp 33634 4713 33689
intro 18613
mp 33636 33690 33691
intro 33692
mp 33639 33679 33693
intro 33694
subst 33481 6 1 33632 33695
intro 33696
imp 665 21928
spec 190 17 4713
spec 33698 5 33699
mp 132 33700 4713
mp 33624 33697 33701
intro 33702
imp 2674 89
imp 33704 294
spec 2493 5 4713
spec 33705 17 33706
mp 33620 33707 4713
mp 132 33703 33708
mp 2726 4713 33709
intro 33710
mp 2495 4713 4713
intro 33712
intro 33713
mp 2498 4713 33714
intro 33715
dne 33716
mp 770 33717 4713
subst 967 1 5 33718 10100
imp 1234 2717
= 695 17
imp 33721 89
all 33722
imp 33723 89
= 6 5
imp 33724 33725
imp 33726 89
imp 33720 33727
imp 33728 89
imp 770 33635
mp 33730 4713 33691
imp 2674 1197
spec 204 5 4713
spec 33732 17 33733
mp 770 33734 4713
mp 1234 33735 4713
intro 33736
dne 33737
intro 33738
mp 33720 4713 33739
imp 665 2674
imp 1799 33741
spec 18956 17 18957
spec 33742 5 33743
mp 770 33744 4713
= 128 313
imp 33746 89
all 33747
imp 33748 89
= 143 591
imp 33750 89
all 33751
imp 33752 89
imp 1487 665
imp 33753 33754
imp 123 28680
imp 31543 33756
all 33757
spec 140 17 4713
spec 33758 183 33759
spec 33755 5 33760
spec 117 17 4713
mp 33749 33761 33762
mp 33724 33763 4713
mp 132 33745 33764
mp 20866 20867 33765
intro 33766
dne 33767
intro 33768
mp 33726 33740 33769
intro 33770
mp 33729 33731 33771
intro 33772
subst 33481 5 1 33719 33773
mp 2726 4713 33774
intro 33775
mp 33620 33711 33776
intro 33777
dne 33778
intro 33779
gen 33780
gen 33781
gen 33782
mp 2730 33619 33783
intro 33784
imp 1799 89
imp 2687 89
mp 2692 4713 4713
subst 967 1 17 33788 10100
subst 1196 17 1 33789 33788
intro 33790
imp 16268 824
imp 28680 33792
spec 225 127 4713
spec 33793 17 33794
imp 3821 393
spec 2493 17 4713
spec 33796 127 33797
mp 33786 33798 4713
mp 147 33795 33799
subst 1447 127 17 4713 9876
mp 2687 4713 33801
intro 33802
mp 16242 33800 33803
mp 2692 33791 33804
mp 119 4713 33805
intro 33806
mp 2687 4713 4713
subst 967 1 0 33808 10100
subst 1196 0 1 33809 33808
mp 119 4713 33810
intro 33811
mp 33787 33807 33812
intro 33813
dne 33814
mp 119 4713 33815
intro 33816
subst 967 1 183 16416 10100
subst 1196 183 1 33818 16416
mp 119 4713 33819
intro 33820
mp 33786 33817 33821
intro 33822
dne 33823
intro 33824
mp 2702 4713 4713
intro 33826
intro 33827
mp 2704 4713 33828
intro 33829
dne 33830
mp 2702 33825 33831
intro 33832
mp 2701 4713 4713
intro 33834
intro 33835
mp 2704 4713 33836
intro 33837
dne 33838
mp 2701 33833 33839
intro 33840
mp 2705 4713 4713
intro 33842
intro 33843
mp 2707 4713 33844
intro 33845
dne 33846
mp 2705 33841 33847
intro 33848
mp 2700 4713 4713
intro 33850
intro 33851
mp 2707 4713 33852
intro 33853
dne 33854
mp 2700 33849 33855
intro 33856
mp 2708 33857 4713
intro 33858
mp 2693 4713 4713
intro 33860
intro 33861
mp 2695 4713 33862
intro 33863
dne 33864
mp 2693 33859 33865
intro 33866
mp 2688 4713 4713
intro 33868
intro 33869
mp 2695 4713 33870
intro 33871
dne 33872
mp 2688 33867 33873
intro 33874
mp 2696 4713 4713
intro 33876
intro 33877
mp 2698 4713 33878
intro 33879
dne 33880
mp 2696 33875 33881
intro 33882
mp 2686 4713 4713
intro 33884
intro 33885
mp 2698 4713 33886
intro 33887
dne 33888
mp 2686 33883 33889
intro 33890
mp 2699 33891 4713
intro 33892
intro 33893
gen 33894
gen 33895
gen 33896
gen 33897
mp 2714 33785 33898
intro 33899
= 7 183
imp 33901 89
all 33902
imp 33903 89
mp 2507 4713 4713
intro 33905
intro 33906
mp 2509 4713 33907
intro 33908
dne 33909
mp 147 33910 4713
subst 940 5 183 33911 6639
spec 21908 1 21909
mp 2674 33913 4713
subst 33904 183 5 33912 33914
intro 33915
mp 2675 4713 33916
imp 21907 1487
spec 282 183 4713
spec 33918 1 33919
subst 33904 5 183 33911 4713
mp 19921 33920 33921
intro 33922
mp 2676 33917 33923
intro 33924
intro 33925
mp 147 33926 33799
mp 2679 4713 33927
intro 33928
mp 2505 4713 4713
intro 33930
intro 33931
mp 2509 4713 33932
intro 33933
dne 33934
mp 1799 33935 4713
subst 940 5 17 33936 6639
spec 21865 1 21866
spec 18955 208 33938
mp 2674 33939 4713
spec 117 1 4713
mp 117 33940 33941
subst 33904 17 5 33937 33942
intro 33943
mp 2675 4713 33944
imp 28680 1487
imp 16247 33946
spec 21865 127 21866
spec 33947 1 33948
mp 1799 33949 4713
mp 665 33950 4713
intro 33951
mp 2676 33945 33952
intro 33953
mp 2679 4713 33954
intro 33955
mp 33786 33929 33956
intro 33957
dne 33958
intro 33959
intro 33960
gen 33961
gen 33962
gen 33963
gen 33964
mp 2685 33900 33965
intro 33966
mp 33624 33683 33701
subst 967 1 17 4713 10100
subst 18692 1 6 33631 33969
mp 33680 33968 33970
intro 33971
intro 33972
mp 132 33973 33708
mp 2666 4713 33974
intro 33975
subst 31588 5 1 33719 33735
mp 2666 4713 33977
intro 33978
mp 33620 33976 33979
intro 33980
dne 33981
intro 33982
gen 33983
gen 33984
gen 33985
mp 2670 33967 33986
intro 33987
imp 409 89
spec 367 1 4713
= 246 183
imp 33991 89
all 33992
imp 33993 89
= 246 313
imp 33995 89
all 33996
imp 33997 89
imp 2674 259
imp 33998 33999
imp 123 259
imp 255 34001
all 34002
spec 140 51 4713
spec 34003 6 34004
spec 34000 1 34005
imp 112 250
spec 190 0 4713
spec 34007 5 34008
mp 20871 34009 20877
mp 33994 34006 34010
mp 201 34011 4713
mp 259 33990 34012
imp 1148 1196
imp 665 18005
imp 34015 89
imp 34014 34016
imp 34017 89
imp 34018 89
all 34019
imp 34020 89
spec 34019 1 4713
= 208 208
imp 136 34023
= 208 1
imp 453 34025
spec 196 1 4713
imp 665 201
imp 1239 34028
imp 123 2674
imp 33724 34030
all 34031
spec 140 208 4713
spec 34032 17 34033
spec 34029 1 34034
mp 453 34035 4713
mp 136 34036 4713
mp 195 34027 34037
intro 34038
dne 34039
intro 34040
mp 34026 4713 34041
refl 208
law 34043
intro 34044
mp 34024 34042 34045
intro 34046
subst 2739 208 5 12516 34047
mp 2659 34022 34048
intro 34049
intro 34050
spec 21929 1 21930
subst 1487 5 208 4713 4713
mp 20148 34052 34053
mp 136 34051 34054
mp 34021 4713 34055
intro 34056
gen 34057
mp 211 34013 34058
intro 34059
dne 34060
intro 34061
spec 20142 1 20143
spec 2493 1 4713
spec 2492 5 34064
mp 33989 34065 4713
mp 123 34063 34066
subst 940 5 1 4713 6639
mp 967 4713 34068
intro 34069
mp 202 34067 34070
mp 201 34062 34071
mp 2662 4713 34072
intro 34073
= 1 1
imp 409 34075
= 1 208
imp 123 34077
imp 34078 89
imp 34076 34079
imp 34080 89
spec 2660 1 4713
intro 10100
mp 34076 4713 34083
imp 136 201
imp 770 34085
spec 34032 5 34033
spec 34086 1 34087
mp 409 34088 4713
mp 123 34089 4713
mp 195 34027 34090
intro 34091
dne 34092
intro 34093
mp 34078 34084 34094
intro 34095
mp 34081 34082 34096
intro 34097
mp 2662 4713 34098
intro 34099
mp 33989 34074 34100
intro 34101
dne 34102
intro 34103
gen 34104
gen 34105
mp 2665 33988 34106
intro 34107
imp 33904 2581
all 34109
imp 2785 2639
all 34111
all 34112
imp 34113 89
all 34114
imp 34115 89
imp 34116 89
all 34117
imp 34118 89
imp 34110 34119
imp 2649 34120
all 34121
imp 729 31357
imp 34123 89
imp 34124 89
imp 2773 34125
imp 34126 89
imp 34127 89
all 34128
imp 34129 89
imp 34130 89
all 34131
imp 34132 89
imp 34133 89
all 34134
imp 34135 89
imp 2027 34136
all 34137
imp 2812 31336
imp 34139 89
imp 34140 89
imp 2919 34141
imp 34142 89
imp 34143 89
all 34144
imp 34145 89
imp 34146 89
all 34147
imp 34148 89
imp 355 34149
imp 3569 34150
all 34151
all 34152
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
all 34157
imp 34158 89
imp 34138 34159
ind 2649
imp 20710 2578
imp 3569 34162
all 34163
all 34164
imp 34165 89
all 34166
imp 34167 89
spec 34157 0 4713
imp 20779 34133
imp 3569 34170
all 34171
all 34172
spec 34166 0 4713
mp 34173 34174 20885
intro 34175
mp 34168 34169 34176
intro 34177
intro 34178
mp 34160 34161 34179
imp 34149 89
all 34181
imp 34182 89
imp 317 34183
spec 34184 1 4713
= 25 183
imp 34186 89
all 34187
imp 34188 89
spec 34086 6 34087
mp 409 34190 4713
spec 117 5 4713
mp 34189 34191 34192
mp 33904 34185 34193
intro 34194
gen 34195
mp 2583 4713 34196
imp 28119 89
imp 3218 34198
imp 34199 89
imp 34200 89
imp 28114 34201
imp 34202 89
imp 34203 89
all 34204
imp 34205 89
imp 34206 89
all 34207
imp 34208 89
imp 355 34209
imp 2797 34210
all 34211
all 34212
imp 34213 89
all 34214
imp 34215 89
imp 34216 89
all 34217
imp 34218 89
imp 21592 1676
= 21852 142
imp 34221 89
all 34222
imp 34223 89
imp 34224 2552
imp 34225 89
imp 34220 34226
imp 34227 89
imp 5501 32289
imp 34229 89
imp 34230 89
imp 34228 34231
imp 34232 89
imp 34233 89
all 34234
imp 34235 89
imp 34236 89
all 34237
imp 34238 89
imp 355 34239
imp 3986 34240
all 34241
all 34242
imp 34243 89
all 34244
imp 34245 89
imp 34246 89
all 34247
imp 34248 89
imp 27834 34141
imp 34250 89
imp 34251 89
all 34252
imp 34253 89
imp 34254 89
all 34255
imp 34256 89
imp 34257 89
all 34258
= 695 313
imp 34260 89
all 34261
imp 34262 89
= 7 591
imp 34264 89
all 34265
imp 34266 89
imp 2638 89
all 34268
imp 34269 89
imp 34267 34270
spec 34271 17 4713
spec 107 183 4713
mp 34263 34272 34273
imp 6380 32313
imp 34275 89
imp 34276 89
imp 32307 34277
imp 34278 89
imp 34279 89
all 34280
imp 34281 89
imp 34282 89
all 34283
imp 34284 89
imp 355 34285
imp 17221 34286
all 34287
all 34288
imp 34289 89
all 34290
imp 34291 89
imp 34292 89
all 34293
imp 34294 89
imp 2871 19649
all 34296
all 34297
imp 34298 89
imp 17551 34299
imp 34300 89
imp 34301 89
all 34302
imp 34303 89
imp 34304 89
all 34305
imp 2952 730
all 34307
all 34308
imp 34309 89
imp 4482 34310
imp 34311 89
imp 34312 89
all 34313
imp 34314 89
imp 34315 89
all 34316
imp 34317 89
imp 762 355
imp 713 34319
all 34320
all 34321
imp 34322 89
imp 709 34323
imp 34324 89
imp 34325 89
all 34326
imp 34327 89
imp 34328 89
all 34329
imp 34330 89
all 34331
= 2110 722
imp 34333 89
all 34334
imp 34335 89
imp 34336 89
imp 719 34337
imp 34338 89
imp 34339 355
imp 713 34340
all 34341
all 34342
imp 34343 89
imp 709 34344
imp 34345 89
imp 34346 89
all 34347
imp 34348 89
imp 34349 89
all 34350
imp 34351 89
all 34352
all 34353
spec 745 17 4713
spec 34354 5 34355
spec 34332 127 34356
spec 34318 1 34357
imp 24687 89
imp 3197 34359
imp 34360 89
imp 34361 89
imp 33278 34362
imp 34363 89
imp 34364 89
all 34365
imp 34366 89
imp 34367 89
all 34368
imp 34369 89
imp 355 34370
imp 9455 34371
all 34372
all 34373
imp 34374 89
all 34375
imp 34376 89
imp 34377 89
all 34378
imp 34379 89
imp 33265 1676
= 6845 142
imp 34382 89
all 34383
imp 34384 89
imp 34385 2552
imp 34386 89
imp 34381 34387
imp 34388 89
imp 26763 89
imp 6517 34390
imp 34391 89
imp 34392 89
imp 34389 34393
imp 34394 89
imp 34395 89
all 34396
imp 34397 89
imp 34398 89
all 34399
imp 34400 89
imp 355 34401
imp 19716 34402
all 34403
all 34404
imp 34405 89
all 34406
imp 34407 89
imp 34408 89
all 34409
imp 34410 89
imp 18726 34370
imp 9455 34412
all 34413
all 34414
imp 34415 89
all 34416
imp 34417 89
spec 34409 5 4713
spec 34416 1 4713
imp 29512 34362
imp 34421 89
imp 34422 89
all 34423
imp 34424 89
imp 34425 89
all 34426
imp 34427 89
imp 1968 34428
imp 4588 34429
imp 762 34401
imp 4208 34431
all 34432
spec 34433 5 4713
spec 34430 1 34434
mp 2871 34435 4713
imp 762 2965
imp 4208 34437
all 34438
all 34439
imp 2812 558
imp 3300 34441
all 34442
all 34443
imp 654 1968
imp 4588 34445
imp 34444 34446
imp 2612 729
imp 3312 34448
all 34449
all 34450
imp 2965 762
imp 4208 34452
imp 34451 34453
all 34454
imp 3218 762
imp 541 34456
all 34457
all 34458
imp 558 2812
imp 770 34460
imp 34459 34461
all 34462
all 34463
imp 5501 20061
imp 541 34465
all 34466
all 34467
imp 6340 2612
imp 770 34469
imp 34468 34470
all 34471
all 34472
all 34473
spec 21813 127 21841
spec 34474 17 34475
spec 34464 549 34476
spec 34455 5 34477
spec 34447 1 34478
mp 34440 34479 4713
mp 2871 34480 4713
mp 355 34481 4713
mp 558 34436 34482
intro 34483
mp 2871 34484 20154
mp 34285 4713 34485
intro 34486
imp 29485 920
imp 29490 23894
imp 34489 89
imp 34488 34490
imp 34491 89
imp 34492 89
imp 3197 34493
imp 34494 89
imp 34495 89
imp 25240 34496
imp 34497 89
imp 34498 89
all 34499
imp 34500 89
imp 34501 89
all 34502
imp 34503 89
= 4240 3098
imp 34505 89
all 34506
imp 34507 89
= 5 2110
imp 34508 34509
= 6770 2336
imp 34511 89
all 34512
imp 34513 89
= 5 9431
imp 34514 34515
imp 34516 89
imp 34510 34517
imp 34518 89
imp 34519 34362
imp 34520 89
imp 34521 89
all 34522
imp 34523 89
imp 34524 89
all 34525
imp 34526 89
= 820 20266
imp 34528 89
all 34529
imp 34530 89
+ 20271 394
= 142 34532
imp 34533 89
all 34534
imp 34535 89
imp 34536 89
imp 34531 34537
imp 34538 89
= 1878 20293
imp 34540 89
all 34541
imp 34542 89
+ 20298 542
= 394 34544
imp 34545 89
all 34546
imp 34547 89
imp 34548 89
imp 34543 34549
imp 34550 89
imp 20318 16287
imp 34551 34552
spec 20350 142 20376
spec 34553 1 34554
mp 34539 34555 4713
mp 20279 34556 20438
subst 34527 142 1 34557 4713
subst 34504 549 5 20210 34558
mp 34285 4713 34559
intro 34560
mp 19871 34487 34561
intro 34562
dne 34563
intro 34564
intro 34565
gen 34566
gen 34567
mp 34289 34420 34568
intro 34569
mp 34418 34419 34570
intro 34571
intro 34572
mp 34298 4713 4713
intro 34574
intro 34575
mp 34300 4713 34576
intro 34577
dne 34578
mp 34298 34573 34579
intro 34580
mp 17551 4713 4713
intro 34582
intro 34583
mp 34300 4713 34584
intro 34585
dne 34586
mp 17551 34581 34587
intro 34588
mp 34301 34589 4713
mp 34411 4713 34590
intro 34591
gen 34592
mp 34303 4713 34593
intro 34594
dne 34595
mp 34380 4713 34596
intro 34597
gen 34598
mp 34306 34358 34599
intro 34600
dne 34601
mp 34295 4713 34602
intro 34603
gen 34604
mp 34259 34274 34605
intro 34606
dne 34607
mp 34249 4713 34608
intro 34609
gen 34610
mp 2644 4713 34611
intro 34612
dne 34613
mp 34219 4713 34614
intro 34615
gen 34616
mp 2647 34197 34617
intro 34618
dne 34619
intro 34620
intro 34621
gen 34622
mp 34122 34180 34623
gen 34624
gen 34625
gen 34626
gen 34627
mp 2654 34108 34628
intro 34629
* 6 549
s 34631
= 184 34632
imp 34633 89
all 34634
imp 34635 89
* 1 34632
+ 34637 17
= 720 34638
imp 34639 89
all 34640
imp 34641 89
imp 34642 89
imp 34636 34643
imp 34644 89
imp 34645 89
imp 2566 34646
imp 34647 89
imp 34648 89
all 34649
imp 34650 89
imp 34651 89
all 34652
imp 34653 89
imp 409 34654
all 34655
* 6 753
s 34657
= 184 34658
imp 34659 89
all 34660
imp 34661 89
* 1 34658
+ 34663 17
= 2110 34664
imp 34665 89
all 34666
imp 34667 89
imp 34668 89
imp 34662 34669
imp 34670 89
imp 34671 89
imp 2626 34672
imp 34673 89
imp 34674 89
all 34675
imp 34676 89
imp 355 34677
imp 541 34678
all 34679
all 34680
imp 34681 89
all 34682
imp 34683 89
imp 34684 89
all 34685
imp 34686 89
imp 34656 34687
imp 2414 2470
imp 34689 89
imp 34690 89
all 34691
imp 34692 89
imp 34693 89
all 34694
imp 34695 89
imp 409 34696
all 34697
= 184 28599
imp 34699 89
all 34700
imp 34701 89
+ 28604 17
= 2336 34703
imp 34704 89
all 34705
imp 34706 89
imp 34707 89
imp 34702 34708
imp 34709 89
imp 34710 89
imp 2454 34711
imp 34712 89
imp 34713 89
all 34714
imp 34715 89
imp 355 34716
imp 541 34717
all 34718
all 34719
imp 34720 89
all 34721
imp 34722 89
imp 34723 89
all 34724
imp 34725 89
imp 34698 34726
all 34727
= 2110 2422
imp 34729 89
all 34730
imp 34731 89
imp 34732 89
imp 2420 34733
imp 34734 89
imp 34735 89
imp 2414 34736
imp 34737 89
imp 34738 89
all 34739
imp 34740 89
imp 34741 89
all 34742
imp 34743 89
imp 409 34744
all 34745
= 3059 2462
imp 34747 89
all 34748
imp 34749 89
imp 34750 89
imp 2460 34751
imp 34752 89
imp 34753 89
imp 2454 34754
imp 34755 89
imp 34756 89
all 34757
imp 34758 89
imp 355 34759
imp 541 34760
all 34761
all 34762
imp 34763 89
all 34764
imp 34765 89
imp 34766 89
all 34767
imp 34768 89
imp 34746 34769
all 34770
all 34771
spec 2489 127 4713
spec 34772 17 34773
spec 34728 5 34774
spec 34688 1 34775
imp 28030 34646
imp 34777 89
imp 34778 89
all 34779
imp 34780 89
imp 34781 89
all 34782
imp 34783 89
imp 558 89
all 34785
spec 22962 1 22975
imp 28051 2470
imp 34788 89
imp 34789 89
all 34790
imp 34791 89
imp 34792 89
all 34793
imp 34794 89
spec 34793 1 4713
imp 31609 34785
imp 34797 89
spec 34779 5 4713
mp 31609 4713 4713
mp 558 34800 4713
intro 34801
mp 34798 34799 34802
intro 34803
mp 34781 34796 34804
intro 34805
mp 34795 4713 34806
intro 34807
gen 34808
mp 34786 34787 34809
intro 34810
dne 34811
mp 34784 4713 34812
intro 34813
gen 34814
mp 31538 31552 34815
intro 34816
dne 34817
intro 34818
gen 34819
mp 2440 34776 34820
imp 654 2812
imp 31731 34822
imp 2444 34823
all 34824
all 34825
all 34826
imp 34827 89
all 34828
imp 34829 89
imp 34830 89
all 34831
imp 34832 89
imp 654 2612
imp 24550 34834
imp 2616 34835
all 34836
all 34837
all 34838
imp 34839 89
all 34840
imp 34841 89
imp 34842 89
all 34843
imp 34844 89
imp 22430 2812
imp 31731 34846
imp 2444 34847
all 34848
all 34849
all 34850
imp 34851 89
all 34852
imp 34853 89
spec 34843 5 4713
spec 34852 1 4713
imp 2910 920
imp 2915 23894
imp 34858 89
imp 34857 34859
imp 34860 89
imp 34861 34672
imp 34862 89
imp 34863 89
all 34864
imp 32255 34711
imp 34866 89
imp 34867 89
all 34868
imp 34869 89
imp 2385 34870
imp 2546 34871
* 6 2336
s 34873
= 184 34874
imp 34875 89
all 34876
imp 34877 89
* 1 34874
+ 34879 17
= 3059 34880
imp 34881 89
all 34882
imp 34883 89
imp 34884 89
imp 34878 34885
imp 34886 89
imp 34887 89
imp 32288 34888
imp 34889 89
imp 34890 89
all 34891
imp 34892 89
imp 558 34893
imp 2871 34894
all 34895
spec 34896 17 4713
spec 34872 1 34897
mp 1905 34898 4713
mp 654 34899 4713
= 695 28599
imp 34901 89
all 34902
imp 34903 89
+ 28604 127
= 2336 34905
imp 34906 89
all 34907
imp 34908 89
imp 34909 89
imp 34904 34910
imp 34911 89
imp 2910 2687
imp 2915 29491
imp 34914 89
imp 34913 34915
imp 34916 89
imp 32246 16382
imp 32251 29508
imp 34919 89
imp 34918 34920
imp 34921 89
imp 32255 119
imp 34922 34923
imp 32342 119
imp 32242 34925
all 34926
spec 33162 127 33163
spec 34927 1 34928
spec 34924 17 34929
mp 34861 34930 4713
mp 34917 34931 4713
subst 34912 1 17 34932 4713
intro 34933
mp 34671 4713 4713
intro 34935
intro 34936
mp 34862 4713 34937
intro 34938
dne 34939
mp 34671 34934 34940
intro 34941
mp 34861 4713 4713
intro 34943
intro 34944
mp 34862 4713 34945
intro 34946
dne 34947
mp 34861 34942 34948
intro 34949
mp 34863 34950 4713
mp 3401 4713 34951
intro 34952
gen 34953
mp 34865 34900 34954
intro 34955
dne 34956
intro 34957
intro 34958
intro 34959
gen 34960
gen 34961
gen 34962
mp 2532 34856 34963
intro 34964
mp 34854 34855 34965
intro 34966
mp 34845 4713 34967
intro 34968
gen 34969
mp 2481 4713 34970
intro 34971
dne 34972
mp 34833 4713 34973
intro 34974
gen 34975
mp 2484 34821 34976
intro 34977
dne 34978
gen 34979
gen 34980
gen 34981
gen 34982
mp 2542 34630 34983
intro 34984
mp 2512 4713 4713
intro 34986
intro 34987
mp 2514 4713 34988
intro 34989
dne 34990
mp 147 34991 4713
subst 967 1 183 34992 10100
subst 1196 183 1 34993 33911
intro 34994
mp 147 34995 33799
mp 119 4713 34996
intro 34997
mp 2511 4713 4713
intro 34999
intro 35000
mp 2514 4713 35001
intro 35002
dne 35003
mp 1799 35004 4713
subst 967 1 17 35005 10100
subst 1196 17 1 35006 33936
mp 119 4713 35007
intro 35008
mp 33786 34998 35009
intro 35010
dne 35011
intro 35012
intro 35013
gen 35014
gen 35015
gen 35016
gen 35017
mp 2521 34985 35018
intro 35019
imp 409 34025
imp 123 34023
imp 35022 89
imp 35021 35023
imp 35024 89
spec 2500 208 4713
mp 35021 4713 34094
mp 35022 35027 34045
intro 35028
mp 35025 35026 35029
intro 35030
intro 35031
mp 123 35032 34066
mp 2502 4713 35033
intro 35034
spec 2500 1 4713
mp 34081 35036 34096
intro 35037
mp 2502 4713 35038
intro 35039
mp 33989 35035 35040
intro 35041
dne 35042
gen 35043
gen 35044
mp 2504 35020 35045
intro 35046
imp 219 89
spec 588 5 15994
mp 35048 35049 4713
mp 201 4713 35050
intro 35051
dne 35052
intro 35053
gen 35054
gen 35055
mp 2494 35047 35056
intro 35057
imp 33904 2438
all 35059
imp 2785 2476
all 35061
all 35062
imp 35063 89
all 35064
imp 35065 89
imp 35066 89
all 35067
imp 35068 89
imp 35060 35069
imp 2486 35070
all 35071
= 184 22267
imp 35073 89
all 35074
imp 35075 89
+ 22272 17
= 542 35077
imp 35078 89
all 35079
imp 35080 89
imp 35081 89
imp 35076 35082
imp 35083 89
imp 35084 89
imp 2515 35085
imp 35086 89
imp 35087 89
all 35088
imp 35089 89
imp 35090 89
all 35091
imp 35092 89
imp 2027 35093
all 35094
imp 355 34651
imp 3569 35096
all 35097
all 35098
imp 35099 89
all 35100
imp 35101 89
imp 35102 89
all 35103
imp 35104 89
imp 35095 35105
ind 2486
imp 20710 2435
imp 3569 35108
all 35109
all 35110
imp 35111 89
all 35112
imp 35113 89
spec 35103 0 4713
imp 20779 35090
imp 3569 35116
all 35117
all 35118
spec 35112 0 4713
mp 35119 35120 20885
intro 35121
mp 35114 35115 35122
intro 35123
intro 35124
mp 35106 35107 35125
imp 317 34654
spec 35127 1 4713
mp 33904 35128 34193
intro 35129
gen 35130
mp 2440 4713 35131
imp 2797 34678
all 35133
all 35134
imp 35135 89
all 35136
imp 35137 89
imp 35138 89
all 35139
imp 35140 89
imp 28119 34711
imp 35142 89
imp 35143 89
all 35144
imp 35145 89
imp 355 35146
imp 3986 35147
all 35148
all 35149
imp 35150 89
all 35151
imp 35152 89
imp 35153 89
all 35154
imp 35155 89
imp 16256 1447
= 2558 394
imp 35158 89
all 35159
imp 35160 89
imp 35161 14842
imp 35162 89
imp 35157 35163
imp 35164 89
imp 35165 34646
imp 35166 89
imp 35167 89
all 35168
imp 35169 89
imp 35170 89
all 35171
imp 2475 89
all 35173
imp 35174 89
imp 34267 35175
spec 35176 17 4713
mp 34263 35177 34273
imp 355 34893
imp 17221 35179
all 35180
all 35181
imp 35182 89
all 35183
imp 35184 89
imp 35185 89
all 35186
imp 35187 89
* 6 3059
s 35189
= 184 35190
imp 35191 89
all 35192
imp 35193 89
* 1 35190
+ 35195 17
= 3098 35196
imp 35197 89
all 35198
imp 35199 89
imp 35200 89
imp 35194 35201
imp 35202 89
imp 35203 89
imp 32312 35204
imp 35205 89
imp 35206 89
all 35207
imp 35208 89
imp 355 35209
imp 9455 35210
all 35211
all 35212
imp 35213 89
all 35214
imp 35215 89
imp 35216 89
all 35217
imp 35218 89
imp 32468 89
imp 24687 35220
imp 35221 89
imp 35222 89
all 35223
imp 35224 89
imp 355 35225
imp 19716 35226
all 35227
all 35228
imp 35229 89
all 35230
imp 35231 89
imp 35232 89
all 35233
imp 35234 89
imp 18726 35209
imp 9455 35236
all 35237
all 35238
imp 35239 89
all 35240
imp 35241 89
spec 35233 5 4713
spec 35240 1 4713
imp 21592 920
imp 34224 23894
imp 35246 89
imp 35245 35247
imp 35248 89
imp 35249 35204
imp 35250 89
imp 35251 89
all 35252
imp 35253 89
imp 1968 35254
imp 4588 35255
imp 762 35225
imp 4208 35257
all 35258
spec 35259 5 4713
spec 35256 1 35260
mp 2871 35261 4713
mp 558 35262 34482
intro 35263
mp 2871 35264 20154
mp 34893 4713 35265
intro 35266
= 695 35190
imp 35268 89
all 35269
imp 35270 89
+ 35195 127
= 3098 35272
imp 35273 89
all 35274
imp 35275 89
imp 35276 89
imp 35271 35277
imp 35278 89
imp 35279 89
imp 32925 35280
imp 35281 89
imp 35282 89
all 35283
imp 35284 89
= 11630 2336
imp 35286 89
all 35287
imp 35288 89
imp 35289 12427
= 21852 2110
imp 35291 89
all 35292
imp 35293 89
= 1 2970
imp 35294 35295
imp 35296 89
imp 35290 35297
imp 35298 89
imp 35299 35204
imp 35300 89
imp 35301 89
all 35302
imp 35303 89
subst 35304 142 1 34557 4713
subst 35285 549 5 20210 35305
mp 34893 4713 35306
intro 35307
mp 19871 35267 35308
intro 35309
dne 35310
intro 35311
intro 35312
gen 35313
gen 35314
mp 35182 35244 35315
intro 35316
mp 35242 35243 35317
intro 35318
intro 35319
mp 34298 35320 34579
intro 35321
mp 17551 35322 34587
intro 35323
mp 34301 35324 4713
mp 35235 4713 35325
intro 35326
gen 35327
mp 34303 4713 35328
intro 35329
dne 35330
mp 35219 4713 35331
intro 35332
gen 35333
mp 34306 34358 35334
intro 35335
dne 35336
mp 35188 4713 35337
intro 35338
gen 35339
mp 35172 35178 35340
intro 35341
dne 35342
mp 35156 4713 35343
intro 35344
gen 35345
mp 2481 4713 35346
intro 35347
dne 35348
mp 35141 4713 35349
intro 35350
gen 35351
mp 2484 35132 35352
intro 35353
dne 35354
intro 35355
intro 35356
gen 35357
mp 35072 35126 35358
gen 35359
gen 35360
gen 35361
mp 2490 35058 35362
intro 35363
imp 22957 28366
imp 35365 89
imp 35366 89
imp 4470 35367
imp 35368 89
imp 35369 89
all 35370
imp 35371 89
imp 35372 89
all 35373
imp 35374 89
= 592 10139
imp 35376 89
all 35377
imp 35378 89
+ 10144 142
= 17 35380
imp 35381 89
all 35382
imp 35383 89
imp 35384 89
imp 35379 35385
imp 35386 89
imp 853 3118
all 35388
imp 35389 89
imp 35387 35390
imp 35391 89
imp 35392 89
imp 2023 35393
imp 35394 89
imp 35395 89
all 35396
imp 35397 89
imp 35398 89
all 35399
imp 35400 89
= 7 23168
imp 35402 89
all 35403
imp 35404 89
+ 23173 5
= 720 35406
imp 35407 89
all 35408
imp 35409 89
imp 35410 89
imp 35405 35411
imp 35412 89
imp 35413 24292
imp 35414 89
imp 35415 89
imp 35401 35416
imp 35417 89
imp 35418 89
all 35419
imp 35420 89
imp 35421 89
all 35422
imp 35423 89
= 184 19131
imp 35425 89
all 35426
imp 35427 89
+ 19136 17
= 142 35429
imp 35430 89
all 35431
imp 35432 89
imp 35433 89
imp 35428 35434
imp 35435 89
= 2044 19007
imp 35437 89
all 35438
imp 35439 89
+ 19012 18
= 142 35441
imp 35442 89
all 35443
imp 35444 89
imp 35445 89
imp 35440 35446
imp 35447 89
imp 35448 89
imp 35413 35449
imp 35450 89
imp 35451 89
imp 35436 35452
imp 35453 89
imp 35454 89
all 35455
imp 35456 89
imp 35457 89
all 35458
= 592 591
imp 35460 89
all 35461
imp 35462 89
spec 2301 127 4713
spec 107 313 4713
mp 35463 35464 35465
imp 2989 4508
all 35467
imp 35468 89
imp 2985 35469
imp 35470 89
imp 35471 89
imp 2023 35472
imp 35473 89
imp 35474 89
all 35475
imp 35476 89
imp 35477 89
all 35478
imp 35479 89
= 7 23183
imp 35481 89
all 35482
imp 35483 89
+ 23188 5
= 753 35485
imp 35486 89
all 35487
imp 35488 89
imp 35489 89
imp 35484 35490
imp 35491 89
= 394 8
imp 35493 89
imp 35492 35494
imp 35495 89
imp 35496 89
imp 35480 35497
imp 35498 89
imp 35499 89
all 35500
imp 35501 89
imp 35502 89
all 35503
imp 35504 89
= 592 10294
imp 35506 89
all 35507
imp 35508 89
+ 10299 142
= 17 35510
imp 35511 89
all 35512
imp 35513 89
imp 35514 89
imp 35509 35515
imp 35516 89
imp 3304 5813
all 35518
imp 35519 89
imp 35517 35520
imp 35521 89
imp 35522 89
imp 2023 35523
imp 35524 89
imp 35525 89
all 35526
imp 35527 89
imp 35528 89
all 35529
imp 35530 89
imp 23458 10471
imp 35532 89
imp 35533 89
imp 35531 35534
imp 35535 89
imp 35536 89
all 35537
imp 35538 89
imp 35539 89
all 35540
imp 35541 89
= 820 2972
imp 35543 89
all 35544
imp 35545 89
+ 2977 394
= 17 35547
imp 35548 89
all 35549
imp 35550 89
imp 35551 89
imp 35546 35552
imp 35553 89
imp 35554 35469
imp 35555 89
imp 35556 89
imp 2023 35557
imp 35558 89
imp 35559 89
all 35560
imp 35561 89
imp 35562 89
all 35563
imp 35564 89
= 394 25
imp 35566 89
imp 35492 35567
imp 35568 89
imp 35569 89
imp 35565 35570
imp 35571 89
imp 35572 89
all 35573
imp 35574 89
spec 35540 5 4713
spec 35573 1 4713
= 394 2016
imp 35578 89
all 35579
imp 35580 89
imp 35581 89
imp 2014 35582
imp 35583 89
= 394 4475
imp 35585 89
all 35586
imp 35587 89
imp 35588 89
imp 4474 35589
imp 35590 89
= 720 2053
imp 35592 89
all 35593
imp 35594 89
imp 35595 89
imp 2051 35596
imp 35597 89
imp 35598 89
imp 4445 35599
imp 35600 89
imp 35601 89
imp 20361 35602
imp 35603 89
imp 35604 89
all 35605
imp 35606 89
imp 35607 89
all 35608
imp 35609 89
imp 1857 35610
all 35611
imp 35612 89
imp 35591 35613
imp 35614 89
imp 35615 89
imp 35584 35616
imp 35617 89
imp 35618 89
all 35619
imp 35620 89
spec 35399 127 4713
= 2044 19897
imp 35623 89
all 35624
imp 35625 89
+ 19902 18
= 549 35627
imp 35628 89
all 35629
imp 35630 89
imp 35631 89
imp 35626 35632
imp 35633 89
imp 35634 89
imp 2345 35635
imp 35636 89
imp 35637 89
imp 3274 35638
imp 35639 89
imp 35640 89
all 35641
imp 35642 89
imp 35643 89
all 35644
imp 35645 89
imp 799 35646
all 35647
imp 35648 89
imp 35436 35649
imp 35650 89
imp 35651 89
imp 19827 35652
imp 35653 89
spec 35619 17 4713
mp 19827 4713 4713
mp 35436 4713 4713
* 2045 549
s 35658
= 2044 35659
imp 35660 89
all 35661
imp 35662 89
* 1 35659
+ 35664 18
= 720 35665
imp 35666 89
all 35667
imp 35668 89
imp 35669 89
imp 35663 35670
imp 35671 89
imp 35672 89
imp 4445 35673
imp 35674 89
imp 35675 89
imp 22086 35676
imp 35677 89
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
all 35682
imp 35683 89
imp 9498 35684
spec 35685 1 4713
imp 18947 201
imp 2871 35687
spec 34032 542 34033
spec 35688 1877 35689
mp 799 35690 4713
mp 18943 35691 18961
mp 31954 35686 35692
intro 35693
gen 35694
mp 35648 35657 35695
intro 35696
mp 35651 35656 35697
intro 35698
mp 35654 35655 35699
intro 35700
mp 35621 35622 35701
intro 35702
mp 35401 4713 35703
mp 35413 4713 4713
= 1878 19036
imp 35706 89
all 35707
imp 35708 89
+ 19041 542
= 394 35710
imp 35711 89
all 35712
imp 35713 89
imp 35714 89
imp 35709 35715
imp 35716 89
imp 19061 16287
imp 35717 35718
* 19721 394
s 35720
= 184 35721
imp 35722 89
all 35723
imp 35724 89
* 1 35721
+ 35726 17
= 542 35727
imp 35728 89
all 35729
imp 35730 89
imp 35731 89
imp 35725 35732
imp 35733 89
= 7 35721
imp 35735 89
all 35736
imp 35737 89
+ 35726 5
= 542 35739
imp 35740 89
all 35741
imp 35742 89
imp 35743 89
imp 35738 35744
imp 35745 89
imp 35746 119
imp 35734 35747
all 35748
spec 20354 593 20375
spec 35749 142 35750
spec 35719 8 35751
mp 19020 35752 4713
mp 35448 35753 4713
mp 24291 35705 35754
intro 35755
mp 35415 35704 35756
intro 35757
mp 35418 35577 35758
intro 35759
mp 35575 35576 35760
intro 35761
intro 35762
mp 35448 4713 4713
intro 35764
intro 35765
mp 35450 4713 35766
intro 35767
dne 35768
mp 35448 35763 35769
intro 35770
intro 35705
intro 35772
mp 35450 4713 35773
intro 35774
dne 35775
mp 35413 35771 35776
intro 35777
mp 35451 4713 4713
intro 35779
intro 35780
mp 35453 4713 35781
intro 35782
dne 35783
mp 35451 35778 35784
intro 35785
intro 35657
intro 35787
mp 35453 4713 35788
intro 35789
dne 35790
mp 35436 35786 35791
intro 35792
mp 35454 35793 4713
mp 35542 4713 35794
intro 35795
gen 35796
mp 35456 4713 35797
intro 35798
dne 35799
mp 35505 4713 35800
intro 35801
gen 35802
mp 35459 35466 35803
intro 35804
dne 35805
intro 35806
mp 2302 4713 4713
intro 35808
intro 35809
mp 2304 4713 35810
intro 35811
dne 35812
mp 2302 35807 35813
intro 35814
mp 2304 4713 19207
intro 35816
dne 35817
mp 2296 35815 35818
intro 35819
mp 2305 4713 4713
intro 35821
intro 35822
mp 2307 4713 35823
intro 35824
dne 35825
mp 2305 35820 35826
intro 35827
mp 2307 4713 19231
intro 35829
dne 35830
mp 2023 35828 35831
intro 35832
mp 2308 35833 4713
mp 35424 4713 35834
intro 35835
gen 35836
mp 2310 4713 35837
intro 35838
dne 35839
mp 35375 4713 35840
intro 35841
gen 35842
mp 2313 4713 35843
intro 35844
dne 35845
intro 35846
gen 35847
gen 35848
gen 35849
gen 35850
mp 2403 35364 35851
intro 35852
mp 2264 4713 4713
intro 35854
intro 35855
mp 2266 4713 35856
intro 35857
dne 35858
mp 2264 22443 35859
intro 35860
mp 2266 4713 22446
intro 35862
dne 35863
mp 2251 35861 35864
intro 35865
mp 2267 4713 4713
intro 35867
intro 35868
mp 2269 4713 35869
intro 35870
dne 35871
mp 2267 35866 35872
intro 35873
mp 2269 4713 19231
intro 35875
dne 35876
mp 2023 35874 35877
intro 35878
mp 2270 35879 4713
mp 919 4713 35880
intro 35881
gen 35882
mp 2272 4713 35883
intro 35884
dne 35885
mp 939 4713 35886
intro 35887
gen 35888
mp 2275 4713 35889
intro 35890
dne 35891
intro 35892
gen 35893
gen 35894
gen 35895
mp 2280 35853 35896
intro 35897
= 16751 1703
imp 35899 89
all 35900
imp 35901 89
spec 16608 5 4713
spec 35900 1 4713
+ 17 1052
+ 17 1054
= 35905 35906
+ 1 16751
+ 1 16755
= 35908 35909
= 16751 16755
imp 35910 35911
* 549 127
+ 542 35913
+ 1 35914
= 35915 13
= 35914 5
imp 35916 35917
all 35918
spec 46 1052 4713
spec 35919 1054 35920
spec 35912 17 35921
+ 127 16751
= 35923 1
+ 1746 16611
= 35925 1
+ 2145 1599
= 35927 1
+ 15058 1522
+ 127 16755
= 1 35930
= 35930 1
+ 17 16830
+ 127 16870
+ 16787 128
= 35934 35935
spec 12762 15058 12763
spec 35936 127 35937
= 35930 128
refl 35906
law 35940
subst 35939 1054 16830 16890 35941
subst 35932 35933 35929 35938 35942
subst 35931 35906 35929 35943 35941
+ 1522 15058
+ 127 142
+ 35946 16787
= 35947 1
+ 17 16884
+ 142 16787
+ 127 35950
= 35951 128
refl 35949
law 35953
subst 35952 16884 16830 16885 35954
+ 35946 1
+ 127 143
= 35956 35957
spec 12619 127 12620
spec 35958 15058 35959
subst 35948 35949 35933 35955 35960
subst 35948 35933 35929 35938 35961
+ 35946 1599
= 35963 35956
refl 1523
law 35965
subst 35964 1053 15058 16798 35966
+ 1 1599
= 35927 35968
spec 14846 17 14847
refl 1724
law 35971
subst 35969 1541 1522 35970 35972
subst 35928 1523 35945 35967 35973
subst 35928 35945 35929 35962 35974
subst 35928 35929 35906 35944 35975
subst 35926 1724 35906 35976 4713
+ 16904 1520
= 1 35925
+ 1520 16904
+ 127 394
+ 35981 16907
= 35982 1
+ 17 16905
+ 127 16945
+ 16907 128
= 35985 35986
spec 12762 16904 12763
spec 35987 142 35988
+ 17 16953
+ 394 16907
+ 127 35991
= 35992 128
refl 35990
law 35994
subst 35993 16953 16905 16954 35995
+ 35981 1
+ 127 2405
= 35997 35998
spec 12619 142 12620
spec 35999 16904 36000
subst 35983 35990 35984 35996 36001
subst 35983 35984 35978 35989 36002
+ 35981 16611
= 36004 35997
refl 1521
law 36006
subst 36005 1051 16904 16956 36007
+ 1 16611
= 35925 36009
refl 1723
law 36011
subst 36010 148 1520 30304 36012
subst 35926 1521 35980 36008 36013
subst 35926 35980 35978 36003 36014
subst 35979 1723 35978 36015 36012
= 35923 128
refl 35905
law 36018
subst 36017 1052 16905 16960 36019
subst 35924 35984 35978 35989 36020
subst 35924 35978 1723 36016 36021
subst 35924 1723 35906 35977 36022
mp 35907 35922 36023
mp 1055 35904 36024
intro 36025
mp 35902 35903 36026
intro 36027
mp 16610 4713 36028
intro 36029
gen 36030
mp 1727 4713 36031
intro 36032
dne 36033
mp 1710 4713 36034
intro 36035
gen 36036
mp 1730 4713 36037
intro 36038
dne 36039
intro 36040
gen 36041
gen 36042
gen 36043
gen 36044
mp 2239 35898 36045
intro 36046
imp 2314 89
all 36048
imp 36049 89
imp 2231 36050
all 36051
imp 2276 89
all 36053
imp 36054 89
ind 2231
spec 36053 0 4713
= 720 2035
imp 36058 89
all 36059
imp 36060 89
imp 36061 89
imp 2033 36062
imp 36063 89
imp 36064 2061
imp 36065 89
imp 36066 89
imp 499 36067
imp 36068 89
imp 36069 89
all 36070
imp 36071 89
imp 36072 89
all 36073
imp 36074 89
imp 2027 36075
all 36076
imp 36077 89
imp 2023 36078
imp 36079 89
imp 36080 89
imp 2023 36081
imp 36082 89
imp 36083 89
all 36084
imp 36085 89
imp 36086 89
all 36087
imp 36088 89
spec 2087 5 4713
spec 36089 1 36090
mp 2086 36057 36091
intro 36092
mp 36055 36056 36093
imp 3662 2170
imp 36095 89
imp 36096 89
imp 2023 36097
imp 36098 89
imp 36099 89
all 36100
imp 36101 89
imp 36102 89
all 36103
imp 36104 89
imp 36105 89
all 36106
imp 36107 89
imp 654 89
all 36109
spec 24231 5 24237
imp 31954 2356
all 36112
imp 36113 89
imp 17281 36114
imp 36115 89
imp 36116 89
imp 2023 36117
imp 36118 89
imp 36119 89
all 36120
imp 36121 89
imp 36122 89
all 36123
imp 36124 89
imp 36125 89
all 36126
imp 36127 89
spec 36126 8 4713
imp 21109 2359
imp 36130 89
imp 36131 89
imp 2023 36132
imp 36133 89
imp 36134 89
all 36135
imp 36136 89
imp 36137 89
all 36138
imp 36139 89
s 1746
+ 36141 1
= 36142 17244
imp 36143 89
all 36144
imp 36145 89
+ 17249 1746
= 17 36147
imp 36148 89
all 36149
imp 36150 89
imp 36151 89
imp 36146 36152
imp 36153 89
imp 36154 36114
imp 36155 89
imp 36156 89
imp 2023 36157
imp 36158 89
imp 36159 89
all 36160
imp 36161 89
imp 36162 89
all 36163
imp 36164 89
imp 2385 36165
imp 36140 36166
= 2147 9417
imp 36168 89
all 36169
imp 36170 89
+ 9422 2145
= 17 36172
imp 36173 89
all 36174
imp 36175 89
imp 36176 89
imp 36171 36177
imp 36178 89
imp 36179 9501
imp 36180 89
imp 36181 89
imp 2023 36182
imp 36183 89
imp 36184 89
all 36185
imp 36186 89
imp 36187 89
all 36188
imp 36189 89
imp 22957 36190
imp 4470 36191
all 36192
imp 1468 3118
all 36194
imp 36195 89
imp 2103 36196
imp 36197 89
imp 36198 89
imp 2023 36199
imp 36200 89
imp 36201 89
all 36202
imp 36203 89
imp 36204 89
all 36205
imp 36206 89
imp 2167 3118
all 36208
imp 36209 89
imp 2163 36210
imp 36211 89
imp 36212 89
imp 2023 36213
imp 36214 89
imp 36215 89
all 36216
imp 36217 89
imp 36218 89
all 36219
imp 36220 89
imp 1968 36221
imp 36207 36222
all 36223
all 36224
= 3181 2112
imp 36226 89
all 36227
imp 36228 89
imp 36229 89
imp 2109 36230
imp 36231 89
imp 36232 2061
imp 36233 89
imp 36234 89
imp 499 36235
imp 36236 89
imp 36237 89
all 36238
imp 36239 89
imp 36240 89
all 36241
imp 36242 89
imp 1468 36243
all 36244
imp 36245 89
imp 2103 36246
imp 36247 89
imp 36248 89
imp 2023 36249
imp 36250 89
imp 36251 89
all 36252
imp 36253 89
imp 36254 89
all 36255
imp 36256 89
imp 2167 36243
all 36258
imp 36259 89
imp 2163 36260
imp 36261 89
imp 36262 89
imp 2023 36263
imp 36264 89
imp 36265 89
all 36266
imp 36267 89
imp 36268 89
all 36269
imp 36270 89
imp 22104 36271
imp 36257 36272
all 36273
all 36274
all 36275
spec 2187 142 4713
spec 36276 127 36277
spec 36225 17 36278
spec 36193 5 36279
spec 36167 1 36280
mp 2144 36281 4713
mp 654 36282 4713
mp 2181 36129 36283
intro 36284
mp 36128 4713 36285
intro 36286
gen 36287
mp 36110 36111 36288
intro 36289
dne 36290
mp 36108 4713 36291
intro 36292
gen 36293
mp 2230 4713 36294
intro 36295
dne 36296
intro 36297
gen 36298
mp 36052 36094 36299
gen 36300
gen 36301
mp 2234 36047 36302
intro 36303
s 12433
+ 36305 1
= 36306 17244
imp 36307 89
all 36308
imp 36309 89
+ 17249 12433
= 17 36311
imp 36312 89
all 36313
imp 36314 89
imp 36315 89
imp 36310 36316
imp 36317 89
imp 36318 36114
imp 36319 89
imp 36320 89
imp 2023 36321
imp 36322 89
imp 36323 89
all 36324
imp 36325 89
imp 36326 89
all 36327
imp 36328 89
s 26155
+ 36330 1
= 36331 9417
imp 36332 89
all 36333
imp 36334 89
+ 9422 26155
= 17 36336
imp 36337 89
all 36338
imp 36339 89
imp 36340 89
imp 36335 36341
imp 36342 89
imp 36343 9501
imp 36344 89
imp 36345 89
imp 2023 36346
imp 36347 89
imp 36348 89
all 36349
imp 36350 89
imp 36351 89
all 36352
imp 36353 89
imp 36343 21417
imp 36355 89
imp 36356 89
all 36357
imp 36358 89
imp 36359 89
all 36360
spec 21448 1541 21449
s 11336
+ 36363 1
= 36364 19723
imp 36365 89
all 36366
imp 36367 89
+ 19728 11336
= 17 36369
imp 36370 89
all 36371
imp 36372 89
imp 36373 89
imp 36368 36374
imp 36375 89
imp 32017 3118
all 36377
imp 36378 89
imp 36376 36379
imp 36380 89
imp 36381 89
imp 2023 36382
imp 36383 89
imp 36384 89
all 36385
imp 36386 89
imp 36387 89
all 36388
imp 36389 89
s 11622
+ 36391 1
= 36392 21484
imp 36393 89
all 36394
imp 36395 89
+ 21489 11622
= 17 36397
imp 36398 89
all 36399
imp 36400 89
imp 36401 89
imp 36396 36402
imp 36403 89
imp 27659 4508
all 36405
imp 36406 89
imp 36404 36407
imp 36408 89
imp 36409 89
imp 2023 36410
imp 36411 89
imp 36412 89
all 36413
imp 36414 89
imp 36415 89
all 36416
imp 36417 89
= 127 36369
imp 36419 89
all 36420
imp 36421 89
imp 36422 89
imp 36368 36423
imp 36424 89
= 542 2053
imp 36426 89
all 36427
imp 36428 89
imp 36429 89
imp 2051 36430
imp 36431 89
imp 36432 89
imp 3107 36433
imp 36434 89
imp 36435 89
imp 21550 36436
imp 36437 89
imp 36438 89
all 36439
imp 36440 89
imp 36441 89
all 36442
imp 36443 89
imp 32017 36444
all 36445
imp 36446 89
imp 36425 36447
imp 36448 89
imp 36449 89
imp 19772 36450
imp 36451 89
imp 36452 89
all 36453
imp 36454 89
spec 36416 5 4713
spec 36453 1 4713
mp 36343 4713 4713
imp 4078 89
imp 4445 35635
imp 36460 89
imp 36461 89
imp 3274 36462
imp 36463 89
imp 36464 89
all 36465
imp 36466 89
imp 36467 89
all 36468
imp 3107 35673
imp 36470 89
imp 36471 89
imp 22086 36472
imp 36473 89
imp 36474 89
all 36475
imp 36476 89
imp 36477 89
all 36478
imp 36479 89
imp 853 36480
spec 36481 1 4713
mp 1857 36482 4713
= 184 2372
imp 36484 89
all 36485
imp 36486 89
+ 2377 17
= 542 36488
imp 36489 89
all 36490
imp 36491 89
imp 36492 89
imp 36487 36493
imp 36494 89
= 2044 21884
imp 36496 89
all 36497
imp 36498 89
+ 21889 18
= 542 36500
imp 36501 89
all 36502
imp 36503 89
imp 36504 89
imp 36499 36505
imp 36506 89
imp 36507 89
imp 32368 36508
imp 36509 89
imp 36510 89
imp 36495 36511
imp 36512 89
imp 36513 89
all 36514
imp 36515 89
imp 36516 89
all 36517
imp 36518 89
= 184 22944
imp 36520 89
all 36521
imp 36522 89
+ 22949 17
= 549 36524
imp 36525 89
all 36526
imp 36527 89
imp 36528 89
imp 36523 36529
imp 36530 89
* 2148 542
s 36532
= 2044 36533
imp 36534 89
all 36535
imp 36536 89
* 1 36533
+ 36538 18
= 549 36539
imp 36540 89
all 36541
imp 36542 89
imp 36543 89
imp 36537 36544
imp 36545 89
imp 36546 89
imp 32394 36547
imp 36548 89
imp 36549 89
imp 36531 36550
imp 36551 89
imp 36552 89
all 36553
imp 36554 89
imp 36555 89
all 36556
imp 36557 89
s 150
+ 36559 1
= 36560 21884
imp 36561 89
all 36562
imp 36563 89
+ 21889 150
= 542 36565
imp 36566 89
all 36567
imp 36568 89
imp 36569 89
imp 36564 36570
imp 36571 89
imp 36572 89
imp 32368 36573
imp 36574 89
imp 36575 89
imp 2906 36576
imp 36577 89
imp 36578 89
all 36579
imp 36580 89
spec 36556 5 4713
spec 36579 1 4713
imp 21756 2385
imp 21744 36584
spec 21732 17 4713
spec 36585 5 36586
mp 9435 36587 4713
mp 3274 36588 4713
mp 499 4713 36589
mp 4445 4713 4713
imp 21607 21897
imp 21882 36592
spec 21732 183 4713
spec 36593 8 36594
mp 21878 36595 21911
mp 35634 36596 4713
mp 2060 36591 36597
intro 36598
mp 4447 36590 36599
intro 36600
mp 4450 36583 36601
intro 36602
mp 36581 36582 36603
intro 36604
intro 36605
mp 35634 4713 4713
intro 36607
intro 36608
mp 36460 4713 36609
intro 36610
dne 36611
mp 35634 36606 36612
intro 36613
intro 36591
intro 36615
mp 36460 4713 36616
intro 36617
dne 36618
mp 4445 36614 36619
intro 36620
mp 36461 4713 4713
intro 36622
intro 36623
mp 36463 4713 36624
intro 36625
dne 36626
mp 36461 36621 36627
intro 36628
mp 3274 4713 4713
intro 36630
intro 36631
mp 36463 4713 36632
intro 36633
dne 36634
mp 3274 36629 36635
intro 36636
mp 36464 36637 4713
mp 36558 4713 36638
intro 36639
gen 36640
mp 36466 4713 36641
intro 36642
dne 36643
mp 36519 4713 36644
intro 36645
gen 36646
mp 36469 36483 36647
intro 36648
dne 36649
intro 36650
= 8 720
imp 36652 89
all 36653
imp 36654 89
spec 225 1 4713
spec 224 549 36656
spec 281 549 27660
mp 9498 36658 4713
mp 36655 36657 36659
mp 36459 36660 4713
mp 1857 36651 36661
mp 4456 4713 36662
intro 36663
= 2044 18869
imp 36665 89
all 36666
imp 36667 89
+ 18874 18
= 542 36669
imp 36670 89
all 36671
imp 36672 89
imp 36673 89
imp 36668 36674
imp 36675 89
imp 36676 89
imp 3107 36677
imp 36678 89
imp 36679 89
imp 19076 36680
imp 36681 89
imp 36682 89
all 36683
imp 36684 89
imp 36685 89
all 36686
imp 36687 89
subst 967 1 549 4713 10100
= 3788 22707
imp 36690 89
all 36691
imp 36692 89
+ 22712 720
= 142 36694
imp 36695 89
all 36696
imp 36697 89
imp 36698 89
imp 36693 36699
imp 36700 89
s 12600
+ 36702 1
* 20231 127
s 36704
= 36703 36705
imp 36706 89
all 36707
imp 36708 89
* 1 36705
+ 36710 12600
= 142 36711
imp 36712 89
all 36713
imp 36714 89
imp 36715 89
imp 36709 36716
imp 36717 89
imp 36718 89
imp 23495 36719
imp 36720 89
imp 36721 89
imp 36701 36722
imp 36723 89
imp 36724 89
all 36725
imp 36726 89
= 2044 21990
imp 36728 89
all 36729
imp 36730 89
+ 21995 18
= 394 36732
imp 36733 89
all 36734
imp 36735 89
imp 36736 89
imp 36731 36737
imp 36738 89
imp 36739 89
imp 10469 36740
imp 36741 89
imp 36742 89
imp 21952 36743
imp 36744 89
imp 36745 89
all 36746
imp 36747 89
imp 36748 89
spec 36749 542 4713
= 874 22669
imp 36751 89
all 36752
imp 36753 89
+ 22674 549
= 127 36755
imp 36756 89
all 36757
imp 36758 89
imp 36759 89
imp 36754 36760
imp 36761 89
= 1878 23225
imp 36763 89
all 36764
imp 36765 89
+ 23230 542
= 2110 36767
imp 36768 89
all 36769
imp 36770 89
imp 36771 89
imp 36766 36772
imp 36773 89
* 19721 17
s 36775
= 36364 36776
imp 36777 89
all 36778
imp 36779 89
* 1 36776
+ 36781 11336
= 127 36782
imp 36783 89
all 36784
imp 36785 89
imp 36786 89
imp 36780 36787
imp 36788 89
imp 36789 89
imp 36774 36790
imp 36791 89
imp 36792 89
imp 36762 36793
imp 36794 89
spec 36725 394 4713
= 7 22692
imp 36797 89
all 36798
imp 36799 89
+ 22697 5
= 542 36801
imp 36802 89
all 36803
imp 36804 89
imp 36805 89
imp 36800 36806
imp 36807 89
imp 36808 22720
imp 20401 36809
imp 558 777
imp 19716 36811
all 36812
spec 36813 549 4713
spec 36810 542 36814
mp 20397 36815 20421
mp 22667 36816 4713
mp 36762 4713 36817
mp 36774 4713 4713
mp 36789 36819 4713
intro 36820
mp 36792 36818 36821
intro 36822
mp 36795 36796 36823
intro 36824
mp 36727 36750 36825
intro 36826
subst 36688 549 1 36689 36827
mp 4456 4713 36828
intro 36829
mp 36459 36664 36830
intro 36831
dne 36832
intro 36833
gen 36834
mp 9500 36458 36835
intro 36836
mp 36345 21585 36837
intro 36838
mp 36348 36457 36839
intro 36840
mp 36455 36456 36841
intro 36842
intro 36843
mp 36355 4713 22305
intro 36845
dne 36846
mp 21416 36844 36847
intro 36848
intro 36458
intro 36850
mp 36355 4713 36851
intro 36852
dne 36853
mp 36343 36849 36854
intro 36855
mp 36356 36856 4713
mp 36418 4713 36857
intro 36858
gen 36859
mp 36358 4713 36860
intro 36861
dne 36862
mp 36390 4713 36863
intro 36864
gen 36865
mp 36361 36362 36866
intro 36867
dne 36868
intro 36869
mp 2132 4713 4713
intro 36871
intro 36872
mp 2134 4713 36873
intro 36874
dne 36875
mp 2132 36870 36876
intro 36877
mp 2134 4713 22342
intro 36879
dne 36880
mp 2103 36878 36881
intro 36882
mp 2135 4713 4713
intro 36884
intro 36885
mp 2137 4713 36886
intro 36887
dne 36888
mp 2135 36883 36889
intro 36890
mp 2137 4713 19231
intro 36892
dne 36893
mp 2023 36891 36894
intro 36895
mp 2138 36896 4713
mp 36354 4713 36897
intro 36898
gen 36899
mp 2140 4713 36900
intro 36901
dne 36902
mp 36329 4713 36903
intro 36904
gen 36905
mp 2143 4713 36906
intro 36907
dne 36908
intro 36909
intro 36910
gen 36911
gen 36912
gen 36913
gen 36914
gen 36915
mp 2188 36304 36916
intro 36917
= 0 2053
imp 36919 89
all 36920
imp 36921 89
imp 36922 89
imp 2051 36923
imp 36924 89
imp 36925 89
imp 1943 36926
imp 36927 89
imp 36928 89
imp 22499 36929
imp 36930 89
imp 36931 89
all 36932
imp 36933 89
imp 36934 89
all 36935
imp 36936 89
imp 2027 36937
all 36938
imp 36939 89
imp 20703 36940
imp 36941 89
imp 36942 89
imp 20703 36943
imp 36944 89
imp 36945 89
all 36946
imp 36947 89
spec 2084 0 4713
= 2044 22555
imp 36950 89
all 36951
imp 36952 89
+ 22560 18
= 0 36954
imp 36955 89
all 36956
imp 36957 89
imp 36958 89
imp 36953 36959
imp 36960 89
imp 36961 89
imp 654 36962
imp 36963 89
imp 36964 89
imp 22553 36965
imp 36966 89
imp 36967 89
all 36968
imp 36969 89
imp 36970 89
all 36971
imp 36972 89
imp 2027 36973
all 36974
imp 36975 89
imp 20764 36976
imp 36977 89
imp 36978 89
imp 20764 36979
imp 36980 89
spec 36946 0 4713
spec 250 20750 4713
mp 20755 4713 36983
mp 20761 36984 20859
intro 36985
mp 20764 4713 36986
imp 112 201
imp 3569 36988
spec 34032 0 34033
spec 36989 1 36990
mp 2027 36991 4713
spec 112 1 4713
mp 112 36992 36993
mp 195 34027 36994
intro 36995
dne 36996
intro 36997
gen 36998
mp 36975 36987 36999
intro 37000
mp 36978 36987 37001
intro 37002
mp 36981 36982 37003
intro 37004
mp 36948 36949 37005
intro 37006
gen 37007
gen 37008
mp 2088 36918 37009
intro 37010
spec 2006 1 4713
spec 1991 208 4713
mp 34023 37013 34044
intro 37014
intro 37015
gen 37016
mp 1995 37012 37017
gen 37018
mp 2008 37011 37019
intro 37020
imp 33904 1993
all 37022
imp 2785 1996
all 37024
all 37025
imp 37026 89
all 37027
imp 37028 89
imp 37029 89
all 37030
imp 37031 89
imp 37023 37032
imp 2006 37033
all 37034
imp 2027 1993
all 37036
imp 3569 1996
all 37038
all 37039
imp 37040 89
all 37041
imp 37042 89
imp 37043 89
all 37044
imp 37045 89
imp 37037 37046
ind 2006
imp 20710 818
imp 3569 37049
all 37050
all 37051
imp 37052 89
all 37053
imp 37054 89
spec 37044 0 4713
imp 20779 818
imp 3569 37057
all 37058
all 37059
spec 37053 0 4713
mp 37060 37061 20885
intro 37062
mp 37055 37056 37063
intro 37064
intro 37065
mp 37047 37048 37066
imp 317 1993
spec 37068 1 4713
mp 33904 37069 34193
intro 37070
gen 37071
mp 1995 4713 37072
imp 2797 1996
all 37074
all 37075
imp 37076 89
all 37077
imp 37078 89
imp 37079 89
all 37080
imp 37081 89
imp 3986 1996
all 37083
all 37084
imp 37085 89
all 37086
imp 37087 89
imp 37088 89
all 37089
imp 37090 89
imp 23894 89
all 37092
imp 34267 1993
spec 37094 17 4713
mp 34263 37095 34273
imp 17221 1996
all 37097
all 37098
imp 37099 89
all 37100
imp 37101 89
imp 37102 89
all 37103
imp 37104 89
imp 9455 1996
all 37106
all 37107
imp 37108 89
all 37109
imp 37110 89
imp 37111 89
all 37112
imp 37113 89
imp 19716 1996
all 37115
all 37116
imp 37117 89
all 37118
imp 37119 89
imp 37120 89
all 37121
imp 37122 89
imp 18726 818
imp 9455 37124
all 37125
all 37126
imp 37127 89
all 37128
imp 37129 89
spec 37121 5 4713
spec 37128 1 4713
imp 1968 2410
imp 4588 37133
imp 762 818
imp 4208 37135
all 37136
spec 37137 5 4713
spec 37134 1 37138
mp 2871 37139 4713
mp 558 37140 34482
intro 37141
mp 2871 37142 20154
mp 818 4713 37143
intro 37144
subst 32912 142 1 34557 4713
subst 209 549 5 20210 37146
mp 818 4713 37147
intro 37148
mp 19871 37145 37149
intro 37150
dne 37151
intro 37152
intro 37153
gen 37154
gen 37155
mp 37099 37132 37156
intro 37157
mp 37130 37131 37158
intro 37159
intro 37160
mp 34298 37161 34579
intro 37162
mp 17551 37163 34587
intro 37164
mp 34301 37165 4713
mp 37123 4713 37166
intro 37167
gen 37168
mp 34303 4713 37169
intro 37170
dne 37171
mp 37114 4713 37172
intro 37173
gen 37174
mp 34306 34358 37175
intro 37176
dne 37177
mp 37105 4713 37178
intro 37179
gen 37180
mp 37093 37096 37181
intro 37182
dne 37183
mp 37091 4713 37184
intro 37185
gen 37186
mp 2001 4713 37187
intro 37188
dne 37189
mp 37082 4713 37190
intro 37191
gen 37192
mp 2004 37073 37193
intro 37194
dne 37195
intro 37196
intro 37197
gen 37198
mp 37035 37067 37199
mp 2007 37021 37200
intro 37201
imp 4742 89
all 37203
imp 37204 89
imp 409 37205
all 37206
imp 355 4264
imp 541 37208
all 37209
all 37210
imp 37211 89
all 37212
imp 37213 89
imp 37214 89
all 37215
imp 37216 89
imp 37207 37217
= 720 1936
imp 37219 89
all 37220
imp 37221 89
imp 37222 89
imp 1934 37223
imp 37224 89
imp 37225 210
imp 37226 89
imp 37227 89
all 37228
imp 37229 89
imp 37230 89
all 37231
imp 37232 89
imp 409 37233
all 37234
= 2110 1961
imp 37236 89
all 37237
imp 37238 89
imp 37239 89
imp 1959 37240
imp 37241 89
imp 37242 210
imp 37243 89
imp 37244 89
all 37245
imp 37246 89
imp 355 37247
imp 541 37248
all 37249
all 37250
imp 37251 89
all 37252
imp 37253 89
imp 37254 89
all 37255
imp 37256 89
imp 37235 37257
all 37258
spec 1986 17 4713
spec 37259 5 37260
spec 37218 1 37261
imp 777 89
all 37263
spec 24231 1 24237
= 7 2881
imp 37266 89
all 37267
imp 37268 89
+ 2886 5
= 549 37270
imp 37271 89
all 37272
imp 37273 89
imp 37274 89
imp 37269 37275
imp 37276 89
imp 37277 210
imp 37278 89
imp 37279 89
all 37280
imp 37281 89
imp 37282 89
all 37283
imp 37284 89
imp 2715 89
imp 1943 37286
imp 37287 89
imp 37288 89
all 37289
imp 37290 89
spec 37283 208 4713
imp 34023 89
imp 777 37293
imp 37294 89
spec 37289 1 4713
mp 777 4713 4713
mp 34023 37297 34044
intro 37298
mp 37295 37296 37299
intro 37300
mp 37291 37292 37301
intro 37302
mp 37285 4713 37303
intro 37304
gen 37305
mp 37264 37265 37306
intro 37307
dne 37308
intro 37309
gen 37310
mp 1953 37262 37311
gen 37312
gen 37313
gen 37314
mp 1990 37202 37315
intro 37316
imp 33904 1951
all 37318
imp 2785 1974
all 37320
all 37321
imp 37322 89
all 37323
imp 37324 89
imp 37325 89
all 37326
imp 37327 89
imp 37319 37328
imp 1984 37329
all 37330
imp 654 210
imp 37332 89
imp 37333 89
all 37334
imp 37335 89
imp 37336 89
all 37337
imp 37338 89
imp 2027 37339
all 37340
imp 3569 4743
all 37342
all 37343
imp 37344 89
all 37345
imp 37346 89
imp 37347 89
all 37348
imp 37349 89
imp 37341 37350
ind 1984
imp 20710 1948
imp 3569 37353
all 37354
all 37355
imp 37356 89
all 37357
imp 37358 89
spec 37348 0 4713
imp 20779 37336
imp 3569 37361
all 37362
all 37363
spec 37357 0 4713
mp 37364 37365 20885
intro 37366
mp 37359 37360 37367
intro 37368
intro 37369
mp 37351 37352 37370
imp 317 37205
spec 37372 1 4713
mp 33904 37373 34193
intro 37374
gen 37375
mp 1953 4713 37376
imp 2797 37208
all 37378
all 37379
imp 37380 89
all 37381
imp 37382 89
imp 37383 89
all 37384
imp 37385 89
imp 355 3381
imp 3986 37387
all 37388
all 37389
imp 37390 89
all 37391
imp 37392 89
imp 37393 89
all 37394
imp 37395 89
imp 22957 210
imp 37397 89
imp 37398 89
all 37399
imp 37400 89
imp 37401 89
all 37402
imp 1973 89
all 37404
imp 37405 89
imp 34267 37406
spec 37407 17 4713
mp 34263 37408 34273
imp 355 6276
imp 17221 37410
all 37411
all 37412
imp 37413 89
all 37414
imp 37415 89
imp 37416 89
all 37417
imp 37418 89
imp 355 6297
imp 9455 37420
all 37421
all 37422
imp 37423 89
all 37424
imp 37425 89
imp 37426 89
all 37427
imp 37428 89
imp 355 6329
imp 19716 37430
all 37431
all 37432
imp 37433 89
all 37434
imp 37435 89
imp 37436 89
all 37437
imp 37438 89
imp 18726 6297
imp 9455 37440
all 37441
all 37442
imp 37443 89
all 37444
imp 37445 89
spec 37437 5 4713
spec 37444 1 4713
imp 24445 210
imp 37449 89
imp 37450 89
all 37451
imp 37452 89
imp 1968 37453
imp 4588 37454
imp 762 6329
imp 4208 37456
all 37457
spec 37458 5 4713
spec 37455 1 37459
mp 2871 37460 4713
mp 558 37461 34482
intro 37462
mp 2871 37463 20154
mp 6276 4713 37464
intro 37465
imp 18005 89
imp 3218 37467
imp 37468 89
imp 37469 89
all 37470
imp 37471 89
imp 10469 210
imp 37473 89
imp 37474 89
all 37475
imp 37476 89
subst 37477 142 1 34557 4713
subst 37472 549 5 20210 37478
mp 6276 4713 37479
intro 37480
mp 19871 37466 37481
intro 37482
dne 37483
intro 37484
intro 37485
gen 37486
gen 37487
mp 37413 37448 37488
intro 37489
mp 37446 37447 37490
intro 37491
intro 37492
mp 34298 37493 34579
intro 37494
mp 17551 37495 34587
intro 37496
mp 34301 37497 4713
mp 37439 4713 37498
intro 37499
gen 37500
mp 34303 4713 37501
intro 37502
dne 37503
mp 37429 4713 37504
intro 37505
gen 37506
mp 34306 34358 37507
intro 37508
dne 37509
mp 37419 4713 37510
intro 37511
gen 37512
mp 37403 37409 37513
intro 37514
dne 37515
mp 37396 4713 37516
intro 37517
gen 37518
mp 1979 4713 37519
intro 37520
dne 37521
mp 37386 4713 37522
intro 37523
gen 37524
mp 1982 37377 37525
intro 37526
dne 37527
intro 37528
intro 37529
gen 37530
mp 37331 37371 37531
gen 37532
gen 37533
mp 1987 37317 37534
intro 37535
imp 1897 89
all 37537
imp 37538 89
imp 37539 89
all 37540
all 1502
imp 824 1883
imp 37543 89
imp 819 37544
imp 37545 89
imp 37546 89
imp 1871 37547
imp 37548 89
imp 37549 89
all 37550
imp 37551 89
imp 37552 89
all 37553
imp 37554 89
imp 409 37555
all 37556
= 825 753
imp 878 37558
imp 37559 89
imp 872 37560
imp 37561 89
imp 37562 89
imp 3787 37563
imp 37564 89
imp 37565 89
all 37566
imp 37567 89
imp 355 37568
imp 541 37569
all 37570
all 37571
imp 37572 89
all 37573
imp 37574 89
imp 37575 89
all 37576
imp 37577 89
imp 37557 37578
all 37579
imp 842 790
= 855 802
imp 37582 89
all 37583
imp 37584 89
imp 37585 89
imp 853 37586
imp 37587 89
imp 849 37588
imp 37589 89
imp 37581 37590
imp 37591 89
imp 824 879
imp 37593 89
imp 819 37594
imp 37595 89
imp 37596 89
imp 37592 37597
imp 37598 89
imp 37599 89
all 37600
imp 37601 89
imp 37602 89
all 37603
imp 37604 89
imp 409 37605
all 37606
imp 3449 844
= 3893 856
imp 37609 89
all 37610
imp 37611 89
imp 37612 89
imp 3304 37613
imp 37614 89
imp 3454 37615
imp 37616 89
imp 37608 37617
imp 37618 89
imp 878 4566
imp 37620 89
imp 872 37621
imp 37622 89
imp 37623 89
imp 37619 37624
imp 37625 89
imp 37626 89
all 37627
imp 37628 89
imp 355 37629
imp 541 37630
all 37631
all 37632
imp 37633 89
all 37634
imp 37635 89
imp 37636 89
all 37637
imp 37638 89
imp 37607 37639
all 37640
all 37641
spec 903 17 4713
spec 37642 5 37643
spec 37580 1 37644
spec 900 1 37645
imp 453 839
imp 1411 37647
imp 1406 37648
imp 1403 37649
= 394 1455
imp 1487 1883
imp 37652 89
imp 1483 37653
imp 37654 89
imp 37655 89
imp 1871 37656
imp 37657 89
imp 37658 89
all 37659
imp 37660 89
imp 37661 89
all 37662
imp 37663 89
imp 409 37664
imp 1795 37665
imp 37651 37666
imp 1787 37667
all 37668
= 542 1455
= 800 127
imp 37671 89
all 37672
imp 37673 89
imp 37674 89
imp 842 1459
= 855 1471
imp 37677 89
all 37678
imp 37679 89
imp 37680 89
imp 853 37681
imp 37682 89
imp 849 37683
imp 37684 89
imp 37676 37685
imp 37686 89
imp 1487 879
imp 37688 89
imp 1483 37689
imp 37690 89
imp 37691 89
imp 37687 37692
imp 37693 89
imp 37694 89
all 37695
imp 37696 89
imp 37697 89
all 37698
imp 37699 89
imp 409 37700
imp 37675 37701
imp 37670 37702
imp 4084 37703
all 37704
all 37705
spec 1508 127 4713
spec 37706 17 37707
spec 37669 5 37708
spec 37650 1 37709
mp 1453 37710 4713
mp 1456 37711 4713
mp 1457 37712 4713
mp 409 37713 4713
intro 37714
gen 37715
mp 37542 37646 37716
imp 713 890
all 37718
all 37719
imp 355 1468
imp 713 37721
all 37722
all 37723
imp 2863 1907
imp 2444 37725
all 37726
all 37727
all 37728
imp 37729 89
imp 37724 37730
imp 37731 89
imp 37732 89
imp 37720 37733
imp 37734 89
imp 37735 89
all 37736
imp 37737 89
imp 37738 89
all 37739
imp 37740 89
imp 36655 818
imp 3792 37558
imp 37743 89
imp 37742 37744
imp 37745 89
imp 37746 89
imp 3787 37747
imp 37748 89
imp 37749 89
all 37750
imp 37751 89
imp 355 37752
imp 2863 37753
all 37754
all 37755
imp 2879 89
imp 37756 37757
imp 37758 89
imp 37759 89
all 37760
imp 37761 89
imp 37762 89
all 37763
imp 37764 89
imp 18726 889
imp 713 37766
all 37767
all 37768
imp 18726 1468
imp 713 37770
all 37771
all 37772
imp 2863 31918
imp 2444 37774
all 37775
all 37776
all 37777
imp 37778 89
imp 37773 37779
imp 37780 89
imp 37781 89
imp 37769 37782
imp 37783 89
imp 37784 89
all 37785
imp 37786 89
spec 37763 5 4713
spec 37785 1 4713
mp 1897 4713 4713
= 549 15028
= 1858 549
imp 37792 89
all 37793
imp 37794 89
imp 37795 89
= 1 1860
imp 842 37797
* 720 591
= 855 37799
imp 37800 89
all 37801
imp 37802 89
imp 37803 89
imp 853 37804
imp 37805 89
imp 849 37806
imp 37807 89
imp 37798 37808
imp 37809 89
imp 37810 884
imp 37811 89
imp 37812 89
all 37813
imp 37814 89
imp 37815 1468
imp 1905 37816
imp 37796 37817
imp 37791 37818
imp 4668 37819
= 960 753
imp 37821 89
all 37822
imp 37823 89
= 59 2110
imp 37825 89
all 37826
imp 37827 89
imp 966 12427
imp 37828 37829
all 37830
imp 37831 89
imp 37824 37832
imp 37833 89
= 854 720
imp 37835 89
all 37836
imp 37837 89
imp 37838 89
imp 37752 799
imp 2863 37840
imp 37839 37841
imp 4204 37842
imp 37834 37843
all 37844
= 753 1405
imp 1487 4566
imp 37847 89
imp 1483 37848
imp 37849 89
imp 37850 89
imp 3905 37851
imp 37852 89
imp 37853 89
all 37854
imp 37855 89
imp 37856 453
imp 770 37857
imp 4201 37858
imp 37846 37859
imp 4193 37860
all 37861
all 37862
= 960 2336
imp 37864 89
all 37865
imp 37866 89
= 59 3059
imp 37868 89
all 37869
imp 37870 89
imp 966 11977
imp 37871 37872
all 37873
imp 37874 89
imp 37867 37875
imp 37876 89
= 2110 1405
= 3892 142
imp 37879 89
all 37880
imp 37881 89
imp 37882 89
imp 4606 1459
= 4615 1471
imp 37885 89
all 37886
imp 37887 89
imp 37888 89
imp 3151 37889
imp 37890 89
imp 4613 37891
imp 37892 89
imp 37884 37893
imp 37894 89
imp 1487 4628
imp 37896 89
imp 1483 37897
imp 37898 89
imp 37899 89
imp 37895 37900
imp 37901 89
imp 37902 89
all 37903
imp 37904 89
imp 37905 453
imp 770 37906
imp 37883 37907
imp 37878 37908
imp 37877 37909
all 37910
all 37911
all 37912
spec 1518 542 4713
spec 37913 394 37914
spec 37863 142 37915
spec 37845 5 37916
spec 37820 1 37917
mp 4084 37918 4713
mp 4087 37919 4713
mp 4092 37920 4713
mp 541 37921 4713
imp 654 37815
imp 1905 37923
imp 2965 37752
imp 2863 37925
all 37926
spec 37927 5 4713
spec 37924 1 37928
mp 541 37929 4713
mp 355 37930 4713
mp 1893 37922 37931
intro 37932
intro 37933
gen 37934
gen 37935
mp 1901 4713 37936
= 1 37799
imp 3691 37938
* 753 593
= 3775 37940
imp 37941 89
all 37942
imp 37943 89
imp 37944 89
imp 2989 37945
imp 37946 89
imp 3696 37947
imp 37948 89
imp 37939 37949
imp 37950 89
imp 37951 37747
imp 37952 89
imp 37953 89
all 37954
imp 37955 89
imp 18076 37747
imp 37957 89
imp 37958 89
all 37959
imp 37960 89
imp 37961 16239
imp 37956 37962
imp 2444 37963
imp 2546 37964
imp 37839 37965
imp 4204 37966
imp 37834 37967
= 1 37940
imp 3449 37969
* 2110 1877
= 3893 37971
imp 37972 89
all 37973
imp 37974 89
imp 37975 89
imp 3304 37976
imp 37977 89
imp 3454 37978
imp 37979 89
imp 37970 37980
imp 37981 89
imp 37982 4571
imp 37983 89
imp 37984 89
all 37985
imp 37986 89
imp 4576 16304
imp 37987 37988
imp 2871 37989
imp 27801 37990
imp 4201 37991
imp 4196 37992
imp 4193 37993
all 37994
s 5117
= 2110 37996
= 3892 2110
imp 37998 89
all 37999
imp 38000 89
imp 38001 89
imp 24242 818
imp 17225 4628
imp 38004 89
imp 38003 38005
imp 38006 89
imp 38007 89
imp 18370 38008
imp 38009 89
imp 38010 89
all 38011
imp 38012 89
imp 4627 38008
imp 38014 89
imp 38015 89
all 38016
imp 38017 89
imp 38018 37
imp 38013 38019
imp 2952 38020
imp 4588 38021
imp 38002 38022
imp 37997 38023
imp 37877 38024
all 38025
all 38026
= 960 3059
imp 38028 89
all 38029
imp 38030 89
= 59 3098
imp 38032 89
all 38033
imp 38034 89
imp 966 11337
imp 38035 38036
all 38037
imp 38038 89
imp 38031 38039
imp 38040 89
= 2336 1789
= 4614 2336
imp 38043 89
all 38044
imp 38045 89
imp 38046 89
imp 824 4245
imp 38048 89
imp 819 38049
imp 38050 89
imp 38051 89
imp 19956 38052
imp 38053 89
imp 38054 89
all 38055
imp 38056 89
imp 4234 38052
imp 38058 89
imp 38059 89
all 38060
imp 38061 89
imp 38062 37
imp 38057 38063
imp 1239 38064
imp 1799 38065
imp 38047 38066
imp 38042 38067
imp 38041 38068
all 38069
all 38070
all 38071
= 960 3098
imp 38073 89
all 38074
imp 38075 89
= 59 3181
imp 38077 89
all 38078
imp 38079 89
= 1 3098
imp 966 38081
imp 38080 38082
all 38083
imp 38084 89
imp 38076 38085
imp 38086 89
= 3059 1789
= 4221 394
imp 38089 89
all 38090
imp 38091 89
imp 38092 89
imp 17339 1800
= 17347 1802
imp 38095 89
all 38096
imp 38097 89
imp 38098 89
imp 4842 38099
imp 38100 89
imp 17346 38101
imp 38102 89
imp 38094 38103
imp 38104 89
= 825 3098
imp 824 38106
imp 38107 89
imp 819 38108
imp 38109 89
imp 38110 89
imp 38105 38111
imp 38112 89
imp 38113 89
all 38114
imp 38115 89
imp 17339 790
= 17347 802
imp 38118 89
all 38119
imp 38120 89
imp 38121 89
imp 4842 38122
imp 38123 89
imp 17346 38124
imp 38125 89
imp 38117 38126
imp 38127 89
imp 38128 38111
imp 38129 89
imp 38130 89
all 38131
imp 38132 89
imp 38133 37
imp 38116 38134
imp 1239 38135
imp 1799 38136
imp 38093 38137
imp 38088 38138
imp 38087 38139
all 38140
all 38141
all 38142
all 38143
spec 1830 549 4713
spec 38144 542 38145
spec 38072 394 38146
spec 38027 17 38147
spec 37995 5 38148
spec 37968 1 38149
mp 4668 38150 4713
mp 37791 38151 4713
mp 37796 38152 4713
mp 1905 38153 4713
mp 713 38154 4713
imp 2385 37956
imp 2546 38156
imp 558 4576
imp 2871 38158
all 38159
spec 38160 17 4713
spec 38157 1 38161
mp 1905 38162 4713
mp 654 38163 4713
mp 37815 38155 38164
imp 1943 37961
imp 2444 38166
spec 38160 5 4713
spec 38167 1 38168
mp 713 38169 4713
mp 777 38170 4713
mp 889 38165 38171
intro 38172
intro 38173
intro 38174
intro 38175
gen 38176
gen 38177
gen 38178
mp 1912 37937 38179
intro 38180
mp 1915 37790 38181
intro 38182
mp 1918 37789 38183
intro 38184
mp 37787 37788 38185
intro 38186
mp 37765 4713 38187
intro 38188
gen 38189
mp 37538 4713 38190
intro 38191
dne 38192
mp 37741 4713 38193
intro 38194
gen 38195
mp 37541 37717 38196
intro 38197
dne 38198
intro 38199
intro 38200
intro 38201
gen 38202
gen 38203
gen 38204
mp 1930 37536 38205
intro 38206
= 25 542
imp 38208 89
all 38209
imp 38210 89
imp 38211 89
= 14849 14844
= 2405 143
imp 38214 22629
= 2558 8
imp 38216 23741
all 38217
spec 40 142 4713
spec 38218 127 38219
spec 38215 51 38220
= 14324 1
= 593 1
subst 14850 14844 14841 14848 14865
subst 14843 14841 14844 38224 14867
= 17193 720
imp 38226 89
all 38227
imp 38228 89
= 19612 720
imp 38230 89
all 38231
imp 38232 89
+ 1877 15204
+ 593 854
= 38234 38235
imp 38236 89
all 38237
imp 38238 89
imp 38239 89
all 38240
imp 38241 89
+ 873 3697
+ 17 3774
= 38243 38244
imp 38245 89
all 38246
imp 38247 89
imp 38248 89
all 38249
imp 38250 89
= 19688 753
imp 38252 89
all 38253
imp 38254 89
imp 853 38223
imp 38255 38256
imp 38251 38257
+ 127 3455
+ 17 3892
= 38259 38260
imp 38261 89
all 38262
imp 38263 89
imp 38264 89
all 38265
imp 38266 89
imp 2989 119
imp 4208 38268
imp 38267 38269
all 38270
spec 1582 549 4713
spec 38271 591 38272
spec 38258 313 38273
+ 18033 15204
+ 14676 854
= 38275 38276
imp 38277 89
all 38278
imp 38279 89
imp 38280 89
all 38281
imp 38282 89
imp 4077 965
imp 4661 38284
all 38285
imp 37828 1342
all 38287
* 17 873
+ 38289 3697
* 17 1877
+ 38291 3774
= 38290 38292
imp 38293 89
all 38294
imp 38295 89
imp 38296 89
all 38297
imp 38298 89
+ 1877 3774
= 38243 38300
imp 38301 89
all 38302
imp 38303 89
imp 38304 89
all 38305
imp 38306 89
imp 38299 38307
imp 38288 38308
imp 4186 1342
all 38310
* 17 3663
+ 38312 3455
+ 1326 3892
= 38313 38314
imp 38315 89
all 38316
imp 38317 89
imp 38318 89
all 38319
imp 38320 89
+ 3663 3455
+ 127 3892
= 38322 38323
imp 38324 89
all 38325
imp 38326 89
imp 38327 89
all 38328
imp 38329 89
imp 38321 38330
imp 38311 38331
all 38332
imp 37871 1342
all 38334
+ 1321 21039
+ 1326 4614
= 38336 38337
imp 38338 89
all 38339
imp 38340 89
imp 38341 89
all 38342
imp 38343 89
+ 142 21039
+ 127 4614
= 38345 38346
imp 38347 89
all 38348
imp 38349 89
imp 38350 89
all 38351
imp 38352 89
imp 38344 38353
imp 38335 38354
all 38355
all 38356
spec 1647 549 4713
spec 38357 591 38358
spec 38333 313 38359
spec 38309 542 38360
mp 37831 4713 4713
intro 38362
intro 38363
mp 37833 4713 38364
intro 38365
dne 38366
spec 37830 1 38367
mp 4661 38368 4713
mp 966 38369 4713
subst 4661 1 720 38370 4713
mp 37838 4713 38371
intro 38372
dne 38373
intro 38374
intro 38375
gen 38376
mp 38286 38361 38377
imp 38283 119
imp 119 38283
imp 38380 89
imp 38379 38381
= 5 1802
imp 1846 38383
+ 1858 17
= 38385 17566
imp 38386 89
all 38387
imp 38388 89
imp 38389 89
imp 2871 38390
imp 38391 89
imp 1853 38392
imp 38393 89
imp 38384 38394
imp 38395 89
= 17 17566
imp 842 38397
+ 854 127
= 38399 18033
imp 38400 89
all 38401
imp 38402 89
imp 38403 89
imp 4588 38404
imp 38405 89
imp 849 38406
imp 38407 89
imp 38398 38408
imp 38409 89
+ 18196 3697
+ 14799 3774
= 38411 38412
imp 38413 89
all 38414
imp 38415 89
imp 38416 89
all 38417
imp 38418 89
imp 38419 1196
imp 1196 38419
imp 38421 89
imp 38420 38422
imp 38423 89
imp 14687 38424
imp 38410 38425
= 5 18033
imp 3691 38427
= 16045 18196
imp 38429 89
all 38430
imp 38431 89
imp 38432 89
imp 4208 38433
imp 38434 89
imp 3696 38435
imp 38436 89
imp 38428 38437
imp 38438 89
* 2110 3663
+ 38440 3455
+ 15210 3892
= 38441 38442
imp 38443 89
all 38444
imp 38445 89
imp 38446 89
all 38447
imp 38448 89
imp 38449 119
imp 119 38449
imp 38451 89
imp 38450 38452
imp 38453 89
imp 15203 38454
imp 38439 38455
all 38456
= 5 18196
imp 3449 38458
= 16061 38440
imp 38460 89
all 38461
imp 38462 89
imp 38463 89
imp 3300 38464
imp 38465 89
imp 3454 38466
imp 38467 89
imp 38459 38468
imp 38469 89
imp 3449 940
= 3893 127
imp 38472 89
all 38473
imp 38474 89
imp 38475 89
imp 3304 38476
imp 38477 89
imp 3454 38478
imp 38479 89
imp 38471 38480
imp 38481 89
+ 20211 21039
+ 142 4614
= 38483 38484
imp 38485 89
all 38486
imp 38487 89
imp 38488 89
all 38489
imp 38490 89
imp 38491 119
imp 119 38491
imp 38493 89
imp 38492 38494
imp 38495 89
imp 38482 38496
imp 38470 38497
all 38498
all 38499
imp 4606 1676
+ 4614 17
= 38502 142
imp 38503 89
all 38504
imp 38505 89
imp 38506 89
imp 3312 38507
imp 38508 89
imp 4613 38509
imp 38510 89
imp 38501 38511
imp 38512 89
imp 4606 940
= 4615 127
imp 38515 89
all 38516
imp 38517 89
imp 38518 89
imp 3151 38519
imp 38520 89
imp 4613 38521
imp 38522 89
imp 38514 38523
imp 38524 89
+ 394 21148
+ 142 4221
= 38526 38527
imp 38528 89
all 38529
imp 38530 89
imp 38531 89
all 38532
imp 38533 89
imp 38534 119
imp 119 38534
imp 38536 89
imp 38535 38537
imp 38538 89
imp 38525 38539
imp 38513 38540
all 38541
all 38542
all 38543
spec 1721 549 4713
spec 38544 1802 38545
spec 38500 802 38546
spec 38457 5 38547
spec 38426 1 38548
mp 38396 38549 4713
mp 4106 38550 4713
mp 38380 4713 4713
intro 38552
intro 38553
mp 38382 38551 38554
intro 38555
dne 38556
= 14760 4108
= 128 8
imp 38559 1195
all 38560
spec 40 5 4713
spec 38561 1 38562
spec 38 183 38563
+ 5 313
= 1 38565
refl 4108
law 38567
subst 38566 4108 549 15784 38568
mp 28149 4713 4713
subst 15555 549 4108 38569 38570
mp 38558 38564 38571
mp 119 38557 38572
mp 38283 38378 38573
mp 38242 38274 38574
= 19612 1877
imp 38576 89
all 38577
imp 38578 89
= 19688 873
imp 38580 89
all 38581
imp 38582 89
= 19688 5
imp 38584 89
all 38585
imp 38586 89
imp 878 38587
imp 38583 38588
= 19720 17
imp 38590 89
all 38591
imp 38592 89
= 19720 5
imp 38594 89
all 38595
imp 38596 89
imp 123 38597
imp 38593 38598
all 38599
spec 140 2281 4713
spec 38600 593 38601
spec 38589 549 38602
= 19688 6
imp 38604 89
all 38605
imp 38606 89
imp 1882 38607
spec 190 591 4713
spec 38608 394 38609
mp 16256 38610 4713
mp 38579 38603 38611
subst 4662 549 15028 4713 27525
+ 593 394
= 38614 15028
= 1878 4203
imp 38616 89
spec 38617 394 4713
+ 1877 542
= 38619 1
= 1 4203
refl 15028
law 38622
subst 38621 15028 15408 15474 38623
+ 14236 394
+ 14238 1
= 38626 12868
spec 12642 394 12643
spec 38627 394 38628
= 38619 12647
refl 38614
law 38631
subst 38630 593 14236 14347 38632
subst 38620 38625 15408 38629 38633
subst 38620 15408 15028 38624 38634
mp 38615 38618 38635
intro 38636
subst 878 15028 549 38613 38637
mp 27823 38612 38638
mp 38233 38575 38639
= 17193 1877
imp 38641 89
all 38642
imp 38643 89
= 19612 873
imp 38645 89
all 38646
imp 38647 89
= 19612 5
imp 38649 89
all 38650
imp 38651 89
imp 878 38652
imp 38648 38653
= 19688 17
imp 38655 89
all 38656
imp 38657 89
imp 123 38587
imp 38658 38659
all 38660
spec 140 2045 4713
spec 38661 593 38662
spec 38654 549 38663
= 19612 6
imp 38665 89
all 38666
imp 38667 89
imp 824 38668
spec 190 313 4713
spec 38669 394 38670
mp 2764 38671 4713
mp 38644 38664 38672
mp 27823 38673 38638
mp 38229 38640 38674
subst 38223 313 14844 38225 38675
= 1 14324
= 14332 208
refl 14854
law 38679
subst 38678 14853 142 28620 38680
addS 142 0
law 38682
subst 38222 14854 591 38681 38683
refl 14849
law 38685
subst 38677 14849 591 38684 38686
subst 38223 14849 14872 15085 38687
refl 591
law 38689
subst 32338 591 14872 38688 38690
subst 38222 14872 591 38691 15085
subst 38222 591 14844 38676 38692
mp 38213 38221 38693
intro 38694
mp 1882 38695 15996
mp 22628 4713 38696
intro 38697
+ 593 591
s 38699
+ 38700 1
= 38701 38699
imp 38702 89
all 38703
imp 38704 89
+ 591 313
spec 196 38706 4713
= 2618 38699
imp 38708 89
all 38709
imp 38710 89
= 38701 720
imp 38712 89
all 38713
imp 38714 89
+ 1877 593
s 38716
+ 38717 1
= 38718 753
imp 38719 89
all 38720
imp 38721 89
= 38718 5
imp 38723 89
all 38724
imp 38725 89
imp 23515 38726
imp 38722 38727
+ 873 1877
s 38729
+ 38730 1
= 38731 17
imp 38732 89
all 38733
imp 38734 89
= 38731 5
imp 38736 89
all 38737
imp 38738 89
imp 123 38739
imp 38735 38740
all 38741
s 38706
spec 140 38743 4713
spec 38742 549 38744
spec 38728 38706 38745
+ 4203 1
= 38747 4203
imp 38748 89
all 38749
imp 38750 89
= 38701 4203
imp 38752 89
all 38753
imp 38754 89
= 38718 4195
imp 38756 89
all 38757
imp 38758 89
+ 4195 1
= 38760 5
imp 38761 89
all 38762
imp 38763 89
imp 38764 38726
imp 38759 38765
spec 38742 15028 38744
spec 38766 15028 38767
+ 38699 1
= 38769 4202
imp 38770 89
all 38771
imp 38772 89
+ 38716 1
= 38774 5
imp 38775 89
all 38776
imp 38777 89
= 38718 6
imp 38779 89
all 38780
imp 38781 89
imp 38778 38782
spec 190 38706 4713
spec 38783 15027 38784
= 38774 12904
imp 38786 89
all 38787
imp 38788 89
imp 824 38789
imp 16276 38790
= 874 720
imp 38792 89
all 38793
imp 38794 89
+ 873 17
+ 38796 1
= 38797 12600
imp 38798 89
all 38799
imp 38800 89
imp 123 38801
imp 38795 38802
all 38803
+ 3663 17
+ 38805 1
= 38806 150
imp 38807 89
all 38808
imp 38809 89
imp 123 38810
imp 16016 38811
all 38812
all 38813
spec 159 591 4713
spec 38814 394 38815
spec 38804 313 38816
spec 38791 394 38817
mp 16256 38818 4713
mp 2764 38819 4713
mp 38773 38785 38820
mp 38755 38768 38821
+ 15028 0
= 38823 15028
spec 38749 0 4713
+ 4203 0
= 38826 1
+ 15408 0
add0 15408
law 38829
= 38826 5308
refl 38823
law 38832
subst 38831 15028 15408 15474 38833
subst 38827 38828 15408 38830 38834
subst 38827 15408 15028 38624 38835
mp 38824 38825 38836
intro 38837
mp 38751 38822 38838
subst 38726 15028 549 38613 38839
mp 38715 38746 38840
= 38706 0
imp 38842 89
= 1858 38699
imp 38844 89
all 38845
imp 38846 89
= 854 5
imp 38848 89
all 38849
imp 38850 89
imp 207 23515
imp 38851 38852
spec 982 549 4713
spec 38853 38706 38854
+ 38716 15204
+ 0 854
= 38856 38857
imp 38858 89
all 38859
imp 38860 89
imp 38861 89
all 38862
imp 38863 89
+ 17 3697
+ 0 3774
= 38865 38866
imp 38867 89
all 38868
imp 38869 89
imp 38870 89
all 38871
imp 38872 89
imp 38873 38851
spec 1049 549 4713
spec 38874 38706 38875
* 720 38716
+ 38877 15204
* 720 0
+ 38879 854
= 38878 38880
imp 38881 89
all 38882
imp 38883 89
imp 38884 89
all 38885
imp 38886 89
* 17 38729
+ 38888 3697
* 17 0
+ 38890 3774
= 38889 38891
imp 38892 89
all 38893
imp 38894 89
imp 38895 89
all 38896
imp 38897 89
+ 38729 3697
= 38899 38866
imp 38900 89
all 38901
imp 38902 89
imp 38903 89
all 38904
imp 38905 89
imp 38898 38906
imp 38288 38907
+ 3663 873
* 17 38909
+ 38910 3455
= 38911 38314
imp 38912 89
all 38913
imp 38914 89
imp 38915 89
all 38916
imp 38917 89
+ 38909 3455
= 38919 38323
imp 38920 89
all 38921
imp 38922 89
imp 38923 89
all 38924
imp 38925 89
imp 38918 38926
imp 38311 38927
all 38928
spec 38357 38706 38358
spec 38929 0 38930
spec 38908 542 38931
mp 38286 38932 38377
* 753 38729
+ 38934 3697
= 38935 38244
imp 38936 89
all 38937
imp 38938 89
imp 38939 89
all 38940
imp 38941 89
* 542 0
* 549 0
= 1 38944
mul0 542
law 38946
refl 38943
law 38948
subst 38945 38943 0 38947 38949
+ 1802 802
* 542 38706
+ 17566 4095
= 38953 1
+ 16725 4202
+ 17076 38955
* 549 38699
= 1 38957
= 38957 1
+ 51 35946
+ 51 38960
* 542 38961
+ 142 394
+ 51 38963
+ 51 38964
* 549 38965
= 38966 1
+ 16725 542
+ 17076 38968
+ 542 38969
* 142 549
* 394 549
+ 38972 549
+ 38971 38973
+ 549 38974
= 38975 1
+ 542 38968
+ 17076 38977
+ 549 38973
+ 38971 38979
+ 38971 1
= 38980 38981
+ 38972 1
+ 549 38983
+ 38972 2446
= 38984 38985
spec 12581 16725 12582
spec 38986 542 38987
refl 38978
law 38989
subst 38982 38977 38955 38988 38990
+ 549 38981
+ 38971 2446
= 38992 38993
spec 12581 17076 12582
spec 38994 38968 38995
subst 38976 38978 38956 38991 38996
* 542 51
* 542 38960
+ 38998 38999
* 549 51
* 549 38964
+ 39001 39002
= 39003 1
+ 542 38999
+ 549 39002
= 39006 2446
= 39002 1
+ 17076 16725
+ 542 39009
+ 38971 38972
+ 549 39011
= 39012 1
+ 542 16725
+ 17076 39014
+ 549 38972
+ 38971 39016
= 39017 38981
spec 12932 16725 12933
refl 39015
law 39020
subst 39018 39014 38968 39019 39021
spec 38994 16725 38995
subst 39013 39015 38969 39022 39023
* 542 35946
+ 38998 39025
* 549 38963
+ 39001 39027
= 39028 1
+ 542 39025
+ 549 39027
= 39031 2446
= 39027 1
+ 16277 16511
+ 16294 16540
= 39035 1
+ 17076 16511
+ 38971 16540
= 39038 38981
* 1 549
= 800 39040
spec 66 542 4713
spec 39041 142 39042
refl 39037
law 39044
subst 39039 16511 16725 39043 39045
+ 1 16540
= 39035 39047
spec 39041 127 39042
refl 39034
law 39050
subst 39048 16277 17076 39049 39051
subst 39036 39037 39009 39046 39052
* 549 143
+ 16294 800
= 39054 39055
* 720 8
+ 3528 1858
= 39057 39058
all 39059
spec 74 542 4713
spec 39060 127 39061
spec 39056 142 39062
subst 39033 39034 39009 39053 39063
refl 39030
law 39065
subst 39032 39025 39009 39064 39066
+ 1 39027
= 39028 39068
spec 53 542 4713
refl 39026
law 39071
subst 39069 38998 542 39070 39072
subst 39029 39030 39010 39067 39073
* 549 246
+ 39001 800
= 39075 39076
spec 39060 51 39061
spec 39077 35946 39078
subst 39008 39026 39010 39074 39079
subst 39008 39010 38969 39024 39080
refl 39005
law 39082
subst 39007 38999 38969 39081 39083
+ 1 39002
= 39003 39085
refl 39000
law 39087
subst 39086 38998 542 39070 39088
subst 39004 39005 38970 39084 39089
spec 39077 38960 39078
subst 38967 39000 38970 39090 39091
subst 38967 38970 38956 38997 39092
= 38957 800
= 38699 1
+ 14872 14841
+ 14236 14872
= 39097 1
+ 142 14841
+ 51 39099
+ 394 14872
+ 51 39101
= 39102 246
= 39101 1
+ 51 2145
+ 51 12433
= 39106 246
spec 15083 127 15084
refl 39105
law 39109
subst 39107 2145 35946 39108 39110
spec 15074 127 15077
subst 39104 39105 38960 39111 39112
refl 39100
law 39114
subst 39103 39099 38960 39113 39115
+ 14236 1
= 39117 15073
spec 12642 142 12643
spec 39118 14841 39119
subst 39098 39100 38961 39116 39120
+ 14872 313
+ 14236 591
= 39123 39117
refl 39122
law 39125
subst 39124 313 14841 14867 39126
+ 1 591
= 38699 39128
refl 38706
law 39130
subst 39129 591 14872 38688 39131
subst 39095 39122 39096 39127 39132
subst 39095 39096 38961 39121 39133
refl 38952
law 39135
subst 39094 38706 38961 39134 39136
subst 38959 38962 38956 39093 39137
subst 38958 38952 38956 39138 39136
+ 17076 542
+ 38968 39140
+ 38971 549
+ 38973 39142
= 39143 1
+ 17076 4202
+ 16725 39145
+ 38972 38981
+ 38971 38983
= 39147 39148
* 542 720
+ 39150 8
+ 39150 1
+ 5 39152
= 39151 39153
all 39154
spec 34 16725 4713
spec 39155 17076 39156
spec 39149 4202 39157
+ 542 39140
+ 16725 39159
+ 549 39142
+ 38972 39161
= 39162 38983
spec 38994 542 38995
refl 39160
law 39165
subst 39163 39159 39145 39164 39166
+ 38973 1
= 39168 38985
+ 39150 5
+ 39170 1
= 39171 39151
all 39172
spec 23 16725 4713
spec 39173 542 39174
spec 39169 39140 39175
subst 39144 39160 39146 39167 39176
subst 39144 39146 38956 39158 39177
+ 38968 802
+ 38973 4095
= 39180 39168
= 4095 1
* 542 14841
* 549 14872
= 39184 1
+ 542 17076
spec 12932 17076 12933
+ 38998 16277
+ 39001 16294
= 39189 1
+ 542 16277
+ 549 16294
= 39192 2446
refl 39191
law 39194
subst 39193 16277 17076 39049 39195
+ 1 16294
= 39189 39197
refl 39188
law 39199
subst 39198 38998 542 39070 39200
subst 39190 39191 39186 39196 39201
spec 39077 127 39078
subst 39185 39188 39186 39202 39203
subst 39185 39186 39140 39187 39204
= 4095 800
subst 39206 313 14841 14867 14922
subst 39182 39183 39140 39205 39207
refl 39179
law 39209
subst 39181 802 39140 39208 39210
+ 1 4095
= 38953 39212
= 17566 1
* 542 14872
* 549 14236
= 39216 1
+ 38998 16511
+ 39001 16540
= 39219 1
+ 542 16511
+ 549 16540
= 39222 2446
refl 39221
law 39224
subst 39223 16511 16725 39043 39225
= 39219 39047
refl 39218
law 39228
subst 39227 38998 542 39070 39229
subst 39220 39221 39014 39226 39230
spec 39077 142 39078
subst 39217 39218 39014 39231 39232
subst 39217 39014 38968 39019 39233
= 17566 800
refl 1802
law 39236
subst 39235 591 14872 38688 39237
subst 39214 39215 38968 39234 39238
refl 38951
law 39240
subst 39213 1802 38968 39239 39241
subst 38954 39179 39141 39211 39242
subst 38954 39141 38956 39178 39243
subst 38954 38956 38952 39139 39244
+ 1541 15204
= 39246 38857
imp 39247 89
all 39248
imp 39249 89
imp 39250 89
all 39251
imp 39252 89
+ 18033 14676
+ 39254 15204
+ 1541 854
= 39255 39256
imp 39257 89
all 39258
imp 39259 89
imp 39260 89
all 39261
imp 39262 89
+ 18196 14799
+ 39264 3697
+ 2145 3774
= 39265 39266
imp 39267 89
all 39268
imp 39269 89
imp 39270 89
all 39271
imp 39272 89
+ 2145 3697
= 39274 38244
imp 39275 89
all 39276
imp 39277 89
imp 39278 89
all 39279
imp 39280 89
= 39265 38244
imp 39282 89
all 39283
imp 39284 89
imp 39285 89
all 39286
imp 39287 89
imp 39281 39288
imp 39273 39289
+ 38440 15210
+ 39291 3455
= 39292 38323
imp 39293 89
all 39294
imp 39295 89
imp 39296 89
all 39297
imp 39298 89
= 39292 38260
imp 39300 89
all 39301
imp 39302 89
imp 39303 89
all 39304
imp 39305 89
imp 38267 39306
imp 39299 39307
all 39308
+ 127 21039
+ 17 4614
= 39310 39311
imp 39312 89
all 39313
imp 39314 89
imp 39315 89
all 39316
imp 39317 89
= 38345 39311
imp 39319 89
all 39320
imp 39321 89
imp 39322 89
all 39323
imp 39324 89
imp 39318 39325
imp 38353 39326
all 39327
all 39328
spec 1082 549 4713
spec 39329 38951 39330
spec 39309 8 39331
spec 39290 0 39332
+ 14676 15204
= 39334 16579
imp 39335 89
all 39336
imp 39337 89
imp 39338 89
all 39339
imp 39340 89
= 38275 16570
imp 39342 89
all 39343
imp 39344 89
imp 39345 89
all 39346
imp 39347 89
+ 142 3774
= 38411 39349
imp 39350 89
all 39351
imp 39352 89
imp 39353 89
all 39354
imp 39355 89
+ 14799 3697
= 39357 38244
imp 39358 89
all 39359
imp 39360 89
imp 39361 89
all 39362
imp 39363 89
+ 148 3774
= 39265 39365
imp 39366 89
all 39367
imp 39368 89
imp 39369 89
all 39370
imp 39371 89
imp 39364 39372
imp 39356 39373
+ 394 3892
= 38441 39375
imp 39376 89
all 39377
imp 39378 89
imp 39379 89
all 39380
imp 39381 89
+ 38440 127
+ 39383 3455
+ 4524 3892
= 39384 39385
imp 39386 89
all 39387
imp 39388 89
imp 39389 89
all 39390
imp 39391 89
imp 38267 39392
imp 39382 39393
all 39394
+ 20211 127
+ 39396 21039
+ 148 4614
= 39397 39398
imp 39399 89
all 39400
imp 39401 89
imp 39402 89
all 39403
imp 39404 89
imp 39318 39405
imp 38491 39406
all 39407
all 39408
+ 127 21148
+ 17 4221
= 39410 39411
imp 39412 89
all 39413
imp 39414 89
imp 39415 89
all 39416
imp 39417 89
+ 1746 21148
+ 148 4221
= 39419 39420
imp 39421 89
all 39422
imp 39423 89
imp 39424 89
all 39425
imp 39426 89
imp 39418 39427
imp 38534 39428
all 39429
all 39430
all 39431
spec 1761 549 4713
spec 39432 1802 39433
spec 39409 5 39434
spec 39395 802 39435
spec 39374 1 39436
+ 18033 854
= 16578 39438
imp 39439 89
all 39440
imp 39441 89
imp 39442 89
all 39443
imp 39444 89
+ 142 3697
= 39446 38244
imp 39447 89
all 39448
imp 39449 89
imp 39450 89
all 39451
imp 39452 89
= 38865 39349
imp 39454 89
all 39455
imp 39456 89
imp 39457 89
all 39458
imp 39459 89
imp 39453 39460
+ 17 3455
= 39462 38323
imp 39463 89
all 39464
imp 39465 89
imp 39466 89
all 39467
imp 39468 89
imp 38267 39469
all 39470
spec 1106 549 4713
spec 39471 5 39472
spec 39461 1802 39473
+ 18196 3774
= 38865 39475
imp 39476 89
all 39477
imp 39478 89
imp 39479 89
all 39480
imp 39481 89
imp 18044 39482
imp 939 18194
= 942 18196
imp 39485 89
all 39486
imp 39487 89
imp 39488 89
imp 409 39489
imp 39490 89
imp 255 39491
imp 39492 89
imp 39484 39493
imp 39494 89
+ 38440 268
= 1039 39496
imp 39497 89
all 39498
imp 39499 89
imp 39500 89
all 39501
imp 39502 89
imp 39495 39503
all 39504
spec 1231 1802 4713
spec 39505 549 39506
spec 39483 5 39507
mp 38396 39508 4713
mp 39445 39474 39509
mp 39348 39437 39510
+ 17 15204
= 39512 38276
imp 39513 89
all 39514
imp 39515 89
imp 39516 89
all 39517
imp 39518 89
+ 127 3697
= 39520 38244
imp 39521 89
all 39522
imp 39523 89
imp 39524 89
all 39525
imp 39526 89
+ 127 3774
= 38865 39528
imp 39529 89
all 39530
imp 39531 89
imp 39532 89
all 39533
imp 39534 89
imp 39527 39535
spec 39471 1 39472
spec 39536 802 39537
= 38865 38412
imp 39539 89
all 39540
imp 39541 89
imp 39542 89
all 39543
imp 39544 89
imp 14687 39545
imp 939 15191
= 942 14799
imp 39548 89
all 39549
imp 39550 89
imp 39551 89
imp 409 39552
imp 39553 89
imp 255 39554
imp 39555 89
imp 39547 39556
imp 39557 89
+ 15210 268
= 1039 39559
imp 39560 89
all 39561
imp 39562 89
imp 39563 89
all 39564
imp 39565 89
imp 39558 39566
all 39567
spec 1231 802 4713
spec 39568 549 39569
spec 39546 1 39570
mp 4106 39571 4713
mp 39519 39538 39572
mp 39341 39511 39573
mp 39263 39333 39574
= 1 18
= 18 1
= 25 4141
subst 967 1 183 16166 10100
subst 39578 183 1 39579 15575
subst 39577 14760 549 38570 39580
subst 39576 8 549 39581 21365
spec 1771 549 4713
subst 38873 549 8 39582 39583
mp 39253 39575 39584
subst 38873 38951 38952 39245 39585
subst 38942 0 38943 38950 39586
mp 38887 38933 39587
mp 38864 38876 39588
mp 38847 38855 39589
= 246 0
imp 39591 89
all 39592
imp 39593 89
spec 196 0 4713
= 38769 0
imp 39596 89
all 39597
imp 39598 89
= 246 38699
imp 39600 89
all 39601
imp 39602 89
= 246 38716
imp 39604 89
all 39605
imp 39606 89
imp 38778 259
imp 39607 39608
spec 34003 38706 34004
spec 39609 0 39610
= 820 38699
imp 39612 89
all 39613
imp 39614 89
= 246 593
imp 39616 89
all 39617
imp 39618 89
imp 1882 259
imp 19831 39620
spec 34003 591 34004
spec 39621 38706 39622
spec 250 142 4713
mp 39619 39623 39624
= 38706 38706
spec 39613 313 4713
mp 39626 39627 39131
intro 39628
mp 39615 39625 39629
mp 39603 39611 39630
imp 39095 38778
spec 125 38706 4713
spec 39632 0 39633
mp 38842 39634 4713
mp 39599 39631 39635
mp 39594 39595 39636
intro 39637
mp 38843 39590 39638
mp 38711 38841 39639
mp 38705 38707 39640
intro 39641
dne 39642
mp 22628 4713 39643
intro 39644
mp 14718 38698 39645
intro 39646
dne 39647
intro 39648
imp 302 453
spec 589 5 4713
spec 39650 394 39651
mp 38212 39652 4713
mp 28149 39649 39653
mp 22628 4713 39654
intro 39655
= 13 38565
mp 38211 4713 4713
subst 940 5 183 39658 6639
+ 313 5
= 39660 1
= 38565 1
+ 1 15521
spec 14250 17 14252
= 38565 8
subst 39665 183 15521 15573 38568
subst 39662 39663 12650 39664 39666
subst 38566 4108 12650 39667 38568
+ 15521 1
+ 14841 5
= 39670 1
spec 15609 1 15610
subst 39671 12747 12650 12756 39672
= 39660 13
refl 184
law 39675
subst 39674 183 15521 15573 39676
subst 39661 39669 12650 39673 39677
subst 39661 12650 4108 39668 39678
subst 39657 183 5 39659 39679
subst 39577 4108 549 15784 39680
subst 39576 8 549 39681 21365
subst 38873 549 8 39682 39583
mp 39253 39575 39683
subst 38873 38951 38952 39245 39684
subst 38942 0 38943 38950 39685
mp 38887 38933 39686
mp 38864 38876 39687
mp 38847 38855 39688
mp 38843 39689 39638
mp 38711 38841 39690
mp 38705 38707 39691
intro 39692
dne 39693
intro 39694
mp 1882 39695 15996
mp 22628 4713 39696
intro 39697
subst 1196 183 1 39579 39658
mp 119 38557 39699
mp 38283 38378 39700
mp 38242 38274 39701
mp 38233 39702 38639
mp 38229 39703 38674
subst 38223 313 14844 38225 39704
subst 38222 591 14844 39705 38692
mp 38213 38221 39706
mp 22628 4713 39707
intro 39708
mp 14718 39698 39709
intro 39710
dne 39711
mp 22628 4713 39712
intro 39713
mp 38212 39656 39714
intro 39715
dne 39716
intro 39717
mp 4110 39718 16182
intro 39719
mp 4107 39720 16190
intro 39721
mp 4113 39722 16198
intro 39723
mp 4106 39724 16205
intro 39725
mp 4116 39726 4713
mp 22628 4713 39727
intro 39728
gen 39729
mp 4118 4713 39730
intro 39731
dne 39732
intro 39733
mp 827 4713 4713
intro 39735
intro 39736
mp 829 4713 39737
intro 39738
dne 39739
mp 827 39734 39740
intro 39741
mp 819 4713 4713
intro 39743
intro 39744
mp 829 4713 39745
intro 39746
dne 39747
mp 819 39742 39748
intro 39749
mp 830 4713 4713
intro 39751
intro 39752
mp 1814 4713 39753
intro 39754
dne 39755
mp 830 39750 39756
intro 39757
mp 1813 4713 4713
intro 39759
intro 39760
mp 1814 4713 39761
intro 39762
dne 39763
mp 1813 39758 39764
intro 39765
mp 1815 39766 4713
mp 16239 4713 39767
intro 39768
gen 39769
mp 1817 4713 39770
intro 39771
dne 39772
intro 39773
intro 39774
intro 39775
intro 39776
intro 39777
intro 39778
intro 39779
gen 39780
gen 39781
gen 39782
gen 39783
gen 39784
gen 39785
mp 1831 38207 39786
intro 39787
* 5 0
+ 5 39789
+ 0 59
= 39790 39791
imp 39792 89
all 39793
imp 39794 89
spec 1769 0 4713
+ 1 9251
+ 0 52
= 39797 39798
spec 39793 51 4713
= 39790 1
* 5 51
+ 0 39802
= 1 39803
= 39803 1
spec 3 1 4713
= 39803 2
spec 53 1 4713
refl 39798
law 39809
subst 39807 52 1 39808 39810
subst 39805 2 1 39806 39811
subst 39804 39798 1 39812 39810
= 39790 8
mul0 1
law 39815
refl 39797
law 39817
subst 39814 9251 0 39816 39818
subst 39801 5308 1 6642 39819
subst 39801 1 39798 39813 39820
mp 39799 39800 39821
intro 39822
mp 39795 39796 39823
intro 39824
gen 39825
mp 1772 39788 39826
intro 39827
= 35927 1748
imp 39829 89
all 39830
imp 39831 89
imp 39832 89
all 39833
imp 39834 89
+ 2145 1469
= 1747 39836
imp 39837 89
all 39838
imp 39839 89
imp 39840 89
all 39841
imp 39842 89
+ 28846 4121
+ 12433 800
= 39844 39845
imp 39846 89
all 39847
imp 39848 89
imp 39849 89
all 39850
imp 39851 89
+ 12433 4121
= 39853 16523
imp 39854 89
all 39855
imp 39856 89
imp 39857 89
all 39858
imp 39859 89
= 39844 16523
imp 39861 89
all 39862
imp 39863 89
imp 39864 89
all 39865
imp 39866 89
imp 39860 39867
imp 39852 39868
+ 12585 3528
= 39870 16542
imp 39871 89
all 39872
imp 39873 89
imp 39874 89
all 39875
imp 39876 89
= 39870 16551
imp 39878 89
all 39879
imp 39880 89
imp 39881 89
all 39882
imp 39883 89
imp 16558 39884
imp 39877 39885
all 39886
spec 16597 150 16598
spec 39887 18 39888
spec 39869 25 39889
+ 542 17
+ 39891 4121
+ 4524 800
= 39892 39893
imp 39894 89
all 39895
imp 39896 89
imp 39897 89
all 39898
imp 39899 89
imp 16610 39900
+ 12431 3528
+ 1541 1858
= 39902 39903
imp 39904 89
all 39905
imp 39906 89
imp 39907 89
all 39908
imp 39909 89
imp 16629 39910
all 39911
+ 148 15204
= 39913 39256
imp 39914 89
all 39915
imp 39916 89
imp 39917 89
all 39918
imp 39919 89
imp 16577 39920
all 39921
all 39922
spec 1735 142 4713
spec 39923 127 39924
spec 39912 17 39925
spec 39901 5 39926
mp 1710 39927 4713
mp 39843 39890 39928
+ 1520 4121
+ 1522 800
= 39930 39931
imp 39932 89
all 39933
imp 39934 89
imp 39935 89
all 39936
imp 39937 89
imp 16668 39938
+ 17 394
+ 39940 3528
+ 1522 1858
= 39941 39942
imp 39943 89
all 39944
imp 39945 89
imp 39946 89
all 39947
imp 39948 89
imp 16686 39949
all 39950
+ 1520 15204
+ 1522 854
= 39952 39953
imp 39954 89
all 39955
imp 39956 89
imp 39957 89
all 39958
imp 39959 89
imp 16577 39960
all 39961
all 39962
spec 1539 142 4713
spec 39963 5 39964
spec 39951 1 39965
spec 39939 17 39966
mp 1745 39967 4713
mp 39835 39929 39968
intro 39969
intro 39970
gen 39971
gen 39972
gen 39973
gen 39974
gen 39975
mp 1762 39828 39976
intro 39977
= 35925 39836
imp 39979 89
all 39980
imp 39981 89
spec 39850 5 4713
spec 39980 1 4713
+ 1052 17
+ 16751 127
= 39986 1
+ 1054 17
+ 16755 127
= 39989 1
= 1 35927
subst 39991 1724 35929 35975 35972
+ 16830 17
+ 16832 127
= 39994 1
+ 15058 1541
+ 16787 2145
= 39997 16870
refl 39996
law 39999
subst 39998 1541 1522 35970 40000
+ 16832 1
+ 16787 143
= 40002 40003
+ 17096 1
+ 17095 8
= 40005 40006
all 40007
spec 23 15058 4713
spec 40008 127 40009
spec 40004 17 40010
subst 39995 39996 35929 40001 40011
= 39989 12750
refl 39988
law 40014
subst 40013 1054 16830 16890 40015
subst 39990 39993 35929 40012 40016
subst 39990 35929 1724 39992 40017
= 39986 12750
refl 39985
law 40020
subst 40019 1052 1054 4713 40021
subst 39987 39988 1724 40018 40022
= 1 39986
+ 16905 17
+ 16908 127
= 40026 1
+ 16904 148
+ 16907 1746
= 40029 16945
refl 40028
law 40031
subst 40030 148 1520 30304 40032
+ 16908 1
+ 16907 2405
= 40034 40035
+ 17148 1
+ 17147 8
= 40037 40038
all 40039
spec 23 16904 4713
spec 40040 142 40041
spec 40036 17 40042
subst 40027 40028 35978 40033 40043
subst 40019 1052 16905 16960 40021
subst 39987 40025 35978 40044 40045
subst 40024 39985 35978 40046 40021
subst 35926 35978 39985 40047 36015
subst 35926 39985 1724 40023 40048
mp 1725 39984 40049
intro 40050
mp 39982 39983 40051
intro 40052
mp 39852 4713 40053
intro 40054
gen 40055
mp 1057 4713 40056
intro 40057
dne 40058
mp 39843 4713 40059
intro 40060
gen 40061
mp 1060 4713 40062
intro 40063
dne 40064
intro 40065
gen 40066
gen 40067
gen 40068
gen 40069
mp 1736 39978 40070
intro 40071
imp 1412 89
= 16660 16523
imp 40074 89
all 40075
imp 40076 89
imp 40077 89
all 40078
imp 40079 89
imp 1468 1196
imp 1905 40081
imp 40080 40082
imp 799 119
imp 2863 40084
imp 16558 40085
all 40086
spec 1582 142 4713
spec 40087 5 40088
spec 40083 1 40089
= 1702 1738
imp 40091 89
all 40092
imp 40093 89
imp 40094 89
all 40095
imp 40096 89
+ 394 1469
= 1737 40098
imp 40099 89
all 40100
imp 40101 89
imp 40102 89
all 40103
imp 40104 89
+ 542 800
= 16660 40106
imp 40107 89
all 40108
imp 40109 89
imp 40110 89
all 40111
imp 40112 89
= 16602 16523
imp 40114 89
all 40115
imp 40116 89
imp 40117 89
all 40118
imp 40119 89
imp 40120 40080
imp 40113 40121
= 16679 16551
imp 40123 89
all 40124
imp 40125 89
imp 40126 89
all 40127
imp 40128 89
imp 16558 40129
imp 16686 40130
all 40131
spec 16597 5 16598
spec 40132 127 40133
spec 40122 1 40134
imp 1458 1447
= 1470 394
imp 40137 89
all 40138
imp 40139 89
imp 40140 89
imp 1468 40141
imp 40142 89
imp 1464 40143
imp 40144 89
imp 40136 40145
imp 40146 89
+ 17 4121
= 40148 40106
imp 40149 89
all 40150
imp 40151 89
imp 40152 89
all 40153
imp 40154 89
imp 40147 40155
imp 939 1397
= 942 542
imp 40158 89
all 40159
imp 40160 89
imp 40161 89
imp 409 40162
imp 40163 89
imp 255 40164
imp 40165 89
imp 40157 40166
imp 40167 89
+ 549 268
= 1039 40169
imp 40170 89
all 40171
imp 40172 89
imp 40173 89
all 40174
imp 40175 89
imp 40168 40176
all 40177
spec 1231 127 4713
spec 40178 142 40179
spec 40156 5 40180
mp 1689 40181 4713
mp 40105 40135 40182
= 16755 1738
imp 40184 89
all 40185
imp 40186 89
imp 40187 89
all 40188
imp 40189 89
+ 394 4121
= 40191 16523
imp 40192 89
all 40193
imp 40194 89
imp 40195 89
all 40196
imp 40197 89
imp 40198 40120
imp 16610 40199
= 16622 16551
imp 40201 89
all 40202
imp 40203 89
imp 40204 89
all 40205
imp 40206 89
imp 16558 40207
imp 16629 40208
all 40209
spec 16597 127 16598
spec 40210 17 40211
spec 40200 1 40212
mp 1710 40213 4713
+ 17 1599
= 40215 1703
imp 40216 89
all 40217
imp 40218 89
imp 40219 89
all 40220
imp 40221 89
+ 127 4121
= 40223 16523
imp 40224 89
all 40225
imp 40226 89
imp 40227 89
all 40228
imp 40229 89
= 40148 16661
imp 40231 89
all 40232
imp 40233 89
imp 40234 89
all 40235
imp 40236 89
imp 40230 40237
+ 17 3528
= 40239 16542
imp 40240 89
all 40241
imp 40242 89
imp 40243 89
all 40244
imp 40245 89
imp 16558 40246
all 40247
spec 1106 142 4713
spec 40248 1 40249
spec 40238 17 40250
imp 1458 920
= 1470 142
imp 40253 89
all 40254
imp 40255 89
imp 40256 89
imp 1468 40257
imp 40258 89
imp 1464 40259
imp 40260 89
imp 40252 40261
imp 40262 89
= 40148 16603
imp 40264 89
all 40265
imp 40266 89
imp 40267 89
all 40268
imp 40269 89
imp 40263 40270
imp 939 1447
= 942 394
imp 40273 89
all 40274
imp 40275 89
imp 40276 89
imp 409 40277
imp 40278 89
imp 255 40279
imp 40280 89
imp 40272 40281
imp 40282 89
+ 542 268
= 1039 40284
imp 40285 89
all 40286
imp 40287 89
imp 40288 89
all 40289
imp 40290 89
imp 40283 40291
all 40292
spec 1231 17 4713
spec 40293 142 40294
spec 40271 1 40295
mp 1701 40296 4713
mp 40222 40251 40297
mp 40190 40214 40298
mp 40097 40183 40299
mp 1745 40090 40300
mp 1686 4713 4713
intro 40302
intro 40303
mp 1688 4713 40304
intro 40305
dne 40306
= 0 142
imp 40308 89
= 2 394
imp 40310 89
all 40311
imp 40312 89
spec 16402 142 16403
spec 112 142 4713
mp 40313 40314 40315
subst 206 0 142 4713 16408
mp 1412 4713 40317
intro 40318
mp 40309 40316 40319
mp 1419 40307 40320
mp 541 4713 4713
intro 40322
intro 40323
mp 1684 40321 40324
intro 40325
dne 40326
mp 541 40301 40327
mp 1698 4713 4713
intro 40329
intro 40330
mp 1700 4713 40331
intro 40332
dne 40333
mp 1419 40334 40320
mp 1696 40335 23768
intro 40336
dne 40337
mp 1189 40328 40338
mp 119 4713 40339
intro 40340
mp 1690 4713 4713
intro 40342
intro 40343
mp 1700 4713 40344
intro 40345
dne 40346
mp 1412 40347 4713
subst 967 1 17 40348 10100
+ 394 1659
+ 142 48
= 40350 40351
imp 40352 89
all 40353
imp 40354 89
imp 40355 89
all 40356
imp 40357 89
imp 40358 16239
imp 16239 40358
imp 40360 89
imp 40359 40361
+ 542 1659
= 40363 1661
imp 40364 89
all 40365
imp 40366 89
imp 40367 89
all 40368
imp 40369 89
imp 40370 9718
imp 9718 40370
imp 40372 89
imp 40371 40373
imp 40374 89
spec 1674 127 4713
spec 40375 17 40376
mp 40359 4713 4713
intro 40378
intro 40379
mp 40362 40377 40380
intro 40381
dne 40382
+ 542 69
+ 394 70
= 40384 40385
imp 40386 89
all 40387
imp 40388 89
imp 40389 89
all 40390
imp 40391 89
subst 40392 142 0 4713 4713
mp 40358 40383 40393
subst 9718 17 1 40349 40394
mp 1677 4713 4713
intro 40396
intro 40397
mp 1688 4713 40398
intro 40399
dne 40400
mp 1412 40401 4713
subst 1196 127 1 40395 40402
mp 119 4713 40403
intro 40404
mp 40073 40341 40405
intro 40406
dne 40407
intro 40408
mp 1711 4713 40409
= 1737 1703
imp 40411 89
all 40412
imp 40413 89
imp 40414 89
all 40415
imp 40416 89
+ 127 1469
= 1702 40418
imp 40419 89
all 40420
imp 40421 89
imp 40422 89
all 40423
imp 40424 89
+ 142 800
= 16602 40426
imp 40427 89
all 40428
imp 40429 89
imp 40430 89
all 40431
imp 40432 89
imp 40080 40120
imp 40433 40434
spec 40210 5 40211
spec 40435 17 40436
= 40148 40426
imp 40438 89
all 40439
imp 40440 89
imp 40441 89
all 40442
imp 40443 89
imp 40080 40444
spec 40248 5 40249
spec 40445 127 40446
mp 40105 40447 40182
mp 40425 40437 40448
subst 40270 1 5 34068 40297
mp 40417 40449 40450
intro 40451
mp 1712 40410 40452
intro 40453
intro 40454
intro 40455
gen 40456
gen 40457
gen 40458
gen 40459
gen 40460
mp 1722 40072 40461
intro 40462
* 0 17
+ 142 40464
= 40465 1
= 1660 1
= 1660 128
spec 49 1 4713
refl 1661
law 40470
subst 40468 48 0 40469 40471
subst 40467 5189 17 15563 40472
subst 40466 1661 17 40473 4713
= 1 40465
= 40465 143
spec 49 5 4713
refl 1660
law 40478
subst 40476 1659 0 40477 40479
subst 40466 5250 127 14857 40480
subst 40475 1660 127 40481 40479
subst 9718 1660 17 40474 40482
mp 16239 4713 40483
intro 40484
gen 40485
mp 1664 4713 40486
intro 40487
dne 40488
mp 37 4713 40489
intro 40490
gen 40491
mp 1667 4713 40492
intro 40493
dne 40494
intro 40495
mp 1669 4713 40496
+ 142 1659
= 40498 1661
imp 40499 89
all 40500
imp 40501 89
imp 40502 89
all 40503
imp 40504 89
+ 17 1659
= 40506 1661
imp 40507 89
all 40508
imp 40509 89
imp 40510 89
all 40511
imp 40512 89
spec 1657 0 4713
spec 40513 5 40514
subst 40505 5 1 4713 40515
intro 40516
mp 1670 40497 40517
intro 40518
gen 40519
gen 40520
mp 1675 40463 40521
intro 40522
+ 5 38890
+ 5 70
= 40524 40525
imp 40526 89
all 40527
imp 40528 89
spec 1654 0 4713
+ 1 39789
= 40531 40531
spec 40527 0 4713
refl 40531
law 40534
mp 40532 40533 40535
intro 40536
mp 40529 40530 40537
intro 40538
gen 40539
gen 40540
mp 1658 40523 40541
intro 40542
= 1053 69
imp 40544 89
all 40545
imp 40546 89
= 1053 5
imp 40548 89
all 40549
imp 40550 89
imp 40547 40551
all 40552
+ 17076 4121
+ 1598 800
= 40554 40555
imp 40556 89
all 40557
imp 40558 89
imp 40559 89
all 40560
imp 40561 89
= 800 163
imp 40563 89
all 40564
imp 40565 89
imp 40566 979
all 40567
imp 40568 40392
imp 40562 40569
all 40570
+ 17147 3528
+ 1601 1858
= 40572 40573
imp 40574 89
all 40575
imp 40576 89
imp 40577 89
all 40578
imp 40579 89
= 1858 163
imp 40581 89
all 40582
imp 40583 89
imp 40584 979
all 40585
+ 549 69
= 40587 1617
imp 40588 89
all 40589
imp 40590 89
imp 40591 89
all 40592
imp 40593 89
imp 40586 40594
imp 40580 40595
all 40596
all 40597
+ 1598 15204
+ 1601 854
= 40599 40600
imp 40601 89
all 40602
imp 40603 89
imp 40604 89
all 40605
imp 40606 89
= 854 163
imp 40608 89
all 40609
imp 40610 89
imp 40611 979
all 40612
imp 40613 1624
imp 40607 40614
all 40615
all 40616
all 40617
spec 1630 127 4713
spec 40618 17 40619
spec 40598 5 40620
spec 40571 1 40621
spec 1626 127 40622
mp 1642 40623 4713
= 1053 16918
imp 40625 89
all 40626
imp 40627 89
imp 40628 40551
imp 40551 40628
imp 40630 89
imp 40629 40631
imp 1306 1365
all 40633
imp 1330 298
imp 298 1330
imp 40636 89
imp 40635 40637
imp 40638 89
imp 1383 40639
spec 1379 1 4713
spec 1378 5 40641
spec 40640 142 40642
mp 40634 40643 4713
mp 40629 4713 4713
intro 40645
intro 40646
mp 40632 40644 40647
intro 40648
dne 40649
= 1469 5
imp 40651 89
all 40652
imp 40653 89
= 70 16772
spec 66 5 4713
spec 40655 1 40656
subst 40654 59 64 40657 4713
mp 40628 40650 40658
intro 40659
gen 40660
mp 40553 40624 40661
intro 40662
intro 40663
gen 40664
gen 40665
gen 40666
gen 40667
mp 1648 40543 40668
intro 40669
imp 147 89
+ 142 69
= 40672 40385
imp 40673 89
all 40674
imp 40675 89
imp 40676 89
all 40677
imp 40678 89
+ 394 163
= 40680 1649
imp 40681 89
all 40682
imp 40683 89
imp 40684 89
all 40685
imp 40686 89
+ 394 268
= 1039 40688
imp 40689 89
all 40690
imp 40691 89
imp 40692 89
all 40693
imp 40694 89
imp 40687 40695
spec 1106 1 4713
spec 1105 17 40697
spec 40696 127 40698
= 128 142
imp 40700 89
all 40701
imp 28680 89
imp 40703 817
spec 221 127 4713
spec 40704 17 40705
mp 40671 40706 4713
= 40680 40284
imp 40708 89
all 40709
imp 40710 89
imp 40711 89
all 40712
imp 40713 89
imp 40714 979
imp 979 40714
imp 40716 89
imp 40715 40717
+ 542 1084
+ 549 1086
= 40719 40720
imp 40721 89
all 40722
imp 40723 89
imp 40724 89
all 40725
imp 40726 89
imp 40727 1028
imp 1028 40727
imp 40729 89
imp 40728 40730
imp 40731 89
imp 31971 40732
+ 549 1051
= 40734 1054
imp 40735 89
all 40736
imp 40737 89
imp 40738 89
all 40739
imp 40740 89
imp 40741 1587
imp 1587 40741
imp 40743 89
imp 40742 40744
imp 40745 89
imp 28677 40746
all 40747
= 16755 40418
imp 40749 89
all 40750
imp 40751 89
imp 40752 89
all 40753
imp 40754 89
imp 40755 40551
imp 40551 40755
imp 40757 89
imp 40756 40758
imp 40759 89
imp 120 40760
all 40761
all 40762
spec 1596 5 4713
spec 40763 127 40764
spec 40748 142 40765
spec 40733 1 40766
mp 40700 40767 4713
mp 40716 4713 4713
intro 40769
intro 40770
mp 40718 40768 40771
intro 40772
dne 40773
= 800 1084
imp 40775 89
all 40776
imp 40777 89
imp 40778 1028
spec 40779 1 4713
+ 16727 4121
+ 16725 800
= 40781 40782
imp 40783 89
all 40784
imp 40785 89
imp 40786 89
all 40787
imp 40788 89
imp 40789 1613
imp 1613 40789
imp 40791 89
imp 40790 40792
+ 1326 70
= 40794 1321
= 16765 1598
* 394 542
+ 40797 3528
+ 38972 1858
= 40798 40799
imp 40800 89
all 40801
imp 40802 89
imp 40803 89
all 40804
imp 40805 89
= 800 5
imp 40807 89
all 40808
imp 40809 89
imp 40806 40810
imp 40810 40806
imp 40812 89
imp 40811 40813
imp 40814 89
imp 40796 40815
+ 16727 1
= 40817 5
* 542 549
+ 40819 15204
= 40820 16570
imp 40821 89
all 40822
imp 40823 89
imp 40824 89
all 40825
imp 40826 89
= 1858 5
imp 40828 89
all 40829
imp 40830 89
imp 40827 40831
imp 40831 40827
imp 40833 89
imp 40832 40834
imp 40835 89
imp 40818 40836
all 40837
= 39446 39528
imp 40839 89
all 40840
imp 40841 89
imp 40842 89
all 40843
imp 40844 89
imp 40845 38851
imp 38851 40845
imp 40847 89
imp 40846 40848
imp 40849 89
imp 120 40850
all 40851
all 40852
spec 1596 394 4713
spec 40853 1326 40854
spec 40838 1321 40855
spec 40816 70 40856
+ 1601 163
= 40858 1
* 17 128
* 127 12615
= 40861 268
refl 40860
law 40863
subst 40862 128 142 4713 40864
+ 16772 1326
= 1 40861
= 40861 1
* 17 12750
+ 5 142
* 127 40870
= 40871 1
+ 70 1326
+ 163 1601
= 40874 16766
refl 40873
law 40876
subst 40875 70 16772 16820 40877
* 127 8
+ 163 268
= 40879 40880
spec 16877 1 16878
spec 40881 127 40882
subst 40872 40873 40866 40878 40883
spec 14846 1 14847
subst 40862 128 12750 40885 40864
subst 40868 40869 40866 40884 40886
subst 40867 40860 40866 40887 40864
+ 1326 16772
spec 16767 16772 16768
= 40858 16765
refl 40794
law 40892
subst 40891 70 16772 16820 40893
subst 40859 40889 40866 40890 40894
subst 40859 40866 40860 40888 40895
subst 40859 40860 1321 40865 40896
mp 40795 40857 40897
mp 40790 4713 4713
intro 40899
intro 40900
mp 40793 40898 40901
intro 40902
dne 40903
+ 38972 3528
= 40905 16551
imp 40906 89
all 40907
imp 40908 89
imp 40909 89
all 40910
imp 40911 89
= 40239 40799
imp 40913 89
all 40914
imp 40915 89
imp 40916 89
all 40917
imp 40918 89
imp 40912 40919
= 39512 16570
imp 40921 89
all 40922
imp 40923 89
imp 40924 89
all 40925
imp 40926 89
imp 16586 40927
all 40928
spec 1106 394 4713
spec 40929 1321 40930
spec 40920 1326 40931
mp 16735 40932 4713
mp 40789 40904 40933
mp 1613 40780 40934
mp 979 40774 40935
mp 40714 4713 40936
intro 40937
gen 40938
mp 40702 40707 40939
intro 40940
dne 40941
mp 40679 40699 40942
mp 1624 4713 40943
intro 40944
+ 542 163
= 40946 40688
imp 40947 89
all 40948
imp 40949 89
imp 40950 89
all 40951
imp 40952 89
imp 40953 979
imp 979 40953
imp 40955 89
imp 40954 40956
+ 549 1084
+ 542 1086
= 40958 40959
imp 40960 89
all 40961
imp 40962 89
imp 40963 89
all 40964
imp 40965 89
imp 40966 1028
imp 1028 40966
imp 40968 89
imp 40967 40969
imp 40970 89
imp 33562 40971
+ 720 1051
= 40973 1054
imp 40974 89
all 40975
imp 40976 89
imp 40977 89
all 40978
imp 40979 89
imp 40980 1587
imp 1587 40980
imp 40982 89
imp 40981 40983
imp 40984 89
imp 31591 40985
all 40986
spec 40763 142 40764
spec 40987 127 40988
spec 40972 1 40989
mp 144 40990 4713
mp 40955 4713 4713
intro 40992
intro 40993
mp 40957 40991 40994
intro 40995
dne 40996
imp 16735 1613
imp 1613 16735
imp 40999 89
imp 40998 41000
+ 1321 70
= 41002 1326
= 16965 1601
+ 40797 1858
= 40905 41005
imp 41006 89
all 41007
imp 41008 89
imp 41009 89
all 41010
imp 41011 89
imp 41012 40810
imp 40810 41012
imp 41014 89
imp 41013 41015
imp 41016 89
imp 41004 41017
+ 16725 1
= 41019 5
+ 39150 15204
= 41021 16570
imp 41022 89
all 41023
imp 41024 89
imp 41025 89
all 41026
imp 41027 89
imp 41028 40831
imp 40831 41028
imp 41030 89
imp 41029 41031
imp 41032 89
imp 41020 41033
all 41034
spec 40853 1321 40854
spec 41035 1326 41036
spec 41018 70 41037
+ 1598 163
= 41039 1
* 17 143
* 127 505
= 41042 268
refl 41041
law 41044
subst 41043 143 127 4713 41045
+ 16772 1321
= 1 41042
= 41042 1
* 17 14845
+ 5 394
* 127 41051
= 41052 1
+ 70 1321
+ 163 1598
= 41055 16915
refl 41054
law 41057
subst 41056 70 16772 16820 41058
spec 40881 142 40882
subst 41053 41054 41047 41059 41060
spec 15083 1 15084
subst 41043 143 14845 41062 41045
subst 41049 41050 41047 41061 41063
subst 41048 41041 41047 41064 41045
+ 1321 16772
spec 16966 16772 16967
= 41039 16965
refl 41002
law 41069
subst 41068 70 16772 16820 41070
subst 41040 41066 41047 41067 41071
subst 41040 41047 41041 41065 41072
subst 41040 41041 1326 41046 41073
mp 41003 41038 41074
mp 40998 4713 4713
intro 41076
intro 41077
mp 41001 41075 41078
intro 41079
dne 41080
mp 16735 41081 4713
mp 1613 40780 41082
mp 979 40997 41083
mp 40953 4713 41084
intro 41085
gen 41086
mp 146 4713 41087
intro 41088
dne 41089
mp 1624 4713 41090
intro 41091
mp 40671 40945 41092
intro 41093
dne 41094
intro 41095
intro 41096
gen 41097
gen 41098
gen 41099
gen 41100
gen 41101
mp 1631 40670 41102
intro 41103
+ 148 1053
= 1052 41105
imp 41106 89
all 41107
imp 41108 89
imp 41109 89
all 41110
imp 41111 89
imp 41112 1587
imp 1587 41112
imp 41114 89
imp 41113 41115
+ 4524 1469
= 1702 41117
imp 41118 89
all 41119
imp 41120 89
imp 41121 89
all 41122
imp 41123 89
imp 41124 40551
imp 40551 41124
imp 41126 89
imp 41125 41127
imp 41128 89
+ 1541 800
= 40223 41130
imp 41131 89
all 41132
imp 41133 89
imp 41134 89
all 41135
imp 41136 89
imp 41137 40654
imp 40654 41137
imp 41139 89
imp 41138 41140
imp 41141 89
all 41142
spec 1556 127 4713
spec 41143 17 41144
spec 41129 1 41145
mp 41113 4713 4713
intro 41147
intro 41148
mp 41116 41146 41149
intro 41150
dne 41151
= 1 150
refl 25
law 41154
subst 41153 25 5 4713 41155
subst 40097 5 25 41156 4713
mp 41112 41152 41157
intro 41158
mp 1588 4713 41159
mp 41114 4713 4713
intro 41161
intro 41162
mp 41116 41146 41163
intro 41164
dne 41165
mp 1587 41166 4713
subst 40097 25 5 4713 41167
intro 41168
mp 1589 41160 41169
intro 41170
intro 41171
gen 41172
gen 41173
gen 41174
gen 41175
mp 1597 41104 41176
intro 41177
imp 294 1196
imp 136 41179
spec 229 5 4713
spec 41180 1 41181
= 695 40870
imp 41183 89
all 41184
imp 41185 89
imp 41186 136
imp 1077 41187
= 184 41051
imp 41189 89
all 41190
imp 41191 89
imp 41192 123
imp 1745 41193
all 41194
spec 1576 17 4713
spec 41195 5 41196
spec 41188 1 41197
mp 1094 41198 4713
= 128 1568
imp 41200 89
all 41201
imp 41202 89
spec 33742 42 33743
mp 770 41204 4713
spec 41201 1 4713
mp 29811 41206 12753
intro 41207
mp 41203 41205 41208
mp 1572 41199 41209
mp 123 41182 41210
= 7 1522
imp 41212 89
all 41213
imp 41214 89
= 184 40870
imp 41216 89
all 41217
imp 41218 89
imp 41219 123
imp 1070 41220
spec 41195 1 41196
spec 41221 5 41222
+ 17 1051
+ 142 1053
= 41224 41225
imp 41226 89
all 41227
imp 41228 89
imp 41229 89
all 41230
imp 41231 89
imp 1077 41232
= 40215 40418
imp 41234 89
all 41235
imp 41236 89
imp 41237 89
all 41238
imp 41239 89
imp 1745 41240
all 41241
spec 1106 17 4713
spec 41242 5 41243
spec 41233 1 41244
mp 1094 41245 4713
mp 1103 41223 41246
= 128 1522
imp 41248 89
all 41249
imp 41250 89
spec 34029 15506 34034
mp 453 41252 4713
= 18 15506
spec 41249 5 4713
spec 12751 5 12752
mp 41254 41255 41256
intro 41257
mp 41251 41253 41258
mp 41215 41247 41259
mp 219 41211 41260
intro 41261
intro 41262
intro 41263
gen 41264
gen 41265
gen 41266
mp 1583 41178 41267
intro 41268
+ 1568 1
= 41270 17
imp 41271 89
all 41272
imp 41273 89
= 695 1520
imp 41275 89
all 41276
imp 41277 89
+ 1520 1
= 41279 5
imp 41280 89
all 41281
imp 41282 89
imp 41283 2674
imp 41278 41284
spec 18956 42 18957
spec 41285 5 41286
mp 1572 41287 4713
imp 201 41283
imp 1070 41289
+ 39940 1
= 41291 5
imp 41292 89
all 41293
imp 41294 89
imp 201 41295
imp 1745 41296
all 41297
spec 1566 17 4713
spec 41298 1 41299
spec 41290 5 41300
mp 1103 41301 41246
spec 39650 1 39651
mp 215 41303 4713
mp 409 41302 41304
mp 41274 41288 41305
mp 20866 20867 41306
intro 41307
dne 41308
intro 41309
intro 41310
gen 41311
gen 41312
gen 41313
mp 1577 41269 41314
intro 41315
imp 2674 136
imp 33749 41317
imp 123 665
imp 2735 41319
all 41320
spec 140 5 4713
spec 41321 6 41322
spec 41318 1 41323
mp 34189 41324 34192
mp 201 41325 4713
= 35956 17
imp 41327 89
all 41328
imp 41329 89
= 174 17
imp 41331 89
all 41332
imp 41333 89
= 35956 150
imp 41335 89
all 41336
imp 41337 89
+ 38963 1
= 41339 148
imp 41340 89
all 41341
imp 41342 89
= 149 5
imp 41344 89
all 41345
imp 41346 89
= 41339 5
imp 41348 89
all 41349
imp 41350 89
imp 41347 41351
imp 41343 41352
+ 27528 1
= 41354 17
imp 41355 89
all 41356
imp 41357 89
= 41354 5
imp 41359 89
all 41360
imp 41361 89
imp 123 41362
imp 41358 41363
all 41364
spec 140 1522 4713
spec 41365 25 41366
spec 41353 5 41367
= 128 127
imp 41369 89
all 41370
imp 41371 89
= 143 142
imp 41373 89
all 41374
imp 41375 89
= 41339 12615
imp 41377 89
all 41378
imp 41379 89
imp 28680 41380
imp 41376 41381
= 2405 394
imp 41383 89
all 41384
imp 41385 89
+ 4524 1
= 41387 505
imp 41388 89
all 41389
imp 41390 89
imp 123 41391
imp 41386 41392
all 41393
+ 39891 1
= 41395 150
imp 41396 89
all 41397
imp 41398 89
imp 123 41399
imp 2562 41400
all 41401
all 41402
spec 159 17 4713
spec 41403 17 41404
spec 41394 127 41405
spec 41382 1 41406
spec 107 17 4713
mp 41372 41407 41408
imp 207 28680
imp 40551 41410
spec 982 127 4713
spec 41411 1 41412
mp 1587 41413 41158
mp 207 41414 4713
mp 665 41409 41415
mp 41338 41368 41416
= 150 1
imp 41418 41347
spec 125 25 4713
spec 41419 5 41420
mp 120 41421 4713
mp 41334 41417 41422
intro 41423
spec 33681 5 33682
mp 33724 41425 4713
= 5250 1
= 5250 128
subst 967 1 0 4713 10100
refl 5189
law 41430
subst 41428 0 1 41429 41431
subst 41427 25 5 4713 41432
= 1 5250
subst 41434 5189 17 15563 41431
subst 18692 5189 5 41433 41435
mp 37 41426 41436
intro 41437
mp 207 41424 41438
mp 41330 4713 41439
intro 41440
gen 41441
mp 122 41326 41442
intro 41443
dne 41444
intro 41445
intro 41446
gen 41447
gen 41448
gen 41449
mp 1567 41316 41450
intro 41451
+ 0 1086
= 1095 41453
imp 41454 89
all 41455
imp 41456 89
imp 41457 89
all 41458
imp 41459 89
+ 0 1053
= 41224 41461
imp 41462 89
all 41463
imp 41464 89
imp 41465 89
all 41466
imp 41467 89
imp 41468 1587
spec 1049 17 4713
spec 41469 1 41470
+ 1541 1084
+ 5250 1086
= 41472 41473
imp 41474 89
all 41475
imp 41476 89
imp 41477 89
all 41478
imp 41479 89
+ 1522 1051
+ 5189 1053
= 41481 41482
imp 41483 89
all 41484
imp 41485 89
imp 41486 89
all 41487
imp 41488 89
= 1062 41461
imp 41490 89
all 41491
imp 41492 89
imp 41493 89
all 41494
imp 41495 89
imp 41489 41496
+ 1520 1599
+ 1522 1469
= 41498 41499
imp 41500 89
all 41501
imp 41502 89
imp 41503 89
all 41504
imp 41505 89
imp 41506 40755
all 41507
imp 39938 16668
all 41509
all 41510
spec 1534 17 4713
spec 41511 1 41512
spec 41508 0 41513
spec 41497 5 41514
+ 2145 1051
= 41516 1063
imp 41517 89
all 41518
imp 41519 89
imp 41520 89
all 41521
imp 41522 89
= 1 5189
add0 5
law 41525
refl 5309
law 41527
subst 41524 5309 5 41526 41528
spec 41233 8 41244
mp 1549 41530 4713
subst 41232 8 8 21365 41531
subst 41523 5 5309 41529 41532
mp 41480 41515 41533
mp 41460 41471 41534
intro 41535
mp 1550 4713 41536
= 41472 1096
imp 41538 89
all 41539
imp 41540 89
imp 41541 89
all 41542
imp 41543 89
+ 2145 1053
= 41224 41545
imp 41546 89
all 41547
imp 41548 89
imp 41549 89
all 41550
imp 41551 89
imp 41523 41552
spec 41242 8 41243
spec 41553 5 41554
+ 14853 1053
= 41224 41556
imp 41557 89
all 41558
imp 41559 89
imp 41560 89
all 41561
imp 41562 89
imp 41496 41489
imp 40755 41506
all 41565
all 39939
all 41567
spec 1539 17 4713
spec 41568 1 41569
spec 41566 0 41570
spec 41564 5 41571
imp 1587 41468
spec 1119 17 4713
spec 41573 1 41574
mp 1028 41575 4713
mp 41460 41572 41576
subst 41563 8 8 21365 41577
subst 41523 5309 5 41526 41578
mp 41544 41555 41579
intro 41580
mp 1551 41537 41581
intro 41582
gen 41583
gen 41584
gen 41585
mp 1557 41452 41586
intro 41587
+ 35981 1599
+ 35946 1469
= 41589 41590
imp 41591 89
all 41592
imp 41593 89
imp 41594 89
all 41595
imp 41596 89
+ 142 542
+ 41598 4121
+ 38963 800
= 41599 41600
imp 41601 89
all 41602
imp 41603 89
imp 41604 89
all 41605
imp 41606 89
= 36004 41590
imp 41608 89
all 41609
imp 41610 89
spec 41605 5 4713
spec 41609 1 4713
= 36004 1
= 1 35963
= 35963 1
subst 41616 35945 35929 35962 35967
subst 41615 1523 35929 41617 35966
subst 35932 35929 1523 41618 35943
subst 36017 1052 1054 4713 36019
subst 35924 35906 1523 41619 41620
= 1 35923
subst 41622 35905 35978 36021 36019
subst 41614 35980 35978 36003 36008
subst 41614 35978 35905 41623 41624
subst 41614 35905 1523 41621 41625
mp 1524 41613 41626
intro 41627
mp 41611 41612 41628
intro 41629
mp 41607 4713 41630
intro 41631
gen 41632
mp 1057 4713 41633
intro 41634
dne 41635
mp 41597 4713 41636
intro 41637
gen 41638
mp 1060 4713 41639
intro 41640
dne 41641
intro 41642
gen 41643
gen 41644
gen 41645
gen 41646
mp 1540 41588 41647
intro 41648
subst 41616 35929 35906 35944 41617
subst 41614 1523 35906 41650 4713
= 1 36004
subst 41652 1521 35978 41624 36007
subst 35924 35978 1521 41653 36021
subst 35924 1521 35906 41651 41654
mp 35907 35922 41655
mp 1055 35904 41656
intro 41657
mp 35902 35903 41658
intro 41659
mp 16610 4713 41660
intro 41661
gen 41662
mp 1526 4713 41663
intro 41664
dne 41665
mp 1710 4713 41666
intro 41667
gen 41668
mp 1529 4713 41669
intro 41670
dne 41671
intro 41672
gen 41673
gen 41674
gen 41675
gen 41676
mp 1535 41649 41677
intro 41678
imp 393 89
+ 183 591
+ 41681 1
+ 142 591
= 41682 41683
imp 41684 89
all 41685
imp 41686 89
+ 39660 1
= 41688 505
imp 41689 89
all 41690
imp 41691 89
imp 41692 1179
+ 591 5
+ 41694 1
= 41695 18
imp 41696 89
all 41697
imp 41698 89
imp 41699 18953
all 41700
spec 181 6 4713
spec 41701 127 41702
spec 41693 313 41703
+ 14760 1
= 41705 41683
imp 41706 89
all 41707
imp 41708 89
= 41682 14760
imp 41710 89
all 41711
imp 41712 89
+ 313 593
+ 41714 1
= 41715 4141
imp 41716 89
all 41717
imp 41718 89
+ 4141 1
= 41720 5
imp 41721 89
all 41722
imp 41723 89
= 41715 5
imp 41725 89
all 41726
imp 41727 89
imp 41724 41728
imp 41719 41729
+ 127 313
+ 591 1877
+ 41732 1
= 41733 17
imp 41734 89
all 41735
imp 41736 89
= 41733 5
imp 41738 89
all 41739
imp 41740 89
imp 123 41741
imp 41737 41742
all 41743
+ 6 313
spec 140 41745 4713
spec 41744 825 41746
spec 41730 41731 41747
+ 591 183
+ 41749 1
= 41750 14760
imp 41751 89
all 41752
imp 41753 89
= 41682 41749
imp 41755 89
all 41756
imp 41757 89
+ 593 313
= 41715 41759
imp 41760 89
all 41761
imp 41762 89
+ 41759 1
= 41764 5
imp 41765 89
all 41766
imp 41767 89
imp 41768 41728
imp 41763 41769
+ 313 6
spec 41744 41771 41746
spec 41770 825 41772
= 41745 41771
= 41681 1
imp 41775 41728
spec 125 41745 4713
spec 41776 41771 41777
+ 51 12652
= 1 41749
= 41749 1
+ 14841 9306
+ 14872 15521
= 41783 1
+ 51 12745
+ 142 15521
+ 51 41786
= 41787 246
= 41786 1
+ 51 148
= 41790 246
spec 14846 5 14847
refl 12748
law 41793
subst 41791 150 1568 41792 41794
+ 142 246
+ 51 143
= 41796 41797
+ 394 8
+ 5 2405
= 41799 41800
all 41801
spec 34 127 4713
spec 41802 51 41803
spec 41798 5 41804
subst 41789 12748 12652 41795 41805
refl 41785
law 41807
subst 41788 12745 12652 41806 41808
+ 14872 1
= 41810 41797
spec 12642 127 12643
spec 41811 9306 41812
subst 41784 41785 41779 41809 41813
+ 14841 6
+ 14872 183
= 41816 41810
spec 29811 51 29812
= 1 15528
= 15528 1
= 15560 208
refl 12775
law 41822
subst 41821 5309 5 41526 41823
addS 5 0
law 41825
subst 41820 12775 6 41824 41826
refl 12771
law 41828
subst 41819 12771 6 41827 41829
subst 18602 12771 9306 41818 41830
refl 41815
law 41832
subst 41817 6 9306 41831 41833
= 41749 4108
refl 41771
law 41836
subst 41835 313 14841 14867 41837
subst 41781 41815 41782 41834 41838
subst 41781 41782 41779 41814 41839
subst 41780 41771 41779 41840 41837
+ 9306 14841
+ 15521 14872
= 41843 1
+ 5 14841
+ 51 41845
+ 17 14872
+ 51 41847
= 41848 246
spec 15523 127 15526
refl 41846
law 41851
subst 41849 41845 12652 41850 41852
= 39669 12747
spec 12642 5 12643
spec 41854 14841 41855
subst 41844 41846 41779 41853 41856
+ 9306 313
+ 15521 591
= 41859 39669
refl 41858
law 41861
subst 41860 313 14841 14867 41862
= 41681 39128
refl 41745
law 41865
subst 41864 6 9306 41831 41866
subst 41775 41858 41842 41863 41867
subst 41775 41842 41779 41857 41868
subst 41775 41779 41771 41841 41869
mp 41774 41778 41870
mp 41758 41773 41871
= 41705 14760
imp 41873 89
all 41874
imp 41875 89
= 41764 4141
imp 41877 89
all 41878
imp 41879 89
imp 41724 41768
imp 41880 41881
+ 1877 591
+ 41883 1
= 41884 17
imp 41885 89
all 41886
imp 41887 89
= 41884 5
imp 41889 89
all 41890
imp 41891 89
imp 123 41892
imp 41888 41893
all 41894
spec 140 41771 4713
spec 41895 825 41896
spec 41882 825 41897
= 184 183
imp 41899 89
all 41900
imp 41901 89
= 41764 18
imp 41903 89
all 41904
imp 41905 89
imp 2674 41906
imp 21862 41907
+ 1877 17
+ 41909 1
= 41910 150
imp 41911 89
all 41912
imp 41913 89
imp 123 41914
imp 33510 41915
all 41916
= 38797 150
imp 41918 89
all 41919
imp 41920 89
imp 123 41921
imp 33536 41922
all 41923
all 41924
spec 159 313 4713
spec 41925 1 41926
spec 41917 6 41927
spec 41908 6 41928
spec 588 127 15994
mp 41680 41930 4713
mp 1487 41929 41931
spec 107 6 4713
mp 41902 41932 41933
mp 41754 41898 41934
= 825 825
= 14760 1
imp 41937 41724
spec 125 825 4713
spec 41938 825 41939
refl 825
law 41941
mp 41936 41940 41942
mp 41876 41935 41943
mp 41754 41872 41944
mp 41713 41748 41945
= 825 41731
spec 41938 41731 41939
= 4086 1
= 1 41683
= 41683 1
spec 41798 127 41804
= 41683 143
refl 41731
law 41954
subst 41953 313 14841 14867 41955
subst 41951 15874 15851 41952 41956
subst 41950 41731 15851 41957 41955
+ 1788 51
= 15068 1
+ 127 14844
= 15079 143
refl 41961
law 41963
subst 41962 14844 14841 14848 41964
+ 4085 1
+ 142 143
= 41966 41967
+ 505 1
= 41969 41799
all 41970
spec 23 127 4713
spec 41971 127 41972
spec 41968 51 41973
subst 41960 41961 15874 41965 41974
subst 41960 15874 15851 41952 41975
= 1 15068
+ 1788 0
s 41978
= 15103 208
add0 1788
law 41981
refl 41979
law 41983
subst 41980 41978 1788 41982 41984
addS 1788 0
law 41986
subst 41960 41979 1789 41985 41987
refl 41959
law 41989
subst 41977 41959 1789 41988 41990
subst 41949 41959 15851 41976 41991
subst 41949 15851 41731 41958 41992
subst 22683 1789 41731 41993 4713
mp 1487 4713 4713
subst 41937 394 41731 41994 41995
mp 41947 41948 41996
mp 41709 41946 41997
mp 41687 41704 41998
intro 41999
mp 1487 42000 41931
mp 1239 4713 42001
intro 42002
mp 393 4713 4713
subst 817 1 6 42004 4713
mp 1239 4713 42005
intro 42006
mp 41680 42003 42007
intro 42008
dne 42009
intro 42010
mp 1489 4713 4713
intro 42012
intro 42013
mp 1491 4713 42014
intro 42015
dne 42016
mp 1489 42011 42017
intro 42018
mp 1483 4713 4713
intro 42020
intro 42021
mp 1491 4713 42022
intro 42023
dne 42024
mp 1483 42019 42025
intro 42026
mp 1492 4713 4713
intro 42028
intro 42029
mp 1494 4713 42030
intro 42031
dne 42032
mp 1492 42027 42033
intro 42034
mp 1482 4713 4713
intro 42036
intro 42037
mp 1494 4713 42038
intro 42039
dne 42040
mp 1482 42035 42041
intro 42042
mp 1495 42043 4713
mp 1239 4713 42044
intro 42045
gen 42046
mp 1497 4713 42047
intro 42048
dne 42049
intro 42050
intro 42051
intro 42052
intro 42053
intro 42054
gen 42055
gen 42056
gen 42057
gen 42058
gen 42059
mp 1519 41679 42060
intro 42061
imp 1432 89
all 42063
imp 939 1459
= 942 1471
imp 42066 89
all 42067
imp 42068 89
imp 42069 89
imp 409 42070
imp 42071 89
imp 255 42072
imp 42073 89
imp 42065 42074
imp 42075 89
imp 42076 89
all 42077
imp 42078 89
spec 957 235 4713
spec 42079 127 42080
imp 1818 89
all 42082
imp 42083 89
imp 294 89
mp 1429 4713 4713
intro 42086
intro 42087
mp 1431 4713 42088
intro 42089
dne 42090
spec 974 142 4713
mp 1403 42092 4713
mp 1419 42091 42093
mp 1427 42094 23768
intro 42095
dne 42096
imp 17577 1888
imp 42098 89
imp 42099 89
all 42100
imp 42101 89
imp 42102 89
all 42103
imp 42104 89
spec 42103 1 4713
= 5 1421
imp 1458 42107
+ 1469 17
= 42109 1471
imp 42110 89
all 42111
imp 42112 89
imp 42113 89
imp 713 42114
imp 42115 89
imp 1464 42116
imp 42117 89
imp 42108 42118
imp 42119 89
= 25 142
imp 42121 89
all 42122
imp 42123 89
imp 42124 209
+ 5 208
= 42126 394
imp 18953 42127
imp 42128 89
imp 42125 42129
imp 42130 89
imp 42131 89
imp 42120 42132
imp 42133 89
spec 1816 5 4713
mp 42120 4713 4713
mp 42124 4713 4713
intro 42137
dne 42138
intro 42139
mp 42125 4713 42140
+ 17 6
= 42142 1
+ 51 13
+ 183 5
= 1 42145
= 42145 1
+ 15521 5
= 42148 1
+ 51 18
= 42150 246
refl 12640
law 42152
subst 42151 8 13 29813 42153
spec 41854 1 41855
subst 42149 12640 42144 42154 42155
= 42145 13
refl 7
law 42158
subst 42157 6 9306 41831 42159
subst 42147 12639 42144 42156 42160
subst 42146 7 42144 42161 42159
+ 17 9306
= 42163 1
spec 15523 1 15526
subst 42164 12640 42144 42154 42165
= 42142 25
refl 42126
law 42168
subst 42167 208 246 12786 42169
subst 42143 14249 42144 42166 42170
subst 42143 42144 7 42162 42171
subst 42143 7 394 4713 42172
intro 42173
mp 42128 42141 42174
intro 42175
mp 42131 42136 42176
intro 42177
mp 42134 42135 42178
intro 42179
mp 1818 42106 42180
intro 42181
mp 42105 4713 42182
intro 42183
gen 42184
mp 1188 42097 42185
intro 42186
dne 42187
mp 42084 4713 42188
intro 42189
spec 16402 1 16403
mp 112 42191 36993
imp 1482 207
imp 1799 42193
imp 1795 42194
imp 1790 42195
imp 1787 42196
* 394 6
= 1 42198
imp 788 42199
= 801 1847
imp 42201 89
all 42202
imp 42203 89
imp 42204 89
imp 799 42205
imp 42206 89
imp 795 42207
imp 42208 89
imp 42200 42209
imp 42210 89
imp 42211 207
imp 541 42212
imp 4092 42213
imp 4087 42214
imp 4084 42215
all 42216
= 549 1405
* 542 6
= 1 42219
imp 1846 42220
= 1859 843
imp 42222 89
all 42223
imp 42224 89
imp 42225 89
imp 1857 42226
imp 42227 89
imp 1853 42228
imp 42229 89
imp 42221 42230
imp 42231 89
imp 42232 207
imp 770 42233
imp 37796 42234
imp 42218 42235
imp 4668 42236
all 42237
all 42238
= 720 1405
= 854 142
imp 42241 89
all 42242
imp 42243 89
imp 42244 89
imp 842 1414
= 855 1421
imp 42247 89
all 42248
imp 42249 89
imp 42250 89
imp 853 42251
imp 42252 89
imp 849 42253
imp 42254 89
imp 42246 42255
imp 42256 89
imp 42257 207
imp 770 42258
imp 42245 42259
imp 42240 42260
imp 37834 42261
all 42262
all 42263
all 42264
spec 1441 142 4713
spec 42265 127 42266
spec 42239 17 42267
spec 42217 5 42268
spec 42197 1 42269
mp 1403 42270 4713
mp 1406 42271 4713
mp 1411 42272 4713
mp 770 42273 4713
mp 1432 42274 4713
subst 206 0 1 4713 16408
mp 206 42275 42276
intro 42277
mp 16400 42192 42278
mp 259 33990 42279
mp 42125 4713 20461
= 820 127
imp 42282 89
all 42283
imp 42284 89
imp 136 824
imp 42285 42286
spec 28152 5 28153
spec 42287 127 42288
mp 18953 42289 4713
mp 42124 42290 4713
mp 28138 28139 42291
intro 42292
dne 42293
intro 42294
mp 42128 42281 42295
intro 42296
mp 42131 42136 42297
intro 42298
mp 42134 42135 42299
intro 42300
mp 1818 42106 42301
intro 42302
mp 42105 4713 42303
intro 42304
gen 42305
mp 211 42280 42306
intro 42307
dne 42308
mp 42084 4713 42309
intro 42310
mp 42085 42190 42311
intro 42312
dne 42313
mp 42084 4713 42314
intro 42315
gen 42316
mp 42064 42081 42317
intro 42318
dne 42319
intro 42320
intro 42321
intro 42322
intro 42323
gen 42324
gen 42325
gen 42326
gen 42327
mp 1509 42062 42328
intro 42329
= 1053 183
imp 42331 89
all 42332
imp 42333 89
= 19887 183
imp 42335 89
all 42336
imp 42337 89
spec 196 6 4713
= 2405 183
imp 42340 89
all 42341
imp 42342 89
= 19887 394
imp 42344 89
all 42345
imp 42346 89
= 3850 542
imp 42348 89
all 42349
imp 42350 89
imp 31594 33666
imp 42351 42352
= 17193 17
imp 42354 89
all 42355
imp 42356 89
= 17193 5
imp 42358 89
all 42359
imp 42360 89
imp 123 42361
imp 42357 42362
all 42363
spec 140 3576 4713
spec 42364 142 42365
spec 42353 6 42366
= 19887 313
imp 42368 89
all 42369
imp 42370 89
= 3850 591
imp 42372 89
all 42373
imp 42374 89
imp 1487 33666
imp 42375 42376
spec 42364 183 42365
spec 42377 142 42378
spec 19922 17 19923
mp 770 42380 4713
mp 42371 42379 42381
subst 1397 142 1405 4713 23324
+ 183 17
= 42384 1405
= 695 1789
imp 42386 89
spec 42387 17 4713
+ 313 127
= 42389 1
= 1 1789
= 1789 1
+ 1404 51
= 41959 1
+ 17 15528
= 41961 128
refl 42395
law 42397
subst 42396 15528 15521 15532 42398
+ 1788 1
+ 127 128
= 42400 42401
spec 12619 17 12620
spec 42402 51 42403
subst 42394 42395 15872 42399 42404
subst 42394 15872 15841 15877 42405
= 1 41959
+ 1404 0
s 42408
= 41979 208
add0 1404
law 42411
refl 42409
law 42413
subst 42410 42408 1404 42412 42414
addS 1404 0
law 42416
subst 42394 42409 1405 42415 42417
refl 42393
law 42419
subst 42407 42393 1405 42418 42420
subst 42392 42393 15841 42406 42421
refl 1405
law 42423
subst 42391 1405 15841 42422 42424
+ 15521 17
spec 15609 17 15610
= 42389 12750
refl 42384
law 42429
subst 42428 183 15521 15573 42430
subst 42390 42426 15841 42427 42431
subst 42390 15841 1405 42425 42432
mp 42385 42388 42433
intro 42434
subst 1487 1405 142 42383 42435
mp 1179 42382 42436
mp 42347 42367 42437
imp 2717 89
imp 207 31594
imp 40654 42440
spec 982 142 4713
spec 42441 6 42442
mp 42334 42443 4713
= 0 6
imp 259 16400
spec 204 0 4713
spec 42446 6 42447
spec 250 5 4713
mp 33994 42448 42449
subst 2410 6 0 4713 18613
mp 42445 42450 42451
intro 42452
mp 42439 42444 42453
mp 42343 42438 42454
mp 42338 42339 42455
intro 42456
= 1053 1421
imp 42458 89
all 42459
imp 42460 89
imp 42461 42334
imp 42334 42461
imp 42463 89
imp 42462 42464
imp 398 965
imp 1306 42466
all 42467
imp 1306 965
imp 298 42469
all 42470
= 59 1471
imp 42472 89
all 42473
imp 42474 89
= 59 313
imp 42476 89
all 42477
imp 42478 89
imp 42475 42479
imp 42479 42475
imp 42481 89
imp 42480 42482
imp 42483 89
imp 42471 42484
imp 1780 965
imp 298 42486
all 42487
= 59 16611
imp 42489 89
all 42490
imp 42491 89
imp 42492 298
imp 298 42492
imp 42494 89
imp 42493 42495
imp 42496 89
imp 42488 42497
all 42498
spec 1391 127 4713
spec 42499 6 42500
spec 42485 142 42501
mp 1784 4713 4713
intro 42503
intro 42504
mp 1786 4713 42505
intro 42506
dne 42507
spec 1783 1 42508
mp 1306 42509 4713
mp 966 42510 4713
subst 1306 1 394 42511 4713
mp 1794 4713 42512
intro 42513
dne 42514
intro 42515
intro 42516
gen 42517
mp 42468 42502 42518
mp 42462 4713 4713
intro 42520
intro 42521
mp 42465 42519 42522
intro 42523
dne 42524
+ 1471 1599
+ 0 1469
= 42526 42527
imp 42528 89
all 42529
imp 42530 89
imp 42531 89
all 42532
imp 42533 89
+ 0 800
= 40148 42535
imp 42536 89
all 42537
imp 42538 89
imp 42539 89
all 42540
imp 42541 89
imp 42542 40654
spec 1049 142 4713
spec 42543 1413 42544
+ 1802 4121
= 42546 16523
imp 42547 89
all 42548
imp 42549 89
imp 42550 89
all 42551
imp 42552 89
+ 1471 1469
= 40215 42554
imp 42555 89
all 42556
imp 42557 89
imp 42558 89
all 42559
imp 42560 89
spec 40238 1413 40250
+ 1802 800
= 40148 42563
imp 42564 89
all 42565
imp 42566 89
imp 42567 89
all 42568
imp 42569 89
imp 1482 42570
imp 939 1800
= 942 1802
imp 42573 89
all 42574
imp 42575 89
imp 42576 89
imp 409 42577
imp 42578 89
imp 255 42579
imp 42580 89
imp 42572 42581
imp 42582 89
+ 17566 268
= 1039 42584
imp 42585 89
all 42586
imp 42587 89
imp 42588 89
all 42589
imp 42590 89
imp 42583 42591
all 42592
spec 1231 1413 4713
spec 42593 142 42594
spec 42571 1 42595
mp 1432 42596 4713
mp 42561 42562 42597
subst 42553 1 0 4713 42598
mp 42534 42545 42599
mp 42461 42525 42600
mp 42334 42457 42601
intro 42602
intro 42603
intro 42604
intro 42605
intro 42606
intro 42607
gen 42608
gen 42609
gen 42610
gen 42611
gen 42612
mp 1442 42330 42613
intro 42614
imp 298 42466
all 42616
= 59 1601
imp 42618 89
all 42619
imp 42620 89
imp 42621 446
imp 446 42621
imp 42623 89
imp 42622 42624
imp 42625 89
imp 42617 42626
= 59 161
imp 42628 89
all 42629
imp 42630 89
imp 42631 527
imp 527 42631
imp 42633 89
imp 42632 42634
imp 42635 89
imp 1367 42636
all 42637
spec 1379 5 4713
spec 42638 17 42639
spec 42627 1 42640
mp 1383 42641 4713
mp 40635 4713 4713
intro 42643
intro 42644
mp 40638 42642 42645
intro 42646
dne 42647
subst 979 69 16918 16930 4713
mp 1330 42648 42649
intro 42650
mp 1384 4713 42651
= 1 378
refl 69
law 42654
subst 42653 69 16918 16930 42655
= 70 127
imp 42657 89
all 42658
imp 42659 89
= 70 163
imp 42661 89
all 42662
imp 42663 89
imp 42660 42664
spec 279 1 4713
spec 278 5 42666
spec 42665 17 42667
mp 298 42668 4713
subst 979 16918 69 42656 42669
intro 42670
mp 1385 42652 42671
intro 42672
intro 42673
gen 42674
gen 42675
gen 42676
mp 1392 42615 42677
intro 42678
* 17 51
spec 53 17 4713
= 59 163
imp 42682 89
all 42683
imp 42684 89
imp 446 1352
imp 298 42686
all 42687
imp 42688 89
imp 1348 42689
imp 42690 89
imp 42691 89
imp 97 42692
imp 42693 89
= 55 127
imp 42695 89
all 42696
imp 42697 89
imp 527 1352
imp 446 42699
all 42700
imp 42701 89
imp 42698 42702
imp 42703 89
imp 42704 89
imp 1348 42705
imp 42706 89
= 59 1180
imp 42708 89
all 42709
imp 42710 89
* 142 51
= 59 42712
imp 42713 89
all 42714
imp 42715 89
imp 42711 42716
imp 42631 42717
imp 42707 42718
= 55 142
imp 42720 89
all 42721
imp 42722 89
imp 398 1352
imp 527 42724
all 42725
imp 42726 89
imp 42723 42727
imp 42728 89
imp 42729 89
imp 42698 42730
imp 42731 89
= 59 42680
imp 42733 89
all 42734
imp 42735 89
imp 1325 42736
imp 1330 42737
imp 42732 42738
all 42739
imp 1306 527
imp 398 42741
all 42742
imp 42743 89
imp 1298 42744
imp 42745 89
imp 42746 89
imp 1302 42747
imp 42748 89
imp 1320 1330
imp 1325 42750
imp 42749 42751
all 42752
all 42753
spec 1337 1 4713
spec 1336 5 42755
spec 42754 51 42756
spec 42740 17 42757
spec 42719 1 42758
spec 1363 1 4713
spec 1362 5 42760
mp 1367 42761 4713
mp 42694 42759 42762
= 16772 70
spec 42683 17 4713
= 1 163
refl 70
law 42767
subst 42766 70 16772 16820 42768
mp 42764 42765 42769
intro 42770
mp 42685 42763 42771
mp 1371 42772 4713
subst 979 42680 17 42681 42773
intro 42774
mp 1372 4713 42775
= 70 142
imp 42777 89
all 42778
imp 42779 89
= 70 1084
imp 42781 89
all 42782
imp 42783 89
imp 42780 42784
spec 278 17 42666
spec 42785 5 42786
mp 446 42787 4713
intro 42788
mp 1373 42776 42789
intro 42790
intro 42791
gen 42792
gen 42793
gen 42794
mp 1380 42679 42795
intro 42796
spec 97 5 4713
mp 1348 4713 42798
spec 97 1 4713
mp 97 4713 42800
spec 1340 1 4713
spec 1339 51 42802
imp 527 1365
spec 42804 1 4713
mp 446 42805 4713
mp 298 42806 4713
mp 965 42803 42807
intro 42808
intro 42809
gen 42810
mp 1355 42801 42811
intro 42812
mp 1358 42799 42813
intro 42814
intro 42815
gen 42816
gen 42817
mp 1364 42797 42818
intro 42819
spec 92 5 4713
subst 1028 5 1 4713 42821
intro 42822
gen 42823
gen 42824
mp 1341 42820 42825
intro 42826
imp 939 89
= 59 17076
imp 42829 89
all 42830
imp 42831 89
= 59 1598
imp 42833 89
all 42834
imp 42835 89
= 59 38971
imp 42837 89
all 42838
imp 42839 89
= 59 16725
imp 42841 89
all 42842
imp 42843 89
imp 42844 298
imp 42840 42845
all 42846
imp 42847 89
imp 42836 42848
imp 42849 89
imp 42850 89
imp 42832 42851
imp 42852 89
imp 42853 89
all 42854
* 394 720
= 59 42856
imp 42857 89
all 42858
imp 42859 89
imp 42860 999
all 42861
imp 42862 89
imp 298 42863
imp 42864 89
imp 42865 89
imp 42840 42866
imp 42867 89
imp 42868 89
all 42869
imp 42870 89
* 5 142
spec 1273 42872 4713
spec 42871 16774 42873
= 70 1601
imp 42875 89
all 42876
imp 42877 89
= 268 1598
imp 42879 89
all 42880
imp 42881 89
= 268 17076
imp 42883 89
all 42884
imp 42885 89
mp 42850 4713 4713
intro 42887
intro 42888
mp 42852 4713 42889
intro 42890
dne 42891
mp 42847 4713 4713
intro 42893
intro 42894
mp 42849 42892 42895
intro 42896
dne 42897
spec 42846 17 42898
= 1316 1316
spec 42884 394 4713
refl 1316
law 42902
mp 42900 42901 42903
intro 42904
mp 42886 42899 42905
= 1321 1321
spec 42880 142 4713
refl 1321
law 42909
mp 42907 42908 42910
intro 42911
mp 42882 42906 42912
= 268 16727
imp 42914 89
all 42915
imp 42916 89
= 70 16727
imp 42918 89
all 42919
imp 42920 89
imp 1028 1587
imp 1111 42922
= 1053 17
imp 42924 89
all 42925
imp 42926 89
imp 979 40551
imp 42927 42928
all 42929
spec 1278 17 4713
spec 42930 5 42931
spec 42923 1601 42932
= 268 16725
imp 42934 89
all 42935
imp 42936 89
= 268 38971
imp 42938 89
all 42939
imp 42940 89
= 59 38972
imp 42942 89
all 42943
imp 42944 89
imp 42945 446
imp 42860 42946
= 70 16725
imp 42948 89
all 42949
imp 42950 89
all 42947
imp 42952 89
imp 42951 42953
= 70 38971
imp 42955 89
all 42956
imp 42957 89
imp 42954 89
imp 42959 89
imp 42958 42960
mp 42959 4713 4713
intro 42962
intro 42963
mp 42961 4713 42964
intro 42965
dne 42966
mp 42952 4713 4713
intro 42968
intro 42969
mp 42954 42967 42970
intro 42971
dne 42972
spec 42947 17 42973
mp 42941 42974 4713
mp 42937 42975 4713
mp 272 42933 42976
= 59 40797
imp 42978 89
all 42979
imp 42980 89
* 16257 1
= 42982 1051
imp 42983 89
all 42984
imp 42985 89
imp 979 42986
= 16993 1599
imp 42988 89
all 42989
imp 42990 89
imp 979 42991
all 42992
spec 1287 127 4713
spec 42993 1 42994
spec 42987 142 42995
imp 1780 1306
imp 4077 42997
= 1053 542
imp 42999 89
all 43000
imp 43001 89
all 42998
imp 43003 89
imp 43002 43004
= 1053 549
imp 43006 89
all 43007
imp 43008 89
imp 43005 89
imp 43010 89
imp 43009 43011
mp 43010 4713 4713
intro 43013
intro 43014
mp 43012 4713 43015
intro 43016
dne 43017
mp 43003 4713 4713
intro 43019
intro 43020
mp 43005 43018 43021
intro 43022
dne 43023
spec 42998 1 43024
= 16857 38971
imp 43026 89
all 43027
imp 43028 89
imp 1233 89
imp 42986 979
imp 40073 43031
imp 1458 89
imp 42991 979
imp 43033 43034
all 43035
spec 1293 127 4713
spec 43036 1 43037
spec 43032 542 43038
mp 43030 43039 4713
= 1 1084
refl 268
law 43042
subst 43041 268 5 4713 43043
mp 42958 4713 4713
intro 43045
intro 43046
mp 42961 4713 43047
intro 43048
dne 43049
subst 42860 5 268 43044 43050
mp 43029 43040 43051
mp 1780 43025 43052
= 16857 16725
imp 43054 89
all 43055
imp 43056 89
spec 43032 394 43038
mp 43030 43058 4713
mp 42951 4713 4713
intro 43060
intro 43061
mp 42954 42967 43062
intro 43063
dne 43064
subst 42945 5 268 43044 43065
mp 43057 43059 43066
mp 1306 43053 43067
mp 398 42996 43068
subst 42981 268 5 4713 43069
mp 42921 42977 43070
mp 42917 4713 43071
intro 43072
gen 43073
mp 1027 42913 43074
intro 43075
dne 43076
mp 42878 4713 43077
intro 43078
gen 43079
mp 42855 42874 43080
intro 43081
dne 43082
mp 1330 4713 43083
intro 43084
= 1 1326
= 16796 0
subst 940 5 0 4713 6639
spec 49 17 4713
subst 43087 0 5 43088 43089
refl 16918
law 43091
subst 43086 16918 0 43090 43092
spec 102 1 4713
subst 979 0 16918 43093 43094
mp 1330 4713 43095
intro 43096
mp 42828 43085 43097
intro 43098
dne 43099
intro 43100
intro 43101
intro 43102
gen 43103
gen 43104
gen 43105
gen 43106
gen 43107
mp 1338 42827 43108
intro 43109
spec 270 1 4713
imp 18734 89
all 43112
spec 213 127 4713
mp 43030 43114 4713
= 163 17
* 163 208
= 43117 235
* 161 208
* 127 208
= 43119 43120
= 161 127
imp 43121 43122
* 4034 208
= 43124 236
= 4034 5
imp 43125 43126
all 43127
spec 244 163 4713
spec 43128 17 43129
spec 43123 1 43130
* 161 1
= 43132 268
* 161 394
= 43134 1
* 1180 5
* 16513 17
= 43137 1
subst 43138 161 1321 17132 4713
* 5 1601
= 1 43137
* 1601 5
* 16727 17
= 43143 1
* 127 42872
* 142 1316
= 43146 1
* 16774 142
* 1321 1
* 17 1086
= 43149 43150
spec 16923 127 16924
spec 43151 142 43152
* 163 142
= 43134 15058
spec 17059 5 17060
refl 43154
law 43157
subst 43155 163 16774 43156 43158
= 1 43134
* 142 70
= 43132 43161
* 1051 1
* 394 59
= 43163 43164
all 43165
spec 86 127 4713
spec 43166 5 43167
spec 43162 142 43168
subst 43160 43154 43145 43169 43158
subst 43147 43154 43148 43159 43170
subst 43147 43148 43140 43153 43171
* 127 1084
* 142 16257
= 43174 1086
spec 17130 5 17131
refl 43173
law 43177
subst 43175 1084 42872 43176 43178
* 16727 1
* 142 1053
= 43180 43181
spec 43166 142 43167
spec 43182 5 43183
subst 43144 43173 43145 43179 43184
subst 43144 43145 43140 43172 43185
= 43137 16772
spec 17130 127 17131
refl 43136
law 43189
subst 43187 1180 1601 43188 43190
subst 43138 43142 43140 43186 43191
subst 43141 43136 43140 43192 43190
subst 43135 43148 43140 43153 43159
subst 43135 43140 43136 43193 43194
subst 43135 43136 1321 43139 43195
subst 43133 142 208 4713 43196
mp 43118 43131 43197
mp 43116 4713 43198
intro 43199
gen 43200
mp 43113 43115 43201
intro 43202
dne 43203
mp 976 43111 43204
intro 43205
mp 272 4713 43206
intro 43207
gen 43208
mp 1283 4713 43209
intro 43210
dne 43211
intro 43212
intro 43213
gen 43214
gen 43215
gen 43216
mp 1294 43110 43217
intro 43218
* 1180 1
= 43220 161
imp 43221 89
all 43222
imp 43223 89
spec 43222 1 4713
= 43136 1
* 142 163
= 43227 1086
refl 16935
law 43229
subst 43228 70 5 4713 43230
* 1 1326
= 1 43227
= 43227 1
* 127 16772
* 142 16774
= 43236 1
* 1 378
* 5 1180
= 43239 59
refl 43238
law 43241
subst 43240 378 1326 17061 43242
* 16796 17
* 42872 1
* 5 1086
= 43245 43246
spec 85 127 16791
spec 43247 17 43248
* 268 17
* 1084 127
= 43251 16796
spec 17059 1 17060
refl 43250
law 43254
subst 43252 268 16796 43253 43255
= 1 43251
spec 43166 1 43167
spec 16859 17 43258
subst 43257 43250 43235 43259 43255
subst 43237 43250 43244 43256 43260
subst 43237 43244 43238 43249 43261
subst 43237 43238 43232 43243 43262
subst 43228 70 16772 16820 43230
subst 43234 43235 43232 43263 43264
subst 43233 16935 43232 43265 43230
= 43142 1
* 17 16796
= 43145 1
* 16772 127
spec 16844 127 16845
* 70 127
= 43154 17058
refl 43272
law 43274
subst 43273 70 16772 16820 43275
= 1 43154
spec 16856 127 16862
subst 43277 43272 43268 43278 43275
subst 43269 43272 43270 43276 43279
subst 43269 43270 43232 43271 43280
= 43173 268
refl 16921
law 43283
subst 43282 268 16796 43253 43284
* 1601 1
* 127 1086
= 43286 43287
spec 16860 127 16861
spec 43288 1 43289
subst 43267 16921 43268 43285 43290
subst 43267 43268 43232 43281 43291
= 43136 64
refl 1280
law 43294
subst 43293 378 1326 17061 43295
subst 43226 16920 43232 43292 43296
subst 43226 43232 16935 43266 43297
subst 43226 16935 163 43231 43298
mp 1281 43225 43299
intro 43300
mp 43224 4713 43301
intro 43302
gen 43303
mp 978 4713 43304
intro 43305
dne 43306
intro 43307
gen 43308
gen 43309
gen 43310
mp 1288 43219 43311
intro 43312
= 1086 17
imp 43314 89
all 43315
imp 43316 89
= 1053 127
imp 43318 89
all 43319
imp 43320 89
= 16858 17
spec 43319 59 4713
= 16743 1
* 16257 5
= 43325 1
= 43325 64
refl 16857
law 43328
subst 43327 1084 127 4713 43329
subst 43326 268 17 4713 43330
= 1 43325
= 42982 16745
all 16805
spec 86 142 4713
spec 43334 5 43335
spec 43333 1 43336
subst 43332 16857 16858 43337 43329
subst 43324 16857 17 43331 43338
mp 43322 43323 43339
intro 43340
mp 43321 4713 43341
intro 43342
gen 43343
mp 271 4713 43344
intro 43345
dne 43346
mp 43317 4713 43347
intro 43348
gen 43349
mp 271 4713 43350
intro 43351
dne 43352
intro 43353
intro 43354
gen 43355
gen 43356
gen 43357
mp 1279 43313 43358
intro 43359
= 25 17
imp 43361 89
all 43362
imp 43363 89
imp 398 999
all 43365
imp 43366 89
imp 298 43367
imp 43368 89
imp 43369 89
imp 527 43370
imp 43371 89
imp 43372 89
all 43373
imp 43374 89
imp 41372 43375
imp 42124 1268
all 43377
spec 1271 5 4713
spec 43378 5 43379
spec 43376 1 43380
spec 107 5 4713
mp 43364 43381 43382
gen 43383
gen 43384
mp 1274 43360 43385
intro 43386
= 25 313
imp 43388 89
all 43389
imp 43390 89
imp 43391 1268
all 43392
all 43393
imp 1271 43394
all 43395
= 25 0
imp 43397 89
all 43398
imp 43399 89
imp 43400 1268
all 43401
all 43402
ind 1271
imp 446 989
all 43405
imp 43406 89
imp 92 43407
imp 43408 89
imp 43409 89
imp 298 43410
imp 43411 89
spec 1266 1 4713
= 70 17
imp 43414 89
all 43415
imp 43416 89
imp 446 446
imp 298 43418
all 43419
imp 43420 89
imp 43417 43421
imp 43422 89
imp 43423 89
imp 979 43424
imp 43425 89
spec 987 5 4713
mp 43400 43427 4713
subst 940 5 0 43428 6639
spec 997 1 4713
subst 43426 0 5 43429 43430
mp 43412 43413 43431
intro 43432
intro 43433
gen 43434
gen 43435
mp 43403 43404 43436
imp 919 967
= 922 17
imp 43439 89
all 43440
imp 43441 89
imp 43442 89
imp 453 43443
imp 43444 89
imp 523 43445
imp 43446 89
imp 43438 43447
imp 43448 89
imp 43449 89
all 43450
spec 957 1 4713
spec 956 5 43452
imp 1259 89
all 43454
imp 43455 89
imp 1137 89
all 43457
= 25 394
imp 43459 89
all 43460
imp 43461 89
imp 43462 1268
imp 38211 1268
all 43464
spec 43465 1 4713
spec 43463 17 43466
spec 281 127 27660
= 128 591
imp 43469 89
all 43470
imp 43471 89
spec 34029 313 34034
mp 43446 4713 4713
intro 43474
intro 43475
mp 43448 4713 43476
intro 43477
dne 43478
mp 523 43479 16461
mp 453 4713 4713
intro 43481
intro 43482
mp 43444 43480 43483
intro 43484
dne 43485
mp 453 43473 43486
mp 43472 43487 4713
mp 34267 43468 43488
mp 393 43467 43489
imp 1306 1121
all 43491
imp 43492 89
imp 527 43493
imp 43494 89
imp 43495 89
imp 398 43496
imp 43497 89
imp 43498 89
all 43499
imp 43500 89
spec 43499 1 4713
imp 1412 2687
+ 1053 127
= 43504 142
imp 43505 89
all 43506
imp 43507 89
imp 43508 89
imp 1179 43509
imp 43510 89
imp 1419 43511
imp 43512 89
imp 43503 43513
imp 43514 89
imp 1306 298
imp 527 43516
all 43517
imp 43518 89
imp 398 43519
imp 43520 89
imp 43521 89
imp 446 43522
imp 43523 89
imp 43524 43498
imp 43515 43525
imp 1458 16382
= 42109 394
imp 43528 89
all 43529
imp 43530 89
imp 43531 89
imp 713 43532
imp 43533 89
imp 1464 43534
imp 43535 89
imp 43527 43536
imp 43537 89
imp 1780 298
imp 446 43539
all 43540
imp 43541 89
imp 1306 43542
imp 43543 89
imp 43544 89
imp 298 43545
imp 43546 89
imp 1780 43516
all 43548
imp 43549 89
imp 398 43550
imp 43551 89
imp 43552 89
imp 1306 43553
imp 43554 89
imp 43547 43555
imp 43538 43556
all 43557
imp 788 1234
+ 800 17
= 43560 127
imp 43561 89
all 43562
imp 43563 89
imp 43564 89
imp 2863 43565
imp 43566 89
imp 795 43567
imp 43568 89
imp 43559 43569
imp 43570 89
imp 4077 298
imp 446 43572
all 43573
imp 43574 89
imp 1780 43575
imp 43576 89
imp 43577 89
imp 298 43578
imp 43579 89
imp 4077 1008
all 43581
imp 43582 89
imp 446 43583
imp 43584 89
imp 43585 89
imp 1780 43586
imp 43587 89
imp 43580 43588
imp 43571 43589
all 43590
all 43591
spec 1264 127 4713
spec 43592 17 43593
spec 43558 5 43594
spec 43526 1 43595
mp 1251 43596 4713
mp 1137 43597 4713
mp 1259 43502 43598
intro 43599
mp 43501 4713 43600
intro 43601
gen 43602
mp 43458 43490 43603
intro 43604
dne 43605
mp 43456 4713 43606
intro 43607
gen 43608
mp 43451 43453 43609
intro 43610
dne 43611
mp 1268 4713 43612
intro 43613
subst 43426 0 5 43088 43430
mp 43412 43413 43615
intro 43616
mp 1268 4713 43617
intro 43618
mp 42828 43614 43619
intro 43620
dne 43621
intro 43622
gen 43623
gen 43624
intro 43625
gen 43626
mp 43396 43437 43627
mp 1272 43387 43628
intro 43629
imp 398 43516
all 43631
imp 43632 89
imp 398 43633
imp 43634 89
imp 43635 89
imp 527 43636
imp 43637 89
imp 43638 43498
imp 1306 999
all 43640
imp 43641 89
imp 298 43642
imp 43643 89
imp 43644 89
imp 398 43645
imp 43646 89
imp 446 43516
all 43648
imp 43649 89
imp 398 43650
imp 43651 89
imp 43652 89
imp 298 43653
imp 43654 89
imp 43647 43655
all 43656
spec 1019 17 4713
spec 43657 127 43658
spec 43639 1 43659
= 1062 41225
imp 43661 89
all 43662
imp 43663 89
imp 43664 89
all 43665
imp 43666 89
= 16755 40098
imp 43668 89
all 43669
imp 43670 89
imp 43671 89
all 43672
imp 43673 89
imp 43524 43638
imp 43674 43675
= 40191 16661
imp 43677 89
all 43678
imp 43679 89
imp 43680 89
all 43681
imp 43682 89
imp 398 43539
all 43684
imp 43685 89
imp 1306 43686
imp 43687 89
imp 43688 89
imp 527 43689
imp 43690 89
imp 43691 43547
imp 43683 43692
all 43693
+ 142 3528
= 43695 16542
imp 43696 89
all 43697
imp 43698 89
imp 43699 89
all 43700
imp 43701 89
imp 527 43572
all 43703
imp 43704 89
imp 1780 43705
imp 43706 89
imp 43707 89
imp 446 43708
imp 43709 89
imp 43710 43580
imp 43702 43711
all 43712
all 43713
spec 1142 127 4713
spec 43714 5 43715
spec 43694 17 43716
spec 43676 1 43717
imp 1412 920
= 1420 142
imp 43720 89
all 43721
imp 43722 89
imp 43723 89
imp 1189 43724
imp 43725 89
imp 1419 43726
imp 43727 89
imp 43719 43728
imp 43729 89
= 40215 40098
imp 43731 89
all 43732
imp 43733 89
imp 43734 89
all 43735
imp 43736 89
imp 43730 43737
spec 40293 127 40294
spec 43738 5 43739
mp 1251 43740 4713
mp 43667 43718 43741
mp 1137 43742 4713
mp 1129 43660 43743
intro 43744
intro 43745
gen 43746
gen 43747
gen 43748
gen 43749
mp 1265 43630 43750
intro 43751
imp 3430 89
all 43753
= 905 394
imp 43755 89
imp 453 43756
imp 43757 89
imp 43758 89
all 43759
imp 43760 89
imp 255 43761
imp 43762 89
imp 1166 43763
imp 43764 89
imp 43765 89
all 43766
imp 43767 89
spec 1174 17 4713
spec 43768 5 43769
+ 394 1086
= 1085 43771
imp 43772 89
all 43773
imp 43774 89
imp 43775 89
all 43776
imp 43777 89
spec 43776 1 4713
+ 127 38890
= 40525 43780
spec 1223 0 4713
= 1039 1
+ 163 17
= 43784 1
* 127 0
+ 142 43786
= 1 43787
= 43787 1
= 43787 143
mul0 17
law 43791
refl 43780
law 43793
subst 43790 38890 0 43792 43794
subst 43789 5250 127 14857 43795
subst 43788 43780 127 43796 43794
imp 23695 89
imp 1233 1447
+ 1086 5
= 43800 394
imp 43801 89
all 43802
imp 43803 89
imp 43804 89
imp 1148 43805
imp 43806 89
imp 389 43807
imp 43808 89
imp 43799 43809
imp 43810 89
imp 43811 3420
imp 43798 43812
imp 1412 939
+ 16257 1
= 43815 542
imp 43816 89
imp 1468 43817
imp 43818 89
imp 43819 89
all 43820
imp 43821 89
imp 1419 43822
imp 43823 89
imp 43814 43824
imp 43825 89
imp 1412 1397
= 1420 542
imp 43828 89
all 43829
imp 43830 89
imp 43831 89
imp 1189 43832
imp 43833 89
imp 1419 43834
imp 43835 89
imp 43827 43836
imp 43837 89
imp 43838 1191
imp 43826 43839
all 43840
= 1149 549
imp 43842 89
imp 1148 43843
imp 43844 89
imp 43845 89
all 43846
imp 43847 89
imp 523 43848
imp 43849 89
imp 1144 43850
imp 43851 89
imp 919 1781
= 922 549
imp 43854 89
all 43855
imp 43856 89
imp 43857 89
imp 453 43858
imp 43859 89
imp 523 43860
imp 43861 89
imp 43853 43862
imp 43863 89
= 905 542
imp 43864 43865
imp 43852 43866
all 43867
all 43868
spec 1219 127 4713
spec 43869 17 43870
spec 43841 1 43871
spec 43813 5 43872
mp 3430 43873 4713
mp 4063 43874 4713
subst 43785 127 43780 43797 43875
+ 16772 5
= 1 43784
= 43784 42
refl 942
law 43880
subst 43879 70 16772 16820 43881
subst 43878 942 43877 43882 43881
+ 5 16772
spec 29811 16772 29812
= 1039 25
refl 40525
law 43887
subst 43886 70 16772 16820 43888
subst 43783 43884 43877 43885 43889
subst 43783 43877 942 43883 43890
subst 43783 942 43780 43876 43891
mp 43781 43782 43892
intro 43893
mp 1225 43779 43894
intro 43895
mp 43778 4713 43896
intro 43897
gen 43898
mp 43754 43770 43899
intro 43900
dne 43901
intro 43902
gen 43903
gen 43904
gen 43905
mp 1232 43752 43906
intro 43907
imp 1233 919
+ 1180 1
= 43910 394
imp 43911 89
imp 1189 43912
imp 43913 89
imp 43914 89
all 43915
imp 43916 89
imp 389 43917
imp 43918 89
imp 43909 43919
imp 43920 89
imp 43811 1153
imp 43921 43922
imp 389 43923
imp 43838 1194
imp 43826 43925
imp 1419 43926
all 43927
imp 43865 89
imp 453 43929
imp 43930 89
imp 43864 43931
imp 43852 43932
imp 523 43933
all 43934
all 43935
spec 1213 127 4713
spec 43936 17 43937
spec 43928 5 43938
spec 43924 1 43939
mp 523 43940 16461
mp 1160 43941 4713
mp 933 43942 4713
mp 906 4713 4713
intro 43944
intro 43945
mp 908 43943 43946
intro 43947
dne 43948
mp 906 4713 43949
intro 43950
= 475 1
= 475 13
= 378 1
= 378 16772
subst 43955 17 0 4713 42655
subst 43954 1659 0 40477 43956
refl 905
law 43958
subst 43953 69 0 43957 43959
subst 43952 2 1 39806 43960
subst 43952 1 127 16472 43961
mp 906 4713 43962
intro 43963
mp 1289 43951 43964
intro 43965
dne 43966
intro 43967
intro 43968
gen 43969
gen 43970
gen 43971
gen 43972
mp 1220 43908 43973
intro 43974
mp 523 23683 4713
= 475 142
imp 43977 89
imp 1239 43978
imp 43979 89
+ 16513 1
= 43981 542
imp 43982 89
imp 1468 43983
imp 43984 89
imp 1234 89
imp 18692 43986
imp 16267 16306
imp 23713 43988
spec 23734 1 23749
spec 43989 17 43990
mp 23708 43991 4713
mp 16241 43992 4713
mp 1234 4713 4713
intro 43994
intro 43995
mp 43987 43993 43996
intro 43997
dne 43998
subst 43985 5 17 43999 4713
intro 44000
mp 16241 44001 16357
mp 1185 4713 44002
intro 44003
gen 44004
mp 16234 4713 44005
intro 44006
dne 44007
intro 44008
mp 16235 44009 16371
intro 44010
mp 1239 44011 16379
intro 44012
mp 389 16392 4713
mp 16238 44013 44014
intro 44015
mp 1150 44016 23787
intro 44017
mp 1148 44018 23795
intro 44019
mp 1153 44020 4713
mp 43980 4713 44021
intro 44022
gen 44023
mp 1155 43976 44024
intro 44025
dne 44026
intro 44027
intro 44028
intro 44029
gen 44030
gen 44031
gen 44032
gen 44033
mp 1214 43975 44034
intro 44035
= 394 208
imp 44037 89
all 44038
spec 367 142 4713
= 246 591
imp 44041 89
all 44042
imp 44043 89
imp 1487 259
imp 44044 44045
spec 34003 183 34004
spec 44046 142 44047
spec 34007 17 34008
mp 16454 44049 16456
mp 33998 44048 44050
intro 16355
intro 44052
mp 1184 4713 44053
intro 44054
dne 44055
mp 1179 44051 44056
mp 1419 44040 44057
= 142 17
imp 1195 89
imp 44059 44060
imp 44061 89
* 208 142
+ 44063 127
= 44064 542
imp 44065 89
imp 21928 44066
imp 44067 89
* 208 17
+ 44069 5
= 44070 542
imp 44071 89
imp 188 44072
imp 44073 89
imp 1875 16287
imp 31594 44075
spec 229 142 4713
spec 44076 17 44077
* 6 127
+ 44079 17
= 44080 549
+ 58 142
= 44082 549
imp 44083 393
imp 44081 44084
imp 33624 44085
* 183 5
+ 44087 127
= 44088 720
* 183 1
+ 44090 394
= 44091 720
imp 44092 219
imp 44089 44093
imp 33649 44094
all 44095
= 820 591
imp 44097 89
all 44098
imp 44099 89
* 313 5
+ 44101 142
= 44102 753
= 617 753
imp 44104 219
imp 44103 44105
imp 44100 44106
all 44107
all 44108
= 599 2110
= 602 2110
imp 44111 219
imp 44110 44112
imp 597 44113
all 44114
all 44115
all 44116
= 599 2336
= 602 2336
imp 44119 219
imp 44118 44120
imp 597 44121
all 44122
all 44123
all 44124
all 44125
spec 611 542 4713
spec 44126 1 44127
spec 44117 5 44128
spec 44109 127 44129
spec 44096 17 44130
spec 44086 142 44131
mp 188 44132 4713
mp 44071 44133 4713
mp 44065 44134 4713
mp 2409 44078 44135
= 820 183
imp 44137 89
all 44138
imp 44139 89
+ 22266 142
= 44141 549
+ 58 17
= 44143 549
imp 44144 1875
imp 44142 44145
imp 44140 44146
= 1878 313
imp 44148 89
all 44149
imp 44150 89
+ 44087 394
= 44152 720
+ 44090 127
= 44154 720
imp 44155 219
imp 44153 44156
imp 44151 44157
all 44158
= 874 591
imp 44160 89
all 44161
imp 44162 89
+ 44101 542
= 44164 753
imp 44165 44105
imp 44163 44166
all 44167
all 44168
spec 44117 127 44128
spec 44169 5 44170
spec 44159 142 44171
spec 44147 17 44172
mp 21928 44173 4713
mp 44065 44174 4713
mp 44071 44175 4713
mp 31970 44136 44176
mp 44059 4713 44177
+ 44063 5
= 44064 44179
= 14845 42
imp 44181 44059
= 15082 13
imp 44183 23729
all 44184
spec 46 127 4713
spec 44185 5 44186
spec 44182 44063 44187
= 44141 1
= 44080 44143
subst 1397 142 17 44177 23324
refl 44070
law 44192
subst 44190 17 142 44191 44193
= 1 44080
subst 44195 44070 542 4713 44193
subst 15026 44070 44179 44194 44196
subst 44189 542 44179 44197 4713
mp 44180 44188 44198
mp 1195 44178 44199
intro 44200
intro 44201
mp 44071 4713 4713
intro 44203
intro 44204
mp 44073 4713 44205
intro 44206
dne 44207
mp 44071 44202 44208
intro 44209
mp 188 4713 4713
intro 44211
intro 44212
mp 44073 4713 44213
intro 44214
dne 44215
mp 188 44210 44216
intro 44217
+ 16796 17
= 44219 549
imp 44220 89
imp 2674 44221
imp 44222 89
subst 44223 394 208 4713 4713
mp 44074 44218 44224
intro 44225
mp 44065 4713 4713
intro 44227
intro 44228
mp 44067 4713 44229
intro 44230
dne 44231
mp 44065 44226 44232
intro 44233
mp 21928 4713 4713
intro 44235
intro 44236
mp 44067 4713 44237
intro 44238
dne 44239
mp 21928 44234 44240
intro 44241
+ 15058 142
= 44243 549
imp 44244 89
imp 824 44245
imp 44246 89
subst 44247 394 208 4713 4713
mp 44068 44242 44248
mp 44062 4713 44249
intro 44250
gen 44251
mp 44039 44058 44252
intro 44253
dne 44254
intro 44255
intro 44256
gen 44257
gen 44258
gen 44259
gen 44260
gen 44261
gen 44262
mp 1207 44036 44263
intro 44264
= 905 142
imp 44266 89
imp 453 44267
imp 44268 89
imp 44269 89
all 44270
imp 44271 89
imp 44272 89
all 44273
imp 44274 89
imp 259 44275
spec 917 5 4713
spec 44276 1 44277
mp 206 4713 42276
intro 44279
mp 16400 42192 44280
mp 259 44278 44281
imp 43754 89
imp 1233 206
imp 1194 89
all 44285
imp 44286 89
imp 389 44287
imp 44288 89
imp 44284 44289
imp 44290 89
imp 44291 89
all 44292
imp 44293 89
spec 44292 5 4713
imp 1153 43921
imp 1194 43826
all 44297
imp 43931 43852
all 44299
all 44300
spec 1164 127 4713
spec 44301 17 44302
spec 44298 5 44303
spec 44296 1 44304
mp 909 44305 4713
mp 1160 44295 44306
intro 44307
mp 44294 4713 44308
intro 44309
gen 44310
mp 911 4713 44311
intro 44312
dne 44313
mp 44283 4713 44314
intro 44315
gen 44316
mp 914 44282 44317
intro 44318
dne 44319
mp 1173 4713 44320
intro 44321
= 0 0
imp 206 44323
+ 39789 1
= 44325 17
imp 44326 89
imp 409 44327
imp 44328 89
imp 44329 89
all 44330
imp 44331 89
imp 259 44332
imp 44333 89
imp 44324 44334
imp 44335 89
spec 1171 0 4713
intro 16408
mp 44324 4713 44338
spec 42446 1 42447
mp 259 44340 4713
mp 16399 44341 41429
intro 44342
dne 44343
intro 44344
mp 44333 44339 44345
intro 44346
mp 44336 44337 44347
intro 44348
mp 1173 4713 44349
intro 44350
mp 207 44322 44351
intro 44352
dne 44353
gen 44354
gen 44355
mp 1175 44265 44356
intro 44357
spec 42446 17 42447
imp 201 259
imp 33994 44360
spec 34003 208 34004
spec 44361 17 44362
spec 34007 1 34008
mp 112 44364 36993
mp 250 44363 44365
mp 908 4713 43483
intro 44367
dne 44368
mp 453 44366 44369
mp 523 44359 44370
subst 920 17 0 4713 9978
mp 16449 44371 44372
intro 44373
dne 44374
intro 44375
mp 1144 4713 44376
spec 1154 1 4713
mp 909 44378 4713
intro 44379
intro 44380
mp 1157 44377 44381
intro 44382
intro 44383
gen 44384
gen 44385
gen 44386
gen 44387
mp 1165 44358 44388
intro 44389
+ 127 69
= 44391 1764
imp 44392 89
all 44393
imp 44394 89
imp 44395 89
all 44396
imp 44397 89
spec 1049 1 4713
spec 1048 5 44399
= 40672 1764
imp 44401 89
all 44402
imp 44403 89
imp 44404 89
all 44405
imp 44406 89
= 44391 1617
imp 44408 89
all 44409
imp 44410 89
imp 44411 89
all 44412
imp 44413 89
+ 142 163
= 44415 40688
imp 44416 89
all 44417
imp 44418 89
imp 44419 89
all 44420
imp 44421 89
= 44415 1649
imp 44423 89
all 44424
imp 44425 89
imp 44426 89
all 44427
imp 44428 89
imp 40687 44429
imp 44422 44430
+ 394 1084
= 44432 1096
imp 44433 89
all 44434
imp 44435 89
imp 44436 89
all 44437
imp 44438 89
= 44432 1087
imp 44440 89
all 44441
imp 44442 89
imp 44443 89
all 44444
imp 44445 89
imp 1094 44446
imp 44439 44447
all 44448
spec 1082 1 4713
spec 1081 5 44450
spec 44449 17 44451
spec 44431 0 44452
+ 127 70
= 40672 44454
imp 44455 89
all 44456
imp 44457 89
imp 44458 89
all 44459
imp 44460 89
spec 40696 5 40698
= 70 394
imp 44463 89
all 44464
imp 44465 89
imp 40097 40687
imp 44466 44467
= 268 542
imp 44469 89
all 44470
imp 44471 89
imp 40230 1094
imp 44472 44473
all 44474
spec 1116 1 4713
spec 1115 127 44476
spec 44475 17 44477
spec 44468 5 44478
mp 1126 4713 4713
intro 44480
intro 44481
mp 1128 4713 44482
intro 44483
dne 44484
mp 527 4713 4713
intro 44486
intro 44487
mp 1125 44485 44488
intro 44489
dne 44490
mp 527 44479 44491
mp 1061 44492 4713
mp 44461 44462 44493
mp 44414 44453 44494
spec 1119 1 4713
spec 1118 17 44496
mp 446 4713 4713
intro 44498
intro 44499
mp 1128 4713 44500
intro 44501
dne 44502
mp 446 44497 44503
mp 44407 44495 44504
mp 44398 44400 44505
mp 298 4713 44506
mp 527 4713 44491
imp 1306 446
imp 398 44509
all 44510
imp 44511 89
imp 44466 44512
imp 44513 89
imp 44514 89
imp 42780 44515
mp 44514 4713 4713
intro 44517
intro 44518
mp 44516 4713 44519
intro 44520
dne 44521
mp 44511 4713 4713
intro 44523
intro 44524
mp 44513 44522 44525
intro 44526
dne 44527
spec 44510 1 44528
= 1616 1764
imp 44530 89
all 44531
imp 44532 89
imp 44533 89
all 44534
imp 44535 89
spec 1048 127 44399
= 40946 1649
imp 44538 89
all 44539
imp 44540 89
imp 44541 89
all 44542
imp 44543 89
imp 40687 44544
imp 40953 44545
= 40958 1096
imp 44547 89
all 44548
imp 44549 89
imp 44550 89
all 44551
imp 44552 89
= 40958 1087
imp 44554 89
all 44555
imp 44556 89
imp 44557 89
all 44558
imp 44559 89
imp 1094 44560
imp 44553 44561
all 44562
spec 1081 127 44450
spec 44563 17 44564
spec 44546 0 44565
= 70 542
imp 44567 89
all 44568
imp 44569 89
imp 40198 40687
imp 44570 44571
= 268 549
imp 44573 89
all 44574
imp 44575 89
imp 16558 1094
imp 44576 44577
all 44578
spec 1115 142 44476
spec 44579 17 44580
spec 44572 127 44581
mp 398 44582 4713
imp 40120 40155
spec 40248 127 40249
spec 44584 17 44585
mp 1710 44586 4713
mp 43674 44583 44587
mp 40679 40699 44588
mp 1624 44566 44589
mp 446 44497 4713
mp 44407 44590 44591
mp 44536 44537 44592
mp 527 44529 44593
mp 398 44594 4713
intro 44595
intro 44596
gen 44597
mp 1131 44508 44598
intro 44599
mp 1134 44507 44600
intro 44601
intro 44602
intro 44603
gen 44604
gen 44605
gen 44606
gen 44607
mp 1143 44390 44608
intro 44609
= 1085 41453
imp 44611 89
all 44612
imp 44613 89
imp 44614 89
all 44615
imp 44616 89
+ 17 43786
= 44618 1040
imp 44619 89
all 44620
imp 44621 89
spec 44615 0 4713
= 40524 1764
spec 44620 1 4713
= 44618 1
= 163 1
+ 0 163
= 1 44628
= 44628 1
+ 0 16772
spec 3 16772 4713
= 44628 2
refl 1764
law 44634
subst 44633 70 16772 16820 44635
subst 44630 44631 16772 44632 44636
subst 44629 1764 16772 44637 44635
subst 44627 16772 1764 44638 16820
subst 42766 70 5 4713 42768
subst 1196 70 1764 44639 44640
= 44618 25
refl 40524
law 44643
subst 44642 38890 0 43792 44644
subst 44626 5309 5 41526 44645
subst 44626 5 1764 44641 44646
mp 44624 44625 44647
intro 44648
mp 44622 44623 44649
intro 44650
mp 44617 4713 44651
intro 44652
gen 44653
mp 978 4713 44654
intro 44655
dne 44656
intro 44657
gen 44658
gen 44659
mp 1120 44610 44660
intro 44661
= 40191 40426
imp 44663 89
all 44664
imp 44665 89
imp 44666 89
all 44667
imp 44668 89
+ 542 3528
+ 394 1858
= 44670 44671
imp 44672 89
all 44673
imp 44674 89
imp 44675 89
all 44676
imp 44677 89
* 549 378
+ 394 44679
= 44680 40426
imp 44681 89
all 44682
imp 44683 89
spec 44676 69 4713
* 542 69
+ 142 44686
+ 127 16994
= 44687 44688
spec 44682 70 4713
= 44680 1
* 16611 5
+ 142 44692
* 35913 17
+ 394 44694
= 44695 1
+ 127 16993
* 35913 5
+ 142 44698
= 44699 1
* 1 16907
+ 44701 127
* 549 163
+ 142 44703
= 1 44704
= 44704 1
+ 127 44701
spec 14846 44701 14847
= 44704 143
= 44703 1
* 542 16772
* 549 16774
= 44712 1
* 1 16611
* 5 35913
= 44715 59
spec 39041 17 39042
refl 44714
law 44718
subst 44716 16611 16907 44717 44719
* 15433 17
* 5 549
* 44722 1
* 5 800
= 44723 44724
spec 85 542 16791
spec 44725 17 44726
* 1469 17
* 4121 127
= 44729 16796
spec 39041 1 39042
refl 44728
law 44732
subst 44730 1469 15433 44731 44733
= 1 44729
* 3528 1
* 720 59
= 44736 44737
all 44738
spec 86 542 4713
spec 44739 1 44740
spec 16808 17 44741
subst 44735 44728 44711 44742 44733
subst 44713 44728 44721 44734 44743
subst 44713 44721 44714 44727 44744
subst 44713 44714 44701 44720 44745
= 44703 800
refl 16994
law 44748
subst 44747 70 16772 16820 44749
subst 44710 44711 44701 44746 44750
refl 44688
law 44752
subst 44709 16994 44701 44751 44753
subst 44706 44707 44702 44708 44754
subst 44705 44688 44702 44755 44753
= 44699 143
= 44698 1
* 17147 5
= 44759 1
* 17 15433
* 127 44722
= 44762 1
* 16772 542
spec 16844 542 16845
* 70 542
* 163 549
= 44767 39040
refl 44766
law 44769
subst 44768 70 16772 16820 44770
= 1 44767
spec 16856 542 16862
subst 44772 44766 44761 44773 44770
subst 44763 44766 44764 44771 44774
subst 44763 44764 44701 44765 44775
* 127 4121
= 44777 268
refl 16982
law 44779
subst 44778 1469 15433 44731 44780
* 127 800
= 17150 44782
spec 16860 542 16861
spec 44783 1 44784
subst 44760 16982 44761 44781 44785
subst 44760 44761 44701 44776 44786
= 44698 64
refl 16993
law 44789
subst 44788 16611 16907 44717 44790
subst 44758 16981 44701 44787 44791
refl 44697
law 44793
subst 44757 16993 44701 44792 44794
subst 44700 44707 44702 44708 44795
subst 44700 44702 44688 44756 44796
+ 142 64
= 16755 44798
= 1 35913
refl 16611
law 44801
subst 44800 16611 394 4713 44802
subst 44799 394 16611 44803 16888
subst 16883 44697 44688 44797 44804
subst 16952 1054 44688 44805 4713
+ 394 16772
= 44695 44807
refl 44693
law 44809
subst 44808 16611 394 4713 44810
subst 44696 1052 44688 44806 44811
* 5 16907
+ 44813 142
= 1 44695
+ 142 44813
spec 15083 44813 15084
= 44695 2405
= 44694 1
* 16907 5
* 17147 17
= 44821 1
* 17 16787
* 127 17095
= 44824 1
* 16918 542
spec 16922 542 16925
* 69 542
* 378 549
= 44829 39040
refl 44828
law 44831
subst 44830 69 16918 16930 44832
= 1 44829
spec 16936 542 16937
subst 44834 44828 44823 44835 44832
subst 44825 44828 44826 44833 44836
subst 44825 44826 44813 44827 44837
* 17 1599
* 127 16630
= 44840 268
spec 39041 5 39042
refl 44839
law 44843
subst 44841 1599 16787 44842 44844
spec 44783 5 44784
subst 44822 44839 44823 44845 44846
subst 44822 44823 44813 44838 44847
= 44694 16772
refl 44692
law 44850
subst 44849 16611 16907 44717 44851
subst 44819 44820 44813 44848 44852
subst 44818 44692 44813 44853 44810
subst 44696 44816 44814 44817 44854
subst 44815 44693 44814 44855 44810
= 44680 2405
= 44679 1
* 542 16918
* 549 1326
= 44860 1
* 5 16611
* 17 35913
= 44863 70
refl 44862
law 44865
subst 44864 16611 16907 44717 44866
* 16787 17
* 17 800
= 17098 44869
spec 16923 542 16924
spec 44870 17 44871
* 1599 17
* 16630 127
= 44874 16796
refl 44873
law 44876
subst 44875 1599 16787 44842 44877
= 1 44874
* 16630 1
* 549 70
= 44880 44881
spec 44739 5 44740
spec 44882 17 44883
subst 44879 44873 44859 44884 44877
subst 44861 44873 44868 44878 44885
subst 44861 44868 44862 44872 44886
subst 44861 44862 44813 44867 44887
= 44679 800
refl 44686
law 44890
subst 44889 69 16918 16930 44891
subst 44858 44859 44813 44888 44892
refl 44687
law 44894
subst 44857 44686 44813 44893 44895
subst 44691 44816 44814 44817 44896
subst 44691 44814 44693 44856 44897
subst 44691 44693 44688 44812 44898
mp 44689 44690 44899
intro 44900
mp 44684 44685 44901
intro 44902
mp 44678 4713 44903
intro 44904
gen 44905
mp 1057 4713 44906
intro 44907
dne 44908
mp 44669 4713 44909
intro 44910
gen 44911
mp 1060 4713 44912
intro 44913
dne 44914
mp 40755 4713 44915
intro 44916
gen 44917
mp 1110 4713 44918
intro 44919
dne 44920
intro 44921
intro 44922
gen 44923
gen 44924
gen 44925
gen 44926
mp 1117 44662 44927
intro 44928
spec 43672 1 4713
= 1087 1085
spec 43662 5 4713
+ 142 16257
= 1 44933
refl 1085
law 44935
subst 44934 1085 1087 4713 44936
mp 44931 44932 44937
intro 44938
mp 43664 44930 44939
intro 44940
mp 43674 4713 44941
intro 44942
gen 44943
mp 1090 4713 44944
intro 44945
dne 44946
mp 43667 4713 44947
intro 44948
gen 44949
mp 1093 4713 44950
intro 44951
dne 44952
intro 44953
gen 44954
gen 44955
gen 44956
mp 1107 44929 44957
intro 44958
= 16622 44671
imp 44960 89
all 44961
imp 44962 89
imp 44963 89
all 44964
imp 44965 89
+ 720 15204
+ 542 854
= 44967 44968
imp 44969 89
all 44970
imp 44971 89
imp 44972 89
all 44973
imp 44974 89
* 720 148
+ 549 44976
= 44977 44671
imp 44978 89
all 44979
imp 44980 89
spec 44973 150 4713
* 549 150
+ 542 44983
* 549 25
+ 142 44985
= 44984 44986
spec 44979 25 4713
= 44977 1
+ 35914 4121
* 720 142
+ 549 44991
+ 44992 15148
= 44993 1
+ 394 16630
+ 44995 4121
+ 542 16311
+ 44997 15148
= 44998 1
+ 40191 16630
+ 542 15148
+ 45001 16311
= 45002 1
+ 40426 16630
+ 16679 16311
= 45005 1
+ 17095 142
+ 39040 45007
* 720 150
+ 394 45009
= 1 45010
= 45010 1
+ 39040 17095
+ 142 45013
* 5 720
* 127 720
+ 45015 45016
+ 394 45017
= 45018 1
+ 142 17095
+ 39040 45020
+ 394 45016
+ 45015 45022
+ 45015 1
= 45023 45024
spec 15083 17095 15084
refl 45021
law 45027
subst 45025 45020 45007 45026 45028
+ 394 45024
+ 45015 2405
= 45030 45031
spec 15075 39040 15076
spec 45032 17095 45033
subst 45019 45021 45008 45029 45034
= 45010 2405
= 45009 1
* 549 42
* 720 1568
= 45039 1
+ 800 16630
+ 3528 16311
= 45042 1
+ 39040 16630
+ 45015 16311
= 45045 45024
* 1 720
= 1858 45047
spec 66 549 4713
spec 45048 17 45049
refl 45044
law 45051
subst 45046 16630 17095 45050 45052
+ 1 16311
= 45042 45054
spec 45048 1 45049
refl 45041
law 45057
subst 45055 800 39040 45056 45058
subst 45043 45044 45013 45053 45059
* 753 8
+ 15204 854
= 45061 45062
all 45063
spec 74 549 4713
spec 45064 1 45065
spec 39059 17 45066
subst 45040 45041 45013 45060 45067
= 45009 1858
refl 44985
law 45070
subst 45069 25 42 12753 45071
subst 45037 45038 45013 45068 45072
refl 44986
law 45074
subst 45036 44985 45013 45073 45075
subst 45012 45014 45008 45035 45076
subst 45011 44986 45008 45077 45075
+ 39040 142
+ 45079 17095
+ 45015 394
+ 45081 45016
= 45082 1
+ 45081 1
= 45084 45031
* 17 753
+ 45086 5
+ 45087 1
+ 45086 8
= 45088 45089
all 45090
spec 23 39040 4713
spec 45091 142 45092
spec 45085 17095 45093
subst 45083 45021 45008 45029 45094
+ 45079 16630
+ 45081 16311
= 45097 45084
refl 45096
law 45099
subst 45098 16630 17095 45050 45100
= 45005 45054
= 16679 1
+ 142 39040
spec 15083 39040 15084
= 16679 2405
refl 40426
law 45107
subst 45106 800 39040 45056 45108
subst 45103 45104 45079 45105 45109
refl 45004
law 45111
subst 45102 40426 45079 45110 45112
subst 45006 45096 45080 45101 45113
subst 45006 45080 45008 45095 45114
subst 45006 45008 44986 45078 45115
= 45002 45054
refl 45000
law 45118
subst 45117 40191 40426 4713 45119
subst 45003 45004 44986 45116 45120
+ 17095 394
+ 44722 45122
= 1 45002
+ 44722 394
+ 45125 17095
* 17 720
+ 45127 542
+ 45128 45016
= 45129 1
+ 394 17095
+ 44722 45131
+ 542 45016
+ 45127 45133
+ 45127 1
= 45134 45135
spec 14325 17095 14326
refl 45132
law 45138
subst 45136 45131 45122 45137 45139
+ 45128 1
+ 45127 2558
= 45141 45142
* 127 753
+ 45144 5
+ 45145 1
+ 45144 8
= 45146 45147
all 45148
spec 23 44722 4713
spec 45149 394 45150
spec 45143 17095 45151
subst 45130 45132 45123 45140 45152
+ 45125 16630
+ 45128 16311
= 45155 45141
refl 45154
law 45157
subst 45156 16630 17095 45050 45158
= 45001 1
+ 394 44722
spec 14325 44722 14326
= 45001 2558
spec 45048 5 45049
refl 40191
law 45165
subst 45163 4121 44722 45164 45166
subst 45160 45161 45125 45162 45167
subst 45117 40191 45125 45168 45119
subst 45003 45154 45126 45159 45169
subst 45003 45126 45123 45153 45170
subst 45124 45000 45123 45171 45119
+ 45122 44722
+ 45016 542
+ 45174 45127
= 45175 1
+ 17095 45125
+ 45016 45135
+ 45016 1
+ 45127 45179
= 45178 45180
* 142 753
+ 45182 8
+ 45182 1
+ 5 45184
= 45183 45185
all 45186
spec 34 17095 4713
spec 45187 44722 45188
spec 45181 394 45189
+ 17095 45161
+ 542 45127
+ 45016 45192
= 45193 45179
refl 45191
law 45195
subst 45194 45161 45125 45162 45196
+ 45174 1
+ 45016 2558
= 45198 45199
+ 45182 5
+ 45201 1
= 45202 45183
all 45203
spec 23 17095 4713
spec 45204 394 45205
spec 45200 44722 45206
subst 45176 45191 45177 45197 45207
subst 45176 45177 45123 45190 45208
+ 45122 4121
+ 45174 15148
= 45211 45198
refl 45210
law 45213
subst 45212 4121 44722 45164 45214
+ 1 15148
= 44998 45216
= 44997 1
= 44997 2558
refl 44995
law 45220
subst 45219 16630 17095 45050 45221
subst 45218 45131 45122 45137 45222
refl 44996
law 45224
subst 45217 44995 45122 45223 45225
subst 44999 45210 45173 45215 45226
subst 44999 45173 45123 45209 45227
subst 44999 45123 45000 45172 45228
subst 44999 45000 44986 45121 45229
= 44993 45216
refl 44990
law 45232
subst 45231 35914 44995 4713 45233
subst 44994 44996 44986 45230 45234
+ 17147 542
+ 44722 45236
= 1 44993
+ 45236 44722
* 142 720
+ 45240 549
+ 45241 45127
= 45242 1
+ 44722 542
+ 17147 45244
+ 45240 45135
+ 45240 1
+ 45127 45247
= 45246 45248
* 394 753
+ 45250 8
+ 45250 1
+ 5 45252
= 45251 45253
all 45254
spec 34 17147 4713
spec 45255 44722 45256
spec 45249 542 45257
+ 542 44722
+ 17147 45259
+ 549 45127
+ 45240 45261
= 45262 45247
spec 12932 44722 12933
refl 45260
law 45265
subst 45263 45259 45244 45264 45266
+ 45241 1
+ 45240 2446
= 45268 45269
+ 45250 5
+ 45271 1
= 45272 45251
all 45273
spec 23 17147 4713
spec 45274 542 45275
spec 45270 44722 45276
subst 45243 45260 45245 45267 45277
subst 45243 45245 45237 45258 45278
+ 45236 4121
+ 45241 15148
= 45281 45268
refl 45280
law 45283
subst 45282 4121 44722 45164 45284
= 44992 1
+ 542 17147
spec 12932 17147 12933
= 44992 2446
spec 45048 127 45049
refl 35914
law 45291
subst 45289 35913 17147 45290 45292
subst 45286 45287 45236 45288 45293
subst 45231 35914 45236 45294 45233
subst 44994 45280 45239 45285 45295
subst 44994 45239 45237 45279 45296
subst 45238 44990 45237 45297 45233
+ 44722 17147
+ 542 45299
+ 45127 45240
+ 549 45301
= 45302 1
+ 44722 45287
+ 549 45240
+ 45127 45305
= 45306 45135
refl 45304
law 45308
subst 45307 45287 45236 45288 45309
+ 549 45135
+ 45127 2446
= 45311 45312
spec 12581 44722 12582
spec 45313 17147 45314
subst 45303 45304 45237 45310 45315
= 44977 2446
= 44976 1
* 549 1568
* 720 1520
= 45320 1
+ 4121 35913
+ 15148 44991
= 45323 1
+ 44722 35913
+ 45127 44991
= 45326 45135
refl 45325
law 45328
subst 45327 35913 17147 45290 45329
+ 1 44991
= 45323 45331
refl 45322
law 45333
subst 45332 4121 44722 45164 45334
subst 45324 45325 45299 45330 45335
* 720 25
+ 15148 1858
= 45337 45338
spec 45064 5 45065
spec 45339 127 45340
subst 45321 45322 45299 45336 45341
= 44976 1858
refl 44983
law 45344
subst 45343 150 1568 41792 45345
subst 45318 45319 45299 45342 45346
refl 44984
law 45348
subst 45317 44983 45299 45347 45349
subst 44989 45300 45237 45316 45350
subst 44989 45237 44990 45298 45351
subst 44989 44990 44986 45235 45352
mp 44987 44988 45353
intro 45354
mp 44981 44982 45355
intro 45356
mp 44975 4713 45357
intro 45358
gen 45359
mp 44665 4713 45360
intro 45361
dne 45362
mp 44966 4713 45363
intro 45364
gen 45365
mp 44668 4713 45366
intro 45367
dne 45368
mp 40433 4713 45369
intro 45370
gen 45371
mp 1057 4713 45372
intro 45373
dne 45374
mp 40425 4713 45375
intro 45376
gen 45377
mp 1060 4713 45378
intro 45379
dne 45380
intro 45381
intro 45382
gen 45383
gen 45384
gen 45385
gen 45386
mp 1083 44959 45387
intro 45388
+ 127 161
= 1086 45390
imp 45391 89
all 45392
imp 45393 89
= 1086 161
imp 45395 89
all 45396
imp 45397 89
= 1053 12615
imp 45399 89
all 45400
imp 45401 89
imp 45402 1410
imp 40551 45403
= 1469 18
imp 45405 89
all 45406
imp 45407 89
= 1469 17
imp 45409 89
all 45410
imp 45411 89
imp 45408 45412
imp 40654 45413
all 45414
spec 1037 127 4713
spec 45415 17 45416
spec 45404 163 45417
= 163 163
spec 45396 5 4713
refl 163
law 45421
mp 45419 45420 45422
intro 45423
mp 45398 45418 45424
= 268 1039
spec 45392 1 4713
= 1084 1
= 1 45390
refl 1039
law 45430
subst 45429 1039 1040 4713 45431
+ 0 1084
= 1 45433
= 45433 1
+ 0 16796
spec 3 16796 4713
= 45433 2
refl 1040
law 45439
subst 45438 268 16796 43253 45440
subst 45435 45436 16796 45437 45441
subst 45434 1040 16796 45442 45440
subst 45428 16796 1040 45443 43253
subst 45428 1040 1039 45432 45444
mp 45426 45427 45445
intro 45446
mp 45394 45425 45447
mp 1111 4713 45448
intro 45449
gen 45450
mp 1043 4713 45451
intro 45452
dne 45453
mp 272 4713 45454
intro 45455
gen 45456
mp 1046 4713 45457
intro 45458
dne 45459
intro 45460
gen 45461
gen 45462
mp 1050 45389 45463
intro 45464
= 268 15506
imp 45466 89
all 45467
imp 45468 89
= 1086 18
imp 45470 89
all 45471
imp 45472 89
imp 45473 1587
imp 43317 45474
= 1053 18
imp 45476 89
all 45477
imp 45478 89
imp 45479 40551
imp 42927 45480
all 45481
spec 1032 17 4713
spec 45482 1 45483
spec 45475 5 45484
mp 1028 45485 4713
subst 1587 8 13 29813 4713
mp 45469 45486 45487
intro 45488
intro 45489
gen 45490
gen 45491
gen 45492
mp 1038 45465 45493
intro 45494
= 1086 1541
imp 45496 89
all 45497
+ 2145 1
= 45499 142
imp 45500 89
all 45501
imp 45502 89
spec 102 142 4713
subst 40654 0 17 44372 45504
intro 45505
= 128 0
imp 45507 89
all 45508
imp 45509 89
spec 987 17 4713
+ 0 142
= 35956 45512
imp 45513 89
all 45514
imp 45515 89
= 12616 28496
imp 45517 89
all 45518
imp 45519 89
imp 45520 28286
= 41969 18
imp 45522 89
all 45523
imp 45524 89
imp 45525 31543
all 45526
spec 181 17 4713
spec 45527 0 45528
spec 45521 127 45529
= 45499 45512
imp 45531 89
all 45532
imp 45533 89
= 35956 2145
imp 45535 89
all 45536
imp 45537 89
= 41339 12433
imp 45539 89
all 45540
imp 45541 89
+ 12433 1
= 45543 5
imp 45544 89
all 45545
imp 45546 89
imp 45547 41351
imp 45542 45548
spec 41365 1541 41366
spec 45549 9878 45550
= 1522 1541
= 35946 1
imp 45553 41351
spec 125 1522 4713
spec 45554 1541 45555
= 1 2145
refl 1541
law 45558
subst 45557 1541 1522 35970 45559
mp 45552 45556 45560
mp 45538 45551 45561
= 143 45512
imp 45563 89
all 45564
imp 45565 89
= 45543 394
imp 45567 89
all 45568
imp 45569 89
imp 28680 45547
imp 45570 45571
+ 26155 1
= 45573 17
imp 45574 89
all 45575
imp 45576 89
= 45573 5
imp 45578 89
all 45579
imp 45580 89
imp 123 45581
imp 45577 45582
all 45583
spec 140 1541 4713
spec 45584 127 45585
spec 45572 9878 45586
mp 45503 45587 4713
= 127 9878
imp 9718 28680
spec 125 127 4713
spec 45590 9878 45591
= 1 45512
spec 3 127 4713
refl 9878
law 45595
subst 45593 9878 127 45594 45596
mp 45589 45592 45597
mp 45566 45588 45598
mp 45534 45562 45599
mp 45516 45530 45600
mp 45510 45511 45601
mp 919 45506 45602
intro 45603
= 16263 142
imp 45605 89
all 45606
imp 45607 89
= 45499 1051
imp 45609 89
all 45610
imp 45611 89
= 45543 16611
imp 45613 89
all 45614
imp 45615 89
+ 16611 1
= 45617 5
imp 45618 89
all 45619
imp 45620 89
imp 45621 45547
imp 45616 45622
spec 45584 1086 45585
spec 45623 127 45624
= 1541 1086
imp 30843 45547
spec 125 1541 4713
spec 45627 1086 45628
= 1 1051
refl 1086
law 45631
subst 45630 1086 1541 4713 45632
mp 45626 45629 45633
mp 45612 45625 45634
= 43815 142
imp 45636 89
all 45637
imp 45638 89
= 16263 16257
imp 45640 89
all 45641
imp 45642 89
= 45617 16277
imp 45644 89
all 45645
imp 45646 89
+ 16277 1
= 45648 5
imp 45649 89
all 45650
imp 45651 89
imp 45652 45621
imp 45647 45653
+ 35913 1
= 45655 17
imp 45656 89
all 45657
imp 45658 89
= 45655 5
imp 45660 89
all 45661
imp 45662 89
imp 123 45663
imp 45659 45664
all 45665
spec 140 1086 4713
spec 45666 1084 45667
spec 45654 127 45668
= 2558 542
imp 45670 89
all 45671
imp 45672 89
= 45617 1599
imp 45674 89
all 45675
imp 45676 89
imp 123 45677
imp 45673 45678
+ 16630 1
= 45680 4121
imp 45681 89
all 45682
imp 45683 89
imp 123 45684
imp 22648 45685
all 45686
= 15149 163
imp 45688 89
all 45689
imp 45690 89
imp 123 45691
imp 2622 45692
all 45693
all 45694
spec 172 142 4713
spec 45695 142 45696
spec 45687 1 45697
spec 45679 5 45698
spec 107 142 4713
mp 41386 45699 45700
imp 302 294
spec 221 5 4713
spec 45702 1 45703
mp 215 45704 4713
mp 219 45701 45705
mp 45643 45669 45706
= 1084 127
= 16257 1
imp 45709 45652
spec 125 1084 4713
spec 45710 127 45711
mp 45708 45712 4713
mp 45639 45707 45713
mp 45608 45635 45714
mp 45503 45604 45715
mp 43321 4713 45716
intro 45717
= 1469 142
imp 45719 89
all 45720
imp 45721 89
spec 45720 1 4713
= 41225 2145
= 35968 14845
= 1599 142
imp 45725 45726
+ 1 16630
= 45728 13
= 16630 5
imp 45729 45730
all 45731
spec 46 1053 4713
spec 45732 127 45733
spec 45727 142 45734
= 1702 1
+ 16257 1053
+ 16277 1599
= 45738 1
* 394 25
* 542 150
= 45741 1
= 45741 1469
refl 45740
law 45744
subst 45743 25 5 4713 45745
subst 45742 1051 2145 4713 45746
= 1 45741
* 542 128
+ 16277 1469
= 45749 45750
* 549 8
+ 4121 800
= 45752 45753
all 45754
spec 74 394 4713
spec 45755 17 45756
spec 45751 1 45757
subst 45748 45740 45737 45758 45745
subst 45739 45740 2145 45747 45759
= 1702 35968
= 1 16277
refl 16257
law 45763
subst 45762 16257 142 4713 45764
refl 41225
law 45766
subst 45761 142 16257 45765 45767
subst 45736 45737 2145 45760 45768
mp 45724 45735 45769
mp 43318 45723 45770
intro 45771
mp 45722 4713 45772
intro 45773
gen 45774
mp 122 4713 45775
intro 45776
dne 45777
mp 43321 4713 45778
intro 45779
mp 215 45718 45780
intro 45781
dne 45782
mp 43321 4713 45783
intro 45784
gen 45785
mp 45498 4713 45786
intro 45787
dne 45788
mp 43317 4713 45789
intro 45790
gen 45791
mp 271 4713 45792
intro 45793
dne 45794
intro 45795
intro 45796
gen 45797
gen 45798
gen 45799
mp 1033 45495 45800
intro 45801
mp 1004 4713 4713
intro 45803
intro 45804
mp 1006 4713 45805
intro 45806
dne 45807
mp 298 4713 4713
intro 45809
intro 45810
mp 1003 45808 45811
intro 45812
dne 45813
mp 298 4713 45814
mp 1006 4713 44500
intro 45816
dne 45817
mp 446 4713 45818
imp 527 446
imp 398 45820
all 45821
imp 45822 89
imp 42660 45823
imp 45824 89
imp 45825 89
imp 42780 45826
mp 45825 4713 4713
intro 45828
intro 45829
mp 45827 4713 45830
intro 45831
dne 45832
mp 45822 4713 4713
intro 45834
intro 45835
mp 45824 45833 45836
intro 45837
dne 45838
spec 45821 1 45839
mp 527 45840 4713
mp 446 45841 4713
intro 45842
intro 45843
gen 45844
mp 1010 45819 45845
intro 45846
mp 1013 45815 45847
intro 45848
intro 45849
gen 45850
gen 45851
gen 45852
mp 1020 45802 45853
intro 45854
mp 102 4713 43094
spec 92 1 4713
mp 92 4713 45857
intro 20461
gen 45859
mp 991 45858 45860
intro 45861
mp 994 45856 45862
intro 45863
gen 45864
mp 998 45855 45865
intro 45866
spec 229 1 4713
spec 228 0 45868
mp 986 45869 4713
mp 112 45870 36993
intro 45871
gen 45872
mp 988 45867 45873
intro 45874
= 3419 17
imp 45876 89
all 45877
imp 45878 89
= 128 163
imp 45880 89
all 45881
imp 45882 89
= 143 161
imp 45884 89
all 45885
imp 45886 89
= 162 5
imp 45888 89
all 45889
imp 45890 89
imp 45891 665
imp 45887 45892
spec 33758 70 33759
spec 45893 5 45894
= 143 1084
imp 45896 89
all 45897
imp 45898 89
imp 259 45899
spec 289 17 4713
spec 45900 1 45901
mp 259 45902 44281
mp 45883 45895 45903
imp 44627 45891
spec 125 70 4713
spec 45905 5 45906
mp 976 45907 4713
mp 45879 45904 45908
intro 45909
= 163 268
subst 45911 1 0 4713 42768
subst 44627 38890 0 43792 45912
subst 1196 70 0 45913 44640
mp 939 4713 45914
intro 45915
mp 207 45910 45916
mp 132 4713 45917
intro 45918
gen 45919
mp 978 4713 45920
intro 45921
dne 45922
intro 45923
intro 45924
gen 45925
gen 45926
mp 983 45875 45927
intro 45928
= 246 959
imp 45930 89
all 45931
imp 45932 89
imp 964 259
imp 45933 45934
spec 34003 959 34004
spec 45935 1 45936
spec 117 51 4713
mp 45933 45937 45938
mp 964 4713 4713
intro 45940
intro 45941
mp 972 4713 45942
intro 45943
dne 45944
mp 964 45939 45945
intro 45946
gen 45947
mp 975 45929 45948
intro 45949
imp 933 89
all 45951
imp 45952 89
imp 43811 89
all 45954
imp 45955 89
spec 45954 1 4713
imp 1153 43811
imp 1194 43838
all 45959
imp 43931 43864
all 45961
all 45962
spec 937 127 4713
spec 45963 17 45964
spec 45960 5 45965
spec 45958 1 45966
mp 909 45967 4713
mp 933 45957 45968
intro 45969
mp 45956 4713 45970
intro 45971
gen 45972
mp 911 4713 45973
intro 45974
dne 45975
mp 45953 4713 45976
intro 45977
gen 45978
mp 914 44282 45979
intro 45980
dne 45981
mp 956 4713 45982
intro 45983
imp 206 30192
+ 59 17
= 45986 17
imp 45987 89
all 45988
imp 45989 89
imp 45990 89
imp 201 45991
imp 45992 89
imp 259 45993
imp 45994 89
imp 45985 45995
imp 45996 89
spec 954 5 4713
mp 45985 4713 30229
mp 45994 45999 44345
intro 46000
mp 45997 45998 46001
intro 46002
mp 956 4713 46003
intro 46004
mp 207 45984 46005
intro 46006
dne 46007
gen 46008
gen 46009
mp 958 45950 46010
intro 46011
mp 921 4713 44376
mp 453 4713 44369
spec 924 5 4713
mp 908 4713 43946
intro 46016
dne 46017
mp 906 46015 46018
intro 46019
mp 926 46014 46020
intro 46021
intro 46022
mp 930 46013 46023
intro 46024
intro 46025
gen 46026
gen 46027
gen 46028
gen 46029
mp 938 46012 46030
intro 46031
mp 259 33990 4713
imp 3426 89
all 46034
imp 46035 89
imp 43761 89
all 46037
imp 46038 89
+ 44090 5
= 46040 142
imp 46041 89
all 46042
imp 46043 89
imp 46044 89
imp 33904 46045
imp 46046 89
imp 46047 89
all 46048
spec 330 1 4713
spec 329 17 46050
+ 44101 1
= 46052 394
imp 46053 89
imp 34267 46054
imp 46055 89
imp 46056 89
all 46057
imp 46058 89
imp 46059 89
all 46060
imp 46061 89
+ 598 1
= 46063 542
imp 46064 89
imp 2300 46065
imp 46066 89
imp 46067 89
all 46068
imp 46069 89
imp 46070 89
all 46071
imp 46072 89
spec 46071 1 4713
imp 616 46042
imp 46075 89
spec 46057 5 4713
mp 616 4713 4713
mp 46041 46078 4713
intro 46079
mp 46076 46077 46080
intro 46081
mp 46059 46074 46082
intro 46083
mp 46073 4713 46084
intro 46085
gen 46086
mp 46043 4713 46087
intro 46088
dne 46089
intro 46090
mp 46044 4713 4713
intro 46092
intro 46093
mp 46046 4713 46094
intro 46095
dne 46096
mp 46044 46091 46097
intro 46098
mp 33904 4713 4713
intro 46100
intro 46101
mp 46046 4713 46102
intro 46103
dne 46104
mp 33904 46099 46105
intro 46106
mp 46047 46107 4713
mp 46062 4713 46108
intro 46109
gen 46110
mp 46049 46051 46111
intro 46112
dne 46113
subst 46039 208 5 12516 46114
mp 46036 4713 46115
intro 46116
gen 46117
mp 211 46033 46118
intro 46119
dne 46120
intro 46121
gen 46122
gen 46123
mp 918 46032 46124
intro 46125
imp 33904 839
all 46127
imp 2785 890
all 46129
all 46130
imp 46131 89
all 46132
imp 46133 89
imp 46134 89
all 46135
imp 46136 89
imp 46128 46137
imp 900 46138
all 46139
imp 2027 1501
all 46141
imp 3569 1894
all 46143
all 46144
imp 46145 89
all 46146
imp 46147 89
imp 46148 89
all 46149
imp 46150 89
imp 46142 46151
ind 900
imp 20710 836
imp 3569 46154
all 46155
all 46156
imp 46157 89
all 46158
imp 46159 89
spec 46149 0 4713
imp 20779 1498
imp 3569 46162
all 46163
all 46164
spec 46158 0 4713
mp 46165 46166 20885
intro 46167
mp 46160 46161 46168
intro 46169
intro 46170
mp 46152 46153 46171
imp 1893 89
all 46173
imp 46174 89
imp 317 46175
spec 46176 1 4713
mp 33904 46177 34193
intro 46178
gen 46179
mp 841 4713 46180
imp 2797 37753
all 46182
all 46183
imp 46184 89
all 46185
imp 46186 89
imp 46187 89
all 46188
imp 46189 89
imp 3986 4577
all 46191
all 46192
imp 46193 89
all 46194
imp 46195 89
imp 46196 89
all 46197
imp 46198 89
imp 889 89
all 46200
imp 46201 89
imp 34267 46202
spec 46203 17 4713
mp 34263 46204 34273
imp 355 38018
imp 17221 46206
all 46207
all 46208
imp 46209 89
all 46210
imp 46211 89
imp 46212 89
all 46213
imp 46214 89
imp 355 4255
imp 9455 46216
all 46217
all 46218
imp 46219 89
all 46220
imp 46221 89
imp 46222 89
all 46223
imp 46224 89
= 8 3059
imp 46226 89
all 46227
imp 46228 89
imp 46229 818
imp 17363 38106
imp 46231 89
imp 46230 46232
imp 46233 89
imp 46234 89
imp 17359 46235
imp 46236 89
imp 46237 89
all 46238
imp 46239 89
imp 355 46240
imp 19716 46241
all 46242
all 46243
imp 46244 89
all 46245
imp 46246 89
imp 46247 89
all 46248
imp 46249 89
imp 18726 4255
imp 9455 46251
all 46252
all 46253
imp 46254 89
all 46255
imp 46256 89
spec 46248 5 4713
spec 46255 1 4713
imp 19956 4250
imp 46260 89
imp 46261 89
all 46262
imp 46263 89
imp 1968 46264
imp 4588 46265
imp 762 46240
imp 4208 46267
all 46268
spec 46269 5 4713
spec 46266 1 46270
mp 2871 46271 4713
mp 558 46272 34482
intro 46273
mp 2871 46274 20154
mp 38018 4713 46275
intro 46276
imp 4238 2410
= 4108 3059
imp 4244 46279
imp 46280 89
imp 46278 46281
imp 46282 89
imp 46283 89
imp 20171 46284
imp 46285 89
imp 46286 89
all 46287
imp 46288 89
imp 20225 4250
imp 46290 89
imp 46291 89
all 46292
imp 46293 89
subst 46294 142 1 34557 4713
subst 46289 549 5 20210 46295
mp 38018 4713 46296
intro 46297
mp 19871 46277 46298
intro 46299
dne 46300
intro 46301
intro 46302
gen 46303
gen 46304
mp 46209 46259 46305
intro 46306
mp 46257 46258 46307
intro 46308
intro 46309
mp 34298 46310 34579
intro 46311
mp 17551 46312 34587
intro 46313
mp 34301 46314 4713
mp 46250 4713 46315
intro 46316
gen 46317
mp 34303 4713 46318
intro 46319
dne 46320
mp 46225 4713 46321
intro 46322
gen 46323
mp 34306 34358 46324
intro 46325
dne 46326
mp 46215 4713 46327
intro 46328
gen 46329
mp 42104 46205 46330
intro 46331
dne 46332
mp 46199 4713 46333
intro 46334
gen 46335
mp 895 4713 46336
intro 46337
dne 46338
mp 46190 4713 46339
intro 46340
gen 46341
mp 898 46181 46342
intro 46343
dne 46344
intro 46345
intro 46346
gen 46347
mp 46140 46172 46348
gen 46349
gen 46350
gen 46351
mp 904 46126 46352
intro 46353
imp 1968 89
all 46355
spec 22929 5 22942
= 184 2881
imp 46358 89
all 46359
imp 46360 89
+ 2886 17
= 549 46362
imp 46363 89
all 46364
imp 46365 89
imp 46366 89
imp 46361 46367
imp 46368 89
imp 37277 119
imp 46369 46370
= 184 31629
imp 46372 89
all 46373
imp 46374 89
+ 31634 17
= 720 46376
imp 46377 89
all 46378
imp 46379 89
imp 46380 89
imp 46375 46381
imp 46382 89
= 7 31629
imp 46384 89
all 46385
imp 46386 89
+ 31634 5
= 720 46388
imp 46389 89
all 46390
imp 46391 89
imp 46392 89
imp 46387 46393
imp 46394 89
imp 46395 119
imp 46383 46396
all 46397
spec 22891 17 22912
spec 46398 1 46399
spec 46371 5 46400
imp 23865 37277
imp 16247 46402
imp 713 20039
all 46404
spec 46405 17 4713
spec 46403 1 46406
mp 1799 46407 4713
mp 1968 46408 4713
mp 1943 46401 46409
mp 19076 46410 4713
subst 23865 1 5 46411 4713
mp 22086 4713 46412
intro 46413
gen 46414
mp 46356 46357 46415
intro 46416
dne 46417
intro 46418
intro 46419
intro 46420
gen 46421
gen 46422
gen 46423
gen 46424
gen 46425
gen 46426
gen 46427
mp 787 46354 46428
intro 46429
imp 393 298
imp 259 46431
all 46432
= 41387 5
imp 46434 89
all 46435
imp 46436 89
imp 46437 89
imp 46433 46438
imp 46439 89
imp 46440 89
imp 259 46441
imp 46442 89
imp 46443 89
all 46444
+ 10235 1
= 46446 5
imp 46447 89
all 46448
imp 46449 89
imp 46450 89
imp 301 46451
imp 46452 89
imp 46453 89
imp 259 46454
imp 46455 89
imp 46456 89
all 46457
imp 46458 89
spec 311 128 4713
spec 46459 5 46460
imp 2863 34319
all 46462
all 46463
imp 46464 89
imp 2103 46465
imp 46466 89
imp 46467 89
all 46468
imp 46469 89
imp 46470 89
all 46471
imp 46472 89
imp 729 680
imp 713 46474
all 46475
all 46476
imp 46477 89
all 46478
imp 817 298
imp 259 46480
all 46481
imp 762 680
imp 2863 46483
all 46484
all 46485
imp 46486 89
all 46487
imp 46488 89
imp 31594 46489
imp 46482 46490
imp 259 46491
imp 2812 680
imp 541 46493
all 46494
all 46495
imp 46496 89
all 46497
imp 46498 89
imp 28143 46499
imp 301 46500
imp 259 46501
all 46502
imp 21785 680
imp 541 46504
all 46505
all 46506
imp 46507 89
all 46508
imp 46509 89
imp 18947 46510
imp 301 46511
imp 259 46512
all 46513
all 46514
spec 693 142 4713
spec 46515 127 46516
spec 46503 17 46517
spec 46492 1 46518
mp 259 46519 4713
mp 46433 46520 4713
= 2405 4524
imp 46522 89
all 46523
imp 46524 89
= 2558 10235
imp 46526 89
all 46527
imp 46528 89
imp 46450 31594
imp 46529 46530
imp 123 28143
imp 31616 46532
all 46533
spec 140 142 4713
spec 46534 12615 46535
spec 46531 1 46536
= 12615 12615
spec 46523 5 4713
refl 12615
law 46540
mp 46538 46539 46541
intro 46542
mp 46525 46537 46543
mp 46437 46544 4713
mp 28680 46521 46545
imp 2812 355
imp 2871 46547
all 46548
all 46549
imp 46550 89
imp 21109 46551
imp 46552 89
imp 46553 89
all 46554
imp 46555 89
imp 46556 89
all 46557
imp 46558 89
* 593 127
s 46560
= 592 46561
imp 46562 89
all 46563
imp 46564 89
* 1 46561
+ 46566 142
= 5 46567
imp 46568 89
all 46569
imp 46570 89
imp 46571 89
imp 46565 46572
imp 46573 89
= 142 2958
imp 46575 89
all 46576
imp 46577 89
imp 46578 89
imp 2956 46579
imp 46580 89
= 127 2958
imp 46582 89
all 46583
imp 46584 89
imp 46585 89
imp 2956 46586
imp 46587 89
imp 46581 46588
imp 2863 46589
all 46590
all 46591
imp 46592 89
imp 46574 46593
imp 46594 89
imp 46595 89
all 46596
imp 817 446
imp 259 46598
all 46599
imp 1875 527
imp 259 46601
all 46602
* 1877 142
s 46604
= 184 46605
imp 46606 89
all 46607
imp 46608 89
* 1 46605
+ 46610 17
= 5 46611
imp 46612 89
all 46613
imp 46614 89
imp 46615 89
imp 46609 46616
imp 46617 89
= 394 551
imp 46619 89
all 46620
imp 46621 89
imp 46622 89
imp 548 46623
imp 46624 89
imp 46625 565
imp 2871 46626
all 46627
all 46628
imp 46629 89
imp 46618 46630
imp 46631 89
imp 46632 89
all 46633
imp 46634 89
imp 294 46635
imp 46603 46636
imp 523 46637
imp 294 398
imp 259 46639
all 46640
= 5 19069
imp 46642 89
all 46643
imp 46644 89
imp 46645 89
imp 19068 46646
imp 46647 89
= 542 722
imp 46649 89
all 46650
imp 46651 89
imp 46652 89
imp 719 46653
imp 46654 89
= 127 722
imp 46656 89
all 46657
imp 46658 89
imp 46659 89
imp 719 46660
imp 46661 89
imp 46655 46662
imp 541 46663
all 46664
all 46665
imp 46666 89
imp 46648 46667
imp 46668 89
imp 46669 89
all 46670
imp 46671 89
imp 393 46672
imp 46641 46673
imp 389 46674
all 46675
spec 581 1 4713
spec 580 5 46677
spec 46676 127 46678
spec 46638 17 46679
mp 255 46680 4713
mp 46600 46681 4713
= 46446 17
imp 46683 89
all 46684
imp 46685 89
= 128 10235
imp 46687 89
all 46688
imp 46689 89
= 143 10280
imp 46691 89
all 46692
imp 46693 89
+ 10280 1
= 46695 5
imp 46696 89
all 46697
imp 46698 89
imp 46699 665
imp 46694 46700
spec 33758 4524 33759
spec 46701 5 46702
= 39940 4524
spec 46688 394 4713
spec 12751 394 12752
mp 46704 46705 46706
intro 46707
mp 46690 46703 46708
mp 46686 46709 4713
mp 132 46682 46710
imp 2612 355
imp 2952 46712
all 46713
all 46714
imp 46715 89
imp 4290 46716
imp 46717 89
imp 46718 89
all 46719
imp 46720 89
imp 46721 89
all 46722
imp 46723 89
spec 46722 1 4713
imp 762 46588
imp 2863 46726
all 46727
all 46728
imp 46729 89
imp 46574 46730
imp 46731 89
spec 46554 17 4713
mp 46574 4713 4713
= 394 2035
imp 46735 89
all 46736
imp 46737 89
imp 46738 89
imp 2033 46739
imp 46740 89
= 142 2035
imp 46742 89
all 46743
imp 46744 89
imp 46745 89
imp 2033 46746
imp 46747 89
imp 46741 46748
imp 2616 46749
= 394 722
imp 46751 89
all 46752
imp 46753 89
imp 46754 89
imp 719 46755
imp 46756 89
imp 46655 46757
imp 2952 46758
all 46759
spec 46760 5 4713
spec 46750 1 46761
mp 2863 46762 4713
imp 2119 46741
imp 2616 46764
imp 2612 46655
imp 2952 46766
all 46767
spec 46768 5 4713
spec 46765 1 46769
mp 2863 46770 4713
mp 762 46771 4713
mp 46581 46763 46772
intro 46773
intro 46774
gen 46775
gen 46776
mp 46729 46734 46777
intro 46778
mp 46732 46733 46779
intro 46780
mp 46556 46725 46781
intro 46782
intro 46783
mp 46592 4713 4713
intro 46785
intro 46786
mp 46594 4713 46787
intro 46788
dne 46789
mp 46592 46784 46790
intro 46791
intro 46734
intro 46793
mp 46594 4713 46794
intro 46795
dne 46796
mp 46574 46792 46797
intro 46798
mp 46595 46799 4713
mp 46724 4713 46800
intro 46801
gen 46802
mp 46597 46711 46803
intro 46804
dne 46805
mp 46559 4713 46806
intro 46807
gen 46808
mp 46479 46546 46809
intro 46810
dne 46811
intro 46812
mp 46437 4713 4713
intro 46814
intro 46815
mp 46439 4713 46816
intro 46817
dne 46818
mp 46437 46813 46819
intro 46820
mp 46433 4713 4713
intro 46822
intro 46823
mp 46439 4713 46824
intro 46825
dne 46826
mp 46433 46821 46827
intro 46828
mp 46440 4713 4713
intro 46830
intro 46831
mp 46442 4713 46832
intro 46833
dne 46834
mp 46440 46829 46835
intro 46836
mp 259 4713 4713
intro 46838
intro 46839
mp 46442 4713 46840
intro 46841
dne 46842
mp 259 46837 46843
intro 46844
mp 46443 46845 4713
mp 46473 4713 46846
intro 46847
gen 46848
mp 46445 46461 46849
intro 46850
dne 46851
gen 46852
gen 46853
gen 46854
gen 46855
mp 746 46430 46856
intro 46857
imp 729 46588
imp 1239 46859
all 46860
all 46861
imp 46862 89
all 46863
imp 46864 89
imp 294 46865
all 46866
spec 46866 5 4713
mp 43364 46868 43382
intro 46869
= 184 591
imp 46871 89
all 46872
imp 46873 89
imp 46874 46859
all 46875
all 46876
imp 46877 89
all 46878
imp 46879 89
imp 453 46880
imp 46866 46881
all 46882
imp 3569 681
all 46884
all 46885
imp 46886 89
all 46887
imp 46888 89
imp 20871 46889
ind 46866
imp 2965 20710
imp 3569 46892
all 46893
all 46894
spec 46887 0 4713
mp 46895 46896 20885
intro 46897
intro 46898
mp 46890 46891 46899
mp 294 4713 4713
imp 762 565
imp 2785 46902
all 46903
all 46904
imp 46905 89
all 46906
imp 46907 89
imp 2042 89
all 46909
spec 22962 5 22975
imp 2812 46662
imp 2797 46912
all 46913
all 46914
imp 46915 89
all 46916
imp 46917 89
= 5 36488
imp 46919 89
all 46920
imp 46921 89
imp 46922 89
imp 36487 46923
imp 46924 89
imp 46757 46662
imp 713 46926
all 46927
all 46928
imp 46929 89
imp 46925 46930
imp 46931 89
imp 46932 89
all 46933
imp 817 1306
imp 259 46935
all 46936
= 5 36524
imp 46938 89
all 46939
imp 46940 89
imp 46941 89
imp 36523 46942
imp 46943 89
= 542 755
imp 46945 89
all 46946
imp 46947 89
imp 46948 89
imp 752 46949
imp 46950 89
= 127 755
imp 46952 89
all 46953
imp 46954 89
imp 46955 89
imp 752 46956
imp 46957 89
imp 46951 46958
imp 2863 46959
all 46960
all 46961
imp 46962 89
imp 46944 46963
imp 46964 89
imp 46965 89
all 46966
imp 46967 89
imp 817 46968
imp 46937 46969
imp 1419 46970
imp 294 1780
imp 259 46972
all 46973
= 5 22079
imp 46975 89
all 46976
imp 46977 89
imp 46978 89
imp 22078 46979
imp 46980 89
= 549 2805
imp 46982 89
all 46983
imp 46984 89
imp 46985 89
imp 2803 46986
imp 46987 89
= 127 2805
imp 46989 89
all 46990
imp 46991 89
imp 46992 89
imp 2803 46993
imp 46994 89
imp 46988 46995
imp 541 46996
all 46997
all 46998
imp 46999 89
imp 46981 47000
imp 47001 89
imp 47002 89
all 47003
imp 47004 89
imp 1875 47005
imp 46974 47006
imp 1464 47007
all 47008
imp 32106 565
imp 541 47010
all 47011
all 47012
imp 47013 89
imp 537 47014
imp 47015 89
imp 47016 89
all 47017
imp 47018 89
imp 294 47019
imp 530 47020
imp 523 47021
all 47022
all 47023
spec 581 5 4713
spec 47024 127 47025
spec 47009 17 47026
spec 46971 1 47027
mp 389 47028 4713
imp 871 1306
imp 259 47030
spec 47031 1 4713
mp 259 47032 4713
= 143 542
imp 47034 89
all 47035
imp 47036 89
imp 28680 123
imp 43462 47038
spec 140 1 4713
spec 139 127 47040
spec 47039 394 47041
mp 393 47042 4713
mp 47037 47043 4713
mp 1875 47033 47044
intro 47045
intro 47046
gen 47047
mp 401 47029 47048
imp 18947 123
imp 20140 47050
spec 139 542 47040
spec 47051 127 47052
imp 21756 36655
imp 762 4564
all 47055
imp 22936 24242
all 47057
all 47058
spec 586 542 4713
spec 47059 394 47060
spec 47056 17 47061
spec 47054 1 47062
mp 2042 47063 4713
mp 871 47053 47064
mp 2551 47065 4713
mp 393 47049 47066
imp 2612 46958
imp 3986 47068
all 47069
all 47070
imp 47071 89
all 47072
imp 47073 89
spec 47072 1 4713
imp 27824 89
= 542 2196
imp 47077 89
all 47078
imp 47079 89
imp 47080 89
imp 2194 47081
imp 47082 89
= 142 2196
imp 47084 89
all 47085
imp 47086 89
imp 47087 89
imp 2194 47088
imp 47089 89
imp 47083 47090
imp 2444 47091
= 394 2805
imp 47093 89
all 47094
imp 47095 89
imp 47096 89
imp 2803 47097
imp 47098 89
imp 46988 47099
imp 2871 47100
all 47101
spec 47102 5 4713
spec 47092 1 47103
mp 713 47104 4713
imp 2345 47083
imp 2444 47106
imp 3218 46988
imp 2871 47108
all 47109
spec 47110 5 4713
spec 47107 1 47111
mp 713 47112 4713
mp 2812 47113 4713
mp 46757 47105 47114
intro 47115
spec 20142 394 20143
spec 20149 394 20150
mp 2797 47118 4713
mp 38211 47117 47119
mp 47076 47120 4713
mp 713 47116 47121
mp 46662 4713 47122
intro 47123
= 142 2462
imp 47125 89
all 47126
imp 47127 89
imp 47128 89
imp 2460 47129
imp 47130 89
subst 940 5 394 4713 6639
= 7 23000
imp 47133 89
all 47134
imp 47135 89
+ 23005 5
= 2110 47137
imp 47138 89
all 47139
imp 47140 89
imp 47141 89
imp 47136 47142
imp 47143 89
= 142 35485
imp 47145 89
all 47146
imp 47147 89
imp 47148 89
imp 35484 47149
imp 47150 89
= 592 23000
imp 47152 89
all 47153
imp 47154 89
+ 23005 142
= 2110 47156
imp 47157 89
all 47158
imp 47159 89
imp 47160 89
imp 47155 47161
imp 47162 89
= 820 23054
imp 47164 89
all 47165
imp 47166 89
+ 23059 394
= 2336 47168
imp 47169 89
all 47170
imp 47171 89
imp 47172 89
imp 47167 47173
imp 47174 89
= 7 23054
imp 47176 89
all 47177
imp 47178 89
+ 23059 5
= 2336 47180
imp 47181 89
all 47182
imp 47183 89
imp 47184 89
imp 47179 47185
imp 47186 89
imp 47187 9718
imp 47175 47188
= 184 23433
imp 47190 89
all 47191
imp 47192 89
+ 23438 17
= 3059 47194
imp 47195 89
all 47196
imp 47197 89
imp 47198 89
imp 47193 47199
imp 47200 89
= 7 23433
imp 47202 89
all 47203
imp 47204 89
+ 23438 5
= 3059 47206
imp 47207 89
all 47208
imp 47209 89
imp 47210 89
imp 47205 47211
imp 47212 89
imp 47213 119
imp 47201 47214
all 47215
spec 28572 394 28593
spec 47216 127 47217
spec 47189 1 47218
mp 47163 47219 4713
mp 47144 47220 4713
subst 47151 127 1 47221 4713
intro 47222
subst 1781 394 5 47132 28850
subst 34710 5 394 47224 4713
mp 47144 47223 47225
subst 47131 394 5 47132 47226
mp 46662 4713 47227
intro 47228
mp 47076 47124 47229
intro 47230
dne 47231
intro 47232
intro 47233
gen 47234
gen 47235
mp 46915 47075 47236
intro 47237
intro 47238
mp 46929 4713 4713
intro 47240
intro 47241
mp 46931 4713 47242
intro 47243
dne 47244
mp 46929 47239 47245
intro 47246
mp 46925 4713 4713
intro 47248
intro 47249
mp 46931 4713 47250
intro 47251
dne 47252
mp 46925 47247 47253
intro 47254
mp 46932 47255 4713
mp 47074 4713 47256
intro 47257
gen 47258
mp 46934 47067 47259
intro 47260
dne 47261
mp 46918 4713 47262
intro 47263
gen 47264
mp 46910 46911 47265
intro 47266
dne 47267
mp 46908 4713 47268
intro 47269
gen 47270
mp 46864 46901 47271
intro 47272
dne 47273
intro 47274
imp 201 123
imp 34189 47276
spec 139 208 47040
spec 47277 17 47278
mp 117 47279 33941
mp 453 47280 4713
mp 294 47275 47281
intro 47282
intro 47283
gen 47284
mp 46883 46900 47285
mp 46867 46870 47286
intro 47287
intro 47288
intro 47289
gen 47290
gen 47291
gen 47292
gen 47293
mp 694 46858 47294
intro 47295
+ 500 5
= 47297 394
imp 47298 89
all 47299
imp 47300 89
imp 47301 89
imp 646 47302
imp 47303 89
+ 500 17
= 47305 394
imp 47306 89
all 47307
imp 47308 89
imp 47309 89
imp 490 47310
imp 47311 89
* 2372 1
+ 47313 127
= 47314 542
imp 47315 89
all 47316
imp 47317 89
imp 47318 89
imp 2898 47319
imp 47320 89
+ 47313 5
= 47322 542
imp 47323 89
all 47324
imp 47325 89
imp 47326 89
imp 2376 47327
imp 47328 89
imp 47329 1196
imp 47321 47330
* 22944 1
+ 47332 17
= 47333 549
imp 47334 89
all 47335
imp 47336 89
imp 47337 89
imp 36523 47338
imp 47339 89
+ 47332 5
= 47341 549
imp 47342 89
all 47343
imp 47344 89
imp 47345 89
imp 22948 47346
imp 47347 89
imp 47348 119
imp 47340 47349
all 47350
= 617 720
imp 47352 89
all 47353
imp 47354 89
imp 47355 89
imp 616 47356
imp 47357 89
= 319 720
imp 47359 89
all 47360
imp 47361 89
imp 47362 89
imp 317 47363
imp 47364 89
imp 47365 119
imp 47358 47366
all 47367
all 47368
spec 636 142 4713
spec 47369 332 47370
spec 47351 5 47371
spec 47331 1 47372
imp 2385 47329
* 544 1
+ 47375 5
= 47376 549
imp 47377 89
all 47378
imp 47379 89
imp 47380 89
imp 548 47381
imp 47382 89
imp 558 47383
all 47384
= 720 348
imp 47386 89
all 47387
imp 47388 89
imp 47389 89
imp 337 47390
imp 47391 89
= 339 720
imp 47393 89
all 47394
imp 47395 89
imp 47396 89
imp 337 47397
imp 47398 89
imp 47392 47399
all 47400
all 47401
spec 641 142 4713
spec 47402 127 47403
spec 47385 17 47404
spec 47374 5 47405
mp 499 47406 4713
mp 47312 47373 47407
spec 47374 1 47405
mp 654 47409 4713
mp 47304 47408 47410
intro 47411
intro 47412
gen 47413
gen 47414
gen 47415
gen 47416
gen 47417
mp 661 47296 47418
intro 47419
mp 337 4713 4713
intro 47421
intro 47422
mp 354 4713 47423
intro 47424
dne 47425
mp 337 4713 47426
mp 352 4713 4713
intro 47428
intro 47429
mp 354 4713 47430
intro 47431
dne 47432
spec 47307 1 4713
* 458 5
+ 47435 17
= 47436 1
subst 1397 142 348 4713 23324
= 47436 42
= 500 491
spec 66 333 4713
spec 47440 1 47441
refl 339
law 47443
subst 47439 338 347 47442 47444
subst 47437 348 142 47438 47445
mp 340 47434 47446
intro 47447
mp 47309 4713 47448
intro 47449
gen 47450
mp 351 47433 47451
intro 47452
dne 47453
mp 343 47427 47454
intro 47455
intro 47456
gen 47457
gen 47458
gen 47459
gen 47460
mp 642 47420 47461
intro 47462
imp 603 89
all 47464
+ 598 17
= 599 47466
= 14845 12750
imp 47468 22628
spec 44185 17 44186
spec 47469 598 47470
+ 18703 142
= 47472 1
* 593 1
+ 47474 127
+ 18703 127
= 47475 47476
= 592 1877
imp 47478 89
all 47479
imp 47480 89
+ 2089 127
= 47482 542
+ 47474 142
= 47484 542
imp 47485 219
imp 47483 47486
imp 47481 47487
+ 2315 142
= 47489 549
* 1877 1
+ 47491 394
= 47492 549
imp 47493 219
imp 47490 47494
imp 27884 47495
all 47496
+ 4276 394
= 47498 720
* 873 1
+ 47500 17
= 47501 720
imp 47502 219
imp 47499 47503
imp 27888 47504
all 47505
all 47506
= 592 2970
imp 47508 89
all 47509
imp 47510 89
+ 10138 127
= 47512 753
* 3663 1
+ 47514 17
= 47515 753
imp 47516 219
imp 47513 47517
imp 47511 47518
all 47519
all 47520
all 47521
all 44117
spec 611 394 4713
spec 47523 142 47524
spec 47522 17 47525
spec 47507 127 47526
spec 47497 1 47527
spec 47488 5 47528
mp 3244 47529 4713
mp 603 47530 4713
mp 600 47531 4713
mp 123 41182 47532
= 47472 542
= 47475 542
imp 47535 294
imp 47534 47536
imp 31658 47537
+ 2315 394
= 47539 549
+ 47491 142
= 47541 549
imp 47542 219
imp 47540 47543
imp 31662 47544
all 47545
= 874 3663
imp 47547 89
all 47548
imp 47549 89
+ 4276 542
= 47551 720
imp 47552 47503
imp 47550 47553
all 47554
all 47555
spec 47522 127 47525
spec 47556 17 47557
spec 47546 5 47558
spec 47538 1 47559
mp 597 47560 4713
mp 600 47561 4713
mp 603 47562 4713
mp 219 47533 47563
subst 940 5 1 47564 6639
subst 967 1 5 47565 10100
refl 47466
law 47567
subst 47477 5 1 47566 47568
= 1 47482
refl 602
law 47571
subst 47570 602 394 4713 47572
subst 22683 602 47466 47569 47573
subst 47473 394 47466 47574 4713
mp 47467 47471 47575
mp 16239 4713 47576
intro 47577
gen 47578
mp 47465 4713 47579
intro 47580
dne 47581
mp 37 4713 47582
intro 47583
gen 47584
mp 620 4713 47585
intro 47586
dne 47587
intro 47588
mp 628 4713 4713
intro 47590
intro 47591
mp 630 4713 47592
intro 47593
dne 47594
mp 628 47589 47595
intro 47596
mp 317 4713 4713
intro 47598
intro 47599
mp 630 4713 47600
intro 47601
dne 47602
mp 317 47597 47603
intro 47604
mp 631 47605 4713
intro 47606
mp 621 4713 4713
intro 47608
intro 47609
mp 623 4713 47610
intro 47611
dne 47612
mp 621 47607 47613
intro 47614
intro 46078
intro 47616
mp 623 4713 47617
intro 47618
dne 47619
mp 616 47615 47620
intro 47621
mp 624 47622 4713
intro 47623
intro 47624
gen 47625
gen 47626
gen 47627
gen 47628
mp 637 47463 47629
intro 47630
s 47472
+ 47632 1
= 47633 47472
imp 47634 89
all 47635
imp 47636 89
spec 196 599 4713
+ 47482 1
= 47639 47472
imp 47640 89
all 47641
imp 47642 89
= 47633 47482
imp 47644 89
all 47645
imp 47646 89
+ 19130 394
s 47648
+ 47649 1
* 1877 17
+ 47651 142
= 47650 47652
imp 47653 89
all 47654
imp 47655 89
+ 47652 1
= 47657 5
imp 47658 89
all 47659
imp 47660 89
= 47650 5
imp 47662 89
all 47663
imp 47664 89
imp 47661 47665
imp 47656 47666
* 873 142
+ 47668 542
s 47669
+ 47670 1
= 47671 17
imp 47672 89
all 47673
imp 47674 89
= 47671 5
imp 47676 89
all 47677
imp 47678 89
imp 123 47679
imp 47675 47680
all 47681
s 599
spec 140 47683 4713
spec 47682 602 47684
spec 47667 599 47685
+ 18703 593
+ 47687 1
= 47688 47482
imp 47689 89
all 47690
imp 47691 89
= 47633 47687
imp 47693 89
all 47694
imp 47695 89
+ 19130 1877
= 47650 47697
imp 47698 89
all 47699
imp 47700 89
+ 47697 1
= 47702 5
imp 47703 89
all 47704
imp 47705 89
imp 47706 47665
imp 47701 47707
+ 598 591
spec 47682 47709 47684
spec 47708 602 47710
+ 18703 591
+ 47712 1
= 47713 47687
imp 47714 89
all 47715
imp 47716 89
= 47633 47712
imp 47718 89
all 47719
imp 47720 89
+ 19130 593
= 47650 47722
imp 47723 89
all 47724
imp 47725 89
+ 47722 1
= 47727 5
imp 47728 89
all 47729
imp 47730 89
imp 47731 47665
imp 47726 47732
+ 598 313
spec 47682 47734 47684
spec 47733 47709 47735
= 47683 47734
= 47632 1
imp 47738 47665
spec 125 47683 4713
spec 47739 47734 47740
= 1 47712
addS 598 127
law 47743
refl 47734
law 47745
subst 47742 47734 47683 47744 47746
mp 47737 47741 47747
mp 47721 47736 47748
+ 18703 1
= 47750 18703
imp 47751 89
all 47752
imp 47753 89
+ 19130 1
= 47755 19130
imp 47756 89
all 47757
imp 47758 89
+ 19130 5
= 47727 47760
imp 47761 89
all 47762
imp 47763 89
imp 824 47764
imp 47759 47765
+ 47668 1
= 47767 47668
imp 47768 89
all 47769
imp 47770 89
+ 47668 17
+ 47772 1
+ 47668 5
= 47773 47774
imp 47775 89
all 47776
imp 47777 89
imp 123 47778
imp 47771 47779
all 47780
+ 20379 1
= 47782 127
imp 47783 89
all 47784
imp 47785 89
+ 20379 17
+ 47787 1
= 47788 150
imp 47789 89
all 47790
imp 47791 89
imp 123 47792
imp 47786 47793
all 47794
all 47795
spec 159 598 4713
spec 47796 598 47797
spec 47781 313 47798
spec 47766 591 47799
spec 107 598 4713
mp 47754 47800 47801
mp 597 47802 4713
mp 47717 47749 47803
mp 47696 47711 47804
+ 2089 1
= 47806 47482
imp 47807 89
all 47808
imp 47809 89
= 47688 2089
imp 47811 89
all 47812
imp 47813 89
= 47702 47651
imp 47815 89
all 47816
imp 47817 89
+ 47651 1
= 47819 5
imp 47820 89
all 47821
imp 47822 89
imp 47823 47706
imp 47818 47824
+ 47668 873
+ 47826 1
= 47827 17
imp 47828 89
all 47829
imp 47830 89
= 47827 5
imp 47832 89
all 47833
imp 47834 89
imp 123 47835
imp 47831 47836
all 47837
spec 140 47709 4713
spec 47838 601 47839
spec 47825 602 47840
* 593 183
+ 47842 1
= 47843 2089
imp 47844 89
all 47845
imp 47846 89
= 47688 47842
imp 47848 89
all 47849
imp 47850 89
* 1877 313
= 47702 47852
imp 47853 89
all 47854
imp 47855 89
+ 47852 1
= 47857 5
imp 47858 89
all 47859
imp 47860 89
imp 47861 47706
imp 47856 47862
* 591 6
spec 47838 47864 47839
spec 47863 601 47865
= 47709 47864
= 47687 1
imp 47868 47706
spec 125 47709 4713
spec 47869 47864 47870
= 1 47842
mulS 591 5
law 47873
refl 47864
law 47875
subst 47872 47864 47709 47874 47876
mp 47867 47871 47877
mp 47851 47866 47878
= 47857 2315
imp 47880 89
all 47881
imp 47882 89
imp 2674 47883
imp 19129 47884
= 874 873
imp 47886 89
all 47887
imp 47888 89
* 873 17
+ 47890 1
= 47891 4276
imp 47892 89
all 47893
imp 47894 89
imp 123 47895
imp 47889 47896
all 47897
+ 22668 1
= 47899 163
imp 47900 89
all 47901
imp 47902 89
imp 123 47903
imp 16016 47904
all 47905
all 47906
spec 172 591 4713
spec 47907 591 47908
spec 47898 6 47909
spec 47885 1 47910
mp 19125 47911 19168
mp 201 47912 4713
mp 47847 47879 47913
mp 47814 47841 47914
= 602 602
spec 47808 17 4713
mp 47916 47917 47572
intro 47918
mp 47810 47915 47919
mp 47692 47805 47920
mp 47647 47686 47921
= 602 599
= 47482 1
imp 47924 47661
spec 125 602 4713
spec 47925 599 47926
= 1 47472
refl 599
law 47929
subst 47928 599 394 4713 47930
subst 47924 394 599 47931 4713
mp 47923 47927 47932
mp 47643 47922 47933
mp 47637 47638 47934
intro 47935
mp 201 47936 35050
intro 47937
dne 47938
intro 47939
intro 47940
intro 47941
gen 47942
gen 47943
gen 47944
gen 47945
gen 47946
gen 47947
mp 612 47631 47948
intro 47949
spec 224 5 36656
mp 219 47951 45705
imp 1196 136
spec 125 5 4713
spec 47953 1 47954
subst 967 1 5 4713 10100
mp 119 47955 47956
mp 123 4713 47957
intro 47958
mp 2655 47952 47959
intro 47960
gen 47961
gen 47962
mp 590 47950 47963
intro 47964
+ 5 347
= 47966 142
spec 43460 347 4713
* 5 458
+ 17 47969
= 47970 1
spec 29811 347 29812
subst 47971 348 142 47438 47972
mp 47967 47968 47973
intro 47974
mp 43462 4713 47975
intro 47976
gen 47977
mp 351 47433 47978
intro 47979
dne 47980
intro 47981
gen 47982
gen 47983
gen 47984
gen 47985
mp 587 47965 47986
intro 47987
* 22267 1
* 2372 17
s 47990
= 47989 47991
imp 47992 89
all 47993
imp 47994 89
imp 1148 47995
all 47996
imp 47997 89
all 47998
imp 219 398
imp 259 48000
all 48001
* 2416 1
* 2029 17
s 48004
= 48003 48005
imp 48006 89
all 48007
imp 48008 89
imp 453 48009
all 48010
imp 48011 89
all 48012
imp 48013 89
imp 48002 48014
imp 389 48015
spec 472 17 4713
spec 48016 5 48017
mp 523 48018 4713
mp 530 48019 4713
= 5 2899
imp 48021 89
all 48022
imp 48023 89
imp 48024 89
imp 2898 48025
imp 48026 89
imp 729 46662
imp 713 48028
all 48029
all 48030
imp 48031 89
imp 48027 48032
imp 48033 89
imp 48034 89
all 48035
imp 48036 89
s 47435
* 457 394
+ 48039 17
* 48038 48040
+ 394 48041
= 48042 492
imp 48043 89
all 48044
imp 48045 89
imp 48046 89
imp 490 48047
imp 48048 89
* 22944 127
s 48050
* 21126 549
+ 48052 142
* 48051 48053
+ 549 48054
= 48055 551
imp 48056 89
all 48057
imp 48058 89
imp 48059 89
imp 548 48060
imp 48061 89
imp 558 48062
imp 541 48063
all 48064
all 48065
imp 48066 89
imp 48049 48067
imp 48068 89
s 338
* 332 142
+ 48071 5
* 48070 48072
+ 142 48073
spec 48035 48074 4713
= 25 457
imp 48076 89
all 48077
imp 48078 89
imp 136 20148
spec 190 5 4713
spec 48080 332 48081
= 143 457
imp 48083 89
all 48084
imp 48085 89
imp 28680 136
imp 31970 48087
spec 41321 127 41322
spec 48088 332 48089
mp 42124 48090 4713
+ 14878 1
= 48092 457
imp 48093 89
all 48094
imp 48095 89
= 143 14878
imp 48097 89
all 48098
imp 48099 89
= 2405 15040
imp 48101 89
all 48102
imp 48103 89
+ 15040 1
= 48105 5
imp 48106 89
all 48107
imp 48108 89
imp 48109 28680
imp 48104 48110
imp 123 31594
imp 31788 48112
all 48113
spec 140 127 4713
spec 48114 14876 48115
spec 48111 332 48116
= 127 14876
spec 45590 14876 45591
= 1 14878
refl 14876
law 48121
subst 48120 14876 127 14884 48122
mp 48118 48119 48123
mp 48100 48117 48124
= 48105 598
imp 48126 89
all 48127
imp 48128 89
imp 28680 48129
imp 44044 48130
+ 14945 1
= 48132 2089
imp 48133 89
all 48134
imp 48135 89
imp 123 48136
imp 39619 48137
all 48138
= 48132 163
imp 48140 89
all 48141
imp 48142 89
imp 123 48143
imp 523 48144
all 48145
all 48146
spec 172 51 4713
spec 48147 183 48148
spec 48139 127 48149
spec 48131 127 48150
spec 250 17 4713
mp 33998 48151 48152
spec 107 127 4713
mp 41376 48153 48154
mp 48096 48125 48155
mp 48086 48091 48156
mp 48079 48082 48157
mp 490 4713 48158
* 1 48072
+ 48160 142
* 48161 333
+ 48162 5
= 48074 48163
spec 48044 48161 4713
s 500
* 48166 48040
+ 394 48167
* 1 48040
+ 48169 394
* 48170 458
+ 48171 17
= 48168 48172
s 47313
* 2371 542
+ 48175 5
* 48174 48176
+ 542 48177
* 1 48176
+ 48179 542
* 48180 2372
+ 48181 5
= 48178 48182
all 48183
s 47332
* 21126 17
+ 48186 5
* 48185 48187
+ 17 48188
* 1 48187
+ 48190 17
* 48191 22944
+ 48192 5
= 48189 48193
all 48194
all 48195
spec 485 332 4713
spec 48196 142 48197
spec 48184 5 48198
spec 48173 1 48199
mp 48164 48165 48200
intro 48201
mp 48046 48159 48202
intro 48203
mp 48049 4713 48204
= 47375 48054
imp 48206 89
all 48207
imp 48208 89
* 1955 1
= 48210 5
imp 48211 89
all 48212
imp 48213 89
= 12600 22079
imp 48215 89
all 48216
imp 48217 89
imp 48218 89
imp 22078 48219
imp 48220 89
imp 48214 48221
imp 22086 48222
+ 48175 127
* 47991 48224
= 184 2747
imp 48226 89
all 48227
imp 48228 89
+ 2752 17
= 753 48230
imp 48231 89
all 48232
imp 48233 89
imp 48234 89
imp 48229 48235
imp 48236 89
* 2747 1
= 48238 5
imp 48239 89
all 48240
imp 48241 89
+ 753 5
= 48243 48230
imp 48244 89
all 48245
imp 48246 89
imp 48247 89
imp 48229 48248
imp 48249 89
imp 48242 48250
imp 48237 48251
all 48252
* 2105 1
= 48254 5
imp 48255 89
all 48256
imp 48257 89
= 5261 3394
imp 48259 89
all 48260
imp 48261 89
imp 48262 89
imp 3393 48263
imp 48264 89
imp 48258 48265
imp 3401 48266
all 48267
all 48268
= 2336 492
imp 48270 89
all 48271
imp 48272 89
imp 48273 89
imp 490 48274
imp 48275 89
+ 2336 5
= 48277 492
imp 48278 89
all 48279
imp 48280 89
imp 48281 89
imp 490 48282
imp 48283 89
imp 504 48284
imp 48276 48285
all 48286
all 48287
all 48288
spec 518 542 4713
spec 48289 394 48290
spec 48269 5 48291
spec 48253 1 48292
spec 48223 48225 48293
mp 558 48294 4713
= 47375 48051
imp 48296 89
all 48297
imp 48298 89
* 23168 142
s 48300
= 48210 48301
imp 48302 89
all 48303
imp 48304 89
* 48301 5
= 48210 48306
imp 48307 89
all 48308
imp 48309 89
imp 48305 48310
= 48238 17
imp 48312 89
all 48313
imp 48314 89
= 48238 69
imp 48316 89
all 48317
imp 48318 89
imp 48315 48319
all 48320
spec 279 22267 4713
spec 48321 47991 48322
spec 48311 48224 48323
* 34632 1
= 48325 48301
imp 48326 89
all 48327
imp 48328 89
imp 1468 48329
spec 48330 5 4713
mp 541 48331 4713
mp 48299 48324 48332
mp 48209 48295 48333
intro 48334
intro 48335
gen 48336
gen 48337
mp 48066 48205 48338
intro 48339
mp 48069 48075 48340
intro 48341
mp 48037 4713 48342
intro 48343
gen 48344
mp 47999 48020 48345
intro 48346
dne 48347
intro 48348
intro 48349
intro 48350
gen 48351
gen 48352
gen 48353
gen 48354
mp 582 47988 48355
intro 48356
mp 490 4713 4713
intro 48358
intro 48359
mp 498 4713 48360
intro 48361
dne 48362
mp 490 4713 48363
mp 496 4713 4713
intro 48365
intro 48366
mp 498 4713 48367
intro 48368
dne 48369
= 39891 2899
imp 48371 89
all 48372
imp 48373 89
= 47313 17
imp 48375 89
all 48376
+ 549 127
+ 22949 142
= 48378 48379
imp 48380 89
all 48381
imp 48382 89
* 8 2372
+ 48384 127
= 39891 48385
spec 48381 8 4713
* 18 22944
+ 48388 142
= 12750 48389
* 5 2372
+ 48391 127
refl 542
law 48393
subst 4078 542 48392 4713 48394
* 17 22944
+ 48396 142
+ 48397 1
= 48398 48389
* 22944 5
= 1 48400
refl 47313
law 48402
subst 48401 47313 17 4713 48403
subst 920 17 47313 48404 9978
+ 48397 48400
= 48406 1
* 1 16727
* 5 16727
+ 16904 127
+ 48409 48410
+ 5 48411
+ 15058 48412
+ 48408 48413
+ 1 48414
= 1 48389
= 48389 1
+ 48409 16904
+ 5 48418
+ 15058 48419
+ 48408 48420
+ 1 48421
+ 48422 127
* 5 40797
* 17 40797
+ 48425 16907
+ 17 48426
+ 16787 48427
+ 48424 48428
+ 5 48429
+ 48430 142
= 48431 1
+ 48421 127
+ 1 48433
+ 48429 142
+ 5 48435
= 48436 8
= 48435 1
+ 48420 127
+ 48408 48439
+ 48428 142
+ 48424 48441
+ 48424 1
= 48442 48443
= 48441 1
+ 48419 127
+ 15058 48446
+ 48427 142
+ 16787 48448
= 48449 16870
= 48448 1
+ 48418 127
+ 5 48452
+ 48426 142
+ 17 48454
= 48455 25
+ 48426 1
+ 48425 16945
= 48457 48458
* 127 40819
+ 48460 5
+ 48461 1
+ 48460 8
= 48462 48463
all 48464
spec 23 48409 4713
spec 48465 16904 48466
spec 48459 127 48467
refl 48453
law 48469
subst 48456 48452 48411 48468 48470
+ 48427 1
+ 17 48457
= 48472 48473
spec 15539 48418 15540
spec 48474 127 48475
subst 48451 48453 48412 48471 48476
refl 48447
law 48478
subst 48450 48446 48412 48477 48479
+ 48428 1
+ 16787 48472
= 48481 48482
spec 40008 48419 40009
spec 48483 127 48484
subst 48445 48447 48413 48480 48485
refl 48440
law 48487
subst 48444 48439 48413 48486 48488
+ 48429 1
+ 48424 48481
= 48490 48491
* 17 40819
+ 48493 5
+ 48494 1
+ 48493 8
= 48495 48496
all 48497
spec 23 48408 4713
spec 48498 48420 48499
spec 48492 127 48500
subst 48438 48440 48414 48489 48501
refl 48434
law 48503
subst 48437 48433 48414 48502 48504
+ 48430 1
+ 5 48490
= 48506 48507
spec 22 48421 5287
spec 48508 127 48509
subst 48432 48434 48415 48505 48510
= 48389 14845
= 48388 1
+ 16727 394
+ 51 48514
* 13 48515
+ 40797 542
+ 51 48517
* 15506 48518
= 48519 1
+ 48408 15058
+ 1 48521
+ 48522 48419
+ 48424 16787
+ 5 48524
+ 48525 48427
= 48526 1
+ 48521 48419
+ 1 48528
+ 48524 48427
+ 5 48530
= 48531 8
+ 48524 1
+ 48424 16870
= 48533 48534
spec 48498 15058 48499
spec 48535 48419 48536
refl 48529
law 48538
subst 48532 48528 48421 48537 48539
+ 48525 1
+ 5 48533
= 48541 48542
spec 22 48521 5287
spec 48543 48419 48544
subst 48527 48529 48422 48540 48545
* 1 48515
* 5 48515
+ 48547 48548
* 5 48518
* 17 48518
+ 48550 48551
= 48552 1
+ 48522 48548
+ 48525 48551
= 48555 48541
= 48551 1
* 5 48514
+ 39802 48558
* 17 48517
+ 42680 48560
= 48561 1
+ 5 48558
+ 17 48560
= 48564 25
+ 40797 1
* 17 48566
+ 48425 70
= 48567 48568
all 40881
spec 74 5 4713
spec 48570 16727 48571
spec 48569 394 48572
refl 48563
law 48574
subst 48565 48558 48418 48573 48575
+ 1 48560
= 48561 48577
spec 53 5 4713
refl 48559
law 48580
subst 48578 39802 5 48579 48581
subst 48562 48563 48419 48576 48582
* 17 246
+ 42680 70
= 48584 48585
spec 48570 51 48571
spec 48586 48514 48587
subst 48557 48559 48419 48583 48588
refl 48554
law 48590
subst 48556 48548 48419 48589 48591
+ 1 48551
= 48552 48593
= 48550 1
* 1 48514
+ 52 48596
* 5 48517
+ 39802 48598
= 48599 1
+ 1 48596
+ 5 48598
= 48602 8
* 5 48566
+ 48424 59
= 48604 48605
spec 74 1 4713
spec 73 16727 48607
spec 48606 394 48608
refl 48601
law 48610
subst 48603 48596 48521 48609 48611
+ 1 48598
= 48599 48613
refl 48597
law 48615
subst 48614 52 1 39808 48616
subst 48600 48601 48522 48612 48617
* 5 246
+ 39802 59
= 48619 48620
spec 73 51 48607
spec 48621 48514 48622
subst 48595 48597 48522 48618 48623
refl 48549
law 48625
subst 48594 48547 48522 48624 48626
subst 48553 48554 48523 48592 48627
* 15506 1
+ 59 70
= 48629 48630
spec 80 1 4713
spec 79 5 48632
spec 48631 48515 48633
subst 48520 48549 48523 48628 48634
subst 48520 48523 48422 48546 48635
* 13 2372
* 15506 22944
= 48638 48629
= 22944 1
+ 48514 51
+ 48517 51
= 48642 1
+ 16727 14236
+ 40797 246
+ 51 48566
= 48645 48646
+ 40819 8
+ 40819 1
+ 5 48649
= 48648 48650
all 48651
spec 34 16727 4713
spec 48652 51 48653
spec 48647 394 48654
+ 16727 14324
+ 40797 14328
= 48657 48566
refl 48656
law 48659
subst 48658 14324 14236 14327 48660
+ 48517 1
+ 40797 2558
= 48662 48663
+ 40819 5
+ 48665 1
= 48666 48648
all 48667
spec 23 16727 4713
spec 48668 394 48669
spec 48664 51 48670
subst 48643 48656 48644 48661 48671
subst 48643 48644 48515 48655 48672
s 48514
= 1 48642
+ 48514 0
s 48676
+ 48517 0
s 48678
= 48679 208
add0 48514
law 48681
refl 48677
law 48683
subst 48680 48676 48514 48682 48684
addS 48514 0
law 48686
subst 48643 48677 48674 48685 48687
refl 48641
law 48689
subst 48675 48641 48674 48688 48690
= 22944 208
= 21126 1
* 14872 394
* 14236 542
= 48695 1
+ 394 16727
spec 14325 16727 14326
+ 15040 16727
+ 15416 40797
+ 1 40797
= 48700 48701
refl 48699
law 48703
subst 48702 15040 394 15421 48704
* 14236 1
+ 55 1053
= 48706 48707
spec 9310 142 9311
spec 48708 394 48709
subst 48696 48699 48697 48705 48710
subst 48696 48697 48514 48698 48711
= 21126 15433
refl 2371
law 48714
subst 48713 591 14872 38688 48715
subst 48693 48694 48514 48712 48716
refl 2372
law 48718
subst 48692 2371 48514 48717 48719
subst 48640 48674 48641 48691 48720
subst 48640 48641 48515 48673 48721
refl 48637
law 48723
subst 48639 2372 48515 48722 48724
= 48388 22949
refl 48384
law 48727
subst 48726 8 13 29813 48728
subst 48513 48637 48516 48725 48729
subst 48513 48516 48422 48636 48730
refl 48385
law 48732
subst 48512 48384 48422 48731 48733
subst 48417 48423 48415 48511 48734
subst 48416 48385 48415 48735 48733
+ 48412 48522
+ 16907 142
+ 48425 48738
+ 17 48739
+ 48740 48525
= 48741 1
+ 15058 48411
+ 48408 48743
+ 1 48744
+ 5 48745
+ 16787 48739
+ 48424 48747
+ 5 48748
+ 17 48749
= 48750 1
+ 5 48744
+ 1 48752
+ 17 48748
+ 5 48754
= 48755 8
= 48754 1
+ 5 48743
+ 48408 48758
+ 17 48747
+ 48424 48760
= 48761 48443
+ 17 16870
+ 16787 25
= 48763 48764
spec 15524 15058 15525
spec 48765 48411 48766
refl 48759
law 48768
subst 48762 48758 48413 48767 48769
+ 17 48443
+ 48424 25
= 48771 48772
spec 15524 48408 15525
spec 48773 48743 48774
subst 48757 48759 48414 48770 48775
refl 48753
law 48777
subst 48756 48752 48414 48776 48778
spec 32 48744 29823
subst 48751 48753 48415 48779 48780
+ 48411 48522
+ 5 48782
+ 48739 48525
+ 17 48784
= 48785 25
= 48784 1
+ 15058 48410
+ 48408 48788
+ 1 48789
+ 48409 48790
+ 16787 48738
+ 48424 48792
+ 5 48793
+ 48425 48794
= 48795 1
+ 48409 48789
+ 1 48797
+ 48425 48793
+ 5 48799
= 48800 8
= 48799 1
+ 48409 48788
+ 48408 48803
+ 48425 48792
+ 48424 48805
= 48806 48443
+ 48425 16870
+ 48425 1
+ 16787 48809
= 48808 48810
+ 48460 1
+ 5 48812
= 48463 48813
all 48814
spec 34 48409 4713
spec 48815 15058 48816
spec 48811 48410 48817
refl 48804
law 48819
subst 48807 48803 48743 48818 48820
+ 48425 48443
+ 48424 48809
= 48822 48823
spec 48815 48408 48816
spec 48824 48788 48825
subst 48802 48804 48744 48821 48826
refl 48798
law 48828
subst 48801 48797 48744 48827 48829
+ 48425 8
+ 5 48809
= 48831 48832
spec 48815 1 48816
spec 48833 48789 48834
subst 48796 48798 48745 48830 48835
+ 48410 48522
+ 48409 48837
+ 48738 48525
+ 48425 48839
= 48840 48809
= 48839 1
+ 48408 16830
+ 1 48843
+ 16904 48844
+ 48424 16832
+ 5 48846
+ 16907 48847
= 48848 1
+ 16904 48843
+ 1 48850
+ 16907 48846
+ 5 48852
= 48853 8
= 48852 1
+ 16904 16830
+ 48408 48856
+ 16907 16832
+ 48424 48858
= 48859 48443
+ 16907 16870
+ 16787 16945
= 48861 48862
+ 17147 1
+ 5 48864
= 40038 48865
all 48866
spec 34 16904 4713
spec 48867 15058 48868
spec 48863 127 48869
refl 48857
law 48871
subst 48860 48856 48788 48870 48872
+ 16907 48443
+ 48424 16945
= 48874 48875
spec 48867 48408 48868
spec 48876 16830 48877
subst 48855 48857 48789 48873 48878
refl 48851
law 48880
subst 48854 48850 48789 48879 48881
+ 16907 8
+ 5 16945
= 48883 48884
spec 48867 1 48868
spec 48885 48843 48886
subst 48849 48851 48790 48882 48887
+ 127 48522
+ 16904 48889
+ 142 48525
+ 16907 48891
= 48892 16945
= 48891 1
+ 127 48521
+ 1 48895
+ 142 48524
+ 5 48897
= 48898 8
= 48897 1
+ 48408 16884
+ 48424 35950
= 48902 48443
refl 48901
law 48904
subst 48903 16884 16830 16885 48905
+ 142 48443
+ 48424 143
= 48907 48908
spec 41802 48408 41803
spec 48909 15058 48910
subst 48900 48901 48843 48906 48911
refl 48896
law 48913
subst 48899 48895 48843 48912 48914
spec 41802 1 41803
spec 12761 48521 48916
subst 48894 48896 48844 48915 48917
refl 48890
law 48919
subst 48893 48889 48844 48918 48920
+ 48738 1
+ 16907 143
= 48922 48923
spec 40040 127 40041
spec 48924 48522 48925
subst 48842 48890 48845 48921 48926
subst 48842 48845 48790 48888 48927
refl 48838
law 48929
subst 48841 48837 48790 48928 48930
+ 48739 1
+ 48425 48922
= 48932 48933
spec 48465 48410 48466
spec 48934 48522 48935
subst 48787 48838 48791 48931 48936
subst 48787 48791 48745 48836 48937
refl 48783
law 48939
subst 48786 48782 48745 48938 48940
+ 48740 1
+ 17 48932
= 48942 48943
spec 15539 48411 15540
spec 48944 48522 48945
subst 48742 48783 48746 48941 48946
subst 48742 48746 48415 48781 48947
+ 48412 47313
+ 48740 48400
= 48950 48942
= 48400 1
* 48515 1
* 48518 5
= 48954 1
* 48514 1
+ 55 48956
* 48517 5
+ 2009 48958
= 48959 1
+ 1 48956
+ 5 48958
= 48962 8
= 48958 1
+ 43180 1053
* 40797 5
+ 48966 1599
= 48967 1
+ 48408 1053
+ 48424 1599
= 48970 48443
refl 48969
law 48972
subst 48971 1053 15058 16798 48973
= 48967 35968
= 48966 1
* 142 15058
* 394 16787
= 48978 1
* 17058 394
* 16904 1
* 5 1053
= 48981 48982
spec 85 142 16791
spec 48983 394 48984
* 1086 394
* 1051 542
= 48987 15433
spec 17130 1 17131
refl 48986
law 48990
subst 48988 1086 17058 48989 48991
= 1 48987
spec 43334 1 43335
spec 43165 394 48994
subst 48993 48986 48977 48995 48991
subst 48979 48986 48980 48992 48996
subst 48979 48980 48408 48985 48997
* 394 1599
= 48999 1053
refl 43181
law 49001
subst 49000 1053 15058 16798 49002
* 40797 1
* 394 1469
= 49004 49005
spec 43334 394 43335
spec 49006 1 49007
subst 48976 43181 48977 49003 49008
subst 48976 48977 48408 48998 49009
refl 48965
law 49011
subst 48975 43180 48408 49010 49012
subst 48968 48969 48521 48974 49013
* 48517 1
+ 49004 1469
= 49015 49016
* 48665 1
* 40819 1
+ 49019 59
= 49018 49020
all 49021
spec 80 16727 4713
spec 49022 394 49023
spec 49017 1 49024
subst 48964 48965 48521 49014 49025
refl 48961
law 49027
subst 48963 48956 48521 49026 49028
+ 1 48958
= 48959 49030
spec 56 1 4713
refl 48957
law 49033
subst 49031 55 1 49032 49034
subst 48960 48961 48522 49029 49035
* 48518 1
+ 55 49015
= 49037 49038
spec 9310 48514 9311
spec 49039 1 49040
subst 48955 48957 48522 49036 49041
= 48400 64
subst 49043 2372 48515 48722 48403
subst 48952 48953 48522 49042 49044
refl 48949
law 49046
subst 48951 47313 48522 49045 49047
+ 1 48400
= 48406 49049
= 48397 1
= 48397 14845
= 48396 1
= 48396 70
refl 48391
law 49055
subst 49054 2372 48515 48722 49056
subst 49053 48548 48419 48589 49057
refl 48392
law 49059
subst 49052 48391 48419 49058 49060
subst 49051 48446 48412 48477 49061
+ 48392 47313
refl 49063
law 49064
subst 49050 48392 48412 49062 49065
subst 48407 48949 48737 49048 49066
subst 48407 48737 48415 48948 49067
subst 48407 48415 48385 48736 49068
subst 48399 47313 17 48405 49069
subst 48390 48392 542 48395 49070
mp 48386 48387 49071
intro 49072
mp 48383 4713 49073
intro 49074
gen 49075
mp 48377 4713 49076
intro 49077
dne 49078
mp 48374 4713 49079
intro 49080
gen 49081
mp 495 48370 49082
intro 49083
dne 49084
mp 509 48364 49085
intro 49086
intro 49087
intro 49088
gen 49089
gen 49090
gen 49091
gen 49092
gen 49093
mp 519 48357 49094
intro 49095
* 696 1181
+ 127 49097
= 49098 1
* 1 16774
* 127 127
* 17 49101
* 1 49102
+ 17 1326
+ 5 49104
+ 49103 49105
+ 43232 49106
+ 49100 49107
+ 64 49108
* 5 1181
+ 49110 127
* 49111 591
+ 49112 17
= 1 49113
= 49113 1
+ 49103 49104
+ 43232 49116
+ 49100 49117
+ 64 49118
+ 49119 5
* 5 1321
* 142 142
* 127 49122
* 5 49123
+ 127 1601
+ 49124 49125
+ 43140 49126
+ 49121 49127
+ 16918 49128
+ 49129 17
= 49130 1
+ 49118 5
+ 64 49132
+ 49128 17
+ 16918 49134
+ 16918 1
= 49135 49136
= 49134 1
+ 49117 5
+ 49100 49139
+ 49127 17
+ 49121 49141
+ 49121 1
= 49142 49143
= 49141 1
+ 49116 5
+ 43232 49146
+ 49126 17
+ 43140 49148
+ 43140 1
= 49149 49150
= 49148 1
+ 49104 5
+ 49103 49153
+ 49125 17
+ 49124 49155
+ 49124 1
= 49156 49157
= 49155 1
+ 5 1326
+ 17 49160
+ 127 25
= 49162 15536
spec 12762 5 12763
spec 49163 1326 49164
+ 1326 5
+ 17 49166
+ 1601 17
+ 127 49168
= 49169 128
spec 16767 5 16768
refl 49167
law 49172
subst 49170 49166 49160 49171 49173
+ 49125 1
+ 127 16765
= 49175 49176
spec 12619 1326 12620
spec 49177 5 49178
subst 49159 49167 49161 49174 49179
subst 49159 49161 49105 49165 49180
refl 49154
law 49182
subst 49158 49153 49105 49181 49183
+ 49126 1
+ 49124 49175
= 49185 49186
* 394 394
* 142 49188
* 17 49189
+ 49190 5
+ 49191 1
+ 49190 8
= 49192 49193
all 49194
spec 23 49103 4713
spec 49195 49104 49196
spec 49187 5 49197
subst 49152 49154 49106 49184 49198
refl 49147
law 49200
subst 49151 49146 49106 49199 49201
+ 49127 1
+ 43140 49185
= 49203 49204
* 17 16727
+ 49206 5
+ 49207 1
+ 49206 8
= 49208 49209
all 49210
spec 23 43232 4713
spec 49211 49116 49212
spec 49205 5 49213
subst 49145 49147 49107 49202 49214
refl 49140
law 49216
subst 49144 49139 49107 49215 49217
+ 49128 1
+ 49121 49203
= 49219 49220
* 17 1598
+ 49222 5
+ 49223 1
+ 49222 8
= 49224 49225
all 49226
spec 23 49100 4713
spec 49227 49117 49228
spec 49221 5 49229
subst 49138 49140 49108 49218 49230
refl 49133
law 49232
subst 49137 49132 49108 49231 49233
+ 49129 1
+ 16918 49219
= 49235 49236
+ 49166 1
+ 1326 8
= 49238 49239
all 49240
spec 23 64 4713
spec 49241 49118 49242
spec 49237 5 49243
subst 49131 49133 49109 49234 49244
= 49113 42
= 49112 1
+ 43232 17
+ 64 49248
* 49249 14841
+ 43140 127
+ 16918 49251
* 49252 14872
= 49253 1
+ 64 49100
+ 49255 49117
+ 16918 49121
+ 49257 1
+ 16918 49143
= 49258 49259
spec 49241 49100 49242
spec 49260 49117 49261
* 64 14841
* 49248 14841
+ 49263 49264
* 16918 14872
* 49251 14872
+ 49266 49267
= 49268 1
+ 49255 49264
+ 49257 49267
= 49271 49258
= 49267 1
+ 43232 49103
+ 49274 49104
+ 43140 49124
+ 49276 1
+ 43140 49157
= 49277 49278
spec 49211 49103 49212
spec 49279 49104 49280
* 43232 14841
* 17 14841
+ 49282 49283
* 43140 14872
* 127 14872
+ 49285 49286
= 49287 1
+ 49274 49283
+ 49276 49286
= 49290 49277
= 49286 1
+ 42680 1326
* 127 51
+ 49294 1601
= 49295 16766
refl 49293
law 49297
subst 49296 42680 17 42681 49298
* 127 246
+ 49294 268
= 49300 49301
spec 16877 51 16878
spec 49302 127 49303
subst 49292 49293 49104 49299 49304
refl 49289
law 49306
subst 49291 49283 49104 49305 49307
+ 1 49286
= 49287 49309
= 49285 1
* 43232 51
* 43232 127
+ 49312 49313
* 43140 51
* 43140 142
+ 49315 49316
= 49317 1
+ 43232 49313
+ 43140 49316
= 49320 49150
= 49316 1
* 1326 127
* 1 49323
* 1601 142
* 5 49325
= 49326 59
spec 43288 127 43289
refl 49324
law 49329
subst 49327 49323 49102 49328 49330
* 43140 1
* 5 43286
= 49332 49333
spec 85 1326 16791
spec 49334 127 49335
subst 49322 49324 49103 49331 49336
refl 49319
law 49338
subst 49321 49313 49103 49337 49339
+ 1 49316
= 49317 49341
spec 53 43232 4713
refl 49314
law 49344
subst 49342 49312 43232 49343 49345
subst 49318 49319 49274 49340 49346
* 43140 246
+ 49315 49332
= 49348 49349
* 49206 8
* 49206 5
* 49206 1
+ 49352 49353
= 49351 49354
all 49355
spec 74 43232 4713
spec 49356 51 49357
spec 49350 127 49358
subst 49311 49314 49274 49347 49359
refl 49284
law 49361
subst 49310 49282 49274 49360 49362
subst 49288 49289 49275 49308 49363
* 49251 1
+ 49332 268
= 49365 49366
* 49207 1
+ 49353 59
= 49368 49369
all 49370
spec 80 43232 4713
spec 49371 17 49372
spec 49367 14841 49373
subst 49273 49284 49275 49364 49374
subst 49273 49275 49117 49281 49375
refl 49270
law 49377
subst 49272 49264 49117 49376 49378
+ 1 49267
= 49268 49380
= 49266 1
* 64 51
* 64 127
+ 49383 49384
* 16918 51
* 16918 142
+ 49386 49387
= 49388 1
+ 64 49384
+ 16918 49387
= 49391 49136
* 16918 1
* 5 70
= 49393 49394
spec 85 5 16791
spec 49395 127 49396
refl 49390
law 49398
subst 49392 49384 49100 49397 49399
+ 1 49387
= 49388 49401
spec 53 64 4713
refl 49385
law 49404
subst 49402 49383 64 49403 49405
subst 49389 49390 49255 49400 49406
* 16918 246
+ 49386 49393
= 49408 49409
* 1326 8
* 1326 5
+ 49412 16920
= 49411 49413
all 49414
spec 74 64 4713
spec 49415 51 49416
spec 49410 127 49417
subst 49382 49385 49255 49407 49418
refl 49265
law 49420
subst 49381 49263 49255 49419 49421
subst 49269 49270 49256 49379 49422
* 49252 1
+ 49393 49365
= 49424 49425
* 49166 1
+ 16920 59
= 49427 49428
all 49429
spec 80 64 4713
spec 49430 49248 49431
spec 49426 14841 49432
subst 49254 49265 49256 49423 49433
subst 49254 49256 49119 49262 49434
* 49249 313
* 49252 591
= 49437 49424
refl 49436
law 49439
subst 49438 313 14841 14867 49440
* 1 591
= 49112 49442
= 49111 1
+ 64 43232
+ 49445 17
+ 16918 43140
+ 49447 1
+ 16918 49150
= 49448 49449
spec 49241 43232 49242
spec 49450 17 49451
= 49111 12750
= 49110 1
* 1 49160
* 5 25
+ 16918 59
= 49456 49457
spec 73 5 48607
spec 49458 1326 49459
= 49110 59
= 1181 1
= 1181 42
refl 475
law 49464
subst 49463 378 1326 17061 49465
subst 49462 49166 49160 49171 49466
refl 478
law 49468
subst 49461 475 49160 49467 49469
subst 49454 49455 49445 49460 49470
refl 479
law 49472
subst 49453 478 49445 49471 49473
subst 49444 49446 49249 49452 49474
refl 480
law 49476
subst 49443 479 49249 49475 49477
subst 49247 49436 49250 49441 49478
subst 49247 49250 49119 49435 49479
refl 481
law 49481
subst 49246 480 49119 49480 49482
subst 49115 49120 49109 49245 49483
subst 49114 481 49109 49484 49482
+ 49103 49160
+ 43232 49486
+ 49100 49487
+ 64 49488
+ 17 49489
+ 17 1601
+ 49124 49491
+ 43140 49492
+ 49121 49493
+ 16918 49494
+ 127 49495
= 49496 1
+ 17 49488
+ 64 49498
+ 127 49494
+ 16918 49500
= 49501 49136
= 49500 1
+ 17 49487
+ 49100 49504
+ 127 49493
+ 49121 49506
= 49507 49143
= 49506 1
+ 17 49486
+ 43232 49510
+ 127 49492
+ 43140 49512
= 49513 49150
= 49512 1
+ 49103 49161
+ 127 49491
+ 49124 49517
= 49518 49157
refl 49516
law 49520
subst 49519 49161 49105 49165 49521
+ 127 49157
+ 49124 128
= 49523 49524
spec 12762 49103 12763
spec 49525 49160 49526
subst 49515 49516 49106 49522 49527
refl 49511
law 49529
subst 49514 49510 49106 49528 49530
+ 127 49150
+ 43140 128
= 49532 49533
spec 12762 43232 12763
spec 49534 49486 49535
subst 49509 49511 49107 49531 49536
refl 49505
law 49538
subst 49508 49504 49107 49537 49539
+ 127 49143
+ 49121 128
= 49541 49542
spec 12762 49100 12763
spec 49543 49487 49544
subst 49503 49505 49108 49540 49545
refl 49499
law 49547
subst 49502 49498 49108 49546 49548
+ 127 49136
+ 16918 128
= 49550 49551
spec 12762 64 12763
spec 49552 49488 49553
subst 49497 49499 49109 49549 49554
= 49098 128
= 49097 1
+ 1 16796
+ 51 49558
* 49559 49160
+ 5 42872
+ 51 49561
* 49562 49491
= 49563 1
+ 49100 49274
+ 64 49565
+ 49160 49566
+ 49121 49276
+ 16918 49568
+ 49491 49569
= 49570 1
+ 49103 1326
+ 43232 49572
+ 49100 49573
+ 64 49574
+ 5 49575
+ 49124 1601
+ 43140 49577
+ 49121 49578
+ 16918 49579
+ 17 49580
= 49581 1
+ 5 49574
+ 64 49583
+ 17 49579
+ 16918 49585
= 49586 49136
= 49585 1
+ 5 49573
+ 49100 49589
+ 17 49578
+ 49121 49591
= 49592 49143
= 49591 1
+ 5 49572
+ 43232 49595
+ 17 49577
+ 43140 49597
= 49598 49150
+ 17 49157
+ 49124 25
= 49600 49601
spec 15524 49103 15525
spec 49602 1326 49603
refl 49596
law 49605
subst 49599 49595 49486 49604 49606
+ 17 49150
+ 43140 25
= 49608 49609
spec 15524 43232 15525
spec 49610 49572 49611
subst 49594 49596 49487 49607 49612
refl 49590
law 49614
subst 49593 49589 49487 49613 49615
+ 17 49143
+ 49121 25
= 49617 49618
spec 15524 49100 15525
spec 49619 49573 49620
subst 49588 49590 49488 49616 49621
refl 49584
law 49623
subst 49587 49583 49488 49622 49624
+ 17 49136
+ 16918 25
= 49626 49627
spec 15524 64 15525
spec 49628 49574 49629
subst 49582 49584 49489 49625 49630
+ 1326 49566
+ 5 49632
+ 1601 49569
+ 17 49634
= 49635 25
= 49634 1
+ 1326 49565
+ 64 49638
+ 1601 49568
+ 16918 49640
= 49641 49136
= 49640 1
+ 1326 49274
+ 49100 49644
+ 1601 49276
+ 49121 49646
= 49647 49143
= 49646 1
+ 1326 49103
+ 43232 49650
+ 1601 49124
+ 43140 49652
= 49653 49150
spec 16767 49103 16768
refl 49651
law 49656
subst 49654 49650 49572 49655 49657
+ 1601 49150
+ 43140 16765
= 49659 49660
+ 16727 8
+ 5 40817
= 49662 49663
all 49664
spec 34 1326 4713
spec 49665 43232 49666
spec 49661 49103 49667
subst 49649 49651 49573 49658 49668
refl 49645
law 49670
subst 49648 49644 49573 49669 49671
+ 1601 49143
+ 49121 16765
= 49673 49674
spec 49665 49100 49666
spec 49675 49274 49676
subst 49643 49645 49574 49672 49677
refl 49639
law 49679
subst 49642 49638 49574 49678 49680
+ 1601 49136
+ 16918 16765
= 49682 49683
spec 49665 64 49666
spec 49684 49565 49685
subst 49637 49639 49575 49681 49686
refl 49633
law 49688
subst 49636 49632 49575 49687 49689
+ 49491 1
+ 17 16765
= 49691 49692
spec 15539 1326 15540
spec 49693 49566 49694
subst 49571 49633 49576 49690 49695
subst 49571 49576 49489 49631 49696
* 51 49160
* 49558 49160
+ 49698 49699
* 51 49491
* 49561 49491
+ 49701 49702
= 49703 1
+ 49160 49699
+ 49491 49702
= 49706 49691
= 49702 1
+ 49100 49103
+ 49445 49709
+ 49121 49124
+ 49447 49711
= 49712 1
+ 43232 49709
+ 64 49714
+ 43140 49711
+ 16918 49716
= 49717 49136
+ 43140 49143
+ 49121 49150
= 49719 49720
+ 49206 1
+ 5 49722
= 49209 49723
all 49724
spec 34 43232 4713
spec 49725 49100 49726
spec 49721 49103 49727
refl 49715
law 49729
subst 49718 49714 49565 49728 49730
spec 49450 49709 49451
subst 49713 49715 49566 49731 49732
* 16796 49160
+ 49455 49734
* 5 49491
* 42872 49491
+ 49736 49737
= 49738 1
+ 49445 49734
+ 49447 49737
= 49741 49448
= 49737 1
* 16796 5
* 16796 1326
+ 49744 49745
* 42872 17
* 42872 1601
+ 49747 49748
= 49749 1
+ 49100 49745
+ 49121 49748
= 49752 49143
= 49748 1
* 127 1326
* 1 49755
* 142 1601
* 5 49757
= 49758 59
= 49757 1
* 378 127
* 1180 142
= 49762 17058
refl 49761
law 49764
subst 49763 378 1326 17061 49765
= 1 49762
* 142 268
= 43220 49768
spec 43166 17 43167
spec 49769 127 49770
subst 49767 49761 49755 49771 49765
subst 49760 49761 49323 49766 49772
subst 49760 49323 49102 49328 49773
refl 49756
law 49775
subst 49759 49755 49102 49774 49776
spec 43247 1326 43248
subst 49754 49756 49103 49777 49778
refl 49751
law 49780
subst 49753 49745 49103 49779 49781
+ 1 49748
= 49749 49783
= 49747 1
* 1 163
* 5 161
= 49787 59
refl 49786
law 49789
subst 49788 163 16774 43156 49790
spec 43247 5 43248
subst 49785 49786 49100 49791 49792
refl 49746
law 49794
subst 49784 49744 49100 49793 49795
subst 49750 49751 49709 49782 49796
* 42872 25
+ 49747 43245
= 49798 49799
* 1316 8
* 1316 5
* 1316 1
+ 49802 49803
= 49801 49804
all 49805
spec 74 16796 4713
spec 49806 5 49807
spec 49800 1326 49808
subst 49743 49746 49709 49797 49809
refl 49740
law 49811
subst 49742 49734 49709 49810 49812
+ 1 49737
= 49738 49814
refl 49735
law 49816
subst 49815 49455 49445 49460 49817
subst 49739 49740 49710 49813 49818
* 49561 1
+ 59 43245
= 49820 49821
spec 79 16796 48632
spec 49822 49160 49823
subst 49708 49735 49710 49819 49824
subst 49708 49710 49566 49733 49825
refl 49705
law 49827
subst 49707 49699 49566 49826 49828
+ 1 49702
= 49703 49830
= 49701 1
* 51 1326
+ 2009 49833
* 51 1601
+ 14945 49835
= 49836 1
+ 5 49833
+ 17 49835
= 49839 25
spec 56 1326 4713
refl 49838
law 49842
subst 49840 49833 1326 49841 49843
+ 1 49835
= 49836 49845
refl 49834
law 49847
subst 49846 2009 5 15329 49848
subst 49837 49838 49160 49844 49849
* 51 25
+ 14945 55
= 49851 49852
spec 14901 5 14902
spec 49853 1326 49854
subst 49832 49834 49160 49850 49855
refl 49700
law 49857
subst 49831 49698 49160 49856 49858
subst 49704 49705 49567 49829 49859
* 49562 1
+ 55 49820
= 49861 49862
spec 9310 49558 9311
spec 49863 49160 49864
subst 49564 49700 49567 49860 49865
subst 49564 49567 49489 49697 49866
* 49559 475
* 49562 1181
= 49869 49861
refl 49868
law 49871
subst 49870 475 49160 49467 49872
* 1 1181
= 49097 49874
= 696 1
+ 49558 51
+ 49561 51
= 49878 1
+ 51 16796
+ 1 49880
spec 14250 16796 14252
+ 16796 51
+ 1 49883
+ 42872 51
+ 5 49885
= 49886 8
+ 42872 1
+ 1 42872
= 49888 49889
spec 15 16796 4713
spec 49890 51 49891
refl 49884
law 49893
subst 49887 49883 49880 49892 49894
+ 49561 1
+ 5 49888
= 49896 49897
spec 22 16796 5287
spec 49898 51 49899
subst 49879 49884 49881 49895 49900
subst 49879 49881 49559 49882 49901
s 49558
= 1 49878
+ 49558 0
s 49905
+ 49561 0
s 49907
= 49908 208
add0 49558
law 49910
refl 49906
law 49912
subst 49909 49905 49558 49911 49913
addS 49558 0
law 49915
subst 49879 49906 49903 49914 49916
refl 49877
law 49918
subst 49904 49877 49903 49917 49919
= 696 208
= 598 1
* 14841 1
* 14872 5
= 49924 1
+ 55 268
+ 2009 1084
= 49927 1
+ 1 268
+ 5 1084
= 49930 8
refl 49929
law 49932
subst 49931 268 16796 43253 49933
+ 1 1084
= 49927 49935
refl 49926
law 49937
subst 49936 55 1 49032 49938
subst 49928 49929 49558 49934 49939
* 14872 1
+ 55 1086
= 49941 49942
spec 9310 127 9311
spec 49943 1 49944
subst 49925 49926 49558 49940 49945
= 598 64
refl 318
law 49948
subst 49947 313 14841 14867 49949
subst 49922 49923 49558 49946 49950
refl 474
law 49952
subst 49921 318 49558 49951 49953
subst 49876 49903 49877 49920 49954
subst 49876 49877 49559 49902 49955
refl 476
law 49957
subst 49875 474 49559 49956 49958
subst 49557 49868 49560 49873 49959
subst 49557 49560 49489 49867 49960
refl 477
law 49962
subst 49556 476 49489 49961 49963
subst 49099 49490 49109 49555 49964
subst 49099 49109 481 49485 49965
gen 49966
gen 49967
gen 49968
gen 49969
mp 486 49096 49970
intro 49971
imp 453 47995
all 49973
imp 49974 89
all 49975
imp 49976 89
imp 219 49977
all 49978
spec 49978 1 4713
spec 107 1 4713
mp 107 49980 49981
intro 49982
imp 317 47995
all 49984
imp 49985 89
all 49986
imp 49987 89
imp 409 49988
imp 49978 49989
all 49990
imp 2027 464
all 49992
imp 49993 89
all 49994
imp 49995 89
imp 112 49996
ind 49978
s 44079
* 49999 1
* 333 0
s 50001
= 50000 50002
imp 50003 89
all 50004
imp 50005 89
imp 2027 50006
all 50007
spec 49994 0 4713
mp 50008 50009 36999
intro 50010
intro 50011
mp 49997 49998 50012
spec 47277 5 47278
mp 117 50014 33941
mp 409 50015 4713
mp 219 4713 50016
* 22944 17
s 50018
= 48003 50019
imp 50020 89
all 50021
imp 50022 89
imp 34267 50023
all 50024
imp 50025 89
all 50026
imp 50027 89
* 414 5
= 50029 48174
imp 50030 89
all 50031
imp 50032 89
imp 50033 89
all 50034
* 544 5
= 50036 48185
imp 50037 89
all 50038
imp 50039 89
imp 50040 89
all 50041
imp 50042 89
imp 1148 50043
imp 41376 50044
imp 46937 50045
imp 1419 50046
imp 1875 1780
imp 259 50048
all 50049
* 715 5
s 48210
= 50051 50052
imp 50053 89
all 50054
imp 50055 89
imp 50056 89
all 50057
imp 50058 89
imp 409 50059
imp 43462 50060
imp 50050 50061
imp 1464 50062
all 50063
imp 393 4077
imp 259 50065
all 50066
* 748 5
* 2190 1
s 50069
= 50068 50070
imp 50071 89
all 50072
imp 50073 89
imp 50074 89
all 50075
imp 50076 89
imp 409 50077
imp 405 50078
imp 50067 50079
imp 795 50080
all 50081
all 50082
spec 430 127 4713
spec 50083 17 50084
spec 50064 17 50085
spec 50047 5 50086
mp 389 50087 4713
mp 401 50088 4713
mp 41372 50089 41408
mp 770 50090 4713
* 23168 17
s 50092
= 48325 50093
imp 50094 89
all 50095
imp 50096 89
imp 2300 50097
all 50098
imp 50099 89
all 50100
imp 50101 89
* 2456 1
* 23183 17
s 50104
= 50103 50105
imp 50106 89
all 50107
imp 50108 89
imp 2167 50109
all 50110
imp 50111 89
all 50112
imp 50113 89
* 142 50093
+ 50115 17
* 23168 50116
s 50117
= 48325 50118
imp 50119 89
all 50120
imp 50121 89
imp 2300 50122
all 50123
* 17 48174
+ 50125 1
spec 50112 50126 4713
* 748 1
= 50128 5
imp 50129 89
all 50130
imp 50131 89
s 48400
* 48051 50133
* 127 50133
+ 50135 5
* 22944 50136
s 50137
= 1 50118
* 23168 1
s 50140
* 142 50141
+ 50142 1
* 23168 50143
s 50144
* 48301 50141
= 50145 50146
* 23183 1
s 50148
* 5 50149
+ 50150 1
* 23183 50151
s 50152
* 23183 5
s 50154
* 50155 50149
= 50153 50156
all 50157
spec 441 22944 4713
spec 50158 127 50159
spec 50147 5 50160
refl 50138
law 50162
subst 50139 50138 50134 50161 50163
* 48301 50093
= 48325 50165
imp 50166 89
all 50167
imp 50168 89
* 23183 394
s 50170
= 50128 50171
imp 50172 89
all 50173
imp 50174 89
* 50171 5
= 50128 50176
imp 50177 89
all 50178
imp 50179 89
imp 50175 50180
= 48254 17
imp 50182 89
all 50183
imp 50184 89
= 48254 69
imp 50186 89
all 50187
imp 50188 89
imp 50185 50189
all 50190
* 208 542
s 50192
spec 279 50193 4713
spec 50191 48051 50194
spec 50181 50133 50195
= 50103 50171
imp 50197 89
all 50198
imp 50199 89
imp 1468 50200
spec 50201 1 4713
spec 224 142 36656
spec 281 142 27660
mp 2300 50204 4713
mp 817 50203 50205
mp 31589 50206 4713
mp 1189 50202 50207
mp 48329 50196 50208
mp 50169 4713 50209
intro 50210
* 23183 127
s 50212
* 50171 50213
= 50103 50214
imp 50215 89
all 50216
imp 50217 89
subst 967 1 142 4713 10100
* 31664 1
= 50220 5
imp 50221 89
all 50222
imp 50223 89
* 50133 48051
= 1 50165
* 48301 1
* 1 48301
= 50227 50228
spec 66 48051 4713
spec 50229 50133 50230
refl 50134
law 50232
subst 50226 50134 50225 50231 50233
* 31629 1
= 50235 50093
imp 50236 89
all 50237
imp 50238 89
= 50220 50213
imp 50240 89
all 50241
imp 50242 89
* 50213 5
= 50220 50244
imp 50245 89
all 50246
imp 50247 89
imp 50243 50248
* 873 753
s 50250
* 50251 1
= 50252 17
imp 50253 89
all 50254
imp 50255 89
= 50252 69
imp 50257 89
all 50258
imp 50259 89
imp 50256 50260
all 50261
spec 279 2881 4713
spec 50262 50133 50263
spec 50249 48051 50264
* 2881 17
= 50266 50133
spec 50237 17 4713
mp 50267 50268 4713
intro 50269
mp 50239 50265 50270
subst 50224 50225 50134 50234 50271
subst 50218 142 1 50219 50272
mp 50169 4713 50273
intro 50274
mp 31589 50211 50275
intro 50276
dne 50277
subst 50132 50134 50138 50164 50278
intro 50279
gen 50280
mp 50124 50127 50281
intro 50282
mp 50114 4713 50283
intro 50284
gen 50285
mp 50032 4713 50286
intro 50287
dne 50288
mp 50102 4713 50289
intro 50290
gen 50291
mp 50035 50091 50292
intro 50293
dne 50294
mp 50028 4713 50295
intro 50296
gen 50297
mp 49976 50017 50298
intro 50299
dne 50300
intro 50301
intro 50302
gen 50303
mp 49991 50013 50304
mp 49979 49983 50305
intro 50306
intro 50307
gen 50308
gen 50309
mp 473 49972 50310
intro 50311
s 163
* 17 50313
+ 50314 5
* 127 50315
s 50316
= 50317 1
* 17 17
* 5 50319
* 1 50320
+ 16772 16918
+ 50321 50322
+ 51 50323
s 378
* 50325 50313
= 1 50326
= 50326 1
+ 51 16918
+ 51 16772
* 50329 50330
+ 51 1326
+ 51 16774
* 50332 50333
= 50334 1
+ 50321 16918
+ 50330 50336
* 5 49102
+ 50338 1326
+ 50333 50339
= 50340 1
+ 16772 50336
+ 51 50342
+ 16774 50339
+ 51 50344
= 50345 246
+ 50338 1
+ 16774 50347
+ 16774 1
+ 50338 50349
= 50348 50350
+ 1321 8
+ 1321 1
+ 5 50353
= 50352 50354
all 50355
spec 34 16772 4713
spec 50356 50321 50357
spec 50351 16918 50358
refl 50343
law 50360
subst 50346 50342 50323 50359 50361
+ 50333 1
+ 51 50349
= 50363 50364
spec 12642 16772 12643
spec 50365 50336 50366
subst 50341 50343 50324 50362 50367
* 51 50330
* 16918 50330
+ 50369 50370
* 51 50333
* 1326 50333
+ 50372 50373
= 50374 1
+ 50330 50370
+ 50333 50373
= 50377 50363
= 50373 1
+ 16918 50321
+ 1326 1
+ 1 1326
= 50381 50382
spec 15 16918 4713
spec 50383 50321 50384
* 16918 16772
+ 49386 50386
* 1326 51
* 1326 16774
+ 50388 50389
= 50390 1
+ 16918 50386
+ 1326 50389
= 50393 50381
= 50389 1
* 1 50319
* 5 50396
* 5 49101
* 17 50398
= 50399 1
* 64 50319
spec 49395 50319 49396
* 59 50319
* 69 49101
* 1 49101
= 50404 50405
refl 50403
law 50407
subst 50406 59 64 40657 50408
= 1 50404
spec 16923 1 16924
spec 84 50319 50411
subst 50410 50403 50397 50412 50408
subst 50400 50403 50401 50409 50413
subst 50400 50401 50321 50402 50414
* 17 16772
* 5 50416
* 127 16774
* 17 50418
= 50419 70
= 50418 1
* 16772 17
spec 16844 17 16845
* 70 17
* 163 127
= 50425 16796
refl 50424
law 50427
subst 50426 70 16772 16820 50428
= 1 50425
spec 16856 17 16862
subst 50430 50424 50416 50431 50428
subst 50421 50424 50422 50429 50432
subst 50421 50422 50396 50423 50433
refl 50417
law 50435
subst 50420 50416 50396 50434 50436
spec 16922 16772 16925
subst 50395 50417 50397 50437 50438
subst 50395 50397 50321 50415 50439
refl 50392
law 50441
subst 50394 50386 50321 50440 50442
+ 1 50389
= 50390 50444
spec 53 16918 4713
refl 50387
law 50447
subst 50445 49386 16918 50446 50448
subst 50391 50392 50380 50443 50449
* 1326 246
+ 50388 16920
= 50451 50452
* 1601 8
+ 43142 43286
= 50454 50455
all 50456
spec 74 16918 4713
spec 50457 51 50458
spec 50453 16772 50459
subst 50379 50387 50380 50450 50460
subst 50379 50380 50336 50385 50461
refl 50376
law 50463
subst 50378 50370 50336 50462 50464
+ 1 50373
= 50374 50466
= 50372 1
* 51 16772
+ 14875 50469
* 51 16774
+ 14875 50471
= 50472 1
+ 51 50469
+ 51 50471
= 50475 246
spec 56 16772 4713
refl 50474
law 50478
subst 50476 50469 16772 50477 50479
+ 1 50471
= 50472 50481
refl 50470
law 50483
subst 50482 14875 51 14890 50484
subst 50473 50474 50330 50480 50485
spec 14897 16772 14903
subst 50468 50470 50330 50486 50487
refl 50371
law 50489
subst 50467 50369 50330 50488 50490
subst 50375 50376 50337 50465 50491
* 50332 1
+ 55 16920
= 50493 50494
spec 9310 16918 9311
spec 50495 50330 50496
subst 50335 50371 50337 50492 50497
subst 50335 50337 50324 50368 50498
* 50329 432
* 50332 50313
= 50501 50493
= 50313 1
+ 16772 51
+ 1 16774
= 50349 50505
spec 15 16772 4713
spec 50506 51 50507
s 16772
+ 16774 51
= 1 50510
= 50510 1
+ 16772 0
s 50513
+ 16774 0
s 50515
= 50516 208
add0 16772
law 50518
refl 50514
law 50520
subst 50517 50513 16772 50519 50521
addS 16772 0
law 50523
subst 50512 50514 50509 50522 50524
refl 50504
law 50526
subst 50511 50504 50509 50525 50527
= 50313 208
refl 432
law 50530
subst 50529 70 16772 16820 50531
subst 50503 50509 50504 50528 50532
subst 50503 50504 50330 50508 50533
refl 50500
law 50535
subst 50502 432 50330 50534 50536
* 1 50313
= 50326 50538
= 50325 1
+ 16918 51
spec 50383 51 50384
s 16918
+ 1326 51
= 1 50544
= 50544 1
+ 16918 0
s 50547
+ 1326 0
s 50549
= 50550 208
add0 16918
law 50552
refl 50548
law 50554
subst 50551 50547 16918 50553 50555
addS 16918 0
law 50557
subst 50546 50548 50543 50556 50558
refl 50541
law 50560
subst 50545 50541 50543 50559 50561
= 50325 208
refl 437
law 50564
subst 50563 69 16918 16930 50565
subst 50540 50543 50541 50562 50566
subst 50540 50541 50329 50542 50567
refl 438
law 50569
subst 50539 437 50329 50568 50570
subst 50328 50500 50331 50537 50571
subst 50328 50331 50324 50499 50572
subst 50327 438 50324 50573 50570
+ 50323 51
+ 16774 1326
+ 50338 50576
+ 50577 51
= 50578 1
+ 51 50322
+ 50321 50580
+ 50338 246
+ 51 50347
= 50582 50583
* 17 49123
+ 50585 8
+ 50585 1
+ 5 50587
= 50586 50588
all 50589
spec 34 50321 4713
spec 50590 51 50591
spec 50584 50322 50592
+ 50322 51
+ 50321 50594
+ 50576 51
+ 50338 50596
= 50597 50347
= 50596 1
+ 16772 50329
+ 16774 246
= 50601 50364
spec 50356 51 50357
spec 50602 16918 50603
+ 16772 50541
+ 16774 50544
= 50606 50349
refl 50605
law 50608
subst 50607 50541 50329 50542 50609
+ 50576 1
+ 16774 50381
= 50611 50612
+ 1321 5
+ 50614 1
= 50615 50352
all 50616
spec 23 16772 4713
spec 50617 16918 50618
spec 50613 51 50619
subst 50599 50605 50600 50610 50620
subst 50599 50600 50580 50604 50621
refl 50595
law 50623
subst 50598 50594 50580 50622 50624
+ 50577 1
+ 50338 50611
= 50626 50627
+ 50585 5
+ 50629 1
= 50630 50586
all 50631
spec 23 50321 4713
spec 50632 50322 50633
spec 50628 51 50634
subst 50579 50595 50581 50625 50635
subst 50579 50581 50324 50593 50636
s 50323
= 1 50578
+ 50323 0
s 50640
+ 50577 0
s 50642
= 50643 208
add0 50323
law 50645
refl 50641
law 50647
subst 50644 50640 50323 50646 50648
addS 50323 0
law 50650
subst 50579 50641 50638 50649 50651
refl 50575
law 50653
subst 50639 50575 50638 50652 50654
= 50317 208
= 50316 1
* 1 16918
+ 50658 5
+ 1 50659
* 17 50660
* 5 1326
+ 50662 17
+ 5 50663
* 127 50664
= 50665 1
* 17 50659
+ 70 50667
* 127 50663
+ 163 50669
= 50670 1
+ 16772 50667
+ 16774 50669
= 50673 50349
= 50669 1
* 17 50658
+ 50676 69
* 127 50662
+ 50678 378
= 50679 1
+ 50321 69
+ 50338 378
= 50682 50347
refl 50681
law 50684
subst 50683 69 16918 16930 50685
+ 1 378
= 50679 50687
= 50678 1
* 17 16918
* 1 50690
* 5 49755
= 50692 59
= 49755 1
* 16918 17
spec 16922 17 16925
* 69 17
= 49761 16796
refl 50697
law 50699
subst 50698 69 16918 16930 50700
= 1 49761
spec 16936 17 16937
subst 50702 50697 50690 50703 50700
subst 50694 50697 50695 50701 50704
subst 50694 50695 50320 50696 50705
refl 50691
law 50707
subst 50693 50690 50320 50706 50708
* 16772 16918
spec 16844 16918 16845
* 70 16918
* 163 1326
= 50713 43232
refl 50712
law 50715
subst 50714 70 16772 16820 50716
= 1 50713
spec 16856 16918 16862
subst 50718 50712 50676 50719 50716
subst 50689 50712 50710 50717 50720
subst 50689 50710 50691 50711 50721
subst 50689 50691 50321 50709 50722
refl 50677
law 50724
subst 50688 50676 50321 50723 50725
subst 50680 50681 50336 50686 50726
+ 50662 1
* 127 50728
+ 50678 268
= 50729 50730
spec 16877 50658 16878
spec 50731 5 50732
subst 50675 50677 50336 50727 50733
refl 50672
law 50735
subst 50674 50667 50336 50734 50736
+ 1 50669
= 50670 50738
refl 50668
law 50740
subst 50739 70 16772 16820 50741
subst 50671 50672 50342 50737 50742
spec 40881 50659 40882
subst 50666 50668 50342 50743 50744
subst 50666 50342 50323 50359 50745
= 50316 268
= 50315 1
+ 50659 1
+ 50663 5
= 50750 1
+ 50658 13
+ 50662 8
+ 5 50728
= 50753 50754
* 17 1601
+ 50756 8
+ 50756 1
+ 5 50758
= 50757 50759
all 50760
spec 34 50658 4713
spec 50761 1 50762
spec 50755 5 50763
+ 50658 8
+ 50662 18
= 50766 50728
refl 50765
law 50768
subst 50767 8 13 29813 50769
+ 50663 1
+ 50662 25
= 50771 50772
+ 50756 5
+ 50774 1
= 50775 50757
all 50776
spec 23 50658 4713
spec 50777 5 50778
spec 50773 1 50779
subst 50751 50765 50752 50770 50780
subst 50751 50752 50660 50764 50781
= 50315 13
= 50314 1
* 5 50330
* 17 50333
= 50786 1
+ 5 50658
spec 29811 50658 29812
* 5 16772
+ 39802 50790
* 17 16774
+ 42680 50792
= 50793 1
+ 5 50790
+ 17 50792
= 50796 25
= 50792 1
* 64 17
spec 49395 17 49396
* 59 17
* 69 127
= 50802 16796
refl 50801
law 50804
subst 50803 59 64 40657 50805
= 1 50802
spec 84 17 50411
subst 50807 50801 50790 50808 50805
subst 50798 50801 50799 50806 50809
subst 50798 50799 50658 50800 50810
refl 50795
law 50812
subst 50797 50790 50658 50811 50813
+ 1 50792
= 50793 50815
refl 50791
law 50817
subst 50816 39802 5 48579 50818
subst 50794 50795 50788 50814 50819
spec 48586 16772 48587
subst 50787 50791 50788 50820 50821
subst 50787 50788 50659 50789 50822
= 50314 70
refl 433
law 50825
subst 50824 432 50330 50534 50826
subst 50784 50785 50659 50823 50827
refl 434
law 50829
subst 50783 433 50659 50828 50830
subst 50748 50749 50660 50782 50831
refl 435
law 50833
subst 50747 434 50660 50832 50834
subst 50657 50661 50323 50746 50835
refl 436
law 50837
subst 50656 435 50323 50836 50838
subst 50318 50638 50575 50655 50839
subst 50318 50575 50324 50637 50840
subst 50318 50324 438 50574 50841
gen 50842
gen 50843
gen 50844
mp 442 50312 50845
intro 50846
* 2029 5
* 2881 1
s 50849
= 50848 50850
imp 50851 89
all 50852
imp 50853 89
imp 50854 89
all 50855
imp 50856 89
= 58 394
imp 50858 89
all 50859
spec 46936 208 4713
spec 250 1 4713
mp 250 50861 50862
imp 40702 89
spec 34029 127 34034
+ 208 5
= 50866 17
spec 451 5 4713
+ 6 17
= 50869 1
+ 246 5
spec 12642 1 12643
spec 12641 5 50872
= 50869 42
refl 50866
law 50875
subst 50874 208 246 12786 50876
subst 50870 50871 42144 50873 50877
subst 50870 42144 7 42162 50878
subst 50870 7 17 4713 50879
mp 50867 50868 50880
intro 50881
mp 453 50865 50882
mp 50864 50883 4713
mp 1148 50863 50884
* 3045 5
s 50235
= 50886 50887
imp 50888 89
all 50889
imp 50890 89
imp 50891 89
all 50892
imp 50893 89
* 2029 1
* 2028 2028
* 2028 50896
s 50897
= 50895 50898
imp 50899 89
all 50900
= 246 2028
imp 50902 89
all 50903
imp 50904 89
spec 376 410 4713
= 246 598
imp 50907 89
all 50908
imp 50909 89
imp 259 50910
imp 44044 50911
spec 266 183 4713
spec 50912 394 50913
mp 33998 50914 48152
mp 1464 50915 4713
mp 50905 50906 50916
* 21633 5
s 50220
= 50918 50919
imp 50920 89
all 50921
imp 50922 89
imp 50923 89
all 50924
imp 50925 89
* 591 17
* 591 3044
* 50927 50928
+ 50929 5
* 3045 50930
= 50931 50887
imp 50932 89
all 50933
imp 50934 89
* 313 2028
* 44101 50936
+ 50937 1
spec 50924 50938 4713
* 2029 50938
* 2881 50937
s 50941
= 50940 50942
spec 50933 50937 4713
= 50931 1
* 2029 50937
+ 50946 50895
* 3045 50929
+ 50948 50886
= 50949 1
+ 50946 50898
* 3044 3044
* 3044 50952
s 50953
+ 50948 50954
= 50955 1
* 543 50937
s 50957
+ 50946 50958
* 1954 50929
s 50960
+ 50948 50961
= 50962 1
+ 2029 543
* 50964 50937
s 50965
+ 3045 1954
* 50967 50929
s 50968
* 1 50929
s 50970
= 50969 50971
= 1 31629
= 31629 1
+ 313 183
* 50975 542
s 50976
* 38706 549
s 50978
= 50979 1
+ 2028 543
s 50981
= 1 50967
+ 3045 1
+ 3044 1
s 50985
= 50984 50986
spec 11 2028 4713
spec 50987 543 50988
refl 50964
law 50990
subst 50983 50964 50982 50989 50991
= 50979 208
* 38706 1
+ 601 318
= 50994 50995
+ 593 5
* 50997 1
+ 47474 59
= 50998 50999
all 51000
spec 80 313 4713
spec 51001 183 51002
spec 50996 542 51003
refl 50977
law 51005
subst 50993 50976 50981 51004 51006
subst 50980 50982 50964 50992 51007
s 39040
= 31629 51009
+ 313 17
s 51011
= 1 38706
addS 313 17
law 51014
refl 50975
law 51016
subst 51013 50975 51012 51015 51017
= 593 208
+ 591 127
= 1 51020
refl 51011
law 51022
subst 51021 51011 142 4713 51023
subst 51019 142 51011 51024 38690
subst 38223 51012 50975 51018 51025
refl 2881
law 51027
subst 51010 591 50975 51026 51028
subst 50974 50977 50964 51008 51029
subst 50973 2881 50964 51030 51028
refl 50966
law 51032
subst 50972 50964 2881 51031 51033
+ 50946 50957
s 51035
+ 50948 50960
s 51037
= 51038 208
= 1 50968
* 50967 1
* 3045 1
* 1954 1
+ 51042 51043
= 51041 51044
+ 21633 5
* 51046 1
* 21633 1
+ 51048 59
= 51047 51049
all 51050
spec 80 2029 4713
spec 51051 543 51052
spec 51045 50937 51053
refl 50965
law 51055
subst 51040 50965 51035 51054 51056
refl 51036
law 51058
subst 51039 51035 50965 51057 51059
addS 50946 50957
law 51061
subst 50963 51036 50966 51060 51062
subst 50963 50966 50942 51034 51063
+ 50948 208
= 50955 51065
= 1 50960
= 50960 1
* 183 44101
* 542 50936
* 51069 51070
* 549 50928
* 1 51072
= 51073 50953
* 313 50927
= 1 51075
= 51075 1
* 313 44087
* 313 17
* 591 51079
= 51080 601
refl 51078
law 51082
subst 51081 44087 542 4713 51083
+ 50662 16774
+ 16918 51085
+ 5 51086
= 1 51080
= 51080 1
+ 5 16918
* 14841 51090
* 14872 49104
= 51092 1
+ 51090 51085
+ 49104 1
+ 17 50381
= 51095 51096
spec 15539 16918 15540
spec 51097 51085 51098
* 51 51090
* 127 51090
+ 51100 51101
* 51 49104
* 142 49104
+ 51103 51104
= 51105 1
+ 51090 51101
+ 49104 51104
= 51108 51095
= 51104 1
+ 16774 50662
+ 1 1321
= 50353 51112
spec 15 16774 4713
spec 51113 50662 51114
* 127 16918
+ 163 51116
* 142 1326
+ 161 51118
= 51119 1
+ 16774 51116
+ 1321 51118
= 51122 50353
= 51118 1
* 5 378
* 17 1180
= 51126 70
refl 51125
law 51128
subst 51127 378 1326 17061 51129
* 16774 17
spec 43151 17 43152
* 163 17
* 161 127
= 51134 16796
refl 51133
law 51136
subst 51135 163 16774 43156 51137
= 1 51134
spec 43162 17 43168
subst 51139 51133 51116 51140 51137
subst 51124 51133 51131 51138 51141
subst 51124 51131 51125 51132 51142
subst 51124 51125 50662 51130 51143
refl 51121
law 51145
subst 51123 51116 50662 51144 51146
+ 1 51118
= 51119 51148
refl 51117
law 51150
subst 51149 163 16774 43156 51151
subst 51120 51121 51111 51147 51152
* 142 25
+ 161 1086
= 51154 51155
* 394 8
+ 1051 1053
= 51157 51158
all 51159
spec 74 127 4713
spec 51160 5 51161
spec 51156 16918 51162
subst 51110 51117 51111 51153 51163
subst 51110 51111 51085 51115 51164
refl 51107
law 51166
subst 51109 51101 51085 51165 51167
+ 1 51104
= 51105 51169
= 51103 1
* 51 16918
+ 2009 51172
+ 14945 49833
= 51174 1
+ 5 51172
+ 17 49833
= 51177 25
spec 56 16918 4713
refl 51176
law 51180
subst 51178 51172 16918 51179 51181
+ 1 49833
= 51174 51183
refl 51173
law 51185
subst 51184 2009 5 15329 51186
subst 51175 51176 51090 51182 51187
spec 49853 16918 49854
subst 51171 51173 51090 51188 51189
refl 51102
law 51191
subst 51170 51100 51090 51190 51192
subst 51106 51107 51094 51168 51193
spec 49943 51090 49944
subst 51093 51102 51094 51194 51195
subst 51093 51094 51087 51099 51196
* 14841 44087
* 14872 51079
= 51199 49941
= 51079 1
* 15521 5
* 14841 17
= 51203 1
+ 2009 69
+ 14945 378
= 51206 1
+ 5 69
+ 17 378
= 51209 25
refl 51208
law 51211
subst 51210 69 16918 16930 51212
= 51206 50687
refl 51205
law 51215
subst 51214 2009 5 15329 51216
subst 51207 51208 51090 51213 51217
= 49923 49926
spec 9310 17 9311
spec 51219 5 51220
subst 51204 51205 51090 51218 51221
= 51079 16772
refl 44087
law 51224
subst 51223 183 15521 15573 51225
subst 51201 51202 51090 51222 51226
refl 51198
law 51228
subst 51200 44087 51090 51227 51229
* 1 51079
= 51080 51231
subst 51232 313 14841 14867 51083
subst 51089 51198 51091 51230 51233
subst 51089 51091 51087 51197 51234
subst 51088 51078 51087 51235 51083
+ 5 16774
* 15521 51237
+ 17 1321
* 14841 51239
= 51240 1
+ 16918 50662
+ 51237 51242
+ 1326 50756
+ 51239 51244
= 51245 1
+ 16774 51242
+ 5 51247
+ 1321 51244
+ 17 51249
= 51250 25
= 51249 1
+ 16918 51111
+ 1321 50756
+ 1326 51254
= 51255 50381
refl 51253
law 51257
subst 51256 51111 51085 51115 51258
+ 1321 50381
+ 1326 50353
= 51260 51261
+ 1598 8
+ 5 16965
= 51263 51264
all 51265
spec 34 16774 4713
spec 51266 16918 51267
spec 51262 50662 51268
subst 51252 51253 51086 51259 51269
refl 51248
law 51271
subst 51251 51247 51086 51270 51272
+ 51239 1
+ 17 50353
= 51274 51275
spec 15539 16774 15540
spec 51276 51242 51277
subst 51246 51248 51087 51273 51278
* 51 51237
* 17 51237
+ 51280 51281
* 51 51239
* 127 51239
+ 51283 51284
= 51285 1
+ 51237 51281
+ 51239 51284
= 51288 51274
= 51284 1
+ 69 50792
* 127 1321
+ 378 51292
= 51293 1
+ 16918 50792
+ 1326 51292
= 51296 50381
= 51292 1
* 16918 127
spec 16922 127 16925
* 378 142
= 51301 17058
refl 50802
law 51303
subst 51302 69 16918 16930 51304
= 1 51301
spec 16936 127 16937
subst 51306 50802 50792 51307 51304
subst 51298 50802 51299 51305 51308
subst 51298 51299 50662 51300 51309
refl 51295
law 51311
subst 51297 50792 50662 51310 51312
+ 1 51292
= 51293 51314
refl 51291
law 51316
subst 51315 69 16918 16930 51317
subst 51294 51295 51242 51313 51318
* 127 25
+ 378 268
= 51320 51321
spec 16877 5 16878
spec 51322 16774 51323
subst 51290 51291 51242 51319 51324
refl 51287
law 51326
subst 51289 51281 51242 51325 51327
+ 1 51284
= 51285 51329
= 51283 1
+ 2009 50471
* 51 1321
+ 14945 51333
= 51334 1
+ 5 50471
+ 17 51333
= 51337 25
spec 56 16774 4713
refl 51336
law 51340
subst 51338 50471 16774 51339 51341
+ 1 51333
= 51334 51343
refl 51332
law 51345
subst 51344 2009 5 15329 51346
subst 51335 51336 51237 51342 51347
spec 49853 16774 49854
subst 51331 51332 51237 51348 51349
refl 51282
law 51351
subst 51330 51280 51237 51350 51352
subst 51286 51287 51243 51328 51353
spec 51219 51237 51220
subst 51241 51282 51243 51354 51355
subst 51241 51243 51087 51279 51356
* 15521 44101
* 14841 50927
= 51359 49923
= 50927 1
* 14841 5
* 14872 17
= 51363 1
+ 2009 163
+ 14945 161
= 51366 1
+ 5 163
+ 17 161
= 51369 25
refl 51368
law 51371
subst 51370 163 16774 43156 51372
+ 1 161
= 51366 51374
refl 51365
law 51376
subst 51375 2009 5 15329 51377
subst 51367 51368 51237 51373 51378
spec 49943 5 49944
subst 51364 51365 51237 51379 51380
= 50927 16772
refl 44101
law 51383
subst 51382 313 14841 14867 51384
subst 51361 51362 51237 51381 51385
refl 51358
law 51387
subst 51360 44101 51237 51386 51388
* 1 50927
= 51075 51390
refl 51069
law 51392
subst 51391 183 15521 15573 51393
subst 51077 51358 51238 51389 51394
subst 51077 51238 51087 51357 51395
subst 51077 51087 51078 51236 51396
subst 51077 51078 2028 51084 51397
subst 51076 51069 2028 51398 51393
* 3044 1
= 51400 50953
= 1 51072
= 51072 1
* 802 2028
* 4095 3044
* 1 3044
= 51405 51406
spec 39041 313 39042
refl 51404
law 51409
subst 51407 802 2028 51408 51410
= 1 51405
* 4095 1
* 549 601
= 51413 51414
spec 44739 313 44740
spec 51415 2028 51416
subst 51412 51404 51070 51417 51410
subst 51403 51404 50896 51411 51418
refl 51070
law 51420
subst 51402 51070 50896 51419 51421
refl 50897
law 51423
subst 51401 50896 51070 51422 51424
subst 51074 2028 51069 51399 51425
* 50927 1
* 1954 51427
* 51075 800
= 51428 51429
* 2746 59
* 598 1858
= 51431 51432
all 51433
* 18703 59
* 2089 70
= 51435 51436
all 51437
all 51438
spec 384 183 4713
spec 51439 542 51440
spec 51434 44101 51441
spec 51430 50936 51442
subst 51068 51071 50897 51426 51443
refl 50957
law 51445
subst 51067 50957 50897 51444 51446
refl 50951
law 51448
subst 51066 50897 50957 51447 51449
subst 50956 50959 50942 51064 51450
+ 50948 1
= 50949 51452
refl 50947
law 51454
subst 51453 50895 50898 4713 51455
subst 50950 50951 50942 51451 51456
+ 50929 1
* 3045 51458
+ 50948 51042
= 51459 51460
* 21633 8
+ 50918 51048
= 51462 51463
all 51464
spec 74 2029 4713
spec 51465 50937 51466
spec 51461 1 51467
subst 50945 50947 50942 51457 51468
mp 50943 50944 51469
intro 51470
mp 50935 50939 51471
intro 51472
mp 50926 4713 51473
intro 51474
gen 51475
mp 50901 50917 51476
intro 51477
dne 51478
mp 50894 4713 51479
intro 51480
gen 51481
mp 50860 50885 51482
intro 51483
dne 51484
mp 50857 4713 51485
intro 51486
gen 51487
mp 408 4713 51488
intro 51489
dne 51490
intro 51491
intro 51492
intro 51493
intro 51494
gen 51495
gen 51496
gen 51497
gen 51498
mp 431 50847 51499
intro 51500
* 1180 69
= 51502 1
* 127 83
* 127 69
* 142 51505
= 51506 1
* 127 49394
* 161 163
= 1 51509
spec 43162 70 43168
refl 380
law 51512
subst 51510 380 51508 51511 51513
= 51506 1086
= 51505 1
* 17 163
= 1 51517
= 51517 1
= 51517 70
refl 49394
law 51521
subst 51520 70 16772 16820 51522
subst 51519 50790 50658 50811 51523
subst 51518 49394 50658 51524 51522
* 17 64
= 51116 1
* 1 69
= 51125 59
refl 51528
law 51530
subst 51529 69 16918 16930 51531
* 16772 5
spec 16844 5 16845
* 70 5
= 51133 16772
refl 51535
law 51537
subst 51536 70 16772 16820 51538
= 1 51133
spec 16856 5 16862
subst 51540 51535 51526 51541 51538
subst 51527 51535 51533 51539 51542
subst 51527 51533 51528 51534 51543
subst 51527 51528 50658 51532 51544
= 51505 268
refl 83
law 51547
subst 51546 59 64 40657 51548
subst 51516 51526 50658 51545 51549
subst 51516 50658 49394 51525 51550
refl 51504
law 51552
subst 51515 83 49394 51551 51553
subst 51507 51508 380 51514 51554
spec 49769 59 49770
subst 51503 51504 380 51555 51556
gen 51557
gen 51558
gen 51559
gen 51560
mp 385 51501 51561
intro 51562
* 17 50319
s 51564
= 44090 51565
imp 51566 89
all 51567
imp 51568 89
s 59
* 6 51570
= 51571 371
spec 51567 51570 4713
s 64
* 208 51574
* 1 1
* 1 51576
s 51577
= 51575 51578
* 6 5
s 51580
* 3576 51581
= 51582 1
+ 51576 51577
+ 51576 51584
+ 51576 51585
+ 1 51586
+ 1 51587
+ 1 51588
+ 51 51589
+ 51 51590
* 208 208
* 208 51592
s 51593
* 6 6
* 6 51595
s 51596
= 1 51597
= 51597 1
+ 51590 51
+ 369 370
+ 369 51601
+ 369 51602
+ 5 51603
+ 5 51604
+ 5 51605
+ 51 51606
+ 51607 51
= 51608 1
+ 51589 51
+ 51 51610
+ 51606 51
+ 51 51612
= 51613 246
= 51612 1
+ 51 51588
+ 1 51616
spec 14250 51588 14252
+ 51588 51
+ 1 51619
+ 51605 51
+ 5 51621
= 51622 8
= 51621 1
+ 51 51587
+ 1 51625
spec 14250 51587 14252
+ 51587 51
+ 1 51628
+ 51604 51
+ 5 51630
= 51631 8
= 51630 1
+ 51 51586
+ 1 51634
spec 14250 51586 14252
+ 51586 51
+ 1 51637
+ 51603 51
+ 5 51639
= 51640 8
= 51639 1
+ 51 51585
+ 51576 51643
+ 369 246
+ 369 1
+ 51 51646
= 51645 51647
+ 50319 8
+ 50319 1
+ 5 51650
= 51649 51651
all 51652
spec 34 51576 4713
spec 51653 51 51654
spec 51648 51585 51655
+ 51585 51
+ 51576 51657
+ 51602 51
+ 369 51659
= 51660 51646
= 51659 1
+ 51 51584
+ 51576 51663
spec 51648 51584 51655
+ 51584 51
+ 51576 51666
+ 51601 51
+ 369 51668
= 51669 51646
= 51668 1
+ 51 51577
+ 51576 51672
spec 51648 51577 51655
+ 51577 51
+ 51576 51675
+ 370 51
+ 369 51677
= 51678 51646
+ 370 1
+ 1 370
= 51680 51681
spec 15 51577 4713
spec 51682 51 51683
refl 51676
law 51685
subst 51679 51675 51672 51684 51686
+ 51601 1
+ 369 51680
= 51688 51689
+ 50319 5
+ 51691 1
= 51692 51649
all 51693
spec 23 51576 4713
spec 51694 51577 51695
spec 51690 51 51696
subst 51671 51676 51673 51687 51697
subst 51671 51673 51663 51674 51698
refl 51667
law 51700
subst 51670 51666 51663 51699 51701
+ 51602 1
+ 369 51688
= 51703 51704
spec 51694 51584 51695
spec 51705 51 51706
subst 51662 51667 51664 51702 51707
subst 51662 51664 51643 51665 51708
refl 51658
law 51710
subst 51661 51657 51643 51709 51711
+ 51603 1
+ 369 51703
= 51713 51714
spec 51694 51585 51695
spec 51715 51 51716
subst 51642 51658 51644 51712 51717
subst 51642 51644 51634 51656 51718
refl 51638
law 51720
subst 51641 51637 51634 51719 51721
+ 51604 1
+ 5 51713
= 51723 51724
spec 22 51586 5287
spec 51725 51 51726
subst 51633 51638 51635 51722 51727
subst 51633 51635 51625 51636 51728
refl 51629
law 51730
subst 51632 51628 51625 51729 51731
+ 51605 1
+ 5 51723
= 51733 51734
spec 22 51587 5287
spec 51735 51 51736
subst 51624 51629 51626 51732 51737
subst 51624 51626 51616 51627 51738
refl 51620
law 51740
subst 51623 51619 51616 51739 51741
+ 51606 1
+ 5 51733
= 51743 51744
spec 22 51588 5287
spec 51745 51 51746
subst 51615 51620 51617 51742 51747
subst 51615 51617 51590 51618 51748
refl 51611
law 51750
subst 51614 51610 51590 51749 51751
+ 51607 1
+ 51 51743
= 51753 51754
spec 12642 51589 12643
spec 51755 51 51756
subst 51609 51611 51591 51752 51757
s 51590
= 1 51608
+ 51590 0
s 51761
+ 51607 0
s 51763
= 51764 208
add0 51590
law 51766
refl 51762
law 51768
subst 51765 51761 51590 51767 51769
addS 51590 0
law 51771
subst 51609 51762 51759 51770 51772
refl 51600
law 51774
subst 51760 51600 51759 51773 51775
= 51597 208
= 51596 1
+ 1 51576
+ 1 51779
+ 51 51780
* 246 51781
+ 5 369
+ 5 51783
+ 51 51784
* 9306 51785
= 51786 1
+ 1 51585
+ 51781 51788
+ 5 51602
+ 51785 51790
= 51791 1
+ 51780 51788
+ 51 51793
+ 51784 51790
+ 51 51795
= 51796 246
= 51795 1
+ 51779 51788
+ 1 51799
+ 51783 51790
+ 5 51801
= 51802 8
= 51801 1
+ 51576 51788
+ 1 51805
+ 369 51790
+ 5 51807
= 51808 8
+ 369 8
+ 5 51646
= 51810 51811
spec 51653 1 51654
spec 51812 51585 51813
refl 51806
law 51815
subst 51809 51805 51587 51814 51816
+ 51783 1
= 51818 51811
spec 22 51576 5287
spec 51819 51788 51820
subst 51804 51806 51588 51817 51821
refl 51800
law 51823
subst 51803 51799 51588 51822 51824
+ 51784 1
+ 5 51818
= 51826 51827
spec 22 51779 5287
spec 51828 51788 51829
subst 51798 51800 51589 51825 51830
refl 51794
law 51832
subst 51797 51793 51589 51831 51833
+ 51785 1
+ 51 51826
= 51835 51836
spec 12642 51780 12643
spec 51837 51788 51838
subst 51792 51794 51590 51834 51839
* 51 51781
* 1 51781
+ 51841 51842
* 51 51785
* 5 51785
+ 51844 51845
= 51846 1
+ 51781 51842
+ 51785 51845
= 51849 51835
= 51845 1
* 1 51780
+ 52 51852
* 5 51784
+ 39802 51854
= 51855 1
+ 1 51852
+ 5 51854
= 51858 8
= 51854 1
* 1 51779
+ 51576 51861
* 5 51783
+ 369 51863
= 51864 51646
* 5 8
+ 369 59
= 51866 51867
spec 73 1 48607
spec 51868 51576 51869
refl 51862
law 51871
subst 51865 51861 51584 51870 51872
spec 51868 51779 51869
subst 51860 51862 51585 51873 51874
refl 51857
law 51876
subst 51859 51852 51585 51875 51877
+ 1 51854
= 51855 51879
refl 51853
law 51881
subst 51880 52 1 39808 51882
subst 51856 51857 51788 51878 51883
spec 48621 51780 48622
subst 51851 51853 51788 51884 51885
refl 51848
law 51887
subst 51850 51842 51788 51886 51888
+ 1 51845
= 51846 51890
= 51844 1
* 51 51780
+ 14875 51893
* 51 51784
+ 14875 51895
= 51896 1
+ 51 51893
+ 51 51895
= 51899 246
= 51895 1
* 51 51779
+ 55 51902
* 51 51783
+ 2009 51904
= 51905 1
+ 1 51902
+ 5 51904
= 51908 8
= 51904 1
* 51 51576
+ 55 51911
* 51 369
+ 2009 51913
= 51914 1
+ 1 51911
+ 5 51913
= 51917 8
spec 56 51576 4713
refl 51916
law 51920
subst 51918 51911 51576 51919 51921
+ 1 51913
= 51914 51923
refl 51912
law 51925
subst 51924 55 1 49032 51926
subst 51915 51916 51779 51922 51927
spec 14901 1 14902
spec 14900 51576 51929
subst 51910 51912 51779 51928 51930
refl 51907
law 51932
subst 51909 51902 51779 51931 51933
+ 1 51904
= 51905 51935
refl 51903
law 51937
subst 51936 55 1 49032 51938
subst 51906 51907 51780 51934 51939
spec 14900 51779 51929
subst 51901 51903 51780 51940 51941
refl 51898
law 51943
subst 51900 51893 51780 51942 51944
+ 1 51895
= 51896 51946
refl 51894
law 51948
subst 51947 14875 51 14890 51949
subst 51897 51898 51781 51945 51950
spec 14897 51780 14903
subst 51892 51894 51781 51951 51952
refl 51843
law 51954
subst 51891 51841 51781 51953 51955
subst 51847 51848 51789 51889 51956
spec 9310 1 9311
spec 9309 51781 51958
subst 51787 51843 51789 51957 51959
subst 51787 51789 51590 51840 51960
* 246 51592
* 9306 51595
= 51963 9307
= 51595 1
* 246 246
* 9306 9306
= 51967 1
+ 246 51779
spec 12641 51779 50872
* 1 246
+ 14895 51971
* 51 9306
* 5 9306
+ 51973 51974
= 51975 1
+ 246 51971
+ 9306 51974
= 51978 12639
= 51974 1
+ 52 51576
+ 39802 369
+ 1 369
= 51982 51983
refl 51981
law 51985
subst 51984 52 1 39808 51986
spec 48621 1 48622
subst 51980 51981 51779 51987 51988
refl 51977
law 51990
subst 51979 51971 51779 51989 51991
+ 1 51974
= 51975 51993
= 51973 1
+ 14875 2009
= 51996 1
+ 51 55
+ 51 2009
= 51999 246
refl 51998
law 52001
subst 52000 55 1 49032 52002
+ 1 2009
= 51996 52004
refl 14896
law 52006
subst 52005 14875 51 14890 52007
subst 51997 51998 246 52003 52008
spec 14897 1 14903
subst 51995 14896 246 52009 52010
refl 51972
law 52012
subst 51994 14895 246 52011 52013
subst 51976 51977 51969 51992 52014
spec 9309 246 51958
subst 51968 51972 51969 52015 52016
subst 51968 51969 51781 51970 52017
* 246 208
* 9306 6
= 52020 9307
refl 52019
law 52022
subst 52021 208 246 12786 52023
* 1 6
= 51595 52025
refl 51592
law 52027
subst 52026 208 246 12786 52028
subst 51965 52019 51966 52024 52029
subst 51965 51966 51781 52018 52030
refl 51962
law 52032
subst 51964 51592 51781 52031 52033
* 1 51595
= 51596 52035
refl 51593
law 52037
subst 52036 208 246 12786 52038
subst 51778 51962 51782 52034 52039
subst 51778 51782 51590 51961 52040
refl 51594
law 52042
subst 51777 51593 51590 52041 52043
subst 51599 51759 51600 51776 52044
subst 51599 51600 51591 51758 52045
subst 51598 51594 51591 52046 52043
+ 51 246
+ 51 51779
* 52048 52049
+ 51 9306
+ 51 51783
* 52051 52052
= 52053 1
+ 1 51788
+ 51 52055
+ 52049 52056
+ 5 51790
+ 51 52058
+ 52052 52059
= 52060 1
+ 51779 52056
+ 51 52062
+ 51783 52059
+ 51 52064
= 52065 246
= 52064 1
+ 51576 52056
+ 1 52068
+ 369 52059
+ 5 52070
= 52071 8
= 52070 1
+ 51576 52055
+ 51 52074
+ 369 52058
+ 51 52076
= 52077 246
= 52076 1
spec 51812 51788 51813
subst 52079 51806 51588 51817 52080
refl 52075
law 52082
subst 52078 52074 51588 52081 52083
spec 51648 52055 51655
subst 52073 52075 51616 52084 52085
refl 52069
law 52087
subst 52072 52068 51616 52086 52088
spec 51819 52056 51820
subst 52067 52069 51617 52089 52090
subst 52067 51617 51590 51618 52091
refl 52063
law 52093
subst 52066 52062 51590 52092 52094
+ 52052 1
+ 51 51818
= 52096 52097
spec 12642 51779 12643
spec 52098 52056 52099
subst 52061 52063 51591 52095 52100
* 51 52049
* 246 52049
+ 52102 52103
* 51 52052
* 9306 52052
+ 52105 52106
= 52107 1
+ 52049 52103
+ 52052 52106
= 52110 52096
= 52106 1
+ 1 51584
+ 52049 52113
+ 5 51601
+ 52052 52115
= 52116 1
+ 51779 52113
+ 51 52118
+ 51783 52115
+ 51 52120
= 52121 246
= 52120 1
+ 51576 52113
+ 1 52124
+ 369 52115
+ 5 52126
= 52127 8
spec 51812 51584 51813
refl 52125
law 52130
subst 52128 52124 51788 52129 52131
spec 51819 52113 51820
subst 52123 52125 52055 52132 52133
refl 52119
law 52135
subst 52122 52118 52055 52134 52136
spec 52098 52113 52099
subst 52117 52119 52056 52137 52138
* 1 52049
+ 52102 52140
* 5 52052
+ 52105 52142
= 52143 1
+ 52049 52140
+ 52052 52142
= 52146 52096
= 52142 1
+ 52 51861
+ 39802 51863
= 52150 1
+ 1 51861
+ 5 51863
= 52153 8
refl 52152
law 52155
subst 52154 51861 51584 51870 52156
+ 1 51863
= 52150 52158
refl 52149
law 52160
subst 52159 52 1 39808 52161
subst 52151 52152 52113 52157 52162
spec 48621 51779 48622
subst 52148 52149 52113 52163 52164
refl 52145
law 52166
subst 52147 52140 52113 52165 52167
+ 1 52142
= 52143 52169
= 52105 1
+ 14875 51902
+ 14875 51904
= 52173 1
+ 51 51902
+ 51 51904
= 52176 246
refl 52175
law 52178
subst 52177 51902 51779 51931 52179
= 52173 51935
refl 52172
law 52182
subst 52181 14875 51 14890 52183
subst 52174 52175 52049 52180 52184
spec 14897 51779 14903
subst 52171 52172 52049 52185 52186
refl 52141
law 52188
subst 52170 52102 52049 52187 52189
subst 52144 52145 52114 52168 52190
spec 9309 52049 51958
subst 52112 52141 52114 52191 52192
subst 52112 52114 52056 52139 52193
refl 52109
law 52195
subst 52111 52103 52056 52194 52196
+ 1 52106
= 52107 52198
refl 52104
law 52200
subst 52199 52102 52049 52187 52201
subst 52108 52109 52057 52197 52202
* 52051 1
+ 55 9307
= 52204 52205
spec 9310 246 9311
spec 52206 52049 52207
subst 52054 52104 52057 52203 52208
subst 52054 52057 51591 52101 52209
* 208 1
s 52211
* 52048 52212
* 52051 51581
= 52214 52204
= 51581 1
+ 51779 51
+ 51783 51
= 52218 1
+ 51 51576
+ 1 52220
spec 14250 51576 14252
+ 51576 51
+ 1 52223
+ 369 51
+ 5 52225
= 52226 8
= 51646 51983
spec 15 51576 4713
spec 52228 51 52229
refl 52224
law 52231
subst 52227 52223 52220 52230 52232
spec 51819 51 51820
subst 52219 52224 52221 52233 52234
subst 52219 52221 52049 52222 52235
s 51779
= 1 52218
+ 51779 0
s 52239
+ 51783 0
s 52241
= 52242 208
add0 51779
law 52244
refl 52240
law 52246
subst 52243 52239 51779 52245 52247
addS 51779 0
law 52249
subst 52219 52240 52237 52248 52250
refl 52217
law 52252
subst 52238 52217 52237 52251 52253
= 51581 208
= 51580 1
* 246 1
* 9306 5
= 52258 1
+ 55 51576
+ 2009 369
= 52261 51983
refl 52260
law 52263
subst 52262 55 1 49032 52264
spec 9309 1 51958
subst 52259 52260 51779 52265 52266
= 51580 64
refl 52211
law 52269
subst 52268 208 246 12786 52270
subst 52256 52257 51779 52267 52271
refl 52212
law 52273
subst 52255 52211 51779 52272 52274
subst 52216 52237 52217 52254 52275
subst 52216 52217 52049 52236 52276
refl 52213
law 52278
subst 52215 52212 52049 52277 52279
* 1 51581
= 51582 52281
s 208
= 3576 1
+ 246 51
+ 9306 51
= 52286 1
+ 51 12768
+ 51 12771
= 52289 246
refl 52288
law 52291
subst 52290 12768 246 12770 52292
spec 12641 51 50872
subst 52287 52288 52048 52293 52294
s 246
= 1 52286
+ 246 0
s 52298
+ 9306 0
s 52300
= 52301 208
add0 246
law 52303
refl 52299
law 52305
subst 52302 52298 246 52304 52306
addS 246 0
law 52308
subst 52287 52299 52296 52307 52309
refl 52285
law 52311
subst 52297 52285 52296 52310 52312
= 3576 208
refl 52283
law 52315
subst 52314 208 246 12786 52316
subst 52284 52296 52285 52313 52317
subst 52284 52285 52048 52295 52318
* 52283 52212
refl 52320
law 52321
subst 52282 52283 52048 52319 52322
subst 51583 52213 52050 52280 52323
subst 51583 52050 51591 52210 52324
subst 51583 51591 51594 52047 52325
subst 51579 208 5 12516 52326
mp 51572 51573 52327
intro 52328
mp 51569 4713 52329
intro 52330
gen 52331
mp 211 46033 52332
intro 52333
dne 52334
intro 52335
gen 52336
mp 377 51563 52337
intro 52338
spec 213 1 4713
mp 207 52340 44343
intro 52341
gen 52342
mp 368 52339 52343
intro 52344
imp 346 89
all 52346
= 47297 17
imp 52348 89
all 52349
imp 52350 89
imp 52351 89
imp 646 52352
imp 52353 89
imp 52354 89
all 52355
imp 52356 89
* 208 5
spec 330 52358 4713
spec 52357 17 52359
imp 36110 89
spec 36109 1 4713
imp 47304 654
* 411 1
+ 52364 5
= 52365 542
imp 52366 89
all 52367
imp 52368 89
imp 52369 89
imp 2956 52370
imp 52371 89
imp 52372 2965
all 52373
= 339 549
imp 52375 89
all 52376
imp 52377 89
imp 52378 89
imp 337 52379
imp 52380 89
imp 52381 7561
all 52382
all 52383
spec 359 127 4713
spec 52384 17 52385
spec 52374 5 52386
spec 52363 1 52387
mp 346 52388 4713
mp 355 52362 52389
intro 52390
mp 52361 4713 52391
intro 52392
gen 52393
mp 52347 52360 52394
intro 52395
dne 52396
gen 52397
gen 52398
gen 52399
mp 366 52345 52400
intro 52401
mp 345 4713 47423
intro 52403
dne 52404
mp 337 4713 52405
mp 343 4713 4713
intro 52407
intro 52408
mp 345 4713 52409
intro 52410
dne 52411
spec 494 1 4713
= 1 47436
subst 52414 339 142 4713 47444
subst 16287 339 348 47445 52415
mp 349 52413 52416
intro 52417
mp 496 4713 52418
intro 52419
gen 52420
mp 342 52412 52421
intro 52422
dne 52423
mp 352 52406 52424
intro 52425
intro 52426
gen 52427
gen 52428
gen 52429
gen 52430
mp 360 52402 52431
intro 52432
= 319 183
imp 52434 89
all 52435
imp 52436 89
imp 52437 89
imp 317 52438
imp 52439 89
imp 52440 89
all 52441
imp 52442 89
imp 329 52443
all 52444
= 46040 0
imp 52446 89
all 52447
imp 52448 89
imp 52449 89
imp 33904 52450
imp 52451 89
imp 52452 89
all 52453
imp 52454 89
ind 329
+ 58 0
= 52457 0
imp 52458 89
all 52459
imp 52460 89
imp 52461 89
imp 250 52462
imp 52463 89
spec 52453 0 4713
mp 250 4713 50862
* 208 0
+ 52467 0
= 52468 0
spec 52459 0 4713
* 6 0
+ 52471 0
= 52472 1
mul0 208
law 52474
add0 52467
law 52476
subst 52473 52467 0 52475 52477
mp 52469 52470 52478
intro 52479
mp 52461 52466 52480
intro 52481
mp 52464 52465 52482
intro 52483
mp 52455 52456 52484
+ 601 5
= 52486 313
imp 52487 89
all 52488
imp 52489 89
imp 52490 89
imp 34267 52491
imp 52492 89
imp 52493 89
all 52494
imp 52495 89
mp 323 4713 4713
intro 52497
intro 52498
mp 325 4713 52499
intro 52500
dne 52501
+ 47474 5
= 52503 591
imp 52504 89
all 52505
imp 52506 89
imp 52507 89
imp 2300 52508
imp 52509 89
imp 52510 89
all 52511
imp 52512 89
= 6 313
imp 52514 89
= 19887 591
imp 52516 89
all 52517
imp 52518 89
+ 601 183
= 52520 313
imp 52521 89
all 52522
imp 52523 89
imp 52524 89
imp 52519 52525
imp 52526 89
spec 52511 6 4713
imp 18602 89
imp 52529 33666
imp 2674 52530
spec 225 6 4713
spec 52531 313 52532
mp 46874 52533 4713
mp 52515 52534 4713
mp 52519 4713 52535
+ 318 6
= 52537 183
spec 52522 1 4713
+ 598 183
= 52540 1
s 319
s 47466
= 52543 208
refl 52542
law 52545
subst 52544 319 17 4713 52546
addS 318 5
law 52548
subst 52541 52542 183 52547 52549
mp 52538 52539 52550
intro 52551
mp 52524 52536 52552
intro 52553
mp 52527 52528 52554
intro 52555
mp 52513 4713 52556
intro 52557
+ 601 0
= 52559 313
imp 52560 89
all 52561
imp 52562 89
imp 52563 89
imp 44044 52564
imp 52565 89
spec 52511 0 4713
spec 250 127 4713
mp 44044 4713 52568
* 313 208
+ 52570 0
= 52571 183
spec 52561 208 4713
+ 47864 0
= 52574 1
+ 318 313
= 47709 1
+ 64 1
+ 64 183
= 52578 52579
subst 2410 6 313 4713 18613
subst 14842 313 6 52581 14869
+ 58 6
refl 52583
law 52584
subst 52580 6 313 52582 52585
subst 52577 52537 183 52550 52586
mulS 313 1
law 52588
add0 52570
law 52590
subst 52575 52570 52576 52589 52591
subst 52575 52576 183 52587 52592
mp 52572 52573 52593
intro 52594
mp 52563 52569 52595
intro 52596
mp 52566 52567 52597
intro 52598
mp 52513 4713 52599
intro 52600
mp 52515 52558 52601
intro 52602
dne 52603
mp 52513 4713 52604
intro 52605
gen 52606
mp 322 52502 52607
intro 52608
dne 52609
intro 52610
mp 325 4713 47600
intro 52612
dne 52613
mp 317 52611 52614
mp 52496 4713 52615
intro 52616
gen 52617
mp 328 4713 52618
intro 52619
dne 52620
intro 52621
gen 52622
mp 52445 52485 52623
gen 52624
mp 331 52433 52625
intro 52626
= 8 313
imp 52628 89
all 52629
imp 52630 89
imp 52631 298
imp 259 52632
all 52633
imp 52634 302
imp 52635 89
imp 52636 89
imp 259 52637
imp 52638 89
imp 52639 89
all 52640
imp 52641 89
imp 310 52642
all 52643
imp 986 298
imp 259 52645
all 52646
imp 52647 215
imp 52648 89
imp 52649 89
imp 259 52650
imp 52651 89
imp 52652 89
all 52653
imp 52654 89
ind 310
= 59 183
imp 52657 89
all 52658
imp 52659 89
imp 986 52660
imp 259 52661
all 52662
imp 117 89
imp 52663 52664
imp 52665 89
imp 52666 89
imp 250 52667
imp 52668 89
spec 52653 208 4713
spec 34003 1 34004
spec 34002 0 52671
mp 259 52672 4713
mp 986 52673 4713
mp 39594 39595 52674
intro 52675
dne 52676
intro 52677
intro 52678
gen 52679
mp 52663 4713 52680
mp 117 52681 33941
intro 52682
mp 52666 52466 52683
intro 52684
mp 52669 52670 52685
intro 52686
mp 52655 52656 52687
= 8 591
imp 52689 89
all 52690
imp 52691 89
imp 52692 298
imp 259 52693
all 52694
imp 665 89
imp 52695 52696
imp 52697 89
imp 52698 89
imp 259 52699
imp 52700 89
imp 52701 89
all 52702
imp 52703 89
* 5 183
= 246 52705
imp 52706 89
all 52707
imp 52708 89
* 17 313
= 59 52710
imp 52711 89
all 52712
imp 52713 89
imp 52631 52714
imp 259 52715
all 52716
= 128 52705
imp 52718 89
all 52719
imp 52720 89
imp 52721 89
imp 52717 52722
imp 52723 89
imp 52724 89
imp 52709 52725
imp 52726 89
spec 52702 52025 4713
spec 266 1 4713
spec 265 6 52729
mp 259 52730 4713
mp 33994 52731 42449
mp 52709 4713 52732
imp 2410 89
spec 42665 183 42667
imp 393 446
imp 259 52736
spec 52737 1 4713
mp 259 52738 4713
spec 281 17 27660
spec 224 183 36656
mp 52631 52741 4713
mp 52734 52742 4713
mp 317 52740 52743
mp 294 52739 52744
mp 298 52735 52745
mp 52714 4713 52746
intro 52747
= 64 52705
spec 52712 5 4713
= 16772 52710
subst 967 1 183 4713 10100
= 318 15958
spec 66 183 4713
spec 52753 5 52754
subst 52751 183 1 52752 52755
mp 52749 52750 52756
intro 52757
mp 52714 4713 52758
intro 52759
mp 52734 52748 52760
intro 52761
dne 52762
intro 52763
intro 52764
gen 52765
mp 52717 4713 52766
= 8 52705
imp 52768 89
all 52769
imp 52770 89
spec 33758 1 33759
spec 41320 52025 52772
mp 136 52773 4713
spec 289 1 4713
spec 288 6 52775
mp 33994 52776 42449
mp 52771 52774 52777
mp 52721 52767 52778
intro 52779
mp 52724 52733 52780
intro 52781
mp 52727 52728 52782
intro 52783
intro 52784
mp 136 4713 4713
intro 52786
intro 52787
mp 303 4713 52788
intro 52789
dne 52790
mp 136 52785 52791
intro 52792
mp 301 4713 4713
intro 52794
intro 52795
mp 303 4713 52796
intro 52797
dne 52798
mp 301 52793 52799
intro 52800
mp 304 4713 4713
intro 52802
intro 52803
mp 306 4713 52804
intro 52805
dne 52806
mp 304 52801 52807
intro 52808
mp 306 4713 46840
intro 52810
dne 52811
mp 259 52809 52812
intro 52813
mp 307 52814 4713
mp 52704 4713 52815
intro 52816
gen 52817
mp 309 4713 52818
intro 52819
dne 52820
intro 52821
gen 52822
mp 52644 52688 52823
gen 52824
mp 312 52627 52825
intro 52826
+ 42680 1
= 52828 69
imp 52829 89
all 52830
imp 52831 89
= 25 42680
imp 52833 89
all 52834
imp 52835 89
= 128 49294
imp 52837 89
all 52838
imp 52839 89
+ 49294 1
= 52841 5
imp 52842 89
all 52843
imp 52844 89
imp 52845 136
imp 52840 52846
spec 41321 39802 41322
spec 52847 59 52848
= 5 39802
spec 47953 39802 47954
= 1 42680
refl 39802
law 52853
subst 52852 39802 5 48579 52854
mp 52850 52851 52855
mp 52836 52849 52856
= 52841 163
imp 52858 89
all 52859
imp 52860 89
imp 259 52861
imp 41372 52862
= 162 1084
imp 52864 89
all 52865
imp 52866 89
imp 123 52867
imp 41376 52868
all 52869
= 43815 163
imp 52871 89
all 52872
imp 52873 89
imp 123 52874
imp 2409 52875
all 52876
all 52877
spec 172 5 4713
spec 52878 5 52879
spec 52870 51 52880
spec 52863 1 52881
mp 43364 52882 43382
mp 259 52883 4713
mp 52832 52857 52884
intro 52885
gen 52886
gen 52887
mp 290 52827 52888
intro 52889
+ 15528 1
= 52891 12771
imp 52892 89
all 52893
imp 52894 89
= 12616 18
imp 52896 89
all 52897
imp 52898 89
imp 52899 2735
all 52900
spec 181 5 4713
spec 52901 1 52902
spec 179 51 52903
= 184 12771
imp 52905 89
all 52906
imp 52907 89
= 52891 183
imp 52909 89
all 52910
imp 52911 89
+ 14844 1
= 52913 313
imp 52914 89
all 52915
imp 52916 89
= 52913 5
imp 52918 89
all 52919
imp 52920 89
imp 2674 52921
imp 52917 52922
+ 14849 1
= 52924 17
imp 52925 89
all 52926
imp 52927 89
= 52924 5
imp 52929 89
all 52930
imp 52931 89
imp 123 52932
imp 52928 52933
all 52934
spec 140 12771 4713
spec 52935 6 52936
spec 52923 12768 52937
= 12771 6
imp 41820 52921
spec 125 12771 4713
spec 52940 6 52941
subst 2410 6 9306 41831 18613
subst 41820 9306 6 52943 41818
mp 52939 52942 52944
mp 52912 52938 52945
= 7 12771
imp 52947 89
all 52948
imp 52949 89
imp 201 2674
imp 33624 52951
spec 18956 208 18957
spec 52952 12768 52953
mp 188 52954 4713
= 208 12768
imp 2719 201
spec 125 208 4713
spec 52957 12768 52958
subst 12772 12768 246 12770 12784
subst 2719 246 12768 52960 12786
mp 52956 52959 52961
mp 52950 52955 52962
mp 52908 52946 52963
mp 52895 52904 52964
intro 52965
gen 52966
gen 52967
mp 283 52890 52968
intro 52969
= 1086 378
imp 52971 89
all 52972
imp 52973 89
* 127 64
= 52975 69
spec 52972 64 4713
* 142 16918
= 52978 1
* 268 5
* 1084 17
= 52981 16772
refl 52980
law 52983
subst 52982 268 17 4713 52984
= 1 52981
spec 16859 5 43258
subst 52986 52980 52975 52987 52984
subst 52979 52980 69 52985 52988
mp 52976 52977 52989
intro 52990
mp 52974 4713 52991
intro 52992
gen 52993
mp 271 4713 52994
intro 52995
dne 52996
intro 52997
gen 52998
gen 52999
gen 53000
mp 280 52970 53001
intro 53002
+ 14875 1
= 53004 69
imp 53005 89
all 53006
imp 53007 89
= 246 14875
imp 53009 89
all 53010
imp 53011 89
= 53004 5
imp 53013 89
all 53014
imp 53015 89
imp 53016 259
imp 53012 53017
spec 34003 14875 34004
spec 53018 59 53019
= 51 14875
= 51 1
imp 53022 259
spec 125 51 4713
spec 53023 14875 53024
= 1 14875
refl 14875
law 53027
subst 53026 14875 51 14890 53028
mp 53021 53025 53029
mp 53012 53020 53030
= 53004 163
imp 53032 89
all 53033
imp 53034 89
imp 259 53035
imp 523 53036
= 48132 1084
imp 53038 89
all 53039
imp 53040 89
imp 123 53041
imp 389 53042
all 53043
spec 48147 5 48148
spec 53044 51 53045
spec 53037 1 53046
mp 255 53047 4713
mp 259 53048 4713
mp 53008 53031 53049
intro 53050
intro 53051
gen 53052
gen 53053
mp 267 53003 53054
intro 53055
gen 44365
mp 251 53056 53057
intro 53058
imp 132 89
= 236 235
= 235 43120
imp 53062 2687
imp 50864 53063
= 43120 236
imp 53065 1195
imp 2735 53066
all 53067
spec 241 5 4713
spec 53068 17 53069
spec 53064 1 53070
imp 52696 393
spec 221 17 4713
spec 53072 5 53073
mp 53060 53074 4713
mp 405 53071 53075
refl 235
law 53077
subst 1414 235 236 4713 53078
mp 53061 53076 53079
subst 940 5 17 53080 6639
mp 37 4713 53081
intro 53082
= 43120 235
imp 53084 16239
imp 147 53085
* 142 208
= 53087 236
imp 53088 16304
imp 31543 53089
all 53090
spec 241 17 4713
spec 53091 5 53092
spec 53086 1 53093
mp 132 53094 4713
mp 237 53095 4713
mp 37 4713 53096
intro 53097
mp 53060 53083 53098
intro 53099
dne 53100
intro 53101
gen 53102
gen 53103
gen 53104
mp 245 53059 53105
intro 53106
= 52025 0
= 142 143
= 1 14853
refl 5250
law 53111
subst 53110 5250 127 14857 53112
subst 53109 0 1 41429 53113
subst 9718 128 17 4713 53114
intro 53115
= 52578 0
= 49136 0
imp 53118 206
spec 233 64 4713
spec 53119 1 53120
+ 16918 5
= 53122 1
= 1 52705
mulS 1 5
law 53125
refl 52025
law 53127
subst 53124 52025 52578 53126 53128
subst 53123 52025 0 4713 53129
mp 53117 53121 53130
mp 206 53116 53131
intro 53132
+ 1413 52025
+ 1413 0
= 53134 53135
+ 1 52705
= 53137 5308
= 52705 0
imp 53138 53139
+ 1 52710
= 53141 13
= 52710 5
imp 53142 53143
all 53144
spec 46 52025 4713
spec 53145 0 53146
spec 53140 1413 53147
+ 1421 52705
= 53149 1
* 128 6
* 12615 183
= 53152 1
* 17 6
* 127 183
= 53155 1
+ 1421 0
= 1 53157
add0 1413
law 53159
refl 53135
law 53161
subst 53158 53135 1413 53160 53162
refl 1413
law 53164
subst 1459 1413 53154 4713 53165
subst 53156 1413 53135 53163 53166
* 1 183
= 53152 53168
refl 53151
law 53170
subst 53169 128 17 4713 53171
subst 53153 53154 53135 53167 53172
+ 16774 127
+ 64 53174
+ 1 53175
= 1 53152
* 12750 9306
* 40870 15521
= 53179 1
+ 1 64
+ 53181 53174
+ 51090 1
+ 5 49136
= 53183 53184
spec 22 64 5287
spec 53185 53174 53186
* 1 9306
* 127 9306
+ 53188 53189
* 5 15521
* 142 15521
+ 53191 53192
= 53193 1
+ 53181 53189
+ 51090 53192
= 53196 53183
= 53192 1
+ 127 16774
spec 14846 16774 14847
+ 49294 163
+ 42712 161
= 53202 1
+ 127 163
+ 142 161
= 53205 143
refl 53204
law 53207
subst 53206 163 16774 43156 53208
= 53202 51374
spec 53 127 4713
refl 53201
law 53212
subst 53210 49294 127 53211 53213
subst 53203 53204 53199 53209 53214
* 142 246
+ 42712 1086
= 53216 53217
spec 51160 51 51161
spec 53218 5 53219
subst 53198 53201 53199 53215 53220
subst 53198 53199 53174 53200 53221
refl 53195
law 53223
subst 53197 53189 53174 53222 53224
+ 1 53192
= 53193 53226
= 53191 1
+ 52 64
+ 39802 16918
+ 1 16918
= 53230 53231
refl 53229
law 53233
subst 53232 52 1 39808 53234
spec 48621 5 48622
subst 53228 53229 53181 53235 53236
refl 53190
law 53238
subst 53227 53188 53181 53237 53239
subst 53194 53195 53182 53225 53240
* 40870 1
+ 59 1086
= 53242 53243
spec 79 127 48632
spec 53244 9306 53245
subst 53180 53190 53182 53241 53246
subst 53180 53182 53176 53187 53247
* 12750 6
* 40870 183
= 53250 53242
refl 53249
law 53252
subst 53251 6 9306 41831 53253
subst 53169 128 12750 40885 53171
subst 53153 53249 53178 53254 53255
subst 53153 53178 53176 53248 53256
subst 53177 53151 53176 53257 53171
+ 53174 53181
+ 1321 142
+ 53260 51090
= 53261 1
+ 64 127
+ 1 53263
+ 16774 53264
+ 16918 142
+ 5 53266
+ 1321 53267
= 53268 1
+ 16774 53263
+ 1 53270
+ 1321 53266
+ 5 53272
= 53273 8
+ 1321 49136
+ 16918 50353
= 53275 53276
spec 51266 64 51267
spec 53277 127 53278
refl 53271
law 53280
subst 53274 53270 53175 53279 53281
spec 51266 1 51267
spec 50355 53263 53283
subst 53269 53271 53176 53282 53284
+ 127 53181
+ 16774 53286
+ 142 51090
+ 1321 53288
= 53289 50353
= 53288 1
+ 127 64
+ 1 53292
+ 142 16918
+ 5 53294
= 53295 8
spec 14846 64 14847
refl 53293
law 53298
subst 53296 53292 53263 53297 53299
spec 12761 64 48916
subst 53291 53293 53264 53300 53301
refl 53287
law 53303
subst 53290 53286 53264 53302 53304
+ 53260 1
+ 1321 143
= 53306 53307
+ 1598 5
+ 53309 1
= 53310 51263
all 53311
spec 23 16774 4713
spec 53312 127 53313
spec 53308 53181 53314
subst 53262 53287 53265 53305 53315
subst 53262 53265 53176 53285 53316
+ 53174 52025
+ 53260 52705
= 53319 53306
= 52705 1
= 52705 59
subst 53322 6 9306 41831 53128
subst 53321 53188 53181 53237 53323
refl 53318
law 53325
subst 53320 52025 53181 53324 53326
= 53149 53137
= 1421 1
= 1421 1086
subst 53330 6 9306 41831 53165
subst 53329 53189 53174 53222 53331
refl 53134
law 53333
subst 53328 1413 53174 53332 53334
subst 53150 53318 53259 53327 53335
subst 53150 53259 53176 53317 53336
subst 53150 53176 53151 53258 53337
subst 53150 53151 53135 53173 53338
mp 53136 53148 53339
mp 53108 53133 53340
mp 16239 4713 53341
intro 53342
gen 53343
mp 131 4713 53344
intro 53345
dne 53346
intro 53347
intro 53348
gen 53349
gen 53350
gen 53351
mp 242 53107 53352
intro 53353
= 42126 0
= 208 0
imp 53355 53356
imp 232 53357
all 53358
= 5308 0
imp 53360 44323
ind 232
mp 53361 53362 44338
= 9 0
nz 8
law 53365
= 2043 1
= 1 42142
addS 5 1
law 53369
subst 53368 42126 9 53370 42169
subst 53367 42126 0 4713 53371
mp 53364 53366 53372
intro 53373
dne 53374
intro 53375
intro 53376
gen 53377
mp 53359 53363 53378
gen 53379
mp 234 53354 53380
intro 53381
spec 18956 1 18957
spec 34031 5 53383
mp 123 34063 4713
mp 202 53385 4713
mp 201 53384 53386
mp 219 53387 4713
mp 20866 20867 53388
intro 53389
dne 53390
intro 53391
intro 53392
gen 53393
gen 53394
mp 230 53382 53395
intro 53396
mp 207 52340 4713
spec 2690 1 4713
= 41694 1
= 1 148
subst 53401 150 17 4713 23528
subst 920 17 150 53402 9978
= 41694 143
+ 51 12750
+ 127 208
+ 142 6
= 1 53407
= 53407 1
+ 142 9306
= 53410 1
+ 51 12615
= 53412 246
refl 12758
law 53414
subst 53413 128 12750 40885 53415
spec 41798 1 41804
subst 53411 12758 53405 53416 53417
= 53407 143
refl 53406
law 53420
subst 53419 208 246 12786 53421
subst 53409 12757 53405 53418 53422
subst 53408 53406 53405 53423 53421
+ 14872 5
= 53425 1
spec 41811 1 41812
subst 53426 12758 53405 53416 53427
= 41694 13
refl 695
law 53430
subst 53429 313 14841 14867 53431
subst 53400 15608 53405 53428 53432
subst 53400 53405 53406 53424 53433
subst 53404 208 5 12516 53434
subst 53400 150 17 53403 53435
mp 33721 53399 53436
intro 53437
mp 2692 4713 53438
intro 53439
gen 53440
mp 211 53398 53441
intro 53442
dne 53443
mp 33724 4713 53444
intro 53445
= 127 128
subst 53447 0 1 41429 41435
subst 18692 25 5 4713 53448
mp 37 4713 53449
intro 53450
dne 53451
mp 33724 4713 53452
intro 53453
mp 207 53446 53454
intro 53455
dne 53456
mp 33724 4713 53457
intro 53458
gen 53459
mp 122 4713 53460
intro 53461
dne 53462
intro 53463
intro 53464
gen 53465
gen 53466
mp 226 53397 53467
intro 53468
= 8 183
imp 53470 89
all 53471
imp 53472 89
imp 2491 53473
all 53474
imp 221 53475
all 53476
imp 112 89
imp 53478 986
all 53479
ind 221
mp 112 4713 36993
intro 53482
dne 53483
intro 53484
gen 53485
mp 53480 53481 53486
spec 190 1 4713
spec 189 17 53488
spec 53072 1 4713
spec 33698 1 33699
mp 136 53491 4713
subst 1487 208 5 12516 53492
mp 33724 4713 53493
intro 53494
mp 302 53490 53495
mp 294 53489 53496
subst 52692 208 5 12516 53497
mp 43391 4713 53498
intro 53499
gen 53500
mp 211 53398 53501
intro 53502
dne 53503
mp 53473 4713 53504
intro 53505
spec 112 6 4713
subst 52631 0 1 41429 53507
mp 53473 4713 53508
intro 53509
mp 207 53506 53510
intro 53511
dne 53512
intro 53513
gen 53514
intro 53515
gen 53516
mp 53477 53487 53517
mp 222 53469 53518
intro 53519
imp 53356 89
all 37286
imp 53522 89
imp 53521 53523
imp 213 53524
all 53525
imp 44323 89
= 0 208
imp 53528 89
all 53529
imp 53530 89
imp 53527 53531
ind 213
mp 44323 4713 16408
intro 53534
dne 53535
intro 53536
mp 53532 53533 53537
spec 37286 1 4713
mp 34023 53539 34044
intro 53540
intro 53541
intro 53542
gen 53543
mp 53526 53538 53544
mp 214 53520 53545
intro 53546
mp 201 53384 4713
spec 125 1 4713
spec 124 5 53549
mp 967 53550 34068
mp 219 53548 53551
mp 20866 20867 53552
intro 53553
intro 53554
gen 53555
gen 53556
mp 205 53547 53557
intro 53558
nz 1
law 53560
= 42126 5309
= 825 5308
imp 53563 2717
= 4108 13
= 183 5
imp 53565 53566
all 53567
spec 46 208 4713
spec 53568 0 53569
spec 53564 5 53570
subst 42147 5 5309 41529 4713
subst 42143 7 5309 53572 42172
mp 53562 53571 53573
mp 53356 53561 53574
mp 89 4713 53575
intro 53576
gen 53577
mp 194 4713 53578
intro 53579
dne 53580
intro 53581
gen 53582
mp 197 53559 53583
intro 53584
spec 33622 1 4713
= 39660 208
subst 940 5 25 41156 6639
s 25
= 1 36559
= 36559 1
+ 42 51
+ 1568 51
= 53593 1
+ 1 15528
+ 5 14844
= 53596 8
refl 53595
law 53598
subst 53597 15528 15521 15532 53599
= 41270 12830
spec 22 17 5287
spec 53601 51 53602
subst 53594 53595 39663 53600 53603
subst 53594 39663 12650 39664 53604
s 42
= 1 53593
+ 42 0
s 53608
+ 1568 0
s 53610
= 53611 208
add0 42
law 53613
refl 53609
law 53615
subst 53612 53608 42 53614 53616
addS 42 0
law 53618
subst 53594 53609 53606 53617 53619
refl 53592
law 53621
subst 53607 53592 53606 53620 53622
= 36559 208
refl 53589
law 53625
subst 53624 25 42 12753 53626
subst 53591 53606 53592 53623 53627
subst 53591 53592 12650 53605 53628
subst 53590 53589 12650 53629 53626
subst 39661 12650 53589 53630 39678
subst 53587 25 5 53588 53631
mp 185 53586 53632
intro 53633
mp 33624 4713 53634
intro 53635
gen 53636
mp 122 4713 53637
intro 53638
dne 53639
intro 53640
gen 53641
gen 53642
mp 191 53585 53643
intro 53644
spec 145 1 4713
+ 128 5
= 53647 18
= 12616 128
= 12615 127
imp 53649 53650
= 41387 8
= 4524 5
imp 53652 53653
all 53654
spec 40 128 4713
spec 53655 17 53656
spec 53651 5 53657
+ 12615 17
= 53659 1
+ 1 1568
+ 148 5
= 1 53662
= 53662 1
+ 1520 5
= 53665 1
+ 5 12750
spec 32 127 29823
+ 17 12615
= 53669 25
refl 12830
law 53671
subst 53670 128 12750 40885 53672
+ 17 143
= 41279 53674
spec 15539 127 15540
spec 53675 1 53676
subst 53666 12830 53667 53673 53677
subst 53666 53667 53661 53668 53678
= 53662 13
refl 174
law 53681
subst 53680 150 1568 41792 53682
subst 53664 41270 53661 53679 53683
subst 53663 174 53661 53684 53682
+ 12750 5
+ 40870 17
= 53687 1
+ 1 150
+ 5 148
= 53690 8
refl 53689
law 53692
subst 53691 150 1568 41792 53693
+ 40870 1
= 53695 12760
spec 22 127 5287
spec 53696 5 53697
subst 53688 53689 53661 53694 53698
= 53659 42
refl 53647
law 53701
subst 53700 128 12750 40885 53702
subst 53660 53686 53661 53699 53703
subst 53660 53661 174 53685 53704
subst 53660 174 18 4713 53705
mp 53648 53658 53706
mp 129 53646 53707
intro 53708
mp 147 4713 53709
intro 53710
gen 53711
mp 177 4713 53712
intro 53713
dne 53714
intro 53715
gen 53716
gen 53717
gen 53718
mp 182 53645 53719
intro 53720
= 23714 161
imp 53722 89
all 53723
imp 53724 89
+ 16511 1
= 53726 4034
imp 53727 89
all 53728
imp 53729 89
+ 16774 1086
+ 4034 53731
= 53732 161
spec 53728 53731 4713
+ 1321 64
+ 16511 53735
= 53736 16796
= 1 39891
refl 505
law 53739
subst 53738 505 142 4713 53740
subst 1397 142 505 53741 23324
* 39891 5
+ 1321 53743
+ 16511 53744
* 39891 1
= 53745 53746
= 1 12615
refl 128
law 53749
subst 53748 128 17 4713 53750
subst 920 17 128 53751 9978
= 53745 1
+ 16774 1598
+ 15058 53754
+ 64 53755
* 505 128
* 39891 12615
= 1 53758
= 53758 1
* 41051 12750
+ 17 542
* 53762 40870
= 53763 1
+ 64 16774
+ 15058 1598
+ 53765 53766
+ 16918 1321
+ 16787 16725
+ 53768 53769
= 53770 1
+ 16774 53766
+ 64 53772
+ 1321 53769
+ 16918 53774
= 53775 49136
+ 1321 16870
+ 16787 50353
= 53777 53778
spec 51266 15058 51267
spec 53779 1598 53780
refl 53773
law 53782
subst 53776 53772 53755 53781 53783
+ 53768 1
= 53785 53276
spec 49241 16774 49242
spec 53786 53766 53787
subst 53771 53773 53756 53784 53788
* 5 12750
* 394 12750
+ 53790 53791
* 17 40870
* 542 40870
+ 53793 53794
= 53795 1
+ 53765 53791
+ 53768 53794
= 53798 53785
= 53794 1
+ 1053 4034
+ 1599 16511
= 53802 1
+ 15058 4034
+ 16787 16511
= 53805 16870
spec 16780 127 16781
refl 53804
law 53808
subst 53806 4034 1598 53807 53809
+ 1 16511
= 53802 53811
refl 53801
law 53813
subst 53812 1053 15058 16798 53814
subst 53803 53804 53766 53810 53815
* 542 8
+ 1599 1469
= 53817 53818
spec 45755 1 45756
spec 53819 127 53820
subst 53800 53801 53766 53816 53821
refl 53797
law 53823
subst 53799 53791 53766 53822 53824
+ 1 53794
= 53795 53826
= 53793 1
+ 59 16774
+ 69 1321
= 53830 51112
refl 53829
law 53832
subst 53831 59 64 40657 53833
spec 48570 1 48571
spec 72 127 53835
subst 53828 53829 53765 53834 53836
refl 53792
law 53838
subst 53827 53790 53765 53837 53839
subst 53796 53797 53767 53825 53840
* 53762 1
+ 70 1469
= 53842 53843
* 150 1
+ 268 59
= 53845 53846
all 53847
spec 80 5 4713
spec 53848 394 53849
spec 53844 12750 53850
subst 53764 53792 53767 53841 53851
subst 53764 53767 53756 53789 53852
* 41051 128
* 53762 12615
= 53855 53842
refl 53854
law 53857
subst 53856 128 12750 40885 53858
* 1 12615
= 53758 53860
spec 14325 5 14326
refl 53757
law 53863
subst 53861 505 41051 53862 53864
subst 53760 53854 53761 53859 53865
subst 53760 53761 53756 53853 53866
subst 53759 53757 53756 53867 53864
+ 15058 16774
+ 64 53869
+ 1598 53870
+ 16787 1321
+ 16918 53872
+ 16725 53873
= 53874 1
+ 1598 53869
+ 64 53876
+ 16725 53872
+ 16918 53878
= 53879 49136
= 53878 1
+ 1598 16774
+ 15058 53882
+ 16725 1321
+ 16787 53884
= 53885 16870
+ 1 16725
= 41019 53887
spec 15 1598 4713
spec 53888 16774 53889
refl 53883
law 53891
subst 53886 53882 53754 53890 53892
+ 16725 16870
+ 16787 41019
= 53894 53895
+ 38972 8
+ 5 38983
= 53897 53898
all 53899
spec 34 1598 4713
spec 53900 15058 53901
spec 53896 16774 53902
subst 53881 53883 53755 53893 53903
refl 53877
law 53905
subst 53880 53876 53755 53904 53906
+ 16725 49136
+ 16918 41019
= 53908 53909
spec 53900 64 53901
spec 53910 53869 53911
subst 53875 53877 53756 53907 53912
* 505 1
+ 16774 53914
+ 1598 53915
+ 16725 53744
= 53917 41019
= 53744 1
+ 64 15058
+ 16774 53920
+ 16918 16787
+ 1321 53922
= 53923 1
+ 16774 15058
+ 64 53925
+ 1321 16787
+ 16918 53927
= 53928 49136
spec 51113 15058 51114
refl 53926
law 53931
subst 53929 53925 53869 53930 53932
spec 53277 15058 53278
subst 53924 53926 53870 53933 53934
= 53744 50353
= 53743 1
* 41051 1
* 53762 5
= 53939 1
+ 59 1053
+ 69 1599
= 53942 1
+ 64 1053
+ 16918 1599
= 53945 49136
refl 53944
law 53947
subst 53946 1053 15058 16798 53948
= 53942 35968
refl 53941
law 53951
subst 53950 59 64 40657 53952
subst 53943 53944 53920 53949 53953
spec 53844 1 53850
subst 53940 53941 53920 53954 53955
= 53743 64
refl 53914
law 53958
subst 53957 505 41051 53862 53959
subst 53937 53938 53920 53956 53960
refl 53915
law 53962
subst 53936 53914 53920 53961 53963
subst 53919 53921 53870 53935 53964
refl 53916
law 53966
subst 53918 53915 53870 53965 53967
+ 1 53744
= 53745 53969
+ 4034 53915
refl 53971
law 53972
subst 53970 4034 1598 53807 53973
subst 53753 53916 53871 53968 53974
subst 53753 53871 53756 53913 53975
subst 53753 53756 53757 53868 53976
subst 53747 128 17 53752 53977
subst 53737 505 142 53742 53978
mp 53733 53734 53979
intro 53980
mp 53730 4713 53981
intro 53982
gen 53983
mp 131 4713 53984
intro 53985
dne 53986
mp 53725 4713 53987
intro 53988
gen 53989
mp 146 4713 53990
intro 53991
dne 53992
intro 53993
intro 53994
gen 53995
gen 53996
gen 53997
gen 53998
mp 173 53721 53999
intro 54000
+ 1746 1
= 54002 148
imp 54003 89
all 54004
imp 54005 89
+ 28846 1
= 54007 1746
imp 54008 89
all 54009
imp 54010 89
+ 1746 8
= 54012 148
spec 54009 8 4713
+ 28846 18
= 54015 12750
= 54015 41395
= 54015 1
+ 5 35981
+ 1 54019
+ 505 128
+ 39891 12615
= 1 54022
= 54022 1
+ 41051 12750
+ 53762 40870
= 54026 1
+ 1 35981
+ 5 54028
spec 32 35981 29823
+ 394 12750
+ 5 54031
+ 542 40870
+ 17 54033
= 54034 25
= 54033 1
+ 1 1746
+ 5 28846
= 54038 8
spec 14325 127 14326
refl 54037
law 54041
subst 54039 1746 35981 54040 54042
spec 12859 127 12862
subst 54036 54037 54028 54043 54044
refl 54032
law 54046
subst 54035 54031 54028 54045 54047
+ 53762 1
+ 17 2558
= 54049 54050
spec 15539 394 15540
spec 54051 12750 54052
subst 54027 54032 54029 54048 54053
subst 54027 54029 54020 54030 54054
+ 41051 128
+ 53762 12615
= 54057 54049
refl 54056
law 54059
subst 54058 128 12750 40885 54060
+ 1 12615
= 54022 54062
refl 54021
law 54064
subst 54063 505 41051 53862 54065
subst 54024 54056 54025 54061 54066
subst 54024 54025 54020 54055 54067
subst 54023 54021 54020 54068 54065
+ 35981 13
+ 41598 15506
= 54071 1
+ 1 41051
+ 127 54073
+ 5 53762
+ 142 54075
= 54076 1
+ 127 41051
+ 1 54078
+ 142 53762
+ 5 54080
= 54081 8
+ 142 25
= 54083 53674
spec 41802 5 41803
spec 54084 394 54085
refl 54079
law 54087
subst 54082 54078 54019 54086 54088
spec 12761 41051 48916
subst 54077 54079 54020 54089 54090
+ 394 13
+ 127 54092
+ 542 15506
+ 142 54094
= 54095 143
= 54094 1
+ 1 505
+ 5 39891
= 54099 8
refl 54098
law 54101
subst 54100 505 41051 53862 54102
spec 12859 5 12862
subst 54097 54098 54073 54103 54104
refl 54093
law 54106
subst 54096 54092 54073 54105 54107
+ 41598 1
+ 142 2558
= 54109 54110
spec 41971 394 41972
spec 54111 13 54112
subst 54072 54093 54074 54108 54113
subst 54072 54074 54020 54091 54114
+ 35981 8
+ 41598 18
= 54117 54109
refl 54116
law 54119
subst 54118 8 13 29813 54120
+ 1 18
= 54015 54122
refl 54012
law 54124
subst 54123 1746 35981 54040 54125
subst 54018 54116 54070 54121 54126
subst 54018 54070 54020 54115 54127
subst 54018 54020 54021 54069 54128
subst 54017 128 17 53752 54129
subst 54016 505 142 53742 54130
mp 54013 54014 54131
intro 54132
mp 54011 4713 54133
intro 54134
gen 54135
mp 131 4713 54136
intro 54137
dne 54138
mp 54006 4713 54139
intro 54140
gen 54141
mp 146 4713 54142
intro 54143
dne 54144
intro 54145
intro 54146
gen 54147
gen 54148
gen 54149
gen 54150
mp 160 54001 54151
intro 54152
= 12617 17
spec 2407 8 4713
+ 394 18
= 54156 1
= 54156 13
= 1 4524
subst 54159 12615 127 4713 46541
subst 1447 127 12615 54160 9876
+ 1 40870
+ 4524 5
= 1 54163
= 54163 1
+ 39940 5
= 54166 1
+ 5 14845
spec 32 142 29823
+ 17 505
= 54170 25
refl 12760
law 54172
subst 54171 143 14845 41062 54173
+ 17 2405
= 41291 54175
spec 15539 142 15540
spec 54176 1 54177
subst 54167 12760 54168 54174 54178
subst 54167 54168 54162 54169 54179
= 54163 13
spec 15083 5 15084
refl 12616
law 54183
subst 54181 12615 40870 54182 54184
subst 54165 53695 54162 54180 54185
subst 54164 12616 54162 54186 54184
+ 142 13
+ 394 15506
= 54189 1
+ 5 4524
= 54191 8
refl 54062
law 54193
subst 54192 12615 40870 54182 54194
spec 15075 1 15076
spec 41801 5 54196
subst 54190 54062 54162 54195 54197
= 54156 2405
refl 12617
law 54200
subst 54199 8 13 29813 54201
subst 54157 54188 54162 54198 54202
subst 54157 54162 12616 54187 54203
subst 54158 12615 127 54161 54204
subst 54157 128 17 53752 54205
mp 54154 54155 54206
intro 54207
mp 2409 4713 54208
intro 54209
gen 54210
mp 131 4713 54211
intro 54212
dne 54213
mp 2735 4713 54214
intro 54215
gen 54216
mp 131 4713 54217
intro 54218
dne 54219
intro 54220
intro 54221
gen 54222
gen 54223
gen 54224
mp 141 54153 54225
intro 54226
= 5309 1
spec 121 0 4713
= 5189 1
subst 54230 5 1 4713 41526
mp 54228 54229 54231
intro 54232
intro 54233
gen 54234
gen 54235
mp 126 54227 54236
intro 54237
= 12768 208
spec 115 51 4713
subst 818 208 246 12786 34044
subst 12773 246 208 54241 12770
mp 54239 54240 54242
intro 54243
gen 54244
mp 118 54238 54245
intro 54246
spec 110 1 4713
mp 3 54248 39806
intro 54249
gen 54250
mp 113 54247 54251
intro 54252
= 5308 1
spec 105 0 4713
mp 54254 54255 6642
intro 54256
gen 54257
mp 108 54253 54258
intro 54259
= 9251 0
spec 100 0 4713
mp 54261 54262 39816
intro 54263
gen 54264
mp 103 54260 54265
intro 54266
spec 95 1 4713
mp 56 54268 49032
intro 54269
gen 54270
mp 98 54267 54271
intro 54272
spec 90 51 4713
mp 53 54274 39808
intro 54275
gen 54276
mp 93 54273 54277
intro 54278
* 69 208
* 17 236
= 54280 54281
imp 84 54282
all 54283
* 59 0
* 5 9251
= 54285 54286
ind 84
* 69 0
= 54289 1
= 38890 70
= 1 39789
refl 9251
law 54293
subst 54292 9251 0 39816 54294
refl 39789
law 54296
subst 54291 0 9251 54295 54297
= 1 38890
mul0 5
law 54300
subst 54299 39789 0 54301 54297
subst 16399 39789 54286 54298 54302
mul0 59
law 54304
subst 54290 0 54286 54303 54305
mp 54287 54288 54306
* 378 6
= 54308 1
+ 82 69
* 378 5
+ 54311 378
= 54312 1
+ 83 69
+ 51505 378
= 54315 1
+ 59 5
* 17 54317
+ 69 17
* 127 54319
= 54320 268
= 1 53154
mulS 5 1
law 54323
refl 236
law 54325
subst 54322 236 54317 54324 54326
refl 54318
law 54328
subst 54321 54317 236 54327 54329
= 1 54320
* 127 905
+ 51505 268
= 54332 54333
spec 16877 59 16878
spec 54334 5 54335
subst 54331 54318 54314 54336 54329
subst 54316 54318 54281 54330 54337
= 54312 50687
refl 54310
law 54340
subst 54339 82 83 4713 54341
subst 54313 54314 54281 54338 54342
mulS 69 1
law 54344
subst 54309 54310 54281 54343 54345
intro 54346
gen 54347
mp 54284 54307 54348
gen 54349
gen 54350
mp 87 54279 54351
intro 54352
* 1541 5
= 54354 1
* 1 18
* 5 1541
= 54357 1
+ 16772 64
+ 16774 16918
= 54360 1
+ 70 64
+ 163 16918
= 54363 3419
spec 66 1 4713
spec 65 5 54365
refl 54362
law 54367
subst 54364 64 59 54366 54368
= 54360 53231
spec 65 17 54365
refl 54359
law 54372
subst 54370 16772 70 54371 54373
subst 54361 54362 77 54369 54374
* 5 128
+ 16774 59
= 54376 54377
spec 73 17 48607
spec 54378 5 54379
subst 54358 54359 77 54375 54380
* 1541 1
* 1 1541
= 54382 54383
spec 66 18 4713
spec 54384 1 54385
subst 54355 54356 77 54381 54386
gen 54387
gen 54388
gen 54389
mp 81 54353 54390
intro 54391
* 17 42126
+ 69 235
= 54393 54394
imp 72 54395
all 54396
* 5 5308
+ 59 39789
= 54398 54399
ind 72
* 17 5309
= 54402 1
= 69 1
+ 59 0
+ 69 0
= 54406 905
refl 54405
law 54408
subst 54407 0 39789 54302 54409
= 1 54406
add0 59
law 54412
subst 54411 54405 59 54413 54409
subst 54404 54405 54399 54410 54414
= 54402 70
refl 54398
law 54417
subst 54416 5308 1 6642 54418
subst 54403 59 54399 54415 54419
mp 54400 54401 54420
* 127 42142
= 54422 1
* 17 9
* 127 2043
= 54425 1
+ 68 17
* 127 18
+ 54428 127
= 54429 1
+ 71 17
+ 378 163
+ 54432 127
= 54433 1
+ 70 17
+ 69 54435
+ 163 127
+ 378 54437
= 54438 1149
mulS 17 1
law 54440
subst 1414 235 54435 54441 53078
refl 54436
law 54443
subst 54439 54435 235 54442 54444
+ 54432 1
+ 378 3419
= 54446 54447
+ 23704 1
+ 1180 8
= 54449 54450
all 54451
spec 23 69 4713
spec 54452 70 54453
spec 54448 17 54454
subst 54434 54436 54394 54445 54455
= 54429 12750
refl 54427
law 54458
subst 54457 68 71 4713 54459
subst 54430 54431 54394 54456 54460
mulS 17 8
law 54462
subst 54426 54427 54394 54461 54463
= 54422 268
refl 54393
law 54466
subst 54465 42126 9 53370 54467
subst 54423 54424 54394 54464 54468
intro 54469
gen 54470
mp 54397 54421 54471
gen 54472
gen 54473
mp 75 54392 54474
intro 54475
= 236 52358
imp 65 54477
all 54478
= 9251 48
ind 65
= 39789 1
= 1 1659
refl 48
law 54484
subst 54483 48 0 40469 54485
subst 54482 0 48 54486 39816
mp 54480 54481 54487
= 53154 1
= 54319 1
+ 64 5
= 1 21035
spec 62 1 4713
spec 61 5 54493
refl 52358
law 54495
subst 54492 52358 54491 54494 54496
= 54319 42
refl 54317
law 54499
subst 54498 59 64 4713 54500
subst 54490 54491 52358 54497 54501
subst 54489 54317 52358 54502 54324
intro 54503
gen 54504
mp 54479 54488 54505
gen 54506
mp 67 54476 54507
intro 54508
* 6 208
+ 236 208
= 54510 54511
imp 61 54512
all 54513
+ 9251 0
= 52467 54515
ind 61
= 52471 1
+ 39789 0
= 1 54519
add0 9251
law 54521
refl 54515
law 54523
subst 54520 54515 9251 54522 54524
subst 16399 9251 54515 54525 54295
subst 54518 0 54515 54526 52475
mp 54516 54517 54527
* 183 6
= 54529 1
+ 44087 183
= 54531 1
+ 60 6
+ 69 5
+ 54534 183
= 54535 1
+ 60 5
s 54537
+ 54534 17
s 54539
= 54540 1
+ 54317 1
s 54542
+ 54319 5
s 54544
= 54545 1
+ 54317 208
+ 54319 6
= 54548 825
refl 54547
law 54550
subst 54549 54317 236 54327 54551
= 1 54548
addS 54317 1
law 54554
subst 54553 54547 54543 54555 54551
subst 54546 54547 54511 54552 54556
= 54540 208
+ 54534 1
+ 905 5
= 54559 54560
+ 475 1
+ 1149 5
= 54562 54563
all 54564
spec 29 59 4713
spec 54565 1 54566
spec 54561 5 54567
refl 54538
law 54569
subst 54558 54537 54542 54568 54570
subst 54541 54543 54511 54557 54571
addS 60 5
law 54573
subst 54536 54538 54511 54572 54574
= 54531 4108
subst 54576 58 60 4713 52585
subst 54532 54533 54511 54575 54577
mulS 6 1
law 54579
subst 54530 52583 54511 54578 54580
intro 54581
gen 54582
mp 54514 54528 54583
gen 54584
mp 63 54509 54585
intro 54586
* 51 208
= 54588 208
imp 56 54589
all 54590
= 20750 0
ind 56
mp 54592 54593 20829
* 51 6
= 54595 1
+ 55 51
+ 2009 51
= 54598 1
+ 55 0
s 54600
+ 2009 0
s 54602
= 54603 1
s 55
= 2010 208
refl 54605
law 54607
subst 54606 55 1 4713 54608
= 54603 208
add0 55
law 54611
refl 54601
law 54613
subst 54610 54600 55 54612 54614
subst 54604 54605 208 54609 54615
addS 55 0
law 54617
subst 54599 54601 208 54616 54618
mulS 51 1
law 54620
subst 54596 54597 208 54619 54621
intro 54622
gen 54623
mp 54591 54594 54624
mp 57 54587 54625
intro 54626
= 39802 1
+ 9251 1
+ 39789 5
= 54630 1
= 54630 13
refl 54629
law 54633
subst 54632 9251 0 39816 54634
subst 54631 2 1 39806 54635
mulS 1 0
law 54637
subst 54628 54629 1 54636 54638
gen 54639
mp 54 54627 54640
intro 54641
* 0 208
= 54643 0
imp 49 54644
all 54645
* 0 0
= 54647 0
ind 49
mul0 0
law 54650
mp 54648 54649 54651
* 0 6
= 54653 1
+ 48 0
+ 1659 0
= 54656 1
add0 48
law 54658
subst 54657 48 0 4713 54659
mulS 0 1
law 54661
subst 54654 54655 0 54660 54662
intro 54663
gen 54664
mp 54646 54652 54665
mp 50 54642 54666
intro 54667
= 128 25
imp 54669 16239
= 143 8
imp 54671 16304
all 54672
spec 40 17 4713
spec 54673 5 54674
spec 54670 1 54675
= 1568 1
spec 14 5 12769
subst 54677 13 8 54678 4713
subst 41418 42 8 54679 12753
mp 36 54676 54680
intro 54681
gen 54682
gen 54683
gen 54684
mp 47 54668 54685
intro 54686
= 12527 42126
imp 54688 37
imp 38 54689
all 54690
= 5309 5308
imp 54692 119
ind 38
subst 54230 5308 1 6642 4713
subst 1196 5309 1 54695 41529
intro 54696
mp 54693 54694 54697
= 53589 9
inj 25 8
law 54700
subst 12743 42126 9 53370 4713
= 1 12540
addS 17 1
law 54704
subst 54703 12527 53589 54705 12788
subst 53591 12527 9 54702 54706
mp 54699 54701 54707
mp 36 4713 54708
intro 54709
intro 54710
gen 54711
mp 54691 54698 54712
gen 54713
gen 54714
mp 41 54687 54715
intro 54716
+ 127 18
= 54718 1
+ 1541 5
= 54720 1
+ 15506 1
spec 15537 1 15541
= 54720 13
refl 19
law 54725
subst 54724 18 15506 41256 54726
subst 54721 54722 31 54723 54727
= 1 54720
+ 1541 1
= 54730 49162
spec 12619 5 12620
spec 54731 1 54732
subst 54729 19 20 54733 54726
subst 54719 19 31 54728 54734
gen 54735
gen 54736
gen 54737
mp 35 54717 54738
intro 54739
+ 17 13
+ 150 17
= 1 54742
spec 12619 1 12620
spec 15538 5 54744
refl 26
law 54746
subst 54743 26 54741 54745 54747
= 54718 128
refl 20
law 54750
subst 54749 8 13 29813 54751
subst 54719 54741 26 54748 54752
subst 54721 20 26 54753 54733
gen 54754
gen 54755
gen 54756
mp 30 54740 54757
intro 54758
+ 18 208
+ 17 42126
= 54760 54761
imp 21 54762
all 54763
+ 8 0
+ 5 5308
= 54765 54766
ind 21
+ 18 0
= 54769 1
subst 21091 1 5308 6645 21365
add0 8
law 54772
subst 54770 8 54766 54771 54773
mp 54767 54768 54774
+ 1541 6
= 54776 1
s 19
s 54720
= 54779 1
s 20
s 54718
= 54782 1
+ 17 9
+ 127 2043
= 54785 128
refl 54784
law 54787
subst 54786 9 42126 53371 54788
= 1 54785
addS 17 8
law 54791
subst 54790 54784 54781 54792 54788
subst 54783 54784 54761 54789 54793
= 54779 208
refl 54778
law 54796
subst 54795 19 20 4713 54797
subst 54780 54781 54761 54794 54798
addS 18 1
law 54800
subst 54777 54778 54761 54799 54801
intro 54802
gen 54803
mp 54764 54775 54804
gen 54805
gen 54806
mp 24 54759 54807
intro 54808
= 42126 50866
imp 14 54810
all 54811
= 5308 2
ind 14
= 1 28496
refl 2
law 54816
subst 54815 2 1 39806 54817
subst 54228 1 2 54818 6642
mp 54813 54814 54819
s 13
= 1 50869
spec 11 1 4713
spec 10 5 54823
subst 54822 50866 54821 54824 50876
= 2043 208
refl 9
law 54827
subst 54826 8 13 4713 54828
subst 53367 54821 50866 54825 54829
subst 42143 9 50866 54830 53370
intro 54831
gen 54832
mp 54812 54820 54833
gen 54834
mp 16 54809 54835
intro 54836
+ 6 208
s 42126
= 54838 54839
imp 10 54840
all 54841
+ 208 0
= 54843 12774
ind 10
+ 6 0
= 54846 1
subst 2715 1 5308 6645 34044
add0 208
law 54849
subst 54847 208 12774 54848 54850
mp 54844 54845 54851
+ 183 6
= 54853 1
s 7
s 42145
= 54856 1
s 9
s 2043
= 54859 208
refl 54858
law 54861
subst 54860 9 42126 53371 54862
= 54856 208
refl 54855
law 54865
subst 54864 7 9 4713 54866
subst 54857 54858 54839 54863 54867
addS 6 1
law 54869
subst 54854 54855 54839 54868 54870
intro 54871
gen 54872
mp 54842 54852 54873
gen 54874
mp 12 54837 54875
intro 54876
+ 0 208
= 54878 208
imp 3 54879
all 54880
= 10102 0
ind 3
mp 54882 54883 10107
+ 0 6
= 54885 1
s 2
s 28496
= 54888 208
refl 54887
law 54890
subst 54889 2 1 4713 54891
addS 0 1
law 54893
subst 54886 54887 208 54892 54894
intro 54895
gen 54896
mp 54881 54884 54897
mp 4 54877 54898"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((n0 = (Nat.succ (n2 + n2))) → ((((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → False) → ((n1 = (Nat.succ (n3 + n3))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n0 = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → ((((n0 * n11) + n12) = ((Nat.succ n8) * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n9 + n11)) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ 0)) * n6)) = (n5 + ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((n0 = (Nat.succ (n2 + n2))) → (((∃ n6 : Nat, ((n0 * n6) = n1)) → False) → ((n1 = (Nat.succ (n3 + n3))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → (∃ n11 : Nat, ((((n0 = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n0)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) ∧ (((n0 * n11) + n12) = ((Nat.succ n8) * n1)))))) ∧ (n10 = (n9 + n11)))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ 0)) * n6)) = (n5 + ((Nat.succ (Nat.succ 0)) * n7))))))))))))))))) :=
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
