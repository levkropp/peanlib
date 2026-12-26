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
* 1 11
s 38
= 4 39
imp 40 7
all 41
imp 42 7
v n2
* 3 39
+ 45 1
= 44 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 43 51
imp 52 7
s 44
+ 54 3
v n8
= 55 56
imp 57 7
all 58
imp 59 7
s 11
+ 61 3
* 54 28
s 63
= 62 64
imp 65 7
all 66
imp 67 7
v n4
* 3 64
+ 70 11
= 69 71
imp 72 7
all 73
imp 74 7
imp 75 7
imp 68 76
imp 77 7
v n9
* 11 79
s 80
+ 81 3
s 54
* 83 28
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 80
= 69 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 78 98
imp 60 99
all 100
all 101
s 27
+ 103 3
s 5
* 105 11
s 106
= 104 107
imp 108 7
all 109
imp 110 7
* 3 107
+ 112 27
= 44 113
imp 114 7
all 115
imp 116 7
imp 117 7
imp 111 118
imp 119 7
imp 120 7
imp 102 121
imp 122 7
imp 123 7
imp 53 124
imp 125 7
imp 126 7
all 127
imp 128 7
imp 129 7
all 130
imp 131 7
+ 1 3
= 133 39
imp 134 7
all 135
imp 136 7
+ 45 0
= 44 138
imp 139 7
all 140
imp 141 7
imp 142 7
imp 137 143
imp 144 7
v n10
= 146 0
* 79 54
= 3 148
imp 147 149
v n11
= 133 151
imp 152 7
all 153
imp 154 7
= 62 151
imp 156 7
all 157
imp 158 7
* 151 3
+ 160 11
s 28
* 146 162
= 161 163
imp 164 7
all 165
imp 166 7
imp 167 7
imp 159 168
imp 169 7
imp 155 170
imp 171 7
imp 150 172
imp 173 7
s 79
+ 175 3
= 176 11
imp 177 7
all 178
imp 179 7
imp 180 7
imp 174 181
imp 182 7
imp 183 7
all 184
imp 185 7
s 61
+ 187 3
= 188 85
imp 189 7
all 190
imp 191 7
+ 90 61
= 69 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 192 198
imp 199 7
imp 186 200
imp 186 7
= 62 85
imp 203 7
all 204
imp 205 7
+ 90 11
= 69 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 206 212
imp 213 7
imp 202 214
imp 215 7
imp 201 216
imp 217 7
imp 78 218
imp 60 219
all 220
all 221
s 69
+ 223 3
= 224 107
imp 225 7
all 226
imp 227 7
+ 112 69
= 44 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 228 234
imp 235 7
imp 236 7
imp 222 237
imp 238 7
imp 239 7
imp 145 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
= 55 5
imp 249 7
all 250
imp 251 7
+ 56 56
* 11 253
s 254
+ 255 3
= 256 85
imp 257 7
all 258
imp 259 7
+ 90 254
= 69 261
imp 262 7
all 263
imp 264 7
imp 265 7
imp 260 266
imp 267 7
imp 78 268
imp 252 269
all 270
all 271
+ 162 3
* 223 11
s 274
= 273 275
imp 276 7
all 277
imp 278 7
* 3 275
+ 280 28
= 44 281
imp 282 7
all 283
imp 284 7
imp 285 7
imp 279 286
imp 287 7
imp 288 7
imp 272 289
imp 290 7
imp 291 7
imp 53 292
imp 293 7
imp 294 7
all 295
imp 296 7
imp 297 7
all 298
imp 299 7
* 13 11
+ 69 301
* 13 3
+ 44 303
= 302 304
imp 305 7
all 306
imp 307 7
imp 308 7
all 309
imp 310 7
imp 300 311
imp 248 312
imp 132 313
imp 37 314
imp 31 315
imp 26 316
all 317
all 318
all 319
all 320
all 321
all 322
+ 44 44
s 324
= 69 325
= 273 79
imp 327 7
all 328
imp 329 7
* 162 69
s 331
= 55 332
imp 333 7
all 334
imp 335 7
* 3 332
+ 337 44
= 27 338
imp 339 7
all 340
imp 341 7
imp 342 7
imp 336 343
imp 344 7
s 162
* 346 69
s 347
= 62 348
imp 349 7
all 350
imp 351 7
* 3 348
+ 353 11
= 27 354
imp 355 7
all 356
imp 357 7
imp 358 7
imp 352 359
imp 360 7
= 151 0
= 3 0
imp 362 363
v n12
= 133 365
imp 366 7
all 367
imp 368 7
v n13
= 62 370
imp 371 7
all 372
imp 373 7
* 365 11
+ 375 3
* 223 151
= 376 377
imp 378 7
imp 374 379
imp 380 7
imp 381 7
all 382
imp 383 7
imp 369 384
imp 385 7
imp 364 386
imp 387 7
+ 44 3
= 11 389
imp 390 7
imp 388 391
imp 392 7
imp 393 7
all 394
imp 395 7
imp 361 396
imp 345 397
imp 330 398
all 399
all 400
all 401
imp 402 7
imp 236 403
imp 404 7
imp 405 7
imp 145 406
imp 407 7
imp 408 7
all 409
imp 410 7
imp 411 7
all 412
imp 413 7
= 273 107
imp 415 7
all 416
imp 417 7
+ 112 28
= 44 419
imp 420 7
all 421
imp 422 7
imp 423 7
imp 418 424
imp 425 7
imp 426 7
imp 222 427
imp 428 7
imp 429 7
imp 145 430
imp 431 7
imp 432 7
all 433
imp 434 7
imp 435 7
all 436
imp 437 7
* 2 11
+ 28 439
* 2 3
+ 44 441
= 440 442
imp 443 7
all 444
imp 445 7
imp 446 7
all 447
imp 448 7
imp 438 449
imp 414 450
imp 326 451
imp 37 452
imp 31 453
imp 26 454
all 455
all 456
all 457
all 458
all 459
all 460
= 4 44
imp 462 7
all 463
imp 464 7
= 12 28
imp 466 7
all 467
imp 468 7
= 3 44
imp 19 470
imp 469 471
all 472
imp 473 7
imp 465 474
imp 475 7
* 44 3
= 477 11
imp 478 7
all 479
imp 480 7
imp 481 7
= 2 0
= 28 0
imp 483 484
= 133 2
imp 486 7
all 487
imp 488 7
= 62 2
imp 490 7
all 491
imp 492 7
* 2 69
+ 494 3
= 495 5
imp 496 7
imp 493 497
imp 498 7
imp 499 7
all 500
imp 501 7
imp 489 502
imp 503 7
imp 485 504
imp 505 7
= 44 0
imp 483 507
* 2 28
+ 509 3
= 510 27
imp 511 7
imp 493 512
imp 513 7
imp 514 7
all 515
imp 516 7
imp 489 517
imp 518 7
imp 508 519
imp 520 7
* 103 11
s 522
= 273 523
imp 524 7
all 525
imp 526 7
* 3 523
+ 528 28
= 44 529
imp 530 7
all 531
imp 532 7
imp 533 7
imp 527 534
imp 535 7
= 273 56
imp 537 7
all 538
imp 539 7
imp 147 363
= 62 365
imp 542 7
all 543
imp 544 7
* 151 11
+ 546 3
* 223 365
= 547 548
imp 549 7
imp 545 550
imp 551 7
imp 552 7
all 553
imp 554 7
imp 155 555
imp 556 7
imp 541 557
imp 558 7
imp 559 391
imp 560 7
imp 561 7
all 562
imp 563 7
imp 361 564
imp 345 565
imp 540 566
all 567
all 568
all 569
imp 570 7
imp 536 571
imp 572 7
imp 573 7
imp 145 574
imp 575 7
imp 576 7
all 577
imp 578 7
imp 579 7
all 580
imp 581 7
+ 11 3
* 28 44
= 583 584
imp 585 7
imp 582 586
imp 587 7
imp 588 7
imp 414 589
imp 590 7
imp 591 7
imp 521 592
imp 593 7
imp 594 7
imp 506 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 600 7
all 601
imp 602 7
imp 603 7
all 604
imp 605 7
imp 606 7
all 607
imp 608 7
imp 482 609
imp 476 610
all 611
all 612
* 54 13
s 614
= 62 615
imp 616 7
all 617
imp 618 7
* 3 615
+ 620 11
= 56 621
imp 622 7
all 623
imp 624 7
imp 625 7
imp 619 626
imp 627 7
imp 628 78
imp 252 629
all 630
all 631
imp 632 7
imp 288 633
imp 634 7
imp 635 7
all 636
imp 637 7
imp 638 7
all 639
imp 640 7
all 641
all 642
all 643
all 644
= 4 28
imp 646 7
all 647
imp 648 7
= 12 69
imp 650 7
all 651
imp 652 7
= 3 28
imp 19 654
imp 653 655
all 656
imp 657 7
imp 649 658
imp 659 7
* 69 11
+ 27 661
* 69 3
+ 0 663
= 662 664
imp 665 7
all 666
imp 667 7
imp 668 7
all 669
imp 670 7
imp 671 7
= 11 0
imp 483 673
* 2 44
+ 675 3
= 676 28
imp 677 7
imp 493 678
imp 679 7
imp 680 7
all 681
imp 682 7
imp 489 683
imp 684 7
imp 674 685
imp 686 7
* 11 56
s 688
+ 689 3
= 690 85
imp 691 7
all 692
imp 693 7
+ 90 688
= 69 695
imp 696 7
all 697
imp 698 7
imp 699 7
imp 694 700
imp 701 7
imp 78 702
imp 252 703
all 704
all 705
imp 706 289
imp 707 7
imp 708 7
imp 53 709
imp 710 7
imp 711 7
all 712
imp 713 7
imp 714 7
all 715
imp 716 7
* 44 44
* 27 11
+ 718 719
* 27 3
+ 5 721
= 720 722
imp 723 7
all 724
imp 725 7
imp 726 7
all 727
imp 728 7
imp 729 7
all 730
imp 731 7
+ 44 661
+ 1 663
= 733 734
imp 735 7
all 736
imp 737 7
imp 738 7
all 739
imp 740 7
imp 732 741
imp 741 732
imp 743 7
imp 742 744
imp 745 7
imp 717 746
imp 687 747
imp 672 748
imp 660 749
all 750
all 751
all 752
all 753
= 4 69
imp 755 7
all 756
imp 757 7
= 12 27
imp 759 7
all 760
imp 761 7
= 3 69
imp 19 763
imp 762 764
all 765
imp 766 7
imp 758 767
imp 768 7
+ 5 719
+ 0 721
= 770 771
imp 772 7
all 773
imp 774 7
imp 775 7
all 776
imp 777 7
imp 778 7
= 133 69
imp 780 7
all 781
imp 782 7
+ 1 44
= 784 28
imp 783 785
+ 69 3
= 787 1
imp 788 7
all 789
imp 790 7
imp 791 507
imp 792 7
imp 786 793
imp 794 7
= 676 69
imp 796 7
imp 493 797
imp 798 7
imp 799 7
all 800
imp 801 7
imp 489 802
imp 803 7
imp 674 804
imp 805 7
imp 252 99
all 807
all 808
imp 809 289
imp 810 7
imp 811 7
imp 53 812
imp 813 7
imp 814 7
all 815
imp 816 7
imp 817 7
all 818
imp 819 7
+ 44 719
+ 69 721
= 821 822
imp 823 7
all 824
imp 825 7
imp 826 7
all 827
imp 828 7
imp 829 7
+ 1 721
= 821 831
imp 832 7
all 833
imp 834 7
imp 835 7
all 836
imp 837 7
imp 830 838
imp 820 839
imp 806 840
imp 795 841
imp 779 842
imp 769 843
all 844
all 845
all 846
all 847
all 848
imp 849 7
imp 754 850
imp 851 7
imp 852 7
imp 645 853
imp 854 7
= 4 11
imp 856 7
all 857
imp 858 7
= 12 44
imp 860 7
all 861
imp 862 7
= 3 11
imp 19 864
imp 863 865
all 866
imp 867 7
imp 859 868
imp 869 7
= 11 2
imp 871 7
= 3 2
imp 873 7
= 11 3
imp 875 7
imp 483 363
+ 439 3
= 878 28
imp 879 7
imp 493 880
imp 881 7
imp 882 7
all 883
imp 884 7
imp 489 885
imp 886 7
imp 877 887
imp 888 7
* 44 11
+ 3 3
= 890 891
imp 892 7
all 893
imp 894 7
* 5 11
+ 718 896
+ 27 32
= 897 898
imp 899 7
all 900
imp 901 7
imp 902 7
all 903
imp 904 7
imp 905 7
all 906
imp 907 7
imp 908 732
imp 732 908
imp 910 7
imp 909 911
imp 912 7
imp 895 913
imp 913 895
imp 915 7
imp 914 916
imp 917 7
imp 918 7
imp 889 919
imp 920 7
imp 921 7
imp 806 922
imp 923 7
imp 924 7
all 925
imp 926 7
imp 927 7
all 928
imp 929 7
imp 876 930
imp 874 931
imp 872 932
imp 870 933
imp 476 934
all 935
all 936
imp 855 937
imp 613 938
imp 461 939
imp 323 940"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
s 51
+ 226 1
= 227 17
imp 228 89
all 229
imp 230 89
= 59 122
imp 232 89
all 233
imp 234 89
= 1 51
imp 236 89
= 1 17
imp 237 238
imp 235 239
all 240
imp 241 89
imp 231 242
imp 243 89
= 227 5
imp 245 89
all 246
imp 247 89
= 59 17
imp 249 89
all 250
imp 251 89
= 1 5
imp 237 253
imp 252 254
all 255
imp 256 89
imp 248 257
imp 258 89
= 70 5
imp 260 89
all 261
imp 262 89
imp 263 114
imp 114 263
imp 265 89
imp 264 266
imp 267 89
imp 259 268
imp 244 269
all 270
all 271
imp 263 89
imp 197 273
imp 259 274
imp 244 275
all 276
all 277
+ 51 1
= 279 5
imp 280 89
all 281
imp 282 89
imp 283 207
all 284
= 279 6
imp 286 89
all 287
imp 288 89
all 289
s 122
= 7 291
imp 292 89
all 293
imp 294 89
* 291 1
+ 296 5
= 297 17
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
all 308
= 7 122
imp 310 89
all 311
imp 312 89
+ 69 1
= 314 122
imp 315 89
imp 313 316
imp 317 89
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 283 324
all 325
all 326
= 17 0
= 1 122
imp 328 329
= 279 122
imp 331 89
all 332
imp 333 89
* 122 1
+ 335 5
= 336 137
imp 337 89
all 338
imp 339 89
imp 340 89
imp 313 341
imp 342 89
imp 334 343
imp 344 89
imp 330 345
imp 346 89
imp 318 347
all 348
all 349
all 350
all 351
= 5 0
imp 353 238
= 279 17
imp 355 89
all 356
imp 357 89
= 7 17
imp 359 89
all 360
imp 361 89
+ 70 5
= 363 122
imp 364 89
all 365
imp 366 89
imp 367 89
imp 362 368
imp 369 89
imp 358 370
imp 371 89
imp 354 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
imp 210 362
all 380
all 381
s 137
+ 383 1
v n5
s 385
= 384 386
imp 387 89
all 388
imp 389 89
* 383 5
+ 391 122
= 392 385
* 383 1
+ 394 17
= 395 385
imp 396 214
imp 393 397
imp 390 398
all 399
all 400
all 401
all 402
all 403
all 404
+ 291 1
= 406 385
imp 407 89
all 408
imp 409 89
* 137 122
+ 411 17
= 412 385
imp 413 89
imp 410 414
imp 415 89
= 7 385
imp 417 89
all 418
imp 419 89
* 137 5
+ 421 1
= 422 385
imp 423 89
imp 420 424
imp 425 89
= 122 5
= 17 1
imp 428 89
imp 427 429
imp 430 89
imp 426 431
imp 416 432
all 433
all 434
all 435
all 436
all 437
all 438
imp 328 353
= 7 137
imp 441 89
all 442
imp 443 89
* 122 17
+ 445 1
= 446 137
imp 447 89
imp 444 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 334 453
imp 454 89
imp 440 455
imp 456 89
imp 347 318
imp 457 458
imp 334 459
all 460
all 461
all 462
all 463
imp 347 315
imp 457 465
all 466
all 467
all 468
all 469
imp 318 457
all 471
all 472
all 473
all 474
imp 353 201
imp 358 321
imp 477 89
imp 476 478
imp 479 89
imp 480 89
all 481
imp 482 89
all 483
all 484
imp 183 118
all 486
all 487
= 226 0
imp 489 253
= 279 226
imp 491 89
all 492
imp 493 89
= 7 226
imp 495 89
all 496
imp 497 89
* 226 1
+ 499 5
= 500 17
imp 501 89
all 502
imp 503 89
imp 504 89
imp 498 505
imp 506 89
imp 494 507
imp 508 89
imp 490 509
imp 510 89
imp 202 236
imp 511 512
all 513
all 514
+ 1 1
= 5 516
imp 517 89
all 518
imp 519 89
= 499 5
imp 521 89
all 522
imp 523 89
imp 520 524
imp 524 520
imp 526 89
imp 525 527
imp 528 89
all 529
= 8 0
imp 531 89
all 532
imp 533 89
imp 534 201
all 535
= 335 17
imp 537 89
all 538
imp 539 89
= 335 18
imp 541 89
all 542
imp 543 89
= 335 5
imp 545 89
all 546
imp 547 89
imp 544 548
imp 540 549
all 550
all 551
all 552
imp 544 540
imp 548 554
all 555
all 556
all 557
+ 17 158
+ 0 335
= 559 560
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 263
all 568
all 569
+ 122 421
* 137 1
+ 17 572
= 571 573
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
+ 17 421
+ 122 572
= 581 582
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
imp 580 589
all 590
all 591
all 592
+ 137 335
= 559 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 374 601
all 602
all 603
all 604
= 25 69
imp 606 89
all 607
imp 608 89
imp 283 609
all 610
all 611
imp 202 118
imp 263 613
all 614
all 615
+ 17 137
* 385 5
+ 617 618
+ 17 122
* 385 1
+ 620 621
= 619 622
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
imp 628 89
+ 137 618
+ 122 621
= 630 631
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 629 638
all 639
all 640
all 641
all 642
imp 638 629
all 644
all 645
all 646
all 647
imp 263 567
all 649
all 650
+ 122 17
+ 652 572
= 571 653
imp 654 89
all 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 660 548
imp 548 660
imp 662 89
imp 661 663
imp 664 89
all 665
all 666
all 667
+ 620 1
= 669 5
imp 670 89
all 671
imp 672 89
imp 196 673
imp 580 674
all 675
all 676
all 677
+ 5 122
= 179 679
imp 680 89
all 681
imp 682 89
imp 683 118
imp 580 684
all 685
all 686
all 687
= 179 122
imp 689 89
all 690
imp 691 89
imp 313 114
imp 692 693
imp 580 694
all 695
all 696
all 697
+ 122 618
+ 17 621
= 699 700
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
= 630 700
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 707 714
imp 638 715
all 716
all 717
all 718
all 719
+ 17 335
= 559 721
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
all 728
all 729
* 0 5
+ 122 731
+ 17 48
= 732 733
imp 734 89
all 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 740 114
imp 114 740
imp 742 89
imp 741 743
imp 744 89
all 745
all 746
= 137 0
= 5 122
imp 748 749
= 279 385
imp 751 89
all 752
imp 753 89
= 179 385
imp 755 89
all 756
imp 757 89
+ 621 17
= 759 137
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
imp 754 766
imp 767 89
imp 750 768
imp 769 89
imp 748 238
+ 621 5
= 772 122
imp 773 89
all 774
imp 775 89
imp 776 89
imp 420 777
imp 778 89
imp 754 779
imp 780 89
imp 771 781
imp 782 89
v n6
* 784 5
+ 385 785
* 784 1
+ 137 787
= 786 788
imp 789 89
all 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 114
imp 114 795
imp 797 89
imp 796 798
imp 799 89
imp 783 800
imp 770 801
all 802
all 803
all 804
all 805
all 806
imp 328 749
+ 335 17
= 809 137
imp 810 89
all 811
imp 812 89
imp 813 89
imp 692 814
imp 815 89
imp 334 816
imp 817 89
imp 808 818
imp 819 89
imp 347 114
imp 820 821
all 822
all 823
all 824
all 825
= 363 0
imp 827 89
all 828
imp 829 89
imp 830 89
imp 362 831
imp 832 89
imp 358 833
imp 834 89
imp 476 835
imp 836 89
imp 837 201
all 838
all 839
= 70 122
imp 841 89
all 842
imp 843 89
imp 201 844
imp 844 201
imp 846 89
imp 845 847
imp 848 89
imp 374 849
all 850
all 851
all 852
+ 137 69
+ 122 70
= 854 855
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 353 329
= 363 137
imp 864 89
all 865
imp 866 89
imp 867 89
imp 362 868
imp 869 89
imp 358 870
imp 871 89
imp 863 872
imp 873 89
imp 874 238
all 875
imp 196 876
imp 862 877
all 878
all 879
all 880
imp 511 201
all 882
imp 520 883
imp 883 520
imp 885 89
imp 884 886
imp 887 89
all 888
imp 520 89
imp 511 236
all 891
imp 890 892
imp 892 890
imp 894 89
imp 893 895
imp 896 89
all 897
* 226 5
+ 899 51
= 499 900
imp 901 89
all 902
all 903
imp 903 89
imp 905 89
all 906
= 900 516
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
+ 499 51
= 5 914
imp 915 89
all 916
imp 917 89
imp 890 918
imp 918 890
imp 920 89
imp 919 921
imp 922 89
all 923
imp 524 89
imp 918 925
all 926
= 5 226
imp 928 89
imp 263 929
imp 918 930
all 931
all 932
* 0 0
+ 934 1
= 935 0
imp 936 89
all 937
imp 938 89
* 51 51
= 279 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 939 945
imp 946 89
imp 196 89
imp 948 214
all 949
all 950
* 5 5
s 952
+ 953 1
* 6 6
= 954 955
imp 956 89
all 957
imp 958 89
all 959
+ 952 1
= 961 952
imp 962 89
all 963
imp 964 89
imp 959 89
imp 965 966
imp 967 89
all 968
= 961 17
imp 970 89
all 971
imp 972 89
= 179 955
imp 974 89
all 975
imp 976 89
imp 977 89
imp 973 978
imp 979 89
= 961 291
imp 981 89
all 982
imp 983 89
s 291
+ 985 1
= 986 955
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 980 996
all 997
all 998
imp 980 89
all 1000
imp 1001 89
all 1002
= 5 51
imp 1004 89
imp 259 89
imp 197 1006
imp 1005 1007
imp 263 1008
all 1009
all 1010
imp 196 1006
imp 231 1012
imp 263 1013
all 1014
all 1015
= 384 122
imp 1017 89
all 1018
imp 1019 89
s 156
+ 1021 1
= 1022 158
imp 1023 89
all 1024
imp 1025 89
imp 118 1026
imp 358 1027
imp 1020 1028
all 1029
all 1030
all 1031
all 1032
= 7 952
imp 1034 89
all 1035
imp 1036 89
imp 248 1037
all 1038
imp 980 362
imp 231 1040
all 1041
all 1042
all 1040
imp 248 1044
all 1045
imp 253 89
imp 1047 89
imp 237 1048
imp 1049 89
imp 1050 89
imp 252 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1006 1056
imp 248 1057
all 1058
= 48 5
imp 1060 89
all 1061
imp 1062 89
imp 1063 201
all 1064
imp 353 89
imp 202 1066
imp 263 1067
all 1068
all 1069
imp 362 89
imp 248 1071
imp 1072 89
imp 1073 89
imp 252 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1006 1079
imp 248 1080
all 1081
* 17 17
+ 1083 1
= 1084 122
imp 1085 89
all 1086
imp 1087 89
= 961 122
imp 1089 89
all 1090
imp 1091 89
= 406 955
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1092 1097
imp 1098 89
imp 1099 118
imp 1088 1100
all 1101
all 1102
all 1103
all 1100
imp 252 89
imp 1105 1106
imp 248 1107
all 1108
imp 1109 89
imp 248 1110
imp 1111 89
imp 259 1112
imp 1112 259
imp 1114 89
imp 1113 1115
imp 1116 89
all 1117
imp 235 89
imp 214 1119
imp 248 1120
all 1121
imp 1122 244
imp 977 1123
imp 231 1124
all 1125
all 1126
= 227 226
imp 1128 89
all 1129
imp 1130 89
= 59 226
imp 1132 89
all 1133
imp 1134 89
= 1 226
imp 237 1136
imp 1135 1137
all 1138
imp 1139 89
imp 1131 1140
imp 1141 89
imp 1136 89
imp 892 1143
imp 1143 892
imp 1145 89
imp 1144 1146
imp 1147 89
imp 259 1148
all 1149
imp 489 201
+ 899 1
= 1152 17
imp 1153 89
imp 498 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 494 1159
imp 1160 89
imp 1151 1161
imp 1162 89
s 516
= 5 1164
imp 1163 1165
imp 929 1166
imp 244 1167
all 1168
all 1169
* 51 5
s 1171
= 279 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 0
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
= 179 0
imp 1186 89
all 1187
imp 1188 89
* 178 122
s 1190
= 7 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 5
= 137 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
v n7
= 1205 0
* 784 178
= 1 1207
imp 1206 1208
v n8
= 279 1210
imp 1211 89
all 1212
imp 1213 89
= 7 1210
imp 1215 89
all 1216
imp 1217 89
* 1210 1
+ 1219 5
* 1205 291
= 1220 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1218 1226
imp 1227 89
imp 1214 1228
imp 1229 89
imp 1209 1230
imp 1231 89
s 784
+ 1233 1
= 1234 5
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1232 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
s 6
+ 1245 1
s 178
* 1247 122
s 1248
= 1246 1249
imp 1250 89
all 1251
imp 1252 89
* 1 1249
+ 1254 6
= 137 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1253 1260
imp 1261 89
imp 1244 1262
imp 1244 89
= 7 1249
imp 1265 89
all 1266
imp 1267 89
+ 1254 5
= 137 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1275 89
imp 1264 1276
imp 1277 89
imp 1263 1278
imp 1279 89
imp 1204 1280
imp 1189 1281
all 1282
all 1283
imp 1185 89
imp 1284 1285
imp 1286 89
imp 1287 89
imp 1185 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
all 1296
all 1297
all 1298
= 279 69
imp 1300 89
all 1301
imp 1302 89
imp 283 1303
imp 358 1304
all 1305
all 1306
= 335 69
imp 1308 89
all 1309
imp 1310 89
imp 540 1311
all 1312
all 1313
all 1314
= 8 122
imp 1316 89
all 1317
imp 1318 89
imp 1319 252
imp 283 1320
all 1321
imp 131 89
imp 1322 1323
imp 1324 89
imp 1325 89
imp 283 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
all 1331
all 1332
* 1191 1
+ 1334 5
= 1335 137
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1195 1340
imp 1341 89
imp 1342 1204
all 1343
all 1344
all 1345
all 1346
imp 1204 89
all 1348
imp 1349 89
all 1350
all 1351
all 1352
* 5 952
s 1354
= 58 1355
imp 1356 89
all 1357
imp 1358 89
imp 283 1359
all 1360
* 445 59
* 158 70
= 1362 1363
all 1364
all 1365
all 1366
all 1367
= 279 137
imp 1369 89
all 1370
imp 1371 89
= 8 137
imp 1373 89
all 1374
imp 1375 89
= 59 385
imp 1377 89
all 1378
imp 1379 89
imp 1376 1380
imp 283 1381
all 1382
= 25 122
imp 1384 89
all 1385
imp 1386 89
* 178 385
s 1388
* 1389 5
* 291 385
s 1391
* 1392 1
s 1393
= 1390 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 362 1401
imp 1387 1402
imp 1383 1403
imp 1372 1404
all 1405
all 1406
all 1407
all 1408
s 70
* 5 1410
+ 1411 1
* 17 1412
s 1413
s 69
* 1415 1410
= 1414 1416
all 1417
all 1418
all 1419
imp 214 235
imp 283 1421
all 1422
* 6 137
s 1424
* 1425 1
* 291 137
s 1427
* 1428 17
s 1429
= 1426 1430
imp 1431 89
all 1432
imp 1433 89
imp 313 1434
all 1435
imp 1436 89
all 1437
imp 1438 89
imp 1423 1439
imp 358 1440
all 1441
all 1442
s 296
+ 445 5
* 1444 1445
+ 17 1446
* 1 1445
+ 1448 17
* 1449 291
+ 1450 5
= 1447 1451
all 1452
all 1453
all 1454
all 1455
= 179 1428
imp 1457 89
all 1458
imp 1459 89
* 1 1428
+ 1461 17
= 385 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1460 1467
imp 1468 89
* 1428 1
= 1470 5
imp 1471 89
all 1472
imp 1473 89
+ 385 5
= 1475 1462
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1460 1480
imp 1481 89
imp 1474 1482
imp 1469 1483
all 1484
all 1485
all 1486
all 1487
all 1488
= 59 137
imp 1490 89
all 1491
imp 1492 89
imp 1319 1493
imp 283 1494
all 1495
= 5 1462
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1460 1501
imp 1502 89
* 178 784
s 1504
= 7 1505
imp 1506 89
all 1507
imp 1508 89
* 1 1505
+ 1510 5
= 1205 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1509 1516
imp 1517 89
= 122 1511
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1509 1523
imp 1524 89
imp 1518 1525
imp 758 1526
all 1527
all 1528
imp 1529 89
imp 1503 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1319 1535
imp 1496 1536
imp 334 1537
all 1538
all 1539
all 1540
all 1541
imp 1204 1376
all 1543
all 1544
all 1545
all 1546
= 179 291
imp 1548 89
all 1549
imp 1550 89
+ 296 17
= 1552 137
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1551 1557
imp 1558 89
= 297 137
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 295 1564
imp 1565 89
imp 1566 114
imp 1559 1567
all 1568
all 1569
all 1570
all 1571
imp 1204 1342
all 1573
all 1574
all 1575
all 1576
= 7 1428
imp 1578 89
all 1579
imp 1580 89
+ 1461 5
= 385 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1589 114
imp 1469 1590
all 1591
all 1592
all 1593
all 1594
all 1595
= 138 5
imp 1597 89
all 1598
imp 1599 89
* 178 137
s 1601
= 7 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 5
= 122 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1518 1615
imp 758 1616
all 1617
all 1618
imp 1619 89
all 1620
imp 1621 89
imp 1600 1622
imp 1322 1623
imp 283 1624
all 1625
all 1626
all 1627
all 1628
s 391
= 406 1630
imp 1631 89
all 1632
imp 1633 89
* 1 1630
+ 1635 122
= 17 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1634 1641
imp 1642 89
= 179 784
imp 1644 89
all 1645
imp 1646 89
* 178 1205
s 1648
= 7 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 5
= 1210 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 1204
imp 1647 1663
all 1664
all 1665
imp 1666 89
imp 1643 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
all 1675
all 1676
all 1677
all 1678
* 178 1210
s 1680
= 7 1681
imp 1682 89
all 1683
imp 1684 89
v n9
* 1 1681
+ 1687 5
= 1686 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1685 1693
imp 1694 89
imp 1695 1518
imp 758 1696
all 1697
all 1698
= 385 1608
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1606 1704
imp 1705 89
imp 1706 1518
imp 692 1707
imp 1699 1708
all 1709
all 1710
all 1711
all 1712
all 1713
all 1714
all 1715
= 1686 0
* 1210 178
= 1 1718
imp 1717 1719
v n10
= 279 1721
imp 1722 89
all 1723
imp 1724 89
= 7 1721
imp 1726 89
all 1727
imp 1728 89
* 1721 1
+ 1730 5
* 1686 291
= 1731 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1729 1737
imp 1738 89
imp 1725 1739
imp 1740 89
imp 1720 1741
imp 1742 89
s 1210
+ 1744 1
= 1745 5
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 1262
imp 1755 89
imp 1757 1276
imp 1758 89
imp 1756 1759
imp 1760 89
imp 1204 1761
imp 1647 1762
all 1763
all 1764
imp 1643 89
imp 1765 1766
imp 1767 89
imp 1768 89
imp 1185 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 385 0
* 137 178
= 1 1779
imp 1778 1780
= 279 784
imp 1782 89
all 1783
imp 1784 89
= 7 784
imp 1786 89
all 1787
imp 1788 89
+ 787 5
* 385 291
= 1790 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
imp 1785 1798
imp 1799 89
imp 1781 1800
imp 1801 89
= 384 5
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1802 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
= 179 1233
imp 1814 89
all 1815
imp 1816 89
imp 1817 1762
all 1818
all 1819
s 383
* 1821 5
s 1822
= 406 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 122
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1836 89
imp 1820 1837
imp 1838 89
imp 1839 89
imp 1185 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1813 1848
imp 1777 1849
all 1850
all 1851
all 1852
all 1853
all 1854
= 986 1823
imp 1856 89
all 1857
imp 1858 89
+ 1828 291
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1859 1865
imp 1866 89
imp 1867 89
imp 1820 1868
imp 1869 89
imp 1870 89
imp 1185 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1812 1879
imp 1777 1880
all 1881
all 1882
all 1883
all 1884
all 1885
imp 1777 89
all 1887
imp 1888 89
all 1889
all 1890
all 1891
all 1892
= 227 1172
imp 1894 89
all 1895
imp 1896 89
+ 1177 51
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
* 5 385
s 1906
+ 1907 1
= 1908 1249
imp 1909 89
all 1910
imp 1911 89
+ 1254 1906
= 137 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
imp 1204 1920
imp 1189 1921
all 1922
all 1923
imp 1905 89
imp 1924 1925
imp 1926 89
imp 1927 89
imp 1905 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
all 1936
* 5 1205
s 1938
+ 1939 1
= 1940 1249
imp 1941 89
all 1942
imp 1943 89
+ 1254 1938
= 137 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1944 1950
imp 1951 89
imp 1204 1952
imp 1647 1953
all 1954
all 1955
imp 1956 1766
imp 1957 89
imp 1958 89
imp 1905 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1817 1953
all 1968
all 1969
* 122 385
s 1971
+ 1972 1
= 1973 1823
imp 1974 89
all 1975
imp 1976 89
+ 1828 1971
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1970 1986
imp 1987 89
imp 1988 89
imp 1905 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1967 1997
all 1998
all 1999
all 2000
imp 1967 89
all 2002
imp 2003 89
all 2004
all 2005
+ 122 899
+ 17 499
= 2007 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
= 17 516
imp 2016 89
all 2017
imp 2018 89
imp 2019 520
imp 520 2019
imp 2021 89
imp 2020 2022
imp 2023 89
imp 2015 2024
imp 2024 2015
imp 2026 89
imp 2025 2027
imp 2028 89
all 2029
all 2030
* 5 784
s 2032
+ 2033 1
= 2034 1249
imp 2035 89
all 2036
imp 2037 89
+ 1254 2032
= 137 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2038 2044
imp 2045 89
imp 1204 2046
imp 1189 2047
all 2048
all 2049
= 406 1172
imp 2051 89
all 2052
imp 2053 89
+ 1177 122
= 17 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2054 2060
imp 2061 89
imp 2062 89
imp 2050 2063
imp 2064 89
imp 2065 89
imp 1905 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 236
all 2075
all 2076
imp 1970 1837
imp 2078 89
imp 2079 89
imp 1905 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
= 179 1205
imp 2089 89
all 2090
imp 2091 89
* 5 1210
s 2093
+ 2094 1
= 2095 1249
imp 2096 89
all 2097
imp 2098 89
+ 1254 2093
= 137 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 1204 2107
imp 2092 2108
all 2109
all 2110
* 386 5
s 2112
= 406 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 122
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 2111 2127
imp 2128 89
imp 2129 89
imp 1905 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
* 1 122
= 5 2139
imp 2140 89
imp 2138 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2088 2146
all 2147
all 2148
all 2149
+ 156 618
+ 445 621
= 2151 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 638 2159
all 2160
all 2161
all 2162
all 2163
= 51 516
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
+ 143 618
+ 652 621
= 2170 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 638
all 2179
all 2180
all 2181
all 2182
imp 638 2178
all 2184
all 2185
all 2186
all 2187
= 18 516
imp 2189 89
all 2190
imp 2191 89
imp 2192 2024
imp 2024 2192
imp 2194 89
imp 2193 2195
imp 2196 89
all 2197
all 2198
+ 5 51
= 2200 516
imp 2201 89
all 2202
imp 2203 89
imp 2204 890
imp 890 2204
imp 2206 89
imp 2205 2207
imp 2208 89
all 2209
+ 1083 158
+ 51 335
= 2211 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 283 2219
imp 204 2220
all 2221
all 2222
+ 17 618
+ 51 621
= 2224 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2019 2232
imp 2019 89
+ 137 621
= 2224 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2234 2242
imp 2243 89
imp 2233 2244
imp 2245 89
imp 1967 2246
all 2247
all 2248
imp 283 2249
imp 204 2250
all 2251
all 2252
imp 259 237
all 2254
imp 259 248
all 2256
= 227 784
imp 2258 89
all 2259
imp 2260 89
= 59 1205
imp 2262 89
all 2263
imp 2264 89
= 1 784
imp 237 2266
imp 2265 2267
all 2268
imp 2269 89
imp 2261 2270
imp 2271 89
= 385 226
imp 2273 89
= 385 291
* 1205 5
+ 122 2276
* 1205 1
+ 17 2278
= 2277 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
* 1210 5
+ 1083 2287
+ 1205 1219
= 2288 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
+ 51 2278
= 2277 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2299 2307
imp 2307 2299
imp 2309 89
imp 2308 2310
imp 2311 89
= 122 516
imp 2313 89
all 2314
imp 2315 89
imp 2299 2316
imp 2316 2299
imp 2318 89
imp 2317 2319
imp 2320 89
imp 2312 2321
imp 2286 2322
imp 2138 2323
imp 2275 2324
imp 2274 2325
imp 2272 2326
all 2327
all 2328
all 2329
all 2330
all 2331
all 2332
+ 122 122
s 2334
= 385 2335
= 787 385
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
= 179 1210
imp 2342 89
all 2343
imp 2344 89
* 5 1686
s 2346
+ 2347 1
= 2348 1249
imp 2349 89
all 2350
imp 2351 89
+ 1254 2346
= 137 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2352 2358
imp 2359 89
imp 1204 2360
imp 2345 2361
all 2362
all 2363
+ 386 1
* 1233 5
s 2366
= 2365 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 385
= 17 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 89
imp 2364 2381
imp 2382 89
imp 2383 89
imp 1905 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
= 1721 0
* 1686 178
= 1 2394
imp 2393 2395
v n11
= 279 2397
imp 2398 89
all 2399
imp 2400 89
= 7 2397
imp 2402 89
all 2403
imp 2404 89
* 2397 1
+ 2406 5
* 1721 291
= 2407 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2405 2413
imp 2414 89
imp 2401 2415
imp 2416 89
imp 2396 2417
imp 2418 89
s 1686
+ 2420 1
= 2421 5
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 1262
imp 2431 89
imp 2433 1276
imp 2434 89
imp 2432 2435
imp 2436 89
imp 1204 2437
imp 2345 2438
all 2439
all 2440
= 384 2367
imp 2442 89
all 2443
imp 2444 89
+ 2372 137
= 17 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
imp 2453 89
imp 2441 2454
imp 2455 89
imp 2456 89
imp 1185 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
+ 1210 1210
* 5 2466
s 2467
+ 2468 1
= 2469 1249
imp 2470 89
all 2471
imp 2472 89
+ 1254 2467
= 137 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
imp 1204 2481
imp 1647 2482
all 2483
all 2484
imp 2485 1766
imp 2486 89
imp 2487 89
imp 1905 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
+ 137 2276
= 2497 2279
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2496 2504
imp 2465 2505
imp 2392 2506
imp 2341 2507
imp 2336 2508
imp 2272 2509
all 2510
all 2511
all 2512
all 2513
all 2514
all 2515
+ 17 17
s 2517
= 137 2518
= 406 1686
imp 2520 89
all 2521
imp 2522 89
* 985 137
s 2524
= 7 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 5
= 385 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
= 2397 0
imp 2539 201
v n12
= 279 2541
imp 2542 89
all 2543
imp 2544 89
v n13
= 7 2546
imp 2547 89
all 2548
imp 2549 89
* 2541 5
+ 2551 1
* 383 2397
= 2552 2553
imp 2554 89
imp 2550 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2545 2560
imp 2561 89
imp 2540 2562
imp 2563 89
= 5 25
imp 2565 89
imp 2564 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2538 2571
imp 1469 2572
imp 2523 2573
all 2574
all 2575
all 2576
imp 2577 89
imp 2453 2578
imp 2579 89
imp 2580 89
imp 1185 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
= 406 2367
imp 2590 89
all 2591
imp 2592 89
+ 2372 122
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
imp 2601 89
imp 2441 2602
imp 2603 89
imp 2604 89
imp 1185 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 2015
imp 2589 2614
imp 2519 2615
imp 2341 2616
imp 2336 2617
imp 2272 2618
all 2619
all 2620
all 2621
all 2622
all 2623
all 2624
= 227 122
imp 2626 89
all 2627
imp 2628 89
imp 237 329
imp 1493 2630
all 2631
imp 2632 89
imp 2629 2633
imp 2634 89
+ 385 421
+ 0 572
= 2636 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 489 353
* 226 17
+ 2647 1
= 2648 122
imp 2649 89
imp 498 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 494 2655
imp 2656 89
imp 2646 2657
imp 2658 89
imp 1647 2108
all 2660
all 2661
imp 2662 1766
imp 2663 89
imp 2664 89
imp 1905 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
+ 1083 618
+ 784 621
= 2674 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
+ 51 572
= 581 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2685 2693
imp 2693 2685
imp 2695 89
imp 2694 2696
imp 2697 89
imp 2673 2698
imp 2659 2699
imp 2645 2700
imp 2635 2701
all 2702
all 2703
all 2704
all 2705
= 227 137
imp 2707 89
all 2708
imp 2709 89
= 1 137
imp 237 2711
imp 1380 2712
all 2713
imp 2714 89
imp 2710 2715
imp 2716 89
+ 784 618
+ 0 621
= 2718 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
+ 51 17
= 2728 122
imp 1372 2729
= 138 51
imp 2731 89
all 2732
imp 2733 89
imp 2734 328
imp 2735 89
imp 2730 2736
imp 2737 89
= 2648 137
imp 2739 89
imp 498 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 494 2745
imp 2746 89
imp 2646 2747
imp 2748 89
imp 1647 2361
all 2750
all 2751
imp 2752 1766
imp 2753 89
imp 2754 89
imp 1905 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2242 89
imp 2764 2232
imp 2763 2765
imp 2749 2766
imp 2738 2767
imp 2727 2768
imp 2717 2769
all 2770
all 2771
all 2772
all 2773
all 2774
imp 2775 89
imp 2706 2776
imp 2777 89
imp 2778 89
imp 1679 2779
imp 2780 89
= 227 385
imp 2782 89
all 2783
imp 2784 89
= 59 784
imp 2786 89
all 2787
imp 2788 89
= 1 385
imp 237 2790
imp 2789 2791
all 2792
imp 2793 89
imp 2785 2794
imp 2795 89
= 137 226
imp 2797 89
= 621 137
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 489 328
* 226 122
+ 2805 1
= 2806 385
imp 2807 89
imp 498 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 494 2813
imp 2814 89
imp 2804 2815
imp 2816 89
+ 5 5
s 2818
= 122 2819
= 406 1210
imp 2821 89
all 2822
imp 2823 89
imp 2393 201
= 7 2541
imp 2826 89
all 2827
imp 2828 89
* 2397 5
+ 2830 1
* 383 1721
= 2831 2832
imp 2833 89
imp 2829 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2401 2839
imp 2840 89
imp 2825 2841
imp 2842 89
imp 2843 2566
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2538 2848
imp 1469 2849
imp 2824 2850
all 2851
all 2852
all 2853
imp 2854 89
imp 2126 2855
imp 2856 89
imp 2857 89
imp 1185 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
+ 1083 2276
+ 784 2278
= 2867 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 520
imp 520 2878
imp 2880 89
imp 2879 2881
imp 2882 89
imp 2866 2883
imp 2820 2884
imp 2817 2885
imp 2803 2886
imp 2798 2887
imp 2796 2888
imp 2781 2889
imp 2625 2890
imp 2516 2891
all 2892
all 2893
all 2894
all 2895
all 2896
= 122 0
imp 489 2898
* 226 137
+ 2900 1
= 2901 784
imp 2902 89
imp 498 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 494 2908
imp 2909 89
imp 2899 2910
imp 2911 89
* 383 2541
= 2831 2913
imp 2914 89
imp 2829 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2401 2920
imp 2921 89
imp 2825 2922
imp 2923 89
imp 2924 2566
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2538 2929
imp 1469 2930
imp 2824 2931
all 2932
all 2933
all 2934
imp 2935 89
imp 2126 2936
imp 2937 89
imp 2938 89
imp 1185 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
= 8 445
imp 2948 89
imp 2947 2949
imp 2950 89
imp 2951 89
imp 2589 2952
imp 2953 89
imp 2954 89
imp 2817 2955
imp 2956 89
imp 2957 89
imp 2912 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 548 89
= 2901 1205
imp 2973 89
imp 498 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 494 2979
imp 2980 89
imp 2899 2981
imp 2982 89
= 2541 0
imp 2984 201
= 279 2546
imp 2986 89
all 2987
imp 2988 89
v n14
= 7 2990
imp 2991 89
all 2992
imp 2993 89
* 2546 5
+ 2995 1
= 2996 2553
imp 2997 89
imp 2994 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 2989 3003
imp 3004 89
imp 2985 3005
imp 3006 89
imp 3007 2566
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 2538 3012
imp 1469 3013
imp 2523 3014
all 3015
all 3016
all 3017
imp 3018 89
imp 2453 3019
imp 3020 89
imp 3021 89
imp 1185 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
* 383 2546
= 2831 3031
imp 3032 89
imp 2829 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 2401 3038
imp 3039 89
imp 2825 3040
imp 3041 89
imp 3042 2566
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 2538 3047
imp 1469 3048
imp 2824 3049
all 3050
all 3051
all 3052
imp 3053 89
imp 2126 3054
imp 3055 89
imp 3056 89
imp 1185 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 2949
imp 3066 89
imp 3067 89
imp 3030 3068
imp 3069 89
imp 3070 89
imp 2817 3071
imp 3072 89
imp 3073 89
imp 2983 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 2972 3088
imp 2635 3089
imp 2971 89
imp 273 3091
imp 244 3092
all 3093
hyp
spec 3094 5 3095
spec 3090 1 3096
mp 244 3097 3095
mp 273 3098 3095
= 2648 385
imp 3100 89
imp 498 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 494 3106
imp 3107 89
imp 2646 3108
imp 3109 89
= 1152 137
imp 3111 89
imp 498 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 494 3117
imp 3118 89
imp 1151 3119
imp 3120 89
= 69 516
imp 3122 89
all 3123
imp 3124 89
+ 1083 785
+ 1205 787
= 3126 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 2878 3137
imp 3137 2878
imp 3139 89
imp 3138 3140
imp 3141 89
imp 3125 3142
imp 3142 3125
imp 3144 89
imp 3143 3145
imp 3146 89
imp 3147 89
imp 3121 3148
imp 3149 89
imp 3150 89
imp 3110 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
= 2648 784
imp 3160 89
imp 498 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 494 3166
imp 3167 89
imp 2646 3168
imp 3169 89
= 1152 385
imp 3171 89
imp 498 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 494 3177
imp 3178 89
imp 1151 3179
imp 3180 89
+ 1210 2278
= 2867 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 2299 3192
imp 3192 2299
imp 3194 89
imp 3193 3195
imp 3196 89
imp 3125 3197
imp 3197 3125
imp 3199 89
imp 3198 3200
imp 3201 89
imp 3202 89
imp 3181 3203
imp 3204 89
imp 3205 89
imp 3170 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
= 2648 1205
imp 3215 89
imp 498 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 494 3221
imp 3222 89
imp 2646 3223
imp 3224 89
= 1152 784
imp 3226 89
imp 498 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 494 3232
imp 3233 89
imp 1151 3234
imp 3235 89
* 1686 5
+ 1083 3237
* 1686 1
+ 1210 3239
= 3238 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
+ 1686 1219
= 2288 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3250 3261
imp 3261 3250
imp 3263 89
imp 3262 3264
imp 3265 89
imp 3125 3266
imp 3266 3125
imp 3268 89
imp 3267 3269
imp 3270 89
imp 3271 89
imp 3236 3272
imp 3273 89
imp 3274 89
imp 3225 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
= 2648 1210
imp 3284 89
imp 498 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 494 3290
imp 3291 89
imp 2646 3292
imp 3293 89
= 1152 1205
imp 3295 89
imp 498 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 494 3301
imp 3302 89
imp 1151 3303
imp 3304 89
* 1721 5
+ 1083 3306
+ 1686 1730
= 3307 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
+ 1721 3239
= 3238 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3318 3329
imp 3329 3318
imp 3331 89
imp 3330 3332
imp 3333 89
imp 3125 3334
imp 3334 3125
imp 3336 89
imp 3335 3337
imp 3338 89
imp 3339 89
imp 3305 3340
imp 3341 89
imp 3342 89
imp 3294 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 489 748
* 226 385
+ 3353 1
= 3354 1205
imp 3355 89
imp 498 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 494 3361
imp 3362 89
imp 3352 3363
imp 3364 89
= 618 516
imp 3366 89
all 3367
imp 3368 89
imp 3369 3266
imp 3266 3369
imp 3371 89
imp 3370 3372
imp 3373 89
imp 3374 89
imp 3236 3375
imp 3376 89
imp 3377 89
imp 3365 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
spec 3349 122 3095
= 411 516
imp 3385 89
all 3386
imp 3387 89
imp 3388 3197
imp 3197 3388
imp 3390 89
imp 3389 3391
imp 3392 89
imp 3393 89
imp 2817 3394
imp 3395 89
imp 3396 89
imp 2912 3397
imp 3398 89
spec 3381 17 3095
mp 2912 3095 3095
mp 2817 3095 3095
imp 3192 520
imp 520 3192
imp 3404 89
imp 3403 3405
= 621 784
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
= 787 1205
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
+ 137 137
s 3417
= 784 3418
= 2552 3031
imp 3420 89
imp 2550 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 2545 3426
imp 3427 89
imp 2540 3428
imp 3429 89
imp 3430 2566
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 2538 3435
imp 1469 3436
imp 2523 3437
all 3438
all 3439
all 3440
imp 3441 89
imp 2601 3442
imp 3443 89
imp 3444 89
imp 1185 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3261 520
imp 520 3261
imp 3455 89
imp 3454 3456
imp 3457 89
imp 3453 3458
imp 3419 3459
imp 2912 3460
imp 3416 3461
imp 2274 3462
imp 2272 3463
imp 2781 3464
imp 2625 3465
imp 2516 3466
= 227 1205
imp 3468 89
all 3469
imp 3470 89
= 59 1210
imp 3472 89
all 3473
imp 3474 89
= 1 1205
imp 237 3476
imp 3475 3477
all 3478
imp 3479 89
imp 3471 3480
imp 3481 89
= 784 226
imp 3483 89
= 2278 1210
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
= 1205 2819
s 1205
* 3491 5
s 3492
= 406 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 122
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
= 406 1721
imp 3507 89
all 3508
imp 3509 89
* 383 2990
= 2996 3511
imp 3512 89
imp 2994 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 2989 3518
imp 3519 89
imp 2985 3520
imp 3521 89
imp 3522 2566
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 2538 3527
imp 1469 3528
imp 3510 3529
all 3530
all 3531
all 3532
imp 3533 89
imp 3506 3534
imp 3535 89
imp 3536 89
imp 1185 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3329 520
imp 520 3329
imp 3547 89
imp 3546 3548
imp 3549 89
imp 3545 3550
imp 3490 3551
imp 3365 3552
imp 3489 3553
imp 3484 3554
imp 3482 3555
imp 2781 3556
imp 2625 3557
imp 2516 3558
all 3559
= 227 1210
imp 3561 89
all 3562
imp 3563 89
= 59 1686
imp 3565 89
all 3566
imp 3567 89
= 1 1210
imp 237 3569
imp 3568 3570
all 3571
imp 3572 89
imp 3564 3573
imp 3574 89
= 1205 226
imp 3576 89
= 1219 1686
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
= 2806 1210
imp 3583 89
imp 498 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 494 3589
imp 3590 89
imp 2804 3591
imp 3592 89
= 1210 2819
= 2546 0
imp 3595 201
= 279 2990
imp 3597 89
all 3598
imp 3599 89
v n15
= 7 3601
imp 3602 89
all 3603
imp 3604 89
* 2990 5
+ 3606 1
* 383 3601
= 3607 3608
imp 3609 89
imp 3605 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3600 3615
imp 3616 89
imp 3596 3617
imp 3618 89
imp 3619 2566
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 2538 3624
imp 1469 3625
imp 2824 3626
all 3627
all 3628
all 3629
imp 3630 89
imp 2126 3631
imp 3632 89
imp 3633 89
imp 1185 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
+ 2397 1730
= 3307 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 520
imp 520 3653
imp 3655 89
imp 3654 3656
imp 3657 89
imp 3642 3658
imp 3594 3659
imp 3593 3660
imp 3582 3661
imp 3577 3662
imp 3575 3663
imp 2781 3664
imp 2625 3665
imp 2516 3666
all 3667
all 3668
= 227 1686
imp 3670 89
all 3671
imp 3672 89
= 59 1721
imp 3674 89
all 3675
imp 3676 89
= 1 1686
imp 237 3678
imp 3677 3679
all 3680
imp 3681 89
imp 3673 3682
imp 3683 89
= 1210 226
imp 3685 89
= 3239 137
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
= 2806 1686
imp 3692 89
imp 498 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 494 3698
imp 3699 89
imp 2804 3700
imp 3701 89
= 2990 0
imp 3703 201
= 279 3601
imp 3705 89
all 3706
imp 3707 89
v n16
= 7 3709
imp 3710 89
all 3711
imp 3712 89
* 3601 5
+ 3714 1
= 3715 2832
imp 3716 89
imp 3713 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3708 3722
imp 3723 89
imp 3704 3724
imp 3725 89
imp 3726 2566
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 2538 3731
imp 1469 3732
imp 2824 3733
all 3734
all 3735
all 3736
imp 3737 89
imp 2126 3738
imp 3739 89
imp 3740 89
imp 1185 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
+ 1083 2830
+ 784 2406
= 3750 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 520
imp 520 3761
imp 3763 89
imp 3762 3764
imp 3765 89
imp 3749 3766
imp 2820 3767
imp 3702 3768
imp 3691 3769
imp 3686 3770
imp 3684 3771
imp 2781 3772
imp 2625 3773
imp 2516 3774
all 3775
all 3776
all 3777
spec 2896 137 3095
spec 3778 385 3779
spec 3669 17 3780
spec 3560 122 3781
spec 3467 1 3782
mp 2516 3783 3095
mp 2625 3784 3095
mp 2781 3785 3095
mp 2796 3786 3095
mp 2798 3787 3095
mp 3411 3788 3095
mp 2817 3789 3095
mp 2336 3790 3095
mp 2947 3791 3095
mp 3404 3095 3095
intro 3793
intro 3794
mp 3406 3792 3795
intro 3796
dne 3797
= 145 516
imp 3799 89
all 3800
imp 3801 89
imp 2316 520
imp 520 2316
imp 3804 89
imp 3803 3805
imp 3806 89
imp 3802 3807
imp 3807 3802
imp 3809 89
imp 3808 3810
imp 3811 89
spec 2198 5 3095
spec 3812 1 3813
mp 2193 3095 3095
intro 3815
intro 3816
mp 2196 3814 3817
intro 3818
dne 3819
= 1 18
refl 8
law 3822
subst 3821 8 445 3095 3823
subst 520 445 8 3824 3095
mp 2192 3820 3825
mp 2020 3095 3095
intro 3827
intro 3828
mp 2023 3826 3829
intro 3830
dne 3831
imp 2299 2019
imp 2019 2299
imp 3834 89
imp 3833 3835
= 2278 784
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
= 2996 2913
imp 3842 89
imp 2994 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 2989 3848
imp 3849 89
imp 2985 3850
imp 3851 89
imp 3852 2566
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 2538 3857
imp 1469 3858
imp 3510 3859
all 3860
all 3861
all 3862
imp 3863 89
imp 3506 3864
imp 3865 89
imp 3866 89
imp 1185 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3250 520
imp 520 3250
imp 3877 89
imp 3876 3878
imp 3879 89
imp 3875 3880
imp 2336 3881
imp 3365 3882
imp 3841 3883
imp 3484 3884
imp 3482 3885
imp 2781 3886
imp 2625 3887
imp 2516 3888
= 1219 1205
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 489 1778
* 226 784
+ 3896 1
= 3897 1210
imp 3898 89
imp 498 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 494 3904
imp 3905 89
imp 3895 3906
imp 3907 89
= 784 2819
* 1744 5
s 3910
= 406 3911
imp 3912 89
all 3913
imp 3914 89
* 1 3911
+ 3916 122
= 17 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3915 3922
imp 3923 89
= 406 2397
imp 3925 89
all 3926
imp 3927 89
= 3607 3031
imp 3929 89
imp 3605 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3600 3935
imp 3936 89
imp 3596 3937
imp 3938 89
imp 3939 2566
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 2538 3944
imp 1469 3945
imp 3928 3946
all 3947
all 3948
all 3949
imp 3950 89
imp 3924 3951
imp 3952 89
imp 3953 89
imp 1185 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3318 520
imp 520 3318
imp 3964 89
imp 3963 3965
imp 3966 89
imp 3962 3967
imp 3909 3968
imp 3908 3969
imp 3894 3970
imp 3577 3971
imp 3575 3972
imp 2781 3973
imp 2625 3974
imp 2516 3975
all 3976
= 3239 1210
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
= 3715 3511
imp 3983 89
imp 3713 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3708 3989
imp 3990 89
imp 3704 3991
imp 3992 89
imp 3993 2566
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 2538 3998
imp 1469 3999
imp 2824 4000
all 4001
all 4002
all 4003
imp 4004 89
imp 2126 4005
imp 4006 89
imp 4007 89
imp 1185 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
+ 1721 2406
= 3750 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 520
imp 520 4027
imp 4029 89
imp 4028 4030
imp 4031 89
imp 4016 4032
imp 3490 4033
imp 3702 4034
imp 3982 4035
imp 3686 4036
imp 3684 4037
imp 2781 4038
imp 2625 4039
imp 2516 4040
all 4041
all 4042
= 227 1721
imp 4044 89
all 4045
imp 4046 89
= 59 2397
imp 4048 89
all 4049
imp 4050 89
= 1 1721
imp 237 4052
imp 4051 4053
all 4054
imp 4055 89
imp 4047 4056
imp 4057 89
= 1686 226
imp 4059 89
= 1730 137
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
= 2806 1721
imp 4066 89
imp 498 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 494 4072
imp 4073 89
imp 2804 4074
imp 4075 89
= 3601 0
imp 4077 201
= 279 3709
imp 4079 89
all 4080
imp 4081 89
v n17
= 7 4083
imp 4084 89
all 4085
imp 4086 89
* 3709 5
+ 4088 1
= 4089 2832
imp 4090 89
imp 4087 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4082 4096
imp 4097 89
imp 4078 4098
imp 4099 89
imp 4100 2566
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 2538 4105
imp 1469 4106
imp 2824 4107
all 4108
all 4109
all 4110
imp 4111 89
imp 2126 4112
imp 4113 89
imp 4114 89
imp 1185 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
+ 1083 2551
* 2541 1
+ 784 4125
= 4124 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 520
imp 520 4136
imp 4138 89
imp 4137 4139
imp 4140 89
imp 4123 4141
imp 2820 4142
imp 4076 4143
imp 4065 4144
imp 4060 4145
imp 4058 4146
imp 2781 4147
imp 2625 4148
imp 2516 4149
all 4150
all 4151
all 4152
spec 2896 385 3095
spec 4153 137 4154
spec 4043 122 4155
spec 3977 17 4156
spec 3889 5 4157
mp 2516 4158 3095
mp 2625 4159 3095
mp 2781 4160 3095
mp 2272 4161 3095
mp 2274 4162 3095
mp 2341 4163 3095
mp 2912 4164 3095
mp 2519 4165 3095
mp 2589 4166 3095
mp 3833 3095 3095
intro 4168
intro 4169
mp 3836 4167 4170
intro 4171
dne 4172
mp 2299 4173 3095
mp 2019 3832 4174
mp 520 3798 4175
intro 4176
mp 3193 3095 4177
mp 3834 3095 3095
intro 4179
intro 4180
mp 3836 4167 4181
intro 4182
dne 4183
mp 2021 3095 3095
intro 4185
intro 4186
mp 2023 3826 4187
intro 4188
dne 4189
mp 3403 3095 3095
intro 4191
intro 4192
mp 3406 3792 4193
intro 4194
dne 4195
mp 3192 4196 3095
mp 520 4190 4197
mp 2019 4184 4198
intro 4199
mp 3194 4178 4200
intro 4201
intro 4202
mp 3389 3095 4203
mp 2194 3095 3095
intro 4205
intro 4206
mp 2196 3814 4207
intro 4208
dne 4209
mp 3193 3095 3095
intro 4211
intro 4212
mp 3196 3095 4213
intro 4214
dne 4215
mp 2019 4184 3095
mp 2299 4216 4217
mp 3192 4196 4218
intro 4219
mp 2020 3095 4220
mp 3194 3095 3095
intro 4222
intro 4223
mp 3196 3095 4224
intro 4225
dne 4226
mp 520 3798 3095
mp 3192 4227 4228
mp 2299 4173 4229
intro 4230
mp 2021 4221 4231
intro 4232
mp 2024 4210 4233
subst 520 8 445 3095 4234
intro 4235
mp 3390 4204 4236
intro 4237
mp 3393 3402 4238
intro 4239
mp 3396 3401 4240
intro 4241
mp 3399 3400 4242
intro 4243
mp 3383 3384 4244
intro 4245
intro 4246
= 385 1164
imp 3236 4248
imp 2274 4249
imp 2272 4250
spec 1169 137 3095
spec 4251 17 4252
mp 2796 4253 3095
mp 2798 4254 3095
mp 2817 4255 3095
mp 2519 4247 4256
intro 4257
= 784 1164
imp 3305 4259
imp 3484 4260
imp 3482 4261
spec 1169 385 3095
spec 4262 122 4263
mp 2272 4264 3095
mp 2274 4265 3095
mp 2912 4266 3095
mp 2336 4258 4267
intro 4268
mp 2948 3095 3095
intro 4270
intro 4271
mp 2950 3095 4272
intro 4273
dne 4274
mp 2948 4269 4275
intro 4276
mp 2947 3095 3095
intro 4278
intro 4279
mp 2950 3095 4280
intro 4281
dne 4282
mp 2947 4277 4283
intro 4284
mp 2951 3095 3095
intro 4286
intro 4287
mp 2953 3095 4288
intro 4289
dne 4290
mp 2951 4285 4291
intro 4292
mp 2589 3095 3095
intro 4294
intro 4295
mp 2953 3095 4296
intro 4297
dne 4298
mp 2589 4293 4299
intro 4300
mp 2954 3095 3095
intro 4302
intro 4303
mp 2956 3095 4304
intro 4305
dne 4306
mp 2954 4301 4307
intro 4308
intro 3402
intro 4310
mp 2956 3095 4311
intro 4312
dne 4313
mp 2817 4309 4314
intro 4315
mp 2957 3095 3095
intro 4317
intro 4318
mp 2959 3095 4319
intro 4320
dne 4321
mp 2957 4316 4322
intro 4323
intro 3401
intro 4325
mp 2959 3095 4326
intro 4327
dne 4328
mp 2912 4324 4329
intro 4330
mp 2960 4331 3095
mp 3351 3095 4332
intro 4333
gen 4334
mp 2962 3095 4335
intro 4336
dne 4337
mp 3283 3095 4338
intro 4339
gen 4340
mp 2965 3095 4341
intro 4342
dne 4343
mp 3214 3095 4344
intro 4345
gen 4346
mp 2968 3095 4347
intro 4348
dne 4349
mp 3159 3095 4350
intro 4351
gen 4352
mp 2971 3099 4353
intro 4354
dne 4355
intro 4356
spec 277 1 3095
spec 276 5 4358
mp 259 4359 3095
mp 244 4360 3095
refl 1
law 4362
subst 253 1 5 3095 4363
mp 114 3095 4364
intro 4365
mp 1047 4361 4366
mp 1106 4357 4367
intro 4368
imp 429 2972
imp 259 4370
imp 2635 4371
spec 277 5 3095
spec 4372 1 4373
mp 244 4374 3095
mp 259 4375 3095
mp 197 4376 3095
mp 273 4369 4377
intro 4378
intro 4379
intro 4380
intro 4381
intro 4382
gen 4383
gen 4384
intro 4385
intro 4386
intro 4387
intro 4388
intro 4389
imp 2613 89
all 4391
* 1721 178
= 1 4393
imp 2539 4394
+ 4125 5
* 2397 291
= 4396 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 2829 4402
imp 4403 89
imp 2545 4404
imp 4405 89
imp 4395 4406
imp 4407 89
s 1721
+ 4409 1
= 4410 5
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 1262
imp 4420 89
imp 4422 1276
imp 4423 89
imp 4421 4424
imp 4425 89
imp 1204 4426
imp 1647 4427
all 4428
all 4429
imp 4430 1766
imp 4431 89
imp 4432 89
imp 1185 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
* 2397 178
= 1 4445
imp 2984 4446
* 2546 1
+ 4448 5
* 2541 291
= 4449 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 2550 4455
imp 4456 89
imp 2989 4457
imp 4458 89
imp 4447 4459
imp 4460 89
imp 4461 1750
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 1262
imp 4466 89
imp 4468 1276
imp 4469 89
imp 4467 4470
imp 4471 89
imp 1204 4472
imp 1647 4473
all 4474
all 4475
imp 4476 1766
imp 4477 89
imp 4478 89
imp 1185 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
all 4490
imp 3595 1719
* 2990 1
+ 4493 5
= 4494 1732
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 2994 4499
imp 4500 89
imp 3600 4501
imp 4502 89
imp 4492 4503
imp 4504 89
imp 4505 1750
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 1262
imp 4510 89
imp 4512 1276
imp 4513 89
imp 4511 4514
imp 4515 89
imp 1204 4516
imp 1647 4517
all 4518
all 4519
imp 4520 1766
imp 4521 89
imp 4522 89
imp 1185 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
all 4534
all 4535
spec 1892 137 3095
spec 4536 122 4537
spec 4491 17 4538
spec 4444 17 4539
imp 3836 89
= 179 1686
imp 4542 89
all 4543
imp 4544 89
* 5 1721
s 4546
+ 4547 1
= 4548 1249
imp 4549 89
all 4550
imp 4551 89
+ 1254 4546
= 137 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4552 4558
imp 4559 89
imp 1204 4560
imp 4545 4561
all 4562
all 4563
imp 3506 89
imp 4564 4565
imp 4566 89
imp 4567 89
imp 1905 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
* 5 2397
s 4579
+ 4580 1
= 4581 1249
imp 4582 89
all 4583
imp 4584 89
+ 1254 4579
= 137 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4585 4591
imp 4592 89
imp 1204 4593
imp 1647 4594
all 4595
all 4596
imp 4597 1766
imp 4598 89
imp 4599 89
imp 1905 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
spec 2005 137 3095
spec 4611 122 4612
imp 3250 2316
imp 2316 3250
imp 4615 89
imp 4614 4616
imp 4617 89
+ 1721 1721
* 5 4619
s 4620
+ 4621 1
= 4622 1249
imp 4623 89
all 4624
imp 4625 89
+ 1254 4620
= 137 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 1204 4634
imp 2092 4635
all 4636
all 4637
imp 4638 2127
imp 4639 89
imp 4640 89
imp 1905 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
+ 2397 2397
* 5 4652
s 4653
+ 4654 1
= 4655 1249
imp 4656 89
all 4657
imp 4658 89
+ 1254 4653
= 137 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4659 4665
imp 4666 89
imp 1204 4667
imp 1647 4668
all 4669
all 4670
imp 4671 1766
imp 4672 89
imp 4673 89
imp 1905 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
spec 2005 3417 3095
spec 4685 5 4686
= 137 516
imp 4688 89
all 4689
imp 4690 89
imp 3318 4691
imp 4691 3318
imp 4693 89
imp 4692 4694
imp 4695 89
imp 4691 2316
imp 2316 4691
imp 4698 89
imp 4697 4699
+ 385 899
+ 137 499
= 4701 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4700 89
imp 4709 4710
imp 4710 4709
imp 4712 89
imp 4711 4713
+ 784 899
= 4715 2008
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
= 385 516
imp 4723 89
all 4724
imp 4725 89
imp 4726 520
imp 520 4726
imp 4728 89
imp 4727 4729
imp 4730 89
imp 4722 4731
imp 4731 4722
imp 4733 89
imp 4732 4734
imp 4735 89
spec 2030 122 3095
spec 4736 17 4737
mp 4711 3095 3095
intro 4739
intro 4740
mp 4714 4738 4741
intro 4742
dne 4743
= 179 1721
imp 4745 89
all 4746
imp 4747 89
s 2397
+ 4749 1
= 4750 5
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4461 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 1262
imp 4760 89
imp 4762 1276
imp 4763 89
imp 4761 4764
imp 4765 89
imp 1204 4766
imp 4748 4767
all 4768
all 4769
= 2365 3911
imp 4771 89
all 4772
imp 4773 89
+ 3916 385
= 17 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
imp 4782 89
imp 4770 4783
imp 4784 89
imp 4785 89
imp 1185 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
= 1234 3911
imp 4795 89
all 4796
imp 4797 89
+ 3916 784
= 17 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4798 4804
imp 4805 89
imp 4806 3951
imp 4807 89
imp 4808 89
imp 1185 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
+ 385 385
s 4818
= 1205 4819
+ 784 784
s 4821
= 1210 4822
+ 3491 1
* 2420 5
s 4825
= 4824 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 1205
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
= 406 2541
imp 4840 89
all 4841
imp 4842 89
imp 4843 4000
all 4844
all 4845
all 4846
imp 4847 89
imp 4839 4848
imp 4849 89
imp 4850 89
imp 1185 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
= 179 2397
imp 4860 89
all 4861
imp 4862 89
* 2541 178
= 1 4864
imp 3595 4865
* 2546 291
= 4494 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 2994 4872
imp 4873 89
imp 3600 4874
imp 4875 89
imp 4866 4876
imp 4877 89
s 2541
+ 4879 1
= 4880 5
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4878 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 1262
imp 4890 89
imp 4892 1276
imp 4893 89
imp 4891 4894
imp 4895 89
imp 1204 4896
imp 4863 4897
all 4898
all 4899
= 406 4826
imp 4901 89
all 4902
imp 4903 89
+ 4831 122
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4904 4910
imp 4911 89
imp 4912 89
imp 4900 4913
imp 4914 89
imp 4915 89
imp 1185 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 4722
imp 4859 4925
imp 4820 4926
imp 3982 4927
imp 4823 4928
imp 3684 4929
+ 1205 1205
s 4931
= 1686 4932
= 1730 1686
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
* 4409 5
s 4939
= 384 4940
imp 4941 89
all 4942
imp 4943 89
* 1 4940
+ 4945 137
= 17 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4944 4951
imp 4952 89
= 406 2546
imp 4954 89
all 4955
imp 4956 89
= 4089 3608
imp 4958 89
imp 4087 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4082 4964
imp 4965 89
imp 4078 4966
imp 4967 89
imp 4968 2566
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 2538 4973
imp 1469 4974
imp 4957 4975
all 4976
all 4977
all 4978
imp 4979 89
imp 4953 4980
imp 4981 89
imp 4982 89
imp 1185 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
= 179 2541
imp 4992 89
all 4993
imp 4994 89
* 2546 178
= 1 4996
imp 3703 4997
* 3601 1
+ 4999 5
* 2990 291
= 5000 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 3605 5006
imp 5007 89
imp 3708 5008
imp 5009 89
imp 4998 5010
imp 5011 89
s 2546
+ 5013 1
= 5014 5
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5012 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 1262
imp 5024 89
imp 5026 1276
imp 5027 89
imp 5025 5028
imp 5029 89
imp 1204 5030
imp 4995 5031
all 5032
all 5033
= 406 4940
imp 5035 89
all 5036
imp 5037 89
+ 4945 122
= 17 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 5038 5044
imp 5045 89
imp 5046 89
imp 5034 5047
imp 5048 89
imp 5049 89
imp 1185 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 2015
imp 4991 5059
imp 4823 5060
imp 4938 5061
imp 4933 5062
imp 4058 5063
all 5064
= 227 2397
imp 5066 89
all 5067
imp 5068 89
= 59 2541
imp 5070 89
all 5071
imp 5072 89
= 1 2397
imp 237 5074
imp 5073 5075
all 5076
imp 5077 89
imp 5069 5078
imp 5079 89
s 2466
= 1721 5081
= 2406 1721
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
= 1686 2518
* 4749 5
s 5089
= 384 5090
imp 5091 89
all 5092
imp 5093 89
* 1 5090
+ 5095 137
= 17 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5094 5101
imp 5102 89
= 406 2990
imp 5104 89
all 5105
imp 5106 89
= 3709 0
imp 5108 201
= 279 4083
imp 5110 89
all 5111
imp 5112 89
v n18
= 7 5114
imp 5115 89
all 5116
imp 5117 89
* 4083 5
+ 5119 1
* 383 3709
= 5120 5121
imp 5122 89
imp 5118 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5113 5128
imp 5129 89
imp 5109 5130
imp 5131 89
imp 5132 2566
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 2538 5137
imp 1469 5138
imp 5107 5139
all 5140
all 5141
all 5142
imp 5143 89
imp 5103 5144
imp 5145 89
imp 5146 89
imp 1185 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
= 179 2546
imp 5156 89
all 5157
imp 5158 89
* 2990 178
= 1 5160
imp 4077 5161
* 3709 1
+ 5163 5
* 3601 291
= 5164 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 3713 5170
imp 5171 89
imp 4082 5172
imp 5173 89
imp 5162 5174
imp 5175 89
s 2990
+ 5177 1
= 5178 5
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5176 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 1262
imp 5188 89
imp 5190 1276
imp 5191 89
imp 5189 5192
imp 5193 89
imp 1204 5194
imp 5159 5195
all 5196
all 5197
= 406 5090
imp 5199 89
all 5200
imp 5201 89
+ 5095 122
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
imp 5198 5211
imp 5212 89
imp 5213 89
imp 1185 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 2015
imp 5155 5223
imp 5088 5224
imp 5087 5225
imp 5082 5226
imp 5080 5227
all 5228
all 5229
= 227 2541
imp 5231 89
all 5232
imp 5233 89
= 59 2546
imp 5235 89
all 5236
imp 5237 89
= 1 2541
imp 237 5239
imp 5238 5240
all 5241
imp 5242 89
imp 5234 5243
imp 5244 89
= 2397 2335
= 4125 2397
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
= 1721 2518
= 4083 0
imp 5253 201
= 279 5114
imp 5255 89
all 5256
imp 5257 89
v n19
= 7 5259
imp 5260 89
all 5261
imp 5262 89
* 5114 5
+ 5264 1
* 383 4083
= 5265 5266
imp 5267 89
imp 5263 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5258 5273
imp 5274 89
imp 5254 5275
imp 5276 89
imp 5277 2566
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 2538 5282
imp 1469 5283
imp 2523 5284
all 5285
all 5286
all 5287
imp 5288 89
imp 2453 5289
imp 5290 89
imp 5291 89
imp 1185 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
* 3601 178
= 1 5301
imp 5108 5302
* 4083 1
+ 5304 5
* 3709 291
= 5305 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 4087 5311
imp 5312 89
imp 5113 5313
imp 5314 89
imp 5303 5315
imp 5316 89
imp 5317 2426
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 1262
imp 5322 89
imp 5324 1276
imp 5325 89
imp 5323 5326
imp 5327 89
imp 1204 5328
imp 2345 5329
all 5330
all 5331
imp 5332 2602
imp 5333 89
imp 5334 89
imp 1185 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 2015
imp 5300 5344
imp 5252 5345
imp 5251 5346
imp 5246 5347
imp 5245 5348
all 5349
all 5350
all 5351
= 227 2546
imp 5353 89
all 5354
imp 5355 89
= 59 2990
imp 5357 89
all 5358
imp 5359 89
= 1 2546
imp 237 5361
imp 5360 5362
all 5363
imp 5364 89
imp 5356 5365
imp 5366 89
= 2541 2335
= 4448 385
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
= 5114 0
imp 5374 201
= 279 5259
imp 5376 89
all 5377
imp 5378 89
v n20
= 7 5380
imp 5381 89
all 5382
imp 5383 89
* 5259 5
+ 5385 1
= 5386 2553
imp 5387 89
imp 5384 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5379 5393
imp 5394 89
imp 5375 5395
imp 5396 89
imp 5397 2566
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 2538 5402
imp 1469 5403
imp 2523 5404
all 5405
all 5406
all 5407
imp 5408 89
imp 2453 5409
imp 5410 89
imp 5411 89
imp 1185 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5253 2395
* 5114 1
+ 5422 5
= 5423 2408
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5118 5428
imp 5429 89
imp 5258 5430
imp 5431 89
imp 5421 5432
imp 5433 89
imp 5434 2426
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 1262
imp 5439 89
imp 5441 1276
imp 5442 89
imp 5440 5443
imp 5444 89
imp 1204 5445
imp 2345 5446
all 5447
all 5448
imp 5449 2602
imp 5450 89
imp 5451 89
imp 1185 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 2015
imp 5420 5461
imp 2519 5462
imp 5373 5463
imp 5368 5464
imp 5367 5465
all 5466
all 5467
all 5468
all 5469
spec 2624 1205 3095
spec 5470 784 5471
spec 5352 385 5472
spec 5230 137 5473
spec 5065 122 5474
spec 4930 17 5475
mp 3575 5476 3095
mp 4820 5477 3095
mp 3894 5478 3095
mp 3419 5479 3095
mp 4817 5480 3095
mp 4794 5481 3095
mp 4709 4744 5482
mp 4698 3095 3095
intro 5484
intro 5485
mp 4700 5483 5486
intro 5487
dne 5488
imp 3318 2316
imp 2316 3318
imp 5491 89
imp 5490 5492
+ 122 3237
+ 51 3239
= 5494 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 3318 5502
imp 5502 3318
imp 5504 89
imp 5503 5505
imp 5506 89
+ 17 3239
= 5494 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 2345 4668
all 5516
all 5517
imp 5518 2602
imp 5519 89
imp 5520 89
imp 1905 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
+ 137 3306
+ 17 1730
= 5530 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
+ 51 1730
= 5530 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 4027 5546
imp 5546 4027
imp 5548 89
imp 5547 5549
imp 5550 89
imp 4027 4691
imp 4691 4027
imp 5553 89
imp 5552 5554
imp 5555 89
imp 5551 5556
imp 5538 5557
imp 5529 5558
imp 4823 5559
imp 3686 5560
imp 3684 5561
+ 2541 2541
* 5 5563
s 5564
+ 5565 1
= 5566 1249
imp 5567 89
all 5568
imp 5569 89
+ 1254 5564
= 137 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
imp 1204 5578
imp 4545 5579
all 5580
all 5581
imp 5582 4565
imp 5583 89
imp 5584 89
imp 1905 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
+ 122 2830
+ 17 2406
= 5594 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
+ 2397 4125
= 4124 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
+ 51 2406
= 5594 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5613 5621
imp 5621 5613
imp 5623 89
imp 5622 5624
imp 5625 89
imp 5613 4726
imp 4726 5613
imp 5628 89
imp 5627 5629
imp 5630 89
imp 5626 5631
imp 5602 5632
imp 5593 5633
imp 4933 5634
imp 4060 5635
imp 4058 5636
all 5637
= 1721 226
imp 5639 89
+ 2546 2546
* 5 5641
s 5642
+ 5643 1
= 5644 1249
imp 5645 89
all 5646
imp 5647 89
+ 1254 5642
= 137 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5648 5654
imp 5655 89
imp 1204 5656
imp 2092 5657
all 5658
all 5659
imp 5660 2127
imp 5661 89
imp 5662 89
imp 1905 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
+ 122 2551
+ 17 4125
= 5672 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
+ 1083 2995
+ 2541 4448
= 5681 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
+ 51 4125
= 5672 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5692 5700
imp 5700 5692
imp 5702 89
imp 5701 5703
imp 5704 89
imp 5692 2316
imp 2316 5692
imp 5707 89
imp 5706 5708
imp 5709 89
imp 5705 5710
imp 5680 5711
imp 5671 5712
imp 5082 5713
imp 5640 5714
imp 5080 5715
all 5716
all 5717
= 2397 226
imp 5719 89
= 2397 291
+ 122 2995
+ 17 4448
= 5722 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
+ 1083 3606
+ 2546 4493
= 5731 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
+ 51 4448
= 5722 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5742 5750
imp 5750 5742
imp 5752 89
imp 5751 5753
imp 5754 89
imp 5742 2316
imp 2316 5742
imp 5757 89
imp 5756 5758
imp 5759 89
imp 5755 5760
imp 5730 5761
imp 2138 5762
imp 5721 5763
imp 5720 5764
imp 5245 5765
all 5766
all 5767
all 5768
= 2541 226
imp 5770 89
= 2541 291
+ 122 3606
+ 17 4493
= 5773 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
+ 1083 3714
+ 1205 4999
= 5782 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
+ 51 4493
= 5773 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5793 5801
imp 5801 5793
imp 5803 89
imp 5802 5804
imp 5805 89
imp 5793 2316
imp 2316 5793
imp 5808 89
imp 5807 5809
imp 5810 89
imp 5806 5811
imp 5781 5812
imp 2138 5813
imp 5772 5814
imp 5771 5815
imp 5367 5816
all 5817
all 5818
all 5819
all 5820
spec 2332 1205 3095
spec 5821 784 5822
spec 5769 4818 5823
spec 5718 17 5824
spec 5638 5 5825
spec 5562 1 5826
mp 3575 5827 3095
mp 3577 5828 3095
mp 4820 5829 3095
mp 4649 5830 3095
imp 4748 4594
all 5832
all 5833
= 384 3911
imp 5835 89
all 5836
imp 5837 89
+ 3916 137
= 17 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
imp 5846 89
imp 5834 5847
imp 5848 89
imp 5849 89
imp 1905 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
* 5 2541
s 5859
+ 5860 1
= 5861 1249
imp 5862 89
all 5863
imp 5864 89
+ 1254 5859
= 137 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5865 5871
imp 5872 89
imp 1204 5873
imp 4863 5874
all 5875
all 5876
= 2365 4826
imp 5878 89
all 5879
imp 5880 89
+ 4831 385
= 17 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5881 5887
imp 5888 89
imp 5889 89
imp 5877 5890
imp 5891 89
imp 5892 89
imp 1905 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
= 1234 4826
imp 5902 89
all 5903
imp 5904 89
+ 4831 784
= 17 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 5913 89
imp 4900 5914
imp 5915 89
imp 5916 89
imp 1185 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5529 5538
imp 5925 5926
imp 5901 5927
imp 3982 5928
imp 4823 5929
imp 3684 5930
* 5 2546
s 5932
+ 5933 1
= 5934 1249
imp 5935 89
all 5936
imp 5937 89
+ 1254 5932
= 137 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5938 5944
imp 5945 89
imp 1204 5946
imp 4995 5947
all 5948
all 5949
= 1234 4940
imp 5951 89
all 5952
imp 5953 89
+ 4945 784
= 17 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 89
imp 5950 5963
imp 5964 89
imp 5965 89
imp 1905 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 4953 89
imp 5034 5975
imp 5976 89
imp 5977 89
imp 1185 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 1647 5579
all 5987
all 5988
imp 5989 1766
imp 5990 89
imp 5991 89
imp 1905 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
+ 385 2830
= 6001 5595
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6000 6008
imp 5986 6009
imp 5974 6010
imp 4938 6011
imp 4933 6012
imp 4058 6013
all 6014
* 5 2990
s 6016
+ 6017 1
= 6018 1249
imp 6019 89
all 6020
imp 6021 89
+ 1254 6016
= 137 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 1204 6030
imp 5159 6031
all 6032
all 6033
= 2365 5090
imp 6035 89
all 6036
imp 6037 89
+ 5095 385
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
imp 6046 89
imp 6034 6047
imp 6048 89
imp 6049 89
imp 1905 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 5103 89
imp 5198 6059
imp 6060 89
imp 6061 89
imp 1185 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 1647 5657
all 6071
all 6072
imp 6073 1766
imp 6074 89
imp 6075 89
imp 1905 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
+ 137 2551
= 6085 5673
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6084 6092
imp 6070 6093
imp 6058 6094
imp 5087 6095
imp 5082 6096
imp 5080 6097
all 6098
all 6099
* 5 3601
s 6101
+ 6102 1
= 6103 1249
imp 6104 89
all 6105
imp 6106 89
+ 1254 6101
= 137 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6107 6113
imp 6114 89
imp 1204 6115
imp 2345 6116
all 6117
all 6118
imp 6119 2381
imp 6120 89
imp 6121 89
imp 1905 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 5332 2454
imp 6131 89
imp 6132 89
imp 1185 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
+ 137 2995
= 6142 5723
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 2496 6149
imp 6141 6150
imp 6130 6151
imp 5251 6152
imp 5246 6153
imp 5245 6154
all 6155
all 6156
all 6157
imp 5449 2454
imp 6159 89
imp 6160 89
imp 1185 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
+ 137 3606
= 6170 5774
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 2496 6177
imp 6169 6178
imp 2392 6179
imp 5373 6180
imp 5368 6181
imp 5367 6182
all 6183
all 6184
all 6185
all 6186
spec 2515 1205 3095
spec 6187 784 6188
spec 6158 385 6189
spec 6100 5 6190
spec 6015 17 6191
spec 5931 1 6192
mp 3575 6193 3095
mp 4820 6194 3095
mp 3894 6195 3095
mp 5858 6196 3095
mp 4794 6197 3095
mp 4649 6198 3095
mp 5515 5831 6199
+ 1210 3237
+ 0 3239
= 6201 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
+ 1686 3306
+ 0 1730
= 6211 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
= 784 0
imp 489 6221
* 226 1205
+ 6223 1
= 6224 1686
imp 6225 89
imp 498 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 494 6231
imp 6232 89
imp 6222 6233
imp 6234 89
imp 5877 4913
imp 6236 89
imp 6237 89
imp 1905 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
+ 17 3306
= 6247 5539
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 4027 6254
imp 6254 4027
imp 6256 89
imp 6255 6257
imp 6258 89
imp 6246 6259
imp 6235 6260
imp 6220 6261
imp 3684 6262
+ 1721 2830
+ 0 2406
= 6264 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
= 2648 1721
imp 6274 89
imp 498 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 494 6280
imp 6281 89
imp 2646 6282
imp 6283 89
imp 1647 5947
all 6285
all 6286
imp 6287 1766
imp 6288 89
imp 6289 89
imp 1905 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
+ 17 2830
= 6299 5614
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 5613 6306
imp 6306 5613
imp 6308 89
imp 6307 6309
imp 6310 89
imp 6298 6311
imp 6284 6312
imp 6273 6313
imp 4058 6314
all 6315
+ 2397 421
= 6317 2637
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 1647 6031
all 6326
all 6327
imp 6328 1766
imp 6329 89
imp 6330 89
imp 1905 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
+ 2541 621
= 2674 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 2693
imp 2693 6350
imp 6352 89
imp 6351 6353
imp 6354 89
imp 6339 6355
imp 2659 6356
imp 6325 6357
imp 2635 6358
all 6359
all 6360
mp 2778 3095 3095
intro 6362
intro 6363
mp 2780 3095 6364
intro 6365
dne 6366
mp 2706 3095 3095
intro 6368
intro 6369
mp 2777 6367 6370
intro 6371
dne 6372
spec 2705 784 6373
spec 6361 1205 6374
spec 6316 385 6375
spec 6263 5 6376
mp 3575 6377 3095
= 6247 6212
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
= 3239 5
imp 6386 89
all 6387
imp 6388 89
imp 6385 6389
spec 569 1205 3095
spec 6390 784 6391
mp 6209 6392 3095
mp 3893 3095 6393
intro 6394
mp 6210 6378 6395
mp 3908 6396 3095
mp 5858 6397 3095
mp 5507 6200 6398
mp 5490 3095 3095
intro 6400
intro 6401
mp 5493 6399 6402
intro 6403
dne 6404
mp 3318 6405 3095
mp 2316 5489 6406
intro 6407
mp 4692 3095 6408
mp 5491 3095 3095
intro 6410
intro 6411
mp 5493 6399 6412
intro 6413
dne 6414
mp 4697 3095 3095
intro 6416
intro 6417
mp 4700 5483 6418
intro 6419
dne 6420
mp 4691 6421 3095
mp 2316 6415 6422
intro 6423
mp 4693 6409 6424
intro 6425
mp 4696 3095 6426
intro 6427
gen 6428
mp 4651 4687 6429
intro 6430
dne 6431
mp 4618 3095 6432
intro 6433
gen 6434
mp 4578 4613 6435
intro 6436
dne 6437
mp 4541 3095 6438
intro 6439
gen 6440
mp 4392 4540 6441
intro 6442
dne 6443
intro 6444
mp 2519 6445 4256
intro 6446
intro 6447
intro 6448
intro 6449
intro 6450
intro 6451
intro 6452
intro 6453
intro 6454
gen 6455
gen 6456
gen 6457
gen 6458
gen 6459
mp 2897 4390 6460
intro 6461
= 122 51
= 784 1
= 203 226
refl 122
law 6466
subst 2711 122 51 3095 6467
refl 226
law 6469
subst 6465 51 122 6468 6470
subst 6464 291 226 6471 3095
mp 2273 3095 6472
intro 6473
= 384 784
imp 6475 89
all 6476
imp 6477 89
+ 385 2276
= 6479 2300
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
+ 784 2287
+ 17 1219
= 6487 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
= 2365 1205
imp 6496 89
all 6497
imp 6498 89
= 7 1205
imp 6500 89
all 6501
imp 6502 89
= 137 1
imp 6503 6504
imp 6499 6505
imp 6495 6506
imp 1218 114
imp 2345 6508
imp 5515 6509
all 6510
spec 697 385 3095
spec 6511 122 6512
spec 6507 51 6513
+ 17 2276
= 6515 2300
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
= 6479 2279
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
+ 122 1219
= 6487 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
+ 122 2287
= 6538 6488
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 6495
imp 6537 6546
+ 1205 3237
+ 122 3239
= 6548 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
= 6548 5508
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 5515 6563
imp 6556 6564
all 6565
+ 122 1730
= 5530 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
+ 122 3306
= 6575 5531
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 5538
imp 6574 6583
all 6584
all 6585
spec 719 385 3095
spec 6586 122 6587
spec 6566 1 6588
spec 6547 51 6589
+ 385 2278
= 6515 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
+ 17 2287
= 6599 6530
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6545 6606
+ 17 3237
= 6608 6549
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 5515 6615
all 6616
spec 592 385 3095
spec 6617 1 6618
spec 6607 122 6619
imp 2316 89
imp 2316 6522
imp 6621 6598
imp 6623 89
imp 6622 6624
imp 2364 2602
imp 6626 89
imp 6627 89
imp 1905 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
+ 51 1219
= 6599 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 4691 6644
imp 4691 89
+ 784 1219
= 6599 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6646 6654
imp 6655 89
imp 6645 6656
imp 6657 89
imp 6636 6658
imp 1647 4561
all 6660
all 6661
imp 6662 1766
imp 6663 89
imp 6664 89
imp 1905 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
= 6608 5495
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 2019 6680
+ 1205 3239
= 6608 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 2234 6689
imp 6690 89
imp 6681 6691
imp 6692 89
imp 6673 6693
all 6694
= 784 203
imp 2019 6254
+ 137 1730
= 6247 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 2234 6705
imp 6706 89
imp 6697 6707
imp 6708 89
imp 1967 6709
all 6710
all 6711
imp 283 6712
imp 6696 6713
spec 2252 385 3095
spec 6714 122 6715
mp 2275 6716 3095
= 0 122
imp 6718 89
= 2 137
imp 6720 89
all 6721
imp 6722 89
= 0 1
imp 6724 89
imp 6725 283
imp 107 6726
spec 220 0 3095
spec 6727 122 6728
spec 107 122 3095
mp 6723 6729 6730
= 385 51
spec 2254 385 3095
mp 2272 6733 3095
= 203 51
subst 2711 122 0 3095 6467
refl 51
law 6737
subst 6735 0 122 6736 6738
subst 6464 291 51 6739 3095
mp 6732 6734 6740
intro 6741
refl 0
law 6743
subst 201 0 122 3095 6744
mp 2898 6742 6745
intro 6746
mp 6719 6731 6747
mp 1372 6717 6748
spec 6695 17 6749
spec 6659 1 6750
mp 2138 6751 3095
mp 6623 3095 3095
intro 6753
intro 6754
mp 6625 6752 6755
intro 6756
dne 6757
mp 6621 6758 3095
mp 6598 6620 6759
mp 6529 6590 6760
+ 122 2278
= 6515 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
+ 137 1219
= 6538 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
+ 137 2287
= 6778 6488
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 6545
imp 6777 6786
+ 137 3237
= 6788 6549
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
= 6788 5508
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 5515 6802
imp 6795 6803
all 6804
spec 6586 1 6587
spec 6805 5 6806
spec 6787 51 6807
= 6599 6770
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6785 6815
spec 6617 5 6618
spec 6816 1 6817
mp 2286 6818 3095
mp 6769 6808 6819
mp 2308 3095 3095
intro 6821
intro 6822
mp 2311 3095 6823
intro 6824
dne 6825
mp 2299 6826 3095
mp 2307 6820 6827
mp 6522 6761 6828
mp 6486 6514 6829
= 2365 5
imp 6831 89
all 6832
imp 6833 89
refl 385
law 6835
subst 2266 385 291 3095 6836
spec 102 291 3095
subst 6834 291 385 6837 6838
mp 6478 6830 6839
spec 2256 385 3095
mp 2272 6841 3095
mp 2261 6840 6842
mp 6463 6474 6843
intro 6844
dne 6845
intro 6846
mp 2317 3095 6847
mp 2309 3095 3095
intro 6849
intro 6850
mp 2311 3095 6851
intro 6852
dne 6853
= 6778 6530
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6545 6785
imp 6861 6862
+ 385 3237
= 6864 6549
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
= 6864 5508
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 5515 6878
imp 6871 6879
all 6880
spec 6586 5 6587
spec 6881 1 6882
spec 6863 51 6883
mp 2286 6884 3095
mp 6622 3095 3095
intro 6886
intro 6887
mp 6625 6752 6888
intro 6889
dne 6890
mp 2316 6891 3095
mp 6522 6885 6892
mp 2307 6854 6893
intro 6894
mp 2318 6848 6895
intro 6896
intro 6897
intro 6898
intro 6899
intro 6900
intro 6901
intro 6902
gen 6903
gen 6904
gen 6905
gen 6906
gen 6907
gen 6908
mp 2333 6462 6909
intro 6910
mp 248 3095 3095
intro 6912
intro 6913
mp 258 3095 6914
intro 6915
dne 6916
intro 6917
gen 6918
mp 2257 6911 6919
intro 6920
= 51 1
imp 6922 89
imp 248 6923
spec 199 51 3095
spec 6924 1 6925
mp 248 6926 6917
subst 253 1 51 3095 4363
mp 6922 6927 6928
intro 6929
intro 6930
gen 6931
mp 2255 6921 6932
intro 6933
= 178 516
imp 6935 89
all 6936
imp 6937 89
imp 6938 2232
imp 6938 89
imp 6940 2242
imp 6941 89
imp 6939 6942
imp 6943 89
imp 2088 6944
all 6945
imp 2248 6946
all 6947
= 0 516
imp 6949 89
all 6950
imp 6951 89
imp 6952 2693
imp 6952 89
imp 6954 589
imp 6955 89
imp 6953 6956
imp 6957 89
imp 2074 6958
all 6959
ind 2248
imp 1189 1953
all 6962
all 6963
imp 6964 2063
imp 6965 89
imp 6966 89
imp 1905 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 236
spec 2076 5 3095
spec 6976 1 6977
mp 2074 6978 3095
subst 253 1 51 6979 4363
= 2224 700
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
spec 729 17 3095
spec 6987 51 6988
subst 2232 51 1 6980 6989
intro 6990
mp 6953 3095 6991
+ 0 0
= 0 6993
spec 6950 0 3095
= 1 6993
add0 0
law 6997
refl 6993
law 6999
subst 6996 6993 0 6998 7000
mp 6994 6995 7001
intro 7002
mp 6952 3095 7003
intro 7004
dne 7005
intro 7006
mp 6955 6992 7007
intro 7008
intro 7009
gen 7010
mp 6960 6961 7011
= 179 3491
imp 7013 89
all 7014
imp 7015 89
imp 7016 2108
all 7017
all 7018
s 386
* 7020 5
s 7021
= 406 7022
imp 7023 89
all 7024
imp 7025 89
* 1 7022
+ 7027 122
= 17 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7026 7033
imp 7034 89
imp 7035 89
imp 7019 7036
imp 7037 89
imp 7038 89
imp 1905 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
* 1 137
= 5 7048
imp 7049 89
imp 6636 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7047 7055
imp 1817 2361
all 7057
all 7058
imp 7059 1837
imp 7060 89
imp 7061 89
imp 1905 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 2092 4561
all 7071
all 7072
imp 7073 2127
imp 7074 89
imp 7075 89
imp 1905 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
* 1 385
= 5 7085
imp 7086 89
imp 7084 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7070 7092
all 7093
spec 2149 17 3095
spec 7094 5 7095
spec 7056 1 7096
mp 2088 7097 3095
= 291 516
imp 7099 89
all 7100
imp 7101 89
+ 122 785
+ 51 787
= 7103 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7102 7111
imp 7102 89
+ 385 787
= 7103 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7113 7121
imp 7122 89
imp 7112 7123
imp 7124 89
refl 5
law 7126
subst 238 5 2139 3095 7127
* 385 385
+ 7129 785
= 7130 7104
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
* 17 385
+ 7138 785
+ 7129 787
= 7139 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
* 122 784
+ 7148 2276
* 784 784
+ 7150 2278
= 7149 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
+ 7150 2276
= 7159 2279
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
= 7149 2279
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7166 7173
imp 7158 7174
* 137 1205
+ 7176 2287
= 7177 6530
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
= 7177 6488
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 6545 7191
imp 7184 7192
all 7193
* 122 122
all 6805
spec 719 137 3095
spec 7196 2139 7197
spec 7194 7195 7198
spec 7175 51 7199
+ 17 785
= 7201 7114
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
= 2277 2868
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
+ 445 2276
* 784 17
+ 7217 2278
= 7216 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7215 7225
+ 156 2287
+ 445 1219
= 7227 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 6861 7235
all 7236
+ 156 3237
+ 445 3239
= 7238 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 6795 7246
all 7247
all 7248
spec 2163 137 3095
spec 7249 1 7250
spec 7237 122 7251
spec 7226 122 7252
= 7201 7104
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 2316 7260
imp 6621 7208
imp 7262 89
imp 7261 7263
imp 4691 6522
= 6515 2868
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 6646 7272
imp 7273 89
imp 7265 7274
imp 7275 89
imp 6636 7276
spec 7277 1 3095
mp 2138 7278 3095
mp 7262 3095 3095
intro 7280
intro 7281
mp 7264 7279 7282
intro 7283
dne 7284
+ 122 51
= 7286 516
imp 7287 89
all 7288
imp 7289 89
imp 7290 6621
imp 6621 7290
imp 7292 89
imp 7291 7293
spec 2209 17 3095
mp 7291 3095 3095
intro 7296
intro 7297
mp 7294 7295 7298
intro 7299
dne 7300
+ 17 51
= 291 1
= 1 7286
+ 1 122
= 123 7305
spec 15 17 3095
spec 7306 51 7307
refl 7302
law 7309
subst 7304 7302 2728 7308 7310
= 7286 1
+ 17 0
s 7313
+ 122 0
s 7315
= 7316 203
add0 17
law 7318
refl 7314
law 7320
subst 7317 7313 17 7319 7321
addS 17 0
law 7323
subst 7312 7314 178 7322 7324
subst 7304 7302 178 7325 7310
subst 7303 7302 2728 7308 7326
subst 7303 2728 7302 7311 7327
subst 520 178 7302 7328 3095
mp 7290 7301 7329
mp 6621 7285 7330
mp 7208 7253 7331
mp 7147 7200 7332
= 137 291
= 385 203
= 2867 2300
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 283 7342
imp 7335 7343
spec 2222 137 3095
spec 7344 122 7345
mp 7334 7346 3095
mp 1372 7347 3095
mp 7137 7333 7348
subst 6522 2139 5 7128 7349
intro 7350
mp 7112 3095 7351
* 51 122
spec 56 122 3095
* 51 784
+ 7355 2278
= 6515 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
refl 2139
law 7364
* 51 17
+ 7366 2278
= 7216 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 2307 7374
spec 7237 51 7251
spec 7375 122 7376
mp 7261 3095 3095
intro 7378
intro 7379
mp 7264 7279 7380
intro 7381
dne 7382
= 1 291
refl 178
law 7385
subst 7384 178 2728 7327 7386
subst 7312 2728 178 7387 7308
mp 7292 3095 3095
intro 7389
intro 7390
mp 7294 7295 7391
intro 7392
dne 7393
mp 6621 7394 3095
subst 520 7302 178 7388 7395
mp 7102 3095 7396
intro 7397
dne 7398
mp 2316 7383 7399
mp 7260 7377 7400
subst 7363 2139 2139 7365 7401
subst 7173 7353 122 7354 7402
subst 7272 2139 5 7128 7403
intro 7404
mp 7122 7352 7405
intro 7406
intro 7407
mp 2140 3095 3095
intro 7409
intro 7410
mp 2142 3095 7411
intro 7412
dne 7413
mp 2140 7408 7414
intro 7415
mp 2138 3095 3095
intro 7417
intro 7418
mp 2142 3095 7419
intro 7420
dne 7421
mp 2138 7416 7422
intro 7423
mp 2143 7424 3095
mp 7125 3095 7425
intro 7426
gen 7427
mp 2145 7098 7428
intro 7429
dne 7430
intro 7431
gen 7432
intro 7433
gen 7434
mp 6948 7012 7435
intro 7436
intro 7437
gen 7438
gen 7439
mp 2253 6934 7440
intro 7441
spec 284 1 3095
mp 283 7443 3095
+ 7195 421
= 7445 2686
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
* 122 0
+ 1083 7453
= 7454 2212
imp 7455 89
all 7456
imp 7457 89
spec 7450 0 3095
* 17 0
+ 952 7460
+ 51 70
= 7461 7462
spec 7456 1 3095
* 1 0
+ 1083 7465
+ 51 64
= 7466 7467
refl 17
law 7469
subst 329 17 6 3095 7470
* 1 1
* 203 0
+ 7472 7473
* 203 5
+ 51 7475
= 7474 7476
subst 238 5 203 3095 7127
* 1245 0
+ 955 7479
= 7480 1
+ 1 7472
+ 1 7482
+ 51 7483
s 203
* 7485 1
+ 51 7486
* 1245 5
+ 51 7488
= 1 7489
= 7489 279
= 7488 1
+ 51 279
* 7493 1
+ 51 5
+ 51 7495
* 7496 5
= 7497 1
* 279 1
+ 55 7499
* 7495 5
+ 1171 7501
= 7502 1
+ 1 7499
+ 5 7501
= 7505 8
= 7501 1
+ 55 7472
+ 1171 952
+ 1 952
= 7509 7510
spec 56 1 3095
refl 7508
law 7513
subst 7511 55 1 7512 7514
* 7495 1
+ 55 59
= 7516 7517
all 7518
spec 80 51 3095
spec 7519 1 7520
spec 7518 1 7521
subst 7507 7508 7482 7515 7522
refl 7504
law 7524
subst 7506 7499 7482 7523 7525
+ 1 7501
= 7502 7527
refl 7500
law 7529
subst 7528 55 1 7512 7530
subst 7503 7504 7483 7526 7531
* 7496 1
+ 55 7516
= 7533 7534
spec 7519 279 7520
spec 7535 1 7536
subst 7498 7500 7483 7532 7537
= 7488 64
= 1245 1
+ 279 51
+ 7495 51
= 7542 1
+ 1 51
+ 51 7544
+ 51 2200
= 7546 279
spec 15 1 3095
spec 14 51 7548
refl 7545
law 7550
subst 7547 7544 279 7549 7551
+ 7495 1
+ 51 8
= 7553 7554
all 7555
spec 23 51 3095
spec 7556 1 7557
spec 7555 51 7558
subst 7543 7545 7493 7552 7559
s 279
= 1 7542
+ 279 0
s 7563
+ 7495 0
s 7565
= 7566 203
add0 279
law 7568
refl 7564
law 7570
subst 7567 7563 279 7569 7571
addS 279 0
law 7573
subst 7543 7564 7561 7572 7574
refl 7541
law 7576
subst 7562 7541 7561 7575 7577
= 1245 203
= 6 1
= 1 2200
= 2200 1
+ 1 0
s 7583
+ 5 0
s 7585
= 7586 203
add0 1
law 7588
refl 7584
law 7590
subst 7587 7583 1 7589 7591
addS 1 0
law 7593
subst 7582 7584 203 7592 7594
refl 7544
law 7596
subst 7581 7544 203 7595 7597
subst 7580 7544 279 7549 7598
refl 7485
law 7600
subst 7579 203 279 7599 7601
subst 7540 7561 7541 7578 7602
subst 7540 7541 7493 7560 7603
refl 7486
law 7605
subst 7539 7485 7493 7604 7606
subst 7492 7494 7483 7538 7607
refl 7487
law 7609
subst 7491 7486 7483 7608 7610
subst 7490 7487 7484 7611 7610
+ 7484 0
add0 7484
law 7614
* 7485 0
+ 7484 7616
+ 5 952
+ 5 7618
+ 51 7619
+ 7620 7479
+ 7620 1
= 7621 7622
= 7479 1
* 7493 0
mul0 7493
law 7626
= 7479 7465
refl 7616
law 7629
subst 7628 7485 7493 7604 7630
subst 7624 7625 0 7627 7631
refl 7617
law 7633
subst 7623 7616 0 7632 7634
+ 1 7479
= 7480 7636
* 203 203
= 955 1
* 279 279
* 7495 7495
= 7641 1
+ 279 7482
spec 7555 7482 7558
* 51 279
* 1 279
+ 7645 7646
* 51 7495
* 5 7495
+ 7648 7649
= 7650 1
+ 279 7646
+ 7495 7649
= 7653 7553
= 7649 1
+ 52 7472
* 5 51
+ 7657 952
= 7658 7510
spec 53 1 3095
refl 7656
law 7661
subst 7659 52 1 7660 7662
* 5 279
+ 7657 59
= 7664 7665
spec 74 1 3095
spec 73 51 7667
spec 7666 1 7668
subst 7655 7656 7482 7663 7669
refl 7652
law 7671
subst 7654 7646 7482 7670 7672
+ 1 7649
= 7650 7674
= 7648 1
+ 940 55
+ 940 1171
= 7678 1
+ 51 55
+ 51 1171
= 7681 279
refl 7680
law 7683
subst 7682 55 1 7512 7684
+ 1 1171
= 7678 7686
spec 56 51 3095
refl 7677
law 7689
subst 7687 940 51 7688 7690
subst 7679 7680 279 7685 7691
= 7645 7677
* 51 8
+ 1171 55
= 7694 7695
all 7696
spec 74 51 3095
spec 7697 51 7698
spec 7693 1 7699
subst 7676 7677 279 7692 7700
refl 7647
law 7702
subst 7675 7645 279 7701 7703
subst 7651 7652 7643 7673 7704
spec 7518 279 7521
subst 7642 7647 7643 7705 7706
subst 7642 7643 7484 7644 7707
* 279 203
* 7495 6
= 7710 7516
refl 7709
law 7712
subst 7711 203 279 7599 7713
* 1 6
= 955 7715
refl 7638
law 7717
subst 7716 203 279 7599 7718
subst 7639 7709 7640 7714 7719
subst 7639 7640 7484 7708 7720
+ 7638 7616
refl 7722
law 7723
subst 7637 7638 7484 7721 7724
subst 7481 7617 7613 7635 7725
subst 7481 7613 7484 7615 7726
subst 7481 7484 7487 7612 7727
subst 7477 203 5 7478 7728
subst 7468 6 17 7471 7729
mp 7463 7464 7730
intro 7731
mp 7458 7459 7732
intro 7733
mp 7452 3095 7734
intro 7735
gen 7736
mp 206 7444 7737
intro 7738
dne 7739
intro 7740
intro 7741
gen 7742
gen 7743
mp 2223 7442 7744
intro 7745
imp 520 2168
imp 2168 520
imp 7748 89
imp 7747 7749
imp 7750 89
imp 2204 7751
imp 7751 2204
imp 7753 89
imp 7752 7754
spec 2198 1 3095
spec 2197 51 7756
mp 7752 3095 3095
intro 7758
intro 7759
mp 7755 7757 7760
intro 7761
dne 7762
mp 2204 7763 3095
mp 7747 3095 3095
intro 7765
intro 7766
mp 7750 7764 7767
intro 7768
dne 7769
mp 520 7770 3095
mp 2168 3095 7771
intro 7772
intro 7773
mp 2205 3095 7774
mp 7753 3095 3095
intro 7776
intro 7777
mp 7755 7757 7778
intro 7779
dne 7780
mp 520 3095 3095
intro 7782
dne 7783
intro 7784
mp 7747 3095 7785
mp 2168 3095 3095
intro 7787
dne 7788
intro 7789
mp 7748 7786 7790
intro 7791
mp 7751 7781 7792
intro 7793
mp 2206 7775 7794
intro 7795
gen 7796
mp 2210 7746 7797
intro 7798
+ 137 899
= 7800 2008
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 3807
imp 3807 7807
imp 7809 89
imp 7808 7810
imp 7811 89
spec 2030 5 3095
spec 7812 1 7813
mp 2025 3095 3095
intro 7815
intro 7816
mp 2028 7814 7817
intro 7818
dne 7819
+ 652 899
+ 2517 499
= 7821 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
+ 143 899
+ 652 499
= 7830 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
+ 122 499
= 7800 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7838 7846
+ 385 17
+ 7848 899
= 7849 7831
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
= 4701 7839
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7856 7863
all 7864
all 7847
all 7866
spec 2182 226 3095
spec 7867 5 7868
spec 7865 1 7869
spec 7847 1 7870
+ 0 899
= 7872 7822
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
+ 0 499
= 7821 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
+ 137 122
+ 7888 899
= 7889 7880
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
= 7872 2008
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
= 7889 2008
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7903 7910
imp 7896 7911
+ 385 137
+ 7913 899
= 7914 7839
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
= 7914 2008
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 2015 7928
imp 7921 7929
all 7930
imp 2015 7807
imp 7846 7932
all 7933
all 7934
spec 719 226 3095
spec 7935 8 7936
spec 7931 0 7937
spec 7912 516 7938
= 499 18
imp 7940 89
all 7941
imp 7942 89
+ 17 899
= 7944 7880
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 524 7951
spec 650 226 3095
spec 7952 8 7953
imp 2192 7943
imp 7943 2192
imp 7956 89
imp 7955 7957
spec 529 8 3095
mp 7955 3095 3095
intro 7960
intro 7961
mp 7958 7959 7962
intro 7963
dne 7964
mp 2192 7965 3095
mp 7943 7954 7966
mp 7887 7939 7967
+ 2517 899
= 7969 7880
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
+ 2334 899
= 7977 2008
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
+ 2334 499
= 7944 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7984 7992
= 7944 7839
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 2015 8000
all 8001
spec 592 226 3095
spec 8002 516 8003
spec 7993 0 8004
= 499 2818
imp 8006 89
all 8007
imp 8008 89
spec 7952 516 7953
= 2818 516
imp 8011 89
all 8012
imp 8013 89
imp 8014 8009
imp 8009 8014
imp 8016 89
imp 8015 8017
spec 529 516 3095
mp 8015 3095 3095
intro 8020
intro 8021
mp 8018 8019 8022
intro 8023
dne 8024
= 516 516
spec 8012 1 3095
refl 516
law 8028
mp 8026 8027 8029
intro 8030
mp 8014 8025 8031
mp 8009 8010 8032
mp 7976 8005 8033
mp 7879 7968 8034
mp 7829 7871 8035
mp 2015 7820 8036
intro 8037
mp 2193 3095 8038
mp 7956 3095 3095
intro 8040
intro 8041
mp 7958 7959 8042
intro 8043
dne 8044
imp 7951 524
spec 569 226 3095
spec 8046 8 8047
= 7889 7985
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 7984 7910
imp 8055 8056
spec 7931 516 7937
spec 8057 0 8058
imp 7846 7838
imp 7863 7856
all 8061
all 8060
all 8063
spec 2187 226 3095
spec 8064 5 8065
spec 8062 1 8066
spec 8060 1 8067
mp 2026 3095 3095
intro 8069
intro 8070
mp 2028 7814 8071
intro 8072
dne 8073
mp 2024 8074 3095
mp 2015 8068 8075
mp 7829 8059 8076
mp 7976 8077 8033
mp 7887 8048 8078
mp 7943 8045 8079
intro 8080
mp 2194 8039 8081
intro 8082
gen 8083
gen 8084
mp 2199 7799 8085
intro 8086
+ 385 122
+ 8088 785
+ 7888 787
= 8089 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
+ 784 137
+ 8098 2276
+ 7913 2278
= 8099 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
+ 8088 7217
= 8108 8090
imp 8109 89
all 8110
imp 8111 89
spec 8105 5 3095
spec 8110 1 3095
= 8108 1
+ 630 17
+ 385 7217
+ 8117 122
= 8118 1
+ 631 17
+ 137 785
+ 8121 122
= 8122 1
+ 7085 620
+ 7888 785
= 1 8125
= 8125 1
+ 620 7085
+ 122 137
+ 8129 2032
= 8130 1
+ 7085 122
+ 17 8132
+ 2032 1
+ 122 8134
+ 2032 123
= 8135 8136
+ 137 8
+ 5 138
= 8138 8139
all 8140
spec 34 17 3095
spec 8141 7085 8142
spec 8137 122 8143
+ 122 7085
+ 17 8145
+ 137 2032
+ 122 8147
= 8148 123
+ 1 137
= 138 8150
spec 15 122 3095
spec 8151 7085 8152
refl 8146
law 8154
subst 8149 8145 8132 8153 8155
+ 8129 1
+ 122 138
= 8157 8158
+ 137 5
+ 8160 1
= 8161 8138
all 8162
spec 23 17 3095
spec 8163 122 8164
spec 8159 7085 8165
subst 8131 8146 8133 8156 8166
subst 8131 8133 8124 8144 8167
+ 8129 785
= 8169 8157
* 1 784
= 787 8171
spec 66 385 3095
spec 8172 1 8173
refl 622
law 8175
subst 8170 621 7085 8174 8176
+ 1 785
= 8125 8178
spec 8151 17 8152
refl 2171
law 8181
subst 8179 652 620 8180 8182
subst 8127 622 8128 8177 8183
subst 8127 8128 8124 8168 8184
subst 8126 2171 8124 8185 8182
+ 8132 17
+ 2032 137
+ 8188 122
= 8189 1
+ 7085 652
+ 2032 7888
= 8192 8134
refl 8191
law 8194
subst 8193 652 620 8180 8195
+ 8188 1
+ 2032 138
= 8197 8198
* 17 1205
+ 8200 5
+ 8201 1
+ 8200 8
= 8202 8203
all 8204
spec 23 7085 3095
spec 8205 122 8206
spec 8199 17 8207
subst 8190 8191 8124 8196 8208
= 8122 7305
= 8121 1
= 8121 138
refl 631
law 8213
subst 8212 621 7085 8174 8214
subst 8211 8145 8132 8153 8215
refl 8120
law 8217
subst 8210 631 8132 8216 8218
subst 8123 8187 8124 8209 8219
subst 8123 8124 2171 8186 8220
= 8118 7305
refl 8116
law 8223
subst 8222 630 631 3095 8224
subst 8119 8120 2171 8221 8225
+ 1906 617
= 1 8118
+ 1906 137
+ 8229 17
* 17 784
+ 8231 385
+ 8232 122
= 8233 1
+ 1906 143
+ 8231 8088
+ 8231 1
= 8236 8237
+ 385 1
+ 1 385
= 8239 8240
spec 15 137 3095
spec 8241 17 8242
refl 8235
law 8244
subst 8238 143 617 8243 8245
+ 8232 1
+ 8231 8239
= 8247 8248
* 122 1205
+ 8250 5
+ 8251 1
+ 8250 8
= 8252 8253
all 8254
spec 23 1906 3095
spec 8255 137 8256
spec 8249 17 8257
subst 8234 8235 8227 8246 8258
= 8117 1
+ 137 1906
spec 8241 1906 8242
= 8117 8239
spec 8172 5 8173
refl 630
law 8265
subst 8263 618 1906 8264 8266
subst 8260 8261 8229 8262 8267
subst 8222 630 8229 8268 8224
subst 8119 8230 8227 8259 8269
subst 8228 8116 8227 8270 8224
+ 617 1906
+ 122 385
+ 8273 8231
= 8274 1
+ 17 8229
+ 122 8237
+ 8231 123
= 8277 8278
spec 8141 1906 8142
spec 8279 137 8280
+ 17 8261
+ 385 8231
+ 122 8283
= 8284 123
refl 8282
law 8286
subst 8285 8261 8229 8262 8287
+ 8273 1
+ 122 8239
= 8289 8290
spec 8163 137 8164
spec 8291 1906 8292
subst 8275 8282 8276 8288 8293
subst 8275 8276 8227 8281 8294
+ 8273 7217
= 8296 8289
refl 619
law 8298
subst 8297 618 1906 8264 8299
+ 1 7217
= 8108 8301
refl 2170
law 8303
subst 8302 143 617 8243 8304
subst 8115 619 8272 8300 8305
subst 8115 8272 8227 8295 8306
subst 8115 8227 8116 8271 8307
subst 8115 8116 2171 8226 8308
mp 2172 8114 8309
intro 8310
mp 8112 8113 8311
intro 8312
mp 8107 3095 8313
intro 8314
gen 8315
mp 634 3095 8316
intro 8317
dne 8318
mp 8097 3095 8319
intro 8320
gen 8321
mp 637 3095 8322
intro 8323
dne 8324
intro 8325
gen 8326
gen 8327
gen 8328
gen 8329
mp 2188 8087 8330
intro 8331
+ 784 2276
= 8333 6591
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
= 8117 788
imp 8341 89
all 8342
imp 8343 89
spec 8338 5 3095
spec 8342 1 3095
+ 17 630
+ 17 631
= 8347 8348
+ 1 8117
+ 1 8121
= 8350 8351
= 8117 8121
imp 8352 8353
* 1205 122
+ 784 8355
+ 1 8356
= 8357 13
= 8356 5
imp 8358 8359
all 8360
spec 46 630 3095
spec 8361 631 8362
spec 8354 17 8363
+ 122 8117
= 8365 1
+ 122 8121
= 1 8367
= 8367 1
= 8367 123
refl 8348
law 8371
subst 8370 631 8132 8216 8372
subst 8369 8133 8124 8144 8373
subst 8368 8348 8124 8374 8372
subst 8127 8124 8348 8375 8185
subst 8115 2171 8348 8376 3095
= 1 8108
subst 8378 2170 8227 8307 8304
= 8365 123
refl 8347
law 8381
subst 8380 630 8229 8268 8382
subst 8366 8276 8227 8281 8383
subst 8366 8227 2170 8379 8384
subst 8366 2170 8348 8377 8385
mp 8349 8364 8386
mp 632 8346 8387
intro 8388
mp 8344 8345 8389
intro 8390
mp 8340 3095 8391
intro 8392
gen 8393
mp 2174 3095 8394
intro 8395
dne 8396
mp 795 3095 8397
intro 8398
gen 8399
mp 2177 3095 8400
intro 8401
dne 8402
intro 8403
gen 8404
gen 8405
gen 8406
gen 8407
mp 2183 8332 8408
intro 8409
imp 489 236
= 500 51
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 498 8416
imp 8417 89
imp 494 8418
imp 8419 89
imp 8411 8420
imp 8421 89
imp 8422 236
all 8423
imp 2169 8424
imp 8424 2169
imp 8426 89
imp 8425 8427
spec 897 51 3095
mp 8426 3095 3095
intro 8430
intro 8431
mp 8428 8429 8432
intro 8433
dne 8434
+ 51 899
+ 51 499
= 8436 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
+ 51 69
= 8445 7462
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 353 236
= 363 51
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 362 8458
imp 8459 89
imp 358 8460
imp 8461 89
imp 8453 8462
imp 8463 89
imp 8464 236
all 8465
imp 248 8466
imp 8452 8467
= 8445 855
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8464 238
all 8476
imp 196 8477
imp 8475 8478
all 8479
spec 880 51 3095
spec 8480 51 8481
spec 8468 226 8482
= 7944 2008
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
spec 729 226 3095
spec 8490 51 8491
mp 8444 8483 8492
+ 226 0
= 8494 226
spec 1129 0 3095
= 8494 1
+ 51 51
= 1 8498
= 8498 1
+ 51 0
s 8501
= 8502 203
add0 51
law 8504
refl 8502
law 8506
subst 8503 8501 51 8505 8507
addS 51 0
law 8509
subst 8500 8502 226 8508 8510
refl 8498
law 8512
subst 8499 8498 226 8511 8513
subst 1136 226 8498 8514 6470
+ 8498 0
add0 8498
law 8517
= 8494 7583
refl 8494
law 8520
subst 8519 226 8498 8514 8521
subst 8497 8516 8498 8518 8522
subst 8497 8498 226 8515 8523
mp 8495 8496 8524
intro 8525
mp 1131 8493 8526
mp 8424 8435 8527
mp 2169 8410 8528
intro 8529
* 385 122
+ 8531 785
+ 411 787
= 8532 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
* 784 137
+ 8541 2276
* 385 137
+ 8543 2278
= 8542 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
* 784 445
+ 8531 8552
= 8553 8533
imp 8554 89
all 8555
imp 8556 89
spec 8549 69 3095
* 385 69
+ 156 8559
* 385 70
+ 445 8561
= 8560 8562
spec 8555 70 3095
= 8553 1
* 630 17
* 8117 122
= 8567 1
* 631 17
* 8121 122
= 8570 1
* 1 7138
* 17 122
+ 8572 8573
* 784 158
+ 411 8575
= 1 8576
= 8576 1
+ 8573 8572
* 122 137
+ 8580 1
+ 1 8580
= 8581 8582
spec 15 8573 3095
spec 8583 8572 8584
+ 8573 8561
+ 8580 8575
= 8587 8581
= 8575 1
* 1 17
* 385 8590
* 5 122
* 784 8592
= 8593 1
* 385 17
* 1 8595
* 784 122
* 5 8597
= 8598 59
spec 8172 17 8173
refl 8596
law 8601
subst 8599 8595 7138 8600 8602
* 7085 17
* 2032 1
* 5 787
= 8605 8606
spec 86 1 3095
spec 85 385 8608
spec 8607 17 8609
* 621 17
* 785 122
= 8612 2139
refl 8611
law 8614
subst 8613 621 7085 8174 8615
= 1 8612
* 785 1
* 784 59
= 8618 8619
* 2276 1
* 1205 59
= 8621 8622
all 8623
spec 86 385 3095
spec 8624 1 8625
spec 8620 17 8626
subst 8617 8611 8591 8627 8615
subst 8594 8611 8604 8616 8628
subst 8594 8604 8596 8610 8629
subst 8594 8596 8572 8603 8630
= 8575 787
= 335 2139
spec 66 17 3095
spec 8633 1 8634
refl 8561
law 8636
subst 8632 70 8590 8635 8637
subst 8589 8591 8572 8631 8638
refl 8586
law 8640
subst 8588 8561 8572 8639 8641
+ 1 8575
= 8576 8643
= 572 7048
spec 66 122 3095
spec 8645 17 8646
refl 8562
law 8648
subst 8644 445 8573 8647 8649
subst 8578 8586 8579 8642 8650
subst 8578 8579 8574 8585 8651
subst 8577 8562 8574 8652 8649
* 8132 17
* 8188 122
= 8655 1
+ 8604 445
* 2032 122
+ 8658 411
= 8659 1
+ 8572 445
* 5 7148
+ 8662 411
+ 8662 1
= 8663 8664
refl 8661
law 8666
subst 8665 445 8573 8647 8667
+ 1 411
= 8659 8669
= 8658 1
subst 8671 8596 8572 8603 8610
refl 8657
law 8673
subst 8670 8604 8572 8672 8674
subst 8660 8661 8574 8668 8675
* 8188 1
+ 8605 572
= 8677 8678
* 8201 1
* 8200 1
+ 8681 59
= 8680 8682
all 8683
spec 80 7085 3095
spec 8684 122 8685
spec 8679 17 8686
subst 8656 8657 8574 8676 8687
= 8570 2139
refl 8569
law 8690
subst 8689 631 8132 8216 8691
subst 8571 8654 8574 8688 8692
subst 8571 8574 8562 8653 8693
= 8567 2139
refl 8566
law 8696
subst 8695 630 631 3095 8697
subst 8568 8569 8562 8694 8698
* 5 7138
* 17 137
+ 8700 8701
= 1 8567
* 8229 17
* 8232 122
= 8705 1
* 1906 17
+ 8707 156
* 8231 122
+ 8709 8531
= 8710 1
+ 8700 156
* 17 7148
+ 8713 8531
+ 8713 1
= 8714 8715
= 621 7085
spec 66 137 3095
spec 8717 17 8718
refl 8712
law 8720
subst 8716 156 8701 8719 8721
+ 1 8531
= 8710 8723
= 8709 1
* 5 8595
* 17 8597
= 8727 70
refl 8726
law 8729
subst 8728 8595 7138 8600 8730
* 8231 1
* 17 787
= 8732 8733
* 158 1
* 122 59
= 8735 8736
all 8737
spec 86 5 3095
spec 8738 385 8739
spec 8734 17 8740
subst 8725 8726 8700 8731 8741
refl 8708
law 8743
subst 8724 8707 8700 8742 8744
subst 8711 8712 8702 8722 8745
* 8232 1
+ 8732 621
= 8747 8748
* 8251 1
* 8250 1
+ 8751 59
= 8750 8752
all 8753
spec 80 1906 3095
spec 8754 137 8755
spec 8749 17 8756
subst 8706 8708 8702 8746 8757
subst 8695 630 8229 8268 8697
subst 8568 8704 8702 8758 8759
subst 8703 8566 8702 8760 8697
+ 8701 8700
+ 1971 1
+ 1 1971
= 8763 8764
spec 15 8701 3095
spec 8765 8700 8766
+ 8701 8559
+ 1971 8552
= 8769 8763
= 8552 1
* 5 17
* 385 8772
* 784 8573
= 8774 1
* 618 17
* 7217 122
= 8777 2139
refl 8776
law 8779
subst 8778 618 1906 8264 8780
= 1 8777
* 7217 1
* 784 70
= 8783 8784
spec 8624 5 8625
spec 8785 17 8786
subst 8782 8776 8773 8787 8780
subst 8775 8776 8707 8781 8788
subst 8775 8707 8726 8741 8789
subst 8775 8726 8700 8731 8790
= 8552 787
spec 8633 5 8634
refl 8559
law 8794
subst 8792 69 8772 8793 8795
subst 8771 8773 8700 8791 8796
refl 8768
law 8798
subst 8770 8559 8700 8797 8799
+ 1 8552
= 8553 8801
refl 8560
law 8803
subst 8802 156 8701 8719 8804
subst 8565 8768 8762 8800 8805
subst 8565 8762 8702 8767 8806
subst 8565 8702 8566 8761 8807
subst 8565 8566 8562 8699 8808
mp 8563 8564 8809
intro 8810
mp 8557 8558 8811
intro 8812
mp 8551 3095 8813
intro 8814
gen 8815
mp 634 3095 8816
intro 8817
dne 8818
mp 8540 3095 8819
intro 8820
gen 8821
mp 637 3095 8822
intro 8823
dne 8824
intro 8825
gen 8826
gen 8827
gen 8828
gen 8829
mp 2164 8530 8830
intro 8831
= 17 7048
imp 8833 89
imp 6636 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
= 122 7085
imp 8840 89
imp 4576 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
* 386 17
s 8847
= 7 8848
imp 8849 89
all 8850
imp 8851 89
* 1 8848
+ 8853 5
= 122 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8852 8859
imp 8860 89
imp 8861 89
all 8862
= 385 1197
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 1195 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
all 8873
spec 1352 5 3095
spec 8874 1 8875
spec 1350 122 8876
imp 3924 89
imp 5834 8878
imp 8879 89
imp 8880 89
imp 1905 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
= 137 8171
imp 8890 89
imp 8889 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
spec 8894 1 3095
= 137 1898
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 1897 8902
imp 8903 89
= 784 1197
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 1195 8909
imp 8910 89
= 784 2353
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 2352 8916
imp 8917 89
imp 8911 8918
imp 2345 8919
all 8920
all 8921
= 179 2367
imp 8923 89
all 8924
imp 8925 89
+ 2372 17
= 137 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8926 8932
imp 8933 89
imp 8934 89
imp 8922 8935
imp 8936 89
imp 8937 89
imp 8904 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
spec 4574 17 3095
s 7366
= 227 8945
imp 8946 89
all 8947
imp 8948 89
* 1 8945
+ 8950 51
= 122 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8949 8956
imp 8957 89
* 1247 137
s 8959
= 2095 8960
imp 8961 89
all 8962
imp 8963 89
* 1 8960
+ 8965 2093
= 385 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 8964 8971
imp 8972 89
imp 1706 8973
imp 2092 8974
all 8975
all 8976
imp 8977 8862
imp 8978 89
imp 8979 89
imp 8958 8980
imp 8981 89
spec 8941 5 3095
mp 8958 3095 3095
= 406 1744
imp 8985 89
all 8986
imp 8987 89
= 7 1392
imp 8989 89
all 8990
imp 8991 89
* 1 1392
+ 8993 5
= 784 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8992 8999
imp 9000 89
* 985 385
s 9002
= 2348 9003
imp 9004 89
all 9005
imp 9006 89
* 1 9003
+ 9008 2346
= 784 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9007 9014
imp 9015 89
imp 9001 9016
imp 8988 9017
= 179 2420
imp 9019 89
all 9020
imp 9021 89
* 1247 784
s 9023
= 4548 9024
imp 9025 89
all 9026
imp 9027 89
* 1 9024
+ 9029 4546
= 1205 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9028 9035
imp 9036 89
imp 1518 9037
imp 9022 9038
all 9039
spec 9040 5 3095
spec 9018 1 9041
+ 1205 1
= 9043 3491
imp 9044 89
all 9045
imp 9046 89
+ 1210 1
= 9048 5
imp 9049 89
all 9050
imp 9051 89
= 406 5
imp 9053 89
all 9054
imp 9055 89
imp 9052 9056
imp 2824 9057
= 384 17
imp 9059 89
all 9060
imp 9061 89
imp 118 1806
imp 9062 9063
all 9064
spec 135 6 3095
spec 9065 784 9066
spec 9058 1233 9067
mp 2092 9068 3095
spec 112 784 3095
mp 9047 9069 9070
mp 7016 9042 9071
mp 1706 9072 3095
intro 9073
intro 9074
gen 9075
gen 9076
mp 8977 3095 9077
mp 8861 9078 3095
intro 9079
mp 8979 8984 9080
intro 9081
mp 8982 8983 9082
intro 9083
mp 8943 8944 9084
intro 9085
mp 4576 3095 9086
* 7020 17
s 9088
= 2034 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 2032
= 122 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
= 384 9089
imp 9103 89
all 9104
imp 9105 89
+ 9094 137
= 122 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9106 9112
imp 9113 89
s 1233
* 9115 122
s 9116
= 2365 9117
imp 9118 89
all 9119
imp 9120 89
* 1 9117
+ 9122 385
= 137 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9121 9128
imp 9129 89
= 7 9117
imp 9131 89
all 9132
imp 9133 89
+ 9122 5
= 137 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9134 9140
imp 9141 89
imp 9142 6504
imp 9130 9143
s 3491
* 9145 137
s 9146
= 179 9147
imp 9148 89
all 9149
imp 9150 89
* 1 9147
+ 9152 17
= 385 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9151 9158
imp 9159 89
= 7 9147
imp 9161 89
all 9162
imp 9163 89
+ 9152 5
= 385 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
imp 9172 114
imp 9160 9173
all 9174
= 179 1392
imp 9176 89
all 9177
imp 9178 89
+ 8993 17
= 784 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9179 9185
imp 9186 89
imp 9001 114
imp 9187 9188
all 9189
all 9190
= 1205 1462
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 1460 9196
imp 9197 89
= 1205 1582
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 1581 9203
imp 9204 89
imp 9205 114
imp 9198 9206
all 9207
all 9208
all 9209
spec 1595 17 3095
spec 9210 5 9211
spec 9191 383 9212
spec 9175 122 9213
spec 9144 7085 9214
mp 9114 9215 3095
= 2365 386
imp 9217 89
all 9218
imp 9219 89
= 1234 1233
imp 9221 89
all 9222
imp 9223 89
* 1233 122
s 9225
= 7 9226
imp 9227 89
all 9228
imp 9229 89
* 1 9226
+ 9231 5
= 137 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 9230 9237
imp 9238 89
= 1940 9117
imp 9240 89
all 9241
imp 9242 89
+ 9122 1938
= 137 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9243 9249
imp 9250 89
imp 9239 9251
imp 9224 9252
imp 7016 8974
all 9254
spec 9255 137 3095
spec 9253 1 9256
spec 102 383 3095
mp 9220 9257 9258
mp 8861 9259 3095
mp 9102 9216 9260
mp 8840 9087 9261
intro 9262
mp 8843 8897 9263
intro 9264
mp 8896 3095 9265
intro 9266
gen 9267
mp 8863 8877 9268
intro 9269
dne 9270
intro 9271
mp 1836 3095 3095
intro 9273
intro 9274
mp 2078 3095 9275
intro 9276
dne 9277
mp 1836 9272 9278
intro 9279
mp 1970 3095 3095
intro 9281
intro 9282
mp 2078 3095 9283
intro 9284
dne 9285
mp 1970 9280 9286
intro 9287
mp 2079 3095 3095
intro 9289
intro 9290
mp 2081 3095 9291
intro 9292
dne 9293
mp 2079 9288 9294
intro 9295
mp 1905 3095 3095
intro 9297
intro 9298
mp 2081 3095 9299
intro 9300
dne 9301
mp 1905 9296 9302
intro 9303
mp 2082 9304 3095
mp 8846 3095 9305
intro 9306
gen 9307
mp 2084 3095 9308
intro 9309
dne 9310
mp 8839 3095 9311
intro 9312
gen 9313
mp 2087 3095 9314
intro 9315
dne 9316
intro 9317
gen 9318
gen 9319
gen 9320
mp 2150 8832 9321
intro 9322
= 17 51
= 384 8945
imp 9325 89
all 9326
imp 9327 89
+ 8950 137
= 122 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9328 9334
imp 9335 89
= 7 8945
imp 9337 89
all 9338
imp 9339 89
+ 8950 5
= 122 9341
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9340 9346
imp 9347 89
= 122 1
imp 9348 9349
imp 9336 9350
s 7353
= 179 9352
imp 9353 89
all 9354
imp 9355 89
* 1 9352
+ 9357 17
= 137 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9356 9363
imp 9364 89
= 7 9352
imp 9366 89
all 9367
imp 9368 89
+ 9357 5
= 137 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 9369 9375
imp 9376 89
imp 9377 114
imp 9365 9378
all 9379
= 784 1462
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 1460 9385
imp 9386 89
= 784 1582
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 1581 9392
imp 9393 89
imp 9394 114
imp 9387 9395
all 9396
all 9397
all 9398
spec 1595 5 3095
spec 9399 1 9400
spec 1593 0 9401
spec 9380 17 9402
spec 9351 51 9403
mp 2062 9404 3095
mp 1905 9405 3095
intro 9406
mp 2062 3095 3095
intro 9408
intro 9409
mp 2064 3095 9410
intro 9411
dne 9412
mp 2062 9407 9413
intro 9414
mp 2050 3095 3095
intro 9416
intro 9417
mp 2064 3095 9418
intro 9419
dne 9420
mp 2050 9415 9421
intro 9422
mp 2065 3095 3095
intro 9424
intro 9425
mp 2067 3095 9426
intro 9427
dne 9428
mp 2065 9423 9429
intro 9430
mp 2067 3095 9299
intro 9432
dne 9433
mp 1905 9431 9434
intro 9435
mp 2068 9436 3095
mp 9324 3095 9437
intro 9438
gen 9439
mp 2070 3095 9440
intro 9441
dne 9442
mp 1004 3095 9443
intro 9444
gen 9445
mp 2073 3095 9446
intro 9447
dne 9448
intro 9449
gen 9450
gen 9451
mp 2077 9323 9452
intro 9453
spec 529 1 3095
mp 526 3095 3095
intro 9456
intro 9457
mp 528 9455 9458
intro 9459
dne 9460
spec 8046 1 8047
= 2007 7880
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
= 2007 4702
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 7807 2015
imp 9476 9477
spec 7935 1 7936
spec 7934 5 9479
spec 9478 0 9480
= 7944 4702
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 7807 9488
spec 8002 5 8003
spec 9489 1 9490
mp 2015 9491 3095
mp 8000 9481 9492
= 499 17
imp 9494 89
all 9495
imp 9496 89
spec 7952 5 7953
imp 2019 9497
imp 9497 2019
imp 9500 89
imp 9499 9501
spec 529 5 3095
mp 9499 3095 3095
intro 9504
intro 9505
mp 9502 9503 9506
intro 9507
dne 9508
mp 2019 9509 3095
mp 9497 9498 9510
mp 9469 9493 9511
mp 7951 9462 9512
mp 524 9461 9513
intro 9514
mp 2020 3095 9515
mp 9500 3095 3095
intro 9517
intro 9518
mp 9502 9503 9519
intro 9520
dne 9521
spec 8046 5 8047
= 4701 2008
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 2015 9530
imp 7863 9531
all 9532
spec 7935 5 7936
spec 9533 1 9534
spec 7933 0 9535
spec 8002 1 8003
spec 8001 5 9537
mp 8000 9538 9492
mp 2015 9536 9539
spec 7952 1 7953
mp 525 3095 3095
intro 9542
intro 9543
mp 528 9455 9544
intro 9545
dne 9546
mp 520 9547 3095
mp 524 9541 9548
mp 7951 9540 9549
mp 9469 9523 9550
mp 9497 9522 9551
intro 9552
mp 2021 9516 9553
intro 9554
intro 9555
mp 2025 3095 9556
= 8436 2008
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
= 2007 8437
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
= 7800 8437
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9564 7807
imp 9578 9579
spec 9533 51 9534
spec 9580 1 9581
imp 489 238
= 500 122
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 498 9588
imp 9589 89
imp 494 9590
imp 9591 89
imp 9583 9592
imp 9593 89
imp 9594 89
all 9595
imp 874 89
all 9597
imp 9598 89
spec 378 5 3095
spec 9599 226 9600
imp 489 329
= 500 137
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 498 9607
imp 9608 89
imp 494 9609
imp 9610 89
imp 9602 9611
imp 9612 89
imp 9613 236
all 9614
imp 6621 9615
imp 9615 6621
imp 9617 89
imp 9616 9618
spec 897 17 3095
mp 9616 3095 3095
intro 9621
intro 9622
mp 9619 9620 9623
intro 9624
dne 9625
mp 6621 9626 3095
spec 9614 1 9627
mp 9594 9628 3095
spec 8001 17 9537
+ 385 499
= 7944 9631
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9613 9638
imp 353 2711
= 363 385
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 362 9645
imp 9646 89
imp 358 9647
imp 9648 89
imp 9640 9649
imp 9650 89
+ 784 335
= 559 9652
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9651 9659
all 9660
spec 604 17 3095
spec 9661 226 9662
spec 9639 1 9663
mp 9594 9664 3095
mp 9488 9630 9665
subst 9530 1 51 9629 9666
mp 9578 3095 9667
intro 9668
gen 9669
mp 9596 9601 9670
intro 9671
dne 9672
mp 9571 9582 9673
= 7944 8437
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
spec 8001 51 9537
imp 511 89
all 9683
spec 378 1 3095
spec 377 226 9685
imp 9594 236
all 9687
imp 2234 9688
imp 9688 2234
imp 9690 89
imp 9689 9691
spec 897 5 3095
mp 9689 3095 3095
intro 9694
intro 9695
mp 9692 9693 9696
intro 9697
dne 9698
imp 2316 2019
imp 2019 2316
imp 9701 89
imp 9700 9702
mp 9701 3095 3095
intro 9704
intro 9705
mp 9703 3095 9706
intro 9707
dne 9708
mp 2019 9709 3095
mp 2316 3095 9710
intro 9711
mp 2234 9699 9712
spec 9687 1 9713
mp 511 9714 3095
imp 9594 9488
+ 385 335
= 559 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 874 9724
all 9725
spec 604 5 3095
spec 9726 226 9727
spec 9716 1 9728
mp 511 9729 3095
mp 8000 9538 9730
subst 7807 1 51 9715 9731
mp 9571 3095 9732
intro 9733
gen 9734
mp 9684 9686 9735
intro 9736
dne 9737
mp 9681 9682 9738
mp 9564 9674 9739
mp 2015 3095 9740
intro 9741
= 7800 7880
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 7903 7807
imp 9749 9750
spec 9533 0 9534
spec 9751 1 9752
mp 9469 9753 9511
spec 8001 0 9537
mp 2023 3095 3829
intro 9756
dne 9757
mp 2019 9758 3095
mp 520 9547 9759
mp 524 9541 9760
mp 7951 9755 9761
mp 7903 9754 9762
mp 2015 3095 9763
intro 9764
mp 2234 9742 9765
intro 9766
dne 9767
intro 9768
mp 2026 9557 9769
intro 9770
gen 9771
gen 9772
mp 2031 9454 9773
intro 9774
imp 2088 89
all 9776
imp 9777 89
imp 2004 9778
all 9779
imp 2074 89
all 9781
imp 9782 89
ind 2004
spec 9781 51 3095
spec 1936 1 3095
mp 1936 9785 9786
intro 9787
mp 9783 9784 9788
imp 7047 89
all 9790
imp 9791 89
spec 9790 8590 3095
s 7148
+ 9794 1
= 9795 7022
imp 9796 89
all 9797
imp 9798 89
+ 7027 7148
= 17 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9799 9805
imp 9806 89
imp 9807 89
imp 7019 9808
imp 9809 89
imp 9810 89
imp 1905 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 2138 9819
s 8250
+ 9821 1
= 9822 1823
imp 9823 89
all 9824
imp 9825 89
+ 1828 8250
= 17 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 9826 9832
imp 9833 89
imp 9834 89
imp 7059 9835
imp 9836 89
imp 9837 89
imp 1905 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 2763 9846
all 9847
spec 2000 17 3095
spec 9848 5 9849
spec 9820 1 9850
mp 1967 9851 3095
mp 1997 9793 9852
intro 9853
mp 9792 3095 9854
intro 9855
gen 9856
mp 2003 3095 9857
intro 9858
dne 9859
intro 9860
gen 9861
mp 9780 9789 9862
gen 9863
mp 2006 9775 9864
intro 9865
* 137 784
s 9867
+ 9868 1
= 9869 7022
imp 9870 89
all 9871
imp 9872 89
+ 7027 9867
= 17 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9873 9879
imp 9880 89
imp 9881 89
imp 7019 9882
imp 9883 89
imp 9884 89
imp 1905 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
= 179 1744
imp 9894 89
all 9895
imp 9896 89
imp 9897 2361
all 9898
all 9899
* 385 1205
s 9901
+ 9902 1
* 9115 5
s 9904
= 9903 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 9901
= 17 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
imp 9918 89
imp 9900 9919
imp 9920 89
imp 9921 89
imp 1905 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
= 7 1389
imp 9931 89
all 9932
imp 9933 89
* 1 1389
+ 9935 5
= 784 9936
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
imp 9934 9941
imp 9942 89
imp 9943 1204
imp 9897 9944
all 9945
all 9946
imp 9947 89
imp 9918 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
* 9145 5
s 9956
= 406 9957
imp 9958 89
all 9959
imp 9960 89
* 1 9957
+ 9962 122
= 17 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9961 9968
imp 9969 89
imp 1518 1204
imp 9022 9971
all 9972
all 9973
imp 9974 89
imp 9970 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
= 1686 1655
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 1653 9988
imp 9989 89
imp 9990 1204
imp 1647 9991
all 9992
all 9993
imp 9994 89
imp 1643 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
all 10003
all 10004
spec 1678 5 3095
spec 10005 1 10006
spec 1676 291 10007
spec 9983 8701 10008
imp 9022 4561
all 10010
all 10011
* 784 1210
s 10013
+ 10014 1
= 10015 9957
imp 10016 89
all 10017
imp 10018 89
+ 9962 10013
= 17 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10019 10025
imp 10026 89
imp 10027 89
imp 10012 10028
imp 10029 89
imp 10030 89
imp 1905 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
= 179 4409
imp 10040 89
all 10041
imp 10042 89
imp 10043 4594
all 10044
all 10045
* 1205 1686
s 10047
+ 10048 1
s 1744
* 10050 5
s 10051
= 10049 10052
imp 10053 89
all 10054
imp 10055 89
* 1 10052
+ 10057 10047
= 17 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10056 10063
imp 10064 89
imp 10065 89
imp 10046 10066
imp 10067 89
imp 10068 89
imp 1905 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
= 122 1898
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 1897 10082
imp 10083 89
= 385 4553
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 4552 10089
imp 10090 89
imp 8870 10091
imp 9022 10092
all 10093
all 10094
= 122 10020
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10019 10100
imp 10101 89
imp 10102 89
imp 10095 10103
imp 10104 89
imp 10105 89
imp 10084 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
spec 10075 5 3095
spec 10109 1 3095
= 227 9352
imp 10114 89
all 10115
imp 10116 89
+ 9357 51
= 137 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 10117 10123
imp 10124 89
= 279 1233
imp 10126 89
all 10127
imp 10128 89
= 279 3491
imp 10130 89
all 10131
imp 10132 89
* 51 137
s 10134
= 7 10135
imp 10136 89
all 10137
imp 10138 89
* 1 10135
+ 10140 5
= 385 10141
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
imp 10139 10146
imp 10147 89
imp 10148 9348
imp 10133 10149
spec 9946 0 3095
spec 10150 51 10151
spec 289 385 3095
mp 10129 10152 10153
mp 10125 10154 3095
mp 1905 3095 10155
= 5 1205
imp 10157 89
* 1247 385
s 10159
= 2348 10160
imp 10161 89
all 10162
imp 10163 89
* 1 10160
+ 10165 2346
= 784 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 10164 10171
imp 10172 89
+ 1247 1
= 10174 1744
imp 10175 89
all 10176
imp 10177 89
= 986 2420
imp 10179 89
all 10180
imp 10181 89
* 985 784
s 10183
= 7 10184
imp 10185 89
all 10186
imp 10187 89
* 1 10184
+ 10189 5
= 1205 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10188 10195
imp 10196 89
imp 10197 2538
imp 10182 10198
* 1 1210
imp 1662 9943
imp 10043 10201
all 10202
spec 10203 6 3095
spec 10199 10200 10204
= 986 6
imp 10206 89
all 10207
imp 10208 89
imp 9056 10209
spec 185 6 3095
spec 10210 1205 10211
mp 2345 10212 3095
mp 10178 10205 10213
* 291 784
s 10215
= 7 10216
imp 10217 89
all 10218
imp 10219 89
* 1 10216
+ 10221 5
= 1205 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10220 10227
imp 10228 89
= 4548 10184
imp 10230 89
all 10231
imp 10232 89
+ 10189 4546
= 1205 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
imp 10229 10241
imp 2523 10242
* 1247 1205
s 10244
= 4581 10245
imp 10246 89
all 10247
imp 10248 89
* 1 10245
+ 10250 4579
= 1210 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10249 10256
imp 10257 89
imp 1662 10258
imp 4748 10259
all 10260
spec 10261 5 3095
spec 10243 1 10262
mp 2345 10263 3095
all 10203
= 179 4749
imp 10266 89
all 10267
imp 10268 89
imp 10269 1696
all 10270
all 10271
= 406 2420
imp 10273 89
all 10274
imp 10275 89
imp 1589 10229
imp 10276 10277
imp 10272 10278
= 179 4879
imp 10280 89
all 10281
imp 10282 89
* 178 1686
s 10284
= 7 10285
imp 10286 89
all 10287
imp 10288 89
* 1 10285
+ 10290 5
= 1721 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10289 10296
imp 10297 89
imp 10298 1662
imp 10283 10299
all 10300
all 10301
imp 9943 1662
imp 10043 10303
imp 10302 10304
all 10305
* 178 1721
s 10307
= 7 10308
imp 10309 89
all 10310
imp 10311 89
* 1 10308
+ 10313 5
= 2397 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10312 10319
imp 10320 89
imp 10321 1695
imp 758 10322
all 10323
all 10324
imp 1518 1695
imp 692 10326
imp 10325 10327
all 10328
all 10329
* 178 2397
s 10331
= 7 10332
imp 10333 89
all 10334
imp 10335 89
* 1 10332
+ 10337 5
= 2541 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10336 10343
imp 10344 89
= 1721 1511
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 1509 10350
imp 10351 89
imp 10345 10352
imp 758 10353
all 10354
all 10355
= 1210 1608
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 1606 10361
imp 10362 89
imp 10363 10298
imp 692 10364
imp 10356 10365
all 10366
all 10367
all 10368
* 178 2541
s 10370
= 7 10371
imp 10372 89
all 10373
imp 10374 89
* 1 10371
+ 10376 5
= 2546 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10375 10382
imp 10383 89
imp 10384 1518
imp 758 10385
all 10386
all 10387
imp 1706 10321
imp 692 10389
imp 10388 10390
all 10391
all 10392
all 10393
all 10394
= 2990 1688
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 1685 10400
imp 10401 89
imp 10402 1518
imp 758 10403
all 10404
all 10405
= 2541 1511
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 1509 10411
imp 10412 89
imp 1706 10413
imp 692 10414
imp 10406 10415
all 10416
all 10417
all 10418
all 10419
all 10420
spec 1715 385 3095
spec 10421 137 10422
spec 10395 122 10423
spec 10369 17 10424
spec 10330 3491 10425
spec 10306 5 10426
spec 10279 1 10427
mp 10265 10428 3095
mp 9897 10429 3095
mp 1204 10430 3095
mp 9943 10264 10431
mp 10173 10214 10432
intro 10433
= 25 1210
imp 10435 89
all 10436
imp 10437 89
imp 429 9056
imp 131 10439
spec 220 5 3095
spec 10440 1205 10441
= 406 6
imp 10443 89
all 10444
imp 10445 89
imp 10446 131
spec 487 5 3095
spec 10447 1205 10448
mp 9897 10449 3095
mp 10438 10442 10450
mp 10158 10451 3095
mp 2345 10434 10452
mp 2360 3095 10453
intro 10454
* 17 1721
s 10456
+ 10457 1
* 1245 137
s 10459
= 10458 10460
imp 10461 89
all 10462
imp 10463 89
* 1 10460
+ 10465 10456
= 385 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10464 10471
imp 10472 89
subst 238 5 1205 3095 7127
s 2420
* 10475 137
s 10476
= 4548 10477
imp 10478 89
all 10479
imp 10480 89
* 1 10477
+ 10482 4546
= 385 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10481 10488
imp 10489 89
* 1744 122
s 10491
= 7 10492
imp 10493 89
all 10494
imp 10495 89
* 1 10492
+ 10497 5
= 137 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10496 10503
imp 10504 89
= 4824 10492
imp 10506 89
all 10507
imp 10508 89
+ 10497 1205
= 137 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10509 10515
imp 10516 89
* 2420 137
s 10518
= 1745 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 1210
= 385 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
= 7 10519
imp 10533 89
all 10534
imp 10535 89
+ 10524 5
= 385 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
= 1205 1
imp 10544 10545
imp 10532 10546
* 4409 385
s 10548
= 179 10549
imp 10550 89
all 10551
imp 10552 89
* 1 10549
+ 10554 17
= 784 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10553 10560
imp 10561 89
= 7 10549
imp 10563 89
all 10564
imp 10565 89
+ 10554 5
= 784 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10566 10572
imp 10573 89
imp 10574 114
imp 10562 10575
all 10576
= 179 10216
imp 10578 89
all 10579
imp 10580 89
+ 10221 17
= 1205 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10581 10587
imp 10588 89
imp 10229 114
imp 10589 10590
all 10591
all 10592
= 1210 1462
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 1460 10598
imp 10599 89
= 1210 1582
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 1581 10605
imp 10606 89
imp 10607 114
imp 10600 10608
all 10609
all 10610
all 10611
spec 1595 122 3095
spec 10612 17 10613
spec 10593 1205 10614
spec 10577 784 10615
spec 10547 1 10616
* 1744 385
s 10618
= 4824 10619
imp 10620 89
all 10621
imp 10622 89
* 1 10619
+ 10624 1205
= 784 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10623 10630
imp 10631 89
= 1745 1744
imp 10633 89
all 10634
imp 10635 89
= 2421 2420
imp 10637 89
all 10638
imp 10639 89
* 2420 784
s 10641
= 7 10642
imp 10643 89
all 10644
imp 10645 89
* 1 10642
+ 10647 5
= 1205 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10646 10653
imp 10654 89
imp 10655 10544
imp 10640 10656
spec 10203 1205 3095
spec 10657 784 10658
spec 102 3491 3095
mp 10636 10659 10660
mp 10632 10661 3095
mp 10517 10617 10662
= 179 1425
imp 10664 89
all 10665
imp 10666 89
* 1 1425
+ 10668 17
= 385 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10667 10674
imp 10675 89
subst 10676 5 1205 3095 3095
mp 10505 10663 10677
subst 10490 784 1 10678 3095
subst 10473 1205 5 10474 10679
mp 2360 3095 10680
intro 10681
mp 10158 10455 10682
intro 10683
dne 10684
intro 10685
intro 10686
gen 10687
gen 10688
mp 9900 3095 10689
mp 9918 10690 3095
intro 10691
mp 9921 10156 10692
intro 10693
mp 9924 10113 10694
intro 10695
mp 10111 10112 10696
intro 10697
intro 10698
mp 9947 3095 3095
intro 10700
intro 10701
mp 9949 3095 10702
intro 10703
dne 10704
mp 9947 10699 10705
intro 10706
mp 9918 3095 3095
intro 10708
intro 10709
mp 9949 3095 10710
intro 10711
dne 10712
mp 9918 10707 10713
intro 10714
mp 9950 10715 3095
mp 10077 3095 10716
intro 10717
gen 10718
mp 9952 3095 10719
intro 10720
dne 10721
mp 10039 3095 10722
intro 10723
gen 10724
mp 9955 10009 10725
intro 10726
dne 10727
intro 10728
mp 1643 3095 3095
intro 10730
intro 10731
mp 1957 3095 10732
intro 10733
dne 10734
mp 1643 10729 10735
intro 10736
mp 1956 3095 3095
intro 10738
intro 10739
mp 1957 3095 10740
intro 10741
dne 10742
mp 1956 10737 10743
intro 10744
mp 1958 3095 3095
intro 10746
intro 10747
mp 1960 3095 10748
intro 10749
dne 10750
mp 1958 10745 10751
intro 10752
mp 1960 3095 9299
intro 10754
dne 10755
mp 1905 10753 10756
intro 10757
mp 1961 10758 3095
mp 9930 3095 10759
intro 10760
gen 10761
mp 1963 3095 10762
intro 10763
dne 10764
mp 9893 3095 10765
intro 10766
gen 10767
mp 1966 3095 10768
intro 10769
dne 10770
intro 10771
gen 10772
gen 10773
gen 10774
mp 2001 9866 10775
intro 10776
= 51 1898
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 1897 10782
imp 10783 89
= 51 1197
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 1195 10789
imp 10790 89
* 5 137
s 10792
+ 10793 1
= 10794 1249
imp 10795 89
all 10796
imp 10797 89
+ 1254 10792
= 51 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10798 10804
imp 10805 89
imp 10791 10806
imp 1189 10807
all 10808
all 10809
imp 10784 89
imp 10810 10811
imp 10812 89
imp 10813 89
imp 10784 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
spec 1934 51 3095
s 940
= 227 10821
imp 10822 89
all 10823
imp 10824 89
* 1 10821
+ 10826 51
= 51 10827
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10825 10832
imp 10833 89
* 178 51
s 10835
= 7 10836
imp 10837 89
all 10838
imp 10839 89
* 1 10836
+ 10841 5
= 51 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10840 10847
imp 10848 89
s 8592
+ 10850 1
* 1247 51
s 10852
= 10851 10853
imp 10854 89
all 10855
imp 10856 89
* 1 10853
+ 10858 8592
= 51 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10857 10864
imp 10865 89
imp 10849 10866
imp 1189 10867
all 10868
all 10869
imp 10834 89
imp 10870 10871
imp 10872 89
imp 10873 89
imp 10834 10874
imp 10875 89
spec 10817 51 3095
= 8494 10821
spec 10823 0 3095
= 1 10821
= 10821 1
= 10821 203
refl 10821
law 10883
subst 10882 940 51 7688 10884
subst 10881 226 8498 8514 10885
subst 10880 10821 8498 10886 10884
subst 8497 8498 10821 10887 8523
mp 10878 10879 10888
intro 10889
mp 10825 3095 10890
* 0 10821
+ 10892 51
= 51 10893
spec 10829 0 3095
= 1 10893
= 10893 1
+ 0 51
spec 3 51 3095
= 10893 7544
= 10892 1
* 0 8498
spec 49 8498 3095
= 10892 48
refl 10892
law 10905
subst 10904 10821 8498 10886 10906
subst 10901 10902 0 10903 10907
refl 10893
law 10909
subst 10900 10892 0 10908 10910
subst 10897 10898 51 10899 10911
subst 10896 10893 51 10912 10910
mp 10894 10895 10913
intro 10914
mp 10831 10891 10915
intro 10916
mp 10834 3095 10917
= 179 17
imp 10919 89
all 10920
imp 10921 89
spec 191 5 3095
= 2 17
imp 10924 89
all 10925
imp 10926 89
= 406 0
imp 10928 89
all 10929
imp 10930 89
imp 107 9056
imp 10931 10932
spec 9065 0 9066
spec 10933 5 10934
mp 1189 10935 3095
spec 107 5 3095
mp 10927 10936 10937
mp 10922 10923 10938
intro 10939
dne 10940
intro 10941
intro 10942
gen 10943
gen 10944
mp 10870 3095 10945
mp 10834 10946 10917
intro 10947
mp 10873 10918 10948
intro 10949
mp 10876 10877 10950
intro 10951
mp 10819 10820 10952
intro 10953
gen 10954
mp 1937 10777 10955
intro 10956
imp 1848 89
all 10958
imp 10959 89
imp 1889 10960
all 10961
= 1210 0
* 1205 178
= 1 10964
imp 10963 10965
= 279 1686
imp 10967 89
all 10968
imp 10969 89
= 7 1686
imp 10971 89
all 10972
imp 10973 89
+ 3239 5
* 1210 291
= 10975 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10974 10981
imp 10982 89
imp 10970 10983
imp 10984 89
imp 10966 10985
imp 10986 89
= 4824 5
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 10987 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 1262
imp 10997 89
imp 10999 1276
imp 11000 89
imp 10998 11001
imp 11002 89
imp 1204 11003
imp 1189 11004
all 11005
all 11006
imp 11007 2063
imp 11008 89
imp 11009 89
imp 1185 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
ind 1889
spec 11019 0 3095
imp 10987 1239
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 1262
imp 11028 89
imp 11030 1276
imp 11031 89
imp 11029 11032
imp 11033 89
imp 1204 11034
imp 1189 11035
all 11036
all 11037
imp 11038 1285
imp 11039 89
imp 11040 89
imp 1185 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 1717 1208
= 1731 1221
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 1729 11055
imp 11056 89
imp 1725 11057
imp 11058 89
imp 11050 11059
imp 11060 89
imp 11061 1239
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 1262
imp 11066 89
imp 11068 1276
imp 11069 89
imp 11067 11070
imp 11071 89
imp 1204 11072
imp 1189 11073
all 11074
all 11075
imp 11076 1285
imp 11077 89
imp 11078 89
imp 1185 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
all 11087
spec 1298 17 3095
spec 11088 5 11089
spec 11049 1 11090
mp 1296 11023 11091
intro 11092
mp 11021 11022 11093
imp 7016 2438
all 11095
all 11096
imp 11097 7036
imp 11098 89
imp 11099 89
imp 1185 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
spec 11109 1 3095
imp 2092 2438
all 11113
all 11114
imp 11115 2127
imp 11116 89
imp 11117 89
imp 1185 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
= 1 1791
imp 6221 11127
= 279 1205
imp 11129 89
all 11130
imp 11131 89
+ 2278 5
* 784 383
= 11133 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 6503 11139
imp 11140 89
imp 11132 11141
imp 11142 89
imp 11128 11143
imp 11144 89
imp 6834 89
imp 11145 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11152 11108
imp 11126 11153
imp 1817 4427
all 11155
all 11156
imp 11157 1837
imp 11158 89
imp 11159 89
imp 1185 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 1264 11168
imp 4441 11169
all 11170
imp 10987 1807
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 1817 4473
all 11178
all 11179
imp 11180 1837
imp 11181 89
imp 11182 89
imp 1185 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 11177 11191
imp 4487 11192
all 11193
all 11194
imp 1717 1780
= 1731 1791
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 1729 11201
imp 11202 89
imp 1725 11203
imp 11204 89
imp 11196 11205
imp 11206 89
imp 11207 1807
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 1817 4517
all 11214
all 11215
imp 11216 1837
imp 11217 89
imp 11218 89
imp 1185 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11213 11227
imp 4531 11228
all 11229
all 11230
all 11231
spec 1854 137 3095
spec 11232 122 11233
spec 11195 17 11234
spec 11171 5 11235
spec 11154 1 11236
mp 1777 11237 3095
mp 1813 11238 3095
mp 1848 11112 11239
intro 11240
mp 11111 3095 11241
intro 11242
spec 11109 203 3095
= 986 7022
imp 11245 89
all 11246
imp 11247 89
+ 7027 291
= 17 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11248 11254
imp 11255 89
imp 11256 89
imp 11097 11257
imp 11258 89
imp 11259 89
imp 1185 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11151 11268
imp 11126 11269
imp 11157 1868
imp 11271 89
imp 11272 89
imp 1185 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 1244 11281
imp 4441 11282
all 11283
imp 11180 1868
imp 11285 89
imp 11286 89
imp 1185 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11176 11295
imp 4487 11296
all 11297
all 11298
imp 11216 1868
imp 11300 89
imp 11301 89
imp 1185 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11212 11310
imp 4531 11311
all 11312
all 11313
all 11314
spec 1885 137 3095
spec 11315 122 11316
spec 11299 17 11317
spec 11284 5 11318
spec 11270 1 11319
mp 1777 11320 3095
mp 1812 11321 3095
mp 1879 11244 11322
intro 11323
mp 11111 3095 11324
intro 11325
mp 1813 11243 11326
intro 11327
dne 11328
mp 11111 3095 11329
intro 11330
gen 11331
mp 1888 3095 11332
intro 11333
dne 11334
intro 11335
gen 11336
mp 10962 11094 11337
gen 11338
gen 11339
gen 11340
mp 1893 10957 11341
intro 11342
+ 1821 1
= 11344 7022
imp 11345 89
all 11346
imp 11347 89
+ 7027 383
= 17 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
imp 11356 89
imp 11097 11357
imp 11358 89
imp 11359 89
imp 1185 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 9897 4427
all 11369
all 11370
+ 7020 1
= 11372 9905
imp 11373 89
all 11374
imp 11375 89
+ 9910 386
= 17 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11376 11382
imp 11383 89
imp 11384 89
imp 11371 11385
imp 11386 89
imp 11387 89
imp 1185 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11384 9948
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
spec 9983 178 10008
imp 9022 4767
all 11405
all 11406
+ 9115 1
= 11408 9957
imp 11409 89
all 11410
imp 11411 89
+ 9962 1233
= 17 11413
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 11412 11418
imp 11419 89
imp 11420 89
imp 11407 11421
imp 11422 89
imp 11423 89
imp 1185 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 10043 4897
all 11433
all 11434
+ 9145 1
= 11436 10052
imp 11437 89
all 11438
imp 11439 89
+ 10057 3491
= 17 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11440 11446
imp 11447 89
imp 11448 89
imp 11435 11449
imp 11450 89
imp 11451 89
imp 1185 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
* 1210 1233
= 1 11461
imp 1717 11462
* 1686 3491
= 1731 11464
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 1729 11469
imp 11470 89
imp 1725 11471
imp 11472 89
imp 11463 11473
imp 11474 89
imp 11475 1750
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 11384
imp 11480 89
= 2365 9905
imp 11483 89
all 11484
imp 11485 89
+ 9910 385
= 17 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 11486 11492
imp 11493 89
imp 11482 11494
imp 11495 89
imp 11481 11496
imp 11497 89
= 122 1178
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 1176 11503
imp 11504 89
= 385 1255
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 1253 11510
imp 11511 89
imp 4760 11512
= 385 1269
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 1268 11518
imp 11519 89
imp 4762 11520
imp 11521 89
imp 11513 11522
imp 11523 89
imp 8870 11524
imp 9022 11525
all 11526
all 11527
= 122 11413
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11412 11533
imp 11534 89
imp 11535 89
imp 11528 11536
imp 11537 89
imp 11538 89
imp 11505 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
spec 11458 5 3095
spec 11542 1 3095
= 279 9352
imp 11547 89
all 11548
imp 11549 89
+ 9357 0
= 137 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11550 11556
imp 11557 89
spec 10150 0 10151
mp 10129 11559 10153
mp 11558 11560 3095
mp 1185 3095 11561
= 1246 10160
imp 11563 89
all 11564
imp 11565 89
+ 10165 6
= 784 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
spec 10199 203 10204
mp 10178 11575 10213
imp 4420 11574
= 7 10160
imp 11578 89
all 11579
imp 11580 89
+ 10165 5
= 784 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 4422 11589
imp 11590 89
imp 11577 11591
= 1 4397
imp 2984 11593
* 2541 383
= 4449 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 2550 11600
imp 11601 89
imp 2989 11602
imp 11603 89
imp 11594 11604
imp 11605 89
imp 11606 4755
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
= 1246 10184
imp 11612 89
all 11613
imp 11614 89
+ 10189 6
= 1205 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11615 11621
imp 11622 89
imp 11611 11623
imp 11611 89
imp 11625 10197
imp 11626 89
imp 11624 11627
imp 11628 89
imp 10229 11629
imp 2523 11630
= 1246 10245
imp 11632 89
all 11633
imp 11634 89
+ 10250 6
= 1210 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
imp 4890 11643
= 7 10245
imp 11645 89
all 11646
imp 11647 89
+ 10250 5
= 1210 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11648 11654
imp 11655 89
imp 4892 11656
imp 11657 89
imp 11644 11658
imp 11659 89
imp 1662 11660
imp 4748 11661
all 11662
spec 11663 5 3095
spec 11631 1 11664
mp 2345 11665 3095
mp 9943 11666 10431
mp 11577 3095 3095
intro 11668
intro 11669
mp 11592 11667 11670
intro 11671
dne 11672
mp 4420 11673 3095
mp 11574 11576 11674
intro 11675
mp 4421 3095 11676
spec 10199 1 10204
mp 10178 11678 10213
mp 11590 3095 3095
intro 11680
intro 11681
mp 11592 11667 11682
intro 11683
dne 11684
mp 4422 11685 3095
mp 11589 11679 11686
intro 11687
mp 4423 11677 11688
intro 11689
intro 11690
mp 2345 11691 10452
mp 4426 3095 11692
intro 11693
* 2397 6
= 1 11695
imp 2984 11696
= 4449 4864
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 2550 11702
imp 11703 89
imp 2989 11704
imp 11705 89
imp 11697 11706
imp 11707 89
imp 11708 4755
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
= 10174 10460
imp 11714 89
all 11715
imp 11716 89
+ 10465 178
= 385 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 11717 11723
imp 11724 89
imp 11713 11725
imp 11713 89
= 179 10460
imp 11728 89
all 11729
imp 11730 89
+ 10465 17
= 385 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11731 11737
imp 11738 89
imp 11727 11739
imp 11740 89
imp 11726 11741
imp 11742 89
* 2397 2420
= 1 11744
imp 2984 11745
* 2541 4409
= 4449 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 2550 11752
imp 11753 89
imp 2989 11754
imp 11755 89
imp 11746 11756
imp 11757 89
imp 11758 4755
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
= 1246 10477
imp 11764 89
all 11765
imp 11766 89
+ 10482 6
= 385 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11767 11773
imp 11774 89
imp 11763 11775
imp 11763 89
= 7 10477
imp 11778 89
all 11779
imp 11780 89
+ 10482 5
= 385 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11781 11787
imp 11788 89
imp 11777 11789
imp 11790 89
imp 11776 11791
imp 11792 89
subst 11793 784 1 10678 3095
subst 11743 1205 5 10474 11794
mp 4426 3095 11795
intro 11796
mp 10158 11694 11797
intro 11798
dne 11799
intro 11800
intro 11801
gen 11802
gen 11803
mp 11371 3095 11804
mp 11384 11805 3095
intro 11806
mp 11387 11562 11807
intro 11808
mp 11390 11546 11809
intro 11810
mp 11544 11545 11811
intro 11812
intro 11813
intro 3095
mp 11481 3095 11815
mp 11480 3095 3095
intro 11817
dne 11818
intro 11819
mp 11495 11816 11820
intro 11821
mp 11498 11814 11822
intro 11823
mp 11397 3095 10702
intro 11825
dne 11826
mp 9947 11824 11827
intro 11828
mp 11384 3095 3095
intro 11830
intro 11831
mp 11397 3095 11832
intro 11833
dne 11834
mp 11384 11829 11835
intro 11836
mp 11398 11837 3095
mp 11460 3095 11838
intro 11839
gen 11840
mp 11400 3095 11841
intro 11842
dne 11843
mp 11432 3095 11844
intro 11845
gen 11846
mp 11403 11404 11847
intro 11848
dne 11849
intro 11850
mp 1767 3095 10732
intro 11852
dne 11853
mp 1643 11851 11854
intro 11855
mp 1765 3095 3095
intro 11857
intro 11858
mp 1767 3095 11859
intro 11860
dne 11861
mp 1765 11856 11862
intro 11863
mp 1768 3095 3095
intro 11865
intro 11866
mp 1770 3095 11867
intro 11868
dne 11869
mp 1768 11864 11870
intro 11871
mp 1185 3095 3095
intro 11873
intro 11874
mp 1770 3095 11875
intro 11876
dne 11877
mp 1185 11872 11878
intro 11879
mp 1771 11880 3095
mp 11396 3095 11881
intro 11882
gen 11883
mp 1773 3095 11884
intro 11885
dne 11886
mp 11368 3095 11887
intro 11888
gen 11889
mp 1776 3095 11890
intro 11891
dne 11892
intro 11893
intro 11894
gen 11895
gen 11896
gen 11897
gen 11898
gen 11899
mp 1886 11343 11900
intro 11901
= 384 7022
imp 11903 89
all 11904
imp 11905 89
+ 7027 137
= 17 11907
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 11906 11912
imp 11913 89
imp 11914 89
imp 11097 11915
imp 11916 89
imp 11917 89
imp 1185 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11494 89
imp 11371 11927
imp 11928 89
imp 11929 89
imp 1185 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11494 9948
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
spec 9983 17 10008
= 1234 9957
imp 11947 89
all 11948
imp 11949 89
+ 9962 784
= 17 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11950 11956
imp 11957 89
imp 11958 89
imp 11407 11959
imp 11960 89
imp 11961 89
imp 1185 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
= 4824 10052
imp 11971 89
all 11972
imp 11973 89
+ 10057 1205
= 17 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 11982 89
imp 11435 11983
imp 11984 89
imp 11985 89
imp 1185 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
= 122 11951
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11950 11999
imp 12000 89
imp 12001 89
imp 11528 12002
imp 12003 89
imp 12004 89
imp 11505 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
spec 11992 5 3095
spec 12008 1 3095
mp 11494 11805 3095
intro 12013
mp 11929 11562 12014
intro 12015
mp 11932 12012 12016
intro 12017
mp 12010 12011 12018
intro 12019
intro 12020
mp 11481 3095 11820
mp 11495 12022 11815
intro 12023
mp 11498 12021 12024
intro 12025
mp 11939 3095 10702
intro 12027
dne 12028
mp 9947 12026 12029
intro 12030
mp 11494 3095 3095
intro 12032
intro 12033
mp 11939 3095 12034
intro 12035
dne 12036
mp 11494 12031 12037
intro 12038
mp 11940 12039 3095
mp 11994 3095 12040
intro 12041
gen 12042
mp 11942 3095 12043
intro 12044
dne 12045
mp 11970 3095 12046
intro 12047
gen 12048
mp 11945 11946 12049
intro 12050
dne 12051
intro 12052
mp 1643 12053 11854
intro 12054
mp 1765 12055 11862
intro 12056
mp 1768 12057 11870
intro 12058
mp 1185 12059 11878
intro 12060
mp 1771 12061 3095
mp 11938 3095 12062
intro 12063
gen 12064
mp 1773 3095 12065
intro 12066
dne 12067
mp 11926 3095 12068
intro 12069
gen 12070
mp 1776 3095 12071
intro 12072
dne 12073
intro 12074
intro 12075
gen 12076
gen 12077
gen 12078
gen 12079
gen 12080
mp 1855 11902 12081
intro 12082
* 291 1205
s 12084
= 7 12085
imp 12086 89
all 12087
imp 12088 89
* 1 12085
+ 12090 5
= 1210 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 12089 12096
imp 12097 89
imp 12098 89
all 12099
imp 1695 89
all 12101
imp 12102 89
= 1721 1197
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 1195 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
all 12113
spec 1352 784 3095
spec 12114 385 12115
spec 12103 5 12116
= 179 12085
imp 12118 89
all 12119
imp 12120 89
+ 12090 17
= 1210 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12121 12127
imp 12128 89
* 383 1210
s 12130
= 7 12131
imp 12132 89
all 12133
imp 12134 89
* 1 12131
+ 12136 5
= 1686 12137
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
imp 12135 12142
imp 12143 89
* 383 784
s 12145
= 179 12146
imp 12147 89
all 12148
imp 12149 89
* 1 12146
+ 12151 17
= 1205 12152
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 12150 12157
imp 12158 89
= 7 12146
imp 12160 89
all 12161
imp 12162 89
+ 12151 5
= 1205 12164
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 12163 12169
imp 12170 89
imp 12171 114
imp 12159 12172
* 386 1205
s 12174
= 179 12175
imp 12176 89
all 12177
imp 12178 89
* 1 12175
+ 12180 17
= 1210 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12179 12186
imp 12187 89
= 7 12175
imp 12189 89
all 12190
imp 12191 89
+ 12180 5
= 1210 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12192 12198
imp 12199 89
imp 12200 114
imp 12188 12201
all 12202
* 291 1210
s 12204
= 179 12205
imp 12206 89
all 12207
imp 12208 89
* 1 12205
+ 12210 17
= 1686 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12209 12216
imp 12217 89
= 7 12205
imp 12219 89
all 12220
imp 12221 89
+ 12210 5
= 1686 12223
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 12222 12228
imp 12229 89
imp 12230 114
imp 12218 12231
all 12232
all 12233
= 1721 1462
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 1460 12239
imp 12240 89
= 1721 1582
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 1581 12246
imp 12247 89
imp 12248 114
imp 12241 12249
all 12250
all 12251
all 12252
spec 1595 385 3095
spec 12253 137 12254
spec 12234 17 12255
spec 12203 1 12256
spec 12173 5 12257
= 406 137
imp 12259 89
all 12260
imp 12261 89
= 384 385
imp 12263 89
all 12264
imp 12265 89
imp 12144 12171
imp 12266 12267
imp 1647 10299
all 12269
spec 12270 17 3095
spec 12268 1 12271
mp 12262 12272 3095
mp 12098 12273 3095
mp 9001 12258 12274
mp 9187 12275 3095
subst 12144 1 5 12276 3095
mp 12129 3095 12277
intro 12278
gen 12279
mp 12100 12117 12280
intro 12281
dne 12282
intro 12283
intro 12284
intro 12285
gen 12286
gen 12287
gen 12288
gen 12289
gen 12290
gen 12291
gen 12292
mp 1716 12083 12293
intro 12294
imp 1376 252
imp 283 12296
all 12297
+ 7848 1
= 12299 5
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12298 12304
imp 12305 89
imp 12306 89
imp 283 12307
imp 12308 89
imp 12309 89
all 12310
+ 784 122
+ 12312 1
= 12313 5
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 1322 12318
imp 12319 89
imp 12320 89
imp 283 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
spec 1332 123 3095
spec 12326 5 12327
= 384 2113
imp 12329 89
all 12330
imp 12331 89
+ 2118 137
= 17 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 12332 12338
imp 12339 89
imp 1695 1204
imp 2092 12341
all 12342
all 12343
imp 12344 89
imp 12340 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 1662 1615
imp 1647 12354
all 12355
all 12356
imp 12357 89
all 12358
= 8239 5
imp 12360 89
all 12361
imp 12362 89
= 8 385
imp 12364 89
all 12365
imp 12366 89
imp 12367 252
imp 283 12368
all 12369
+ 784 1
= 12371 5
imp 12372 89
all 12373
imp 12374 89
imp 1695 1615
imp 2092 12376
all 12377
all 12378
imp 12379 89
all 12380
imp 12381 89
imp 12375 12382
imp 12370 12383
imp 283 12384
= 9043 5
imp 12386 89
all 12387
imp 12388 89
imp 10298 1615
imp 758 12390
all 12391
all 12392
imp 12393 89
all 12394
imp 12395 89
imp 12389 12396
imp 1322 12397
imp 283 12398
all 12399
= 2397 1511
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 1509 12405
imp 12406 89
imp 12407 1615
imp 758 12408
all 12409
all 12410
imp 12411 89
all 12412
imp 12413 89
imp 9052 12414
imp 1322 12415
imp 283 12416
all 12417
all 12418
spec 1628 137 3095
spec 12419 122 12420
spec 12400 17 12421
spec 12385 1 12422
mp 283 12423 3095
mp 12298 12424 3095
= 8239 7848
imp 12426 89
all 12427
imp 12428 89
= 12371 12312
imp 12430 89
all 12431
imp 12432 89
imp 12317 12375
imp 12433 12434
= 9043 17
imp 12436 89
all 12437
imp 12438 89
imp 118 12389
imp 12439 12440
all 12441
spec 135 137 3095
spec 12442 8160 12443
spec 12435 1 12444
= 8160 8160
spec 12427 5 3095
refl 8160
law 12448
mp 12446 12447 12449
intro 12450
mp 12429 12445 12451
mp 12303 12452 3095
mp 12363 12425 12453
imp 10298 1204
imp 2345 12455
all 12456
all 12457
imp 12458 89
imp 2380 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
* 386 122
s 12468
= 384 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 137
= 5 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
= 137 9936
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 9934 12487
imp 12488 89
= 122 9936
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 9934 12494
imp 12495 89
imp 12489 12496
imp 2092 12497
all 12498
all 12499
imp 12500 89
imp 12482 12501
imp 12502 89
imp 12503 89
all 12504
imp 12367 235
imp 283 12506
all 12507
= 8 784
imp 12509 89
all 12510
imp 12511 89
imp 12512 1493
imp 283 12513
all 12514
* 1233 137
s 12516
= 179 12517
imp 12518 89
all 12519
imp 12520 89
* 1 12517
+ 12522 17
= 5 12523
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 12521 12528
imp 12529 89
= 385 1511
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 1509 12535
imp 12536 89
imp 12537 1525
imp 2345 12538
all 12539
all 12540
imp 12541 89
imp 12530 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 1319 12547
imp 12515 12548
imp 334 12549
imp 1319 1380
imp 283 12551
all 12552
= 5 9180
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
imp 9179 12558
imp 12559 89
= 784 1655
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 1653 12565
imp 12566 89
= 122 1655
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 1653 12572
imp 12573 89
imp 12567 12574
imp 758 12575
all 12576
all 12577
imp 12578 89
imp 12560 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 1376 12584
imp 12553 12585
imp 1372 12586
all 12587
spec 1541 1 3095
spec 1540 5 12589
spec 12588 122 12590
spec 12550 17 12591
mp 358 12592 3095
mp 12508 12593 3095
= 12313 17
imp 12595 89
all 12596
imp 12597 89
= 123 12312
imp 12599 89
all 12600
imp 12601 89
+ 1205 137
= 138 12603
imp 12604 89
all 12605
imp 12606 89
+ 12603 1
= 12608 5
imp 12609 89
all 12610
imp 12611 89
imp 12612 1600
imp 12607 12613
= 8239 17
imp 12615 89
all 12616
imp 12617 89
imp 118 12363
imp 12618 12619
all 12620
spec 135 17 3095
spec 12621 7848 12622
spec 12614 5 12623
+ 17 385
= 12625 7848
spec 12600 385 3095
spec 7306 385 7307
mp 12626 12627 12628
intro 12629
mp 12602 12624 12630
mp 12598 12631 3095
mp 127 12594 12632
= 1234 3493
imp 12634 89
all 12635
imp 12636 89
+ 3498 784
= 17 12638
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 12637 12643
imp 12644 89
imp 10321 1204
imp 4545 12646
all 12647
all 12648
imp 12649 89
imp 12645 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
spec 12656 1 3095
imp 1695 12496
imp 2092 12660
all 12661
all 12662
imp 12663 89
imp 12482 12664
imp 12665 89
spec 12462 17 3095
mp 12482 3095 3095
= 385 10222
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
imp 10220 12673
imp 12674 89
= 137 10222
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
imp 10220 12680
imp 12681 89
imp 12675 12682
imp 2824 12683
= 385 1655
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 1653 12689
imp 12690 89
imp 12567 12691
imp 4545 12692
all 12693
spec 12694 5 3095
spec 12684 1 12695
mp 2092 12696 3095
* 291 1686
s 12698
= 7 12699
imp 12700 89
all 12701
imp 12702 89
* 1 12699
+ 12704 5
= 1721 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
imp 12712 12675
imp 2824 12713
imp 10321 12567
imp 4545 12715
all 12716
spec 12717 5 3095
spec 12714 1 12718
mp 2092 12719 3095
mp 1695 12720 3095
mp 12489 12697 12721
intro 12722
intro 12723
gen 12724
gen 12725
mp 12663 12668 12726
intro 12727
mp 12666 12667 12728
intro 12729
mp 12464 12659 12730
intro 12731
intro 12732
mp 12500 3095 3095
intro 12734
intro 12735
mp 12502 3095 12736
intro 12737
dne 12738
mp 12500 12733 12739
intro 12740
intro 12668
intro 12742
mp 12502 3095 12743
intro 12744
dne 12745
mp 12482 12741 12746
intro 12747
mp 12503 12748 3095
mp 12658 3095 12749
intro 12750
gen 12751
mp 12505 12633 12752
intro 12753
dne 12754
mp 12467 3095 12755
intro 12756
gen 12757
mp 12359 12454 12758
intro 12759
dne 12760
intro 12761
mp 12303 3095 3095
intro 12763
intro 12764
mp 12305 3095 12765
intro 12766
dne 12767
mp 12303 12762 12768
intro 12769
mp 12298 3095 3095
intro 12771
intro 12772
mp 12305 3095 12773
intro 12774
dne 12775
mp 12298 12770 12776
intro 12777
mp 12306 3095 3095
intro 12779
intro 12780
mp 12308 3095 12781
intro 12782
dne 12783
mp 12306 12778 12784
intro 12785
mp 283 3095 3095
intro 12787
intro 12788
mp 12308 3095 12789
intro 12790
dne 12791
mp 283 12786 12792
intro 12793
mp 12309 12794 3095
mp 12353 3095 12795
intro 12796
gen 12797
mp 12311 12328 12798
intro 12799
dne 12800
gen 12801
gen 12802
gen 12803
gen 12804
mp 1679 12295 12805
intro 12806
= 179 137
imp 12808 89
all 12809
imp 12810 89
imp 1662 12496
imp 12811 12812
all 12813
all 12814
imp 12815 89
all 12816
imp 12817 89
imp 1319 12818
all 12819
= 25 17
imp 12821 89
all 12822
imp 12823 89
spec 12819 5 3095
spec 102 5 3095
mp 12824 12825 12826
intro 12827
= 179 383
imp 12829 89
all 12830
imp 12831 89
imp 12832 12812
all 12833
all 12834
imp 12835 89
all 12836
imp 12837 89
imp 313 12838
imp 12819 12839
all 12840
imp 1189 1616
all 12842
all 12843
imp 12844 89
all 12845
imp 12846 89
imp 10927 12847
ind 12819
= 0 1197
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 1195 12854
imp 12855 89
imp 9943 12856
imp 1189 12857
all 12858
all 12859
spec 12845 0 3095
mp 12860 12861 10945
intro 12862
intro 12863
mp 12848 12849 12864
mp 1319 3095 3095
= 179 386
imp 12867 89
all 12868
imp 12869 89
imp 1695 1525
imp 12870 12871
all 12872
all 12873
imp 12874 89
all 12875
imp 12876 89
imp 10229 89
all 12878
imp 1662 89
all 12880
imp 12881 89
= 1686 1197
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 1195 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
all 12892
spec 1352 385 3095
spec 12893 137 12894
spec 12882 5 12895
imp 10298 12574
imp 1817 12897
all 12898
all 12899
imp 12900 89
all 12901
imp 12902 89
* 383 385
s 12904
= 179 12905
imp 12906 89
all 12907
imp 12908 89
* 1 12905
+ 12910 17
= 5 12911
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 12909 12916
imp 12917 89
imp 12691 12574
imp 1647 12919
all 12920
all 12921
imp 12922 89
imp 12918 12923
imp 12924 89
imp 12925 89
all 12926
imp 12367 2789
imp 283 12928
all 12929
* 386 784
s 12931
= 179 12932
imp 12933 89
all 12934
imp 12935 89
* 1 12932
+ 12937 17
= 5 12938
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 12936 12943
imp 12944 89
= 784 1688
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 1685 12950
imp 12951 89
= 122 1688
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 1685 12957
imp 12958 89
imp 12952 12959
imp 2092 12960
all 12961
all 12962
imp 12963 89
imp 12945 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12367 12969
imp 12930 12970
imp 754 12971
imp 1319 2265
imp 283 12973
all 12974
= 5 12122
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 12121 12980
imp 12981 89
= 1205 10291
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 10289 12987
imp 12988 89
= 122 10291
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 10289 12994
imp 12995 89
imp 12989 12996
imp 758 12997
all 12998
all 12999
imp 13000 89
imp 12982 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 12512 13006
imp 12975 13007
imp 1785 13008
all 13009
= 1210 1511
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 1509 13015
imp 13016 89
imp 13017 1525
imp 758 13018
all 13019
all 13020
imp 13021 89
imp 1503 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 1319 13027
imp 1496 13028
imp 334 13029
all 13030
all 13031
spec 1541 5 3095
spec 13032 122 13033
spec 13010 17 13034
spec 12972 1 13035
mp 1372 13036 3095
= 8 1205
imp 13038 89
all 13039
imp 13040 89
imp 13041 2789
imp 283 13042
spec 13043 1 3095
mp 283 13044 3095
= 138 784
imp 13046 89
all 13047
imp 13048 89
= 25 385
imp 13050 89
all 13051
imp 13052 89
imp 12363 118
imp 13053 13054
spec 135 1 3095
spec 134 122 13056
spec 13055 385 13057
mp 1376 13058 3095
mp 13049 13059 3095
mp 12512 13045 13060
intro 13061
intro 13062
gen 13063
mp 1383 13037 13064
= 9043 137
imp 13066 89
all 13067
imp 13068 89
imp 9052 118
imp 10438 13070
spec 134 784 13056
spec 13071 122 13072
* 383 1205
s 13074
= 7 13075
imp 13076 89
all 13077
imp 13078 89
* 1 13075
+ 13080 5
= 1210 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13079 13086
imp 13087 89
= 8 1210
imp 13089 89
all 13090
imp 13091 89
imp 13088 13092
= 8 1686
imp 13094 89
all 13095
imp 13096 89
imp 1695 13097
all 13098
= 8 1721
imp 13100 89
all 13101
imp 13102 89
imp 12110 13103
all 13104
all 13105
spec 1546 784 3095
spec 13106 385 13107
spec 13099 17 13108
spec 13093 1 13109
mp 10229 13110 3095
mp 13041 13073 13111
mp 13069 13112 3095
mp 1376 13065 13113
imp 10321 12959
imp 7016 13115
all 13116
all 13117
imp 13118 89
all 13119
imp 13120 89
spec 13119 1 3095
= 5 385
imp 13123 89
= 406 1205
imp 13125 89
all 13126
imp 13127 89
= 784 12223
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 12222 13133
imp 13134 89
= 137 12223
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 12222 13140
imp 13141 89
imp 13135 13142
imp 13128 13143
= 385 10291
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 10289 13149
imp 13150 89
imp 12989 13151
imp 2345 13152
all 13153
spec 13154 5 3095
spec 13144 1 13155
mp 1647 13156 3095
* 291 1721
s 13158
= 7 13159
imp 13160 89
all 13161
imp 13162 89
* 1 13159
+ 13164 5
= 2397 13165
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 13163 13170
imp 13171 89
imp 13172 13135
imp 13128 13173
imp 10345 12989
imp 2345 13175
all 13176
spec 13177 5 3095
spec 13174 1 13178
mp 1647 13179 3095
mp 10298 13180 3095
mp 12691 13157 13181
intro 13182
= 25 784
imp 13184 89
all 13185
imp 13186 89
spec 10440 385 10441
spec 10447 385 10448
mp 1817 13189 3095
mp 13187 13188 13190
mp 13124 13191 3095
mp 1647 13183 13192
mp 12574 3095 13193
intro 13194
* 6 1210
s 13196
= 179 13197
imp 13198 89
all 13199
imp 13200 89
* 1 13197
+ 13202 17
= 137 13203
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
imp 13201 13208
imp 13209 89
subst 238 5 385 3095 7127
* 1233 1686
s 13212
= 7 13213
imp 13214 89
all 13215
imp 13216 89
* 1 13213
+ 13218 5
= 1721 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13217 13224
imp 13225 89
* 3491 1210
s 13227
= 7 13228
imp 13229 89
all 13230
imp 13231 89
* 1 13228
+ 13233 5
= 137 13234
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 13232 13239
imp 13240 89
= 384 13213
imp 13242 89
all 13243
imp 13244 89
+ 13218 137
= 1721 13246
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 13245 13251
imp 13252 89
* 3491 1721
s 13254
= 2365 13255
imp 13256 89
all 13257
imp 13258 89
* 1 13255
+ 13260 385
= 2397 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13259 13266
imp 13267 89
= 7 13255
imp 13269 89
all 13270
imp 13271 89
+ 13260 5
= 2397 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 13272 13278
imp 13279 89
imp 13280 6504
imp 13268 13281
* 1744 2397
s 13283
= 179 13284
imp 13285 89
all 13286
imp 13287 89
* 1 13284
+ 13289 17
= 2541 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13288 13295
imp 13296 89
= 7 13284
imp 13298 89
all 13299
imp 13300 89
+ 13289 5
= 2541 13302
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 13301 13307
imp 13308 89
imp 13309 114
imp 13297 13310
all 13311
* 291 2541
s 13313
= 179 13314
imp 13315 89
all 13316
imp 13317 89
* 1 13314
+ 13319 17
= 2546 13320
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 13318 13325
imp 13326 89
= 7 13314
imp 13328 89
all 13329
imp 13330 89
+ 13319 5
= 2546 13332
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 13331 13337
imp 13338 89
imp 13339 114
imp 13327 13340
all 13341
all 13342
= 2990 1462
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
imp 1460 13348
imp 13349 89
= 2990 1582
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 1581 13355
imp 13356 89
imp 13357 114
imp 13350 13358
all 13359
all 13360
all 13361
spec 1595 1686 3095
spec 13362 1210 13363
spec 13343 385 13364
spec 13312 122 13365
spec 13282 1 13366
mp 13253 13367 3095
mp 13226 13368 3095
subst 13241 122 1 13369 3095
intro 13370
* 6 1721
s 13372
= 179 13373
imp 13374 89
all 13375
imp 13376 89
* 1 13373
+ 13378 17
= 2397 13379
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 13377 13384
imp 13385 89
subst 2266 385 5 13211 6836
subst 13386 5 385 13387 3095
mp 13226 13371 13388
subst 13210 385 5 13211 13389
mp 12574 3095 13390
intro 13391
mp 13124 13195 13392
intro 13393
dne 13394
intro 13395
intro 13396
gen 13397
gen 13398
mp 12900 13122 13399
intro 13400
intro 13401
mp 12922 3095 3095
intro 13403
intro 13404
mp 12924 3095 13405
intro 13406
dne 13407
mp 12922 13402 13408
intro 13409
mp 12918 3095 3095
intro 13411
intro 13412
mp 12924 3095 13413
intro 13414
dne 13415
mp 12918 13410 13416
intro 13417
mp 12925 13418 3095
mp 13121 3095 13419
intro 13420
gen 13421
mp 12927 13114 13422
intro 13423
dne 13424
mp 12903 3095 13425
intro 13426
gen 13427
mp 12879 12896 13428
intro 13429
dne 13430
mp 12877 3095 13431
intro 13432
gen 13433
mp 12817 12866 13434
intro 13435
dne 13436
intro 13437
= 25 178
imp 13439 89
all 13440
imp 13441 89
imp 196 118
imp 13442 13443
spec 134 203 13056
spec 13444 17 13445
spec 112 1 3095
mp 112 13446 13447
mp 313 13448 3095
mp 1319 13438 13449
intro 13450
intro 13451
gen 13452
mp 12841 12865 13453
mp 12820 12828 13454
intro 13455
intro 13456
intro 13457
gen 13458
gen 13459
gen 13460
gen 13461
mp 1629 12807 13462
intro 13463
+ 1470 5
= 13465 385
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 1581 13470
imp 13471 89
+ 1470 17
= 13473 385
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 1460 13478
imp 13479 89
= 406 12905
imp 13481 89
all 13482
imp 13483 89
* 12905 1
+ 13485 122
= 13486 784
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13484 13491
imp 13492 89
= 7 12905
imp 13494 89
all 13495
imp 13496 89
+ 13485 5
= 13498 784
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 13497 13503
imp 13504 89
imp 13505 428
imp 13493 13506
* 12932 1
+ 13508 17
= 13509 1205
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 12936 13514
imp 13515 89
= 7 12932
imp 13517 89
all 13518
imp 13519 89
+ 13508 5
= 13521 1205
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13520 13526
imp 13527 89
imp 13528 114
imp 13516 13529
all 13530
= 1552 1210
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 1551 13536
imp 13537 89
= 297 1210
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 295 13543
imp 13544 89
imp 13545 114
imp 13538 13546
all 13547
all 13548
spec 1571 137 3095
spec 13549 1190 13550
spec 13531 5 13551
spec 13507 1 13552
+ 12910 5
= 784 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13497 13559
imp 13560 89
imp 13561 13505
* 1505 1
+ 13563 5
= 13564 1205
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 1509 13569
imp 13570 89
imp 1518 13571
all 13572
= 1210 1197
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 1195 13578
imp 13579 89
= 1335 1210
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
imp 1195 13585
imp 13586 89
imp 13580 13587
all 13588
all 13589
spec 1576 137 3095
spec 13590 122 13591
spec 13573 17 13592
spec 13562 5 13593
mp 1469 13594 3095
mp 13480 13553 13595
spec 13562 1 13593
mp 1589 13597 3095
mp 13472 13596 13598
intro 13599
intro 13600
gen 13601
gen 13602
gen 13603
gen 13604
gen 13605
mp 1596 13464 13606
intro 13607
mp 1195 3095 3095
intro 13609
intro 13610
mp 1203 3095 13611
intro 13612
dne 13613
mp 1195 3095 13614
mp 1201 3095 3095
intro 13616
intro 13617
mp 1203 3095 13618
intro 13619
dne 13620
spec 13475 1 3095
* 1428 5
+ 13623 17
= 13624 1
refl 137
law 13626
subst 2790 137 1197 3095 13627
= 13624 42
= 1470 1461
spec 66 1191 3095
spec 13630 1 13631
refl 1335
law 13633
subst 13629 1334 1196 13632 13634
subst 13625 1197 137 13628 13635
mp 1336 13622 13636
intro 13637
mp 13477 3095 13638
intro 13639
gen 13640
mp 1200 13621 13641
intro 13642
dne 13643
mp 1339 13615 13644
intro 13645
intro 13646
gen 13647
gen 13648
gen 13649
gen 13650
mp 1577 13608 13651
intro 13652
imp 396 89
all 13654
= 122 17
+ 391 17
= 392 13657
= 8150 7305
= 137 122
imp 13659 13660
= 8240 13
= 385 5
imp 13662 13663
all 13664
spec 46 122 3095
spec 13665 17 13666
spec 13661 391 13667
+ 8847 137
= 13669 1
* 386 1
+ 13671 122
+ 8847 122
= 13672 13673
imp 1319 428
imp 131 13675
spec 224 5 3095
spec 13676 1 13677
= 406 386
imp 13679 89
all 13680
imp 13681 89
= 384 1233
imp 13683 89
all 13684
imp 13685 89
+ 2112 122
= 13687 784
+ 13671 137
= 13689 784
imp 13690 214
imp 13688 13691
imp 13686 13692
= 2365 3491
imp 13694 89
all 13695
imp 13696 89
+ 2366 137
= 13698 1205
* 1233 1
+ 13700 385
= 13701 1205
imp 13702 214
imp 13699 13703
imp 13697 13704
all 13705
= 1234 1744
imp 13707 89
all 13708
imp 13709 89
+ 3492 385
= 13711 1210
* 3491 1
+ 13713 17
= 13714 1210
imp 13715 214
imp 13712 13716
imp 13710 13717
all 13718
all 13719
= 384 2420
imp 13721 89
all 13722
imp 13723 89
+ 3910 122
= 13725 1686
* 1744 1
+ 13727 17
= 13728 1686
imp 13729 214
imp 13726 13730
imp 13724 13731
all 13732
all 13733
all 13734
= 392 1721
= 395 1721
imp 13737 214
imp 13736 13738
imp 390 13739
all 13740
all 13741
all 13742
all 13743
spec 404 385 3095
spec 13744 137 13745
spec 13735 17 13746
spec 13720 122 13747
spec 13706 1 13748
spec 13693 5 13749
mp 13682 13750 3095
mp 396 13751 3095
mp 393 13752 3095
mp 118 13678 13753
= 2365 1233
imp 13755 89
all 13756
imp 13757 89
= 13669 784
= 13672 784
imp 13760 1319
imp 13759 13761
imp 13758 13762
= 1234 3491
imp 13764 89
all 13765
imp 13766 89
+ 2366 385
= 13768 1205
+ 13700 137
= 13770 1205
imp 13771 214
imp 13769 13772
imp 13767 13773
all 13774
= 4824 1744
imp 13776 89
all 13777
imp 13778 89
+ 3492 784
= 13780 1210
imp 13781 13716
imp 13779 13782
all 13783
all 13784
spec 13735 122 13746
spec 13785 17 13786
spec 13775 5 13787
spec 13763 1 13788
mp 390 13789 3095
mp 393 13790 3095
mp 396 13791 3095
mp 214 13754 13792
subst 238 5 1 13793 7127
subst 253 1 5 13794 4363
refl 13657
law 13796
subst 13674 5 1 13795 13797
= 1 13687
refl 395
law 13800
subst 13799 395 385 3095 13801
subst 6464 395 13657 13798 13802
subst 13670 385 13657 13803 3095
mp 13658 13668 13804
mp 13656 3095 13805
intro 13806
gen 13807
mp 13655 3095 13808
intro 13809
dne 13810
mp 37 3095 13811
intro 13812
gen 13813
mp 1555 3095 13814
intro 13815
dne 13816
intro 13817
mp 1563 3095 3095
intro 13819
intro 13820
mp 1565 3095 13821
intro 13822
dne 13823
mp 1563 13818 13824
intro 13825
mp 295 3095 3095
intro 13827
intro 13828
mp 1565 3095 13829
intro 13830
dne 13831
mp 295 13826 13832
intro 13833
mp 1566 13834 3095
intro 13835
mp 1556 3095 3095
intro 13837
intro 13838
mp 1558 3095 13839
intro 13840
dne 13841
mp 1556 13836 13842
intro 13843
mp 1551 3095 3095
intro 13845
intro 13846
mp 1558 3095 13847
intro 13848
dne 13849
mp 1551 13844 13850
intro 13851
mp 1559 13852 3095
intro 13853
intro 13854
gen 13855
gen 13856
gen 13857
gen 13858
mp 1572 13653 13859
intro 13860
+ 5 1196
= 13862 137
spec 13051 1196 3095
* 5 1428
+ 17 13865
= 13866 1
= 25 42
spec 15 5 3095
spec 13868 1196 13869
subst 13867 1197 137 13628 13870
mp 13863 13864 13871
intro 13872
mp 13053 3095 13873
intro 13874
gen 13875
mp 1200 13621 13876
intro 13877
dne 13878
intro 13879
gen 13880
gen 13881
gen 13882
gen 13883
mp 1547 13861 13884
intro 13885
* 6 385
s 13887
* 13888 1
* 12905 17
s 13890
= 13889 13891
imp 13892 89
all 13893
imp 13894 89
imp 444 13895
all 13896
imp 13897 89
all 13898
imp 214 1380
imp 283 13900
all 13901
* 6 784
s 13903
* 13904 1
* 10216 17
s 13906
= 13905 13907
imp 13908 89
all 13909
imp 13910 89
imp 313 13911
all 13912
imp 13913 89
all 13914
imp 13915 89
imp 13902 13916
imp 1372 13917
spec 1442 17 3095
spec 13918 5 13919
mp 334 13920 3095
mp 1496 13921 3095
+ 12910 122
= 5 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13484 13928
imp 13929 89
imp 1662 12574
imp 1647 13931
all 13932
all 13933
imp 13934 89
imp 13930 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
s 13623
* 1427 385
+ 13942 17
* 13941 13943
+ 385 13944
= 13945 1462
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 1460 13950
imp 13951 89
* 12932 122
s 13953
* 12931 1205
+ 13955 137
* 13954 13956
+ 1205 13957
= 13958 1511
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 1509 13963
imp 13964 89
imp 1518 13965
imp 758 13966
all 13967
all 13968
imp 13969 89
imp 13952 13970
imp 13971 89
s 1334
* 1190 137
+ 13974 5
* 13973 13975
+ 137 13976
spec 13938 13977 3095
= 25 1427
imp 13979 89
all 13980
imp 13981 89
imp 131 10446
spec 185 5 3095
spec 13983 1190 13984
= 138 1427
imp 13986 89
all 13987
imp 13988 89
= 25 137
imp 13990 89
all 13991
imp 13992 89
= 123 385
imp 13994 89
all 13995
imp 13996 89
imp 12363 131
imp 13997 13998
= 138 17
imp 14000 89
all 14001
imp 14002 89
imp 118 1600
imp 14003 14004
all 14005
spec 135 5 3095
spec 14006 122 14007
spec 13999 1190 14008
mp 13993 14009 3095
+ 10134 1
= 14011 1427
imp 14012 89
all 14013
imp 14014 89
= 138 10134
imp 14016 89
all 14017
imp 14018 89
* 51 385
= 8239 14020
imp 14021 89
all 14022
imp 14023 89
+ 14020 1
= 14025 5
imp 14026 89
all 14027
imp 14028 89
imp 14029 12363
imp 14024 14030
= 12371 17
imp 14032 89
all 14033
imp 14034 89
imp 118 12375
imp 14035 14036
all 14037
spec 135 122 3095
spec 14038 7353 14039
spec 14031 1190 14040
= 122 7353
imp 6504 12363
spec 120 122 3095
spec 14043 7353 14044
= 1 10134
refl 7353
law 14047
subst 14046 7353 122 7354 14048
mp 14042 14045 14049
mp 14019 14041 14050
= 138 137
imp 14052 89
all 14053
imp 14054 89
= 279 291
imp 14056 89
all 14057
imp 14058 89
= 279 383
imp 14060 89
all 14061
imp 14062 89
= 14025 391
imp 14064 89
all 14065
imp 14066 89
imp 12363 14067
imp 14063 14068
= 279 386
imp 14070 89
all 14071
imp 14072 89
+ 7366 1
= 14074 2112
imp 14075 89
all 14076
imp 14077 89
imp 118 14078
imp 14073 14079
all 14080
= 14074 158
imp 14082 89
all 14083
imp 14084 89
imp 118 14085
imp 334 14086
all 14087
all 14088
spec 167 51 3095
spec 14089 178 14090
spec 14081 122 14091
spec 14069 122 14092
spec 289 17 3095
mp 14059 14093 14094
spec 102 122 3095
mp 14055 14095 14096
mp 14015 14051 14097
mp 13989 14010 14098
mp 13982 13985 14099
mp 1460 3095 14100
* 1 13975
+ 14102 137
* 14103 1191
+ 14104 5
= 13977 14105
spec 13947 14103 3095
s 1470
* 14108 13943
+ 385 14109
* 1 13943
+ 14111 385
* 14112 1428
+ 14113 17
= 14110 14114
s 13485
* 12904 784
+ 14117 5
* 14116 14118
+ 784 14119
* 1 14118
+ 14121 784
* 14122 12905
+ 14123 5
= 14120 14124
all 14125
s 13508
* 12931 17
+ 14128 5
* 14127 14129
+ 17 14130
* 1 14129
+ 14132 17
* 14133 12932
+ 14134 5
= 14131 14135
all 14136
all 14137
spec 1455 1190 3095
spec 14138 137 14139
spec 14126 5 14140
spec 14115 1 14141
mp 14106 14107 14142
intro 14143
mp 13949 14101 14144
intro 14145
mp 13952 3095 14146
= 13563 13957
imp 14148 89
all 14149
imp 14150 89
* 12085 1
= 14152 5
imp 14153 89
all 14154
imp 14155 89
+ 1210 5
= 14157 12122
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 12121 14162
imp 14163 89
imp 14156 14164
imp 12129 14165
+ 14117 122
* 13891 14167
= 179 12131
imp 14169 89
all 14170
imp 14171 89
+ 12136 17
= 1686 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 14172 14178
imp 14179 89
* 12131 1
= 14181 5
imp 14182 89
all 14183
imp 14184 89
+ 1686 5
= 14186 14173
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14172 14191
imp 14192 89
imp 14185 14193
imp 14180 14194
all 14195
= 179 12699
imp 14197 89
all 14198
imp 14199 89
+ 12704 17
= 1721 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14200 14206
imp 14207 89
* 12699 1
= 14209 5
imp 14210 89
all 14211
imp 14212 89
+ 1721 5
= 14214 14201
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14200 14219
imp 14220 89
imp 14213 14221
imp 14208 14222
all 14223
all 14224
= 2397 1462
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 1460 14230
imp 14231 89
+ 2397 5
= 14233 1462
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 1460 14238
imp 14239 89
imp 1474 14240
imp 14232 14241
all 14242
all 14243
all 14244
spec 1488 784 3095
spec 14245 385 14246
spec 14225 5 14247
spec 14196 1 14248
spec 14166 14168 14249
mp 1518 14250 3095
= 13563 13954
imp 14252 89
all 14253
imp 14254 89
* 1233 1205
s 14256
* 14257 137
s 14258
= 14152 14259
imp 14260 89
all 14261
imp 14262 89
* 14259 5
= 14152 14264
imp 14265 89
all 14266
imp 14267 89
imp 14263 14268
= 14181 17
imp 14270 89
all 14271
imp 14272 89
= 14181 69
imp 14274 89
all 14275
imp 14276 89
imp 14273 14277
all 14278
spec 1314 13888 3095
spec 14279 13891 14280
spec 14269 14167 14281
* 6 1205
s 14283
* 14284 1
= 14285 14259
imp 14286 89
all 14287
imp 14288 89
imp 1789 14289
spec 14290 5 3095
mp 758 14291 3095
mp 14255 14282 14292
mp 14151 14251 14293
intro 14294
intro 14295
gen 14296
gen 14297
mp 13969 14147 14298
intro 14299
mp 13972 13978 14300
intro 14301
mp 13940 3095 14302
intro 14303
gen 14304
mp 13899 13922 14305
intro 14306
dne 14307
intro 14308
intro 14309
intro 14310
gen 14311
gen 14312
gen 14313
gen 14314
mp 1542 13886 14315
intro 14316
mp 1460 3095 3095
intro 14318
intro 14319
mp 1468 3095 14320
intro 14321
dne 14322
mp 1460 3095 14323
mp 1466 3095 3095
intro 14325
intro 14326
mp 1468 3095 14327
intro 14328
dne 14329
+ 784 17
= 14331 13923
imp 14332 89
all 14333
imp 14334 89
= 13485 17
imp 14336 89
all 14337
+ 1205 122
+ 12937 137
= 14339 14340
imp 14341 89
all 14342
imp 14343 89
* 8 12905
+ 14345 122
= 14331 14346
spec 14342 8 3095
* 18 12932
+ 14349 137
= 7305 14350
* 5 12905
+ 14352 122
refl 784
law 14354
subst 3476 784 14353 3095 14355
* 17 12932
+ 14357 137
+ 14358 1
= 14359 14350
* 12932 5
= 1 14361
refl 13485
law 14363
subst 14362 13485 17 3095 14364
subst 329 17 13485 14365 7470
+ 14358 14361
= 14367 1
* 137 385
* 1 14369
* 5 14369
+ 1906 122
+ 14371 14372
+ 5 14373
+ 7085 14374
+ 14370 14375
+ 1 14376
= 1 14350
= 14350 1
+ 14371 1906
+ 5 14380
+ 7085 14381
+ 14370 14382
+ 1 14383
+ 14384 122
* 385 784
* 5 14386
* 17 14386
+ 14388 8231
+ 17 14389
+ 2032 14390
+ 14387 14391
+ 5 14392
+ 14393 137
= 14394 1
+ 14383 122
+ 1 14396
+ 14392 137
+ 5 14398
= 14399 8
= 14398 1
+ 14382 122
+ 14370 14402
+ 14391 137
+ 14387 14404
+ 14387 1
= 14405 14406
= 14404 1
+ 14381 122
+ 7085 14409
+ 14390 137
+ 2032 14411
= 14412 8134
= 14411 1
+ 14380 122
+ 5 14415
+ 14389 137
+ 17 14417
= 14418 25
+ 14389 1
+ 14388 8237
= 14420 14421
* 784 1205
* 122 14423
+ 14424 5
+ 14425 1
+ 14424 8
= 14426 14427
all 14428
spec 23 14371 3095
spec 14429 1906 14430
spec 14422 122 14431
refl 14416
law 14433
subst 14419 14415 14373 14432 14434
+ 14390 1
+ 17 14420
= 14436 14437
+ 122 8
= 169 14439
all 14440
spec 23 5 3095
spec 14441 14380 14442
spec 14438 122 14443
subst 14414 14416 14374 14435 14444
refl 14410
law 14446
subst 14413 14409 14374 14445 14447
+ 14391 1
+ 2032 14436
= 14449 14450
spec 8205 14381 8206
spec 14451 122 14452
subst 14408 14410 14375 14448 14453
refl 14403
law 14455
subst 14407 14402 14375 14454 14456
+ 14392 1
+ 14387 14449
= 14458 14459
* 17 14423
+ 14461 5
+ 14462 1
+ 14461 8
= 14463 14464
all 14465
spec 23 14370 3095
spec 14466 14382 14467
spec 14460 122 14468
subst 14401 14403 14376 14457 14469
refl 14397
law 14471
subst 14400 14396 14376 14470 14472
+ 14393 1
+ 5 14458
= 14474 14475
spec 23 1 3095
spec 22 14383 14477
spec 14476 122 14478
subst 14395 14397 14377 14473 14479
= 14350 8150
= 14349 1
+ 14369 385
+ 51 14483
* 13 14484
+ 5 17
+ 14386 784
+ 51 14487
* 14486 14488
= 14489 1
+ 14370 7085
+ 1 14491
+ 14492 14381
+ 14387 2032
+ 5 14494
+ 14495 14390
= 14496 1
+ 14491 14381
+ 1 14498
+ 14494 14390
+ 5 14500
= 14501 8
+ 14494 1
+ 14387 8134
= 14503 14504
spec 14466 7085 14467
spec 14505 14381 14506
refl 14499
law 14508
subst 14502 14498 14383 14507 14509
+ 14495 1
+ 5 14503
= 14511 14512
spec 22 14491 14477
spec 14513 14381 14514
subst 14497 14499 14384 14510 14515
* 1 14484
* 5 14484
+ 14517 14518
* 5 14488
* 17 14488
+ 14520 14521
= 14522 1
+ 14492 14518
+ 14495 14521
= 14525 14511
= 14521 1
* 5 14483
+ 7657 14528
* 17 51
* 17 14487
+ 14530 14531
= 14532 1
+ 5 14528
+ 17 14531
= 14535 25
+ 14386 1
* 17 14537
+ 14388 70
= 14538 14539
* 122 8
+ 158 335
= 14541 14542
all 14543
spec 74 5 3095
spec 14544 14369 14545
spec 14540 385 14546
refl 14534
law 14548
subst 14536 14528 14380 14547 14549
+ 1 14531
= 14532 14551
spec 53 5 3095
refl 14529
law 14554
subst 14552 7657 5 14553 14555
subst 14533 14534 14381 14550 14556
* 17 279
+ 14530 70
= 14558 14559
spec 14544 51 14545
spec 14560 14483 14561
subst 14527 14529 14381 14557 14562
refl 14524
law 14564
subst 14526 14518 14381 14563 14565
+ 1 14521
= 14522 14567
= 14520 1
* 1 14483
+ 52 14570
* 5 14487
+ 7657 14572
= 14573 1
+ 1 14570
+ 5 14572
= 14576 8
* 5 14537
+ 14387 59
= 14578 14579
spec 73 14369 7667
spec 14580 385 14581
refl 14575
law 14583
subst 14577 14570 14491 14582 14584
+ 1 14572
= 14573 14586
refl 14571
law 14588
subst 14587 52 1 7660 14589
subst 14574 14575 14492 14585 14590
spec 7666 14483 7668
subst 14569 14571 14492 14591 14592
refl 14519
law 14594
subst 14568 14517 14492 14593 14595
subst 14523 14524 14493 14566 14596
* 14486 1
+ 59 70
= 14598 14599
spec 80 1 3095
spec 79 5 14601
spec 14600 14484 14602
subst 14490 14519 14493 14597 14603
subst 14490 14493 14384 14516 14604
* 13 12905
* 14486 12932
= 14607 14598
= 12932 1
+ 14483 51
+ 14487 51
= 14611 1
+ 51 385
+ 14369 14613
+ 14386 279
+ 51 14537
= 14615 14616
+ 14423 8
+ 14423 1
+ 5 14619
= 14618 14620
all 14621
spec 34 14369 3095
spec 14622 51 14623
spec 14617 385 14624
+ 385 51
+ 14369 14626
+ 784 51
+ 14386 14628
= 14629 14537
+ 1 784
= 12371 14631
spec 15 385 3095
spec 14632 51 14633
refl 14627
law 14635
subst 14630 14626 14613 14634 14636
+ 14487 1
+ 14386 12371
= 14638 14639
+ 14423 5
+ 14641 1
= 14642 14618
all 14643
spec 23 14369 3095
spec 14644 385 14645
spec 14640 51 14646
subst 14612 14627 14614 14637 14647
subst 14612 14614 14484 14625 14648
s 14483
= 1 14611
+ 14483 0
s 14652
+ 14487 0
s 14654
= 14655 203
add0 14483
law 14657
refl 14653
law 14659
subst 14656 14652 14483 14658 14660
addS 14483 0
law 14662
subst 14612 14653 14650 14661 14663
refl 14610
law 14665
subst 14651 14610 14650 14664 14666
= 12932 203
= 12931 1
+ 51 137
* 14670 385
* 14613 784
= 14672 1
+ 385 14369
spec 14632 14369 14633
+ 14020 14369
+ 7355 14386
+ 1 14386
= 14677 14678
spec 56 385 3095
refl 14676
law 14681
subst 14679 14020 385 14680 14682
* 14613 1
+ 55 621
= 14684 14685
spec 7519 137 7520
spec 14686 385 14687
subst 14673 14676 14674 14683 14688
subst 14673 14674 14483 14675 14689
= 12931 8171
= 386 1
+ 137 51
spec 8241 51 8242
= 1 14626
= 14626 1
+ 137 0
s 14697
+ 385 0
s 14699
= 14700 203
add0 137
law 14702
refl 14698
law 14704
subst 14701 14697 137 14703 14705
addS 137 0
law 14707
subst 14696 14698 383 14706 14708
refl 14693
law 14710
subst 14695 14693 383 14709 14711
subst 14692 14693 14670 14694 14712
refl 12904
law 14714
subst 14691 383 14670 14713 14715
subst 14669 14671 14483 14690 14716
refl 12905
law 14718
subst 14668 12904 14483 14717 14719
subst 14609 14650 14610 14667 14720
subst 14609 14610 14484 14649 14721
refl 14606
law 14723
subst 14608 12905 14484 14722 14724
= 14349 12937
spec 13868 1 13869
refl 14345
law 14728
subst 14726 8 13 14727 14729
subst 14482 14606 14485 14725 14730
subst 14482 14485 14384 14605 14731
refl 14346
law 14733
subst 14481 14345 14384 14732 14734
subst 14379 14385 14377 14480 14735
subst 14378 14346 14377 14736 14734
+ 14374 14492
+ 8231 137
+ 14388 14739
+ 17 14740
+ 14741 14495
= 14742 1
+ 7085 14373
+ 14370 14744
+ 1 14745
+ 5 14746
+ 2032 14740
+ 14387 14748
+ 5 14749
+ 17 14750
= 14751 1
+ 5 14745
+ 1 14753
+ 17 14749
+ 5 14755
= 14756 8
= 14755 1
+ 5 14744
+ 14370 14759
+ 17 14748
+ 14387 14761
= 14762 14406
+ 17 8134
+ 2032 25
= 14764 14765
+ 5 123
= 14439 14767
all 14768
spec 34 5 3095
spec 14769 7085 14770
spec 14766 14373 14771
refl 14760
law 14773
subst 14763 14759 14375 14772 14774
+ 17 14406
+ 14387 25
= 14776 14777
spec 14769 14370 14770
spec 14778 14744 14779
subst 14758 14760 14376 14775 14780
refl 14754
law 14782
subst 14757 14753 14376 14781 14783
spec 14769 1 14770
spec 32 14745 14785
subst 14752 14754 14377 14784 14786
+ 14373 14492
+ 5 14788
+ 14740 14495
+ 17 14790
= 14791 25
= 14790 1
+ 7085 14372
+ 14370 14794
+ 1 14795
+ 14371 14796
+ 2032 14739
+ 14387 14798
+ 5 14799
+ 14388 14800
= 14801 1
+ 14371 14795
+ 1 14803
+ 14388 14799
+ 5 14805
= 14806 8
= 14805 1
+ 14371 14794
+ 14370 14809
+ 14388 14798
+ 14387 14811
= 14812 14406
+ 14388 8134
+ 14388 1
+ 2032 14815
= 14814 14816
+ 14424 1
+ 5 14818
= 14427 14819
all 14820
spec 34 14371 3095
spec 14821 7085 14822
spec 14817 14372 14823
refl 14810
law 14825
subst 14813 14809 14744 14824 14826
+ 14388 14406
+ 14387 14815
= 14828 14829
spec 14821 14370 14822
spec 14830 14794 14831
subst 14808 14810 14745 14827 14832
refl 14804
law 14834
subst 14807 14803 14745 14833 14835
+ 14388 8
+ 5 14815
= 14837 14838
spec 14821 1 14822
spec 14839 14795 14840
subst 14802 14804 14746 14836 14841
+ 14372 14492
+ 14371 14843
+ 14739 14495
+ 14388 14845
= 14846 14815
= 14845 1
+ 14370 8132
+ 1 14849
+ 1906 14850
+ 14387 8188
+ 5 14852
+ 8231 14853
= 14854 1
+ 1906 14849
+ 1 14856
+ 8231 14852
+ 5 14858
= 14859 8
= 14858 1
+ 1906 8132
+ 14370 14862
+ 8231 8188
+ 14387 14864
= 14865 14406
+ 8231 8134
+ 2032 8237
= 14867 14868
+ 8250 1
+ 5 14870
= 8253 14871
all 14872
spec 34 1906 3095
spec 14873 7085 14874
spec 14869 122 14875
refl 14863
law 14877
subst 14866 14862 14794 14876 14878
+ 8231 14406
+ 14387 8237
= 14880 14881
spec 14873 14370 14874
spec 14882 8132 14883
subst 14861 14863 14795 14879 14884
refl 14857
law 14886
subst 14860 14856 14795 14885 14887
+ 8231 8
+ 5 8237
= 14889 14890
spec 14873 1 14874
spec 14891 14849 14892
subst 14855 14857 14796 14888 14893
+ 122 14492
+ 1906 14895
+ 137 14495
+ 8231 14897
= 14898 8237
= 14897 1
+ 122 14491
+ 1 14901
+ 137 14494
+ 5 14903
= 14904 8
= 14903 1
+ 14370 8145
+ 14387 8147
= 14908 14406
refl 14907
law 14910
subst 14909 8145 8132 8153 14911
+ 137 14406
+ 14387 138
= 14913 14914
+ 385 8
+ 5 8239
= 14916 14917
all 14918
spec 34 122 3095
spec 14919 14370 14920
spec 14915 7085 14921
subst 14906 14907 14849 14912 14922
refl 14902
law 14924
subst 14905 14901 14849 14923 14925
spec 14919 1 14920
spec 8140 14491 14927
subst 14900 14902 14850 14926 14928
refl 14896
law 14930
subst 14899 14895 14850 14929 14931
+ 14739 1
+ 8231 138
= 14933 14934
spec 8255 122 8256
spec 14935 14492 14936
subst 14848 14896 14851 14932 14937
subst 14848 14851 14796 14894 14938
refl 14844
law 14940
subst 14847 14843 14796 14939 14941
+ 14740 1
+ 14388 14933
= 14943 14944
spec 14429 14372 14430
spec 14945 14492 14946
subst 14793 14844 14797 14942 14947
subst 14793 14797 14746 14842 14948
refl 14789
law 14950
subst 14792 14788 14746 14949 14951
+ 14741 1
+ 17 14943
= 14953 14954
spec 14441 14373 14442
spec 14955 14492 14956
subst 14743 14789 14747 14952 14957
subst 14743 14747 14377 14787 14958
+ 14374 13485
+ 14741 14361
= 14961 14953
= 14361 1
* 14484 1
* 14488 5
= 14965 1
* 14483 1
+ 55 14967
* 14487 5
+ 1171 14969
= 14970 1
+ 1 14967
+ 5 14969
= 14973 8
= 14969 1
* 14369 1
+ 14976 621
* 14386 5
+ 14978 785
= 14979 1
+ 14370 621
+ 14387 785
= 14982 14406
refl 14981
law 14984
subst 14983 621 7085 8174 14985
= 14979 8178
= 14978 1
* 137 7085
* 385 2032
= 14990 1
* 7048 385
* 1906 1
* 5 621
= 14993 14994
spec 85 137 8608
spec 14995 385 14996
* 572 385
* 618 784
= 14999 8171
spec 8717 1 8718
refl 14998
law 15002
subst 15000 572 7048 15001 15003
= 1 14999
* 618 1
* 385 59
= 15006 15007
all 8620
spec 86 137 3095
spec 15009 1 15010
spec 15008 385 15011
subst 15005 14998 14989 15012 15003
subst 14991 14998 14992 15004 15013
subst 14991 14992 14370 14997 15014
* 137 621
* 385 785
= 15017 621
refl 15016
law 15019
subst 15018 621 7085 8174 15020
* 14386 1
* 385 787
= 15022 15023
spec 15009 385 15010
spec 15024 1 15025
subst 14988 15016 14989 15021 15026
subst 14988 14989 14370 15015 15027
refl 14977
law 15029
subst 14987 14976 14370 15028 15030
subst 14980 14981 14491 14986 15031
* 14487 1
+ 15022 787
= 15033 15034
* 14641 1
* 14423 1
+ 15037 59
= 15036 15038
all 15039
spec 80 14369 3095
spec 15040 385 15041
spec 15035 1 15042
subst 14975 14977 14491 15032 15043
refl 14972
law 15045
subst 14974 14967 14491 15044 15046
+ 1 14969
= 14970 15048
refl 14968
law 15050
subst 15049 55 1 7512 15051
subst 14971 14972 14492 15047 15052
* 14488 1
+ 55 15033
= 15054 15055
spec 7519 14483 7520
spec 15056 1 15057
subst 14966 14968 14492 15053 15058
= 14361 64
subst 15060 12905 14484 14722 14364
subst 14963 14964 14492 15059 15061
refl 14960
law 15063
subst 14962 13485 14492 15062 15064
+ 1 14361
= 14367 15066
= 14358 1
= 14358 8150
= 14357 1
= 14357 70
refl 14352
law 15072
subst 15071 12905 14484 14722 15073
subst 15070 14518 14381 14563 15074
refl 14353
law 15076
subst 15069 14352 14381 15075 15077
subst 15068 14409 14374 14445 15078
+ 14353 13485
refl 15080
law 15081
subst 15067 14353 14374 15079 15082
subst 14368 14960 14738 15065 15083
subst 14368 14738 14377 14959 15084
subst 14368 14377 14346 14737 15085
subst 14360 13485 17 14366 15086
subst 14351 14353 784 14356 15087
mp 14347 14348 15088
intro 15089
mp 14344 3095 15090
intro 15091
gen 15092
mp 14338 3095 15093
intro 15094
dne 15095
mp 14335 3095 15096
intro 15097
gen 15098
mp 1465 14330 15099
intro 15100
dne 15101
mp 1479 14324 15102
intro 15103
intro 15104
intro 15105
gen 15106
gen 15107
gen 15108
gen 15109
gen 15110
mp 1489 14317 15111
intro 15112
* 1630 412
+ 122 15114
= 15115 1
* 1 8592
* 1 8573
* 17 7195
* 1 15119
+ 17 8573
+ 5 15121
+ 15120 15122
+ 15118 15123
+ 15117 15124
+ 64 15125
* 5 412
+ 15127 122
* 15128 383
+ 15129 17
= 1 15130
= 15130 1
+ 15120 15121
+ 15118 15133
+ 15117 15134
+ 64 15135
+ 15136 5
* 5 8701
* 5 8580
* 137 137
* 122 15140
* 5 15141
+ 122 8580
+ 15142 15143
+ 15139 15144
+ 15138 15145
+ 8772 15146
+ 15147 17
= 15148 1
+ 15135 5
+ 64 15150
+ 15146 17
+ 8772 15152
+ 8772 1
= 15153 15154
= 15152 1
+ 15134 5
+ 15117 15157
+ 15145 17
+ 15138 15159
+ 15138 1
= 15160 15161
= 15159 1
+ 15133 5
+ 15118 15164
+ 15144 17
+ 15139 15166
+ 15139 1
= 15167 15168
= 15166 1
+ 15121 5
+ 15120 15171
+ 15143 17
+ 15142 15173
+ 15142 1
= 15174 15175
= 15173 1
+ 5 8573
+ 17 15178
+ 122 25
+ 17 123
= 15180 15181
spec 8141 5 8142
spec 15182 8573 15183
+ 8573 5
+ 17 15185
+ 8580 17
+ 122 15187
= 15188 123
spec 8583 5 8584
refl 15186
law 15191
subst 15189 15185 15178 15190 15192
+ 15143 1
+ 122 8581
= 15194 15195
spec 8163 8573 8164
spec 15196 5 15197
subst 15177 15186 15179 15193 15198
subst 15177 15179 15122 15184 15199
refl 15172
law 15201
subst 15176 15171 15122 15200 15202
+ 15144 1
+ 15142 15194
= 15204 15205
* 137 7129
* 17 15207
+ 15208 5
+ 15209 1
+ 15208 8
= 15210 15211
all 15212
spec 23 15120 3095
spec 15213 15121 15214
spec 15206 5 15215
subst 15170 15172 15123 15203 15216
refl 15165
law 15218
subst 15169 15164 15123 15217 15219
+ 15145 1
+ 15139 15204
= 15221 15222
* 17 14369
+ 15224 5
+ 15225 1
+ 15224 8
= 15226 15227
all 15228
spec 23 15118 3095
spec 15229 15133 15230
spec 15223 5 15231
subst 15163 15165 15124 15220 15232
refl 15158
law 15234
subst 15162 15157 15124 15233 15235
+ 15146 1
+ 15138 15221
= 15237 15238
* 17 1971
+ 15240 5
+ 15241 1
+ 15240 8
= 15242 15243
all 15244
spec 23 15117 3095
spec 15245 15134 15246
spec 15239 5 15247
subst 15156 15158 15125 15236 15248
refl 15151
law 15250
subst 15155 15150 15125 15249 15251
+ 15147 1
+ 8772 15237
= 15253 15254
+ 15185 1
+ 8573 8
= 15256 15257
all 15258
spec 23 64 3095
spec 15259 15135 15260
spec 15255 5 15261
subst 15149 15151 15126 15252 15262
= 15130 42
= 15129 1
+ 15118 17
+ 64 15266
+ 51 122
* 15267 15268
+ 15139 122
+ 8772 15270
* 15271 14670
= 15272 1
+ 64 15117
+ 15274 15134
+ 8772 15138
+ 15276 1
+ 8772 15161
= 15277 15278
spec 15259 15117 15260
spec 15279 15134 15280
* 64 15268
* 15266 15268
+ 15282 15283
* 8772 14670
* 15270 14670
+ 15285 15286
= 15287 1
+ 15274 15283
+ 15276 15286
= 15290 15277
= 15286 1
+ 15118 15120
+ 15293 15121
+ 15139 15142
+ 15295 1
+ 15139 15175
= 15296 15297
spec 15229 15120 15230
spec 15298 15121 15299
* 15118 15268
* 17 15268
+ 15301 15302
* 15139 14670
* 122 14670
+ 15304 15305
= 15306 1
+ 15293 15302
+ 15295 15305
= 15309 15296
= 15305 1
+ 14530 8573
* 122 51
+ 15313 8580
= 15314 8582
spec 53 17 3095
refl 15312
law 15317
subst 15315 14530 17 15316 15318
* 122 279
+ 15313 335
= 15320 15321
* 137 8
+ 421 572
= 15323 15324
all 15325
spec 74 17 3095
spec 15326 51 15327
spec 15322 122 15328
subst 15311 15312 15121 15319 15329
refl 15308
law 15331
subst 15310 15302 15121 15330 15332
+ 1 15305
= 15306 15334
= 15304 1
* 15118 51
* 15118 122
+ 15337 15338
* 15139 51
* 15139 137
+ 15340 15341
= 15342 1
+ 15118 15338
+ 15139 15341
= 15345 15168
= 15341 1
* 8573 122
* 1 15348
* 8580 137
* 5 15350
= 15351 59
* 8580 1
* 122 572
= 15353 15354
* 421 1
* 137 59
= 15356 15357
all 15358
spec 86 17 3095
spec 15359 122 15360
spec 15355 122 15361
refl 15349
law 15363
subst 15352 15348 15119 15362 15364
* 15139 1
* 5 15353
= 15366 15367
spec 85 8573 8608
spec 15368 122 15369
subst 15347 15349 15120 15365 15370
refl 15344
law 15372
subst 15346 15338 15120 15371 15373
+ 1 15341
= 15342 15375
spec 53 15118 3095
refl 15339
law 15378
subst 15376 15337 15118 15377 15379
subst 15343 15344 15293 15374 15380
* 15139 279
+ 15340 15366
= 15382 15383
* 15224 8
* 15224 5
* 15224 1
+ 15386 15387
= 15385 15388
all 15389
spec 74 15118 3095
spec 15390 51 15391
spec 15384 122 15392
subst 15336 15339 15293 15381 15393
refl 15303
law 15395
subst 15335 15301 15293 15394 15396
subst 15307 15308 15294 15333 15397
* 15270 1
+ 15366 335
= 15399 15400
* 15225 1
+ 15387 59
= 15402 15403
all 15404
spec 80 15118 3095
spec 15405 17 15406
spec 15401 15268 15407
subst 15292 15303 15294 15398 15408
subst 15292 15294 15134 15300 15409
refl 15289
law 15411
subst 15291 15283 15134 15410 15412
+ 1 15286
= 15287 15414
= 15285 1
* 64 51
* 64 122
+ 15417 15418
* 8772 51
* 8772 137
+ 15420 15421
= 15422 1
+ 64 15418
+ 8772 15421
= 15425 15154
* 8772 1
* 5 70
= 15427 15428
spec 85 5 8608
spec 15429 122 15430
refl 15424
law 15432
subst 15426 15418 15117 15431 15433
+ 1 15421
= 15422 15435
spec 53 64 3095
refl 15419
law 15438
subst 15436 15417 64 15437 15439
subst 15423 15424 15274 15434 15440
* 8772 279
+ 15420 15427
= 15442 15443
* 8573 8
* 8573 5
* 8573 1
+ 15446 15447
= 15445 15448
all 15449
spec 74 64 3095
spec 15450 51 15451
spec 15444 122 15452
subst 15416 15419 15274 15441 15453
refl 15284
law 15455
subst 15415 15282 15274 15454 15456
subst 15288 15289 15275 15413 15457
* 15271 1
+ 15427 15399
= 15459 15460
* 15185 1
+ 15447 59
= 15462 15463
all 15464
spec 80 64 3095
spec 15465 15266 15466
spec 15461 15268 15467
subst 15273 15284 15275 15458 15468
subst 15273 15275 15136 15281 15469
* 15267 291
* 15271 383
= 15472 15459
= 383 1
spec 8151 51 8152
= 1 14693
= 14693 1
= 14698 203
add0 122
law 15479
refl 7316
law 15481
subst 15478 7315 122 15480 15482
addS 122 0
law 15484
subst 15477 7316 291 15483 15485
refl 7286
law 15487
subst 15476 7286 291 15486 15488
subst 15474 7286 15268 15475 15489
refl 15471
law 15491
subst 15473 291 15268 15490 15492
* 1 383
= 15129 15494
= 15128 1
+ 64 15118
+ 15497 17
+ 8772 15139
+ 15499 1
+ 8772 15168
= 15500 15501
spec 15259 15118 15260
spec 15502 17 15503
= 15128 7305
= 15127 1
* 1 15178
* 5 25
+ 8772 59
= 15508 15509
spec 73 5 7667
spec 15510 8573 15511
= 15127 59
= 412 1
= 412 42
refl 1445
law 15516
subst 15515 445 8573 8647 15517
subst 15514 15185 15178 15190 15518
refl 1448
law 15520
subst 15513 1445 15178 15519 15521
subst 15506 15507 15497 15512 15522
refl 1449
law 15524
subst 15505 1448 15497 15523 15525
subst 15496 15498 15267 15504 15526
refl 1450
law 15528
subst 15495 1449 15267 15527 15529
subst 15265 15471 15269 15493 15530
subst 15265 15269 15136 15470 15531
refl 1451
law 15533
subst 15264 1450 15136 15532 15534
subst 15132 15137 15126 15263 15535
subst 15131 1451 15126 15536 15534
+ 15120 15178
+ 15118 15538
+ 15117 15539
+ 64 15540
+ 17 15541
+ 17 8580
+ 15142 15543
+ 15139 15544
+ 15138 15545
+ 8772 15546
+ 122 15547
= 15548 1
+ 17 15540
+ 64 15550
+ 122 15546
+ 8772 15552
= 15553 15154
= 15552 1
+ 17 15539
+ 15117 15556
+ 122 15545
+ 15138 15558
= 15559 15161
= 15558 1
+ 17 15538
+ 15118 15562
+ 122 15544
+ 15139 15564
= 15565 15168
= 15564 1
+ 15120 15179
+ 122 15543
+ 15142 15569
= 15570 15175
refl 15568
law 15572
subst 15571 15179 15122 15184 15573
+ 122 15175
+ 15142 123
= 15575 15576
spec 8141 15120 8142
spec 15577 15178 15578
subst 15567 15568 15123 15574 15579
refl 15563
law 15581
subst 15566 15562 15123 15580 15582
+ 122 15168
+ 15139 123
= 15584 15585
spec 8141 15118 8142
spec 15586 15538 15587
subst 15561 15563 15124 15583 15588
refl 15557
law 15590
subst 15560 15556 15124 15589 15591
+ 122 15161
+ 15138 123
= 15593 15594
spec 8141 15117 8142
spec 15595 15539 15596
subst 15555 15557 15125 15592 15597
refl 15551
law 15599
subst 15554 15550 15125 15598 15600
+ 122 15154
+ 8772 123
= 15602 15603
spec 8141 64 8142
spec 15604 15540 15605
subst 15549 15551 15126 15601 15606
= 15115 123
= 15114 1
+ 1 2139
+ 51 15610
* 15611 15178
+ 5 10792
+ 51 15613
* 15614 15543
= 15615 1
+ 15117 15293
+ 64 15617
+ 15178 15618
+ 15138 15295
+ 8772 15620
+ 15543 15621
= 15622 1
+ 15120 8573
+ 15118 15624
+ 15117 15625
+ 64 15626
+ 5 15627
+ 15142 8580
+ 15139 15629
+ 15138 15630
+ 8772 15631
+ 17 15632
= 15633 1
+ 5 15626
+ 64 15635
+ 17 15631
+ 8772 15637
= 15638 15154
= 15637 1
+ 5 15625
+ 15117 15641
+ 17 15630
+ 15138 15643
= 15644 15161
= 15643 1
+ 5 15624
+ 15118 15647
+ 17 15629
+ 15139 15649
= 15650 15168
+ 17 15175
+ 15142 25
= 15652 15653
spec 14769 15120 14770
spec 15654 8573 15655
refl 15648
law 15657
subst 15651 15647 15538 15656 15658
+ 17 15168
+ 15139 25
= 15660 15661
spec 14769 15118 14770
spec 15662 15624 15663
subst 15646 15648 15539 15659 15664
refl 15642
law 15666
subst 15645 15641 15539 15665 15667
+ 17 15161
+ 15138 25
= 15669 15670
spec 14769 15117 14770
spec 15671 15625 15672
subst 15640 15642 15540 15668 15673
refl 15636
law 15675
subst 15639 15635 15540 15674 15676
+ 17 15154
+ 8772 25
= 15678 15679
spec 14769 64 14770
spec 15680 15626 15681
subst 15634 15636 15541 15677 15682
+ 8573 15618
+ 5 15684
+ 8580 15621
+ 17 15686
= 15687 25
= 15686 1
+ 8573 15617
+ 64 15690
+ 8580 15620
+ 8772 15692
= 15693 15154
= 15692 1
+ 8573 15293
+ 15117 15696
+ 8580 15295
+ 15138 15698
= 15699 15161
= 15698 1
+ 8573 15120
+ 15118 15702
+ 8580 15142
+ 15139 15704
= 15705 15168
spec 8583 15120 8584
refl 15703
law 15708
subst 15706 15702 15624 15707 15709
+ 8580 15168
+ 15139 8581
= 15711 15712
+ 14369 8
+ 14369 1
+ 5 15715
= 15714 15716
all 15717
spec 34 8573 3095
spec 15718 15118 15719
spec 15713 15120 15720
subst 15701 15703 15625 15710 15721
refl 15697
law 15723
subst 15700 15696 15625 15722 15724
+ 8580 15161
+ 15138 8581
= 15726 15727
spec 15718 15117 15719
spec 15728 15293 15729
subst 15695 15697 15626 15725 15730
refl 15691
law 15732
subst 15694 15690 15626 15731 15733
+ 8580 15154
+ 8772 8581
= 15735 15736
spec 15718 64 15719
spec 15737 15617 15738
subst 15689 15691 15627 15734 15739
refl 15685
law 15741
subst 15688 15684 15627 15740 15742
+ 15543 1
+ 17 8581
= 15744 15745
spec 14441 8573 14442
spec 15746 15618 15747
subst 15623 15685 15628 15743 15748
subst 15623 15628 15541 15683 15749
* 51 15178
* 15610 15178
+ 15751 15752
* 51 15543
* 15613 15543
+ 15754 15755
= 15756 1
+ 15178 15752
+ 15543 15755
= 15759 15744
= 15755 1
+ 15117 15120
+ 15497 15762
+ 15138 15142
+ 15499 15764
= 15765 1
+ 15118 15762
+ 64 15767
+ 15139 15764
+ 8772 15769
= 15770 15154
+ 15139 15161
+ 15138 15168
= 15772 15773
+ 15224 1
+ 5 15775
= 15227 15776
all 15777
spec 34 15118 3095
spec 15778 15117 15779
spec 15774 15120 15780
refl 15768
law 15782
subst 15771 15767 15617 15781 15783
spec 15502 15762 15503
subst 15766 15768 15618 15784 15785
* 2139 15178
+ 15507 15787
* 5 15543
* 10792 15543
+ 15789 15790
= 15791 1
+ 15497 15787
+ 15499 15790
= 15794 15500
= 15790 1
* 2139 5
* 2139 8573
+ 15797 15798
* 10792 17
* 10792 8580
+ 15800 15801
= 15802 1
+ 15117 15798
+ 15138 15801
= 15805 15161
= 15801 1
* 122 8573
* 1 15808
* 137 8580
* 5 15810
= 15811 59
= 15810 1
* 445 122
* 411 137
= 15815 7048
refl 15814
law 15817
subst 15816 445 8573 8647 15818
= 1 15815
* 411 1
* 137 335
= 15821 15822
all 15008
spec 86 122 3095
spec 15824 17 15825
spec 15823 122 15826
subst 15820 15814 15808 15827 15818
subst 15813 15814 15348 15819 15828
subst 15813 15348 15119 15362 15829
refl 15809
law 15831
subst 15812 15808 15119 15830 15832
* 10792 1
* 5 572
= 15834 15835
spec 85 122 8608
spec 15836 8573 15837
subst 15807 15809 15120 15833 15838
refl 15804
law 15840
subst 15806 15798 15120 15839 15841
+ 1 15801
= 15802 15843
= 15800 1
* 1 158
* 5 156
= 15847 59
spec 8645 5 8646
refl 15846
law 15850
subst 15848 158 8592 15849 15851
spec 15836 5 15837
subst 15845 15846 15117 15852 15853
refl 15799
law 15855
subst 15844 15797 15117 15854 15856
subst 15803 15804 15762 15842 15857
* 10792 25
+ 15800 15834
= 15859 15860
* 7138 8
* 7138 5
* 7138 1
+ 15863 15864
= 15862 15865
all 15866
spec 74 2139 3095
spec 15867 5 15868
spec 15861 8573 15869
subst 15796 15799 15762 15858 15870
refl 15793
law 15872
subst 15795 15787 15762 15871 15873
+ 1 15790
= 15791 15875
refl 15788
law 15877
subst 15876 15507 15497 15512 15878
subst 15792 15793 15763 15874 15879
* 15613 1
+ 59 15834
= 15881 15882
spec 79 2139 14601
spec 15883 15178 15884
subst 15761 15788 15763 15880 15885
subst 15761 15763 15618 15786 15886
refl 15758
law 15888
subst 15760 15752 15618 15887 15889
+ 1 15755
= 15756 15891
= 15754 1
* 51 8573
+ 1171 15894
* 51 8580
+ 7366 15896
= 15897 1
+ 5 15894
+ 17 15896
= 15900 25
spec 56 8573 3095
refl 15899
law 15903
subst 15901 15894 8573 15902 15904
+ 1 15896
= 15897 15906
spec 56 5 3095
refl 15895
law 15909
subst 15907 1171 5 15908 15910
subst 15898 15899 15178 15905 15911
* 51 25
+ 7366 55
= 15913 15914
spec 7697 5 7698
spec 15915 8573 15916
subst 15893 15895 15178 15912 15917
refl 15753
law 15919
subst 15892 15751 15178 15918 15920
subst 15757 15758 15619 15890 15921
* 15614 1
+ 55 15881
= 15923 15924
spec 7519 15610 7520
spec 15925 15178 15926
subst 15616 15753 15619 15922 15927
subst 15616 15619 15541 15750 15928
* 15611 1445
* 15614 412
= 15931 15923
refl 15930
law 15933
subst 15932 1445 15178 15519 15934
* 1 412
= 15114 15936
= 1630 1
+ 15610 51
+ 15613 51
= 15940 1
+ 51 2139
+ 1 15942
+ 5 279
= 15944 7554
spec 34 1 3095
spec 33 51 15946
spec 15945 2139 15947
+ 2139 51
+ 1 15949
+ 10792 51
+ 5 15951
= 15952 8
+ 10792 1
+ 1 10792
= 15954 15955
spec 15 2139 3095
spec 15956 51 15957
refl 15950
law 15959
subst 15953 15949 15942 15958 15960
+ 15613 1
+ 5 15954
= 15962 15963
spec 22 2139 14477
spec 15964 51 15965
subst 15941 15950 15943 15961 15966
subst 15941 15943 15611 15948 15967
s 15610
= 1 15940
+ 15610 0
s 15971
+ 15613 0
s 15973
= 15974 203
add0 15610
law 15976
refl 15972
law 15978
subst 15975 15971 15610 15977 15979
addS 15610 0
law 15981
subst 15941 15972 15969 15980 15982
refl 15939
law 15984
subst 15970 15939 15969 15983 15985
= 1630 203
= 391 1
* 15268 1
* 14670 5
= 15990 1
+ 55 335
+ 1171 421
= 15993 1
+ 1 335
+ 5 421
= 15996 8
spec 8645 1 8646
refl 15995
law 15999
subst 15997 335 2139 15998 16000
+ 1 421
= 15993 16002
refl 15992
law 16004
subst 16003 55 1 7512 16005
subst 15994 15995 15610 16001 16006
* 14670 1
+ 55 572
= 16008 16009
spec 7519 122 7520
spec 16010 1 16011
subst 15991 15992 15610 16007 16012
= 391 64
refl 296
law 16015
subst 16014 291 15268 15490 16016
subst 15988 15989 15610 16013 16017
refl 1444
law 16019
subst 15987 296 15610 16018 16020
subst 15938 15969 15939 15986 16021
subst 15938 15939 15611 15968 16022
refl 1446
law 16024
subst 15937 1444 15611 16023 16025
subst 15609 15930 15612 15935 16026
subst 15609 15612 15541 15929 16027
refl 1447
law 16029
subst 15608 1446 15541 16028 16030
subst 15116 15542 15126 15607 16031
subst 15116 15126 1451 15537 16032
gen 16033
gen 16034
gen 16035
gen 16036
mp 1456 15113 16037
intro 16038
imp 313 13895
all 16040
imp 16041 89
all 16042
imp 16043 89
imp 214 16044
all 16045
spec 16045 1 3095
spec 102 1 3095
mp 102 16047 16048
intro 16049
imp 295 13895
all 16051
imp 16052 89
all 16053
imp 16054 89
imp 362 16055
imp 16045 16056
all 16057
= 7 0
imp 16059 89
all 16060
imp 16061 89
imp 16062 1434
all 16063
imp 16064 89
all 16065
imp 16066 89
imp 107 16067
ind 16045
* 6 122
s 16070
* 16071 1
* 1191 0
s 16073
= 16072 16074
imp 16075 89
all 16076
imp 16077 89
imp 16062 16078
all 16079
spec 16065 0 3095
spec 191 1 3095
imp 107 196
imp 1189 16083
= 406 17
imp 16085 89
all 16086
imp 16087 89
imp 118 9056
imp 16088 16089
all 16090
spec 135 203 3095
spec 16091 0 16092
spec 16084 1 16093
mp 16062 16094 3095
spec 107 1 3095
mp 107 16095 16096
mp 190 16082 16097
intro 16098
dne 16099
intro 16100
gen 16101
mp 16080 16081 16102
intro 16103
intro 16104
mp 16068 16069 16105
spec 13444 5 13445
mp 112 16107 13447
mp 362 16108 3095
mp 214 3095 16109
= 7 383
imp 16111 89
all 16112
imp 16113 89
* 12932 17
s 16115
= 13905 16116
imp 16117 89
all 16118
imp 16119 89
imp 16114 16120
all 16121
imp 16122 89
all 16123
imp 16124 89
* 1392 5
= 16126 14116
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
= 123 122
imp 16133 89
all 16134
imp 16135 89
* 1505 5
= 16137 14127
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 444 16144
imp 14055 16145
imp 12930 16146
imp 754 16147
imp 12512 2265
imp 283 16149
all 16150
* 1649 5
s 14152
= 16152 16153
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 362 16160
imp 13053 16161
imp 16151 16162
imp 1785 16163
all 16164
imp 1376 3475
imp 283 16166
all 16167
* 1681 5
* 12205 1
s 16170
= 16169 16171
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 362 16178
imp 1387 16179
imp 16168 16180
imp 11132 16181
all 16182
all 16183
spec 1408 122 3095
spec 16184 17 16185
spec 16165 17 16186
spec 16148 5 16187
mp 1372 16188 3095
mp 1383 16189 3095
spec 102 17 3095
mp 16136 16190 16191
mp 692 16192 3095
= 7 386
imp 16194 89
all 16195
imp 16196 89
* 14257 17
s 16198
= 14285 16199
imp 16200 89
all 16201
imp 16202 89
imp 16197 16203
all 16204
imp 16205 89
all 16206
imp 16207 89
= 7 1233
imp 16209 89
all 16210
imp 16211 89
* 13197 1
* 13228 17
s 16214
= 16213 16215
imp 16216 89
all 16217
imp 16218 89
imp 16212 16219
all 16220
imp 16221 89
all 16222
imp 16223 89
* 137 16199
+ 16225 17
* 14257 16226
s 16227
= 14285 16228
imp 16229 89
all 16230
imp 16231 89
imp 16197 16232
all 16233
* 17 14116
+ 16235 1
spec 16222 16236 3095
* 1681 1
= 16238 5
imp 16239 89
all 16240
imp 16241 89
s 14361
* 13954 16243
* 122 16243
+ 16245 5
* 12932 16246
s 16247
= 1 16228
* 14257 1
s 16250
* 137 16251
+ 16252 1
* 14257 16253
s 16254
* 14259 16251
= 16255 16256
* 13228 1
s 16258
* 5 16259
+ 16260 1
* 13228 16261
s 16262
* 13228 5
s 16264
* 16265 16259
= 16263 16266
all 16267
spec 1419 12932 3095
spec 16268 122 16269
spec 16257 5 16270
refl 16248
law 16272
subst 16249 16248 16244 16271 16273
imp 2711 89
* 14259 16199
= 14285 16276
imp 16277 89
all 16278
imp 16279 89
* 13228 385
s 16281
= 16238 16282
imp 16283 89
all 16284
imp 16285 89
* 16282 5
= 16238 16287
imp 16288 89
all 16289
imp 16290 89
imp 16286 16291
= 14209 17
imp 16293 89
all 16294
imp 16295 89
= 14209 69
imp 16297 89
all 16298
imp 16299 89
imp 16296 16300
all 16301
* 203 784
s 16303
spec 1314 16304 3095
spec 16302 13954 16305
spec 16292 16243 16306
= 16213 16282
imp 16308 89
all 16309
imp 16310 89
imp 1789 16311
spec 16312 1 3095
spec 220 1 3095
spec 219 137 16314
spec 487 1 3095
spec 486 137 16316
mp 16197 16317 3095
mp 12367 16315 16318
mp 16275 16319 3095
mp 420 16313 16320
mp 14289 16307 16321
mp 16280 3095 16322
intro 16323
* 13228 122
s 16325
* 16282 16326
= 16213 16327
imp 16328 89
all 16329
imp 16330 89
subst 253 1 137 3095 4363
* 1233 1210
s 16333
* 16334 1
= 16335 5
imp 16336 89
all 16337
imp 16338 89
* 16243 13954
= 1 16276
* 14259 1
* 1 14259
= 16342 16343
spec 66 13954 3095
spec 16344 16243 16345
refl 16244
law 16347
subst 16341 16244 16340 16346 16348
* 12175 1
= 16350 16199
imp 16351 89
all 16352
imp 16353 89
= 16335 16326
imp 16355 89
all 16356
imp 16357 89
* 16326 5
= 16335 16359
imp 16360 89
all 16361
imp 16362 89
imp 16358 16363
* 3491 1686
s 16365
* 16366 1
= 16367 17
imp 16368 89
all 16369
imp 16370 89
= 16367 69
imp 16372 89
all 16373
imp 16374 89
imp 16371 16375
all 16376
spec 1314 12146 3095
spec 16377 16243 16378
spec 16364 13954 16379
* 12146 17
= 16381 16243
spec 16352 17 3095
mp 16382 16383 3095
intro 16384
mp 16354 16380 16385
subst 16339 16340 16244 16349 16386
subst 16331 137 1 16332 16387
mp 16280 3095 16388
intro 16389
mp 16275 16324 16390
intro 16391
dne 16392
subst 16242 16244 16248 16274 16393
intro 16394
gen 16395
mp 16234 16237 16396
intro 16397
mp 16224 3095 16398
intro 16399
gen 16400
mp 16129 3095 16401
intro 16402
dne 16403
mp 16208 3095 16404
intro 16405
gen 16406
mp 16132 16193 16407
intro 16408
dne 16409
mp 16125 3095 16410
intro 16411
gen 16412
mp 16043 16110 16413
intro 16414
dne 16415
intro 16416
intro 16417
gen 16418
mp 16058 16106 16419
mp 16046 16050 16420
intro 16421
intro 16422
gen 16423
gen 16424
mp 1443 16039 16425
intro 16426
s 158
* 17 16428
+ 16429 5
* 122 16430
s 16431
= 16432 1
* 5 1083
* 1 16434
+ 8590 8772
+ 16435 16436
+ 51 16437
s 445
* 16439 16428
= 1 16440
= 16440 1
+ 51 8772
+ 51 8590
* 16443 16444
+ 51 8573
+ 51 8592
* 16446 16447
= 16448 1
+ 16435 8772
+ 16444 16450
* 5 15119
+ 16452 8573
+ 16447 16453
= 16454 1
+ 8590 16450
+ 51 16456
+ 8592 16453
+ 51 16458
= 16459 279
+ 16452 1
+ 8592 16461
+ 8592 1
+ 16452 16463
= 16462 16464
+ 8701 8
+ 8701 1
+ 5 16467
= 16466 16468
all 16469
spec 34 8590 3095
spec 16470 16435 16471
spec 16465 8772 16472
refl 16457
law 16474
subst 16460 16456 16437 16473 16475
+ 16447 1
+ 51 16463
= 16477 16478
spec 7556 8590 7557
spec 16479 16450 16480
subst 16455 16457 16438 16476 16481
* 51 16444
* 8772 16444
+ 16483 16484
* 51 16447
* 8573 16447
+ 16486 16487
= 16488 1
+ 16444 16484
+ 16447 16487
= 16491 16477
= 16487 1
+ 8772 16435
+ 8573 1
+ 1 8573
= 16495 16496
spec 15 8772 3095
spec 16497 16435 16498
* 8772 8590
+ 15420 16500
* 8573 51
* 8573 8592
+ 16502 16503
= 16504 1
+ 8772 16500
+ 8573 16503
= 16507 16495
= 16503 1
* 1 1083
* 5 16510
* 5 7195
* 17 16512
= 16513 1
* 64 1083
spec 15429 1083 15430
* 59 1083
* 69 7195
* 1 7195
= 16518 16519
= 70 8590
spec 66 5 3095
spec 16521 1 16522
refl 16517
law 16524
subst 16520 59 64 16523 16525
= 1 16518
spec 8738 1 8739
spec 84 1083 16528
subst 16527 16517 16511 16529 16525
subst 16514 16517 16515 16526 16530
subst 16514 16515 16435 16516 16531
* 17 8590
* 5 16533
* 122 8592
* 17 16535
= 16536 70
= 16535 1
* 8590 17
* 8592 1
* 5 335
= 16540 16541
spec 85 17 8608
spec 16542 17 16543
* 70 17
* 158 122
= 16546 2139
refl 16545
law 16548
subst 16547 70 8590 8635 16549
= 1 16546
spec 15359 1 15360
spec 8737 17 16552
subst 16551 16545 16533 16553 16549
subst 16538 16545 16539 16550 16554
subst 16538 16539 16510 16544 16555
refl 16534
law 16557
subst 16537 16533 16510 16556 16558
* 17 335
= 15447 16560
spec 8738 17 8739
spec 16561 8590 16562
subst 16509 16534 16511 16559 16563
subst 16509 16511 16435 16532 16564
refl 16506
law 16566
subst 16508 16500 16435 16565 16567
+ 1 16503
= 16504 16569
spec 53 8772 3095
refl 16501
law 16572
subst 16570 15420 8772 16571 16573
subst 16505 16506 16494 16568 16574
* 8573 279
+ 16502 15447
= 16576 16577
* 8580 8
* 8580 5
+ 16580 15353
= 16579 16581
all 16582
spec 74 8772 3095
spec 16583 51 16584
spec 16578 8590 16585
subst 16493 16501 16494 16575 16586
subst 16493 16494 16450 16499 16587
refl 16490
law 16589
subst 16492 16484 16450 16588 16590
+ 1 16487
= 16488 16592
= 16486 1
* 51 8590
+ 940 16595
* 51 8592
+ 940 16597
= 16598 1
+ 51 16595
+ 51 16597
= 16601 279
spec 56 8590 3095
refl 16600
law 16604
subst 16602 16595 8590 16603 16605
+ 1 16597
= 16598 16607
refl 16596
law 16609
subst 16608 940 51 7688 16610
subst 16599 16600 16444 16606 16611
spec 7693 8590 7699
subst 16594 16596 16444 16612 16613
refl 16485
law 16615
subst 16593 16483 16444 16614 16616
subst 16489 16490 16451 16591 16617
* 16446 1
+ 55 15447
= 16619 16620
spec 7519 8772 7520
spec 16621 16444 16622
subst 16449 16485 16451 16618 16623
subst 16449 16451 16438 16482 16624
* 16443 1410
* 16446 16428
= 16627 16619
= 16428 1
+ 8590 51
+ 1 8592
= 16463 16631
spec 15 8590 3095
spec 16632 51 16633
s 8590
+ 8592 51
= 1 16636
= 16636 1
+ 8590 0
s 16639
+ 8592 0
s 16641
= 16642 203
add0 8590
law 16644
refl 16640
law 16646
subst 16643 16639 8590 16645 16647
addS 8590 0
law 16649
subst 16638 16640 16635 16648 16650
refl 16630
law 16652
subst 16637 16630 16635 16651 16653
= 16428 203
refl 1410
law 16656
subst 16655 70 8590 8635 16657
subst 16629 16635 16630 16654 16658
subst 16629 16630 16444 16634 16659
refl 16626
law 16661
subst 16628 1410 16444 16660 16662
* 1 16428
= 16440 16664
= 16439 1
+ 8772 51
spec 16497 51 16498
s 8772
+ 8573 51
= 1 16670
= 16670 1
+ 8772 0
s 16673
+ 8573 0
s 16675
= 16676 203
add0 8772
law 16678
refl 16674
law 16680
subst 16677 16673 8772 16679 16681
addS 8772 0
law 16683
subst 16672 16674 16669 16682 16684
refl 16667
law 16686
subst 16671 16667 16669 16685 16687
= 16439 203
refl 1415
law 16690
subst 16689 69 8772 8793 16691
subst 16666 16669 16667 16688 16692
subst 16666 16667 16443 16668 16693
refl 1416
law 16695
subst 16665 1415 16443 16694 16696
subst 16442 16626 16445 16663 16697
subst 16442 16445 16438 16625 16698
subst 16441 1416 16438 16699 16696
+ 16437 51
+ 8592 8573
+ 16452 16702
+ 16703 51
= 16704 1
+ 51 16436
+ 16435 16706
+ 16452 279
+ 51 16461
= 16708 16709
* 17 15141
+ 16711 8
+ 16711 1
+ 5 16713
= 16712 16714
all 16715
spec 34 16435 3095
spec 16716 51 16717
spec 16710 16436 16718
+ 16436 51
+ 16435 16720
+ 16702 51
+ 16452 16722
= 16723 16461
= 16722 1
+ 8590 16443
+ 8592 279
= 16727 16478
spec 16470 51 16471
spec 16728 8772 16729
+ 8590 16667
+ 8592 16670
= 16732 16463
refl 16731
law 16734
subst 16733 16667 16443 16668 16735
+ 16702 1
+ 8592 16495
= 16737 16738
+ 8701 5
+ 16740 1
= 16741 16466
all 16742
spec 23 8590 3095
spec 16743 8772 16744
spec 16739 51 16745
subst 16725 16731 16726 16736 16746
subst 16725 16726 16706 16730 16747
refl 16721
law 16749
subst 16724 16720 16706 16748 16750
+ 16703 1
+ 16452 16737
= 16752 16753
+ 16711 5
+ 16755 1
= 16756 16712
all 16757
spec 23 16435 3095
spec 16758 16436 16759
spec 16754 51 16760
subst 16705 16721 16707 16751 16761
subst 16705 16707 16438 16719 16762
s 16437
= 1 16704
+ 16437 0
s 16766
+ 16703 0
s 16768
= 16769 203
add0 16437
law 16771
refl 16767
law 16773
subst 16770 16766 16437 16772 16774
addS 16437 0
law 16776
subst 16705 16767 16764 16775 16777
refl 16701
law 16779
subst 16765 16701 16764 16778 16780
= 16432 203
= 16431 1
* 1 8772
+ 16784 5
+ 1 16785
* 17 16786
* 5 8573
+ 16788 17
+ 5 16789
* 122 16790
= 16791 1
* 17 16785
+ 70 16793
* 122 16789
+ 158 16795
= 16796 1
+ 8590 16793
+ 8592 16795
= 16799 16463
= 16795 1
* 17 16784
+ 16802 69
* 122 16788
+ 16804 445
= 16805 1
+ 16435 69
+ 16452 445
= 16808 16461
refl 16807
law 16810
subst 16809 69 8772 8793 16811
+ 1 445
= 16805 16813
= 16804 1
* 17 8772
* 1 16816
* 5 15808
= 16818 59
= 15808 1
* 8772 17
spec 16561 17 16562
* 69 17
= 15814 2139
refl 16823
law 16825
subst 16824 69 8772 8793 16826
= 1 15814
* 445 1
* 122 70
= 16829 16830
spec 15359 5 15360
spec 16831 17 16832
subst 16828 16823 16816 16833 16826
subst 16820 16823 16821 16827 16834
subst 16820 16821 16434 16822 16835
refl 16817
law 16837
subst 16819 16816 16434 16836 16838
* 8590 8772
spec 16542 8772 16543
* 70 8772
* 158 8573
= 16843 15118
refl 16842
law 16845
subst 16844 70 8590 8635 16846
= 1 16843
spec 8737 8772 16552
subst 16848 16842 16802 16849 16846
subst 16815 16842 16840 16847 16850
subst 16815 16840 16817 16841 16851
subst 16815 16817 16435 16839 16852
refl 16803
law 16854
subst 16814 16802 16435 16853 16855
subst 16806 16807 16450 16812 16856
+ 16788 1
* 122 16858
+ 16804 335
= 16859 16860
spec 15326 16784 15327
spec 16861 5 16862
subst 16801 16803 16450 16857 16863
refl 16798
law 16865
subst 16800 16793 16450 16864 16866
+ 1 16795
= 16796 16868
refl 16794
law 16870
subst 16869 70 8590 8635 16871
subst 16797 16798 16456 16867 16872
spec 15326 1 15327
spec 14543 16785 16874
subst 16792 16794 16456 16873 16875
subst 16792 16456 16437 16473 16876
= 16431 335
= 16430 1
+ 16785 1
+ 16789 5
= 16881 1
+ 16784 13
+ 16788 8
+ 5 16858
= 16884 16885
* 17 8580
+ 16887 8
+ 16887 1
+ 5 16889
= 16888 16890
all 16891
spec 34 16784 3095
spec 16892 1 16893
spec 16886 5 16894
+ 16784 8
+ 16788 18
= 16897 16858
refl 16896
law 16899
subst 16898 8 13 14727 16900
+ 16789 1
+ 16788 25
= 16902 16903
+ 16887 5
+ 16905 1
= 16906 16888
all 16907
spec 23 16784 3095
spec 16908 5 16909
spec 16904 1 16910
subst 16882 16896 16883 16901 16911
subst 16882 16883 16786 16895 16912
= 16430 13
= 16429 1
* 5 16444
* 17 16447
= 16917 1
+ 5 16784
spec 13868 16784 13869
* 5 8590
+ 7657 16921
* 17 8592
+ 14530 16923
= 16924 1
+ 5 16921
+ 17 16923
= 16927 25
= 16923 1
* 64 17
spec 15429 17 15430
* 59 17
* 69 122
= 16933 2139
refl 16932
law 16935
subst 16934 59 64 16523 16936
= 1 16933
spec 84 17 16528
subst 16938 16932 16921 16939 16936
subst 16929 16932 16930 16937 16940
subst 16929 16930 16784 16931 16941
refl 16926
law 16943
subst 16928 16921 16784 16942 16944
+ 1 16923
= 16924 16946
refl 16922
law 16948
subst 16947 7657 5 14553 16949
subst 16925 16926 16919 16945 16950
spec 14560 8590 14561
subst 16918 16922 16919 16951 16952
subst 16918 16919 16785 16920 16953
= 16429 70
refl 1411
law 16956
subst 16955 1410 16444 16660 16957
subst 16915 16916 16785 16954 16958
refl 1412
law 16960
subst 16914 1411 16785 16959 16961
subst 16879 16880 16786 16913 16962
refl 1413
law 16964
subst 16878 1412 16786 16963 16965
subst 16783 16787 16437 16877 16966
refl 1414
law 16968
subst 16782 1413 16437 16967 16969
subst 16433 16764 16701 16781 16970
subst 16433 16701 16438 16763 16971
subst 16433 16438 1416 16700 16972
gen 16973
gen 16974
gen 16975
mp 1420 16427 16976
intro 16977
* 10216 5
* 12146 1
s 16980
= 16979 16981
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
= 58 385
imp 16989 89
all 16990
spec 12929 203 3095
spec 289 1 3095
mp 289 16992 16993
= 123 137
imp 16995 89
all 16996
imp 16997 89
imp 1600 196
imp 12811 16999
spec 16091 17 16092
spec 17000 122 17001
+ 203 5
= 17003 17
spec 311 5 3095
+ 6 17
= 17006 1
+ 51 13
+ 178 5
= 1 17009
= 17009 1
+ 2728 5
= 17012 1
+ 51 18
= 17014 279
refl 7554
law 17016
subst 17015 8 13 14727 17017
+ 2728 1
+ 51 25
= 17019 17020
spec 7556 5 7557
spec 17021 1 17022
subst 17013 7554 17008 17018 17023
= 17009 13
= 178 1
spec 13868 51 13869
= 1 7302
= 7302 1
= 7314 203
add0 5
law 17031
refl 7586
law 17033
subst 17030 7585 5 17032 17034
addS 5 0
law 17036
subst 17029 7586 6 17035 17037
refl 2200
law 17039
subst 17028 2200 6 17038 17040
subst 17026 2200 7495 17027 17041
refl 7
law 17043
subst 17025 6 7495 17042 17044
subst 17011 7553 17008 17024 17045
subst 17010 7 17008 17046 17044
+ 279 5
spec 7555 5 7558
= 17006 42
refl 17003
law 17051
subst 17050 203 279 7599 17052
subst 17007 17048 17008 17049 17053
subst 17007 17008 7 17047 17054
subst 17007 7 17 3095 17055
mp 17004 17005 17056
intro 17057
mp 313 17002 17058
mp 16998 17059 3095
mp 444 16994 17060
* 13075 5
s 16350
= 17062 17063
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
* 10216 1
* 10215 10215
* 10215 17072
s 17073
= 17071 17074
imp 17075 89
all 17076
= 279 10215
imp 17078 89
all 17079
imp 17080 89
spec 1360 1388 3095
= 279 391
imp 17083 89
all 17084
imp 17085 89
imp 283 17086
imp 14063 17087
spec 1306 178 3095
spec 17088 385 17089
mp 14059 17090 14094
mp 1785 17091 3095
mp 17081 17082 17092
* 386 1210
s 17094
* 17095 5
s 16335
= 17096 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
* 383 17
* 383 13074
* 17105 17106
+ 17107 5
* 13075 17108
= 17109 17063
imp 17110 89
all 17111
imp 17112 89
* 291 5
* 291 10215
* 17114 17115
+ 17116 1
spec 17102 17117 3095
* 10216 17117
* 12146 17116
s 17120
= 17119 17121
spec 17111 17116 3095
= 17109 1
* 10216 17116
+ 17125 17071
* 13075 17107
+ 17127 17062
= 17128 1
+ 17125 17074
* 13074 13074
* 13074 17131
s 17132
+ 17127 17133
= 17134 1
* 1504 17116
s 17136
+ 17125 17137
* 12084 17107
s 17139
+ 17127 17140
= 17141 1
+ 10216 1504
* 17143 17116
s 17144
+ 13075 12084
* 17146 17107
s 17147
* 1 17107
s 17149
= 17148 17150
= 1 12175
= 12175 1
+ 291 178
* 17154 784
s 17155
+ 383 291
* 17157 1205
s 17158
= 17159 1
+ 10215 1504
s 17161
= 1 17146
+ 13075 1
+ 13074 1
s 17165
= 17164 17166
spec 11 10215 3095
spec 17167 1504 17168
refl 17143
law 17170
subst 17163 17143 17162 17169 17171
= 17159 203
* 17157 1
+ 394 296
= 17174 17175
+ 386 5
* 17177 1
+ 13671 59
= 17178 17179
all 17180
spec 80 291 3095
spec 17181 178 17182
spec 17176 784 17183
refl 17156
law 17185
subst 17173 17155 17161 17184 17186
subst 17160 17162 17143 17172 17187
* 1 1205
s 17189
= 12175 17190
+ 291 17
s 17192
= 1 17157
addS 291 17
law 17195
refl 17154
law 17197
subst 17194 17154 17193 17196 17198
= 386 203
+ 383 122
= 1 17201
refl 17192
law 17203
subst 17202 17192 137 3095 17204
refl 383
law 17206
subst 17200 137 17192 17205 17207
subst 14692 17193 17154 17199 17208
refl 12146
law 17210
subst 17191 383 17154 17209 17211
subst 17153 17156 17143 17188 17212
subst 17152 12146 17143 17213 17211
refl 17145
law 17215
subst 17151 17143 12146 17214 17216
+ 17125 17136
s 17218
+ 17127 17139
s 17220
= 17221 203
= 1 17147
* 17146 1
* 13075 1
* 12084 1
+ 17225 17226
= 17224 17227
+ 17095 5
* 17229 1
* 17095 1
+ 17231 59
= 17230 17232
all 17233
spec 80 10216 3095
spec 17234 1504 17235
spec 17228 17116 17236
refl 17144
law 17238
subst 17223 17144 17218 17237 17239
refl 17219
law 17241
subst 17222 17218 17144 17240 17242
addS 17125 17136
law 17244
subst 17142 17219 17145 17243 17245
subst 17142 17145 17121 17217 17246
+ 17127 203
= 17134 17248
= 1 17139
= 17139 1
* 178 17114
* 784 17115
* 17252 17253
* 1205 17106
* 1 17255
= 17256 17132
* 291 17105
= 1 17258
= 17258 1
* 178 5
* 291 17261
* 291 17
* 383 17263
= 17264 394
refl 17262
law 17266
subst 17265 17261 784 3095 17267
+ 16788 8592
+ 8772 17269
+ 5 17270
= 1 17264
= 17264 1
+ 5 8772
* 15268 17274
* 14670 15121
= 17276 1
+ 17274 17269
+ 15121 1
+ 17 16495
= 17279 17280
spec 14441 8772 14442
spec 17281 17269 17282
* 51 17274
* 122 17274
+ 17284 17285
* 51 15121
* 137 15121
+ 17287 17288
= 17289 1
+ 17274 17285
+ 15121 17288
= 17292 17279
= 17288 1
+ 8592 16788
+ 1 8701
= 16467 17296
spec 15 8592 3095
spec 17297 16788 17298
* 122 8772
+ 158 17300
* 137 8573
+ 156 17302
= 17303 1
+ 8592 17300
+ 8701 17302
= 17306 16467
= 17302 1
* 5 445
* 17 411
= 17310 70
refl 17309
law 17312
subst 17311 445 8573 8647 17313
* 8592 17
* 8701 1
* 17 572
= 17316 17317
spec 8738 122 8739
spec 17318 17 17319
* 158 17
* 156 122
= 17322 2139
refl 17321
law 17324
subst 17323 158 8592 15849 17325
= 1 17322
* 156 1
* 137 70
= 17328 17329
spec 15824 5 15825
spec 17330 17 17331
subst 17327 17321 17300 17332 17325
subst 17308 17321 17315 17326 17333
subst 17308 17315 17309 17320 17334
subst 17308 17309 16788 17314 17335
refl 17305
law 17337
subst 17307 17300 16788 17336 17338
+ 1 17302
= 17303 17340
refl 17301
law 17342
subst 17341 158 8592 15849 17343
subst 17304 17305 17295 17339 17344
* 137 25
+ 156 572
= 17346 17347
* 385 8
+ 618 621
= 17349 17350
all 17351
spec 74 122 3095
spec 17352 5 17353
spec 17348 8772 17354
subst 17294 17301 17295 17345 17355
subst 17294 17295 17269 17299 17356
refl 17291
law 17358
subst 17293 17285 17269 17357 17359
+ 1 17288
= 17289 17361
= 17287 1
* 51 8772
+ 1171 17364
+ 7366 15894
= 17366 1
+ 5 17364
+ 17 15894
= 17369 25
spec 56 8772 3095
refl 17368
law 17372
subst 17370 17364 8772 17371 17373
+ 1 15894
= 17366 17375
refl 17365
law 17377
subst 17376 1171 5 15908 17378
subst 17367 17368 17274 17374 17379
spec 15915 8772 15916
subst 17363 17365 17274 17380 17381
refl 17286
law 17383
subst 17362 17284 17274 17382 17384
subst 17290 17291 17278 17360 17385
spec 16010 17274 16011
subst 17277 17286 17278 17386 17387
subst 17277 17278 17271 17283 17388
* 15268 17261
* 14670 17263
= 17391 16008
= 17263 1
* 2728 5
* 15268 17
= 17395 1
+ 1171 69
+ 7366 445
= 17398 1
+ 5 69
+ 17 445
= 17401 25
refl 17400
law 17403
subst 17402 69 8772 8793 17404
= 17398 16813
refl 17397
law 17407
subst 17406 1171 5 15908 17408
subst 17399 17400 17274 17405 17409
= 15989 15992
spec 7519 17 7520
spec 17411 5 17412
subst 17396 17397 17274 17410 17413
= 17263 8590
refl 17261
law 17416
subst 17415 178 2728 7327 17417
subst 17393 17394 17274 17414 17418
refl 17390
law 17420
subst 17392 17261 17274 17419 17421
* 1 17263
= 17264 17423
subst 17424 291 15268 15490 17267
subst 17273 17390 17275 17422 17425
subst 17273 17275 17271 17389 17426
subst 17272 17262 17271 17427 17267
+ 5 8592
* 2728 17429
+ 17 8701
* 15268 17431
= 17432 1
+ 8772 16788
+ 17429 17434
+ 8573 16887
+ 17431 17436
= 17437 1
+ 8592 17434
+ 5 17439
+ 8701 17436
+ 17 17441
= 17442 25
= 17441 1
+ 8772 17295
+ 8701 16887
+ 8573 17446
= 17447 16495
refl 17445
law 17449
subst 17448 17295 17269 17299 17450
+ 8701 16495
+ 8573 16467
= 17452 17453
+ 1971 8
+ 5 8763
= 17455 17456
all 17457
spec 34 8592 3095
spec 17458 8772 17459
spec 17454 16788 17460
subst 17444 17445 17270 17451 17461
refl 17440
law 17463
subst 17443 17439 17270 17462 17464
+ 17431 1
+ 17 16467
= 17466 17467
spec 14441 8592 14442
spec 17468 17434 17469
subst 17438 17440 17271 17465 17470
* 51 17429
* 17 17429
+ 17472 17473
* 51 17431
* 122 17431
+ 17475 17476
= 17477 1
+ 17429 17473
+ 17431 17476
= 17480 17466
= 17476 1
+ 69 16923
* 122 8701
+ 445 17484
= 17485 1
+ 8772 16923
+ 8573 17484
= 17488 16495
= 17484 1
* 8772 122
spec 16561 122 16562
* 445 137
= 17493 7048
refl 16933
law 17495
subst 17494 69 8772 8793 17496
= 1 17493
spec 16831 122 16832
subst 17498 16933 16923 17499 17496
subst 17490 16933 17491 17497 17500
subst 17490 17491 16788 17492 17501
refl 17487
law 17503
subst 17489 16923 16788 17502 17504
+ 1 17484
= 17485 17506
refl 17483
law 17508
subst 17507 69 8772 8793 17509
subst 17486 17487 17434 17505 17510
* 122 25
+ 445 335
= 17512 17513
spec 15326 5 15327
spec 17514 8592 17515
subst 17482 17483 17434 17511 17516
refl 17479
law 17518
subst 17481 17473 17434 17517 17519
+ 1 17476
= 17477 17521
= 17475 1
+ 1171 16597
* 51 8701
+ 7366 17525
= 17526 1
+ 5 16597
+ 17 17525
= 17529 25
spec 56 8592 3095
refl 17528
law 17532
subst 17530 16597 8592 17531 17533
+ 1 17525
= 17526 17535
refl 17524
law 17537
subst 17536 1171 5 15908 17538
subst 17527 17528 17429 17534 17539
spec 15915 8592 15916
subst 17523 17524 17429 17540 17541
refl 17474
law 17543
subst 17522 17472 17429 17542 17544
subst 17478 17479 17435 17520 17545
spec 17411 17429 17412
subst 17433 17474 17435 17546 17547
subst 17433 17435 17271 17471 17548
* 2728 17114
* 15268 17105
= 17551 15989
= 17105 1
* 15268 5
* 14670 17
= 17555 1
+ 1171 158
+ 7366 156
= 17558 1
+ 5 158
+ 17 156
= 17561 25
refl 17560
law 17563
subst 17562 158 8592 15849 17564
+ 1 156
= 17558 17566
refl 17557
law 17568
subst 17567 1171 5 15908 17569
subst 17559 17560 17429 17565 17570
spec 16010 5 16011
subst 17556 17557 17429 17571 17572
= 17105 8590
refl 17114
law 17575
subst 17574 291 15268 15490 17576
subst 17553 17554 17429 17573 17577
refl 17550
law 17579
subst 17552 17114 17429 17578 17580
* 1 17105
= 17258 17582
refl 17252
law 17584
subst 17583 178 2728 7327 17585
subst 17260 17550 17430 17581 17586
subst 17260 17430 17271 17549 17587
subst 17260 17271 17262 17428 17588
subst 17260 17262 10215 17268 17589
subst 17259 17252 10215 17590 17585
* 13074 1
= 17592 17132
= 1 17255
= 17255 1
* 784 291
* 17596 10215
* 1205 383
* 17598 13074
* 1 13074
= 17599 17600
= 2278 17189
spec 66 784 3095
spec 17602 291 17603
refl 17597
law 17605
subst 17601 17596 10215 17604 17606
= 1 17599
* 17598 1
* 1205 394
= 17609 17610
* 2287 1
* 1210 59
= 17612 17613
all 17614
spec 86 784 3095
spec 17615 291 17616
spec 17611 10215 17617
subst 17608 17597 17253 17618 17606
subst 17595 17597 17072 17607 17619
refl 17253
law 17621
subst 17594 17253 17072 17620 17622
refl 17073
law 17624
subst 17593 17072 17253 17623 17625
subst 17257 10215 17252 17591 17626
* 17105 1
* 12084 17628
* 17258 2278
= 17629 17630
* 12130 59
* 391 1219
= 17632 17633
all 17634
* 8847 59
* 2112 70
= 17636 17637
all 17638
all 17639
spec 1367 178 3095
spec 17640 784 17641
spec 17635 17114 17642
spec 17631 17115 17643
subst 17251 17254 17073 17627 17644
refl 17136
law 17646
subst 17250 17136 17073 17645 17647
refl 17130
law 17649
subst 17249 17073 17136 17648 17650
subst 17135 17138 17121 17247 17651
+ 17127 1
= 17128 17653
refl 17126
law 17655
subst 17654 17071 17074 3095 17656
subst 17129 17130 17121 17652 17657
+ 17107 1
* 13075 17659
+ 17127 17225
= 17660 17661
* 17095 8
+ 17096 17231
= 17663 17664
all 17665
spec 74 10216 3095
spec 17666 17116 17667
spec 17662 1 17668
subst 17124 17126 17121 17658 17669
mp 17122 17123 17670
intro 17671
mp 17113 17118 17672
intro 17673
mp 17104 3095 17674
intro 17675
gen 17676
mp 17077 17093 17677
intro 17678
dne 17679
mp 17070 3095 17680
intro 17681
gen 17682
mp 16991 17061 17683
intro 17684
dne 17685
mp 16988 3095 17686
intro 17687
gen 17688
mp 361 3095 17689
intro 17690
dne 17691
intro 17692
intro 17693
intro 17694
intro 17695
gen 17696
gen 17697
gen 17698
gen 17699
mp 1409 16978 17700
intro 17701
* 411 69
= 17703 1
* 122 83
* 122 69
* 137 17706
= 17707 1
* 122 15428
* 156 158
= 1 17710
spec 17330 70 17331
refl 1363
law 17713
subst 17711 1363 17709 17712 17714
= 17707 572
= 17706 1
* 17 158
= 1 17718
= 17718 1
= 17718 70
refl 15428
law 17722
subst 17721 70 8590 8635 17723
subst 17720 16921 16784 16942 17724
subst 17719 15428 16784 17725 17723
* 17 64
= 17300 1
* 1 69
= 17309 59
refl 17729
law 17731
subst 17730 69 8772 8793 17732
* 8590 5
spec 16542 5 16543
* 70 5
= 17321 8590
refl 17736
law 17738
subst 17737 70 8590 8635 17739
= 1 17321
spec 8737 5 16552
subst 17741 17736 17727 17742 17739
subst 17728 17736 17734 17740 17743
subst 17728 17734 17729 17735 17744
subst 17728 17729 16784 17733 17745
= 17706 335
refl 83
law 17748
subst 17747 59 64 16523 17749
subst 17717 17727 16784 17746 17750
subst 17717 16784 15428 17726 17751
refl 17705
law 17753
subst 17716 83 15428 17752 17754
subst 17708 17709 1363 17715 17755
spec 15823 59 15826
subst 17704 17705 1363 17756 17757
gen 17758
gen 17759
gen 17760
gen 17761
mp 1368 17702 17762
intro 17763
* 178 1
* 17 1083
s 17766
= 17765 17767
imp 17768 89
all 17769
imp 17770 89
s 59
* 6 17772
= 17773 1355
spec 17769 17772 3095
s 64
* 203 17776
* 1 7472
s 17778
= 17777 17779
* 6 5
s 17781
* 1245 17782
= 17783 1
+ 7472 17778
+ 7472 17785
+ 7472 17786
+ 1 17787
+ 1 17788
+ 1 17789
+ 51 17790
+ 51 17791
* 203 7638
s 17793
* 6 955
s 17795
= 1 17796
= 17796 1
+ 17791 51
+ 952 1354
+ 952 17800
+ 952 17801
+ 5 17802
+ 5 17803
+ 5 17804
+ 51 17805
+ 17806 51
= 17807 1
+ 17790 51
+ 51 17809
+ 17805 51
+ 51 17811
= 17812 279
= 17811 1
+ 51 17789
+ 1 17815
spec 15945 17789 15947
+ 17789 51
+ 1 17818
+ 17804 51
+ 5 17820
= 17821 8
= 17820 1
+ 51 17788
+ 1 17824
spec 15945 17788 15947
+ 17788 51
+ 1 17827
+ 17803 51
+ 5 17829
= 17830 8
= 17829 1
+ 51 17787
+ 1 17833
spec 15945 17787 15947
+ 17787 51
+ 1 17836
+ 17802 51
+ 5 17838
= 17839 8
= 17838 1
+ 51 17786
+ 7472 17842
+ 952 279
+ 51 961
= 17844 17845
+ 1083 8
+ 5 1084
= 17847 17848
all 17849
spec 34 7472 3095
spec 17850 51 17851
spec 17846 17786 17852
+ 17786 51
+ 7472 17854
+ 17801 51
+ 952 17856
= 17857 961
= 17856 1
+ 51 17785
+ 7472 17860
spec 17846 17785 17852
+ 17785 51
+ 7472 17863
+ 17800 51
+ 952 17865
= 17866 961
= 17865 1
+ 51 17778
+ 7472 17869
spec 17846 17778 17852
+ 17778 51
+ 7472 17872
+ 1354 51
+ 952 17874
= 17875 961
+ 1354 1
+ 1 1354
= 17877 17878
spec 15 17778 3095
spec 17879 51 17880
refl 17873
law 17882
subst 17876 17872 17869 17881 17883
+ 17800 1
+ 952 17877
= 17885 17886
+ 1083 5
+ 17888 1
= 17889 17847
all 17890
spec 23 7472 3095
spec 17891 17778 17892
spec 17887 51 17893
subst 17868 17873 17870 17884 17894
subst 17868 17870 17860 17871 17895
refl 17864
law 17897
subst 17867 17863 17860 17896 17898
+ 17801 1
+ 952 17885
= 17900 17901
spec 17891 17785 17892
spec 17902 51 17903
subst 17859 17864 17861 17899 17904
subst 17859 17861 17842 17862 17905
refl 17855
law 17907
subst 17858 17854 17842 17906 17908
+ 17802 1
+ 952 17900
= 17910 17911
spec 17891 17786 17892
spec 17912 51 17913
subst 17841 17855 17843 17909 17914
subst 17841 17843 17833 17853 17915
refl 17837
law 17917
subst 17840 17836 17833 17916 17918
+ 17803 1
+ 5 17910
= 17920 17921
spec 22 17787 14477
spec 17922 51 17923
subst 17832 17837 17834 17919 17924
subst 17832 17834 17824 17835 17925
refl 17828
law 17927
subst 17831 17827 17824 17926 17928
+ 17804 1
+ 5 17920
= 17930 17931
spec 22 17788 14477
spec 17932 51 17933
subst 17823 17828 17825 17929 17934
subst 17823 17825 17815 17826 17935
refl 17819
law 17937
subst 17822 17818 17815 17936 17938
+ 17805 1
+ 5 17930
= 17940 17941
spec 22 17789 14477
spec 17942 51 17943
subst 17814 17819 17816 17939 17944
subst 17814 17816 17791 17817 17945
refl 17810
law 17947
subst 17813 17809 17791 17946 17948
+ 17806 1
+ 51 17940
= 17950 17951
spec 7556 17790 7557
spec 17952 51 17953
subst 17808 17810 17792 17949 17954
s 17791
= 1 17807
+ 17791 0
s 17958
+ 17806 0
s 17960
= 17961 203
add0 17791
law 17963
refl 17959
law 17965
subst 17962 17958 17791 17964 17966
addS 17791 0
law 17968
subst 17808 17959 17956 17967 17969
refl 17799
law 17971
subst 17957 17799 17956 17970 17972
= 17796 203
= 17795 1
* 279 7484
* 7495 7620
= 17977 1
+ 1 17786
+ 7484 17979
+ 5 17801
+ 7620 17981
= 17982 1
+ 7483 17979
+ 51 17984
+ 7619 17981
+ 51 17986
= 17987 279
= 17986 1
+ 7482 17979
+ 1 17990
+ 7618 17981
+ 5 17992
= 17993 8
= 17992 1
+ 7472 17979
+ 1 17996
+ 952 17981
+ 5 17998
= 17999 8
+ 952 8
+ 5 961
= 18001 18002
spec 17850 1 17851
spec 18003 17786 18004
refl 17997
law 18006
subst 18000 17996 17788 18005 18007
+ 7618 1
= 18009 18002
spec 22 7472 14477
spec 18010 17979 18011
subst 17995 17997 17789 18008 18012
refl 17991
law 18014
subst 17994 17990 17789 18013 18015
+ 7619 1
+ 5 18009
= 18017 18018
spec 22 7482 14477
spec 18019 17979 18020
subst 17989 17991 17790 18016 18021
refl 17985
law 18023
subst 17988 17984 17790 18022 18024
+ 51 18017
= 7622 18026
spec 7556 7483 7557
spec 18027 17979 18028
subst 17983 17985 17791 18025 18029
* 51 7484
* 1 7484
+ 18031 18032
* 51 7620
* 5 7620
+ 18034 18035
= 18036 1
+ 7484 18032
+ 7620 18035
= 18039 7622
= 18035 1
* 1 7483
+ 52 18042
* 5 7619
+ 7657 18044
= 18045 1
+ 1 18042
+ 5 18044
= 18048 8
= 18044 1
* 1 7482
+ 7472 18051
* 5 7618
+ 952 18053
= 18054 961
* 5 8
+ 952 59
= 18056 18057
spec 73 1 7667
spec 18058 7472 18059
refl 18052
law 18061
subst 18055 18051 17785 18060 18062
spec 18058 7482 18059
subst 18050 18052 17786 18063 18064
refl 18047
law 18066
subst 18049 18042 17786 18065 18067
+ 1 18044
= 18045 18069
refl 18043
law 18071
subst 18070 52 1 7660 18072
subst 18046 18047 17979 18068 18073
spec 7666 7483 7668
subst 18041 18043 17979 18074 18075
refl 18038
law 18077
subst 18040 18032 17979 18076 18078
+ 1 18035
= 18036 18080
= 18034 1
* 51 7483
+ 940 18083
* 51 7619
+ 940 18085
= 18086 1
+ 51 18083
+ 51 18085
= 18089 279
= 18085 1
* 51 7482
+ 55 18092
* 51 7618
+ 1171 18094
= 18095 1
+ 1 18092
+ 5 18094
= 18098 8
= 18094 1
* 51 7472
+ 55 18101
* 51 952
+ 1171 18103
= 18104 1
+ 1 18101
+ 5 18103
= 18107 8
spec 56 7472 3095
refl 18106
law 18110
subst 18108 18101 7472 18109 18111
+ 1 18103
= 18104 18113
refl 18102
law 18115
subst 18114 55 1 7512 18116
subst 18105 18106 7482 18112 18117
spec 7697 1 7698
spec 7696 7472 18119
subst 18100 18102 7482 18118 18120
refl 18097
law 18122
subst 18099 18092 7482 18121 18123
+ 1 18094
= 18095 18125
refl 18093
law 18127
subst 18126 55 1 7512 18128
subst 18096 18097 7483 18124 18129
spec 7696 7482 18119
subst 18091 18093 7483 18130 18131
refl 18088
law 18133
subst 18090 18083 7483 18132 18134
+ 1 18085
= 18086 18136
refl 18084
law 18138
subst 18137 940 51 7688 18139
subst 18087 18088 7484 18135 18140
spec 7693 7483 7699
subst 18082 18084 7484 18141 18142
refl 18033
law 18144
subst 18081 18031 7484 18143 18145
subst 18037 18038 17980 18079 18146
spec 7518 7484 7521
subst 17978 18033 17980 18147 18148
subst 17978 17980 17791 18030 18149
* 279 7638
* 7495 955
= 18152 7516
refl 18151
law 18154
subst 18153 7638 7484 7721 18155
* 1 955
= 17795 18157
refl 17793
law 18159
subst 18158 203 279 7599 18160
subst 17975 18151 17976 18156 18161
subst 17975 17976 17791 18150 18162
refl 17794
law 18164
subst 17974 17793 17791 18163 18165
subst 17798 17956 17799 17973 18166
subst 17798 17799 17792 17955 18167
subst 17797 17794 17792 18168 18165
+ 51 7482
* 7493 18170
+ 51 7618
* 7496 18172
= 18173 1
+ 1 17979
+ 51 18175
+ 18170 18176
+ 5 17981
+ 51 18178
+ 18172 18179
= 18180 1
+ 7482 18176
+ 51 18182
+ 7618 18179
+ 51 18184
= 18185 279
= 18184 1
+ 7472 18176
+ 1 18188
+ 952 18179
+ 5 18190
= 18191 8
= 18190 1
+ 7472 18175
+ 51 18194
+ 952 18178
+ 51 18196
= 18197 279
= 18196 1
spec 18003 17979 18004
subst 18199 17997 17789 18008 18200
refl 18195
law 18202
subst 18198 18194 17789 18201 18203
spec 17846 18175 17852
subst 18193 18195 17815 18204 18205
refl 18189
law 18207
subst 18192 18188 17815 18206 18208
spec 18010 18176 18011
subst 18187 18189 17816 18209 18210
subst 18187 17816 17791 17817 18211
refl 18183
law 18213
subst 18186 18182 17791 18212 18214
+ 18172 1
+ 51 18009
= 18216 18217
spec 7556 7482 7557
spec 18218 18176 18219
subst 18181 18183 17792 18215 18220
* 51 18170
* 279 18170
+ 18222 18223
* 51 18172
* 7495 18172
+ 18225 18226
= 18227 1
+ 18170 18223
+ 18172 18226
= 18230 18216
= 18226 1
+ 1 17785
+ 18170 18233
+ 5 17800
+ 18172 18235
= 18236 1
+ 7482 18233
+ 51 18238
+ 7618 18235
+ 51 18240
= 18241 279
= 18240 1
+ 7472 18233
+ 1 18244
+ 952 18235
+ 5 18246
= 18247 8
spec 18003 17785 18004
refl 18245
law 18250
subst 18248 18244 17979 18249 18251
spec 18010 18233 18011
subst 18243 18245 18175 18252 18253
refl 18239
law 18255
subst 18242 18238 18175 18254 18256
spec 18218 18233 18219
subst 18237 18239 18176 18257 18258
* 1 18170
+ 18222 18260
* 5 18172
+ 18225 18262
= 18263 1
+ 18170 18260
+ 18172 18262
= 18266 18216
= 18262 1
+ 52 18051
+ 7657 18053
= 18270 1
+ 1 18051
+ 5 18053
= 18273 8
refl 18272
law 18275
subst 18274 18051 17785 18060 18276
+ 1 18053
= 18270 18278
refl 18269
law 18280
subst 18279 52 1 7660 18281
subst 18271 18272 18233 18277 18282
spec 7666 7482 7668
subst 18268 18269 18233 18283 18284
refl 18265
law 18286
subst 18267 18260 18233 18285 18287
+ 1 18262
= 18263 18289
= 18225 1
+ 940 18092
+ 940 18094
= 18293 1
+ 51 18092
+ 51 18094
= 18296 279
refl 18295
law 18298
subst 18297 18092 7482 18121 18299
= 18293 18125
refl 18292
law 18302
subst 18301 940 51 7688 18303
subst 18294 18295 18170 18300 18304
spec 7693 7482 7699
subst 18291 18292 18170 18305 18306
refl 18261
law 18308
subst 18290 18222 18170 18307 18309
subst 18264 18265 18234 18288 18310
spec 7518 18170 7521
subst 18232 18261 18234 18311 18312
subst 18232 18234 18176 18259 18313
refl 18229
law 18315
subst 18231 18223 18176 18314 18316
+ 1 18226
= 18227 18318
refl 18224
law 18320
subst 18319 18222 18170 18307 18321
subst 18228 18229 18177 18317 18322
spec 7535 18170 7536
subst 18174 18224 18177 18323 18324
subst 18174 18177 17792 18221 18325
* 203 1
s 18327
* 7493 18328
* 7496 17782
= 18330 7533
= 17782 1
+ 7482 51
+ 7618 51
= 18334 1
+ 51 7472
+ 1 18336
spec 15945 7472 15947
+ 7472 51
+ 1 18339
+ 952 51
+ 5 18341
= 18342 8
= 961 7510
spec 15 7472 3095
spec 18344 51 18345
refl 18340
law 18347
subst 18343 18339 18336 18346 18348
spec 18010 51 18011
subst 18335 18340 18337 18349 18350
subst 18335 18337 18170 18338 18351
s 7482
= 1 18334
+ 7482 0
s 18355
+ 7618 0
s 18357
= 18358 203
add0 7482
law 18360
refl 18356
law 18362
subst 18359 18355 7482 18361 18363
addS 7482 0
law 18365
subst 18335 18356 18353 18364 18366
refl 18333
law 18368
subst 18354 18333 18353 18367 18369
= 17782 203
= 17781 1
= 17781 64
refl 18327
law 18374
subst 18373 203 279 7599 18375
subst 18372 7499 7482 7523 18376
refl 18328
law 18378
subst 18371 18327 7482 18377 18379
subst 18332 18353 18333 18370 18380
subst 18332 18333 18170 18352 18381
refl 18329
law 18383
subst 18331 18328 18170 18382 18384
* 1 17782
= 17783 18386
* 7485 18328
refl 18388
law 18389
subst 18387 7485 7493 7604 18390
subst 17784 18329 18171 18385 18391
subst 17784 18171 17792 18326 18392
subst 17784 17792 17794 18169 18393
subst 17780 203 5 7478 18394
mp 17774 17775 18395
intro 18396
mp 17771 3095 18397
intro 18398
gen 18399
mp 206 7444 18400
intro 18401
dne 18402
intro 18403
gen 18404
mp 1361 17764 18405
intro 18406
imp 1342 89
all 18408
= 13465 17
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 1581 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
spec 308 7475 3095
spec 18419 17 18420
imp 1589 89
all 18422
imp 18423 89
spec 18422 1 3095
imp 13472 1589
* 1389 1
+ 18427 5
= 18428 784
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 9934 18433
imp 18434 89
imp 18435 9943
all 18436
= 1335 1205
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
imp 1195 18442
imp 18443 89
= 1205 1197
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 1195 18449
imp 18450 89
imp 18444 18451
all 18452
all 18453
spec 1346 122 3095
spec 18454 17 18455
spec 18437 5 18456
spec 18426 1 18457
mp 1342 18458 3095
mp 1204 18425 18459
intro 18460
mp 18424 3095 18461
intro 18462
gen 18463
mp 18409 18421 18464
intro 18465
dne 18466
gen 18467
gen 18468
gen 18469
mp 1353 18407 18470
intro 18471
mp 1341 3095 13611
intro 18473
dne 18474
mp 1195 3095 18475
mp 1339 3095 3095
intro 18477
intro 18478
mp 1341 3095 18479
intro 18480
dne 18481
spec 1464 1 3095
= 385 1
= 1 13624
subst 18485 1335 137 3095 13634
subst 18484 1335 1197 13635 18486
mp 1198 18483 18487
intro 18488
mp 1466 3095 18489
intro 18490
gen 18491
mp 1338 18482 18492
intro 18493
dne 18494
mp 1201 18476 18495
intro 18496
intro 18497
gen 18498
gen 18499
gen 18500
gen 18501
mp 1347 18472 18502
intro 18503
= 8 291
imp 18505 89
all 18506
imp 18507 89
imp 18508 252
imp 283 18509
all 18510
imp 18511 1323
imp 18512 89
imp 18513 89
imp 283 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 1331 18519
all 18520
imp 534 252
imp 283 18522
all 18523
imp 18524 210
imp 18525 89
imp 18526 89
imp 283 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
ind 1331
= 59 178
imp 18534 89
all 18535
imp 18536 89
imp 534 18537
imp 283 18538
all 18539
imp 112 89
imp 18540 18541
imp 18542 89
imp 18543 89
imp 289 18544
imp 18545 89
spec 18530 203 3095
mp 289 3095 16993
= 279 0
imp 18549 89
all 18550
imp 18551 89
spec 191 0 3095
imp 118 283
imp 358 18554
all 18555
spec 135 51 3095
spec 18556 1 18557
spec 18555 0 18558
mp 283 18559 3095
mp 534 18560 3095
mp 18552 18553 18561
intro 18562
dne 18563
intro 18564
intro 18565
gen 18566
mp 18540 3095 18567
mp 112 18568 13447
intro 18569
mp 18543 18548 18570
intro 18571
mp 18546 18547 18572
intro 18573
mp 18532 18533 18574
= 8 383
imp 18576 89
all 18577
imp 18578 89
imp 18579 252
imp 283 18580
all 18581
imp 1600 89
imp 18582 18583
imp 18584 89
imp 18585 89
imp 283 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
* 5 178
= 279 18592
imp 18593 89
all 18594
imp 18595 89
* 17 291
= 59 18597
imp 18598 89
all 18599
imp 18600 89
imp 18508 18601
imp 283 18602
all 18603
= 123 18592
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
imp 18604 18609
imp 18610 89
imp 18611 89
imp 18596 18612
imp 18613 89
spec 18589 7715 3095
= 279 178
imp 18616 89
all 18617
imp 18618 89
spec 1306 1 3095
spec 1305 6 18620
mp 283 18621 3095
spec 289 5 3095
mp 18619 18622 18623
mp 18596 3095 18624
= 1 178
imp 18626 89
= 70 158
imp 18628 89
all 18629
imp 18630 89
imp 844 18631
spec 1314 1 3095
spec 1313 5 18633
spec 18632 178 18634
imp 1376 235
imp 283 18636
spec 18637 1 3095
mp 283 18638 3095
spec 486 17 16316
spec 219 178 16314
mp 18508 18641 3095
mp 18627 18642 3095
mp 295 18640 18643
mp 1319 18639 18644
mp 252 18635 18645
mp 18601 3095 18646
intro 18647
= 64 18592
spec 18599 5 3095
= 8590 18597
subst 253 1 178 3095 4363
* 1 291
= 296 18653
spec 66 178 3095
spec 18654 5 18655
subst 18651 178 1 18652 18656
mp 18649 18650 18657
intro 18658
mp 18601 3095 18659
intro 18660
mp 18627 18648 18661
intro 18662
dne 18663
intro 18664
intro 18665
gen 18666
mp 18604 3095 18667
= 8 18592
imp 18669 89
all 18670
imp 18671 89
spec 12621 1 12622
spec 14005 7715 18673
mp 131 18674 3095
spec 611 1 3095
spec 610 6 18676
mp 18619 18677 18623
mp 18672 18675 18678
mp 18608 18668 18679
intro 18680
mp 18611 18625 18681
intro 18682
mp 18614 18615 18683
intro 18684
intro 18685
mp 131 3095 3095
intro 18687
intro 18688
mp 1324 3095 18689
intro 18690
dne 18691
mp 131 18686 18692
intro 18693
mp 1322 3095 3095
intro 18695
intro 18696
mp 1324 3095 18697
intro 18698
dne 18699
mp 1322 18694 18700
intro 18701
mp 1325 3095 3095
intro 18703
intro 18704
mp 1327 3095 18705
intro 18706
dne 18707
mp 1325 18702 18708
intro 18709
mp 1327 3095 12789
intro 18711
dne 18712
mp 283 18710 18713
intro 18714
mp 1328 18715 3095
mp 18591 3095 18716
intro 18717
gen 18718
mp 1330 3095 18719
intro 18720
dne 18721
intro 18722
gen 18723
mp 18521 18575 18724
gen 18725
mp 1333 18504 18726
intro 18727
= 572 445
imp 18729 89
all 18730
imp 18731 89
* 122 64
= 18733 69
spec 18730 64 3095
* 137 8772
= 18736 1
* 335 5
* 421 17
= 18739 8590
refl 18738
law 18741
subst 18740 335 17 3095 18742
= 1 18739
spec 15824 1 15825
spec 15358 5 18745
subst 18744 18738 18733 18746 18742
subst 18737 18738 69 18743 18747
mp 18734 18735 18748
intro 18749
mp 18732 3095 18750
intro 18751
gen 18752
mp 539 3095 18753
intro 18754
dne 18755
intro 18756
gen 18757
gen 18758
gen 18759
mp 1315 18728 18760
intro 18761
+ 940 1
= 18763 69
imp 18764 89
all 18765
imp 18766 89
= 18763 5
imp 18768 89
all 18769
imp 18770 89
imp 18771 283
imp 944 18772
spec 18556 940 18557
spec 18773 59 18774
= 51 940
imp 6922 283
spec 120 51 3095
spec 18777 940 18778
= 1 940
refl 940
law 18781
subst 18780 940 51 7688 18782
mp 18776 18779 18783
mp 944 18775 18784
= 18763 158
imp 18786 89
all 18787
imp 18788 89
imp 283 18789
imp 334 18790
= 14074 421
imp 18792 89
all 18793
imp 18794 89
imp 118 18795
imp 1372 18796
all 18797
spec 14089 5 14090
spec 18798 51 18799
spec 18791 1 18800
mp 358 18801 3095
mp 283 18802 3095
mp 18767 18785 18803
intro 18804
intro 18805
gen 18806
gen 18807
mp 1307 18762 18808
intro 18809
= 0 1178
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
imp 1176 18815
imp 18816 89
* 385 178
= 1 18818
imp 6221 18819
= 11133 17596
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
imp 6503 18825
imp 18826 89
imp 11132 18827
imp 18828 89
imp 18820 18829
imp 18830 89
imp 18831 11146
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
= 0 1255
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 1253 18841
imp 18842 89
imp 18836 18843
imp 18836 89
= 0 1269
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 1268 18850
imp 18851 89
imp 18845 18852
imp 18853 89
imp 18844 18854
imp 18855 89
imp 12856 18856
imp 1189 18857
all 18858
all 18859
imp 18817 89
imp 18860 18861
imp 18862 89
imp 18863 89
imp 18817 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
spec 1294 0 3095
* 51 0
s 18871
= 279 18872
imp 18873 89
all 18874
imp 18875 89
* 1 18872
+ 18877 0
= 0 18878
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
imp 18876 18883
imp 18884 89
* 178 0
s 18886
= 7 18887
imp 18888 89
all 18889
imp 18890 89
* 1 18887
+ 18892 5
= 0 18893
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
imp 18891 18898
imp 18899 89
* 1247 0
s 18901
= 1246 18902
imp 18903 89
all 18904
imp 18905 89
* 1 18902
+ 18907 6
= 0 18908
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 18906 18913
imp 18914 89
imp 1812 18915
= 7 18902
imp 18917 89
all 18918
imp 18919 89
+ 18907 5
= 0 18921
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
imp 18920 18926
imp 18927 89
imp 1813 18928
imp 18929 89
imp 18916 18930
imp 18931 89
imp 18900 18932
imp 1189 18933
all 18934
all 18935
imp 18885 89
imp 18936 18937
imp 18938 89
imp 18939 89
imp 18885 18940
imp 18941 89
spec 18867 0 3095
= 8501 18872
spec 18874 0 3095
= 8501 1
= 1 18872
= 18872 203
mul0 51
law 18949
refl 18872
law 18951
subst 18948 18871 0 18950 18952
subst 18947 18872 51 18953 18952
subst 18946 51 18872 18954 8505
mp 18944 18945 18955
intro 18956
mp 18876 3095 18957
* 0 18872
+ 18959 0
= 0 18960
spec 18880 0 3095
= 1 18960
= 18960 1
= 18960 7583
= 18959 1
* 0 51
spec 49 51 3095
= 18959 48
refl 18959
law 18970
subst 18969 18872 51 18953 18971
subst 18966 18967 0 18968 18972
refl 18960
law 18974
subst 18965 18959 0 18973 18975
subst 18964 6993 0 6998 18976
subst 18963 18960 0 18977 18975
mp 18961 18962 18978
intro 18979
mp 18882 18958 18980
intro 18981
mp 18885 3095 18982
mp 18936 3095 10945
mp 18885 18984 18982
intro 18985
mp 18939 18983 18986
intro 18987
mp 18942 18943 18988
intro 18989
mp 18869 18870 18990
intro 18991
gen 18992
gen 18993
gen 18994
mp 1299 18810 18995
intro 18996
= 17 2819
= 2648 2518
= 17 226
imp 19000 89
imp 9615 19001
imp 19001 9615
imp 19003 89
imp 19002 19004
spec 1149 17 3095
mp 2635 19006 3095
mp 19003 3095 3095
intro 19008
intro 19009
mp 19005 19007 19010
intro 19011
dne 19012
mp 19001 19013 3095
spec 9614 1 19014
mp 9594 19015 3095
subst 253 1 51 19016 4363
+ 2647 51
= 19018 1
+ 51 2818
= 1 2518
= 2518 1
+ 2818 51
+ 2517 51
= 19024 1
+ 5 7495
+ 17 279
= 19027 17020
spec 14769 51 14770
spec 19028 5 19029
+ 5 2200
+ 17 7302
= 19032 25
refl 19031
law 19034
subst 19033 2200 7495 17027 19035
+ 2517 1
+ 17 25
= 19037 19038
spec 14441 5 14442
spec 19039 51 19040
subst 19025 19031 19026 19036 19041
subst 19025 19026 19020 19030 19042
= 1 19024
+ 2818 0
s 19045
+ 2517 0
s 19047
= 19048 203
add0 2818
law 19050
refl 19046
law 19052
subst 19049 19045 2818 19051 19053
addS 2818 0
law 19055
subst 19025 19046 2819 19054 19056
refl 19023
law 19058
subst 19044 19023 2819 19057 19059
subst 19022 19023 19020 19043 19060
refl 2819
law 19062
subst 19021 2819 19020 19061 19063
= 19018 7544
= 2647 1
* 8498 5
* 8498 17
= 19068 1
+ 1171 1171
+ 7366 7366
= 19071 1
+ 5 1171
+ 17 7366
= 19074 25
refl 19073
law 19076
subst 19075 1171 5 15908 19077
+ 1 7366
= 19071 19079
refl 19070
law 19081
subst 19080 1171 5 15908 19082
subst 19072 19073 2818 19078 19083
* 8498 1
+ 55 55
= 19085 19086
spec 7519 51 7520
spec 19087 5 19088
subst 19069 19070 2818 19084 19089
= 2647 8590
refl 899
law 19092
subst 19091 226 8498 8514 19093
subst 19066 19067 2818 19090 19094
refl 900
law 19096
subst 19065 899 2818 19095 19097
subst 19019 19023 19020 19043 19098
subst 19019 19020 2819 19064 19099
subst 18999 51 1 19017 19100
+ 2647 5
= 1 19102
= 2806 137
imp 19104 89
imp 498 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 494 19110
imp 19111 89
imp 2804 19112
imp 19113 89
imp 9613 2649
imp 19114 19115
imp 489 2711
= 500 385
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
imp 498 19122
imp 19123 89
imp 494 19124
imp 19125 89
imp 19117 19126
imp 19127 89
imp 19128 3111
imp 3110 19129
all 19130
= 446 784
imp 19132 89
imp 444 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
imp 334 19138
imp 19139 89
imp 440 19140
imp 19141 89
imp 328 2790
= 336 784
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
imp 313 19148
imp 19149 89
imp 334 19150
imp 19151 89
imp 19143 19152
imp 19153 89
= 314 385
imp 19154 19155
imp 19142 19156
all 19157
all 19158
spec 469 17 3095
spec 19159 226 19160
spec 19131 5 19161
spec 19116 1 19162
mp 2659 19163 3095
mp 9594 19164 3095
refl 1152
law 19166
subst 19103 1152 17 19165 19167
subst 9349 1152 2819 19101 19168
mp 18998 3095 19169
intro 19170
gen 19171
mp 9596 9601 19172
intro 19173
dne 19174
intro 19175
intro 19176
intro 19177
gen 19178
gen 19179
mp 1170 18997 19180
intro 19181
spec 932 1 3095
spec 931 1 19183
mp 918 19184 3095
spec 92 1 3095
mp 92 19185 19186
intro 19187
spec 923 1 3095
mp 919 3095 3095
intro 19190
intro 19191
mp 922 19189 19192
intro 19193
dne 19194
spec 897 1 3095
mp 894 3095 3095
intro 19197
intro 19198
mp 896 19196 19199
intro 19200
dne 19201
mp 892 19202 3095
mp 890 19195 19203
mp 918 19188 19204
intro 19205
mp 1144 3095 19206
mp 893 3095 3095
intro 19208
intro 19209
mp 896 19196 19210
intro 19211
dne 19212
mp 920 3095 3095
intro 19214
intro 19215
mp 922 19189 19216
intro 19217
dne 19218
= 226 51
imp 19220 89
mp 256 3095 3095
intro 19222
intro 19223
mp 258 3095 19224
intro 19225
dne 19226
spec 255 226 19227
mp 524 19228 9548
= 51 226
spec 6924 226 6925
mp 1131 3095 3095
intro 19232
intro 19233
mp 1141 3095 19234
intro 19235
dne 19236
mp 1131 19231 19237
subst 1136 226 51 3095 6470
mp 19230 19238 19239
intro 19240
mp 19221 19229 19241
subst 1136 226 1 19242 6470
mp 1136 3095 19243
intro 19244
mp 890 19195 19245
mp 918 19219 19246
mp 890 19213 19247
intro 19248
mp 1145 19207 19249
intro 19250
intro 19251
gen 19252
mp 1150 19182 19253
intro 19254
= 8 51
imp 19256 89
all 19257
imp 19258 89
imp 1135 89
imp 19259 19260
imp 248 19261
all 19262
s 226
+ 19264 1
* 226 226
= 19265 19266
imp 19267 89
all 19268
imp 19269 89
= 19265 955
imp 19271 89
all 19272
imp 19273 89
imp 214 19260
imp 248 19275
all 19276
imp 19277 1142
imp 19274 19278
imp 1131 19279
spec 1126 226 3095
spec 19280 51 19281
mp 1131 19282 8526
+ 19264 51
= 19284 19266
spec 19268 51 3095
= 19284 1
+ 51 8498
+ 51 19288
= 1 19266
= 19266 1
* 8498 8498
= 19292 1
+ 8498 8498
+ 8498 1
= 19295 7493
spec 7556 51 7557
spec 19296 8498 19297
* 51 8498
+ 19299 19299
= 19300 1
+ 8498 19299
= 19302 19295
= 19299 1
+ 940 940
= 19305 1
+ 51 940
= 19307 279
refl 19307
law 19309
subst 19308 940 51 7688 19310
+ 1 940
= 19305 19312
refl 19305
law 19314
subst 19313 940 51 7688 19315
subst 19306 19307 8498 19311 19316
spec 7693 51 7699
subst 19304 19305 8498 19317 19318
refl 19302
law 19320
subst 19303 19299 8498 19319 19321
+ 1 19299
= 19300 19323
refl 19300
law 19325
subst 19324 19299 8498 19319 19326
subst 19301 19302 19294 19322 19327
spec 19087 8498 19088
subst 19293 19300 19294 19328 19329
subst 19293 19294 19289 19298 19330
* 8498 226
= 19332 19085
refl 19332
law 19334
subst 19333 226 8498 8514 19335
* 1 226
= 19266 19337
refl 19266
law 19339
subst 19338 226 8498 8514 19340
subst 19291 19332 19292 19336 19341
subst 19291 19292 19289 19331 19342
subst 19290 19266 19289 19343 19340
+ 19288 51
= 19345 1
+ 8498 51
+ 51 19347
= 19348 279
spec 19296 51 19297
refl 19348
law 19351
subst 19349 19347 19288 19350 19352
+ 19288 1
+ 51 19295
= 19354 19355
spec 7556 8498 7557
spec 19356 51 19357
subst 19346 19348 19289 19353 19358
= 19284 7544
= 19264 1
s 8498
= 1 19347
= 19347 1
s 8516
= 19365 203
refl 19365
law 19367
subst 19366 8516 8498 8518 19368
addS 8498 0
law 19370
subst 19364 19365 19362 19369 19371
refl 19347
law 19373
subst 19363 19347 19362 19372 19374
= 19264 203
refl 19264
law 19377
subst 19376 226 8498 8514 19378
subst 19361 19362 19347 19375 19379
subst 19361 19347 19288 19350 19380
refl 19284
law 19382
subst 19360 19264 19288 19381 19383
subst 19287 19345 19289 19359 19384
subst 19287 19289 19266 19344 19385
mp 19285 19286 19386
intro 19387
mp 19270 19283 19388
= 227 51
imp 19390 89
all 19391
imp 19392 89
spec 191 51 3095
imp 118 248
imp 231 19395
all 19396
spec 135 226 3095
spec 19397 1 19398
spec 19396 51 19399
mp 248 19400 3095
mp 19259 19401 3095
mp 19393 19394 19402
intro 19403
intro 19404
intro 19405
gen 19406
mp 19263 19389 19407
mp 1142 19255 19408
intro 19409
= 961 137
imp 19411 89
all 19412
imp 19413 89
= 384 955
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 19414 19419
imp 19420 89
imp 19421 118
all 19422
imp 19423 1119
imp 248 19424
all 19425
imp 19426 89
imp 231 19427
imp 19428 89
imp 244 19429
imp 19429 244
imp 19431 89
imp 19430 19432
spec 1117 5 3095
mp 19431 3095 3095
intro 19435
intro 19436
mp 19433 19434 19437
intro 19438
dne 19439
mp 231 3095 3095
imp 1493 89
imp 1319 19442
imp 248 19443
spec 19444 1 3095
mp 248 19445 3095
imp 9056 89
imp 19447 1319
spec 950 5 3095
spec 19448 1 19449
imp 19421 89
all 19451
spec 1002 17 3095
= 384 137
imp 19454 89
all 19455
imp 19456 89
spec 191 122 3095
* 291 291
+ 19459 1
= 19460 137
imp 19461 89
all 19462
imp 19463 89
= 384 19459
imp 19465 89
all 19466
imp 19467 89
* 383 383
= 2365 19469
imp 19470 89
all 19471
imp 19472 89
+ 19469 1
= 19474 5
imp 19475 89
all 19476
imp 19477 89
imp 19478 6834
imp 19473 19479
= 1234 17
imp 19481 89
all 19482
imp 19483 89
imp 118 1238
imp 19484 19485
all 19486
* 178 178
spec 135 291 3095
spec 19487 19488 19489
spec 19480 122 19490
mp 19468 19491 3095
= 19460 952
imp 19493 89
all 19494
imp 19495 89
= 19474 1083
imp 19497 89
all 19498
imp 19499 89
= 1084 5
imp 19501 89
all 19502
imp 19503 89
imp 19504 19478
imp 19500 19505
* 386 386
+ 19507 1
= 19508 17
imp 19509 89
all 19510
imp 19511 89
= 19508 5
imp 19513 89
all 19514
imp 19515 89
imp 118 19516
imp 19512 19517
all 19518
spec 135 19488 3095
spec 19519 7472 19520
spec 19506 122 19521
= 19474 69
imp 19523 89
all 19524
imp 19525 89
imp 1806 19526
imp 9062 19527
= 2365 122
imp 19529 89
all 19530
imp 19531 89
+ 8847 1
= 19533 158
imp 19534 89
all 19535
imp 19536 89
imp 118 19537
imp 19532 19538
all 19539
= 1234 122
imp 19541 89
all 19542
imp 19543 89
* 1233 17
+ 19545 1
= 19546 158
imp 19547 89
all 19548
imp 19549 89
imp 118 19550
imp 19544 19551
all 19552
all 19553
spec 167 178 3095
spec 19554 1 19555
spec 19540 178 19556
spec 19528 1 19557
imp 131 1806
imp 1020 19559
= 2365 17
imp 19561 89
all 19562
imp 19563 89
imp 118 6834
imp 19564 19565
all 19566
spec 135 178 3095
spec 19567 5 19568
spec 19560 1 19569
mp 16088 19570 3095
= 961 385
imp 19572 89
all 19573
imp 19574 89
= 2365 955
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
imp 19575 19580
imp 19581 89
imp 19582 131
spec 19583 1 3095
mp 19421 19584 3095
mp 118 19571 19585
mp 9056 19558 19586
mp 9056 19587 19586
mp 19496 19522 19588
mp 19414 3095 3095
intro 19590
intro 19591
mp 19420 3095 19592
intro 19593
dne 19594
mp 19414 19589 19595
mp 19464 19492 19596
mp 19457 19458 19597
mp 89 3095 19598
intro 19599
gen 19600
mp 19452 19453 19601
intro 19602
dne 19603
intro 19604
mp 948 19450 19605
mp 214 19446 19606
mp 235 19607 3095
intro 19608
intro 19609
intro 19610
gen 19611
mp 19426 19441 19612
intro 19613
mp 19429 19440 19614
intro 19615
intro 19616
intro 19617
gen 19618
gen 19619
mp 1127 19410 19620
intro 19621
mp 248 3095 6917
imp 1099 89
all 19624
spec 1002 5 3095
imp 9056 1006
imp 2629 19627
imp 548 19628
spec 1015 5 3095
spec 19629 17 19630
mp 844 19631 3095
mp 231 19632 3095
= 406 178
imp 19634 89
all 19635
imp 19636 89
imp 196 9056
imp 19637 19638
spec 9065 203 9066
spec 19639 17 19640
spec 13983 1 13984
imp 19421 131
spec 19643 1 3095
mp 1099 19644 3095
mp 118 19642 19645
mp 183 19641 19646
imp 19421 444
spec 1045 17 3095
mp 2629 3095 3095
intro 19650
intro 19651
mp 2634 3095 19652
intro 19653
dne 19654
mp 2629 19649 19655
spec 19648 1 19656
mp 1099 19657 3095
mp 313 19647 19658
mp 692 19633 19659
mp 2635 19660 3095
mp 89 3095 19661
intro 19662
gen 19663
mp 19625 19626 19664
intro 19665
dne 19666
intro 19667
intro 19668
intro 19669
gen 19670
mp 1109 19623 19671
intro 19672
intro 19673
mp 1113 3095 19674
spec 1081 1 3095
mp 248 19676 3095
mp 1006 19677 3095
imp 19582 118
all 19679
imp 19680 19442
imp 248 19681
spec 19682 1 3095
imp 6923 248
imp 283 19684
spec 220 51 3095
spec 19685 1 19686
spec 6727 1 6728
mp 107 19688 16096
imp 328 89
spec 1069 1 3095
spec 1068 17 19691
= 64 17
spec 233 5 3095
= 8772 1
= 1 69
refl 59
law 19697
subst 19696 59 64 16523 19698
subst 19695 59 17 3095 19699
mp 19693 19694 19700
intro 19701
mp 235 19692 19702
= 0 17
imp 283 6725
spec 199 0 3095
spec 19705 17 19706
imp 248 283
imp 494 19708
spec 18556 226 18557
spec 19709 17 19710
spec 112 51 3095
mp 494 19711 19712
mp 2629 19713 3095
mp 334 19707 19714
subst 329 17 0 3095 7470
mp 19704 19715 19716
intro 19717
mp 19690 19703 19718
subst 201 0 1 3095 6744
mp 201 19719 19720
intro 19721
mp 6725 19689 19722
mp 283 19687 19723
= 5 17
imp 9056 429
spec 199 5 3095
spec 19726 17 19727
mp 692 19728 3095
= 70 17
subst 19730 51 1 6928 14553
subst 19696 59 5 19731 19698
subst 428 59 17 3095 19732
mp 19725 19729 19733
intro 19734
subst 236 51 1 3095 6738
mp 236 19735 19736
intro 19737
mp 6923 19724 19738
mp 248 19683 19739
= 1084 137
imp 19741 89
all 19742
imp 19743 89
+ 7195 1
= 19745 385
imp 19746 89
all 19747
imp 19748 89
imp 19749 19583
= 1084 784
imp 19751 89
all 19752
imp 19753 89
= 961 784
imp 19755 89
all 19756
imp 19757 89
= 1234 955
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 19758 19763
imp 19764 89
imp 19765 118
imp 19754 19766
all 19767
spec 1103 122 3095
spec 19768 5 19769
spec 19750 1 19770
all 448
imp 19772 89
= 1084 445
imp 19774 89
all 19775
imp 19776 89
= 19745 411
imp 19778 89
all 19779
imp 19780 89
+ 411 1
= 19782 5
imp 19783 89
all 19784
imp 19785 89
= 19745 5
imp 19787 89
all 19788
imp 19789 89
imp 19786 19790
imp 19781 19791
+ 15140 1
= 19793 17
imp 19794 89
all 19795
imp 19796 89
= 19793 5
imp 19798 89
all 19799
imp 19800 89
imp 118 19801
imp 19797 19802
all 19803
spec 135 952 3095
spec 19804 69 19805
spec 19792 122 19806
= 19745 421
imp 19808 89
all 19809
imp 19810 89
imp 131 19811
imp 16998 19812
= 138 385
imp 19814 89
all 19815
imp 19816 89
= 157 618
imp 19818 89
all 19819
imp 19820 89
imp 118 19821
imp 19817 19822
all 19823
= 8239 122
imp 19825 89
all 19826
imp 19827 89
+ 8595 1
= 19829 158
imp 19830 89
all 19831
imp 19832 89
imp 118 19833
imp 19828 19834
all 19835
all 19836
spec 167 5 3095
spec 19837 17 19838
spec 19824 5 19839
spec 19813 5 19840
imp 127 89
imp 18583 1376
spec 216 17 3095
spec 19843 5 19844
mp 19842 19845 3095
mp 1387 19841 19846
mp 12824 19847 12826
mp 19777 19807 19848
= 69 122
= 445 1
imp 19851 19786
spec 120 69 3095
spec 19852 122 19853
mp 19850 19854 3095
mp 19773 19849 19855
mp 19744 19771 19856
mp 19421 19857 3095
intro 19858
gen 19859
mp 19423 19740 19860
mp 235 19861 19702
mp 89 3095 19862
intro 19863
all 19643
spec 19682 5 3095
mp 231 19866 3095
= 19745 137
imp 19868 89
all 19869
imp 19870 89
= 19793 385
imp 19872 89
all 19873
imp 19874 89
imp 19582 1600
imp 19875 19876
spec 19768 17 19769
spec 19877 1 19878
= 19745 445
imp 19880 89
all 19881
imp 19882 89
= 19793 411
imp 19884 89
all 19885
imp 19886 89
imp 19786 19801
imp 19887 19888
+ 7129 1
= 19890 17
imp 19891 89
all 19892
imp 19893 89
= 19890 5
imp 19895 89
all 19896
imp 19897 89
imp 118 19898
imp 19894 19899
all 19900
spec 135 1083 3095
spec 19901 69 19902
spec 19889 122 19903
= 19793 421
imp 19905 89
all 19906
imp 19907 89
imp 1600 19908
imp 14055 19909
= 8239 385
imp 19911 89
all 19912
imp 19913 89
= 19829 618
imp 19915 89
all 19916
imp 19917 89
imp 118 19918
imp 19914 19919
all 19920
= 12371 122
imp 19922 89
all 19923
imp 19924 89
+ 7217 1
= 19926 158
imp 19927 89
all 19928
imp 19929 89
imp 118 19930
imp 19925 19931
all 19932
all 19933
spec 167 17 3095
spec 19934 17 19935
spec 19921 17 19936
spec 19910 5 19937
mp 16136 19938 16191
mp 127 19939 3095
mp 19883 19904 19940
mp 19773 19941 19855
mp 19871 19879 19942
mp 19421 19943 3095
intro 19944
gen 19945
mp 19865 19867 19946
mp 844 19947 3095
mp 89 3095 19948
intro 19949
mp 210 19864 19950
intro 19951
dne 19952
mp 89 3095 19953
intro 19954
gen 19955
mp 251 3095 19956
intro 19957
dne 19958
intro 19959
mp 362 3095 3095
intro 19961
intro 19962
mp 1072 3095 19963
intro 19964
dne 19965
mp 362 19960 19966
intro 19967
mp 1072 3095 6914
intro 19969
dne 19970
mp 248 19968 19971
intro 19972
mp 1073 3095 3095
intro 19974
intro 19975
mp 1075 3095 19976
intro 19977
dne 19978
mp 1073 19973 19979
intro 19980
mp 252 3095 3095
intro 19982
intro 19983
mp 1075 3095 19984
intro 19985
dne 19986
mp 252 19981 19987
intro 19988
mp 1076 19989 3095
mp 89 3095 19990
intro 19991
gen 19992
mp 1078 19678 19993
intro 19994
dne 19995
intro 19996
dne 19997
intro 19998
mp 1109 3095 3095
intro 20000
intro 20001
mp 1111 3095 20002
intro 20003
dne 20004
mp 1109 19999 20005
intro 20006
mp 1111 3095 6914
intro 20008
dne 20009
mp 248 20007 20010
intro 20011
mp 1112 20012 3095
intro 20013
mp 1114 19675 20014
intro 20015
gen 20016
mp 1118 19622 20017
intro 20018
spec 950 1 3095
spec 949 5 20020
= 406 122
imp 20022 89
all 20023
imp 20024 89
spec 191 17 3095
+ 955 1
= 20027 122
imp 20028 89
all 20029
imp 20030 89
= 384 19488
imp 20032 89
all 20033
imp 20034 89
+ 19488 1
= 20036 5
imp 20037 89
all 20038
imp 20039 89
imp 20040 1806
imp 20035 20041
spec 19567 7638 19568
spec 20042 17 20043
mp 1096 3095 3095
intro 20045
intro 20046
mp 1098 3095 20047
intro 20048
dne 20049
mp 1096 20044 20050
= 20027 1083
imp 20052 89
all 20053
imp 20054 89
= 20036 7195
imp 20056 89
all 20057
imp 20058 89
imp 19790 20040
imp 20059 20060
= 19460 17
imp 20062 89
all 20063
imp 20064 89
= 19460 5
imp 20066 89
all 20067
imp 20068 89
imp 118 20069
imp 20065 20070
all 20071
spec 135 7638 3095
spec 20072 952 20073
spec 20061 17 20074
= 20036 158
imp 20076 89
all 20077
imp 20078 89
imp 196 20079
imp 692 20080
+ 17263 1
= 20082 421
imp 20083 89
all 20084
imp 20085 89
imp 118 20086
imp 12262 20087
all 20088
+ 17105 1
= 20090 158
imp 20091 89
all 20092
imp 20093 89
imp 118 20094
imp 1020 20095
all 20096
all 20097
spec 167 203 3095
spec 20098 5 20099
spec 20089 203 20100
spec 20081 5 20101
mp 362 20102 3095
mp 362 20103 3095
mp 20055 20075 20104
mp 1088 20105 3095
mp 20031 20051 20106
mp 20025 20026 20107
intro 20108
mp 1071 20021 20109
intro 20110
intro 20111
gen 20112
gen 20113
gen 20114
mp 1104 20019 20115
intro 20116
spec 1058 1 3095
mp 248 20118 3095
mp 1006 20119 3095
imp 313 89
imp 248 20121
imp 20122 89
imp 20123 89
imp 235 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
spec 20127 1 3095
spec 1068 5 19691
mp 252 20131 3095
= 0 5
spec 19705 5 19706
spec 19709 5 19710
mp 494 20135 19712
mp 231 20136 3095
mp 358 20134 20137
subst 238 5 0 3095 7127
mp 20133 20138 20139
intro 20140
mp 1066 20132 20141
mp 201 20142 19720
intro 20143
mp 6725 19689 20144
mp 283 19687 20145
mp 236 3095 19736
intro 20147
mp 6923 20146 20148
mp 248 3095 20149
spec 219 5 16314
spec 615 1 3095
spec 614 5 20152
mp 252 20153 3095
mp 1066 20154 20141
mp 214 20151 20155
mp 1047 20156 3095
mp 362 20150 20157
intro 20158
mp 1073 19982 20159
intro 20160
mp 1076 20130 20161
intro 20162
intro 20163
mp 1047 3095 3095
intro 20165
intro 20166
mp 1049 3095 20167
intro 20168
dne 20169
mp 1047 20164 20170
intro 20171
mp 237 3095 3095
intro 20173
intro 20174
mp 1049 3095 20175
intro 20176
dne 20177
mp 237 20172 20178
intro 20179
mp 1050 3095 3095
intro 20181
intro 20182
mp 1052 3095 20183
intro 20184
dne 20185
mp 1050 20180 20186
intro 20187
mp 1052 3095 19984
intro 20189
dne 20190
mp 252 20188 20191
intro 20192
mp 1053 20193 3095
mp 20129 3095 20194
intro 20195
gen 20196
mp 1055 20120 20197
intro 20198
dne 20199
intro 20200
intro 20201
gen 20202
mp 1082 20117 20203
intro 20204
spec 1064 1 3095
subst 252 5 0 3095 3095
mp 1063 20206 20207
mp 201 3095 20208
intro 20209
intro 20210
intro 20211
gen 20212
gen 20213
mp 1070 20205 20214
intro 20215
spec 49 1 3095
= 1 731
refl 48
law 20219
subst 20218 48 5 3095 20220
subst 428 48 0 20217 20221
mp 353 3095 20222
intro 20223
gen 20224
mp 1062 3095 20225
intro 20226
dne 20227
intro 20228
gen 20229
mp 1065 20216 20230
intro 20231
imp 238 89
imp 20233 89
imp 237 20234
imp 20235 89
imp 20236 89
imp 235 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
spec 20240 1 3095
mp 1047 20173 3095
intro 20244
mp 1050 19982 20245
intro 20246
mp 1053 20243 20247
intro 20248
mp 20242 3095 20249
intro 20250
dne 20251
intro 20252
intro 20253
gen 20254
mp 256 6912 20255
intro 20256
mp 259 3095 20257
intro 20258
dne 20259
intro 20260
intro 20261
gen 20262
mp 1059 20232 20263
intro 20264
imp 1099 313
imp 2629 20266
spec 1042 5 3095
spec 20267 1 20268
mp 231 20269 3095
mp 980 20270 3095
intro 20271
gen 20272
intro 20273
gen 20274
mp 1046 20265 20275
intro 20276
imp 1323 313
spec 381 5 3095
spec 20278 1 20279
= 1084 17
imp 20281 89
all 20282
imp 20283 89
= 179 1083
imp 20285 89
all 20286
imp 20287 89
= 406 7195
imp 20289 89
all 20290
imp 20291 89
imp 19790 9056
imp 20292 20293
spec 9065 952 9066
spec 20294 5 20295
spec 1038 5 3095
mp 231 20297 3095
mp 20288 20296 20298
= 1084 952
imp 20300 89
all 20301
imp 20302 89
= 19745 1083
imp 20304 89
all 20305
imp 20306 89
imp 19504 19790
imp 20307 20308
spec 19804 7472 19805
spec 20309 5 20310
= 19745 69
imp 20312 89
all 20313
imp 20314 89
imp 131 20315
imp 127 20316
spec 19837 1 19838
spec 165 5 20318
spec 20317 1 20319
mp 118 20320 3095
mp 118 20321 3095
mp 20303 20311 20322
mp 973 3095 3095
intro 20324
intro 20325
mp 979 3095 20326
intro 20327
dne 20328
mp 973 20323 20329
mp 20284 20299 20330
mp 10922 10923 20331
intro 20332
mp 210 20280 20333
intro 20334
intro 20335
gen 20336
gen 20337
mp 1043 20277 20338
intro 20339
+ 1172 1
= 20341 952
imp 20342 89
all 20343
imp 20344 89
= 7 1172
imp 20346 89
all 20347
imp 20348 89
= 179 8945
imp 20350 89
all 20351
imp 20352 89
+ 8945 1
= 20354 5
imp 20355 89
all 20356
imp 20357 89
imp 20358 196
imp 20353 20359
s 55
spec 16091 20361 16092
spec 20360 7472 20362
= 203 20361
imp 7580 196
spec 120 203 3095
spec 20365 20361 20366
= 1 1172
= 1172 1
= 1172 203
refl 20361
law 20371
subst 20370 55 1 7512 20372
subst 20369 203 7544 7598 20373
subst 20369 7544 279 7549 20374
subst 20368 20361 279 20375 20372
subst 7580 279 20361 20376 7599
mp 20364 20367 20377
mp 20349 20363 20378
= 20354 1083
imp 20380 89
all 20381
imp 20382 89
imp 19504 20358
imp 20383 20384
+ 9352 1
= 20386 17
imp 20387 89
all 20388
imp 20389 89
= 20386 5
imp 20391 89
all 20392
imp 20393 89
imp 118 20394
imp 20390 20395
all 20396
spec 135 20361 3095
spec 20397 7472 20398
spec 20385 7472 20399
= 20354 69
imp 20401 89
all 20402
imp 20403 89
imp 118 20404
imp 358 20405
imp 231 20406
= 20354 158
imp 20408 89
all 20409
imp 20410 89
imp 118 20411
imp 358 20412
imp 2629 20413
all 20414
all 20415
spec 1032 51 3095
spec 20416 1 20417
spec 20415 1 20418
spec 20407 1 20419
mp 248 20420 3095
spec 19709 1 19710
mp 494 20422 19712
mp 248 20423 3095
mp 283 20421 20424
mp 102 20425 16048
mp 20345 20400 20426
= 7472 7472
= 952 1
imp 20429 19504
spec 120 7472 3095
spec 20430 7472 20431
refl 7472
law 20433
mp 20428 20432 20434
mp 965 20427 20435
mp 20345 20379 20436
intro 20437
gen 20438
mp 1039 20340 20439
intro 20440
= 1022 17105
imp 20442 89
all 20443
imp 20444 89
s 8531
+ 20446 1
= 20447 12468
imp 20448 89
all 20449
imp 20450 89
+ 12468 1
= 20452 5
imp 20453 89
all 20454
imp 20455 89
= 20447 5
imp 20457 89
all 20458
imp 20459 89
imp 20456 20460
imp 20451 20461
s 8541
+ 20463 1
= 20464 17
imp 20465 89
all 20466
imp 20467 89
= 20464 5
imp 20469 89
all 20470
imp 20471 89
imp 118 20472
imp 20468 20473
all 20474
spec 135 16428 3095
spec 20475 17114 20476
spec 20462 70 20477
+ 156 51
+ 20479 1
= 20480 17105
imp 20481 89
all 20482
imp 20483 89
= 1022 20479
imp 20485 89
all 20486
imp 20487 89
+ 8531 51
= 20447 20489
imp 20490 89
all 20491
imp 20492 89
+ 20489 1
= 20494 5
imp 20495 89
all 20496
imp 20497 89
imp 20498 20460
imp 20493 20499
+ 158 51
spec 20475 20501 20476
spec 20500 17114 20502
= 16428 20501
= 1021 1
imp 20505 20460
spec 120 16428 3095
spec 20506 20501 20507
= 1 20479
= 20479 1
spec 17297 51 17298
= 20479 7544
refl 20501
law 20513
subst 20512 158 8592 15849 20514
subst 20510 16636 16447 20511 20515
subst 20509 20501 16447 20516 20514
+ 8701 51
= 1 20518
= 20518 1
+ 8701 0
s 20521
= 20522 203
add0 8592
law 20524
refl 16642
law 20526
subst 20523 16641 8592 20525 20527
addS 8592 0
law 20529
subst 20520 16642 10850 20528 20530
refl 16636
law 20532
subst 20519 16636 10850 20531 20533
= 1021 203
refl 16428
law 20536
subst 20535 158 8592 15849 20537
subst 20505 10850 16636 20534 20538
subst 20505 16636 16447 20511 20539
subst 20505 16447 20501 20517 20540
mp 20504 20508 20541
mp 20488 20503 20542
+ 156 17
+ 20544 1
= 20545 17105
imp 20546 89
all 20547
imp 20548 89
= 20480 20544
imp 20550 89
all 20551
imp 20552 89
+ 8531 122
= 20494 20554
imp 20555 89
all 20556
imp 20557 89
+ 20554 1
= 20559 5
imp 20560 89
all 20561
imp 20562 89
imp 20563 20498
imp 20558 20564
+ 8541 51
+ 20566 1
= 20567 17
imp 20568 89
all 20569
imp 20570 89
= 20567 5
imp 20572 89
all 20573
imp 20574 89
imp 118 20575
imp 20571 20576
all 20577
+ 158 5
spec 135 20501 3095
spec 20578 20579 20580
spec 20565 17114 20581
= 157 156
imp 20583 89
all 20584
imp 20585 89
+ 8531 1
= 20587 8531
imp 20588 89
all 20589
imp 20590 89
+ 8531 5
= 20494 20592
imp 20593 89
all 20594
imp 20595 89
imp 283 20596
imp 20591 20597
+ 8541 1
= 20599 8541
imp 20600 89
all 20601
imp 20602 89
+ 8541 17
+ 20604 1
+ 8541 5
= 20605 20606
imp 20607 89
all 20608
imp 20609 89
imp 118 20610
imp 20603 20611
all 20612
* 1205 385
+ 20614 1
= 20615 122
imp 20616 89
all 20617
imp 20618 89
+ 20614 17
+ 20620 1
= 20621 145
imp 20622 89
all 20623
imp 20624 89
imp 118 20625
imp 20619 20626
all 20627
all 20628
spec 154 158 3095
spec 20629 158 20630
spec 20613 51 20631
spec 20598 5 20632
spec 102 158 3095
mp 20586 20633 20634
mp 358 20635 3095
mp 20553 20582 20636
= 20579 17114
= 20544 1
imp 20639 20563
spec 120 20579 3095
spec 20640 17114 20641
= 1 17105
subst 20643 17114 17429 17578 17576
+ 8592 5
spec 17297 5 17298
= 20544 42
refl 20579
law 20648
subst 20647 158 8592 15849 20649
subst 20639 20645 17429 20646 20650
subst 20639 17429 17114 20644 20651
mp 20638 20642 20652
mp 20549 20637 20653
mp 20484 20543 20654
mp 20445 20478 20655
= 2365 137
imp 20657 89
all 20658
imp 20659 89
= 20452 421
imp 20661 89
all 20662
imp 20663 89
imp 131 20664
imp 20660 20665
= 1234 385
imp 20667 89
all 20668
imp 20669 89
= 19546 618
imp 20671 89
all 20672
imp 20673 89
imp 118 20674
imp 20670 20675
all 20676
= 4824 122
imp 20678 89
all 20679
imp 20680 89
* 3491 17
+ 20682 1
= 20683 158
imp 20684 89
all 20685
imp 20686 89
imp 118 20687
imp 20681 20688
all 20689
all 20690
spec 167 291 3095
spec 20691 17 20692
spec 20677 5 20693
spec 20666 1 20694
mp 1020 20695 3095
mp 118 20696 3095
mp 20094 20656 20697
intro 20698
intro 20699
intro 20700
gen 20701
gen 20702
gen 20703
gen 20704
mp 1033 20441 20705
intro 20706
imp 9324 89
imp 429 1006
imp 20708 20709
imp 548 20710
spec 1010 5 3095
spec 20711 1 20712
mp 263 20713 3095
= 51 5
spec 6924 5 6925
mp 231 20716 3095
subst 238 5 51 3095 7127
mp 20715 20717 20718
intro 20719
mp 1005 20714 20720
spec 19726 1 19727
mp 196 20722 3095
mp 197 20721 20723
intro 20724
intro 20725
intro 20726
gen 20727
gen 20728
mp 1016 20707 20729
intro 20730
spec 255 5 19227
mp 263 20732 3095
mp 1005 20733 3095
mp 114 3095 20734
intro 20735
intro 20736
intro 20737
intro 20738
gen 20739
gen 20740
mp 1011 20731 20741
intro 20742
= 961 178
imp 20744 89
all 20745
imp 20746 89
= 10174 955
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
imp 20747 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
imp 1002 20757
all 20758
= 961 0
imp 20760 89
all 20761
imp 20762 89
= 279 955
imp 20764 89
all 20765
imp 20766 89
imp 20767 89
imp 20763 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
ind 1002
spec 20771 0 3095
mp 947 20775 3095
intro 20776
mp 20773 20774 20777
= 961 383
imp 20779 89
all 20780
imp 20781 89
= 11344 955
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
imp 20782 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 1099 20792
spec 998 5 3095
spec 20793 1 20794
mp 980 20795 3095
mp 996 3095 20796
intro 20797
gen 20798
mp 1001 3095 20799
intro 20800
dne 20801
intro 20802
gen 20803
mp 20759 20778 20804
mp 1003 20743 20805
intro 20806
= 20027 178
imp 20808 89
all 20809
imp 20810 89
* 1245 1245
= 10174 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
imp 20811 20817
imp 20818 89
spec 994 203 3095
* 1247 1247
= 7 20821
imp 20822 89
all 20823
imp 20824 89
imp 20825 89
imp 20040 20826
imp 20827 89
= 8 19488
imp 20829 89
all 20830
imp 20831 89
imp 20832 7639
imp 20040 20833
spec 224 7638 3095
spec 20834 6 20835
= 986 5
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
imp 20841 18508
spec 950 6 3095
spec 20842 7638 20843
mp 20752 20844 3095
mp 20811 20836 20845
mp 977 3095 3095
intro 20847
intro 20848
mp 979 3095 20849
intro 20850
dne 20851
mp 977 20846 20852
spec 968 203 3095
subst 20828 7638 6 20853 20854
mp 20819 20820 20855
intro 20856
mp 996 3095 20857
intro 20858
spec 994 1 3095
imp 131 19504
imp 1088 20861
= 19745 17
imp 20863 89
all 20864
imp 20865 89
imp 118 19790
imp 20866 20867
all 20868
spec 135 7472 3095
spec 20869 5 20870
spec 20862 6 20871
mp 973 20872 20329
spec 112 5 3095
mp 13442 20873 20874
mp 20747 3095 20875
mp 20751 20876 3095
intro 20877
mp 20754 20860 20878
intro 20879
mp 996 3095 20880
intro 20881
mp 20752 20859 20882
intro 20883
dne 20884
intro 20885
gen 20886
gen 20887
mp 999 20807 20888
intro 20889
spec 102 7472 3095
mp 965 3095 20891
spec 959 1 3095
mp 959 20892 20893
intro 20894
gen 20895
mp 969 20890 20896
intro 20897
s 7472
+ 20899 516
= 20900 7638
spec 957 516 3095
+ 953 2818
= 20903 1
= 1 955
subst 20905 7638 7484 7721 7718
+ 18336 516
+ 51 952
+ 20908 2818
= 20909 1
+ 7472 516
+ 51 20911
+ 952 2818
+ 51 20913
= 20914 279
= 20913 1
+ 7472 1
+ 1 20917
+ 952 5
+ 5 20919
= 20920 8
spec 18344 1 18345
refl 20918
law 20923
subst 20921 20917 7482 20922 20924
spec 18003 1 18004
subst 20916 20918 7483 20925 20926
refl 20912
law 20928
subst 20915 20911 7483 20927 20929
+ 20908 1
= 20931 17845
spec 7556 7472 7557
spec 20932 516 20933
subst 20910 20912 7484 20930 20934
+ 1 2818
= 20903 20936
= 953 1
= 1 18341
= 18341 1
+ 7472 0
s 20941
+ 952 0
s 20943
= 20944 203
add0 7472
law 20946
refl 20942
law 20948
subst 20945 20941 7472 20947 20949
addS 7472 0
law 20951
subst 20940 20942 20899 20950 20952
refl 18339
law 20954
subst 20939 18339 20899 20953 20955
subst 20938 18339 18336 18346 20956
refl 20900
law 20958
subst 20937 20899 18336 20957 20959
subst 20904 20907 7484 20935 20960
subst 20904 7484 7638 20906 20961
mp 20901 20902 20962
intro 20963
gen 20964
mp 960 20898 20965
intro 20966
imp 214 89
spec 381 1 3095
spec 380 5 20969
mp 20968 20970 3095
mp 196 3095 20971
intro 20972
dne 20973
intro 20974
gen 20975
gen 20976
mp 951 20967 20977
intro 20978
+ 934 0
= 20980 0
spec 937 0 3095
= 20980 1
= 20980 7583
mul0 0
law 20985
refl 20980
law 20987
subst 20984 934 0 20986 20988
subst 20983 6993 0 6998 20989
mp 20981 20982 20990
intro 20991
mp 939 3095 20992
= 8501 940
spec 942 0 3095
subst 18946 51 940 18783 8505
mp 20994 20995 20996
intro 20997
mp 944 20993 20998
intro 20999
mp 947 20979 21000
intro 21001
spec 926 1 3095
mp 918 21003 3095
subst 252 5 226 3095 3095
mp 524 21004 21005
intro 21006
intro 21007
intro 21008
gen 21009
gen 21010
mp 933 21002 21011
intro 21012
mp 918 19219 3095
mp 524 9461 3095
mp 520 21014 21015
intro 21016
intro 21017
gen 21018
mp 927 21013 21019
intro 21020
imp 1163 89
all 21022
spec 484 1 3095
spec 483 226 21024
= 17 914
imp 21026 89
all 21027
imp 21028 89
= 122 914
imp 21030 89
all 21031
imp 21032 89
= 17 900
spec 21031 5 3095
= 1 19018
= 19018 2648
subst 253 1 51 9629 4363
subst 21037 51 1 21038 19097
subst 19019 1152 17 19165 21039
subst 21036 900 17 21040 19097
mp 21034 21035 21041
intro 21042
mp 21033 3095 21043
intro 21044
gen 21045
mp 9596 9601 21046
intro 21047
dne 21048
mp 21029 3095 21049
intro 21050
gen 21051
mp 21023 21025 21052
intro 21053
dne 21054
intro 21055
mp 919 3095 21056
subst 238 5 914 3095 7127
spec 912 1 3095
subst 890 914 5 21058 21059
mp 2234 3095 21060
intro 21061
gen 21062
mp 917 3095 21063
intro 21064
dne 21065
intro 21066
mp 920 21057 21067
intro 21068
gen 21069
mp 924 21021 21070
intro 21071
spec 906 1 3095
imp 911 905
imp 905 911
imp 21075 89
imp 21074 21076
spec 529 914 3095
mp 21074 3095 3095
intro 21079
intro 21080
mp 21077 21078 21081
intro 21082
dne 21083
mp 911 21084 3095
mp 905 21073 21085
intro 21086
gen 21087
mp 913 21072 21088
intro 21089
= 499 19018
imp 21091 89
spec 903 5 3095
spec 21092 1 21093
mp 901 21094 3095
mp 89 3095 21095
intro 21096
gen 21097
mp 903 3095 21098
intro 21099
dne 21100
intro 21101
gen 21102
mp 907 21090 21103
intro 21104
s 19018
+ 21106 1
= 21107 19018
imp 21108 89
all 21109
imp 21110 89
spec 191 900 3095
+ 19018 1
= 21113 19018
imp 21114 89
all 21115
imp 21116 89
+ 2805 51
s 21118
+ 21119 1
= 21120 21118
imp 21121 89
all 21122
imp 21123 89
+ 21118 1
= 21125 5
imp 21126 89
all 21127
imp 21128 89
= 21120 5
imp 21130 89
all 21131
imp 21132 89
imp 21129 21133
imp 21124 21134
+ 2900 51
s 21136
+ 21137 1
= 21138 17
imp 21139 89
all 21140
imp 21141 89
= 21138 5
imp 21143 89
all 21144
imp 21145 89
imp 118 21146
imp 21142 21147
all 21148
s 900
spec 135 21150 3095
spec 21149 900 21151
spec 21135 900 21152
* 226 178
+ 21154 1
= 21155 19018
imp 21156 89
all 21157
imp 21158 89
= 21107 21154
imp 21160 89
all 21161
imp 21162 89
* 226 291
= 21120 21164
imp 21165 89
all 21166
imp 21167 89
+ 21164 1
= 21169 5
imp 21170 89
all 21171
imp 21172 89
imp 21173 21133
imp 21168 21174
* 226 6
spec 21149 21176 21151
spec 21175 900 21177
= 21150 21176
= 21106 1
imp 21180 21133
spec 120 21150 3095
spec 21181 21176 21182
+ 51 19020
= 1 21154
= 21154 1
* 8498 7495
* 8498 2728
= 21188 1
+ 7495 7495
+ 2728 2728
= 21191 1
+ 51 19026
+ 17 2728
+ 51 21194
= 21195 279
refl 21193
law 21197
subst 21196 19026 19020 19030 21198
spec 17021 7495 17022
subst 21192 21193 21184 21199 21200
+ 7648 7648
* 51 2728
+ 21203 21203
= 21204 1
+ 7495 7648
+ 2728 21203
= 21207 17019
= 21203 1
+ 940 7366
= 21210 1
+ 51 7366
= 21212 279
refl 7681
law 21214
subst 21213 1171 5 15908 21215
= 21210 19079
refl 7678
law 21218
subst 21217 940 51 7688 21219
subst 21211 7681 7495 21216 21220
spec 7693 5 7699
subst 21209 7678 7495 21221 21222
refl 21206
law 21224
subst 21208 7648 7495 21223 21225
+ 1 21203
= 21204 21227
refl 21202
law 21229
subst 21228 7648 7495 21223 21230
subst 21205 21206 21190 21226 21231
spec 19087 7495 19088
subst 21189 21202 21190 21232 21233
subst 21189 21190 21184 21201 21234
* 8498 6
* 8498 178
= 21237 19085
refl 21236
law 21239
subst 21238 6 7495 17042 21240
* 1 178
= 21154 21242
refl 21176
law 21244
subst 21243 226 8498 8514 21245
subst 21186 21236 21187 21241 21246
subst 21186 21187 21184 21235 21247
subst 21185 21176 21184 21248 21245
+ 19020 51
+ 51 2517
+ 21251 51
= 21252 1
+ 51 19023
+ 51 19024
= 21255 279
refl 21254
law 21257
subst 21256 19023 19020 19043 21258
+ 21251 1
+ 51 19037
= 21260 21261
spec 7556 2818 7557
spec 21262 51 21263
subst 21253 21254 21184 21259 21264
s 19020
= 1 21252
+ 19020 0
s 21268
+ 21251 0
s 21270
= 21271 203
add0 19020
law 21273
refl 21269
law 21275
subst 21272 21268 19020 21274 21276
addS 19020 0
law 21278
subst 21253 21269 21266 21277 21279
refl 21250
law 21281
subst 21267 21250 21266 21280 21282
= 21106 203
refl 21150
law 21285
subst 21284 900 19020 19099 21286
subst 21180 21266 21250 21283 21287
subst 21180 21250 21184 21265 21288
subst 21180 21184 21176 21249 21289
mp 21179 21183 21290
mp 21163 21178 21291
= 1152 19018
imp 21293 89
all 21294
imp 21295 89
= 21155 899
imp 21297 89
all 21298
imp 21299 89
= 21169 2647
imp 21301 89
all 21302
imp 21303 89
= 2648 5
imp 21305 89
all 21306
imp 21307 89
imp 21308 21173
imp 21304 21309
* 226 383
+ 21311 1
= 21312 17
imp 21313 89
all 21314
imp 21315 89
= 21312 5
imp 21317 89
all 21318
imp 21319 89
imp 118 21320
imp 21316 21321
all 21322
spec 135 21176 3095
spec 21323 499 21324
spec 21310 900 21325
= 21169 899
imp 21327 89
all 21328
imp 21329 89
imp 9056 21330
imp 1131 21331
= 2648 899
imp 21333 89
all 21334
imp 21335 89
imp 118 21336
imp 1131 21337
all 21338
= 2648 158
imp 21340 89
all 21341
imp 21342 89
imp 118 21343
imp 2629 21344
all 21345
all 21346
spec 167 226 3095
spec 21347 226 21348
spec 21339 6 21349
spec 21332 1 21350
spec 102 226 3095
mp 1131 21351 21352
mp 196 21353 20971
mp 21300 21326 21354
= 899 1
imp 21356 21308
spec 120 499 3095
spec 21357 900 21358
mp 901 21359 3095
mp 21296 21355 21360
mp 21159 21292 21361
mp 21111 21153 21362
spec 102 900 3095
mp 21117 21363 21364
mp 21111 21112 21365
mp 89 3095 21366
intro 21367
s 2647
+ 21369 1
= 21370 2647
imp 21371 89
all 21372
imp 21373 89
spec 191 899 3095
= 2648 2647
imp 21376 89
all 21377
imp 21378 89
s 2805
+ 21380 1
= 21381 2805
imp 21382 89
all 21383
imp 21384 89
= 2806 5
imp 21386 89
all 21387
imp 21388 89
= 21381 5
imp 21390 89
all 21391
imp 21392 89
imp 21389 21393
imp 21385 21394
s 2900
+ 21396 1
= 21397 17
imp 21398 89
all 21399
imp 21400 89
= 21397 5
imp 21402 89
all 21403
imp 21404 89
imp 118 21405
imp 21401 21406
all 21407
s 899
spec 135 21409 3095
spec 21408 899 21410
spec 21395 899 21411
= 1152 2647
imp 21413 89
all 21414
imp 21415 89
= 21370 899
imp 21417 89
all 21418
imp 21419 89
= 21381 2647
imp 21421 89
all 21422
imp 21423 89
imp 21308 21393
imp 21424 21425
spec 21408 499 21410
spec 21426 899 21427
= 21409 499
= 21369 1
imp 21430 21393
spec 120 21409 3095
spec 21431 499 21432
= 1 899
refl 499
law 21435
subst 21434 499 900 3095 21436
subst 21036 900 19020 19099 19097
= 21369 203
refl 21409
law 21440
subst 21439 899 2818 19095 21441
subst 21430 2819 19023 19060 21442
subst 21430 19023 19020 19043 21443
subst 21430 19020 900 21438 21444
subst 21430 900 499 21437 21445
mp 21429 21433 21446
mp 21420 21428 21447
spec 21339 1 21349
spec 21338 5 21449
mp 1131 21450 21352
mp 214 21451 3095
mp 21416 21448 21452
mp 21374 21412 21453
spec 102 899 3095
mp 21379 21454 21455
mp 21374 21375 21456
mp 89 3095 21457
intro 21458
mp 20968 21368 21459
intro 21460
dne 21461
intro 21462
gen 21463
gen 21464
mp 904 21105 21465
intro 21466
imp 9594 512
spec 514 5 3095
spec 21468 1 21469
mp 511 21470 3095
imp 201 9497
imp 9497 201
imp 21473 89
imp 21472 21474
= 499 122
imp 21476 89
all 21477
imp 21478 89
imp 201 21479
imp 21479 201
imp 21481 89
imp 21480 21482
imp 21483 89
imp 9594 21484
= 70 137
imp 21486 89
all 21487
imp 21488 89
imp 201 21489
imp 21489 201
imp 21491 89
imp 21490 21492
imp 21493 89
imp 874 21494
all 21495
spec 852 5 3095
spec 21496 226 21497
spec 21485 1 21498
mp 511 21499 3095
mp 21472 3095 3095
intro 21501
intro 21502
mp 21475 21500 21503
intro 21504
dne 21505
mp 201 21506 3095
mp 9497 9522 21507
mp 2019 3095 21508
intro 21509
mp 202 21471 21510
intro 21511
gen 21512
intro 21513
mp 893 3095 21514
= 0 51
= 279 51
imp 21517 89
all 21518
imp 21519 89
spec 19705 51 19706
spec 289 0 3095
mp 21520 21521 21522
spec 9687 1 3095
mp 511 21524 3095
imp 9594 201
all 21526
imp 2019 21527
imp 21527 2019
imp 21529 89
imp 21528 21530
spec 888 5 3095
mp 21528 3095 3095
intro 21533
intro 21534
mp 21531 21532 21535
intro 21536
dne 21537
mp 2019 21538 3095
spec 21526 1 21539
mp 511 21540 3095
subst 253 1 0 21541 4363
subst 6724 1 51 21525 21542
mp 21516 21523 21543
mp 89 3095 21544
intro 21545
gen 21546
mp 9684 9686 21547
intro 21548
dne 21549
intro 21550
intro 21551
mp 894 21515 21552
intro 21553
gen 21554
mp 898 21467 21555
intro 21556
+ 122 69
+ 0 70
= 21558 21559
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 374 201
all 21567
imp 283 21568
imp 21566 21569
spec 880 1 3095
spec 879 0 21571
spec 21570 226 21572
mp 7951 21573 9549
= 8498 226
spec 492 51 3095
mp 21575 21576 8515
intro 21577
mp 494 21574 21578
intro 21579
mp 884 3095 21580
spec 21526 1 3095
mp 511 21582 3095
subst 7807 1 0 21583 9731
mp 9469 3095 21584
intro 21585
gen 21586
mp 9684 9686 21587
intro 21588
dne 21589
mp 7951 9462 21590
mp 524 9461 21591
intro 21592
mp 885 21581 21593
intro 21594
gen 21595
mp 889 21557 21596
intro 21597
imp 444 114
imp 12811 21599
imp 707 21600
all 21601
spec 697 5 3095
spec 21602 1 21603
spec 695 17 21604
+ 385 158
= 21606 594
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
+ 784 572
= 571 21614
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
+ 784 421
= 21622 573
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
imp 21629 580
imp 21621 21630
+ 122 787
= 8121 21632
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
+ 17 787
= 7103 21640
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
all 21645
imp 21646 89
= 8121 21640
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
all 21652
imp 21653 89
imp 21647 21654
imp 21639 21655
all 21656
all 21657
spec 719 5 3095
spec 21658 1 21659
spec 717 122 21660
spec 21631 17 21661
imp 328 2711
= 336 385
imp 21664 89
all 21665
imp 21666 89
imp 21667 89
imp 313 21668
imp 21669 89
imp 334 21670
imp 21671 89
imp 21663 21672
imp 21673 89
= 581 21614
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
imp 21674 21681
imp 353 2790
= 363 784
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
imp 362 21688
imp 21689 89
imp 358 21690
imp 21691 89
imp 21683 21692
imp 21693 89
+ 1205 335
= 559 21695
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 21694 21702
all 21703
spec 604 122 3095
spec 21704 5 21705
spec 21682 1 21706
mp 874 21707 3095
mp 9724 21662 21708
mp 21613 21709 3095
mp 601 21605 21710
mp 871 3095 3095
intro 21712
intro 21713
mp 873 3095 21714
intro 21715
dne 21716
imp 1806 283
imp 14063 21718
spec 18556 178 18557
spec 21719 5 21720
= 2 122
imp 21722 89
all 21723
imp 21724 89
imp 107 289
spec 185 0 3095
spec 21726 17 21727
spec 107 17 3095
mp 21725 21728 21729
mp 14059 21721 21730
mp 16088 21731 3095
mp 358 21717 21732
mp 869 21733 19963
intro 21734
dne 21735
mp 362 21711 21736
mp 16088 21737 3095
intro 21738
gen 21739
intro 21740
intro 21741
gen 21742
gen 21743
gen 21744
mp 881 21598 21745
intro 21746
+ 137 158
= 21748 560
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
= 581 2637
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 21762 548
spec 569 5 3095
spec 21763 17 21764
= 2636 573
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
= 2224 631
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
imp 707 21779
all 21780
spec 592 5 3095
spec 21781 1 21782
spec 590 17 21783
+ 385 572
= 581 21785
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 347 21792
spec 9661 5 9662
spec 21793 1 21794
mp 374 21795 3095
mp 601 21784 21796
subst 21772 1 0 3095 21797
mp 21755 21765 21798
intro 21799
mp 845 3095 21800
imp 328 201
= 336 0
imp 21803 89
all 21804
imp 21805 89
imp 21806 89
imp 313 21807
imp 21808 89
imp 334 21809
imp 21810 89
imp 21802 21811
imp 21812 89
imp 21813 89
all 21814
imp 837 89
all 21816
imp 21817 89
spec 378 0 3095
spec 21818 5 21819
imp 2898 201
+ 572 5
= 21822 0
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
imp 444 21827
imp 21828 89
imp 1372 21829
imp 21830 89
imp 21821 21831
imp 21832 89
imp 21833 201
spec 839 17 3095
spec 21834 1 21835
mp 21813 21836 3095
imp 2644 114
imp 114 2644
imp 21839 89
imp 21838 21840
= 17 137
imp 2898 21842
+ 572 122
= 21844 385
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
imp 12262 21849
imp 21850 89
imp 1372 21851
imp 21852 89
imp 21843 21853
imp 21854 89
imp 2726 428
imp 428 2726
imp 21857 89
imp 21856 21858
imp 21859 89
imp 21833 21860
imp 21855 21861
imp 748 13123
= 759 784
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
imp 758 21868
imp 21869 89
imp 754 21870
imp 21871 89
imp 21863 21872
imp 21873 89
imp 748 201
= 772 0
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
imp 420 21880
imp 21881 89
imp 754 21882
imp 21883 89
imp 21875 21884
imp 21885 89
+ 1205 785
+ 0 787
= 21887 21888
imp 21889 89
all 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
imp 21895 114
imp 114 21895
imp 21897 89
imp 21896 21898
imp 21899 89
imp 21886 21900
imp 21874 21901
all 21902
= 5 784
imp 1778 21904
+ 787 17
= 21906 1205
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 1647 21911
imp 21912 89
imp 1785 21913
imp 21914 89
imp 21905 21915
imp 21916 89
imp 1778 238
= 1790 122
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
imp 1789 21923
imp 21924 89
imp 1785 21925
imp 21926 89
imp 21918 21927
imp 21928 89
+ 1210 2276
+ 137 2278
= 21930 21931
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 21938 114
imp 114 21938
imp 21940 89
imp 21939 21941
imp 21942 89
imp 21929 21943
imp 21917 21944
all 21945
all 21946
imp 6221 749
+ 2278 17
= 21949 137
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
imp 2092 21954
imp 21955 89
imp 11132 21956
imp 21957 89
imp 21948 21958
imp 21959 89
imp 6221 238
= 11133 122
imp 21962 89
all 21963
imp 21964 89
imp 21965 89
imp 6503 21966
imp 21967 89
imp 11132 21968
imp 21969 89
imp 21961 21970
imp 21971 89
+ 385 2287
= 21973 6770
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
imp 21980 114
imp 114 21980
imp 21982 89
imp 21981 21983
imp 21984 89
imp 21972 21985
imp 21960 21986
all 21987
all 21988
all 21989
spec 806 17 3095
spec 21990 122 21991
spec 21947 0 21992
spec 21903 5 21993
spec 21862 1 21994
mp 820 21995 3095
mp 21813 21996 3095
mp 21838 3095 3095
intro 21998
intro 21999
mp 21841 21997 22000
intro 22001
dne 22002
= 335 137
imp 22004 89
all 22005
imp 22006 89
= 572 5
imp 22008 89
all 22009
imp 22010 89
= 2224 2719
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
all 22016
imp 22017 89
imp 22011 22018
spec 650 17 3095
spec 22019 122 22020
mp 22007 22021 3095
mp 2644 22003 22022
subst 428 1 0 21837 22023
mp 353 3095 22024
intro 22025
gen 22026
mp 21815 21820 22027
intro 22028
dne 22029
intro 22030
mp 846 21801 22031
intro 22032
intro 22033
gen 22034
gen 22035
gen 22036
mp 853 21747 22037
intro 22038
= 0 0
imp 353 22040
+ 70 0
= 22042 0
imp 22043 89
all 22044
imp 22045 89
imp 22046 89
imp 358 22047
imp 22048 89
imp 358 22049
imp 22050 89
imp 22041 22051
imp 22052 89
= 809 0
imp 22054 89
all 22055
imp 22056 89
imp 22057 89
imp 692 22058
imp 22059 89
imp 334 22060
imp 22061 89
imp 440 22062
imp 22063 89
imp 21813 114
imp 22064 22065
imp 2898 353
+ 572 17
= 22068 0
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
imp 12811 22073
imp 22074 89
imp 1372 22075
imp 22076 89
imp 22067 22077
imp 22078 89
imp 21833 114
imp 22079 22080
all 22081
all 22066
all 22083
spec 825 0 3095
spec 22084 5 22085
spec 22082 1 22086
spec 22066 0 22087
mp 837 22088 3095
intro 6744
mp 22041 3095 22090
mp 358 3095 3095
* 5 0
+ 22093 0
= 22094 0
spec 22044 0 3095
+ 7460 0
= 22097 1
= 22097 7583
mul0 5
law 22100
refl 22094
law 22102
subst 22099 22093 0 22101 22103
subst 22098 6993 0 6998 22104
mp 22095 22096 22105
intro 22106
mp 22046 22092 22107
intro 22108
intro 22109
mp 22050 22091 22110
intro 22111
mp 22053 22089 22112
intro 22113
gen 22114
gen 22115
mp 840 22039 22116
intro 22117
imp 12262 811
imp 22119 89
= 22068 385
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 12811 22125
imp 22126 89
imp 410 22122
imp 22128 89
imp 13656 89
imp 114 22130
+ 421 122
= 22132 385
imp 22133 89
imp 12266 22134
imp 22135 89
= 2365 784
imp 22137 89
all 22138
imp 22139 89
+ 8595 137
= 22141 784
imp 22142 89
imp 22140 22143
imp 22144 89
+ 618 1
= 22146 784
imp 22147 89
imp 1789 22148
imp 22149 89
imp 6504 89
imp 37 22151
imp 22152 89
imp 22150 22153
imp 22145 22154
= 1234 1205
imp 22156 89
all 22157
imp 22158 89
+ 8597 385
= 22160 1205
imp 22161 89
imp 22159 22162
imp 22163 89
+ 785 1
= 22165 1205
imp 22166 89
imp 6503 22167
imp 22168 89
imp 18484 89
imp 427 22170
imp 22171 89
imp 22169 22172
imp 22164 22173
all 22174
* 1205 137
+ 22176 17
= 22177 1210
imp 22178 89
imp 2824 22179
imp 22180 89
+ 2276 1
= 22182 1210
imp 22183 89
imp 1218 22184
imp 22185 89
= 137 5
imp 22187 429
imp 22188 89
imp 22186 22189
imp 22181 22190
all 22191
all 22192
* 1210 122
+ 22194 17
= 22195 1686
imp 22196 89
imp 2523 22197
imp 22198 89
+ 2287 1
= 22200 1686
imp 22201 89
imp 10974 22202
imp 22203 89
imp 22204 431
imp 22199 22205
all 22206
all 22207
all 22208
= 412 1721
imp 22210 89
imp 410 22211
imp 22212 89
= 422 1721
imp 22214 89
imp 420 22215
imp 22216 89
imp 22217 431
imp 22213 22218
all 22219
all 22220
all 22221
all 22222
spec 438 385 3095
spec 22223 137 22224
spec 22209 5 22225
spec 22193 122 22226
spec 22175 1 22227
spec 22155 17 22228
mp 22136 22229 3095
mp 22129 22230 3095
mp 13656 3095 3095
intro 22232
intro 22233
mp 22131 22231 22234
intro 22235
dne 22236
intro 22237
mp 410 3095 3095
mp 22121 22239 3095
intro 22240
mp 22129 22238 22241
mp 13656 3095 22242
intro 22243
gen 22244
mp 22123 3095 22245
intro 22246
dne 22247
intro 22248
mp 22124 3095 3095
intro 22250
intro 22251
mp 22126 3095 22252
intro 22253
dne 22254
mp 22124 22249 22255
intro 22256
mp 12811 3095 3095
intro 22258
intro 22259
mp 22126 3095 22260
intro 22261
dne 22262
mp 12811 22257 22263
intro 22264
= 5 137
imp 2898 22266
imp 1372 22127
imp 22268 89
imp 22267 22269
mp 22268 3095 3095
intro 22271
intro 22272
mp 22270 3095 22273
intro 22274
dne 22275
mp 2898 3095 6745
intro 22277
mp 6719 6731 22278
mp 1372 22276 22279
mp 22127 22265 22280
intro 22281
mp 12262 3095 3095
mp 810 22283 3095
intro 22284
mp 22120 22282 22285
mp 37 3095 22286
intro 22287
gen 22288
mp 812 3095 22289
intro 22290
dne 22291
intro 22292
mp 813 3095 3095
intro 22294
intro 22295
mp 815 3095 22296
intro 22297
dne 22298
mp 813 22293 22299
intro 22300
mp 692 3095 3095
intro 22302
intro 22303
mp 815 3095 22304
intro 22305
dne 22306
mp 692 22301 22307
intro 22308
mp 817 3095 3095
intro 22310
intro 22311
mp 819 3095 22312
intro 22313
dne 22314
imp 19704 89
spec 6727 17 6728
mp 21725 22317 21729
subst 201 0 17 3095 6744
mp 328 3095 22319
intro 22320
mp 22316 22318 22321
mp 334 22315 22322
mp 816 22309 22323
mp 114 3095 22324
intro 22325
mp 330 3095 3095
intro 22327
intro 22328
mp 346 3095 22329
intro 22330
dne 22331
mp 328 22332 3095
subst 253 1 122 22333 4363
mp 808 3095 3095
intro 22335
intro 22336
mp 819 3095 22337
intro 22338
dne 22339
mp 328 22340 3095
subst 428 122 1 22334 22341
mp 114 3095 22342
intro 22343
mp 19690 22326 22344
intro 22345
dne 22346
intro 22347
intro 22348
gen 22349
gen 22350
gen 22351
gen 22352
mp 826 22118 22353
intro 22354
imp 748 89
= 406 784
imp 22357 89
all 22358
imp 22359 89
imp 1789 428
imp 22360 22361
imp 2504 22362
imp 6503 114
imp 2092 22364
imp 6545 22365
all 22366
spec 697 137 3095
spec 22367 5 22368
spec 22363 1 22369
= 786 21640
imp 22371 89
all 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
= 2497 2868
imp 22378 89
all 22379
imp 22380 89
imp 22381 89
all 22382
imp 22383 89
= 8333 2279
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
imp 22391 2504
imp 22384 22392
= 21973 6530
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
= 21973 6488
imp 22401 89
all 22402
imp 22403 89
imp 22404 89
all 22405
imp 22406 89
imp 6545 22407
imp 22400 22408
all 22409
spec 7196 5 7197
spec 22410 122 22411
spec 22393 1 22412
imp 1778 2711
= 1790 385
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
imp 1789 22419
imp 22420 89
imp 1785 22421
imp 22422 89
imp 22414 22423
imp 22424 89
imp 22425 7272
spec 21704 137 21705
spec 22426 5 22427
mp 770 22428 3095
mp 7121 22413 22429
imp 6529 22391
imp 8340 22431
+ 1205 2287
= 22433 6530
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
all 22438
imp 22439 89
= 22433 6488
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
imp 6545 22447
imp 22440 22448
all 22449
spec 7196 122 7197
spec 22450 17 22451
spec 22432 1 22452
mp 795 22453 3095
= 7201 788
imp 22455 89
all 22456
imp 22457 89
imp 22458 89
all 22459
imp 22460 89
imp 2286 6769
all 6607
spec 592 137 3095
spec 22463 1 22464
spec 22462 17 22465
imp 1778 329
= 1790 137
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
imp 1789 22472
imp 22473 89
imp 1785 22474
imp 22475 89
imp 22467 22476
imp 22477 89
imp 22478 6598
spec 9661 137 9662
spec 22479 1 22480
mp 783 22481 3095
mp 22461 22466 22482
mp 21654 22454 22483
mp 22377 22430 22484
mp 21647 22370 22485
mp 767 3095 3095
intro 22487
intro 22488
mp 769 3095 22489
intro 22490
dne 22491
= 0 137
imp 22493 89
= 2 385
imp 22495 89
all 22496
imp 22497 89
spec 6727 137 6728
spec 107 137 3095
mp 22498 22499 22500
subst 201 0 137 3095 6744
mp 748 3095 22502
intro 22503
mp 22494 22501 22504
mp 754 22492 22505
mp 758 3095 3095
intro 22507
intro 22508
mp 765 22506 22509
intro 22510
dne 22511
mp 758 22486 22512
mp 780 3095 3095
intro 22514
intro 22515
mp 782 3095 22516
intro 22517
dne 22518
mp 754 22519 22505
mp 420 3095 3095
intro 22521
intro 22522
mp 778 22520 22523
intro 22524
dne 22525
mp 420 22513 22526
mp 114 3095 22527
intro 22528
mp 771 3095 3095
intro 22530
intro 22531
mp 782 3095 22532
intro 22533
dne 22534
mp 748 22535 3095
subst 253 1 17 22536 4363
+ 385 731
+ 137 48
= 22538 22539
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
all 22544
imp 22545 89
imp 22546 13656
imp 13656 22546
imp 22548 89
imp 22547 22549
+ 784 731
= 22551 733
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
all 22556
imp 22557 89
imp 22558 6504
imp 6504 22558
imp 22560 89
imp 22559 22561
imp 22562 89
spec 746 122 3095
spec 22563 17 22564
mp 22547 3095 3095
intro 22566
intro 22567
mp 22550 22565 22568
intro 22569
dne 22570
+ 784 69
+ 385 70
= 22572 22573
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
subst 22580 137 0 3095 3095
mp 22546 22571 22581
subst 6504 17 1 22537 22582
mp 750 3095 3095
intro 22584
intro 22585
mp 769 3095 22586
intro 22587
dne 22588
mp 748 22589 3095
subst 428 122 1 22583 22590
mp 114 3095 22591
intro 22592
mp 22356 22529 22593
intro 22594
dne 22595
intro 22596
mp 796 3095 22597
= 7103 788
imp 22599 89
all 22600
imp 22601 89
imp 22602 89
all 22603
imp 22604 89
= 786 21632
imp 22606 89
all 22607
imp 22608 89
imp 22609 89
all 22610
imp 22611 89
= 8333 21931
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
imp 2504 22391
imp 22619 22620
spec 22450 5 22451
spec 22621 17 22622
= 6515 21931
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
imp 2504 22630
spec 22463 5 22464
spec 22631 122 22632
mp 7121 22633 22429
mp 22612 22623 22634
subst 238 5 1 3095 7127
subst 6598 1 5 22636 22482
mp 22605 22635 22637
intro 22638
mp 797 22598 22639
intro 22640
intro 22641
intro 22642
gen 22643
gen 22644
gen 22645
gen 22646
gen 22647
mp 807 22355 22648
intro 22649
* 0 17
+ 137 22651
= 22652 1
= 732 1
= 732 123
refl 733
law 22656
subst 22655 48 0 20217 22657
subst 22654 7313 17 7319 22658
subst 22653 733 17 22659 3095
= 1 22652
= 22652 138
spec 49 5 3095
refl 732
law 22664
subst 22662 731 0 22663 22665
subst 22653 7315 122 15480 22666
subst 22661 732 122 22667 22665
subst 6504 732 17 22660 22668
mp 13656 3095 22669
intro 22670
gen 22671
mp 736 3095 22672
intro 22673
dne 22674
mp 37 3095 22675
intro 22676
gen 22677
mp 739 3095 22678
intro 22679
dne 22680
intro 22681
mp 741 3095 22682
+ 137 731
= 22684 733
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
+ 17 731
= 22692 733
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
all 22697
imp 22698 89
spec 729 0 3095
spec 22699 5 22700
subst 22691 5 1 3095 22701
intro 22702
mp 742 22683 22703
intro 22704
gen 22705
gen 22706
mp 747 22650 22707
intro 22708
+ 5 7460
+ 5 70
= 22710 22711
imp 22712 89
all 22713
imp 22714 89
spec 726 0 3095
+ 1 22093
= 22717 22717
spec 22713 0 3095
refl 22717
law 22720
mp 22718 22719 22721
intro 22722
mp 22715 22716 22723
intro 22724
gen 22725
gen 22726
mp 730 22709 22727
intro 22728
= 6479 21931
imp 22730 89
all 22731
imp 22732 89
imp 22733 89
all 22734
+ 385 1219
= 22433 22736
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
+ 784 3239
= 6201 22744
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
* 1210 143
+ 1205 22752
= 22753 22736
imp 22754 89
all 22755
imp 22756 89
spec 22749 145 3095
* 1205 145
+ 784 22759
* 1205 25
+ 137 22761
= 22760 22762
spec 22755 25 3095
= 22753 1
+ 8356 2276
* 1210 137
+ 1205 22767
* 1210 17
+ 22768 22769
= 22770 1
* 1205 17
+ 385 22772
+ 22773 2276
+ 784 22194
+ 22775 22769
= 22776 1
+ 6479 22772
+ 784 22769
+ 22779 22194
= 22780 1
+ 21931 22772
+ 21973 22194
= 22783 1
+ 8200 137
+ 17189 22785
* 1210 145
+ 385 22787
= 1 22788
= 22788 1
+ 17189 8200
+ 137 22791
* 122 1210
+ 2093 22793
+ 385 22794
= 22795 1
+ 137 8200
+ 17189 22797
+ 385 22793
+ 2093 22799
+ 2093 1
= 22800 22801
spec 8241 8200 8242
refl 22798
law 22804
subst 22802 22797 22785 22803 22805
+ 385 22801
+ 2093 8239
= 22807 22808
+ 784 8
+ 5 12371
= 22810 22811
all 22812
spec 34 137 3095
spec 22813 17189 22814
spec 22809 8200 22815
subst 22796 22798 22786 22806 22816
= 22788 8239
= 22787 1
* 1205 42
* 1210 679
= 22821 1
+ 2278 22772
+ 2287 22194
= 22824 1
+ 17189 22772
+ 2093 22194
= 22827 22801
= 1219 10200
spec 66 1205 3095
spec 22829 17 22830
refl 22826
law 22832
subst 22828 22772 8200 22831 22833
+ 1 22194
= 22824 22835
spec 22829 1 22830
refl 22823
law 22838
subst 22836 2278 17189 22837 22839
subst 22825 22826 22791 22834 22840
* 1210 8
+ 2287 1219
= 22842 22843
* 1686 8
+ 3237 3239
= 22845 22846
all 22847
spec 74 1205 3095
spec 22848 1 22849
spec 22844 17 22850
subst 22822 22823 22791 22841 22851
= 22787 1219
spec 7306 1 7307
refl 22761
law 22855
subst 22853 25 42 22854 22856
subst 22819 22820 22791 22852 22857
refl 22762
law 22859
subst 22818 22761 22791 22858 22860
subst 22790 22792 22786 22817 22861
subst 22789 22762 22786 22862 22860
+ 17189 137
+ 22864 8200
+ 2093 385
+ 22866 22793
= 22867 1
+ 22866 1
= 22869 22808
* 17 1686
+ 22871 5
+ 22872 1
+ 22871 8
= 22873 22874
all 22875
spec 23 17189 3095
spec 22876 137 22877
spec 22870 8200 22878
subst 22868 22798 22786 22806 22879
+ 22864 22772
+ 22866 22194
= 22882 22869
refl 22881
law 22884
subst 22883 22772 8200 22831 22885
= 22783 22835
= 21973 1
+ 137 17189
spec 8241 17189 8242
= 21973 8239
refl 21931
law 22892
subst 22891 2278 17189 22837 22893
subst 22888 22889 22864 22890 22894
refl 22782
law 22896
subst 22887 21931 22864 22895 22897
subst 22784 22881 22865 22886 22898
subst 22784 22865 22786 22880 22899
subst 22784 22786 22762 22863 22900
= 22780 22835
refl 22778
law 22903
subst 22902 6479 21931 3095 22904
subst 22781 22782 22762 22901 22905
+ 8200 385
+ 1938 22907
= 1 22780
+ 1938 385
+ 22910 8200
* 17 1210
+ 22912 784
+ 22913 22793
= 22914 1
+ 385 8200
+ 1938 22916
+ 784 22793
+ 22912 22918
+ 22912 1
= 22919 22920
spec 14632 8200 14633
refl 22917
law 22923
subst 22921 22916 22907 22922 22924
+ 22913 1
+ 22912 12371
= 22926 22927
* 122 1686
+ 22929 5
+ 22930 1
+ 22929 8
= 22931 22932
all 22933
spec 23 1938 3095
spec 22934 385 22935
spec 22928 8200 22936
subst 22915 22917 22908 22925 22937
+ 22910 22772
+ 22913 22194
= 22940 22926
refl 22939
law 22942
subst 22941 22772 8200 22831 22943
= 22779 1
+ 385 1938
spec 14632 1938 14633
= 22779 12371
spec 22829 5 22830
refl 6479
law 22950
subst 22948 2276 1938 22949 22951
subst 22945 22946 22910 22947 22952
subst 22902 6479 22910 22953 22904
subst 22781 22939 22911 22944 22954
subst 22781 22911 22908 22938 22955
subst 22909 22778 22908 22956 22904
+ 22907 1938
+ 22793 784
+ 22959 22912
= 22960 1
+ 8200 22910
+ 22793 22920
+ 22793 1
+ 22912 22964
= 22963 22965
* 137 1686
+ 22967 8
+ 22967 1
+ 5 22969
= 22968 22970
all 22971
spec 34 8200 3095
spec 22972 1938 22973
spec 22966 385 22974
+ 8200 22946
+ 784 22912
+ 22793 22977
= 22978 22964
refl 22976
law 22980
subst 22979 22946 22910 22947 22981
+ 22959 1
+ 22793 12371
= 22983 22984
+ 22967 5
+ 22986 1
= 22987 22968
all 22988
spec 23 8200 3095
spec 22989 385 22990
spec 22985 1938 22991
subst 22961 22976 22962 22982 22992
subst 22961 22962 22908 22975 22993
+ 22907 2276
+ 22959 22769
= 22996 22983
refl 22995
law 22998
subst 22997 2276 1938 22949 22999
+ 1 22769
= 22776 23001
= 22775 1
= 22775 12371
refl 22773
law 23005
subst 23004 22772 8200 22831 23006
subst 23003 22916 22907 22922 23007
refl 22774
law 23009
subst 23002 22773 22907 23008 23010
subst 22777 22995 22958 23000 23011
subst 22777 22958 22908 22994 23012
subst 22777 22908 22778 22957 23013
subst 22777 22778 22762 22906 23014
= 22770 23001
refl 22766
law 23017
subst 23016 8356 22773 3095 23018
subst 22771 22774 22762 23015 23019
+ 8250 784
+ 1938 23021
= 1 22770
+ 23021 1938
* 137 1210
+ 23025 1205
+ 23026 22912
= 23027 1
+ 1938 784
+ 8250 23029
+ 23025 22920
+ 23025 1
+ 22912 23032
= 23031 23033
* 385 1686
+ 23035 8
+ 23035 1
+ 5 23037
= 23036 23038
all 23039
spec 34 8250 3095
spec 23040 1938 23041
spec 23034 784 23042
+ 784 1938
+ 8250 23044
+ 1205 22912
+ 23025 23046
= 23047 23032
+ 1 1205
= 9043 23049
spec 15 784 3095
spec 23050 1938 23051
refl 23045
law 23053
subst 23048 23044 23029 23052 23054
+ 23026 1
+ 23025 9043
= 23056 23057
+ 23035 5
+ 23059 1
= 23060 23036
all 23061
spec 23 8250 3095
spec 23062 784 23063
spec 23058 1938 23064
subst 23028 23045 23030 23055 23065
subst 23028 23030 23022 23043 23066
+ 23021 2276
+ 23026 22769
= 23069 23056
refl 23068
law 23071
subst 23070 2276 1938 22949 23072
= 22768 1
+ 784 8250
spec 23050 8250 23051
= 22768 9043
spec 22829 122 22830
refl 8356
law 23079
subst 23077 8355 8250 23078 23080
subst 23074 23075 23021 23076 23081
subst 23016 8356 23021 23082 23018
subst 22771 23068 23024 23073 23083
subst 22771 23024 23022 23067 23084
subst 23023 22766 23022 23085 23018
+ 1938 8250
+ 784 23087
+ 22912 23025
+ 1205 23089
= 23090 1
+ 1938 23075
+ 1205 23025
+ 22912 23093
= 23094 22920
refl 23092
law 23096
subst 23095 23075 23021 23076 23097
+ 1205 22920
+ 22912 9043
= 23099 23100
+ 1210 8
+ 5 9048
= 23102 23103
all 23104
spec 34 784 3095
spec 23105 1938 23106
spec 23101 8250 23107
subst 23091 23092 23022 23098 23108
= 22753 9043
= 22752 1
* 1205 679
* 1210 617
= 23113 1
+ 2276 8355
+ 22769 22767
= 23116 1
+ 1938 8355
+ 22912 22767
= 23119 22920
refl 23118
law 23121
subst 23120 8355 8250 23078 23122
+ 1 22767
= 23116 23124
refl 23115
law 23126
subst 23125 2276 1938 22949 23127
subst 23117 23118 23087 23123 23128
* 1210 25
+ 22769 1219
= 23130 23131
spec 22848 5 22849
spec 23132 122 23133
subst 23114 23115 23087 23129 23134
= 22752 1219
spec 8151 5 8152
refl 22759
law 23138
subst 23136 145 679 23137 23139
subst 23111 23112 23087 23135 23140
refl 22760
law 23142
subst 23110 22759 23087 23141 23143
subst 22765 23088 23022 23109 23144
subst 22765 23022 22766 23086 23145
subst 22765 22766 22762 23020 23146
mp 22763 22764 23147
intro 23148
mp 22757 22758 23149
intro 23150
mp 22751 3095 23151
intro 23152
gen 23153
mp 22732 3095 23154
intro 23155
dne 23156
mp 22743 3095 23157
intro 23158
gen 23159
mp 22735 3095 23160
intro 23161
dne 23162
mp 22619 3095 23163
intro 23164
gen 23165
mp 634 3095 23166
intro 23167
dne 23168
mp 22612 3095 23169
intro 23170
gen 23171
mp 637 3095 23172
intro 23173
dne 23174
intro 23175
intro 23176
gen 23177
gen 23178
gen 23179
gen 23180
mp 720 22729 23181
intro 23182
+ 5 137
= 406 23184
imp 23185 89
all 23186
imp 23187 89
imp 23188 131
imp 714 23189
+ 5 385
= 179 23191
imp 23192 89
all 23193
imp 23194 89
imp 23195 118
imp 21647 23196
all 23197
spec 687 17 3095
spec 23198 5 23199
spec 23190 1 23200
mp 580 23201 3095
= 123 679
imp 23203 89
all 23204
imp 23205 89
imp 1600 9056
imp 12262 23207
spec 9065 17 9066
spec 23208 42 23209
mp 692 23210 3095
spec 23204 1 3095
mp 13868 23212 22854
intro 23213
mp 23206 23211 23214
mp 683 23202 23215
mp 118 13678 23216
= 7 620
imp 23218 89
all 23219
imp 23220 89
= 179 23184
imp 23222 89
all 23223
imp 23224 89
imp 23225 118
imp 707 23226
spec 23198 1 23199
spec 23227 5 23228
imp 714 2242
= 7201 21632
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
all 23235
imp 23236 89
imp 21647 23237
all 23238
spec 592 17 3095
spec 23239 5 23240
spec 23230 1 23241
mp 580 23242 3095
mp 589 23229 23243
= 123 620
imp 23245 89
all 23246
imp 23247 89
spec 17000 14486 17001
mp 313 23249 3095
= 18 14486
spec 23246 5 3095
spec 7306 5 7307
mp 23251 23252 23253
intro 23254
mp 23248 23250 23255
mp 23221 23244 23256
mp 214 23217 23257
intro 23258
intro 23259
intro 23260
gen 23261
gen 23262
gen 23263
mp 698 23183 23264
intro 23265
+ 679 1
= 23267 17
imp 23268 89
all 23269
imp 23270 89
= 406 617
imp 23272 89
all 23273
imp 23274 89
+ 617 1
= 23276 5
imp 23277 89
all 23278
imp 23279 89
imp 23280 9056
imp 23275 23281
spec 9065 42 9066
spec 23282 5 23283
mp 683 23284 3095
imp 196 23280
imp 707 23286
+ 12625 1
= 23288 5
imp 23289 89
all 23290
imp 23291 89
imp 196 23292
imp 21647 23293
all 23294
spec 677 17 3095
spec 23295 1 23296
spec 23287 5 23297
mp 589 23298 23243
mp 210 20280 3095
mp 362 23299 23300
mp 23271 23285 23301
mp 10922 10923 23302
intro 23303
dne 23304
intro 23305
intro 23306
gen 23307
gen 23308
gen 23309
mp 688 23266 23310
intro 23311
= 123 291
imp 23313 89
all 23314
imp 23315 89
imp 9056 131
imp 23316 23317
spec 14006 6 14007
spec 23318 1 23319
mp 13442 23320 20874
mp 196 23321 3095
= 8157 17
imp 23323 89
all 23324
imp 23325 89
= 169 17
imp 23327 89
all 23328
imp 23329 89
= 8157 145
imp 23331 89
all 23332
imp 23333 89
+ 137 385
+ 23335 1
= 23336 143
imp 23337 89
all 23338
imp 23339 89
= 144 5
imp 23341 89
all 23342
imp 23343 89
= 23336 5
imp 23345 89
all 23346
imp 23347 89
imp 23344 23348
imp 23340 23349
+ 385 784
+ 23351 1
= 23352 17
imp 23353 89
all 23354
imp 23355 89
= 23352 5
imp 23357 89
all 23358
imp 23359 89
imp 118 23360
imp 23356 23361
all 23362
spec 135 620 3095
spec 23363 25 23364
spec 23350 5 23365
= 23336 8160
imp 23367 89
all 23368
imp 23369 89
imp 12363 23370
imp 14055 23371
= 12299 1475
imp 23373 89
all 23374
imp 23375 89
imp 118 23376
imp 19914 23377
all 23378
+ 14331 1
= 23380 145
imp 23381 89
all 23382
imp 23383 89
imp 118 23384
imp 19925 23385
all 23386
all 23387
spec 154 17 3095
spec 23388 17 23389
spec 23379 122 23390
spec 23372 1 23391
mp 16136 23392 16191
= 621 5
imp 23394 89
all 23395
imp 23396 89
imp 202 12363
imp 23397 23398
spec 615 122 3095
spec 23399 1 23400
+ 143 621
= 630 23402
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
all 23407
imp 23408 89
imp 23409 22011
imp 22011 23409
imp 23411 89
imp 23410 23412
+ 7848 787
= 786 23414
imp 23415 89
all 23416
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
imp 23421 23397
imp 23397 23421
imp 23423 89
imp 23422 23424
imp 23425 89
+ 652 2278
= 2277 23427
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
= 787 5
imp 23435 89
all 23436
imp 23437 89
imp 23434 23438
imp 23438 23434
imp 23440 89
imp 23439 23441
imp 23442 89
all 23443
spec 667 122 3095
spec 23444 17 23445
spec 23426 1 23446
mp 23410 3095 3095
intro 23448
intro 23449
mp 23413 23447 23450
intro 23451
dne 23452
= 1 145
refl 25
law 23455
subst 23454 25 5 3095 23456
subst 22377 5 25 23457 3095
mp 23409 23453 23458
mp 22011 23401 23459
mp 202 23460 3095
mp 1600 23393 23461
mp 23334 23366 23462
= 145 1
imp 23464 23344
spec 120 25 3095
spec 23465 5 23466
mp 115 23467 3095
mp 23330 23463 23468
intro 23469
imp 9349 89
imp 1806 23471
spec 199 17 3095
spec 23472 5 23473
mp 16088 23474 3095
= 7315 1
= 7315 123
subst 253 1 0 3095 4363
refl 7313
law 23479
subst 23477 0 1 23478 23480
subst 23476 25 5 3095 23481
= 1 7315
subst 23483 7313 17 7319 23480
subst 9349 7313 5 23482 23484
mp 37 23475 23485
intro 23486
mp 202 23470 23487
mp 23326 3095 23488
intro 23489
gen 23490
mp 117 23322 23491
intro 23492
dne 23493
intro 23494
intro 23495
gen 23496
gen 23497
gen 23498
mp 678 23312 23499
intro 23500
imp 22018 22011
spec 569 17 3095
spec 23502 1 23503
+ 652 421
+ 7315 572
= 23505 23506
imp 23507 89
all 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
+ 620 618
+ 7313 621
= 23514 23515
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
= 699 2719
imp 23523 89
all 23524
imp 23525 89
imp 23526 89
all 23527
imp 23528 89
imp 23522 23529
+ 617 785
+ 620 787
= 23531 23532
imp 23533 89
all 23534
imp 23535 89
imp 23536 89
all 23537
imp 23538 89
imp 23539 21639
all 23540
+ 617 2276
+ 620 2278
= 23542 23543
imp 23544 89
all 23545
imp 23546 89
imp 23547 89
all 23548
imp 23549 89
= 2497 6762
imp 23551 89
all 23552
imp 23553 89
imp 23554 89
all 23555
imp 23556 89
imp 23550 23557
all 23558
all 23559
spec 642 17 3095
spec 23560 1 23561
spec 23541 0 23562
spec 23530 5 23563
+ 7888 618
= 23565 700
imp 23566 89
all 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
= 1 7313
refl 7585
law 23574
subst 23573 7585 5 17032 23575
spec 23230 8 23241
mp 660 23577 3095
subst 2242 8 8 3823 23578
subst 23572 5 7585 23576 23579
mp 23513 23564 23580
mp 21762 23504 23581
intro 23582
mp 661 3095 23583
= 23505 582
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
all 23589
imp 23590 89
+ 7888 621
= 2224 23592
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23572 23599
spec 23239 8 23240
spec 23600 5 23601
+ 14697 621
= 2224 23603
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
all 23608
imp 23609 89
imp 23529 23522
imp 21639 23539
all 23612
imp 23557 23550
all 23614
all 23615
spec 647 17 3095
spec 23616 1 23617
spec 23613 0 23618
spec 23611 5 23619
spec 22019 1 22020
mp 548 23621 3095
mp 21762 23620 23622
subst 23610 8 8 3823 23623
subst 23572 7585 5 17032 23624
mp 23591 23602 23625
intro 23626
mp 662 23584 23627
intro 23628
gen 23629
gen 23630
gen 23631
mp 668 23501 23632
intro 23633
= 571 2637
imp 23635 89
all 23636
imp 23637 89
imp 23638 89
all 23639
imp 23640 89
+ 17 7453
= 23642 560
imp 23643 89
all 23644
imp 23645 89
spec 23639 0 3095
= 22710 21559
spec 23644 1 3095
= 23642 1
= 158 1
+ 0 158
= 1 23652
= 23652 1
+ 0 8590
spec 3 8590 3095
= 23652 2
refl 21559
law 23658
subst 23657 70 8590 8635 23659
subst 23654 23655 8590 23656 23660
subst 23653 21559 8590 23661 23659
subst 23651 8590 21559 23662 8635
= 1 158
refl 70
law 23665
subst 23664 70 5 3095 23666
subst 428 70 21559 23663 23667
= 23642 25
mul0 17
law 23670
refl 22710
law 23672
subst 23669 7460 0 23671 23673
subst 23650 7585 5 17032 23674
subst 23650 5 21559 23668 23675
mp 23648 23649 23676
intro 23677
mp 23646 23647 23678
intro 23679
mp 23641 3095 23680
intro 23681
gen 23682
mp 262 3095 23683
intro 23684
dne 23685
intro 23686
gen 23687
gen 23688
mp 651 23634 23689
intro 23690
+ 8273 785
+ 8129 787
= 23692 23693
imp 23694 89
all 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
+ 137 784
+ 23701 2276
+ 23335 2278
= 23702 23703
imp 23704 89
all 23705
imp 23706 89
imp 23707 89
all 23708
imp 23709 89
= 8296 23693
imp 23711 89
all 23712
imp 23713 89
spec 23708 5 3095
spec 23712 1 3095
= 8296 1
= 1 8169
= 8169 1
subst 23719 8128 8124 8168 8177
subst 23718 622 8124 23720 8176
subst 8369 8124 622 23721 8374
subst 8380 630 631 3095 8382
subst 8366 8348 622 23722 23723
= 1 8365
subst 23725 8347 8227 8384 8382
subst 23717 8272 8227 8295 8300
subst 23717 8227 8347 23726 23727
subst 23717 8347 622 23724 23728
mp 623 23716 23729
intro 23730
mp 23714 23715 23731
intro 23732
mp 23710 3095 23733
intro 23734
gen 23735
mp 634 3095 23736
intro 23737
dne 23738
mp 23700 3095 23739
intro 23740
gen 23741
mp 637 3095 23742
intro 23743
dne 23744
intro 23745
gen 23746
gen 23747
gen 23748
gen 23749
mp 648 23691 23750
intro 23751
subst 23719 8124 8348 8375 23720
subst 23717 622 8348 23753 3095
= 1 8296
subst 23755 619 8227 23727 8299
subst 8366 8227 619 23756 8384
subst 8366 619 8348 23754 23757
mp 8349 8364 23758
mp 632 8346 23759
intro 23760
mp 8344 8345 23761
intro 23762
mp 8340 3095 23763
intro 23764
gen 23765
mp 625 3095 23766
intro 23767
dne 23768
mp 795 3095 23769
intro 23770
gen 23771
mp 628 3095 23772
intro 23773
dne 23774
intro 23775
gen 23776
gen 23777
gen 23778
gen 23779
mp 643 23752 23780
intro 23781
+ 158 1
= 23783 17
imp 23784 89
all 23785
imp 23786 89
= 123 158
imp 23788 89
all 23789
imp 23790 89
= 138 156
imp 23792 89
all 23793
imp 23794 89
= 157 5
imp 23796 89
all 23797
imp 23798 89
imp 23799 1600
imp 23795 23800
spec 12621 70 12622
spec 23801 5 23802
= 138 421
imp 23804 89
all 23805
imp 23806 89
imp 283 23807
spec 611 17 3095
spec 23808 1 23809
mp 201 3095 19720
intro 23811
mp 6725 19689 23812
mp 283 23810 23813
mp 23791 23803 23814
imp 23651 23799
spec 120 70 3095
spec 23816 5 23817
mp 260 23818 3095
mp 23787 23815 23819
intro 23820
= 158 335
subst 23822 1 0 3095 23666
subst 23651 7460 0 23671 23823
subst 428 70 0 23824 23667
mp 353 3095 23825
intro 23826
mp 202 23821 23827
mp 127 3095 23828
intro 23829
gen 23830
mp 262 3095 23831
intro 23832
dne 23833
intro 23834
intro 23835
gen 23836
gen 23837
mp 616 23782 23838
intro 23839
+ 14530 1
= 23841 69
imp 23842 89
all 23843
imp 23844 89
= 25 14530
imp 23846 89
all 23847
imp 23848 89
= 123 15313
imp 23850 89
all 23851
imp 23852 89
+ 15313 1
= 23854 5
imp 23855 89
all 23856
imp 23857 89
imp 23858 131
imp 23853 23859
spec 14006 7657 14007
spec 23860 59 23861
= 5 7657
imp 428 131
spec 120 5 3095
spec 23864 7657 23865
= 1 14530
refl 7657
law 23868
subst 23867 7657 5 14553 23869
mp 23863 23866 23870
mp 23849 23862 23871
= 23854 158
imp 23873 89
all 23874
imp 23875 89
imp 283 23876
imp 16136 23877
= 157 421
imp 23879 89
all 23880
imp 23881 89
imp 118 23882
imp 14055 23883
all 23884
spec 19837 5 19838
spec 23885 51 23886
spec 23878 1 23887
mp 12824 23888 12826
mp 283 23889 3095
mp 23845 23872 23890
intro 23891
gen 23892
gen 23893
mp 612 23840 23894
intro 23895
= 23783 137
imp 23897 89
imp 444 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 334 23903
imp 23904 89
imp 21802 23905
imp 23906 89
imp 23907 89
all 23908
imp 19155 89
imp 313 23910
imp 23911 89
imp 23912 89
all 23913
imp 23914 89
imp 358 23915
imp 23916 89
imp 476 23917
imp 23918 89
imp 23919 89
all 23920
imp 23921 89
spec 484 17 3095
spec 23922 5 23923
= 571 21785
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
spec 23929 1 3095
+ 122 7460
= 22711 23933
spec 596 0 3095
= 559 1
+ 158 17
= 23937 1
+ 137 7453
= 1 23939
= 23939 1
= 23939 138
refl 23933
law 23943
subst 23942 7460 0 23671 23944
subst 23941 7315 122 15480 23945
subst 23940 23933 122 23946 23944
= 157 385
imp 23948 89
imp 420 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
imp 1372 23954
imp 23955 89
imp 22067 23956
imp 23957 89
imp 2898 2711
= 21822 385
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 444 23964
imp 23965 89
imp 1372 23966
imp 23967 89
imp 23959 23968
imp 23969 89
imp 23970 23897
imp 23958 23971
imp 748 353
= 19829 784
imp 23974 89
imp 1789 23975
imp 23976 89
imp 23977 89
all 23978
imp 23979 89
imp 754 23980
imp 23981 89
imp 23973 23982
imp 23983 89
imp 748 2790
= 772 784
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
imp 420 23990
imp 23991 89
imp 754 23992
imp 23993 89
imp 23985 23994
imp 23995 89
imp 23996 423
imp 23984 23997
all 23998
= 446 1205
imp 24000 89
imp 444 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
imp 334 24006
imp 24007 89
imp 440 24008
imp 24009 89
imp 328 2266
= 336 1205
imp 24012 89
all 24013
imp 24014 89
imp 24015 89
imp 313 24016
imp 24017 89
imp 334 24018
imp 24019 89
imp 24011 24020
imp 24021 89
= 314 784
imp 24022 24023
imp 24010 24024
all 24025
all 24026
spec 469 122 3095
spec 24027 17 24028
spec 23999 1 24029
spec 23972 5 24030
mp 23907 24031 3095
mp 820 24032 3095
subst 23938 122 23933 23947 24033
+ 8590 5
= 1 23937
= 23937 42
refl 363
law 24038
subst 24037 70 8590 8635 24039
subst 24036 363 24035 24040 24039
+ 5 8590
spec 13868 8590 13869
= 559 25
refl 22711
law 24045
subst 24044 70 8590 8635 24046
subst 23936 24042 24035 24043 24047
subst 23936 24035 363 24041 24048
subst 23936 363 23933 24034 24049
mp 23934 23935 24050
intro 24051
mp 598 23932 24052
intro 24053
mp 23931 3095 24054
intro 24055
gen 24056
mp 23909 23924 24057
intro 24058
dne 24059
intro 24060
gen 24061
gen 24062
gen 24063
mp 605 23896 24064
intro 24065
= 699 2235
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
= 8121 7114
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
spec 24078 1 3095
= 573 571
spec 24068 5 3095
+ 137 8595
= 1 24084
refl 571
law 24086
subst 24085 571 573 3095 24087
mp 24082 24083 24088
intro 24089
mp 24070 24081 24090
intro 24091
mp 24080 3095 24092
intro 24093
gen 24094
mp 576 3095 24095
intro 24096
dne 24097
mp 24073 3095 24098
intro 24099
gen 24100
mp 579 3095 24101
intro 24102
dne 24103
intro 24104
gen 24105
gen 24106
gen 24107
mp 593 24066 24108
intro 24109
= 572 122
imp 24111 89
all 24112
imp 24113 89
+ 122 156
= 572 24115
imp 24116 89
all 24117
imp 24118 89
= 572 156
imp 24120 89
all 24121
imp 24122 89
= 621 8160
imp 24124 89
all 24125
imp 24126 89
imp 24127 2802
imp 23397 24128
= 787 18
imp 24130 89
all 24131
imp 24132 89
= 787 17
imp 24134 89
all 24135
imp 24136 89
imp 24133 24137
imp 23438 24138
all 24139
spec 557 122 3095
spec 24140 17 24141
spec 24129 158 24142
= 158 158
spec 24121 5 3095
refl 158
law 24146
mp 24144 24145 24147
intro 24148
mp 24123 24143 24149
= 335 559
spec 24117 1 3095
= 421 1
= 1 24115
refl 559
law 24155
subst 24154 559 560 3095 24156
+ 0 421
= 1 24158
= 24158 1
+ 0 2139
spec 3 2139 3095
= 24158 2
refl 560
law 24164
subst 24163 335 2139 15998 24165
subst 24160 24161 2139 24162 24166
subst 24159 560 2139 24167 24165
subst 24153 2139 560 24168 15998
subst 24153 560 559 24157 24169
mp 24151 24152 24170
intro 24171
mp 24119 24150 24172
mp 24114 3095 24173
intro 24174
gen 24175
mp 563 3095 24176
intro 24177
dne 24178
mp 540 3095 24179
intro 24180
gen 24181
mp 566 3095 24182
intro 24183
dne 24184
intro 24185
gen 24186
gen 24187
mp 570 24110 24188
intro 24189
= 335 14486
imp 24191 89
all 24192
imp 24193 89
= 572 17
imp 24195 89
all 24196
imp 24197 89
= 572 18
imp 24199 89
all 24200
imp 24201 89
imp 24202 22011
imp 24198 24203
= 621 17
imp 24205 89
all 24206
imp 24207 89
= 621 18
imp 24209 89
all 24210
imp 24211 89
imp 24212 23397
imp 24208 24213
all 24214
spec 552 17 3095
spec 24215 1 24216
spec 24204 5 24217
mp 548 24218 3095
subst 22011 8 13 14727 3095
mp 24194 24219 24220
intro 24221
intro 24222
gen 24223
gen 24224
gen 24225
mp 558 24190 24226
intro 24227
= 572 652
imp 24229 89
all 24230
= 621 122
imp 24232 89
all 24233
imp 24234 89
+ 7888 1
= 24236 137
imp 24237 89
all 24238
imp 24239 89
spec 97 137 3095
subst 23438 0 17 19716 24241
intro 24242
= 123 0
imp 24244 89
all 24245
imp 24246 89
spec 535 17 3095
+ 0 137
= 8157 24249
imp 24250 89
all 24251
imp 24252 89
+ 0 5
= 8161 24254
imp 24255 89
all 24256
imp 24257 89
= 138 0
imp 24259 89
all 24260
imp 24261 89
imp 24258 24262
+ 1475 1
= 24264 18
imp 24265 89
all 24266
imp 24267 89
imp 24268 12618
all 24269
spec 176 17 3095
spec 24270 0 24271
spec 24263 122 24272
= 24236 24249
imp 24274 89
all 24275
imp 24276 89
= 8157 7888
imp 24278 89
all 24279
imp 24280 89
= 23336 7913
imp 24282 89
all 24283
imp 24284 89
+ 7913 1
= 24286 5
imp 24287 89
all 24288
imp 24289 89
imp 24290 23348
imp 24285 24291
+ 0 122
spec 23363 652 23364
spec 24292 24293 24294
= 620 652
= 8129 1
imp 24297 23348
spec 120 620 3095
spec 24298 652 24299
= 1 7888
refl 652
law 24302
subst 24301 652 620 8180 24303
mp 24296 24300 24304
mp 24281 24295 24305
= 138 24249
imp 24307 89
all 24308
imp 24309 89
= 24286 385
imp 24311 89
all 24312
imp 24313 89
imp 12363 24290
imp 24314 24315
+ 784 385
+ 24317 1
= 24318 17
imp 24319 89
all 24320
imp 24321 89
= 24318 5
imp 24323 89
all 24324
imp 24325 89
imp 118 24326
imp 24322 24327
all 24328
spec 135 652 3095
spec 24329 122 24330
spec 24316 24293 24331
mp 24240 24332 3095
= 122 24293
spec 14043 24293 14044
= 1 24249
spec 3 122 3095
refl 24293
law 24338
subst 24336 24293 122 24337 24339
mp 24334 24335 24340
mp 24310 24333 24341
mp 24277 24306 24342
mp 24253 24273 24343
mp 24247 24248 24344
mp 328 24243 24345
intro 24346
= 22146 137
imp 24348 89
all 24349
imp 24350 89
= 24236 618
imp 24352 89
all 24353
imp 24354 89
= 24286 7217
imp 24356 89
all 24357
imp 24358 89
= 19926 5
imp 24360 89
all 24361
imp 24362 89
imp 24363 24290
imp 24359 24364
spec 24329 572 24330
spec 24365 122 24366
= 652 572
= 7888 1
imp 24369 24290
spec 120 652 3095
spec 24370 572 24371
= 1 618
refl 572
law 24374
subst 24373 572 652 3095 24375
mp 24368 24372 24376
mp 24355 24367 24377
= 19829 137
imp 24379 89
all 24380
imp 24381 89
= 22146 8595
imp 24383 89
all 24384
imp 24385 89
= 19926 8597
imp 24387 89
all 24388
imp 24389 89
+ 8597 1
= 24391 5
imp 24392 89
all 24393
imp 24394 89
imp 24395 24363
imp 24390 24396
+ 8355 1
= 24398 17
imp 24399 89
all 24400
imp 24401 89
= 24398 5
imp 24403 89
all 24404
imp 24405 89
imp 118 24406
imp 24402 24407
all 24408
spec 135 572 3095
spec 24409 421 24410
spec 24397 122 24411
= 12371 784
imp 24413 89
all 24414
imp 24415 89
= 19926 785
imp 24417 89
all 24418
imp 24419 89
imp 118 24420
imp 24416 24421
= 9043 1205
imp 24423 89
all 24424
imp 24425 89
+ 22772 1
= 24427 2276
imp 24428 89
all 24429
imp 24430 89
imp 118 24431
imp 24426 24432
all 24433
= 9048 122
imp 24435 89
all 24436
imp 24437 89
+ 22769 1
= 24439 158
imp 24440 89
all 24441
imp 24442 89
imp 118 24443
imp 24438 24444
all 24445
all 24446
spec 167 137 3095
spec 24447 137 24448
spec 24434 1 24449
spec 24422 5 24450
spec 102 137 3095
mp 19914 24451 24452
imp 1323 1319
spec 216 5 3095
spec 24454 1 24455
mp 210 24456 3095
mp 214 24453 24457
mp 24386 24412 24458
= 421 122
= 8595 1
imp 24461 24395
spec 120 421 3095
spec 24462 122 24463
mp 24460 24464 3095
mp 24382 24459 24465
mp 24351 24378 24466
mp 24240 24347 24467
mp 24235 3095 24468
intro 24469
= 787 137
imp 24471 89
all 24472
imp 24473 89
spec 24472 1 3095
= 2235 7888
= 8178 8150
= 785 137
imp 24477 24478
+ 1 22772
= 24480 13
= 22772 5
imp 24481 24482
all 24483
spec 46 621 3095
spec 24484 122 24485
spec 24479 137 24486
= 786 1
+ 8595 621
+ 8597 785
= 24490 1
* 385 25
* 784 145
= 24493 1
= 24493 787
refl 24492
law 24496
subst 24495 25 5 3095 24497
subst 24494 618 7888 3095 24498
= 1 24493
* 784 123
+ 8597 787
= 24501 24502
* 1205 8
+ 2276 2278
= 24504 24505
all 24506
spec 74 385 3095
spec 24507 17 24508
spec 24503 1 24509
subst 24500 24492 24489 24510 24497
subst 24491 24492 7888 24499 24511
= 786 8178
= 1 8597
refl 8595
law 24515
subst 24514 8595 137 3095 24516
refl 2235
law 24518
subst 24513 137 8595 24517 24519
subst 24488 24489 7888 24512 24520
mp 24476 24487 24521
mp 24232 24475 24522
intro 24523
mp 24474 3095 24524
intro 24525
gen 24526
mp 117 3095 24527
intro 24528
dne 24529
mp 24235 3095 24530
intro 24531
mp 210 24470 24532
intro 24533
dne 24534
mp 24235 3095 24535
intro 24536
gen 24537
mp 24231 3095 24538
intro 24539
dne 24540
mp 24198 3095 24541
intro 24542
gen 24543
mp 539 3095 24544
intro 24545
dne 24546
intro 24547
intro 24548
gen 24549
gen 24550
gen 24551
mp 553 24228 24552
intro 24553
spec 224 1 3095
spec 223 0 24555
mp 534 24556 3095
mp 107 24557 16096
intro 24558
gen 24559
mp 536 24554 24560
intro 24561
spec 9495 1 3095
subst 238 5 516 3095 7127
= 19067 1
= 19070 1
+ 1 55
= 19073 8
refl 24567
law 24569
subst 24568 55 1 7512 24570
= 19070 7686
refl 19086
law 24573
subst 24572 55 1 7512 24574
subst 24566 24567 516 24571 24575
spec 19087 1 19088
subst 24565 19086 516 24576 24577
= 899 64
subst 24579 226 8498 8514 21436
subst 21356 19085 516 24578 24580
subst 21356 516 5 24564 24581
mp 521 24563 24582
intro 24583
mp 9497 3095 24584
intro 24585
gen 24586
mp 519 3095 24587
intro 24588
dne 24589
intro 24590
mp 525 3095 24591
spec 2017 1 3095
subst 21434 499 5 3095 21436
subst 428 499 516 24581 24594
mp 517 24593 24595
intro 24596
mp 2019 3095 24597
intro 24598
gen 24599
mp 523 3095 24600
intro 24601
dne 24602
intro 24603
mp 526 24592 24604
intro 24605
gen 24606
mp 530 24562 24607
intro 24608
spec 223 51 24555
spec 486 51 16316
mp 508 3095 3095
intro 24612
intro 24613
mp 510 3095 24614
intro 24615
dne 24616
spec 289 51 3095
mp 494 24617 24618
mp 498 3095 3095
intro 24620
intro 24621
mp 506 24619 24622
intro 24623
dne 24624
mp 498 24611 24625
mp 19259 24610 24626
mp 283 24627 23813
intro 24628
intro 24629
gen 24630
gen 24631
mp 515 24609 24632
intro 24633
+ 7302 1
= 24635 2200
imp 24636 89
all 24637
imp 24638 89
= 8161 18
imp 24640 89
all 24641
imp 24642 89
imp 24643 14003
all 24644
spec 176 5 3095
spec 24645 1 24646
spec 174 51 24647
= 179 2200
imp 24649 89
all 24650
imp 24651 89
= 24635 178
imp 24653 89
all 24654
imp 24655 89
+ 7286 1
= 24657 291
imp 24658 89
all 24659
imp 24660 89
= 24657 5
imp 24662 89
all 24663
imp 24664 89
imp 9056 24665
imp 24661 24666
+ 14693 1
= 24668 17
imp 24669 89
all 24670
imp 24671 89
= 24668 5
imp 24673 89
all 24674
imp 24675 89
imp 118 24676
imp 24672 24677
all 24678
spec 135 2200 3095
spec 24679 6 24680
spec 24667 7544 24681
= 2200 6
imp 17029 24665
spec 120 2200 3095
spec 24684 6 24685
refl 6
law 24687
subst 18626 6 7495 17042 24688
subst 17029 7495 6 24689 17027
mp 24683 24686 24690
mp 24656 24682 24691
= 7 2200
imp 24693 89
all 24694
imp 24695 89
spec 19639 7544 19640
mp 183 24697 3095
= 203 7544
spec 20365 7544 20366
subst 7581 7544 279 7549 7597
subst 7580 279 7544 24701 7599
mp 24699 24700 24702
mp 24696 24698 24703
mp 24652 24692 24704
mp 24639 24648 24705
intro 24706
gen 24707
gen 24708
mp 488 24634 24709
intro 24710
= 314 137
imp 24712 89
imp 313 24713
imp 24714 89
imp 24715 89
all 24716
imp 24717 89
imp 24718 89
all 24719
imp 24720 89
imp 283 24721
spec 326 5 3095
spec 24722 1 24723
mp 283 24724 23813
imp 23909 89
imp 426 89
all 24727
imp 24728 89
imp 1372 24729
imp 24730 89
imp 21821 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
spec 24734 5 3095
imp 2898 328
= 19782 385
imp 24739 89
imp 420 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
imp 1372 24745
imp 24746 89
imp 24738 24747
imp 24748 89
imp 450 24749
imp 426 23984
all 24751
imp 24023 89
imp 313 24753
imp 24754 89
imp 24755 24010
all 24756
all 24757
spec 474 122 3095
spec 24758 17 24759
spec 24752 5 24760
spec 24750 1 24761
mp 318 24762 3095
mp 457 24737 24763
intro 24764
mp 24736 3095 24765
intro 24766
gen 24767
mp 320 3095 24768
intro 24769
dne 24770
mp 24726 3095 24771
intro 24772
gen 24773
mp 323 24725 24774
intro 24775
dne 24776
mp 483 3095 24777
intro 24778
imp 201 22040
+ 22093 1
= 24781 17
imp 24782 89
imp 362 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
imp 283 24788
imp 24789 89
imp 24780 24790
imp 24791 89
spec 481 0 3095
mp 24780 3095 22090
spec 19705 1 19706
mp 283 24795 3095
mp 6724 24796 23478
intro 24797
dne 24798
intro 24799
mp 24789 24794 24800
intro 24801
mp 24792 24793 24802
intro 24803
mp 483 3095 24804
intro 24805
mp 202 24779 24806
intro 24807
dne 24808
gen 24809
gen 24810
mp 485 24711 24811
intro 24812
imp 196 283
imp 18619 24814
spec 18556 203 18557
spec 24815 17 24816
spec 21726 1 21727
mp 107 24818 16096
mp 289 24817 24819
mp 313 3095 3095
intro 24821
intro 24822
mp 317 3095 24823
intro 24824
dne 24825
mp 313 24820 24826
mp 334 19707 24827
mp 19704 24828 19716
intro 24829
dne 24830
intro 24831
mp 440 3095 24832
spec 451 1 3095
mp 318 24834 3095
intro 24835
intro 24836
mp 454 24833 24837
intro 24838
intro 24839
gen 24840
gen 24841
gen 24842
gen 24843
mp 475 24813 24844
intro 24845
imp 23970 450
imp 24749 24847
imp 1372 24848
imp 23996 426
imp 23984 24850
imp 754 24851
all 24852
imp 24022 24755
imp 24010 24854
imp 334 24855
all 24856
all 24857
spec 463 122 3095
spec 24858 17 24859
spec 24853 5 24860
spec 24849 1 24861
mp 334 24862 22322
mp 457 24863 3095
mp 347 24864 3095
mp 315 3095 3095
intro 24866
intro 24867
mp 317 24865 24868
intro 24869
dne 24870
mp 315 3095 24871
intro 24872
= 1445 1
spec 3 1 3095
= 1445 13
= 445 8590
refl 69
law 24878
subst 24877 17 0 3095 24879
subst 19851 731 0 22663 24880
refl 314
law 24882
subst 24876 69 0 24881 24883
subst 24874 2 1 24875 24884
subst 24874 1 122 22333 24885
mp 315 3095 24886
intro 24887
mp 19690 24873 24888
intro 24889
dne 24890
intro 24891
intro 24892
gen 24893
gen 24894
gen 24895
gen 24896
mp 470 24846 24897
intro 24898
mp 454 3095 3095
intro 24900
intro 24901
mp 456 3095 24902
intro 24903
dne 24904
mp 334 24905 3095
= 1445 137
imp 24907 89
imp 12811 24908
imp 24909 89
+ 8543 1
= 24911 784
imp 24912 89
imp 1789 24913
imp 24914 89
imp 19725 89
imp 9349 24916
+ 411 5
= 24918 385
imp 24919 89
imp 758 24920
imp 24921 89
+ 8543 17
= 24923 784
imp 24924 89
imp 22360 24925
imp 24926 89
imp 22150 22189
imp 24927 24928
= 384 1205
imp 24930 89
all 24931
imp 24932 89
* 784 385
+ 24934 122
= 24935 1205
imp 24936 89
imp 24933 24937
imp 24938 89
imp 13663 23471
imp 24940 89
imp 22169 24941
imp 24939 24942
all 24943
* 1205 784
+ 24945 17
= 24946 1210
imp 24947 89
imp 2824 24948
imp 24949 89
= 784 5
imp 24951 429
imp 24952 89
imp 22186 24953
imp 24950 24954
all 24955
all 24956
spec 22209 122 22225
spec 24957 5 24958
spec 24944 1 24959
spec 24929 17 24960
mp 24922 24961 3095
mp 22129 24962 3095
mp 19725 3095 3095
intro 24964
intro 24965
mp 24917 24963 24966
intro 24967
dne 24968
subst 24915 5 17 24969 3095
intro 24970
mp 22129 24971 22241
mp 416 3095 24972
intro 24973
gen 24974
mp 22123 3095 24975
intro 24976
dne 24977
intro 24978
mp 22124 24979 22255
intro 24980
mp 12811 24981 22263
intro 24982
mp 1372 22276 3095
mp 22127 24983 24984
intro 24985
mp 447 3095 3095
intro 24987
intro 24988
mp 449 3095 24989
intro 24990
dne 24991
mp 447 24986 24992
intro 24993
mp 444 3095 3095
intro 24995
intro 24996
mp 449 3095 24997
intro 24998
dne 24999
mp 444 24994 25000
intro 25001
mp 450 25002 3095
mp 24910 3095 25003
intro 25004
gen 25005
mp 452 24906 25006
intro 25007
dne 25008
intro 25009
intro 25010
intro 25011
gen 25012
gen 25013
gen 25014
gen 25015
mp 464 24899 25016
intro 25017
imp 7335 89
all 25019
spec 284 137 3095
spec 21719 137 21720
mp 14059 25022 21730
intro 22239
intro 25024
mp 415 3095 25025
intro 25026
dne 25027
mp 410 25023 25028
mp 754 25021 25029
= 137 17
imp 427 89
imp 25031 25032
imp 25033 89
= 384 6
imp 25035 89
all 25036
imp 25037 89
* 203 137
+ 25039 122
= 25040 784
imp 25041 89
imp 25038 25042
imp 25043 89
* 203 17
+ 25045 5
= 25046 784
imp 25047 89
imp 183 25048
imp 25049 89
imp 12512 18484
imp 12375 25051
spec 224 137 3095
spec 25052 17 25053
+ 16070 17
= 25055 1205
+ 58 137
= 25057 1205
imp 25058 1376
imp 25056 25059
imp 19637 25060
= 384 291
imp 25062 89
all 25063
imp 25064 89
+ 17261 122
= 25066 1210
+ 17765 385
= 25068 1210
imp 25069 214
imp 25067 25070
imp 25065 25071
all 25072
= 2365 383
imp 25074 89
all 25075
imp 25076 89
+ 17114 137
= 25078 1686
= 1552 1686
imp 25080 214
imp 25079 25081
imp 25077 25082
all 25083
all 25084
= 392 2397
= 395 2397
imp 25087 214
imp 25086 25088
imp 390 25089
all 25090
all 25091
all 25092
all 25093
spec 404 784 3095
spec 25094 1 25095
spec 13743 5 25096
spec 25085 122 25097
spec 25073 17 25098
spec 25061 137 25099
mp 183 25100 3095
mp 25047 25101 3095
mp 25041 25102 3095
mp 19828 25054 25103
= 2365 178
imp 25105 89
all 25106
imp 25107 89
+ 13887 137
= 25109 1205
+ 58 17
= 25111 1205
imp 25112 12512
imp 25110 25113
imp 25108 25114
= 1234 291
imp 25116 89
all 25117
imp 25118 89
+ 17261 385
= 25120 1210
+ 17765 122
= 25122 1210
imp 25123 214
imp 25121 25124
imp 25119 25125
all 25126
= 4824 383
imp 25128 89
all 25129
imp 25130 89
+ 17114 784
= 25132 1686
imp 25133 25081
imp 25131 25134
all 25135
all 25136
spec 13743 122 25096
spec 25137 5 25138
spec 25127 137 25139
spec 25115 17 25140
mp 25038 25141 3095
mp 25041 25142 3095
mp 25047 25143 3095
mp 13997 25104 25144
mp 25031 3095 25145
+ 25039 5
= 25040 25147
= 8150 42
imp 25149 25031
spec 13665 5 13666
spec 25150 25039 25151
= 25109 1
= 25055 25111
subst 2790 137 17 25145 13627
refl 25046
law 25156
subst 25154 17 137 25155 25157
= 1 25055
subst 25159 25046 784 3095 25157
subst 10545 25046 25147 25158 25160
subst 25153 784 25147 25161 3095
mp 25148 25152 25162
mp 427 25146 25163
intro 25164
intro 25165
mp 25047 3095 3095
intro 25167
intro 25168
mp 25049 3095 25169
intro 25170
dne 25171
mp 25047 25166 25172
intro 25173
mp 183 3095 3095
intro 25175
intro 25176
mp 25049 3095 25177
intro 25178
dne 25179
mp 183 25174 25180
intro 25181
+ 2139 17
= 25183 1205
imp 25184 89
imp 9056 25185
imp 25186 89
subst 25187 385 203 3095 3095
mp 25050 25182 25188
intro 25189
mp 25041 3095 3095
intro 25191
intro 25192
mp 25043 3095 25193
intro 25194
dne 25195
mp 25041 25190 25196
intro 25197
mp 25038 3095 3095
intro 25199
intro 25200
mp 25043 3095 25201
intro 25202
dne 25203
mp 25038 25198 25204
intro 25205
+ 7085 137
= 25207 1205
imp 25208 89
imp 6834 25209
imp 25210 89
subst 25211 385 203 3095 3095
mp 25044 25206 25212
mp 25034 3095 25213
intro 25214
gen 25215
mp 25020 25030 25216
intro 25217
dne 25218
intro 25219
intro 25220
gen 25221
gen 25222
gen 25223
gen 25224
gen 25225
gen 25226
mp 439 25018 25227
intro 25228
s 13669
+ 25230 1
= 25231 13669
imp 25232 89
all 25233
imp 25234 89
spec 191 392 3095
+ 13687 1
= 25237 13669
imp 25238 89
all 25239
imp 25240 89
= 25231 13687
imp 25242 89
all 25243
imp 25244 89
+ 9225 385
s 25246
+ 25247 1
+ 19545 137
= 25248 25249
imp 25250 89
all 25251
imp 25252 89
+ 25249 1
= 25254 5
imp 25255 89
all 25256
imp 25257 89
= 25248 5
imp 25259 89
all 25260
imp 25261 89
imp 25258 25262
imp 25253 25263
* 3491 137
+ 25265 784
s 25266
+ 25267 1
= 25268 17
imp 25269 89
all 25270
imp 25271 89
= 25268 5
imp 25273 89
all 25274
imp 25275 89
imp 118 25276
imp 25272 25277
all 25278
s 392
spec 135 25280 3095
spec 25279 395 25281
spec 25264 392 25282
+ 8847 386
+ 25284 1
= 25285 13687
imp 25286 89
all 25287
imp 25288 89
= 25231 25284
imp 25290 89
all 25291
imp 25292 89
+ 9225 1233
= 25248 25294
imp 25295 89
all 25296
imp 25297 89
+ 25294 1
= 25299 5
imp 25300 89
all 25301
imp 25302 89
imp 25303 25262
imp 25298 25304
+ 391 383
spec 25279 25306 25281
spec 25305 395 25307
+ 8847 383
+ 25309 1
= 25310 25284
imp 25311 89
all 25312
imp 25313 89
= 25231 25309
imp 25315 89
all 25316
imp 25317 89
+ 9225 386
= 25248 25319
imp 25320 89
all 25321
imp 25322 89
+ 25319 1
= 25324 5
imp 25325 89
all 25326
imp 25327 89
imp 25328 25262
imp 25323 25329
+ 391 291
spec 25279 25331 25281
spec 25330 25306 25332
= 25280 25331
= 25230 1
imp 25335 25262
spec 120 25280 3095
spec 25336 25331 25337
= 1 25309
addS 391 122
law 25340
refl 25331
law 25342
subst 25339 25331 25280 25341 25343
mp 25334 25338 25344
mp 25318 25333 25345
= 19533 8847
imp 25347 89
all 25348
imp 25349 89
+ 9225 1
= 25351 9225
imp 25352 89
all 25353
imp 25354 89
+ 9225 5
= 25324 25356
imp 25357 89
all 25358
imp 25359 89
imp 6834 25360
imp 25355 25361
+ 25265 1
= 25363 25265
imp 25364 89
all 25365
imp 25366 89
+ 25265 17
+ 25368 1
+ 25265 5
= 25369 25370
imp 25371 89
all 25372
imp 25373 89
imp 118 25374
imp 25367 25375
all 25376
+ 10618 1
= 25378 122
imp 25379 89
all 25380
imp 25381 89
+ 10618 17
+ 25383 1
= 25384 145
imp 25385 89
all 25386
imp 25387 89
imp 118 25388
imp 25382 25389
all 25390
all 25391
spec 154 391 3095
spec 25392 391 25393
spec 25377 291 25394
spec 25362 383 25395
spec 102 391 3095
mp 25350 25396 25397
mp 390 25398 3095
mp 25314 25346 25399
mp 25293 25308 25400
+ 2112 1
= 25402 13687
imp 25403 89
all 25404
imp 25405 89
= 25285 2112
imp 25407 89
all 25408
imp 25409 89
= 25299 19545
imp 25411 89
all 25412
imp 25413 89
= 19546 5
imp 25415 89
all 25416
imp 25417 89
imp 25418 25303
imp 25414 25419
+ 25265 3491
+ 25421 1
= 25422 17
imp 25423 89
all 25424
imp 25425 89
= 25422 5
imp 25427 89
all 25428
imp 25429 89
imp 118 25430
imp 25426 25431
all 25432
spec 135 25306 3095
spec 25433 394 25434
spec 25420 395 25435
* 386 178
+ 25437 1
= 25438 2112
imp 25439 89
all 25440
imp 25441 89
= 25285 25437
imp 25443 89
all 25444
imp 25445 89
* 1233 291
= 25299 25447
imp 25448 89
all 25449
imp 25450 89
+ 25447 1
= 25452 5
imp 25453 89
all 25454
imp 25455 89
imp 25456 25303
imp 25451 25457
* 383 6
spec 25433 25459 25434
spec 25458 394 25460
= 25306 25459
= 25284 1
imp 25463 25303
spec 120 25306 3095
spec 25464 25459 25465
= 1 25437
mulS 383 5
law 25468
refl 25459
law 25470
subst 25467 25459 25306 25469 25471
mp 25462 25466 25472
mp 25446 25461 25473
= 25452 2366
imp 25475 89
all 25476
imp 25477 89
imp 9056 25478
imp 9224 25479
= 4824 3491
imp 25481 89
all 25482
imp 25483 89
= 20683 3492
imp 25485 89
all 25486
imp 25487 89
imp 118 25488
imp 25484 25489
all 25490
= 1745 122
imp 25492 89
all 25493
imp 25494 89
* 1744 17
+ 25496 1
= 25497 158
imp 25498 89
all 25499
imp 25500 89
imp 118 25501
imp 25495 25502
all 25503
all 25504
spec 167 383 3095
spec 25505 383 25506
spec 25491 6 25507
spec 25480 1 25508
mp 9220 25509 9258
mp 196 25510 3095
mp 25442 25474 25511
mp 25410 25436 25512
= 395 395
spec 25404 17 3095
mp 25514 25515 13801
intro 25516
mp 25406 25513 25517
mp 25289 25401 25518
mp 25245 25283 25519
= 395 392
= 13687 1
imp 25522 25258
spec 120 395 3095
spec 25523 392 25524
= 1 13669
refl 392
law 25527
subst 25526 392 385 3095 25528
subst 25522 385 392 25529 3095
mp 25521 25525 25530
mp 25241 25520 25531
mp 25235 25236 25532
intro 25533
mp 196 25534 20971
intro 25535
dne 25536
intro 25537
intro 25538
intro 25539
gen 25540
gen 25541
gen 25542
gen 25543
gen 25544
gen 25545
mp 405 25229 25546
intro 25547
mp 214 20151 24457
spec 23864 1 23865
mp 114 25550 4364
mp 118 3095 25551
intro 25552
mp 1047 25549 25553
intro 25554
gen 25555
gen 25556
mp 382 25548 25557
intro 25558
imp 347 89
all 25560
imp 25561 89
imp 23970 89
all 25563
imp 25564 89
spec 25563 1 3095
imp 450 23970
imp 426 23996
all 25568
imp 24755 24022
all 25570
all 25571
spec 351 122 3095
spec 25572 17 25573
spec 25569 5 25574
spec 25567 1 25575
mp 318 25576 3095
mp 347 25566 25577
intro 25578
mp 25565 3095 25579
intro 25580
gen 25581
mp 320 3095 25582
intro 25583
dne 25584
mp 25562 3095 25585
intro 25586
gen 25587
mp 323 24725 25588
intro 25589
dne 25590
mp 377 3095 25591
intro 25592
= 5 5
imp 201 25594
+ 59 17
= 25596 17
imp 25597 89
all 25598
imp 25599 89
imp 25600 89
imp 196 25601
imp 25602 89
imp 283 25603
imp 25604 89
imp 25595 25605
imp 25606 89
spec 375 5 3095
intro 7127
mp 25595 3095 25609
mp 25604 25610 24800
intro 25611
mp 25607 25608 25612
intro 25613
mp 377 3095 25614
intro 25615
mp 202 25593 25616
intro 25617
dne 25618
gen 25619
gen 25620
mp 379 25559 25621
intro 25622
mp 330 3095 24832
mp 313 3095 24826
spec 338 5 3095
mp 317 3095 24868
intro 25627
dne 25628
mp 315 25626 25629
intro 25630
mp 340 25625 25631
intro 25632
intro 25633
mp 344 25624 25634
intro 25635
intro 25636
gen 25637
gen 25638
gen 25639
gen 25640
mp 352 25623 25641
intro 25642
imp 23903 89
all 25644
imp 25645 89
imp 23915 89
all 25647
imp 25648 89
= 7 178
imp 25650 89
all 25651
imp 25652 89
+ 17765 5
= 25654 137
imp 25655 89
all 25656
imp 25657 89
imp 25658 89
imp 25653 25659
imp 25660 89
imp 25661 89
all 25662
spec 308 1 3095
spec 307 17 25664
+ 17114 1
= 25666 385
imp 25667 89
imp 16114 25668
imp 25669 89
imp 25670 89
all 25671
imp 25672 89
imp 25673 89
all 25674
imp 25675 89
+ 391 1
= 25677 784
imp 25678 89
imp 16197 25679
imp 25680 89
imp 25681 89
all 25682
imp 25683 89
imp 25684 89
all 25685
imp 25686 89
spec 25685 1 3095
imp 1551 25656
imp 25689 89
spec 25671 5 3095
mp 25655 13845 3095
intro 25692
mp 25690 25691 25693
intro 25694
mp 25673 25688 25695
intro 25696
mp 25687 3095 25697
intro 25698
gen 25699
mp 25657 3095 25700
intro 25701
dne 25702
intro 25703
mp 25658 3095 3095
intro 25705
intro 25706
mp 25660 3095 25707
intro 25708
dne 25709
mp 25658 25704 25710
intro 25711
mp 25653 3095 3095
intro 25713
intro 25714
mp 25660 3095 25715
intro 25716
dne 25717
mp 25653 25712 25718
intro 25719
mp 25661 25720 3095
mp 25676 3095 25721
intro 25722
gen 25723
mp 25663 25665 25724
intro 25725
dne 25726
subst 25649 203 5 7478 25727
mp 25646 3095 25728
intro 25729
gen 25730
mp 206 7444 25731
intro 25732
dne 25733
intro 25734
gen 25735
gen 25736
mp 327 25643 25737
intro 25738
= 297 178
imp 25740 89
all 25741
imp 25742 89
imp 25743 89
imp 295 25744
imp 25745 89
imp 25746 89
all 25747
imp 25748 89
imp 307 25749
all 25750
= 25654 0
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
imp 25653 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
ind 307
+ 58 0
= 25763 0
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
imp 289 25768
imp 25769 89
spec 25759 0 3095
+ 7473 0
= 25772 0
spec 25765 0 3095
* 6 0
+ 25775 0
= 25776 1
mul0 203
law 25778
add0 7473
law 25780
subst 25777 7473 0 25779 25781
mp 25773 25774 25782
intro 25783
mp 25767 18548 25784
intro 25785
mp 25770 25771 25786
intro 25787
mp 25761 25762 25788
+ 394 5
= 25790 291
imp 25791 89
all 25792
imp 25793 89
imp 25794 89
imp 16114 25795
imp 25796 89
imp 25797 89
all 25798
imp 25799 89
mp 301 3095 3095
intro 25801
intro 25802
mp 303 3095 25803
intro 25804
dne 25805
+ 13671 5
= 25807 383
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
imp 16197 25812
imp 25813 89
imp 25814 89
all 25815
imp 25816 89
= 6 291
imp 25818 89
= 10174 383
imp 25820 89
all 25821
imp 25822 89
+ 394 178
= 25824 291
imp 25825 89
all 25826
imp 25827 89
imp 25828 89
imp 25823 25829
imp 25830 89
spec 25815 6 3095
imp 17026 89
imp 25833 20840
imp 9056 25834
spec 220 6 3095
spec 25835 291 25836
mp 12832 25837 3095
mp 25819 25838 3095
mp 25823 3095 25839
+ 296 6
= 25841 178
spec 25826 1 3095
+ 391 178
= 25844 1
s 297
s 13657
= 25847 203
refl 25846
law 25849
subst 25848 297 17 3095 25850
addS 296 5
law 25852
subst 25845 25846 178 25851 25853
mp 25842 25843 25854
intro 25855
mp 25828 25840 25856
intro 25857
mp 25831 25832 25858
intro 25859
mp 25817 3095 25860
intro 25861
+ 394 0
= 25863 291
imp 25864 89
all 25865
imp 25866 89
imp 25867 89
imp 14063 25868
imp 25869 89
spec 25815 0 3095
spec 289 122 3095
mp 14063 3095 25872
* 291 203
+ 25874 0
= 25875 178
spec 25865 203 3095
+ 25459 0
= 25878 1
+ 296 291
= 25306 1
+ 64 1
+ 64 178
= 25882 25883
= 1 383
subst 18626 6 291 3095 24688
refl 291
law 25887
subst 25885 291 6 25886 25888
+ 58 6
refl 25890
law 25891
subst 25884 6 291 25889 25892
subst 25881 25841 178 25854 25893
mulS 291 1
law 25895
add0 25874
law 25897
subst 25879 25874 25880 25896 25898
subst 25879 25880 178 25894 25899
mp 25876 25877 25900
intro 25901
mp 25867 25873 25902
intro 25903
mp 25870 25871 25904
intro 25905
mp 25817 3095 25906
intro 25907
mp 25819 25862 25908
intro 25909
dne 25910
mp 25817 3095 25911
intro 25912
gen 25913
mp 300 25806 25914
intro 25915
dne 25916
intro 25917
mp 303 3095 13829
intro 25919
dne 25920
mp 295 25918 25921
mp 25800 3095 25922
intro 25923
gen 25924
mp 306 3095 25925
intro 25926
dne 25927
intro 25928
gen 25929
mp 25751 25789 25930
gen 25931
mp 309 25739 25932
intro 25933
gen 24819
mp 290 25934 25935
intro 25936
spec 208 1 3095
mp 202 25938 24798
intro 25939
gen 25940
mp 285 25937 25941
intro 25942
imp 548 428
imp 428 548
imp 25945 89
imp 25944 25946
imp 25947 89
imp 259 25948
imp 2635 25949
spec 271 5 3095
spec 25950 1 25951
mp 244 25952 3095
mp 259 25953 3095
mp 264 3095 3095
intro 25955
intro 25956
mp 267 25954 25957
intro 25958
dne 25959
mp 263 25960 3095
mp 114 3095 25961
intro 25962
intro 25963
intro 25964
intro 25965
gen 25966
gen 25967
mp 278 25943 25968
intro 25969
intro 19441
intro 25971
mp 243 3095 25972
intro 25973
dne 25974
mp 231 20716 25975
mp 20715 25976 20718
intro 25977
mp 1005 20733 25978
intro 25979
mp 264 3095 25980
spec 92 5 3095
subst 548 5 1 3095 25982
intro 25983
mp 265 25981 25984
intro 25985
intro 25986
intro 25987
gen 25988
gen 25989
mp 272 25970 25990
intro 25991
spec 9065 1 9066
spec 16090 5 25993
spec 10440 1 10441
mp 118 25995 3095
mp 197 25996 3095
mp 196 25994 25997
mp 214 25998 3095
mp 10922 10923 25999
intro 26000
dne 26001
intro 26002
intro 26003
gen 26004
gen 26005
mp 225 25992 26006
intro 26007
mp 202 25938 3095
spec 1018 1 3095
+ 383 5
= 26011 1
= 1 143
refl 145
law 26014
subst 26013 145 17 3095 26015
subst 329 17 145 26016 7470
= 26011 138
+ 51 7305
+ 122 203
+ 137 6
= 1 26021
= 26021 1
+ 122 279
+ 137 7495
= 26025 1
+ 51 123
+ 51 8160
= 26028 279
spec 8151 1 8152
refl 26027
law 26031
subst 26029 123 7305 26030 26032
+ 137 279
+ 51 138
= 26034 26035
spec 14919 51 14920
spec 26036 1 26037
subst 26026 26027 26019 26033 26038
= 26021 138
refl 26020
law 26041
subst 26040 203 279 7599 26042
subst 26023 26024 26019 26039 26043
subst 26022 26020 26019 26044 26042
+ 15268 1
+ 14670 5
= 26047 1
+ 14670 1
= 26049 26035
spec 7556 122 7557
spec 26050 1 26051
subst 26048 26027 26019 26033 26052
= 26011 13
refl 406
law 26055
subst 26054 291 15268 15490 26056
subst 26012 26046 26019 26053 26057
subst 26012 26019 26020 26045 26058
subst 26018 203 5 7478 26059
subst 26012 145 17 26017 26060
mp 16085 26010 26061
intro 26062
mp 1020 3095 26063
intro 26064
gen 26065
mp 206 26009 26066
intro 26067
dne 26068
mp 16088 3095 26069
intro 26070
= 122 123
subst 26072 0 1 23478 23484
subst 9349 25 5 3095 26073
mp 37 3095 26074
intro 26075
dne 26076
mp 16088 3095 26077
intro 26078
mp 202 26071 26079
intro 26080
dne 26081
mp 16088 3095 26082
intro 26083
gen 26084
mp 117 3095 26085
intro 26086
dne 26087
intro 26088
intro 26089
gen 26090
gen 26091
mp 221 26008 26092
intro 26093
= 8 178
imp 26095 89
all 26096
imp 26097 89
imp 948 26098
all 26099
imp 216 26100
all 26101
imp 107 89
imp 26103 534
all 26104
ind 216
mp 107 3095 16096
intro 26107
dne 26108
intro 26109
gen 26110
mp 26105 26106 26111
= 25 291
imp 26113 89
all 26114
imp 26115 89
spec 185 1 3095
spec 184 17 26117
spec 19843 1 3095
imp 1600 25038
spec 185 17 3095
spec 26120 1 26121
mp 131 26122 3095
subst 1806 203 5 7478 26123
mp 16088 3095 26124
intro 26125
mp 1323 26119 26126
mp 1319 26118 26127
subst 18579 203 5 7478 26128
mp 26116 3095 26129
intro 26130
gen 26131
mp 206 26009 26132
intro 26133
dne 26134
mp 26098 3095 26135
intro 26136
spec 107 6 3095
subst 18508 0 1 23478 26138
mp 26098 3095 26139
intro 26140
mp 202 26137 26141
intro 26142
dne 26143
intro 26144
gen 26145
intro 26146
gen 26147
mp 26102 26112 26148
mp 217 26094 26149
intro 26150
= 203 0
imp 26152 89
= 6 203
imp 26154 89
all 26155
imp 26156 89
imp 26153 26157
imp 208 26158
all 26159
imp 22040 89
= 0 203
imp 26162 89
all 26163
imp 26164 89
imp 26161 26165
ind 208
mp 22040 3095 6744
intro 26168
dne 26169
intro 26170
mp 26166 26167 26171
= 203 203
spec 26155 1 3095
refl 203
law 26175
mp 26173 26174 26176
intro 26177
intro 26178
intro 26179
gen 26180
mp 26160 26172 26181
mp 209 26151 26182
intro 26183
mp 196 25994 3095
spec 120 1 3095
spec 119 5 26186
mp 253 26187 22636
mp 214 26185 26188
mp 10922 10923 26189
intro 26190
intro 26191
gen 26192
gen 26193
mp 200 26184 26194
intro 26195
nz 1
law 26197
+ 5 203
= 26199 7585
+ 1 6
= 26201 7583
= 6 0
imp 26202 26203
+ 1 178
= 26205 13
= 178 5
imp 26206 26207
all 26208
spec 46 203 3095
spec 26209 0 26210
spec 26204 5 26211
+ 17 6
= 26213 1
subst 17011 5 7585 23576 3095
+ 17 7495
= 26216 1
spec 19028 1 19029
subst 26217 7554 17008 17018 26218
= 26213 25
refl 26199
law 26221
subst 26220 203 279 7599 26222
subst 26214 15944 17008 26219 26223
subst 26214 17008 7 17047 26224
subst 26214 7 7585 26215 26225
mp 26200 26212 26226
mp 26152 26198 26227
mp 89 3095 26228
intro 26229
gen 26230
mp 189 3095 26231
intro 26232
dne 26233
intro 26234
gen 26235
mp 192 26196 26236
intro 26237
spec 19635 1 3095
+ 291 5
= 26240 203
subst 238 5 25 23457 7127
= 26240 1
+ 51 42
s 25
s 145
= 1 26246
= 26246 1
+ 42 51
+ 679 51
= 26250 1
+ 1 2728
spec 15945 17 15947
+ 1 7302
+ 5 7286
= 26255 8
refl 26254
law 26257
subst 26256 7302 2728 7308 26258
= 23267 14767
spec 22 17 14477
spec 26260 51 26261
subst 26251 26254 26252 26259 26262
subst 26251 26252 26244 26253 26263
s 42
= 1 26250
+ 42 0
s 26267
+ 679 0
s 26269
= 26270 203
add0 42
law 26272
refl 26268
law 26274
subst 26271 26267 42 26273 26275
addS 42 0
law 26277
subst 26251 26268 26265 26276 26278
refl 26249
law 26280
subst 26266 26249 26265 26279 26281
= 26246 203
refl 26245
law 26284
subst 26283 25 42 22854 26285
subst 26248 26265 26249 26282 26286
subst 26248 26249 26244 26264 26287
subst 26247 26245 26244 26288 26285
+ 15268 5
= 26290 1
+ 51 145
= 26292 279
refl 17020
law 26294
subst 26293 25 42 22854 26295
= 26046 26027
spec 7556 17 7557
spec 26297 1 26298
subst 26291 17020 26244 26296 26299
= 26240 13
refl 179
law 26302
subst 26301 178 2728 7327 26303
subst 26243 17019 26244 26300 26304
subst 26243 26244 26245 26289 26305
subst 26241 25 5 26242 26306
mp 180 26239 26307
intro 26308
mp 19637 3095 26309
intro 26310
gen 26311
mp 117 3095 26312
intro 26313
dne 26314
intro 26315
gen 26316
gen 26317
mp 186 26238 26318
intro 26319
spec 140 1 3095
+ 123 5
= 26322 18
= 8161 123
= 8160 122
imp 26324 26325
= 12299 8
= 7848 5
imp 26327 26328
all 26329
spec 40 123 3095
spec 26330 17 26331
spec 26326 5 26332
+ 8160 17
= 26334 1
+ 1 679
+ 143 5
= 1 26337
= 26337 1
+ 617 5
= 26340 1
+ 5 7305
spec 32 122 14785
+ 17 8160
= 26344 25
refl 14767
law 26346
subst 26345 123 7305 26030 26347
+ 17 138
= 23276 26349
spec 14441 122 14442
spec 26350 1 26351
subst 26341 14767 26342 26348 26352
subst 26341 26342 26336 26343 26353
= 26337 13
refl 169
law 26356
subst 26355 145 679 23137 26357
subst 26339 23267 26336 26354 26358
subst 26338 169 26336 26359 26357
+ 7305 5
+ 23184 17
= 26362 1
+ 1 145
+ 5 143
= 26365 8
refl 26364
law 26367
subst 26366 145 679 23137 26368
+ 23184 1
= 26370 8139
spec 22 122 14477
spec 26371 5 26372
subst 26363 26364 26336 26369 26373
= 26334 42
refl 26322
law 26376
subst 26375 123 7305 26030 26377
subst 26335 26361 26336 26374 26378
subst 26335 26336 169 26360 26379
subst 26335 169 18 3095 26380
mp 26323 26333 26381
mp 124 26321 26382
intro 26383
mp 142 3095 26384
intro 26385
gen 26386
mp 172 3095 26387
intro 26388
dne 26389
intro 26390
gen 26391
gen 26392
gen 26393
mp 177 26320 26394
intro 26395
= 20587 156
imp 26397 89
all 26398
imp 26399 89
= 20599 8531
imp 26401 89
all 26402
imp 26403 89
+ 8592 572
+ 8531 26405
= 26406 156
spec 26402 26405 3095
+ 8701 64
+ 8541 26409
= 26410 2139
= 1 14331
refl 1475
law 26413
subst 26412 1475 137 3095 26414
subst 2790 137 1475 26415 13627
* 14331 5
+ 8701 26417
+ 8541 26418
* 14331 1
= 26419 26420
= 1 8160
refl 123
law 26423
subst 26422 123 17 3095 26424
subst 329 17 123 26425 7470
= 26419 1
+ 8592 1971
+ 7085 26428
+ 64 26429
* 1475 123
* 14331 8160
= 1 26432
= 26432 1
* 23191 7305
+ 17 784
* 26436 23184
= 26437 1
+ 64 8592
+ 7085 1971
+ 26439 26440
+ 8772 8701
+ 2032 9867
+ 26442 26443
= 26444 1
+ 8592 26440
+ 64 26446
+ 8701 26443
+ 8772 26448
= 26449 15154
+ 8701 8134
+ 2032 16467
= 26451 26452
spec 17458 7085 17459
spec 26453 1971 26454
refl 26447
law 26456
subst 26450 26446 26429 26455 26457
+ 26442 1
+ 8772 16467
= 26459 26460
spec 15259 8592 15260
spec 26461 26440 26462
subst 26445 26447 26430 26458 26463
* 5 7305
* 385 7305
+ 26465 26466
* 17 23184
* 784 23184
+ 26468 26469
= 26470 1
+ 26439 26466
+ 26442 26469
= 26473 26459
= 26469 1
+ 621 8531
+ 785 8541
= 26477 1
+ 7085 8531
+ 2032 8541
= 26480 8134
spec 8172 122 8173
refl 26479
law 26483
subst 26481 8531 1971 26482 26484
+ 1 8541
= 26477 26486
refl 26476
law 26488
subst 26487 621 7085 8174 26489
subst 26478 26479 26440 26485 26490
* 784 8
+ 785 787
= 26492 26493
spec 24507 1 24508
spec 26494 122 26495
subst 26475 26476 26440 26491 26496
refl 26472
law 26498
subst 26474 26466 26440 26497 26499
+ 1 26469
= 26470 26501
= 26468 1
+ 59 8592
+ 69 8701
= 26505 17296
refl 26504
law 26507
subst 26506 59 64 16523 26508
spec 14544 1 14545
spec 72 122 26510
subst 26503 26504 26439 26509 26511
refl 26467
law 26513
subst 26502 26465 26439 26512 26514
subst 26471 26472 26441 26500 26515
* 26436 1
+ 70 787
= 26517 26518
* 145 1
+ 335 59
= 26520 26521
all 26522
spec 80 5 3095
spec 26523 385 26524
spec 26519 7305 26525
subst 26438 26467 26441 26516 26526
subst 26438 26441 26430 26464 26527
* 23191 123
* 26436 8160
= 26530 26517
refl 26529
law 26532
subst 26531 123 7305 26030 26533
* 1 8160
= 26432 26535
spec 14632 5 14633
refl 26431
law 26538
subst 26536 1475 23191 26537 26539
subst 26434 26529 26435 26534 26540
subst 26434 26435 26430 26528 26541
subst 26433 26431 26430 26542 26539
+ 7085 8592
+ 64 26544
+ 1971 26545
+ 2032 8701
+ 8772 26547
+ 9867 26548
= 26549 1
+ 1971 26544
+ 64 26551
+ 9867 26547
+ 8772 26553
= 26554 15154
= 26553 1
+ 1971 8592
+ 7085 26557
+ 9867 8701
+ 2032 26559
= 26560 8134
+ 9867 1
+ 1 9867
= 26562 26563
spec 15 1971 3095
spec 26564 8592 26565
refl 26558
law 26567
subst 26561 26557 26428 26566 26568
+ 9867 8134
+ 2032 26562
= 26570 26571
+ 9901 8
+ 9901 1
+ 5 26574
= 26573 26575
all 26576
spec 34 1971 3095
spec 26577 7085 26578
spec 26572 8592 26579
subst 26556 26558 26429 26569 26580
refl 26552
law 26582
subst 26555 26551 26429 26581 26583
+ 9867 15154
+ 8772 26562
= 26585 26586
spec 26577 64 26578
spec 26587 26544 26588
subst 26550 26552 26430 26584 26589
* 1475 1
+ 8592 26591
+ 1971 26592
+ 9867 26418
= 26594 26562
= 26418 1
+ 64 7085
+ 8592 26597
+ 8772 2032
+ 8701 26599
= 26600 1
+ 8592 7085
+ 64 26602
+ 8701 2032
+ 8772 26604
= 26605 15154
spec 17297 7085 17298
refl 26603
law 26608
subst 26606 26602 26544 26607 26609
+ 8701 15154
= 26611 26460
spec 17458 64 17459
spec 26612 7085 26613
subst 26601 26603 26545 26610 26614
= 26418 16467
= 26417 1
* 23191 1
* 26436 5
= 26619 1
+ 59 621
+ 69 785
= 26622 1
+ 64 621
+ 8772 785
= 26625 15154
refl 26624
law 26627
subst 26626 621 7085 8174 26628
= 26622 8178
refl 26621
law 26631
subst 26630 59 64 16523 26632
subst 26623 26624 26597 26629 26633
spec 26519 1 26525
subst 26620 26621 26597 26634 26635
= 26417 64
refl 26591
law 26638
subst 26637 1475 23191 26537 26639
subst 26617 26618 26597 26636 26640
refl 26592
law 26642
subst 26616 26591 26597 26641 26643
subst 26596 26598 26545 26615 26644
refl 26593
law 26646
subst 26595 26592 26545 26645 26647
+ 1 26418
= 26419 26649
+ 8531 26592
refl 26651
law 26652
subst 26650 8531 1971 26482 26653
subst 26427 26593 26546 26648 26654
subst 26427 26546 26430 26590 26655
subst 26427 26430 26431 26543 26656
subst 26421 123 17 26426 26657
subst 26411 1475 137 26416 26658
mp 26407 26408 26659
intro 26660
mp 26404 3095 26661
intro 26662
gen 26663
mp 126 3095 26664
intro 26665
dne 26666
mp 26400 3095 26667
intro 26668
gen 26669
mp 141 3095 26670
intro 26671
dne 26672
intro 26673
intro 26674
gen 26675
gen 26676
gen 26677
gen 26678
mp 168 26396 26679
intro 26680
+ 8088 1
= 26682 143
imp 26683 89
all 26684
imp 26685 89
+ 8098 1
= 26687 8088
imp 26688 89
all 26689
imp 26690 89
+ 8088 8
= 26692 143
spec 26689 8 3095
+ 8098 18
= 26695 7305
= 26695 23380
= 26695 1
+ 5 8273
+ 1 26699
+ 1475 123
+ 14331 8160
= 1 26702
= 26702 1
+ 23191 7305
+ 26436 23184
= 26706 1
+ 1 8273
+ 5 26708
spec 32 8273 14785
+ 385 7305
+ 5 26711
+ 784 23184
+ 17 26713
= 26714 25
= 26713 1
+ 1 8088
+ 5 8098
= 26718 8
spec 14632 122 14633
refl 26717
law 26721
subst 26719 8088 8273 26720 26722
+ 1205 8
+ 5 9043
= 26724 26725
all 26726
spec 34 385 3095
spec 26727 1 26728
spec 22812 122 26729
subst 26716 26717 26708 26723 26730
refl 26712
law 26732
subst 26715 26711 26708 26731 26733
+ 26436 1
+ 17 12371
= 26735 26736
spec 14441 385 14442
spec 26737 7305 26738
subst 26707 26712 26709 26734 26739
subst 26707 26709 26700 26710 26740
+ 23191 123
+ 26436 8160
= 26743 26735
refl 26742
law 26745
subst 26744 123 7305 26030 26746
+ 1 8160
= 26702 26748
refl 26701
law 26750
subst 26749 1475 23191 26537 26751
subst 26704 26742 26705 26747 26752
subst 26704 26705 26700 26741 26753
subst 26703 26701 26700 26754 26751
+ 8273 13
+ 23701 14486
= 26757 1
+ 1 23191
+ 122 26759
+ 5 26436
+ 137 26761
= 26762 1
+ 122 23191
+ 1 26764
+ 137 26436
+ 5 26766
= 26767 8
+ 137 25
= 26769 26349
spec 14919 5 14920
spec 26770 385 26771
refl 26765
law 26773
subst 26768 26764 26699 26772 26774
spec 8140 23191 14927
subst 26763 26765 26700 26775 26776
+ 385 13
+ 122 26778
+ 784 14486
+ 137 26780
= 26781 138
= 26780 1
+ 1 1475
+ 5 14331
= 26785 8
refl 26784
law 26787
subst 26786 1475 23191 26537 26788
spec 22812 5 26729
subst 26783 26784 26759 26789 26790
refl 26779
law 26792
subst 26782 26778 26759 26791 26793
+ 23701 1
+ 137 12371
= 26795 26796
= 24264 14916
all 26798
spec 23 122 3095
spec 26799 385 26800
spec 26797 13 26801
subst 26758 26779 26760 26794 26802
subst 26758 26760 26700 26777 26803
+ 8273 8
+ 23701 18
= 26806 26795
refl 26805
law 26808
subst 26807 8 13 14727 26809
+ 1 18
= 26695 26811
refl 26692
law 26813
subst 26812 8088 8273 26720 26814
subst 26698 26805 26756 26810 26815
subst 26698 26756 26700 26804 26816
subst 26698 26700 26701 26755 26817
subst 26697 123 17 26426 26818
subst 26696 1475 137 26416 26819
mp 26693 26694 26820
intro 26821
mp 26691 3095 26822
intro 26823
gen 26824
mp 126 3095 26825
intro 26826
dne 26827
mp 26686 3095 26828
intro 26829
gen 26830
mp 141 3095 26831
intro 26832
dne 26833
intro 26834
intro 26835
gen 26836
gen 26837
gen 26838
gen 26839
mp 155 26681 26840
intro 26841
= 8138 17
spec 19826 8 3095
+ 385 18
= 26845 1
= 26845 13
= 1 7848
subst 26848 8160 122 3095 12449
subst 2711 122 8160 26849 6467
+ 1 23184
+ 7848 5
= 1 26852
= 26852 1
+ 12625 5
= 26855 1
+ 5 8150
spec 32 137 14785
+ 17 1475
= 26859 25
spec 8241 1 8242
refl 8139
law 26862
subst 26860 138 8150 26861 26863
+ 17 8239
= 23288 26865
spec 14441 137 14442
spec 26866 1 26867
subst 26856 8139 26857 26864 26868
subst 26856 26857 26851 26858 26869
= 26852 13
spec 8241 5 8242
refl 8161
law 26873
subst 26871 8160 23184 26872 26874
subst 26854 26370 26851 26870 26875
subst 26853 8161 26851 26876 26874
+ 137 13
+ 385 14486
= 26879 1
+ 5 7848
= 26881 8
refl 26748
law 26883
subst 26882 8160 23184 26872 26884
spec 22813 1 22814
spec 14918 5 26886
subst 26880 26748 26851 26885 26887
= 26845 8239
refl 8138
law 26890
subst 26889 8 13 14727 26891
subst 26846 26878 26851 26888 26892
subst 26846 26851 8161 26877 26893
subst 26847 8160 122 26850 26894
subst 26846 123 17 26426 26895
mp 26843 26844 26896
intro 26897
mp 19828 3095 26898
intro 26899
gen 26900
mp 126 3095 26901
intro 26902
dne 26903
mp 14003 3095 26904
intro 26905
gen 26906
mp 126 3095 26907
intro 26908
dne 26909
intro 26910
intro 26911
gen 26912
gen 26913
gen 26914
mp 136 26842 26915
intro 26916
= 7585 1
spec 116 0 3095
= 7313 1
subst 26920 5 1 3095 17032
mp 26918 26919 26921
intro 26922
intro 26923
gen 26924
gen 26925
mp 121 26917 26926
intro 26927
= 7544 203
spec 110 51 3095
= 1 6
subst 26931 203 279 7599 26176
subst 7582 279 203 26932 7549
mp 26929 26930 26933
intro 26934
gen 26935
mp 113 26928 26936
intro 26937
spec 105 1 3095
mp 3 26939 24875
intro 26940
gen 26941
mp 108 26938 26942
intro 26943
= 7583 1
spec 100 0 3095
mp 26945 26946 7589
intro 26947
gen 26948
mp 103 26944 26949
intro 26950
= 7465 0
spec 95 0 3095
mul0 1
law 26954
mp 26952 26953 26955
intro 26956
gen 26957
mp 98 26951 26958
intro 26959
spec 90 51 3095
mp 53 26961 7660
intro 26962
gen 26963
mp 93 26960 26964
intro 26965
* 69 203
* 5 203
* 17 26968
= 26967 26969
imp 84 26970
all 26971
* 59 0
* 5 7465
= 26973 26974
ind 84
* 69 0
= 26977 1
= 7460 70
= 1 22093
refl 7465
law 26981
subst 26980 7465 0 26955 26982
refl 22093
law 26984
subst 26979 0 7465 26983 26985
= 1 7460
subst 26987 22093 0 22101 26985
subst 6724 22093 26974 26986 26988
mul0 59
law 26990
subst 26978 0 26974 26989 26991
mp 26975 26976 26992
* 445 6
= 26994 1
+ 82 69
* 445 5
+ 26997 445
= 26998 1
+ 83 69
+ 17706 445
= 27001 1
+ 59 5
* 17 27003
+ 69 17
* 122 27005
= 27006 335
* 17 6
= 1 27008
mulS 5 1
law 27010
refl 26968
law 27012
subst 27009 26968 27003 27011 27013
refl 27004
law 27015
subst 27007 27003 26968 27014 27016
= 1 27006
* 122 314
+ 17706 335
= 27019 27020
spec 15326 59 15327
spec 27021 5 27022
subst 27018 27004 27000 27023 27016
subst 27002 27004 26969 27017 27024
= 26998 16813
refl 26996
law 27027
subst 27026 82 83 3095 27028
subst 26999 27000 26969 27025 27029
mulS 69 1
law 27031
subst 26995 26996 26969 27030 27032
intro 27033
gen 27034
mp 26972 26993 27035
gen 27036
gen 27037
mp 87 26966 27038
intro 27039
* 652 5
= 27041 1
* 1 18
* 5 652
= 27044 1
+ 8590 64
+ 8592 8772
= 27047 1
+ 70 64
+ 158 8772
= 27050 23783
spec 66 1 3095
spec 65 5 27052
refl 27049
law 27054
subst 27051 64 59 27053 27055
+ 1 8772
= 27047 27057
spec 65 17 27052
refl 27046
law 27060
subst 27058 8590 70 27059 27061
subst 27048 27049 77 27056 27062
* 5 123
+ 8592 59
= 27064 27065
spec 73 17 7667
spec 27066 5 27067
subst 27045 27046 77 27063 27068
* 652 1
* 1 652
= 27070 27071
spec 66 18 3095
spec 27072 1 27073
subst 27042 27043 77 27069 27074
gen 27075
gen 27076
gen 27077
mp 81 27040 27078
intro 27079
* 17 26199
* 17 203
+ 69 27082
= 27081 27083
imp 72 27084
all 27085
* 5 7583
+ 59 22093
= 27087 27088
ind 72
* 17 7585
= 27091 1
= 69 1
+ 59 0
+ 69 0
= 27095 314
refl 27094
law 27097
subst 27096 0 22093 26988 27098
= 1 27095
add0 59
law 27101
subst 27100 27094 59 27102 27098
subst 27093 27094 27088 27099 27103
= 27091 70
refl 27087
law 27106
subst 27105 7583 1 7589 27107
subst 27092 59 27088 27104 27108
mp 27089 27090 27109
* 122 26213
= 27111 1
* 17 9
s 18
* 122 27114
= 27115 1
+ 68 17
* 122 18
+ 27118 122
= 27119 1
+ 71 17
+ 445 158
+ 27122 122
= 27123 1
+ 70 17
+ 69 27125
+ 158 122
+ 445 27127
= 27128 446
* 122 6
= 1 27130
mulS 17 1
law 27132
refl 27082
law 27134
subst 27131 27082 27125 27133 27135
refl 27126
law 27137
subst 27129 27125 27082 27136 27138
+ 27122 1
+ 445 23783
= 27140 27141
+ 24918 1
+ 411 8
= 27143 27144
all 27145
spec 23 69 3095
spec 27146 70 27147
spec 27142 17 27148
subst 27124 27126 27083 27139 27149
= 27119 7305
refl 27117
law 27152
subst 27151 68 71 3095 27153
subst 27120 27121 27083 27150 27154
mulS 17 8
law 27156
subst 27116 27117 27083 27155 27157
= 27111 335
addS 5 1
law 27160
refl 27081
law 27162
subst 27159 26199 9 27161 27163
subst 27112 27113 27083 27158 27164
intro 27165
gen 27166
mp 27086 27110 27167
gen 27168
gen 27169
mp 75 27080 27170
intro 27171
= 26968 7475
imp 65 27173
all 27174
= 7465 48
ind 65
= 22093 1
subst 20218 48 0 20217 20220
subst 27178 0 48 27179 26955
mp 27176 27177 27180
= 27008 1
= 27005 1
+ 64 5
* 6 17
= 1 27185
spec 62 1 3095
spec 61 5 27187
refl 7475
law 27189
subst 27186 7475 27184 27188 27190
= 27005 42
refl 27003
law 27193
subst 27192 59 64 3095 27194
subst 27183 27184 7475 27191 27195
subst 27182 27003 7475 27196 27011
intro 27197
gen 27198
mp 27175 27181 27199
gen 27200
mp 67 27172 27201
intro 27202
* 6 203
+ 26968 203
= 27204 27205
imp 61 27206
all 27207
+ 7465 0
= 7473 27209
ind 61
= 25775 1
= 1 22094
add0 7465
law 27214
refl 27209
law 27216
subst 27213 27209 7465 27215 27217
subst 6724 7465 27209 27218 26983
subst 27212 0 27209 27219 25779
mp 27210 27211 27220
* 178 6
= 27222 1
+ 17261 178
= 27224 1
+ 60 6
+ 69 5
+ 27227 178
= 27228 1
+ 60 5
s 27230
+ 27227 17
s 27232
= 27233 1
+ 27003 1
s 27235
+ 27005 5
s 27237
= 27238 1
+ 27003 203
+ 27005 6
= 27241 26201
refl 27240
law 27243
subst 27242 27003 26968 27014 27244
= 1 27241
addS 27003 1
law 27247
subst 27246 27240 27236 27248 27244
subst 27239 27240 27205 27245 27249
= 27233 203
+ 27227 1
+ 314 5
= 27252 27253
+ 1445 1
+ 446 5
= 27255 27256
all 27257
spec 29 59 3095
spec 27258 1 27259
spec 27254 5 27260
refl 27231
law 27262
subst 27251 27230 27235 27261 27263
subst 27234 27236 27205 27250 27264
addS 60 5
law 27266
subst 27229 27231 27205 27265 27267
= 27224 26205
subst 27269 58 60 3095 25892
subst 27225 27226 27205 27268 27270
mulS 6 1
law 27272
subst 27223 25890 27205 27271 27273
intro 27274
gen 27275
mp 27208 27221 27276
gen 27277
mp 63 27203 27278
intro 27279
* 51 203
= 27281 203
imp 56 27282
all 27283
= 18871 0
ind 56
mp 27285 27286 18950
* 51 6
= 27288 1
+ 55 51
+ 1171 51
= 27291 1
+ 55 0
s 27293
+ 1171 0
s 27295
= 27296 1
subst 20370 55 1 3095 20372
= 27296 203
add0 55
law 27300
refl 27294
law 27302
subst 27299 27293 55 27301 27303
subst 27297 20361 203 27298 27304
addS 55 0
law 27306
subst 27292 27294 203 27305 27307
mulS 51 1
law 27309
subst 27289 27290 203 27308 27310
intro 27311
gen 27312
mp 27284 27287 27313
mp 57 27280 27314
intro 27315
= 7657 1
+ 7465 1
+ 22093 5
= 27319 1
= 27319 13
refl 27318
law 27322
subst 27321 7465 0 26955 27323
subst 27320 2 1 24875 27324
mulS 1 0
law 27326
subst 27317 27318 1 27325 27327
gen 27328
mp 54 27316 27329
intro 27330
* 0 203
= 27332 0
imp 49 27333
all 27334
= 934 0
ind 49
mp 27336 27337 20986
* 0 6
= 27339 1
+ 48 0
+ 731 0
= 27342 1
add0 48
law 27344
subst 27343 48 0 3095 27345
mulS 0 1
law 27347
subst 27340 27341 0 27346 27348
intro 27349
gen 27350
mp 27335 27338 27351
mp 50 27331 27352
intro 27353
= 123 25
imp 27355 13656
= 138 8
imp 27357 22187
all 27358
spec 40 17 3095
spec 27359 5 27360
spec 27356 1 27361
= 679 1
spec 14 5 7548
subst 27363 13 8 27364 3095
subst 23464 42 8 27365 22854
mp 36 27362 27366
intro 27367
gen 27368
gen 27369
gen 27370
mp 47 27354 27371
intro 27372
+ 17 203
= 27374 26199
imp 27375 37
imp 38 27376
all 27377
= 7585 7583
imp 27379 114
ind 38
subst 26920 7583 1 7589 3095
subst 428 7585 1 27382 23576
intro 27383
mp 27380 27381 27384
= 26245 9
inj 25 8
law 27387
+ 122 6
= 27389 1
subst 27390 26199 9 27161 3095
= 1 27389
addS 17 1
law 27393
refl 27374
law 27395
subst 27392 27374 26245 27394 27396
subst 26248 27374 9 27391 27397
mp 27386 27388 27398
mp 36 3095 27399
intro 27400
intro 27401
gen 27402
mp 27378 27385 27403
gen 27404
gen 27405
mp 41 27373 27406
intro 27407
+ 122 18
= 27409 1
+ 652 5
= 27411 1
+ 14486 1
= 669 15181
spec 14441 17 14442
spec 27414 1 27415
= 27411 13
refl 19
law 27418
subst 27417 18 14486 23253 27419
subst 27412 27413 31 27416 27420
= 1 27411
+ 652 1
= 27423 15180
spec 8163 5 8164
spec 27424 1 27425
subst 27422 19 20 27426 27419
subst 27410 19 31 27421 27427
gen 27428
gen 27429
gen 27430
mp 35 27408 27431
intro 27432
+ 17 13
+ 145 17
= 1 27435
spec 8163 1 8164
spec 14440 5 27437
refl 26
law 27439
subst 27436 26 27434 27438 27440
= 27409 123
refl 20
law 27443
subst 27442 8 13 14727 27444
subst 27410 27434 26 27441 27445
subst 27412 20 26 27446 27426
gen 27447
gen 27448
gen 27449
mp 30 27433 27450
intro 27451
+ 18 203
+ 17 26199
= 27453 27454
imp 21 27455
all 27456
+ 8 0
+ 5 7583
= 27458 27459
ind 21
+ 18 0
= 27462 1
= 18 25
= 1 7585
refl 7583
law 27466
subst 27465 7583 1 7589 27467
subst 27464 1 7583 27468 3823
add0 8
law 27470
subst 27463 8 27459 27469 27471
mp 27460 27461 27472
+ 652 6
= 27474 1
s 19
s 27411
= 27477 1
s 20
s 27409
= 27480 1
+ 17 9
+ 122 27114
= 27483 123
= 1 26213
subst 27485 26199 9 27161 26222
refl 27482
law 27487
subst 27484 9 26199 27486 27488
= 1 27483
addS 17 8
law 27491
subst 27490 27482 27479 27492 27488
subst 27481 27482 27454 27489 27493
= 27477 203
refl 27476
law 27496
subst 27495 19 20 3095 27497
subst 27478 27479 27454 27494 27498
addS 18 1
law 27500
subst 27475 27476 27454 27499 27501
intro 27502
gen 27503
mp 27457 27473 27504
gen 27505
gen 27506
mp 24 27452 27507
intro 27508
= 26199 17003
imp 14 27510
all 27511
= 7583 2
ind 14
= 1 24254
refl 2
law 27516
subst 27515 2 1 24875 27517
subst 26918 1 2 27518 7589
mp 27513 27514 27519
= 27114 1
s 13
= 1 17006
spec 11 1 3095
spec 10 5 27524
subst 27523 17003 27522 27525 17052
= 27114 203
refl 9
law 27528
subst 27527 8 13 3095 27529
subst 27521 27522 17003 27526 27530
subst 26214 9 17003 27531 27161
intro 27532
gen 27533
mp 27512 27520 27534
gen 27535
mp 16 27509 27536
intro 27537
+ 6 203
s 26199
= 27539 27540
imp 10 27541
all 27542
+ 203 0
= 27544 7584
ind 10
+ 6 0
= 27547 1
subst 26154 1 7583 27468 26176
add0 203
law 27550
subst 27548 203 7584 27549 27551
mp 27545 27546 27552
+ 178 6
= 27554 1
s 7
s 17009
= 27557 1
s 9
s 27114
= 27560 203
refl 27559
law 27562
subst 27561 9 26199 27486 27563
= 27557 203
refl 27556
law 27566
subst 27565 7 9 3095 27567
subst 27558 27559 27540 27564 27568
addS 6 1
law 27570
subst 27555 27556 27540 27569 27571
intro 27572
gen 27573
mp 27543 27553 27574
gen 27575
mp 12 27538 27576
intro 27577
+ 0 203
= 27579 203
imp 3 27580
all 27581
= 6993 0
ind 3
mp 27583 27584 6998
+ 0 6
= 27586 1
s 2
s 24254
= 27589 203
refl 27588
law 27591
subst 27590 2 1 3095 27592
addS 0 1
law 27594
subst 27587 27588 203 27593 27595
intro 27596
gen 27597
mp 27582 27585 27598
mp 4 27578 27599"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((n0 = (Nat.succ (n2 + n2))) → ((((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (n2 + n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n2 + n2)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((n0 = (Nat.succ (n2 + n2))) → ((((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → False) → ((n1 = (Nat.succ (n3 + n3))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n0 = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → ((((n0 * n11) + n12) = ((Nat.succ n8) * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n9 + n11)) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ 0)) * n6)) = (n5 + ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n0 = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → ((((n0 * n11) + n12) = ((Nat.succ n8) * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n9 + n11)) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n1 = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n1) → False)) → False) → ((((n1 * n11) + n12) = ((Nat.succ n8) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n9 + n11)) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, (((n2 * n3) = (n4 + n4)) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → (((((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 * n3) = (n4 + n4)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((n0 = (Nat.succ (n2 + n2))) → (((∃ n6 : Nat, ((n0 * n6) = n1)) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (n2 + n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n2 + n2)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n3 + (n0 * n6)) = (n5 + (n0 * n7))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((n0 = (Nat.succ (n2 + n2))) → (((∃ n6 : Nat, ((n0 * n6) = n1)) → False) → ((n1 = (Nat.succ (n3 + n3))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → (∃ n11 : Nat, ((((n0 = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n0)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) ∧ (((n0 * n11) + n12) = ((Nat.succ n8) * n1)))))) ∧ (n10 = (n9 + n11)))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ 0)) * n6)) = (n5 + ((Nat.succ (Nat.succ 0)) * n7))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n6) = n1))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → (∃ n11 : Nat, ((((n0 = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n0)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) ∧ (((n0 * n11) + n12) = ((Nat.succ n8) * n1)))))) ∧ (n10 = (n9 + n11)))))))))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → (∃ n11 : Nat, ((((n1 = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n1)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n1)) ∧ (((n1 * n11) + n12) = ((Nat.succ n8) * n0)))))) ∧ (n10 = (n9 + n11)))))))))))))) ∧ ((n4 + n5) = (n2 * n3)))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = n1) → False) → (∃ n2 : Nat, (∃ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = n1))))) ∧ (((∃ n4 : Nat, ((n2 * n3) = (n4 + n4))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))))))))) ∧ ((((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))))) → (∃ n4 : Nat, ((n2 * n3) = (n4 + n4)))))))))))))))))))) :=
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
