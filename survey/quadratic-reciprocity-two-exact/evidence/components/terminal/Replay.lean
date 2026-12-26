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
* 54 13
s 324
= 62 325
imp 326 7
all 327
imp 328 7
* 3 325
+ 330 11
= 56 331
imp 332 7
all 333
imp 334 7
imp 335 7
imp 329 336
imp 337 7
imp 338 78
imp 252 339
all 340
all 341
imp 342 7
imp 288 343
imp 344 7
imp 345 7
all 346
imp 347 7
imp 348 7
all 349
imp 350 7
all 351
all 352
all 353
all 354
= 4 28
imp 356 7
all 357
imp 358 7
= 12 69
imp 360 7
all 361
imp 362 7
= 3 28
imp 19 364
imp 363 365
all 366
imp 367 7
imp 359 368
imp 369 7
* 69 11
+ 27 371
* 69 3
+ 0 373
= 372 374
imp 375 7
all 376
imp 377 7
imp 378 7
all 379
imp 380 7
imp 381 7
= 2 0
= 11 0
imp 383 384
= 133 2
imp 386 7
all 387
imp 388 7
= 62 2
imp 390 7
all 391
imp 392 7
* 2 44
+ 394 3
= 395 28
imp 396 7
imp 393 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 389 402
imp 403 7
imp 385 404
imp 405 7
* 11 56
s 407
+ 408 3
= 409 85
imp 410 7
all 411
imp 412 7
+ 90 407
= 69 414
imp 415 7
all 416
imp 417 7
imp 418 7
imp 413 419
imp 420 7
imp 78 421
imp 252 422
all 423
all 424
imp 425 289
imp 426 7
imp 427 7
imp 53 428
imp 429 7
imp 430 7
all 431
imp 432 7
imp 433 7
all 434
imp 435 7
* 44 44
* 27 11
+ 437 438
* 27 3
+ 5 440
= 439 441
imp 442 7
all 443
imp 444 7
imp 445 7
all 446
imp 447 7
imp 448 7
all 449
imp 450 7
+ 44 371
+ 1 373
= 452 453
imp 454 7
all 455
imp 456 7
imp 457 7
all 458
imp 459 7
imp 451 460
imp 460 451
imp 462 7
imp 461 463
imp 464 7
imp 436 465
imp 406 466
imp 382 467
imp 370 468
all 469
all 470
all 471
all 472
= 4 69
imp 474 7
all 475
imp 476 7
= 12 27
imp 478 7
all 479
imp 480 7
= 3 69
imp 19 482
imp 481 483
all 484
imp 485 7
imp 477 486
imp 487 7
+ 5 438
+ 0 440
= 489 490
imp 491 7
all 492
imp 493 7
imp 494 7
all 495
imp 496 7
imp 497 7
= 133 69
imp 499 7
all 500
imp 501 7
+ 1 44
= 503 28
imp 502 504
+ 69 3
= 506 1
imp 507 7
all 508
imp 509 7
= 44 0
imp 510 511
imp 512 7
imp 505 513
imp 514 7
= 395 69
imp 516 7
imp 393 517
imp 518 7
imp 519 7
all 520
imp 521 7
imp 389 522
imp 523 7
imp 385 524
imp 525 7
imp 252 99
all 527
all 528
imp 529 289
imp 530 7
imp 531 7
imp 53 532
imp 533 7
imp 534 7
all 535
imp 536 7
imp 537 7
all 538
imp 539 7
+ 44 438
+ 69 440
= 541 542
imp 543 7
all 544
imp 545 7
imp 546 7
all 547
imp 548 7
imp 549 7
+ 1 440
= 541 551
imp 552 7
all 553
imp 554 7
imp 555 7
all 556
imp 557 7
imp 550 558
imp 540 559
imp 526 560
imp 515 561
imp 498 562
imp 488 563
all 564
all 565
all 566
all 567
all 568
imp 569 7
imp 473 570
imp 571 7
imp 572 7
imp 355 573
imp 574 7
= 4 11
imp 576 7
all 577
imp 578 7
= 12 44
imp 580 7
all 581
imp 582 7
= 3 11
imp 19 584
imp 583 585
all 586
imp 587 7
imp 579 588
imp 589 7
= 3 2
imp 591 7
* 28 11
+ 437 593
* 28 3
+ 2 595
= 594 596
imp 597 7
all 598
imp 599 7
imp 600 7
all 601
imp 602 7
imp 603 7
all 604
imp 605 7
s 2
s 607
s 608
s 609
s 610
s 611
= 612 0
= 1 3
imp 613 614
= 133 612
imp 616 7
all 617
imp 618 7
= 4 612
imp 620 7
all 621
imp 622 7
* 612 3
+ 624 1
= 625 11
imp 626 7
all 627
imp 628 7
imp 629 7
imp 623 630
imp 631 7
imp 619 632
imp 633 7
imp 615 634
imp 635 7
imp 636 7
= 611 3
imp 613 638
+ 612 3
= 640 612
imp 641 7
all 642
imp 643 7
+ 624 611
= 645 11
imp 646 7
all 647
imp 648 7
imp 649 7
imp 644 650
imp 651 7
imp 619 652
imp 653 7
imp 639 654
imp 655 7
imp 637 656
imp 606 657
imp 657 606
imp 659 7
imp 658 660
imp 661 7
imp 592 662
imp 590 663
imp 575 664
imp 323 665
all 666"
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
* 0 0
+ 273 1
= 274 0
imp 275 89
all 276
imp 277 89
+ 51 1
* 51 51
= 279 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 278 285
imp 286 89
= 7 17
imp 288 89
all 289
imp 290 89
imp 210 291
all 292
all 293
imp 196 89
imp 295 214
all 296
all 297
* 5 5
s 299
+ 300 1
* 6 6
= 301 302
imp 303 89
all 304
imp 305 89
all 306
+ 299 1
= 308 299
imp 309 89
all 310
imp 311 89
imp 306 89
imp 312 313
imp 314 89
all 315
= 308 17
imp 317 89
all 318
imp 319 89
= 179 302
imp 321 89
all 322
imp 323 89
imp 324 89
imp 320 325
imp 326 89
s 122
= 308 328
imp 329 89
all 330
imp 331 89
s 328
+ 333 1
= 334 302
imp 335 89
all 336
imp 337 89
imp 338 89
imp 332 339
imp 340 89
imp 341 89
all 342
imp 343 89
imp 327 344
all 345
all 346
imp 327 89
all 348
imp 349 89
all 350
= 5 51
imp 352 89
imp 259 89
imp 197 354
imp 353 355
imp 263 356
all 357
all 358
imp 196 354
imp 231 360
imp 263 361
all 362
all 363
s 137
+ 365 1
= 366 122
imp 367 89
all 368
imp 369 89
= 279 17
imp 371 89
all 372
imp 373 89
s 156
+ 375 1
= 376 158
imp 377 89
all 378
imp 379 89
imp 118 380
imp 374 381
imp 370 382
all 383
all 384
all 385
all 386
= 7 299
imp 388 89
all 389
imp 390 89
imp 248 391
all 392
imp 327 291
imp 231 394
all 395
all 396
all 394
imp 248 398
all 399
imp 253 89
imp 401 89
imp 237 402
imp 403 89
imp 404 89
imp 252 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 354 410
imp 248 411
all 412
= 48 5
imp 414 89
all 415
imp 416 89
imp 417 201
all 418
= 5 0
imp 420 89
imp 202 421
imp 263 422
all 423
all 424
= 279 5
imp 426 89
all 427
imp 428 89
= 25 69
imp 430 89
all 431
imp 432 89
imp 429 433
all 434
all 435
imp 202 118
imp 263 437
all 438
all 439
imp 291 89
imp 248 441
imp 442 89
imp 443 89
imp 252 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 354 449
imp 248 450
all 451
* 17 17
+ 453 1
= 454 122
imp 455 89
all 456
imp 457 89
= 308 122
imp 459 89
all 460
imp 461 89
+ 328 1
= 463 302
imp 464 89
all 465
imp 466 89
imp 467 89
imp 462 468
imp 469 89
imp 470 118
imp 458 471
all 472
all 473
all 474
all 471
imp 252 89
imp 476 477
imp 248 478
all 479
imp 480 89
imp 248 481
imp 482 89
imp 259 483
imp 483 259
imp 485 89
imp 484 486
imp 487 89
all 488
imp 235 89
imp 214 490
imp 248 491
all 492
imp 493 244
imp 324 494
imp 231 495
all 496
all 497
= 227 226
imp 499 89
all 500
imp 501 89
= 59 226
imp 503 89
all 504
imp 505 89
= 1 226
imp 237 507
imp 506 508
all 509
imp 510 89
imp 502 511
imp 512 89
imp 429 207
all 514
= 279 6
imp 516 89
all 517
imp 518 89
all 519
= 7 328
imp 521 89
all 522
imp 523 89
* 328 1
+ 525 5
= 526 17
imp 527 89
all 528
imp 529 89
imp 530 89
imp 524 531
imp 532 89
imp 533 89
all 534
imp 535 89
all 536
all 537
= 7 122
imp 539 89
all 540
imp 541 89
+ 69 1
= 543 122
imp 544 89
imp 542 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 429 553
all 554
all 555
= 17 0
imp 557 420
= 279 122
imp 559 89
all 560
imp 561 89
= 7 137
imp 563 89
all 564
imp 565 89
* 122 17
+ 567 1
= 568 137
imp 569 89
imp 566 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 562 575
imp 576 89
imp 558 577
imp 578 89
imp 547 579
all 580
all 581
all 582
all 583
imp 420 201
imp 374 550
imp 586 89
imp 585 587
imp 588 89
imp 589 89
all 590
imp 591 89
all 592
all 593
= 1 122
imp 557 595
* 122 1
+ 597 5
= 598 137
imp 599 89
all 600
imp 601 89
imp 602 89
imp 542 603
imp 604 89
imp 562 605
imp 606 89
imp 596 607
imp 608 89
imp 547 609
all 610
all 611
all 612
all 613
imp 420 238
+ 70 5
= 616 122
imp 617 89
all 618
imp 619 89
imp 620 89
imp 291 621
imp 622 89
imp 374 623
imp 624 89
imp 615 625
imp 626 89
imp 627 89
all 628
imp 629 89
all 630
all 631
v n5
s 633
= 366 634
imp 635 89
all 636
imp 637 89
* 365 5
+ 639 122
= 640 633
* 365 1
+ 642 17
= 643 633
imp 644 214
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 463 633
imp 654 89
all 655
imp 656 89
* 137 122
+ 658 17
= 659 633
imp 660 89
imp 657 661
imp 662 89
= 7 633
imp 664 89
all 665
imp 666 89
* 137 5
+ 668 1
= 669 633
imp 670 89
imp 667 671
imp 672 89
= 122 5
= 17 1
imp 675 89
imp 674 676
imp 677 89
imp 673 678
imp 663 679
all 680
all 681
all 682
all 683
all 684
all 685
imp 609 547
imp 579 687
imp 562 688
all 689
all 690
all 691
all 692
imp 609 544
imp 579 694
all 695
all 696
all 697
all 698
imp 183 118
all 700
all 701
= 226 0
imp 703 253
= 279 226
imp 705 89
all 706
imp 707 89
= 7 226
imp 709 89
all 710
imp 711 89
* 226 1
+ 713 5
= 714 17
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 708 721
imp 722 89
imp 704 723
imp 724 89
imp 202 236
imp 725 726
all 727
all 728
+ 1 1
= 5 730
imp 731 89
all 732
imp 733 89
= 713 5
imp 735 89
all 736
imp 737 89
imp 734 738
imp 738 734
imp 740 89
imp 739 741
imp 742 89
all 743
= 8 0
imp 745 89
all 746
imp 747 89
imp 748 201
all 749
= 597 17
imp 751 89
all 752
imp 753 89
= 597 18
imp 755 89
all 756
imp 757 89
= 597 5
imp 759 89
all 760
imp 761 89
imp 758 762
imp 754 763
all 764
all 765
all 766
imp 758 754
imp 762 768
all 769
all 770
all 771
+ 17 158
+ 0 597
= 773 774
imp 775 89
all 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 263
all 782
all 783
+ 122 668
* 137 1
+ 17 786
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
all 792
imp 793 89
+ 17 668
+ 122 786
= 795 796
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 794 803
all 804
all 805
all 806
+ 137 597
= 773 808
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 627 815
all 816
all 817
all 818
+ 17 137
* 633 5
+ 820 821
+ 17 122
* 633 1
+ 823 824
= 822 825
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
+ 137 821
+ 122 824
= 833 834
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 832 841
all 842
all 843
all 844
all 845
imp 841 832
all 847
all 848
all 849
all 850
imp 263 781
all 852
all 853
+ 122 17
+ 855 786
= 785 856
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 762
imp 762 863
imp 865 89
imp 864 866
imp 867 89
all 868
all 869
all 870
+ 823 1
= 872 5
imp 873 89
all 874
imp 875 89
imp 196 876
imp 794 877
all 878
all 879
all 880
+ 5 122
= 179 882
imp 883 89
all 884
imp 885 89
imp 886 118
imp 794 887
all 888
all 889
all 890
= 179 122
imp 892 89
all 893
imp 894 89
imp 542 114
imp 895 896
imp 794 897
all 898
all 899
all 900
+ 122 821
+ 17 824
= 902 903
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
= 833 903
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 910 917
imp 841 918
all 919
all 920
all 921
all 922
+ 17 597
= 773 924
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
all 931
all 932
* 0 5
+ 122 934
+ 17 48
= 935 936
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 114
imp 114 943
imp 945 89
imp 944 946
imp 947 89
all 948
all 949
= 137 0
= 5 122
imp 951 952
= 279 633
imp 954 89
all 955
imp 956 89
= 179 633
imp 958 89
all 959
imp 960 89
+ 824 17
= 962 137
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 957 969
imp 970 89
imp 953 971
imp 972 89
imp 951 238
+ 824 5
= 975 122
imp 976 89
all 977
imp 978 89
imp 979 89
imp 667 980
imp 981 89
imp 957 982
imp 983 89
imp 974 984
imp 985 89
v n6
* 987 5
+ 633 988
* 987 1
+ 137 990
= 989 991
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 114
imp 114 998
imp 1000 89
imp 999 1001
imp 1002 89
imp 986 1003
imp 973 1004
all 1005
all 1006
all 1007
all 1008
all 1009
imp 557 952
+ 597 17
= 1012 137
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 895 1017
imp 1018 89
imp 562 1019
imp 1020 89
imp 1011 1021
imp 1022 89
imp 609 114
imp 1023 1024
all 1025
all 1026
all 1027
all 1028
= 616 0
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 291 1034
imp 1035 89
imp 374 1036
imp 1037 89
imp 585 1038
imp 1039 89
imp 1040 201
all 1041
all 1042
= 70 122
imp 1044 89
all 1045
imp 1046 89
imp 201 1047
imp 1047 201
imp 1049 89
imp 1048 1050
imp 1051 89
imp 627 1052
all 1053
all 1054
all 1055
+ 137 69
+ 122 70
= 1057 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 420 595
= 616 137
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 291 1071
imp 1072 89
imp 374 1073
imp 1074 89
imp 1066 1075
imp 1076 89
imp 1077 238
all 1078
imp 196 1079
imp 1065 1080
all 1081
all 1082
all 1083
imp 725 201
all 1085
imp 734 1086
imp 1086 734
imp 1088 89
imp 1087 1089
imp 1090 89
all 1091
imp 734 89
imp 725 236
all 1094
imp 1093 1095
imp 1095 1093
imp 1097 89
imp 1096 1098
imp 1099 89
all 1100
* 226 5
+ 1102 51
= 713 1103
imp 1104 89
all 1105
all 1106
imp 1106 89
imp 1108 89
all 1109
= 1103 730
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
+ 713 51
= 5 1117
imp 1118 89
all 1119
imp 1120 89
imp 1093 1121
imp 1121 1093
imp 1123 89
imp 1122 1124
imp 1125 89
all 1126
imp 738 89
imp 1121 1128
all 1129
= 5 226
imp 1131 89
imp 263 1132
imp 1121 1133
all 1134
all 1135
imp 507 89
imp 1095 1137
imp 1137 1095
imp 1139 89
imp 1138 1140
imp 1141 89
imp 259 1142
all 1143
imp 703 201
+ 1102 1
= 1146 17
imp 1147 89
imp 712 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 708 1153
imp 1154 89
imp 1145 1155
imp 1156 89
s 730
= 5 1158
imp 1157 1159
imp 1132 1160
imp 244 1161
all 1162
all 1163
* 51 5
s 1165
= 279 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 0
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
= 179 0
imp 1180 89
all 1181
imp 1182 89
* 178 122
s 1184
= 7 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 5
= 137 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
= 987 0
* 226 178
= 1 1200
imp 1199 1201
v n7
= 279 1203
imp 1204 89
all 1205
imp 1206 89
= 7 1203
imp 1208 89
all 1209
imp 1210 89
* 1203 1
+ 1212 5
* 226 328
= 1213 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1211 1219
imp 1220 89
imp 1207 1221
imp 1222 89
imp 1202 1223
imp 1224 89
s 987
+ 1226 1
= 1227 5
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
s 6
+ 1238 1
s 178
* 1240 122
s 1241
= 1239 1242
imp 1243 89
all 1244
imp 1245 89
* 1 1242
+ 1247 6
= 137 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 1246 1253
imp 1254 89
imp 1237 1255
imp 1237 89
= 7 1242
imp 1258 89
all 1259
imp 1260 89
+ 1247 5
= 137 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1261 1267
imp 1268 89
imp 1257 1269
imp 1270 89
imp 1256 1271
imp 1272 89
imp 1198 1273
imp 1183 1274
all 1275
all 1276
imp 1179 89
imp 1277 1278
imp 1279 89
imp 1280 89
imp 1179 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
all 1290
= 279 69
imp 1292 89
all 1293
imp 1294 89
imp 429 1295
imp 374 1296
all 1297
all 1298
= 597 69
imp 1300 89
all 1301
imp 1302 89
imp 754 1303
all 1304
all 1305
all 1306
= 8 122
imp 1308 89
all 1309
imp 1310 89
imp 1311 252
imp 429 1312
all 1313
imp 131 89
imp 1314 1315
imp 1316 89
imp 1317 89
imp 429 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
all 1323
all 1324
* 1185 1
+ 1326 5
= 1327 137
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1189 1332
imp 1333 89
imp 1334 1198
all 1335
all 1336
all 1337
all 1338
imp 1198 89
all 1340
imp 1341 89
all 1342
all 1343
all 1344
* 5 299
s 1346
= 58 1347
imp 1348 89
all 1349
imp 1350 89
imp 429 1351
all 1352
* 567 59
* 158 70
= 1354 1355
all 1356
all 1357
all 1358
all 1359
= 279 137
imp 1361 89
all 1362
imp 1363 89
= 8 137
imp 1365 89
all 1366
imp 1367 89
= 59 633
imp 1369 89
all 1370
imp 1371 89
imp 1368 1372
imp 429 1373
all 1374
= 25 122
imp 1376 89
all 1377
imp 1378 89
* 178 633
s 1380
* 1381 5
* 328 633
s 1383
* 1384 1
s 1385
= 1382 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 291 1393
imp 1379 1394
imp 1375 1395
imp 1364 1396
all 1397
all 1398
all 1399
all 1400
s 70
* 5 1402
+ 1403 1
* 17 1404
s 1405
s 69
* 1407 1402
= 1406 1408
all 1409
all 1410
all 1411
imp 214 235
imp 429 1413
all 1414
* 6 137
s 1416
* 1417 1
* 328 137
s 1419
* 1420 17
s 1421
= 1418 1422
imp 1423 89
all 1424
imp 1425 89
imp 542 1426
all 1427
imp 1428 89
all 1429
imp 1430 89
imp 1415 1431
imp 374 1432
all 1433
all 1434
s 525
+ 567 5
* 1436 1437
+ 17 1438
* 1 1437
+ 1440 17
* 1441 328
+ 1442 5
= 1439 1443
all 1444
all 1445
all 1446
all 1447
= 179 1420
imp 1449 89
all 1450
imp 1451 89
* 1 1420
+ 1453 17
= 633 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1452 1459
imp 1460 89
* 1420 1
= 1462 5
imp 1463 89
all 1464
imp 1465 89
+ 633 5
= 1467 1454
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1452 1472
imp 1473 89
imp 1466 1474
imp 1461 1475
all 1476
all 1477
all 1478
all 1479
all 1480
= 59 137
imp 1482 89
all 1483
imp 1484 89
imp 1311 1485
imp 429 1486
all 1487
= 5 1454
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1452 1493
imp 1494 89
* 178 987
s 1496
= 7 1497
imp 1498 89
all 1499
imp 1500 89
* 1 1497
+ 1502 5
= 1203 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1501 1508
imp 1509 89
= 122 1503
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1501 1515
imp 1516 89
imp 1510 1517
imp 961 1518
all 1519
all 1520
imp 1521 89
imp 1495 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1311 1527
imp 1488 1528
imp 562 1529
all 1530
all 1531
all 1532
all 1533
imp 1198 1368
all 1535
all 1536
all 1537
all 1538
= 179 328
imp 1540 89
all 1541
imp 1542 89
+ 525 17
= 1544 137
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
= 526 137
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 524 1556
imp 1557 89
imp 1558 114
imp 1551 1559
all 1560
all 1561
all 1562
all 1563
imp 1198 1334
all 1565
all 1566
all 1567
all 1568
= 7 1420
imp 1570 89
all 1571
imp 1572 89
+ 1453 5
= 633 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 114
imp 1461 1582
all 1583
all 1584
all 1585
all 1586
all 1587
= 138 5
imp 1589 89
all 1590
imp 1591 89
* 178 137
s 1593
= 7 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 5
= 122 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
imp 1510 1607
imp 961 1608
all 1609
all 1610
imp 1611 89
all 1612
imp 1613 89
imp 1592 1614
imp 1314 1615
imp 429 1616
all 1617
all 1618
all 1619
all 1620
s 639
= 463 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 122
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
= 179 987
imp 1636 89
all 1637
imp 1638 89
* 178 1203
s 1640
= 7 1641
imp 1642 89
all 1643
imp 1644 89
v n8
* 1 1641
+ 1647 5
= 1646 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1645 1653
imp 1654 89
imp 1655 1198
imp 1639 1656
all 1657
all 1658
imp 1659 89
imp 1635 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
all 1668
all 1669
all 1670
all 1671
* 178 1646
s 1673
= 7 1674
imp 1675 89
all 1676
imp 1677 89
v n9
* 1 1674
+ 1680 5
= 1679 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1678 1686
imp 1687 89
imp 1688 1510
imp 961 1689
all 1690
all 1691
= 633 1600
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1598 1697
imp 1698 89
imp 1699 1510
imp 895 1700
imp 1692 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
= 1646 0
imp 1710 1201
= 279 1679
imp 1712 89
all 1713
imp 1714 89
= 7 1679
imp 1716 89
all 1717
imp 1718 89
* 1679 1
+ 1720 5
= 1721 1214
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1715 1728
imp 1729 89
imp 1711 1730
imp 1731 89
s 1646
+ 1733 1
= 1734 5
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 1255
imp 1744 89
imp 1746 1269
imp 1747 89
imp 1745 1748
imp 1749 89
imp 1198 1750
imp 1639 1751
all 1752
all 1753
imp 1635 89
imp 1754 1755
imp 1756 89
imp 1757 89
imp 1179 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 951 1201
= 975 1214
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 667 1772
imp 1773 89
imp 957 1774
imp 1775 89
imp 1767 1776
imp 1777 89
= 366 5
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1778 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
= 179 1226
imp 1790 89
all 1791
imp 1792 89
imp 1793 1751
all 1794
all 1795
s 365
* 1797 5
s 1798
= 463 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 122
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 89
imp 1796 1813
imp 1814 89
imp 1815 89
imp 1179 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1789 1824
imp 1766 1825
all 1826
all 1827
all 1828
all 1829
= 334 1799
imp 1831 89
all 1832
imp 1833 89
+ 1804 328
= 17 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
imp 1842 89
imp 1796 1843
imp 1844 89
imp 1845 89
imp 1179 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1788 1854
imp 1766 1855
all 1856
all 1857
all 1858
all 1859
imp 1766 89
all 1861
imp 1862 89
all 1863
all 1864
all 1865
= 227 1166
imp 1867 89
all 1868
imp 1869 89
+ 1171 51
= 17 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
* 5 633
s 1879
+ 1880 1
= 1881 1242
imp 1882 89
all 1883
imp 1884 89
+ 1247 1879
= 137 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
imp 1198 1893
imp 1183 1894
all 1895
all 1896
imp 1878 89
imp 1897 1898
imp 1899 89
imp 1900 89
imp 1878 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
all 1909
* 5 1203
s 1911
+ 1912 1
= 1913 1242
imp 1914 89
all 1915
imp 1916 89
+ 1247 1911
= 137 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
imp 1198 1925
imp 1639 1926
all 1927
all 1928
imp 1929 1755
imp 1930 89
imp 1931 89
imp 1878 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1793 1926
all 1941
all 1942
* 122 633
s 1944
+ 1945 1
= 1946 1799
imp 1947 89
all 1948
imp 1949 89
+ 1804 1944
= 17 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
imp 1958 89
imp 1943 1959
imp 1960 89
imp 1961 89
imp 1878 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1940 1970
all 1971
all 1972
all 1973
imp 1940 89
all 1975
imp 1976 89
all 1977
all 1978
= 1203 0
imp 1980 1201
= 279 1646
imp 1982 89
all 1983
imp 1984 89
= 7 1646
imp 1986 89
all 1987
imp 1988 89
* 1646 1
+ 1990 5
= 1991 1214
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
imp 1985 1998
imp 1999 89
imp 1981 2000
imp 2001 89
s 1203
+ 2003 1
= 2004 5
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2002 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 1255
imp 2014 89
imp 2016 1269
imp 2017 89
imp 2015 2018
imp 2019 89
imp 1198 2020
imp 1183 2021
all 2022
all 2023
= 463 1166
imp 2025 89
all 2026
imp 2027 89
+ 1171 122
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2028 2034
imp 2035 89
imp 2036 89
imp 2024 2037
imp 2038 89
imp 2039 89
imp 1179 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 201
all 2049
all 2050
all 2051
= 179 1203
imp 2053 89
all 2054
imp 2055 89
= 1679 0
imp 2057 1201
v n10
= 279 2059
imp 2060 89
all 2061
imp 2062 89
= 7 2059
imp 2064 89
all 2065
imp 2066 89
* 2059 1
+ 2068 5
= 2069 1214
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2063 2076
imp 2077 89
imp 2058 2078
imp 2079 89
s 1679
+ 2081 1
= 2082 5
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2080 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 1255
imp 2092 89
imp 2094 1269
imp 2095 89
imp 2093 2096
imp 2097 89
imp 1198 2098
imp 2056 2099
all 2100
all 2101
* 634 5
s 2103
= 463 2104
imp 2105 89
all 2106
imp 2107 89
* 1 2104
+ 2109 122
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
imp 2117 89
imp 2102 2118
imp 2119 89
imp 2120 89
imp 1179 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
= 633 0
= 1 1214
imp 2130 2131
= 279 987
imp 2133 89
all 2134
imp 2135 89
= 7 987
imp 2137 89
all 2138
imp 2139 89
+ 990 5
* 226 365
= 2141 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2140 2147
imp 2148 89
imp 2136 2149
imp 2150 89
imp 2132 2151
imp 2152 89
+ 634 1
= 2154 5
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 204
imp 2164 89
imp 2166 114
imp 2167 89
imp 2165 2168
imp 2169 89
imp 2170 89
imp 2129 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1824 2176
all 2177
all 2178
all 2179
all 2180
= 366 2104
imp 2182 89
all 2183
imp 2184 89
+ 2109 137
= 17 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 2193 89
imp 2102 2194
imp 2195 89
imp 2196 89
imp 1179 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2129 114
imp 2205 2206
all 2207
all 2208
all 2209
all 2210
all 2211
= 179 2003
imp 2213 89
all 2214
imp 2215 89
imp 2216 2099
all 2217
all 2218
s 634
* 2220 5
s 2221
= 463 2222
imp 2223 89
all 2224
imp 2225 89
* 1 2222
+ 2227 122
= 17 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
imp 2235 89
imp 2219 2236
imp 2237 89
imp 2238 89
imp 1179 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
= 1 6
imp 2164 2248
imp 2166 253
imp 2250 89
imp 2249 2251
imp 2252 89
imp 2247 2253
imp 2205 2254
all 2255
all 2256
all 2257
all 2258
all 2259
+ 17 17
s 2261
= 122 2262
* 226 17
+ 2264 1
= 2265 122
imp 2266 89
all 2267
imp 2268 89
s 2264
= 123 2270
imp 2271 89
all 2272
imp 2273 89
* 226 6
= 1 2275
imp 951 2276
= 975 1200
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 667 2282
imp 2283 89
imp 957 2284
imp 2285 89
imp 2277 2286
imp 2287 89
imp 2288 1783
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 118
imp 118 2293
imp 2295 89
imp 2294 2296
imp 2297 89
imp 542 2298
imp 2274 2299
imp 2269 2300
imp 2263 2301
all 2302
all 2303
all 2304
all 2305
+ 5 5
s 2307
= 17 2308
all 1148
imp 2310 89
s 1102
= 25 2312
imp 2313 89
all 2314
imp 2315 89
= 25 137
imp 2317 89
all 2318
imp 2319 89
imp 1639 2099
all 2321
all 2322
imp 2323 1755
imp 2324 89
imp 2325 89
imp 1179 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 1379 201
= 5 25
imp 127 2336
imp 2337 89
imp 2335 2338
imp 2339 89
imp 2334 2340
imp 2320 2341
all 2342
all 2343
imp 2316 2344
imp 2311 2345
imp 2309 2346
all 2347
all 2348
all 2349
imp 2056 1751
all 2351
all 2352
imp 2353 2118
imp 2354 89
imp 2355 89
imp 1179 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
= 17 8
imp 2364 2365
imp 2274 2366
imp 2269 2367
imp 2263 2368
all 2369
all 2370
all 2371
all 2372
+ 122 122
s 2374
= 137 2375
s 226
s 2377
= 2378 0
imp 2379 952
= 279 2378
imp 2381 89
all 2382
imp 2383 89
= 179 2378
imp 2385 89
all 2386
imp 2387 89
* 2378 1
+ 2389 17
= 2390 137
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2384 2397
imp 2398 89
imp 2380 2399
imp 2400 89
imp 2379 557
= 7 2378
imp 2403 89
all 2404
imp 2405 89
* 2378 122
+ 2407 1
= 2408 137
imp 2409 89
imp 2406 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2384 2415
imp 2416 89
imp 2402 2417
imp 2418 89
= 179 1646
imp 2420 89
all 2421
imp 2422 89
imp 2423 2099
all 2424
all 2425
* 1226 5
s 2427
= 463 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 122
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2426 2442
imp 2443 89
imp 2444 89
imp 1179 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
= 5 2377
s 2378
s 2455
s 2456
s 2457
= 2458 0
= 51 137
imp 2459 2460
= 279 2458
imp 2462 89
all 2463
imp 2464 89
= 227 2458
imp 2466 89
all 2467
imp 2468 89
* 2458 1
+ 2470 51
= 2471 633
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2469 2476
imp 2477 89
imp 2465 2478
imp 2479 89
imp 2461 2480
imp 2481 89
imp 2482 89
= 2457 137
imp 2459 2484
+ 2458 1
= 2486 2458
imp 2487 89
all 2488
imp 2489 89
+ 2470 2457
= 2491 633
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2465 2498
imp 2499 89
imp 2485 2500
imp 2501 89
imp 2483 2502
imp 734 2503
imp 2503 734
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2454 2508
imp 2453 2509
imp 2419 2510
imp 2401 2511
imp 2376 2512
all 2513
all 2514
all 2515
all 2516
all 2517
imp 1131 2508
imp 2453 2519
imp 2419 2520
imp 2401 2521
imp 2376 2522
all 2523
all 2524
all 2525
all 2526
all 2527
imp 352 2508
imp 2453 2529
imp 2419 2530
imp 2401 2531
imp 2376 2532
all 2533
all 2534
all 2535
all 2536
all 2537
imp 420 2508
imp 2453 2539
imp 2419 2540
imp 2401 2541
imp 2376 2542
all 2543
all 2544
all 2545
all 2546
all 2547
imp 1639 2021
all 2549
all 2550
imp 2551 1755
imp 2552 89
imp 2553 89
imp 1179 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
= 51 17
imp 2459 2563
= 2471 122
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2469 2569
imp 2570 89
imp 2465 2571
imp 2572 89
imp 2564 2573
imp 2574 89
imp 2575 89
= 2457 17
imp 2459 2577
= 2491 122
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2490 2583
imp 2584 89
imp 2465 2585
imp 2586 89
imp 2578 2587
imp 2588 89
imp 2576 2589
imp 734 2590
imp 2590 734
imp 2592 89
imp 2591 2593
imp 2594 89
imp 2562 2595
imp 2309 2596
all 2597
all 2598
all 2599
* 5 987
s 2601
+ 2602 1
= 2603 1242
imp 2604 89
all 2605
imp 2606 89
+ 1247 2601
= 137 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2607 2613
imp 2614 89
imp 1198 2615
imp 1183 2616
all 2617
all 2618
imp 2619 2037
imp 2620 89
imp 2621 89
imp 1878 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 236
all 2631
all 2632
imp 1943 1813
imp 2634 89
imp 2635 89
imp 1878 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
* 5 1646
s 2645
+ 2646 1
= 2647 1242
imp 2648 89
all 2649
imp 2650 89
+ 1247 2645
= 137 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 1198 2659
imp 2056 2660
all 2661
all 2662
imp 2663 2118
imp 2664 89
imp 2665 89
imp 1878 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
* 1 122
= 5 2675
imp 2676 89
imp 2674 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2644 2682
all 2683
all 2684
all 2685
+ 156 821
+ 567 824
= 2687 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 841 2695
all 2696
all 2697
all 2698
all 2699
= 51 730
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
+ 122 1102
+ 17 713
= 2706 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
= 17 730
imp 2715 89
all 2716
imp 2717 89
imp 2718 734
imp 734 2718
imp 2720 89
imp 2719 2721
imp 2722 89
imp 2714 2723
imp 2723 2714
imp 2725 89
imp 2724 2726
imp 2727 89
all 2728
all 2729
+ 143 821
+ 855 824
= 2731 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 841
all 2740
all 2741
all 2742
all 2743
imp 841 2739
all 2745
all 2746
all 2747
all 2748
= 18 730
imp 2750 89
all 2751
imp 2752 89
imp 2753 2723
imp 2723 2753
imp 2755 89
imp 2754 2756
imp 2757 89
all 2758
all 2759
+ 5 51
= 2761 730
imp 2762 89
all 2763
imp 2764 89
imp 2765 1093
imp 1093 2765
imp 2767 89
imp 2766 2768
imp 2769 89
all 2770
+ 453 158
+ 51 597
= 2772 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 429 2780
imp 204 2781
all 2782
all 2783
+ 17 821
+ 51 824
= 2785 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2718 2793
imp 2718 89
+ 137 824
= 2785 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2795 2803
imp 2804 89
imp 2794 2805
imp 2806 89
imp 1940 2807
all 2808
all 2809
imp 429 2810
imp 204 2811
all 2812
all 2813
imp 259 237
all 2815
imp 259 248
all 2817
= 227 987
imp 2819 89
all 2820
imp 2821 89
= 59 1203
imp 2823 89
all 2824
imp 2825 89
= 1 987
imp 237 2827
imp 2826 2828
all 2829
imp 2830 89
imp 2822 2831
imp 2832 89
= 633 226
imp 2834 89
= 633 328
* 1203 5
+ 122 2837
+ 17 1212
= 2838 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
* 1646 5
+ 453 2847
+ 1203 1990
= 2848 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
+ 51 1212
= 2838 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2859 2867
imp 2867 2859
imp 2869 89
imp 2868 2870
imp 2871 89
= 122 730
imp 2873 89
all 2874
imp 2875 89
imp 2859 2876
imp 2876 2859
imp 2878 89
imp 2877 2879
imp 2880 89
imp 2872 2881
imp 2846 2882
imp 2674 2883
imp 2836 2884
imp 2835 2885
imp 2833 2886
all 2887
all 2888
all 2889
all 2890
all 2891
all 2892
imp 506 89
imp 1157 89
all 2895
hyp
spec 593 1 2897
spec 592 226 2898
+ 453 668
+ 226 786
= 2900 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
= 51 5
imp 2459 2912
= 2471 17
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2469 2918
imp 2919 89
imp 2465 2920
imp 2921 89
imp 2913 2922
imp 2923 89
imp 2924 89
= 2457 5
imp 2459 2926
= 2491 17
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2490 2932
imp 2933 89
imp 2465 2934
imp 2935 89
imp 2927 2936
imp 2937 89
imp 2925 2938
imp 2911 2939
imp 2939 2911
imp 2941 89
imp 2940 2942
imp 2943 89
imp 2562 89
all 2945
imp 2080 1739
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 1255
imp 2951 89
imp 2953 1269
imp 2954 89
imp 2952 2955
imp 2956 89
imp 1198 2957
imp 1639 2958
all 2959
all 2960
imp 2961 1755
imp 2962 89
imp 2963 89
imp 1179 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
all 2975
spec 1865 5 2897
spec 2976 1 2977
spec 1863 1 2978
+ 453 821
+ 226 824
= 2980 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 2590
imp 2590 2991
imp 2993 89
imp 2992 2994
imp 2995 89
* 5 226
s 2997
+ 2998 1
= 2999 1242
imp 3000 89
all 3001
imp 3002 89
+ 1247 2997
= 137 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3003 3009
imp 3010 89
imp 1198 3011
imp 2056 3012
all 3013
all 3014
imp 3015 2118
imp 3016 89
imp 3017 89
imp 1878 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 1639 3012
all 3029
all 3030
imp 3031 1755
imp 3032 89
imp 3033 89
imp 1878 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
spec 1978 226 2897
spec 3045 5 3046
+ 453 988
+ 226 990
= 3048 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
= 51 122
imp 2459 3060
= 2471 137
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 2469 3066
imp 3067 89
imp 2465 3068
imp 3069 89
imp 3061 3070
imp 3071 89
imp 3072 89
= 2457 122
imp 2459 3074
= 2491 137
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 2490 3080
imp 3081 89
imp 2465 3082
imp 3083 89
imp 3075 3084
imp 3085 89
imp 3073 3086
imp 3059 3087
imp 3087 3059
imp 3089 89
imp 3088 3090
imp 3091 89
+ 1646 1646
* 5 3093
s 3094
+ 3095 1
= 3096 1242
imp 3097 89
all 3098
imp 3099 89
+ 1247 3094
= 137 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3100 3106
imp 3107 89
imp 1198 3108
imp 2056 3109
all 3110
all 3111
imp 3112 2118
imp 3113 89
imp 3114 89
imp 1878 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
+ 1679 1679
* 5 3126
s 3127
+ 3128 1
= 3129 1242
imp 3130 89
all 3131
imp 3132 89
+ 1247 3127
= 137 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3133 3139
imp 3140 89
imp 1198 3141
imp 1639 3142
all 3143
all 3144
imp 3145 1755
imp 3146 89
imp 3147 89
imp 1878 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
spec 1978 2261 2897
spec 3159 5 3160
+ 453 2837
+ 226 1212
= 3162 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 2503
imp 2503 3173
imp 3175 89
imp 3174 3176
imp 3177 89
imp 2876 2503
imp 2503 2876
imp 3180 89
imp 3179 3181
= 2154 2428
imp 3183 89
all 3184
imp 3185 89
+ 2433 633
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 3194 89
imp 2426 3195
imp 3196 89
imp 3197 89
imp 1179 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
+ 137 137
s 3207
= 633 3208
= 179 1679
imp 3210 89
all 3211
imp 3212 89
= 2059 0
imp 3214 1201
v n11
= 279 3216
imp 3217 89
all 3218
imp 3219 89
= 7 3216
imp 3221 89
all 3222
imp 3223 89
* 3216 1
+ 3225 5
= 3226 1214
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
imp 3220 3233
imp 3234 89
imp 3215 3235
imp 3236 89
s 2059
+ 3238 1
= 3239 5
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 1255
imp 3249 89
imp 3251 1269
imp 3252 89
imp 3250 3253
imp 3254 89
imp 1198 3255
imp 3213 3256
all 3257
all 3258
* 2003 5
s 3260
= 463 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 122
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 3259 3275
imp 3276 89
imp 3277 89
imp 1179 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
= 51 633
imp 2459 3287
= 2471 987
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 2469 3293
imp 3294 89
imp 2465 3295
imp 3296 89
imp 3288 3297
imp 3298 89
imp 3299 89
= 2457 633
imp 2459 3301
= 2491 987
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 2490 3307
imp 3308 89
imp 2465 3309
imp 3310 89
imp 3302 3311
imp 3312 89
imp 3300 3313
imp 734 3314
imp 3314 734
imp 3316 89
imp 3315 3317
imp 3318 89
imp 3286 3319
imp 3209 3320
= 987 2308
= 3216 0
imp 3323 1201
v n12
= 279 3325
imp 3326 89
all 3327
imp 3328 89
= 7 3325
imp 3330 89
all 3331
imp 3332 89
* 3325 1
+ 3334 5
= 3335 1214
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3329 3342
imp 3343 89
imp 3324 3344
imp 3345 89
imp 3346 2009
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 1255
imp 3351 89
imp 3353 1269
imp 3354 89
imp 3352 3355
imp 3356 89
imp 1198 3357
imp 1639 3358
all 3359
all 3360
imp 3361 1755
imp 3362 89
imp 3363 89
imp 1179 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
= 51 987
imp 2459 3373
= 2471 1203
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 2469 3379
imp 3380 89
imp 2465 3381
imp 3382 89
imp 3374 3383
imp 3384 89
imp 3385 89
= 2457 987
imp 2459 3387
= 2491 1203
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 2490 3393
imp 3394 89
imp 2465 3395
imp 3396 89
imp 3388 3397
imp 3398 89
imp 3386 3399
imp 734 3400
imp 3400 734
imp 3402 89
imp 3401 3403
imp 3404 89
imp 3372 3405
imp 3322 3406
all 3407
spec 2599 137 2897
spec 3408 122 3409
spec 3321 17 3410
mp 2376 3411 2897
mp 3206 3412 2897
mp 3179 2897 2897
intro 3414
intro 3415
mp 3182 3413 3416
intro 3417
dne 3418
imp 3173 2876
imp 2876 3173
imp 3421 89
imp 3420 3422
+ 122 988
+ 51 990
= 3424 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3173 3432
imp 3432 3173
imp 3434 89
imp 3433 3435
imp 3436 89
+ 17 990
= 3424 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
= 137 226
imp 3446 89
= 227 633
imp 3448 89
all 3449
imp 3450 89
= 59 987
imp 3452 89
all 3453
imp 3454 89
= 1 633
imp 237 3456
imp 3455 3457
all 3458
imp 3459 89
imp 3451 3460
imp 3461 89
imp 2423 3142
all 3463
all 3464
imp 3465 2442
imp 3466 89
imp 3467 89
imp 1878 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
+ 137 2837
= 3477 2839
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
+ 226 1990
= 2848 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 3477 2860
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3495 3502
imp 3502 3495
imp 3504 89
imp 3503 3505
imp 3506 89
= 137 730
imp 3508 89
all 3509
imp 3510 89
imp 3495 3511
imp 3511 3495
imp 3513 89
imp 3512 3514
imp 3515 89
imp 3507 3516
imp 3484 3517
imp 3476 3518
imp 3209 3519
imp 2835 3520
imp 2833 3521
= 227 1203
imp 3523 89
all 3524
imp 3525 89
= 59 1646
imp 3527 89
all 3528
imp 3529 89
= 1 1203
imp 237 3531
imp 3530 3532
all 3533
imp 3534 89
imp 3526 3535
imp 3536 89
= 987 226
imp 3538 89
+ 633 633
s 3540
= 987 3541
+ 2059 2059
* 5 3543
s 3544
+ 3545 1
= 3546 1242
imp 3547 89
all 3548
imp 3549 89
+ 1247 3544
= 137 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
imp 1198 3558
imp 3213 3559
all 3560
all 3561
imp 3562 3275
imp 3563 89
imp 3564 89
imp 1878 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
+ 122 2847
+ 17 1990
= 3574 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
* 1679 5
+ 453 3583
+ 226 1720
= 3584 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
+ 51 1990
= 3574 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3595 3603
imp 3603 3595
imp 3605 89
imp 3604 3606
imp 3607 89
= 633 730
imp 3609 89
all 3610
imp 3611 89
imp 3595 3612
imp 3612 3595
imp 3614 89
imp 3613 3615
imp 3616 89
imp 3608 3617
imp 3582 3618
imp 3573 3619
imp 3542 3620
imp 3539 3621
imp 3537 3622
all 3623
= 227 1646
imp 3625 89
all 3626
imp 3627 89
= 59 1679
imp 3629 89
all 3630
imp 3631 89
= 1 1646
imp 237 3633
imp 3632 3634
all 3635
imp 3636 89
imp 3628 3637
imp 3638 89
= 1203 226
imp 3640 89
+ 987 987
s 3642
= 1203 3643
+ 3216 3216
* 5 3645
s 3646
+ 3647 1
= 3648 1242
imp 3649 89
all 3650
imp 3651 89
+ 1247 3646
= 137 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3652 3658
imp 3659 89
imp 1198 3660
imp 2056 3661
all 3662
all 3663
imp 3664 2118
imp 3665 89
imp 3666 89
imp 1878 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
+ 122 3583
+ 17 1720
= 3676 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
* 2059 5
+ 453 3685
+ 226 2068
= 3686 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
+ 51 1720
= 3676 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3697 3705
imp 3705 3697
imp 3707 89
imp 3706 3708
imp 3709 89
imp 3697 2876
imp 2876 3697
imp 3712 89
imp 3711 3713
imp 3714 89
imp 3710 3715
imp 3684 3716
imp 3675 3717
imp 3644 3718
imp 3641 3719
imp 3639 3720
all 3721
all 3722
= 227 1679
imp 3724 89
all 3725
imp 3726 89
= 59 2059
imp 3728 89
all 3729
imp 3730 89
= 1 1679
imp 237 3732
imp 3731 3733
all 3734
imp 3735 89
imp 3727 3736
imp 3737 89
= 1646 226
imp 3739 89
= 1646 328
+ 122 3685
+ 17 2068
= 3742 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
* 3216 5
+ 453 3751
+ 226 3225
= 3752 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
+ 51 2068
= 3742 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3763 3771
imp 3771 3763
imp 3773 89
imp 3772 3774
imp 3775 89
imp 3763 2876
imp 2876 3763
imp 3778 89
imp 3777 3779
imp 3780 89
imp 3776 3781
imp 3750 3782
imp 2674 3783
imp 3741 3784
imp 3740 3785
imp 3738 3786
all 3787
all 3788
all 3789
= 227 2059
imp 3791 89
all 3792
imp 3793 89
= 59 3216
imp 3795 89
all 3796
imp 3797 89
= 1 2059
imp 237 3799
imp 3798 3800
all 3801
imp 3802 89
imp 3794 3803
imp 3804 89
= 1679 226
imp 3806 89
= 1679 328
+ 122 3751
+ 17 3225
= 3809 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
* 3325 5
+ 453 3818
+ 1203 3334
= 3819 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
+ 51 3225
= 3809 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3830 3838
imp 3838 3830
imp 3840 89
imp 3839 3841
imp 3842 89
imp 3830 2876
imp 2876 3830
imp 3845 89
imp 3844 3846
imp 3847 89
imp 3843 3848
imp 3817 3849
imp 2674 3850
imp 3808 3851
imp 3807 3852
imp 3805 3853
all 3854
all 3855
all 3856
all 3857
spec 2892 137 2897
spec 3858 226 3859
spec 3790 2374 3860
spec 3723 17 3861
spec 3624 5 3862
spec 3522 1 3863
mp 3462 3864 2897
mp 3447 3865 2897
mp 2376 3866 2897
mp 3123 3867 2897
imp 2423 3012
all 3869
all 3870
= 366 2428
imp 3872 89
all 3873
imp 3874 89
+ 2433 137
= 17 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3883 89
imp 3871 3884
imp 3885 89
imp 3886 89
imp 1878 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
= 824 226
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
= 990 226
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3213 3012
all 3906
all 3907
= 2154 3261
imp 3909 89
all 3910
imp 3911 89
+ 3266 633
= 17 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
imp 3920 89
imp 3908 3921
imp 3922 89
imp 3923 89
imp 1878 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
= 1227 3261
imp 3933 89
all 3934
imp 3935 89
+ 3266 987
= 17 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3936 3942
imp 3943 89
imp 3944 89
imp 3259 3945
imp 3946 89
imp 3947 89
imp 1179 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3476 3484
imp 3956 3957
imp 3932 3958
imp 3905 3959
imp 3209 3960
imp 2833 3961
= 1212 226
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
= 179 2059
imp 3968 89
all 3969
imp 3970 89
imp 3971 3012
all 3972
all 3973
* 1733 5
s 3975
= 1227 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 987
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
imp 3989 89
imp 3974 3990
imp 3991 89
imp 3992 89
imp 1878 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
s 3216
+ 4002 1
= 4003 5
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 3346 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 1255
imp 4013 89
imp 4015 1269
imp 4016 89
imp 4014 4017
imp 4018 89
imp 1198 4019
imp 3971 4020
all 4021
all 4022
= 366 3976
imp 4024 89
all 4025
imp 4026 89
+ 3981 137
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
imp 4035 89
imp 4023 4036
imp 4037 89
imp 4038 89
imp 1179 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 1639 3559
all 4048
all 4049
imp 4050 1755
imp 4051 89
imp 4052 89
imp 1878 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
+ 633 2847
= 4062 3575
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4061 4069
imp 4047 4070
imp 4001 4071
imp 3967 4072
imp 3542 4073
imp 3537 4074
all 4075
= 1990 226
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
= 179 3216
imp 4082 89
all 4083
imp 4084 89
imp 4085 3012
all 4086
all 4087
* 2081 5
s 4089
= 2154 4090
imp 4091 89
all 4092
imp 4093 89
* 1 4090
+ 4095 633
= 17 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4094 4101
imp 4102 89
imp 4103 89
imp 4088 4104
imp 4105 89
imp 4106 89
imp 1878 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
= 3325 0
imp 4116 1201
v n13
= 279 4118
imp 4119 89
all 4120
imp 4121 89
= 7 4118
imp 4123 89
all 4124
imp 4125 89
* 4118 1
+ 4127 5
= 4128 1214
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
imp 4122 4135
imp 4136 89
imp 4117 4137
imp 4138 89
s 3325
+ 4140 1
= 4141 5
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 1255
imp 4151 89
imp 4153 1269
imp 4154 89
imp 4152 4155
imp 4156 89
imp 1198 4157
imp 4085 4158
all 4159
all 4160
= 366 4090
imp 4162 89
all 4163
imp 4164 89
+ 4095 137
= 17 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4165 4171
imp 4172 89
imp 4173 89
imp 4161 4174
imp 4175 89
imp 4176 89
imp 1179 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 1639 3661
all 4186
all 4187
imp 4188 1755
imp 4189 89
imp 4190 89
imp 1878 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
+ 137 3583
= 4200 3677
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4199 4207
imp 4185 4208
imp 4115 4209
imp 4081 4210
imp 3644 4211
imp 3639 4212
all 4213
all 4214
= 1646 2375
= 1720 226
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 3871 3195
imp 4222 89
imp 4223 89
imp 1878 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
= 4118 0
imp 4233 1201
v n14
= 279 4235
imp 4236 89
all 4237
imp 4238 89
= 7 4235
imp 4240 89
all 4241
imp 4242 89
* 4235 1
+ 4244 5
= 4245 1214
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4243 4250
imp 4251 89
imp 4239 4252
imp 4253 89
imp 4234 4254
imp 4255 89
imp 4256 2087
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 1255
imp 4261 89
imp 4263 1269
imp 4264 89
imp 4262 4265
imp 4266 89
imp 1198 4267
imp 2423 4268
all 4269
all 4270
imp 4271 3884
imp 4272 89
imp 4273 89
imp 1179 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 1639 3109
all 4283
all 4284
imp 4285 1755
imp 4286 89
imp 4287 89
imp 1878 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
+ 137 3685
= 4297 3743
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4296 4304
imp 4282 4305
imp 4232 4306
imp 4221 4307
imp 4216 4308
imp 3738 4309
all 4310
all 4311
all 4312
= 1679 2375
= 2068 633
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
* 5 1679
s 4320
+ 4321 1
= 4322 1242
imp 4323 89
all 4324
imp 4325 89
+ 1247 4320
= 137 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 1198 4334
imp 2423 4335
all 4336
all 4337
imp 4338 3195
imp 4339 89
imp 4340 89
imp 1878 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 4235 0
* 1679 178
= 1 4351
imp 4350 4352
v n15
= 279 4354
imp 4355 89
all 4356
imp 4357 89
= 7 4354
imp 4359 89
all 4360
imp 4361 89
* 4354 1
+ 4363 5
* 2059 328
= 4364 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4362 4370
imp 4371 89
imp 4358 4372
imp 4373 89
imp 4353 4374
imp 4375 89
imp 4376 2087
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 1255
imp 4381 89
imp 4383 1269
imp 4384 89
imp 4382 4385
imp 4386 89
imp 1198 4387
imp 2423 4388
all 4389
all 4390
imp 4391 3884
imp 4392 89
imp 4393 89
imp 1179 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
+ 137 3751
= 4403 3810
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4296 4410
imp 4402 4411
imp 4349 4412
imp 4319 4413
imp 4314 4414
imp 3805 4415
all 4416
all 4417
all 4418
all 4419
= 633 2375
= 990 633
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 3214 4352
= 3226 4365
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 3224 4432
imp 4433 89
imp 3220 4434
imp 4435 89
imp 4427 4436
imp 4437 89
imp 4438 2087
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 1255
imp 4443 89
imp 4445 1269
imp 4446 89
imp 4444 4447
imp 4448 89
imp 1198 4449
imp 2423 4450
all 4451
all 4452
imp 4453 3884
imp 4454 89
imp 4455 89
imp 1179 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4296 3484
imp 4464 4465
imp 4349 4466
imp 4426 4467
imp 4421 4468
imp 2833 4469
all 4470
all 4471
all 4472
all 4473
all 4474
spec 4475 137 2897
spec 4420 226 4476
spec 4313 122 4477
spec 4215 5 4478
spec 4076 17 4479
spec 3962 1 4480
mp 3462 4481 2897
mp 2376 4482 2897
mp 3900 4483 2897
mp 3895 4484 2897
mp 3206 4485 2897
mp 3123 4486 2897
mp 3445 3868 4487
= 122 0
imp 703 4489
* 226 137
+ 4491 1
= 4492 633
imp 4493 89
imp 712 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 708 4499
imp 4500 89
imp 4490 4501
imp 4502 89
+ 226 988
+ 0 990
= 4504 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
+ 226 2837
+ 0 1212
= 4514 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 703 951
* 226 633
+ 4525 1
= 4526 987
imp 4527 89
imp 712 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 708 4533
imp 4534 89
imp 4524 4535
imp 4536 89
imp 3908 3275
imp 4538 89
imp 4539 89
imp 1878 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
+ 17 2837
= 4549 2860
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 3495 4556
imp 4556 3495
imp 4558 89
imp 4557 4559
imp 4560 89
imp 4548 4561
imp 4537 4562
imp 4523 4563
imp 2833 4564
+ 226 2847
+ 0 1990
= 4566 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 703 420
= 2265 1203
imp 4577 89
imp 712 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 708 4583
imp 4584 89
imp 4576 4585
imp 4586 89
+ 17 2847
= 4588 3596
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 3595 4595
imp 4595 3595
imp 4597 89
imp 4596 4598
imp 4599 89
imp 3042 4600
imp 4587 4601
imp 4575 4602
imp 3537 4603
all 4604
= 227 122
imp 4606 89
all 4607
imp 4608 89
imp 237 595
imp 1485 4610
all 4611
imp 4612 89
imp 4609 4613
imp 4614 89
+ 226 668
+ 0 786
= 4616 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 712 2267
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 708 4630
imp 4631 89
imp 4576 4632
imp 4633 89
+ 51 786
= 795 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 2991 4642
imp 4642 2991
imp 4644 89
imp 4643 4645
imp 4646 89
imp 3042 4647
imp 4634 4648
imp 4625 4649
imp 4615 4650
all 4651
all 4652
+ 633 668
= 4654 4617
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 1639 2660
all 4663
all 4664
imp 4665 1755
imp 4666 89
imp 4667 89
imp 1878 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
+ 987 824
= 2980 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 4642
imp 4642 4687
imp 4689 89
imp 4688 4690
imp 4691 89
imp 4676 4692
imp 4634 4693
imp 4662 4694
imp 4615 4695
all 4696
all 4697
all 4698
all 4699
= 227 137
imp 4701 89
all 4702
imp 4703 89
= 1 137
imp 237 4705
imp 1372 4706
all 4707
imp 4708 89
imp 4704 4709
imp 4710 89
+ 987 821
+ 0 824
= 4712 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
+ 51 17
= 4722 122
imp 1364 4723
= 138 51
imp 4725 89
all 4726
imp 4727 89
imp 4728 557
imp 4729 89
imp 4724 4730
imp 4731 89
= 2265 137
imp 4733 89
imp 712 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 708 4739
imp 4740 89
imp 4576 4741
imp 4742 89
imp 1639 4335
all 4744
all 4745
imp 4746 1755
imp 4747 89
imp 4748 89
imp 1878 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 2803 89
imp 4758 2793
imp 4757 4759
imp 4743 4760
imp 4732 4761
imp 4721 4762
imp 4711 4763
all 4764
all 4765
all 4766
all 4767
all 4768
imp 4769 89
imp 4700 4770
imp 4771 89
imp 4772 89
imp 1672 4773
mp 4772 2897 2897
intro 4775
intro 4776
mp 4774 2897 4777
intro 4778
dne 4779
mp 4700 2897 2897
intro 4781
intro 4782
mp 4771 4780 4783
intro 4784
dne 4785
spec 4699 226 4786
spec 4653 137 4787
spec 4605 122 4788
spec 4565 5 4789
mp 3462 4790 2897
= 4549 4515
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
= 990 5
imp 4799 89
all 4800
imp 4801 89
imp 4798 4802
spec 783 137 2897
spec 4803 226 4804
mp 4512 4805 2897
mp 3899 2897 4806
intro 4807
mp 4513 4791 4808
mp 4503 4809 2897
mp 3895 4810 2897
mp 3437 4488 4811
mp 3420 2897 2897
intro 4813
intro 4814
mp 3423 4812 4815
intro 4816
dne 4817
mp 3173 4818 2897
mp 2876 3419 4819
intro 4820
mp 3174 2897 4821
mp 3421 2897 2897
intro 4823
intro 4824
mp 3423 4812 4825
intro 4826
dne 4827
mp 3180 2897 2897
intro 4829
intro 4830
mp 3182 3413 4831
intro 4832
dne 4833
mp 2503 4834 2897
mp 2876 4828 4835
intro 4836
mp 3175 4822 4837
intro 4838
mp 3178 2897 4839
intro 4840
gen 4841
mp 3125 3161 4842
intro 4843
dne 4844
mp 3092 2897 4845
intro 4846
gen 4847
mp 3028 3047 4848
intro 4849
dne 4850
mp 2996 2897 4851
intro 4852
gen 4853
mp 2946 2979 4854
intro 4855
dne 4856
intro 4857
= 17 226
imp 4859 89
= 1146 122
imp 4861 89
imp 712 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 708 4867
imp 4868 89
imp 1145 4869
imp 4870 89
= 17 1158
imp 4871 4872
imp 4860 4873
imp 4615 4874
spec 1163 5 2897
spec 4875 1 4876
mp 244 4877 2897
mp 1132 4878 2897
mp 1157 4879 2897
mp 1159 4858 4880
mp 2944 2897 4881
intro 4882
gen 4883
mp 2896 2899 4884
intro 4885
dne 4886
intro 4887
imp 506 507
imp 507 506
imp 4890 89
imp 4889 4891
spec 271 1 2897
spec 270 226 4893
mp 259 4894 2897
mp 513 4895 2897
mp 4889 2897 2897
intro 4897
intro 4898
mp 4892 4896 4899
intro 4900
dne 4901
mp 506 4902 2897
mp 507 2897 4903
intro 4904
mp 2894 4888 4905
intro 4906
intro 4907
intro 4908
intro 4909
gen 4910
intro 4911
= 122 51
= 987 1
= 203 226
refl 122
law 4916
subst 4705 122 51 2897 4917
refl 226
law 4919
subst 4915 51 122 4918 4920
subst 4914 328 226 4921 2897
mp 2834 2897 4922
intro 4923
= 366 987
imp 4925 89
all 4926
imp 4927 89
+ 633 2837
= 4929 2860
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
+ 987 2847
= 4937 3575
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
= 2154 1203
imp 4945 89
all 4946
imp 4947 89
= 137 1
imp 1211 4949
imp 4948 4950
imp 4944 4951
imp 1989 114
imp 2423 4953
imp 3684 4954
all 4955
spec 900 633 2897
spec 4956 122 4957
spec 4952 51 4958
= 4929 2839
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
+ 122 1990
= 4937 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 3582 4944
imp 4974 4975
+ 1203 3583
+ 122 1720
= 4977 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
= 4977 3677
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 3684 4992
imp 4985 4993
all 4994
+ 122 2068
= 4297 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 3750 4304
imp 5003 5004
all 5005
all 5006
spec 922 633 2897
spec 5007 122 5008
spec 4995 1 5009
spec 4976 51 5010
+ 633 1212
= 4549 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
= 4588 4967
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 3582 5026
+ 17 3583
= 5028 4978
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 3684 5035
all 5036
spec 806 633 2897
spec 5037 1 5038
spec 5027 122 5039
imp 2876 89
imp 2876 4556
imp 5041 5019
imp 5043 89
imp 5042 5044
imp 4338 2442
imp 5046 89
imp 5047 89
imp 1878 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 3511 4595
imp 3511 89
+ 987 1990
= 4588 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5058 5066
imp 5067 89
imp 5057 5068
imp 5069 89
imp 5056 5070
* 5 2059
s 5072
+ 5073 1
= 5074 1242
imp 5075 89
all 5076
imp 5077 89
+ 1247 5072
= 137 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5078 5084
imp 5085 89
imp 1198 5086
imp 1639 5087
all 5088
all 5089
imp 5090 1755
imp 5091 89
imp 5092 89
imp 1878 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
= 5028 3698
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 2718 5108
+ 1203 1720
= 5028 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 2795 5117
imp 5118 89
imp 5109 5119
imp 5120 89
imp 5101 5121
all 5122
= 987 203
+ 17 3685
= 5125 3764
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 2718 5132
+ 137 2068
= 5125 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 2795 5141
imp 5142 89
imp 5133 5143
imp 5144 89
imp 1940 5145
all 5146
all 5147
imp 429 5148
imp 5124 5149
spec 2813 633 2897
spec 5150 122 5151
mp 2836 5152 2897
= 0 122
imp 5154 89
= 2 137
imp 5156 89
all 5157
imp 5158 89
= 0 1
imp 5160 89
imp 5161 429
imp 107 5162
spec 220 0 2897
spec 5163 122 5164
spec 107 122 2897
mp 5159 5165 5166
= 633 51
spec 2815 633 2897
mp 2833 5169 2897
= 203 51
subst 4705 122 0 2897 4917
refl 51
law 5173
subst 5171 0 122 5172 5174
subst 4914 328 51 5175 2897
mp 5168 5170 5176
intro 5177
refl 0
law 5179
subst 201 0 122 2897 5180
mp 4489 5178 5181
intro 5182
mp 5155 5167 5183
mp 1364 5153 5184
spec 5123 17 5185
spec 5071 1 5186
mp 2674 5187 2897
mp 5043 2897 2897
intro 5189
intro 5190
mp 5045 5188 5191
intro 5192
dne 5193
mp 5041 5194 2897
mp 5019 5040 5195
mp 4966 5011 5196
+ 122 1212
= 4549 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
+ 137 1990
= 3574 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
+ 137 2847
= 5214 3575
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 3582
imp 5213 5222
= 4200 4978
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 3684 4207
imp 5230 5231
all 5232
spec 5007 1 5008
spec 5233 5 5234
spec 5223 51 5235
= 4588 5206
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5221 5243
spec 5037 5 5038
spec 5244 1 5245
mp 2846 5246 2897
mp 5205 5236 5247
mp 2868 2897 2897
intro 5249
intro 5250
mp 2871 2897 5251
intro 5252
dne 5253
mp 2859 5254 2897
mp 2867 5248 5255
mp 4556 5197 5256
mp 4936 4959 5257
refl 633
law 5259
subst 2827 633 328 2897 5260
spec 102 328 2897
subst 2158 328 633 5261 5262
mp 4928 5258 5263
spec 2817 633 2897
mp 2833 5265 2897
mp 2822 5264 5266
mp 4913 4924 5267
intro 5268
dne 5269
intro 5270
mp 2877 2897 5271
mp 2869 2897 2897
intro 5273
intro 5274
mp 2871 2897 5275
intro 5276
dne 5277
= 5214 4967
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 3582 5221
imp 5285 5286
+ 633 3583
= 5288 4978
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
= 5288 3677
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 3684 5302
imp 5295 5303
all 5304
spec 5007 5 5008
spec 5305 1 5306
spec 5287 51 5307
mp 2846 5308 2897
mp 5042 2897 2897
intro 5310
intro 5311
mp 5045 5188 5312
intro 5313
dne 5314
mp 2876 5315 2897
mp 4556 5309 5316
mp 2867 5278 5317
intro 5318
mp 2878 5272 5319
intro 5320
intro 5321
intro 5322
intro 5323
intro 5324
intro 5325
intro 5326
gen 5327
gen 5328
gen 5329
gen 5330
gen 5331
gen 5332
mp 2893 4912 5333
intro 5334
mp 248 2897 2897
intro 5336
intro 5337
mp 258 2897 5338
intro 5339
dne 5340
intro 5341
gen 5342
mp 2818 5335 5343
intro 5344
= 51 1
imp 5346 89
imp 248 5347
spec 199 51 2897
spec 5348 1 5349
mp 248 5350 5341
refl 1
law 5352
subst 253 1 51 2897 5353
mp 5346 5351 5354
intro 5355
intro 5356
gen 5357
mp 2816 5345 5358
intro 5359
= 178 730
imp 5361 89
all 5362
imp 5363 89
imp 5364 2793
imp 5364 89
imp 5366 2803
imp 5367 89
imp 5365 5368
imp 5369 89
imp 2644 5370
all 5371
imp 2809 5372
all 5373
= 0 730
imp 5375 89
all 5376
imp 5377 89
imp 5378 4642
imp 5378 89
imp 5380 803
imp 5381 89
imp 5379 5382
imp 5383 89
imp 2630 5384
all 5385
ind 2809
imp 1183 1926
all 5388
all 5389
imp 5390 2037
imp 5391 89
imp 5392 89
imp 1878 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 236
spec 2632 5 2897
spec 5402 1 5403
mp 2630 5404 2897
subst 253 1 51 5405 5353
= 2785 903
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
spec 932 17 2897
spec 5413 51 5414
subst 2793 51 1 5406 5415
intro 5416
mp 5379 2897 5417
+ 0 0
= 0 5419
spec 5376 0 2897
= 1 5419
add0 0
law 5423
refl 5419
law 5425
subst 5422 5419 0 5424 5426
mp 5420 5421 5427
intro 5428
mp 5378 2897 5429
intro 5430
dne 5431
intro 5432
mp 5381 5418 5433
intro 5434
intro 5435
gen 5436
mp 5386 5387 5437
imp 2216 2660
all 5439
all 5440
imp 5441 2236
imp 5442 89
imp 5443 89
imp 1878 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
* 1 137
= 5 5453
imp 5454 89
imp 5056 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5452 5460
imp 1793 4335
all 5462
all 5463
imp 5464 1813
imp 5465 89
imp 5466 89
imp 1878 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 2056 5087
all 5476
all 5477
imp 5478 2118
imp 5479 89
imp 5480 89
imp 1878 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
* 1 633
= 5 5490
imp 5491 89
imp 5489 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5475 5497
all 5498
spec 2685 17 2897
spec 5499 5 5500
spec 5461 1 5501
mp 2644 5502 2897
= 328 730
imp 5504 89
all 5505
imp 5506 89
imp 5507 3432
imp 5507 89
+ 633 990
= 3424 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5509 5517
imp 5518 89
imp 5508 5519
imp 5520 89
refl 5
law 5522
subst 238 5 2675 2897 5523
* 633 633
+ 5525 988
= 5526 3425
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
* 17 633
+ 5534 988
+ 5525 990
= 5535 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
* 122 987
+ 5544 2837
* 987 987
+ 5546 1212
= 5545 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
+ 5546 2837
= 5555 2839
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
= 5545 2839
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5562 5569
imp 5554 5570
* 137 1203
+ 5572 2847
= 5573 4967
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
= 5573 3575
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 3582 5587
imp 5580 5588
all 5589
* 122 122
all 5233
spec 922 137 2897
spec 5592 2675 5593
spec 5590 5591 5594
spec 5571 51 5595
+ 17 988
= 5597 5510
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
+ 987 1212
= 2838 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
+ 567 2837
* 987 17
+ 5614 1212
= 5613 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5612 5622
+ 156 2847
+ 567 1990
= 5624 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5285 5632
all 5633
+ 156 3583
+ 567 1720
= 5635 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5230 5643
all 5644
all 5645
spec 2699 137 2897
spec 5646 1 5647
spec 5634 122 5648
spec 5623 122 5649
= 5597 3425
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 2876 5657
imp 5041 5604
imp 5659 89
imp 5658 5660
imp 3511 4556
= 4549 5605
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5058 5669
imp 5670 89
imp 5662 5671
imp 5672 89
imp 5056 5673
spec 5674 1 2897
mp 2674 5675 2897
mp 5659 2897 2897
intro 5677
intro 5678
mp 5661 5676 5679
intro 5680
dne 5681
+ 122 51
= 5683 730
imp 5684 89
all 5685
imp 5686 89
imp 5687 5041
imp 5041 5687
imp 5689 89
imp 5688 5690
spec 2770 17 2897
mp 5688 2897 2897
intro 5693
intro 5694
mp 5691 5692 5695
intro 5696
dne 5697
+ 17 51
= 328 1
= 1 5683
+ 1 122
= 123 5702
spec 15 17 2897
spec 5703 51 5704
refl 5699
law 5706
subst 5701 5699 4722 5705 5707
= 5683 1
+ 17 0
s 5710
+ 122 0
s 5712
= 5713 203
add0 17
law 5715
refl 5711
law 5717
subst 5714 5710 17 5716 5718
addS 17 0
law 5720
subst 5709 5711 178 5719 5721
subst 5701 5699 178 5722 5707
subst 5700 5699 4722 5705 5723
subst 5700 4722 5699 5708 5724
subst 734 178 5699 5725 2897
mp 5687 5698 5726
mp 5041 5682 5727
mp 5604 5650 5728
mp 5543 5596 5729
= 137 328
= 633 203
= 3162 2860
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 429 5739
imp 5732 5740
spec 2783 137 2897
spec 5741 122 5742
mp 5731 5743 2897
mp 1364 5744 2897
mp 5533 5730 5745
subst 4556 2675 5 5524 5746
intro 5747
mp 5508 2897 5748
* 51 122
spec 56 122 2897
* 51 987
+ 5752 1212
= 4549 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
refl 2675
law 5761
* 51 17
+ 5763 1212
= 5613 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 2867 5771
spec 5634 51 5648
spec 5772 122 5773
mp 5658 2897 2897
intro 5775
intro 5776
mp 5661 5676 5777
intro 5778
dne 5779
= 1 328
refl 178
law 5782
subst 5781 178 4722 5724 5783
subst 5709 4722 178 5784 5705
mp 5689 2897 2897
intro 5786
intro 5787
mp 5691 5692 5788
intro 5789
dne 5790
mp 5041 5791 2897
subst 734 5699 178 5785 5792
mp 5507 2897 5793
intro 5794
dne 5795
mp 2876 5780 5796
mp 5657 5774 5797
subst 5760 2675 2675 5762 5798
subst 5569 5750 122 5751 5799
subst 5669 2675 5 5524 5800
intro 5801
mp 5518 5749 5802
intro 5803
intro 5804
mp 2676 2897 2897
intro 5806
intro 5807
mp 2678 2897 5808
intro 5809
dne 5810
mp 2676 5805 5811
intro 5812
mp 2674 2897 2897
intro 5814
intro 5815
mp 2678 2897 5816
intro 5817
dne 5818
mp 2674 5813 5819
intro 5820
mp 2679 5821 2897
mp 5521 2897 5822
intro 5823
gen 5824
mp 2681 5503 5825
intro 5826
dne 5827
intro 5828
gen 5829
intro 5830
gen 5831
mp 5374 5438 5832
intro 5833
intro 5834
gen 5835
gen 5836
mp 2814 5360 5837
intro 5838
spec 514 1 2897
mp 429 5840 2897
+ 5591 668
= 5842 4635
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
* 122 0
+ 453 5850
= 5851 2773
imp 5852 89
all 5853
imp 5854 89
spec 5847 0 2897
* 17 0
+ 299 5857
+ 51 70
= 5858 5859
spec 5853 1 2897
* 1 0
+ 453 5862
+ 51 64
= 5863 5864
refl 17
law 5866
subst 595 17 6 2897 5867
* 1 1
* 203 0
+ 5869 5870
* 203 5
+ 51 5872
= 5871 5873
subst 238 5 203 2897 5523
* 1238 0
+ 302 5876
= 5877 1
+ 1 5869
+ 1 5879
+ 51 5880
s 203
* 5882 1
+ 51 5883
* 1238 5
+ 51 5885
= 1 5886
= 5886 279
= 5885 1
+ 51 279
* 5890 1
+ 51 5
+ 51 5892
* 5893 5
= 5894 1
* 279 1
+ 55 5896
* 5892 5
+ 1165 5898
= 5899 1
+ 1 5896
+ 5 5898
= 5902 8
= 5898 1
+ 55 5869
+ 1165 299
+ 1 299
= 5906 5907
spec 56 1 2897
refl 5905
law 5910
subst 5908 55 1 5909 5911
* 5892 1
+ 55 59
= 5913 5914
all 5915
spec 80 51 2897
spec 5916 1 5917
spec 5915 1 5918
subst 5904 5905 5879 5912 5919
refl 5901
law 5921
subst 5903 5896 5879 5920 5922
+ 1 5898
= 5899 5924
refl 5897
law 5926
subst 5925 55 1 5909 5927
subst 5900 5901 5880 5923 5928
* 5893 1
+ 55 5913
= 5930 5931
spec 5916 279 5917
spec 5932 1 5933
subst 5895 5897 5880 5929 5934
= 5885 64
= 1238 1
+ 279 51
+ 5892 51
= 5939 1
+ 1 51
+ 51 5941
+ 51 2761
= 5943 279
spec 15 1 2897
spec 14 51 5945
refl 5942
law 5947
subst 5944 5941 279 5946 5948
+ 5892 1
+ 51 8
= 5950 5951
all 5952
spec 23 51 2897
spec 5953 1 5954
spec 5952 51 5955
subst 5940 5942 5890 5949 5956
s 279
= 1 5939
+ 279 0
s 5960
+ 5892 0
s 5962
= 5963 203
add0 279
law 5965
refl 5961
law 5967
subst 5964 5960 279 5966 5968
addS 279 0
law 5970
subst 5940 5961 5958 5969 5971
refl 5938
law 5973
subst 5959 5938 5958 5972 5974
= 1238 203
= 6 1
= 1 2761
= 2761 1
+ 1 0
s 5980
+ 5 0
s 5982
= 5983 203
add0 1
law 5985
refl 5981
law 5987
subst 5984 5980 1 5986 5988
addS 1 0
law 5990
subst 5979 5981 203 5989 5991
refl 5941
law 5993
subst 5978 5941 203 5992 5994
subst 5977 5941 279 5946 5995
refl 5882
law 5997
subst 5976 203 279 5996 5998
subst 5937 5958 5938 5975 5999
subst 5937 5938 5890 5957 6000
refl 5883
law 6002
subst 5936 5882 5890 6001 6003
subst 5889 5891 5880 5935 6004
refl 5884
law 6006
subst 5888 5883 5880 6005 6007
subst 5887 5884 5881 6008 6007
+ 5881 0
add0 5881
law 6011
* 5882 0
+ 5881 6013
+ 5 299
+ 5 6015
+ 51 6016
+ 6017 5876
+ 6017 1
= 6018 6019
= 5876 1
* 5890 0
mul0 5890
law 6023
= 5876 5862
refl 6013
law 6026
subst 6025 5882 5890 6001 6027
subst 6021 6022 0 6024 6028
refl 6014
law 6030
subst 6020 6013 0 6029 6031
+ 1 5876
= 5877 6033
* 203 203
= 302 1
* 279 279
* 5892 5892
= 6038 1
+ 279 5879
spec 5952 5879 5955
* 51 279
* 1 279
+ 6042 6043
* 51 5892
* 5 5892
+ 6045 6046
= 6047 1
+ 279 6043
+ 5892 6046
= 6050 5950
= 6046 1
+ 52 5869
* 5 51
+ 6054 299
= 6055 5907
spec 53 1 2897
refl 6053
law 6058
subst 6056 52 1 6057 6059
* 5 279
+ 6054 59
= 6061 6062
spec 74 1 2897
spec 73 51 6064
spec 6063 1 6065
subst 6052 6053 5879 6060 6066
refl 6049
law 6068
subst 6051 6043 5879 6067 6069
+ 1 6046
= 6047 6071
= 6045 1
+ 280 55
+ 280 1165
= 6075 1
+ 51 55
+ 51 1165
= 6078 279
refl 6077
law 6080
subst 6079 55 1 5909 6081
+ 1 1165
= 6075 6083
spec 56 51 2897
refl 6074
law 6086
subst 6084 280 51 6085 6087
subst 6076 6077 279 6082 6088
= 6042 6074
* 51 8
+ 1165 55
= 6091 6092
all 6093
spec 74 51 2897
spec 6094 51 6095
spec 6090 1 6096
subst 6073 6074 279 6089 6097
refl 6044
law 6099
subst 6072 6042 279 6098 6100
subst 6048 6049 6040 6070 6101
spec 5915 279 5918
subst 6039 6044 6040 6102 6103
subst 6039 6040 5881 6041 6104
* 279 203
* 5892 6
= 6107 5913
refl 6106
law 6109
subst 6108 203 279 5996 6110
* 1 6
= 302 6112
refl 6035
law 6114
subst 6113 203 279 5996 6115
subst 6036 6106 6037 6111 6116
subst 6036 6037 5881 6105 6117
+ 6035 6013
refl 6119
law 6120
subst 6034 6035 5881 6118 6121
subst 5878 6014 6010 6032 6122
subst 5878 6010 5881 6012 6123
subst 5878 5881 5884 6009 6124
subst 5874 203 5 5875 6125
subst 5865 6 17 5868 6126
mp 5860 5861 6127
intro 6128
mp 5855 5856 6129
intro 6130
mp 5849 2897 6131
intro 6132
gen 6133
mp 206 5841 6134
intro 6135
dne 6136
intro 6137
intro 6138
gen 6139
gen 6140
mp 2784 5839 6141
intro 6142
imp 734 2704
imp 2704 734
imp 6145 89
imp 6144 6146
imp 6147 89
imp 2765 6148
imp 6148 2765
imp 6150 89
imp 6149 6151
spec 2759 1 2897
spec 2758 51 6153
mp 6149 2897 2897
intro 6155
intro 6156
mp 6152 6154 6157
intro 6158
dne 6159
mp 2765 6160 2897
mp 6144 2897 2897
intro 6162
intro 6163
mp 6147 6161 6164
intro 6165
dne 6166
mp 734 6167 2897
mp 2704 2897 6168
intro 6169
intro 6170
mp 2766 2897 6171
mp 6150 2897 2897
intro 6173
intro 6174
mp 6152 6154 6175
intro 6176
dne 6177
mp 734 2897 2897
intro 6179
dne 6180
intro 6181
mp 6144 2897 6182
mp 2704 2897 2897
intro 6184
dne 6185
intro 6186
mp 6145 6183 6187
intro 6188
mp 6148 6178 6189
intro 6190
mp 2767 6172 6191
intro 6192
gen 6193
mp 2771 6143 6194
intro 6195
+ 137 1102
= 6197 2707
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 2876 734
imp 734 2876
imp 6206 89
imp 6205 6207
imp 6208 89
imp 6204 6209
imp 6209 6204
imp 6211 89
imp 6210 6212
imp 6213 89
spec 2729 5 2897
spec 6214 1 6215
mp 2724 2897 2897
intro 6217
intro 6218
mp 2727 6216 6219
intro 6220
dne 6221
+ 855 1102
+ 2261 713
= 6223 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
+ 143 1102
+ 855 713
= 6232 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
+ 122 713
= 6197 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6240 6248
+ 633 17
+ 6250 1102
= 6251 6233
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
+ 633 1102
= 6259 6241
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6258 6266
all 6267
all 6249
all 6269
spec 2743 226 2897
spec 6270 5 6271
spec 6268 1 6272
spec 6249 1 6273
+ 0 1102
= 6275 6224
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
+ 0 713
= 6223 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
+ 137 122
+ 6291 1102
= 6292 6283
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
= 6275 2707
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
= 6292 2707
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6306 6313
imp 6299 6314
+ 633 137
+ 6316 1102
= 6317 6241
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
= 6317 2707
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 2714 6331
imp 6324 6332
all 6333
imp 2714 6204
imp 6248 6335
all 6336
all 6337
spec 922 226 2897
spec 6338 8 6339
spec 6334 0 6340
spec 6315 730 6341
= 713 18
imp 6343 89
all 6344
imp 6345 89
+ 17 1102
= 6347 6283
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 738 6354
spec 853 226 2897
spec 6355 8 6356
imp 2753 6346
imp 6346 2753
imp 6359 89
imp 6358 6360
spec 743 8 2897
mp 6358 2897 2897
intro 6363
intro 6364
mp 6361 6362 6365
intro 6366
dne 6367
mp 2753 6368 2897
mp 6346 6357 6369
mp 6290 6342 6370
+ 2261 1102
= 6372 6283
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
+ 2374 1102
= 6380 2707
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
+ 2374 713
= 6347 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6387 6395
= 6347 6241
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 2714 6403
all 6404
spec 806 226 2897
spec 6405 730 6406
spec 6396 0 6407
= 713 2307
imp 6409 89
all 6410
imp 6411 89
spec 6355 730 6356
= 2307 730
imp 6414 89
all 6415
imp 6416 89
imp 6417 6412
imp 6412 6417
imp 6419 89
imp 6418 6420
spec 743 730 2897
mp 6418 2897 2897
intro 6423
intro 6424
mp 6421 6422 6425
intro 6426
dne 6427
= 730 730
spec 6415 1 2897
refl 730
law 6431
mp 6429 6430 6432
intro 6433
mp 6417 6428 6434
mp 6412 6413 6435
mp 6379 6408 6436
mp 6282 6371 6437
mp 6231 6274 6438
mp 2714 6222 6439
intro 6440
mp 2754 2897 6441
mp 6359 2897 2897
intro 6443
intro 6444
mp 6361 6362 6445
intro 6446
dne 6447
imp 6354 738
spec 783 226 2897
spec 6449 8 6450
= 6292 6388
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6387 6313
imp 6458 6459
spec 6334 730 6340
spec 6460 0 6461
imp 6248 6240
imp 6266 6258
all 6464
all 6463
all 6466
spec 2748 226 2897
spec 6467 5 6468
spec 6465 1 6469
spec 6463 1 6470
mp 2725 2897 2897
intro 6472
intro 6473
mp 2727 6216 6474
intro 6475
dne 6476
mp 2723 6477 2897
mp 2714 6471 6478
mp 6231 6462 6479
mp 6379 6480 6436
mp 6290 6451 6481
mp 6346 6448 6482
intro 6483
mp 2755 6442 6484
intro 6485
gen 6486
gen 6487
mp 2760 6196 6488
intro 6489
+ 633 122
+ 6491 988
+ 6291 990
= 6492 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
+ 987 137
+ 6501 2837
+ 6316 1212
= 6502 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
+ 6491 5614
= 6511 6493
imp 6512 89
all 6513
imp 6514 89
spec 6508 5 2897
spec 6513 1 2897
= 6511 1
+ 833 17
+ 633 5614
+ 6520 122
= 6521 1
+ 834 17
+ 137 988
+ 6524 122
= 6525 1
+ 5490 823
+ 6291 988
= 1 6528
= 6528 1
+ 823 5490
+ 122 137
+ 6532 2601
= 6533 1
+ 5490 122
+ 17 6535
+ 2601 1
+ 122 6537
+ 2601 123
= 6538 6539
+ 137 8
+ 5 138
= 6541 6542
all 6543
spec 34 17 2897
spec 6544 5490 6545
spec 6540 122 6546
+ 122 5490
+ 17 6548
+ 137 2601
+ 122 6550
= 6551 123
+ 1 137
= 138 6553
spec 15 122 2897
spec 6554 5490 6555
refl 6549
law 6557
subst 6552 6548 6535 6556 6558
+ 6532 1
+ 122 138
= 6560 6561
+ 137 5
+ 6563 1
= 6564 6541
all 6565
spec 23 17 2897
spec 6566 122 6567
spec 6562 5490 6568
subst 6534 6549 6536 6559 6569
subst 6534 6536 6527 6547 6570
+ 6532 988
= 6572 6560
* 1 987
= 990 6574
spec 66 633 2897
spec 6575 1 6576
refl 825
law 6578
subst 6573 824 5490 6577 6579
+ 1 988
= 6528 6581
spec 6554 17 6555
refl 2732
law 6584
subst 6582 855 823 6583 6585
subst 6530 825 6531 6580 6586
subst 6530 6531 6527 6571 6587
subst 6529 2732 6527 6588 6585
+ 6535 17
+ 2601 137
+ 6591 122
= 6592 1
+ 5490 855
+ 2601 6291
= 6595 6537
refl 6594
law 6597
subst 6596 855 823 6583 6598
+ 6591 1
+ 2601 138
= 6600 6601
* 17 1203
+ 6603 5
+ 6604 1
+ 6603 8
= 6605 6606
all 6607
spec 23 5490 2897
spec 6608 122 6609
spec 6602 17 6610
subst 6593 6594 6527 6599 6611
= 6525 5702
= 6524 1
= 6524 138
refl 834
law 6616
subst 6615 824 5490 6577 6617
subst 6614 6548 6535 6556 6618
refl 6523
law 6620
subst 6613 834 6535 6619 6621
subst 6526 6590 6527 6612 6622
subst 6526 6527 2732 6589 6623
= 6521 5702
refl 6519
law 6626
subst 6625 833 834 2897 6627
subst 6522 6523 2732 6624 6628
+ 1879 820
= 1 6521
+ 1879 137
+ 6632 17
* 17 987
+ 6634 633
+ 6635 122
= 6636 1
+ 1879 143
+ 6634 6491
+ 6634 1
= 6639 6640
+ 633 1
+ 1 633
= 6642 6643
spec 15 137 2897
spec 6644 17 6645
refl 6638
law 6647
subst 6641 143 820 6646 6648
+ 6635 1
+ 6634 6642
= 6650 6651
* 122 1203
+ 6653 5
+ 6654 1
+ 6653 8
= 6655 6656
all 6657
spec 23 1879 2897
spec 6658 137 6659
spec 6652 17 6660
subst 6637 6638 6630 6649 6661
= 6520 1
+ 137 1879
spec 6644 1879 6645
= 6520 6642
spec 6575 5 6576
refl 833
law 6668
subst 6666 821 1879 6667 6669
subst 6663 6664 6632 6665 6670
subst 6625 833 6632 6671 6627
subst 6522 6633 6630 6662 6672
subst 6631 6519 6630 6673 6627
+ 820 1879
+ 122 633
+ 6676 6634
= 6677 1
+ 17 6632
+ 122 6640
+ 6634 123
= 6680 6681
spec 6544 1879 6545
spec 6682 137 6683
+ 17 6664
+ 633 6634
+ 122 6686
= 6687 123
refl 6685
law 6689
subst 6688 6664 6632 6665 6690
+ 6676 1
+ 122 6642
= 6692 6693
spec 6566 137 6567
spec 6694 1879 6695
subst 6678 6685 6679 6691 6696
subst 6678 6679 6630 6684 6697
+ 6676 5614
= 6699 6692
refl 822
law 6701
subst 6700 821 1879 6667 6702
+ 1 5614
= 6511 6704
refl 2731
law 6706
subst 6705 143 820 6646 6707
subst 6518 822 6675 6703 6708
subst 6518 6675 6630 6698 6709
subst 6518 6630 6519 6674 6710
subst 6518 6519 2732 6629 6711
mp 2733 6517 6712
intro 6713
mp 6515 6516 6714
intro 6715
mp 6510 2897 6716
intro 6717
gen 6718
mp 837 2897 6719
intro 6720
dne 6721
mp 6500 2897 6722
intro 6723
gen 6724
mp 840 2897 6725
intro 6726
dne 6727
intro 6728
gen 6729
gen 6730
gen 6731
gen 6732
mp 2749 6490 6733
intro 6734
+ 987 2837
= 6736 5012
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
= 6520 991
imp 6744 89
all 6745
imp 6746 89
spec 6741 5 2897
spec 6745 1 2897
+ 17 833
+ 17 834
= 6750 6751
+ 1 6520
+ 1 6524
= 6753 6754
= 6520 6524
imp 6755 6756
* 1203 122
+ 987 6758
+ 1 6759
= 6760 13
= 6759 5
imp 6761 6762
all 6763
spec 46 833 2897
spec 6764 834 6765
spec 6757 17 6766
+ 122 6520
= 6768 1
+ 122 6524
= 1 6770
= 6770 1
= 6770 123
refl 6751
law 6774
subst 6773 834 6535 6619 6775
subst 6772 6536 6527 6547 6776
subst 6771 6751 6527 6777 6775
subst 6530 6527 6751 6778 6588
subst 6518 2732 6751 6779 2897
= 1 6511
subst 6781 2731 6630 6710 6707
= 6768 123
refl 6750
law 6784
subst 6783 833 6632 6671 6785
subst 6769 6679 6630 6684 6786
subst 6769 6630 2731 6782 6787
subst 6769 2731 6751 6780 6788
mp 6752 6767 6789
mp 835 6749 6790
intro 6791
mp 6747 6748 6792
intro 6793
mp 6743 2897 6794
intro 6795
gen 6796
mp 2735 2897 6797
intro 6798
dne 6799
mp 998 2897 6800
intro 6801
gen 6802
mp 2738 2897 6803
intro 6804
dne 6805
intro 6806
gen 6807
gen 6808
gen 6809
gen 6810
mp 2744 6735 6811
intro 6812
spec 743 1 2897
mp 740 2897 2897
intro 6815
intro 6816
mp 742 6814 6817
intro 6818
dne 6819
spec 6449 1 6450
= 2706 6283
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
+ 137 713
= 2706 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6204 2714
imp 6836 6837
spec 6338 1 6339
spec 6337 5 6839
spec 6838 0 6840
= 6347 6829
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6204 6848
spec 6405 5 6406
spec 6849 1 6850
mp 2714 6851 2897
mp 6403 6841 6852
= 713 17
imp 6854 89
all 6855
imp 6856 89
spec 6355 5 6356
imp 2718 6857
imp 6857 2718
imp 6860 89
imp 6859 6861
spec 743 5 2897
mp 6859 2897 2897
intro 6864
intro 6865
mp 6862 6863 6866
intro 6867
dne 6868
mp 2718 6869 2897
mp 6857 6858 6870
mp 6828 6853 6871
mp 6354 6821 6872
mp 738 6820 6873
intro 6874
mp 2719 2897 6875
mp 6860 2897 2897
intro 6877
intro 6878
mp 6862 6863 6879
intro 6880
dne 6881
spec 6449 5 6450
= 6259 2707
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 2714 6890
imp 6266 6891
all 6892
spec 6338 5 6339
spec 6893 1 6894
spec 6336 0 6895
spec 6405 1 6406
spec 6404 5 6897
mp 6403 6898 6852
mp 2714 6896 6899
spec 6355 1 6356
mp 739 2897 2897
intro 6902
intro 6903
mp 742 6814 6904
intro 6905
dne 6906
mp 734 6907 2897
mp 738 6901 6908
mp 6354 6900 6909
mp 6828 6883 6910
mp 6857 6882 6911
intro 6912
mp 2720 6876 6913
intro 6914
intro 6915
mp 2724 2897 6916
+ 51 1102
= 6918 2707
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
+ 51 713
= 2706 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
= 6197 6926
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6925 6204
imp 6940 6941
spec 6893 51 6894
spec 6942 1 6943
imp 703 238
= 714 122
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 712 6950
imp 6951 89
imp 708 6952
imp 6953 89
imp 6945 6954
imp 6955 89
imp 6956 89
all 6957
imp 1077 89
all 6959
imp 6960 89
spec 631 5 2897
spec 6961 226 6962
imp 703 595
= 714 137
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 712 6969
imp 6970 89
imp 708 6971
imp 6972 89
imp 6964 6973
imp 6974 89
imp 6975 236
all 6976
imp 5041 6977
imp 6977 5041
imp 6979 89
imp 6978 6980
spec 1100 17 2897
mp 6978 2897 2897
intro 6983
intro 6984
mp 6981 6982 6985
intro 6986
dne 6987
mp 5041 6988 2897
spec 6976 1 6989
mp 6956 6990 2897
spec 6404 17 6897
+ 633 713
= 6347 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 6975 7000
imp 420 4705
= 616 633
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 291 7007
imp 7008 89
imp 374 7009
imp 7010 89
imp 7002 7011
imp 7012 89
+ 987 597
= 773 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7013 7021
all 7022
spec 818 17 2897
spec 7023 226 7024
spec 7001 1 7025
mp 6956 7026 2897
mp 6848 6992 7027
subst 6890 1 51 6991 7028
mp 6940 2897 7029
intro 7030
gen 7031
mp 6958 6963 7032
intro 7033
dne 7034
mp 6933 6944 7035
= 6347 6926
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
spec 6404 51 6897
imp 725 89
all 7045
spec 631 1 2897
spec 630 226 7047
imp 6956 236
all 7049
imp 2795 7050
imp 7050 2795
imp 7052 89
imp 7051 7053
spec 1100 5 2897
mp 7051 2897 2897
intro 7056
intro 7057
mp 7054 7055 7058
intro 7059
dne 7060
imp 2876 2718
imp 2718 2876
imp 7063 89
imp 7062 7064
mp 7063 2897 2897
intro 7066
intro 7067
mp 7065 2897 7068
intro 7069
dne 7070
mp 2718 7071 2897
mp 2876 2897 7072
intro 7073
mp 2795 7061 7074
spec 7049 1 7075
mp 725 7076 2897
imp 6956 6848
+ 633 597
= 773 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 1077 7086
all 7087
spec 818 5 2897
spec 7088 226 7089
spec 7078 1 7090
mp 725 7091 2897
mp 6403 6898 7092
subst 6204 1 51 7077 7093
mp 6933 2897 7094
intro 7095
gen 7096
mp 7046 7048 7097
intro 7098
dne 7099
mp 7043 7044 7100
mp 6925 7036 7101
mp 2714 2897 7102
intro 7103
= 6197 6283
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 6306 6204
imp 7111 7112
spec 6893 0 6894
spec 7113 1 7114
mp 6828 7115 6871
spec 6404 0 6897
mp 2719 2897 2897
intro 7118
intro 7119
mp 2722 2897 7120
intro 7121
dne 7122
mp 2718 7123 2897
mp 734 6907 7124
mp 738 6901 7125
mp 6354 7117 7126
mp 6306 7116 7127
mp 2714 2897 7128
intro 7129
mp 2795 7104 7130
intro 7131
dne 7132
intro 7133
mp 2725 6917 7134
intro 7135
gen 7136
gen 7137
mp 2730 6813 7138
intro 7139
imp 703 236
= 714 51
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 712 7146
imp 7147 89
imp 708 7148
imp 7149 89
imp 7141 7150
imp 7151 89
imp 7152 236
all 7153
imp 2705 7154
imp 7154 2705
imp 7156 89
imp 7155 7157
spec 1100 51 2897
mp 7156 2897 2897
intro 7160
intro 7161
mp 7158 7159 7162
intro 7163
dne 7164
= 6918 6926
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
+ 51 69
= 7173 5859
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 420 236
= 616 51
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 291 7186
imp 7187 89
imp 374 7188
imp 7189 89
imp 7181 7190
imp 7191 89
imp 7192 236
all 7193
imp 248 7194
imp 7180 7195
= 7173 1058
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7192 238
all 7204
imp 196 7205
imp 7203 7206
all 7207
spec 1083 51 2897
spec 7208 51 7209
spec 7196 226 7210
= 6347 2707
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
spec 932 226 2897
spec 7218 51 7219
mp 7172 7211 7220
+ 226 0
= 7222 226
spec 500 0 2897
= 7222 1
+ 51 51
= 1 7226
= 7226 1
+ 51 0
s 7229
= 7230 203
add0 51
law 7232
refl 7230
law 7234
subst 7231 7229 51 7233 7235
addS 51 0
law 7237
subst 7228 7230 226 7236 7238
refl 7226
law 7240
subst 7227 7226 226 7239 7241
subst 507 226 7226 7242 4920
+ 7226 0
add0 7226
law 7245
= 7222 5980
refl 7222
law 7248
subst 7247 226 7226 7242 7249
subst 7225 7244 7226 7246 7250
subst 7225 7226 226 7243 7251
mp 7223 7224 7252
intro 7253
mp 502 7221 7254
mp 7154 7165 7255
mp 2705 7140 7256
intro 7257
* 633 122
+ 7259 988
+ 658 990
= 7260 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
* 987 137
+ 7269 2837
* 633 137
+ 7271 1212
= 7270 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
* 987 567
+ 7259 7280
= 7281 7261
imp 7282 89
all 7283
imp 7284 89
spec 7277 69 2897
* 633 69
+ 156 7287
* 633 70
+ 567 7289
= 7288 7290
spec 7283 70 2897
= 7281 1
* 833 17
* 6520 122
= 7295 1
* 834 17
* 6524 122
= 7298 1
* 1 5534
* 17 122
+ 7300 7301
* 987 158
+ 658 7303
= 1 7304
= 7304 1
+ 7301 7300
* 122 137
+ 7308 1
+ 1 7308
= 7309 7310
spec 15 7301 2897
spec 7311 7300 7312
+ 7301 7289
+ 7308 7303
= 7315 7309
= 7303 1
* 1 17
* 633 7318
* 5 122
* 987 7320
= 7321 1
* 633 17
* 1 7323
* 987 122
* 5 7325
= 7326 59
spec 6575 17 6576
refl 7324
law 7329
subst 7327 7323 5534 7328 7330
* 5490 17
* 2601 1
* 5 990
= 7333 7334
spec 86 1 2897
spec 85 633 7336
spec 7335 17 7337
* 824 17
* 988 122
= 7340 2675
refl 7339
law 7342
subst 7341 824 5490 6577 7343
= 1 7340
* 988 1
* 987 59
= 7346 7347
* 2837 1
* 1203 59
= 7349 7350
all 7351
spec 86 633 2897
spec 7352 1 7353
spec 7348 17 7354
subst 7345 7339 7319 7355 7343
subst 7322 7339 7332 7344 7356
subst 7322 7332 7324 7338 7357
subst 7322 7324 7300 7331 7358
= 7303 990
= 597 2675
spec 66 17 2897
spec 7361 1 7362
refl 7289
law 7364
subst 7360 70 7318 7363 7365
subst 7317 7319 7300 7359 7366
refl 7314
law 7368
subst 7316 7289 7300 7367 7369
+ 1 7303
= 7304 7371
= 786 5453
spec 66 122 2897
spec 7373 17 7374
refl 7290
law 7376
subst 7372 567 7301 7375 7377
subst 7306 7314 7307 7370 7378
subst 7306 7307 7302 7313 7379
subst 7305 7290 7302 7380 7377
* 6535 17
* 6591 122
= 7383 1
+ 7332 567
* 2601 122
+ 7386 658
= 7387 1
+ 7300 567
* 5 5544
+ 7390 658
+ 7390 1
= 7391 7392
refl 7389
law 7394
subst 7393 567 7301 7375 7395
+ 1 658
= 7387 7397
= 7386 1
subst 7399 7324 7300 7331 7338
refl 7385
law 7401
subst 7398 7332 7300 7400 7402
subst 7388 7389 7302 7396 7403
* 6591 1
+ 7333 786
= 7405 7406
* 6604 1
* 6603 1
+ 7409 59
= 7408 7410
all 7411
spec 80 5490 2897
spec 7412 122 7413
spec 7407 17 7414
subst 7384 7385 7302 7404 7415
= 7298 2675
refl 7297
law 7418
subst 7417 834 6535 6619 7419
subst 7299 7382 7302 7416 7420
subst 7299 7302 7290 7381 7421
= 7295 2675
refl 7294
law 7424
subst 7423 833 834 2897 7425
subst 7296 7297 7290 7422 7426
* 5 5534
* 17 137
+ 7428 7429
= 1 7295
* 6632 17
* 6635 122
= 7433 1
* 1879 17
+ 7435 156
* 6634 122
+ 7437 7259
= 7438 1
+ 7428 156
* 17 5544
+ 7441 7259
+ 7441 1
= 7442 7443
= 824 5490
spec 66 137 2897
spec 7445 17 7446
refl 7440
law 7448
subst 7444 156 7429 7447 7449
+ 1 7259
= 7438 7451
= 7437 1
* 5 7323
* 17 7325
= 7455 70
refl 7454
law 7457
subst 7456 7323 5534 7328 7458
* 6634 1
* 17 990
= 7460 7461
* 158 1
* 122 59
= 7463 7464
all 7465
spec 86 5 2897
spec 7466 633 7467
spec 7462 17 7468
subst 7453 7454 7428 7459 7469
refl 7436
law 7471
subst 7452 7435 7428 7470 7472
subst 7439 7440 7430 7450 7473
* 6635 1
+ 7460 824
= 7475 7476
* 6654 1
* 6653 1
+ 7479 59
= 7478 7480
all 7481
spec 80 1879 2897
spec 7482 137 7483
spec 7477 17 7484
subst 7434 7436 7430 7474 7485
subst 7423 833 6632 6671 7425
subst 7296 7432 7430 7486 7487
subst 7431 7294 7430 7488 7425
+ 7429 7428
+ 1944 1
+ 1 1944
= 7491 7492
spec 15 7429 2897
spec 7493 7428 7494
+ 7429 7287
+ 1944 7280
= 7497 7491
= 7280 1
* 5 17
* 633 7500
* 987 7301
= 7502 1
* 821 17
* 5614 122
= 7505 2675
refl 7504
law 7507
subst 7506 821 1879 6667 7508
= 1 7505
* 5614 1
* 987 70
= 7511 7512
spec 7352 5 7353
spec 7513 17 7514
subst 7510 7504 7501 7515 7508
subst 7503 7504 7435 7509 7516
subst 7503 7435 7454 7469 7517
subst 7503 7454 7428 7459 7518
= 7280 990
spec 7361 5 7362
refl 7287
law 7522
subst 7520 69 7500 7521 7523
subst 7499 7501 7428 7519 7524
refl 7496
law 7526
subst 7498 7287 7428 7525 7527
+ 1 7280
= 7281 7529
refl 7288
law 7531
subst 7530 156 7429 7447 7532
subst 7293 7496 7490 7528 7533
subst 7293 7490 7430 7495 7534
subst 7293 7430 7294 7489 7535
subst 7293 7294 7290 7427 7536
mp 7291 7292 7537
intro 7538
mp 7285 7286 7539
intro 7540
mp 7279 2897 7541
intro 7542
gen 7543
mp 837 2897 7544
intro 7545
dne 7546
mp 7268 2897 7547
intro 7548
gen 7549
mp 840 2897 7550
intro 7551
dne 7552
intro 7553
gen 7554
gen 7555
gen 7556
gen 7557
mp 2700 7258 7558
intro 7559
= 17 5453
imp 7561 89
imp 5056 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 3213 5087
all 7568
all 7569
imp 7570 3275
imp 7571 89
imp 7572 89
imp 1878 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
= 122 5490
imp 7582 89
imp 7581 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
* 634 17
s 7589
= 7 7590
imp 7591 89
all 7592
imp 7593 89
* 1 7590
+ 7595 5
= 122 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7594 7601
imp 7602 89
imp 7603 89
all 7604
= 633 1191
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 1189 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
all 7615
spec 1344 5 2897
spec 7616 1 7617
spec 1342 122 7618
* 5 3216
s 7620
+ 7621 1
= 7622 1242
imp 7623 89
all 7624
imp 7625 89
+ 1247 7620
= 137 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7626 7632
imp 7633 89
imp 1198 7634
imp 3971 7635
all 7636
all 7637
= 463 3976
imp 7639 89
all 7640
imp 7641 89
+ 3981 122
= 17 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7650 89
imp 7638 7651
imp 7652 89
imp 7653 89
imp 1878 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 137 6574
imp 7663 89
imp 7662 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
spec 7667 1 2897
= 137 1871
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 1870 7675
imp 7676 89
= 987 1191
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 1189 7682
imp 7683 89
= 987 4327
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 4326 7689
imp 7690 89
imp 7684 7691
imp 2423 7692
all 7693
all 7694
= 179 2428
imp 7696 89
all 7697
imp 7698 89
+ 2433 17
= 137 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7707 89
imp 7695 7708
imp 7709 89
imp 7710 89
imp 7677 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
spec 7579 17 2897
s 5763
= 227 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 51
= 122 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
* 1240 137
s 7732
= 2647 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 2645
= 633 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
imp 1699 7746
imp 2056 7747
all 7748
all 7749
imp 7750 7604
imp 7751 89
imp 7752 89
imp 7731 7753
imp 7754 89
spec 7714 5 2897
mp 7731 2897 2897
= 463 1733
imp 7758 89
all 7759
imp 7760 89
= 7 1384
imp 7762 89
all 7763
imp 7764 89
* 1 1384
+ 7766 5
= 987 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7765 7772
imp 7773 89
* 333 633
s 7775
= 4322 7776
imp 7777 89
all 7778
imp 7779 89
* 1 7776
+ 7781 4320
= 987 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7780 7787
imp 7788 89
imp 7774 7789
imp 7761 7790
= 179 2081
imp 7792 89
all 7793
imp 7794 89
* 1240 987
s 7796
= 5074 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 5072
= 1203 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
imp 1510 7810
imp 7795 7811
all 7812
spec 7813 5 2897
spec 7791 1 7814
+ 1203 1
= 7816 2003
imp 7817 89
all 7818
imp 7819 89
= 463 1646
imp 7821 89
all 7822
imp 7823 89
+ 1646 1
= 7825 5
imp 7826 89
all 7827
imp 7828 89
= 463 5
imp 7830 89
all 7831
imp 7832 89
imp 7829 7833
imp 7824 7834
= 366 17
imp 7836 89
all 7837
imp 7838 89
imp 118 1782
imp 7839 7840
all 7841
spec 135 6 2897
spec 7842 987 7843
spec 7835 1226 7844
mp 2056 7845 2897
spec 112 987 2897
mp 7820 7846 7847
mp 2216 7815 7848
mp 1699 7849 2897
intro 7850
intro 7851
gen 7852
gen 7853
mp 7750 2897 7854
mp 7603 7855 2897
intro 7856
mp 7752 7757 7857
intro 7858
mp 7755 7756 7859
intro 7860
mp 7716 7717 7861
intro 7862
mp 7581 2897 7863
* 2220 17
s 7865
= 2603 7866
imp 7867 89
all 7868
imp 7869 89
* 1 7866
+ 7871 2601
= 122 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7870 7877
imp 7878 89
= 366 7866
imp 7880 89
all 7881
imp 7882 89
+ 7871 137
= 122 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7883 7889
imp 7890 89
s 1226
* 7892 122
s 7893
= 2154 7894
imp 7895 89
all 7896
imp 7897 89
* 1 7894
+ 7899 633
= 137 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7898 7905
imp 7906 89
= 7 7894
imp 7908 89
all 7909
imp 7910 89
+ 7899 5
= 137 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
imp 7919 4949
imp 7907 7920
s 2003
* 7922 137
s 7923
= 179 7924
imp 7925 89
all 7926
imp 7927 89
* 1 7924
+ 7929 17
= 633 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7928 7935
imp 7936 89
= 7 7924
imp 7938 89
all 7939
imp 7940 89
+ 7929 5
= 633 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 7949 114
imp 7937 7950
all 7951
= 179 1384
imp 7953 89
all 7954
imp 7955 89
+ 7766 17
= 987 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
imp 7774 114
imp 7964 7965
all 7966
all 7967
= 1203 1454
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 1452 7973
imp 7974 89
= 1203 1574
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 1573 7980
imp 7981 89
imp 7982 114
imp 7975 7983
all 7984
all 7985
all 7986
spec 1587 17 2897
spec 7987 5 7988
spec 7968 365 7989
spec 7952 122 7990
spec 7921 5490 7991
mp 7891 7992 2897
= 2154 634
imp 7994 89
all 7995
imp 7996 89
= 1227 1226
imp 7998 89
all 7999
imp 8000 89
* 1226 122
s 8002
= 7 8003
imp 8004 89
all 8005
imp 8006 89
* 1 8003
+ 8008 5
= 137 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8007 8014
imp 8015 89
= 1913 7894
imp 8017 89
all 8018
imp 8019 89
+ 7899 1911
= 137 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8020 8026
imp 8027 89
imp 8016 8028
imp 8001 8029
imp 2216 7747
all 8031
spec 8032 137 2897
spec 8030 1 8033
spec 102 365 2897
mp 7997 8034 8035
mp 7603 8036 2897
mp 7879 7993 8037
mp 7582 7864 8038
intro 8039
mp 7585 7670 8040
intro 8041
mp 7669 2897 8042
intro 8043
gen 8044
mp 7605 7619 8045
intro 8046
dne 8047
intro 8048
mp 1812 2897 2897
intro 8050
intro 8051
mp 2634 2897 8052
intro 8053
dne 8054
mp 1812 8049 8055
intro 8056
mp 1943 2897 2897
intro 8058
intro 8059
mp 2634 2897 8060
intro 8061
dne 8062
mp 1943 8057 8063
intro 8064
mp 2635 2897 2897
intro 8066
intro 8067
mp 2637 2897 8068
intro 8069
dne 8070
mp 2635 8065 8071
intro 8072
mp 1878 2897 2897
intro 8074
intro 8075
mp 2637 2897 8076
intro 8077
dne 8078
mp 1878 8073 8079
intro 8080
mp 2638 8081 2897
mp 7588 2897 8082
intro 8083
gen 8084
mp 2640 2897 8085
intro 8086
dne 8087
mp 7567 2897 8088
intro 8089
gen 8090
mp 2643 2897 8091
intro 8092
dne 8093
intro 8094
gen 8095
gen 8096
gen 8097
mp 2686 7560 8098
intro 8099
= 17 51
= 366 7718
imp 8102 89
all 8103
imp 8104 89
+ 7723 137
= 122 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8105 8111
imp 8112 89
= 7 7718
imp 8114 89
all 8115
imp 8116 89
+ 7723 5
= 122 8118
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 8117 8123
imp 8124 89
= 122 1
imp 8125 8126
imp 8113 8127
s 5750
= 179 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 17
= 137 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
= 7 8129
imp 8143 89
all 8144
imp 8145 89
+ 8134 5
= 137 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8146 8152
imp 8153 89
imp 8154 114
imp 8142 8155
all 8156
= 987 1454
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 1452 8162
imp 8163 89
= 987 1574
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 1573 8169
imp 8170 89
imp 8171 114
imp 8164 8172
all 8173
all 8174
all 8175
spec 1587 5 2897
spec 8176 1 8177
spec 1585 0 8178
spec 8157 17 8179
spec 8128 51 8180
mp 2036 8181 2897
mp 1878 8182 2897
intro 8183
mp 2036 2897 2897
intro 8185
intro 8186
mp 2620 2897 8187
intro 8188
dne 8189
mp 2036 8184 8190
intro 8191
mp 2619 2897 2897
intro 8193
intro 8194
mp 2620 2897 8195
intro 8196
dne 8197
mp 2619 8192 8198
intro 8199
mp 2621 2897 2897
intro 8201
intro 8202
mp 2623 2897 8203
intro 8204
dne 8205
mp 2621 8200 8206
intro 8207
mp 2623 2897 8076
intro 8209
dne 8210
mp 1878 8208 8211
intro 8212
mp 2624 8213 2897
mp 8101 2897 8214
intro 8215
gen 8216
mp 2626 2897 8217
intro 8218
dne 8219
mp 352 2897 8220
intro 8221
gen 8222
mp 2629 2897 8223
intro 8224
dne 8225
intro 8226
gen 8227
gen 8228
mp 2633 8100 8229
intro 8230
imp 2379 201
* 2378 5
+ 8233 1
= 8234 122
imp 8235 89
imp 2406 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 2384 8241
imp 8242 89
imp 8232 8243
imp 8244 89
imp 8245 89
all 8246
= 543 137
imp 8248 89
imp 542 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 374 8254
imp 8255 89
imp 585 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
spec 593 5 2897
spec 8261 2378 8262
imp 2718 3087
imp 3087 2718
imp 8265 89
imp 8264 8266
imp 8267 89
imp 2379 595
+ 2389 5
= 8270 137
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 2406 8275
imp 8276 89
imp 2384 8277
imp 8278 89
imp 8269 8279
imp 8280 89
imp 8281 89
all 8282
imp 7013 89
all 8284
imp 8285 89
spec 631 17 2897
spec 8286 2378 8287
imp 3182 89
= 1 2377
imp 2379 420
* 2378 17
+ 8292 1
= 8293 137
imp 8294 89
imp 2406 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 2384 8300
imp 8301 89
imp 8291 8302
imp 8303 89
= 5 137
imp 2379 8305
= 2390 633
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 2388 8311
imp 8312 89
imp 2384 8313
imp 8314 89
imp 8306 8315
imp 8316 89
= 2408 633
imp 8318 89
imp 2406 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 2384 8324
imp 8325 89
imp 2402 8326
imp 8327 89
imp 2454 3319
imp 3286 8329
imp 8328 8330
imp 8317 8331
imp 3209 8332
= 5 633
imp 2379 8334
= 2390 987
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 2388 8340
imp 8341 89
imp 2384 8342
imp 8343 89
imp 8335 8344
imp 8345 89
imp 2379 4489
* 2378 137
+ 8348 1
= 8349 987
imp 8350 89
imp 2406 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 2384 8356
imp 8357 89
imp 8347 8358
imp 8359 89
imp 4023 7651
imp 8361 89
imp 8362 89
imp 1179 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 2454 3405
imp 8371 8372
imp 8360 8373
imp 8346 8374
imp 3542 8375
all 8376
= 5 987
imp 2379 8378
= 2390 1203
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 2388 8384
imp 8385 89
imp 2384 8386
imp 8387 89
imp 8379 8388
imp 8389 89
= 2408 1203
imp 8391 89
imp 2406 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 2384 8397
imp 8398 89
imp 2402 8399
imp 8400 89
= 463 4090
imp 8402 89
all 8403
imp 8404 89
+ 4095 122
= 17 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8405 8411
imp 8412 89
imp 8413 89
imp 4161 8414
imp 8415 89
imp 8416 89
imp 1179 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
= 51 1203
imp 2459 8426
= 2471 1646
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 2469 8432
imp 8433 89
imp 2465 8434
imp 8435 89
imp 8427 8436
imp 8437 89
imp 8438 89
= 2457 1203
imp 2459 8440
= 2491 1646
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 2490 8446
imp 8447 89
imp 2465 8448
imp 8449 89
imp 8441 8450
imp 8451 89
imp 8439 8452
imp 734 8453
imp 8453 734
imp 8455 89
imp 8454 8456
imp 8457 89
imp 2454 8458
imp 8425 8459
imp 8401 8460
imp 8390 8461
imp 3644 8462
all 8463
all 8464
imp 4271 2442
imp 8466 89
imp 8467 89
imp 1179 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
= 51 1646
imp 2459 8477
= 2471 1679
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 2469 8483
imp 8484 89
imp 2465 8485
imp 8486 89
imp 8478 8487
imp 8488 89
imp 8489 89
= 2457 1646
imp 2459 8491
= 2491 1679
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 2490 8497
imp 8498 89
imp 2465 8499
imp 8500 89
imp 8492 8501
imp 8502 89
imp 8490 8503
imp 734 8504
imp 8504 734
imp 8506 89
imp 8505 8507
imp 8508 89
imp 2454 8509
imp 8476 8510
imp 2419 8511
imp 2401 8512
imp 4216 8513
all 8514
all 8515
all 8516
spec 2517 137 2897
spec 8517 122 8518
spec 8465 5 8519
spec 8377 1 8520
spec 8333 17 8521
mp 2376 8522 2897
mp 8281 8523 2897
mp 8304 8524 2897
mp 3206 8525 2897
mp 8290 8526 2897
intro 8527
+ 2377 1
= 8529 5
imp 8530 89
all 8531
imp 8532 89
= 8 2377
imp 8534 89
all 8535
imp 8536 89
spec 224 1 2897
spec 223 2377 8538
spec 701 1 2897
spec 700 2377 8540
mp 8278 2897 2897
intro 8542
intro 8543
mp 8280 2897 8544
intro 8545
dne 8546
spec 519 2377 2897
mp 2384 8547 8548
mp 2406 2897 2897
intro 8550
intro 8551
mp 8276 8549 8552
intro 8553
dne 8554
mp 2406 8541 8555
mp 8537 8539 8556
= 7 2377
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
spec 297 1 2897
spec 296 2377 8563
= 8 226
imp 8565 89
all 8566
imp 8567 89
spec 223 226 8538
spec 700 226 8540
mp 8561 8570 2897
mp 8568 8569 8571
imp 712 89
spec 296 226 8563
= 8 51
imp 8575 89
all 8576
imp 8577 89
spec 223 51 8538
spec 700 51 8540
mp 712 8580 2897
mp 8578 8579 8581
= 7 51
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
spec 296 51 8563
spec 223 0 8538
spec 700 0 8540
mp 8586 8590 2897
mp 748 8589 8591
spec 107 1 2897
mp 107 8592 8593
mp 201 2897 8594
intro 8595
mp 8587 8588 8596
mp 429 8582 8597
mp 236 2897 8598
intro 8599
mp 8573 8574 8600
mp 248 8572 8601
mp 507 2897 8602
intro 8603
mp 8562 8564 8604
mp 8533 8557 8605
mp 8290 8528 8606
mp 8289 2897 8607
intro 8608
imp 1131 3319
imp 3286 8610
imp 8328 8611
imp 8317 8612
imp 3209 8613
imp 1131 3405
imp 8371 8615
imp 8360 8616
imp 8346 8617
imp 3542 8618
all 8619
imp 1131 8458
imp 8425 8621
imp 8401 8622
imp 8390 8623
imp 3644 8624
all 8625
all 8626
imp 1131 8509
imp 8476 8628
imp 2419 8629
imp 2401 8630
imp 4216 8631
all 8632
all 8633
all 8634
spec 2527 137 2897
spec 8635 122 8636
spec 8627 5 8637
spec 8620 1 8638
spec 8614 17 8639
mp 2376 8640 2897
mp 8281 8641 2897
mp 8304 8642 2897
mp 3206 8643 2897
mp 507 8644 2897
mp 8289 2897 8645
intro 8646
mp 1137 8609 8647
intro 8648
dne 8649
mp 8289 2897 8650
intro 8651
imp 352 3319
imp 3286 8653
imp 8328 8654
imp 8317 8655
imp 3209 8656
imp 352 3405
imp 8371 8658
imp 8360 8659
imp 8346 8660
imp 3542 8661
all 8662
imp 352 8458
imp 8425 8664
imp 8401 8665
imp 8390 8666
imp 3644 8667
all 8668
all 8669
imp 352 8509
imp 8476 8671
imp 2419 8672
imp 2401 8673
imp 4216 8674
all 8675
all 8676
all 8677
spec 2537 137 2897
spec 8678 122 8679
spec 8670 5 8680
spec 8663 1 8681
spec 8657 17 8682
mp 2376 8683 2897
mp 8281 8684 2897
mp 8304 8685 2897
mp 3206 8686 2897
mp 236 8687 2897
mp 8289 2897 8688
intro 8689
mp 237 8652 8690
intro 8691
dne 8692
mp 8289 2897 8693
intro 8694
imp 420 3319
imp 3286 8696
imp 8328 8697
imp 8317 8698
imp 3209 8699
imp 420 3405
imp 8371 8701
imp 8360 8702
imp 8346 8703
imp 3542 8704
all 8705
imp 420 8458
imp 8425 8707
imp 8401 8708
imp 8390 8709
imp 3644 8710
all 8711
all 8712
imp 420 8509
imp 8476 8714
imp 2419 8715
imp 2401 8716
imp 4216 8717
all 8718
all 8719
all 8720
spec 2547 137 2897
spec 8721 122 8722
spec 8713 5 8723
spec 8706 1 8724
spec 8700 17 8725
mp 2376 8726 2897
mp 8281 8727 2897
mp 8304 8728 2897
mp 3206 8729 2897
mp 201 8730 2897
mp 8289 2897 8731
intro 8732
mp 202 8695 8733
intro 8734
dne 8735
mp 8289 2897 8736
intro 8737
gen 8738
mp 8283 8288 8739
intro 8740
dne 8741
mp 8268 2897 8742
intro 8743
gen 8744
mp 8247 8263 8745
intro 8746
dne 8747
intro 8748
intro 8749
gen 8750
gen 8751
gen 8752
mp 2600 8231 8753
intro 8754
* 2458 17
+ 8756 51
= 8757 137
imp 8758 89
imp 2469 8759
imp 8760 89
= 7 2458
imp 8762 89
all 8763
imp 8764 89
* 2458 122
+ 8766 1
= 8767 633
imp 8768 89
imp 8765 8769
imp 8770 89
imp 2459 3456
+ 2470 5
= 8773 987
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8765 8778
imp 8779 89
imp 2465 8780
imp 8781 89
imp 8772 8782
imp 8783 89
imp 8771 8784
* 2458 5
+ 8786 1
= 8787 987
imp 8788 89
imp 8765 8789
imp 8790 89
imp 2459 2827
= 8773 1203
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8765 8797
imp 8798 89
imp 2465 8799
imp 8800 89
imp 8792 8801
imp 8802 89
imp 8791 8803
all 8804
= 543 1203
imp 8806 89
imp 542 8807
imp 8808 89
imp 557 3531
= 598 1646
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 542 8815
imp 8816 89
imp 562 8817
imp 8818 89
imp 8810 8819
imp 8820 89
imp 8809 8821
all 8822
all 8823
spec 613 137 2897
spec 8824 2458 8825
spec 8805 17 8826
spec 8785 51 8827
+ 226 2456
= 8829 2458
spec 2467 2456 2897
= 8829 1
+ 51 7226
+ 51 8833
+ 51 8834
+ 51 8835
+ 51 8836
+ 51 8837
= 1 2458
= 2458 1
+ 8837 51
= 8841 1
+ 8836 51
+ 51 8843
= 8844 279
= 8843 1
+ 8835 51
+ 51 8847
= 8848 279
= 8847 1
+ 8834 51
+ 51 8851
= 8852 279
= 8851 1
+ 8833 51
+ 51 8855
= 8856 279
= 8855 1
+ 7226 51
+ 51 8859
= 8860 279
+ 7226 1
= 8862 5890
spec 5953 51 5954
spec 8863 51 8864
refl 8860
law 8866
subst 8861 8859 8833 8865 8867
+ 8833 1
+ 51 8862
= 8869 8870
spec 5953 7226 5954
spec 8871 51 8872
subst 8858 8860 8834 8868 8873
refl 8856
law 8875
subst 8857 8855 8834 8874 8876
+ 8834 1
+ 51 8869
= 8878 8879
spec 5953 8833 5954
spec 8880 51 8881
subst 8854 8856 8835 8877 8882
refl 8852
law 8884
subst 8853 8851 8835 8883 8885
+ 8835 1
+ 51 8878
= 8887 8888
spec 5953 8834 5954
spec 8889 51 8890
subst 8850 8852 8836 8886 8891
refl 8848
law 8893
subst 8849 8847 8836 8892 8894
+ 8836 1
+ 51 8887
= 8896 8897
spec 5953 8835 5954
spec 8898 51 8899
subst 8846 8848 8837 8895 8900
refl 8844
law 8902
subst 8845 8843 8837 8901 8903
+ 8837 1
+ 51 8896
= 8905 8906
spec 5953 8836 5954
spec 8907 51 8908
subst 8842 8844 8838 8904 8909
s 8837
= 1 8841
+ 8837 0
s 8913
= 8914 203
add0 8837
law 8916
refl 8914
law 8918
subst 8915 8913 8837 8917 8919
addS 8837 0
law 8921
subst 8842 8914 8911 8920 8922
refl 8841
law 8924
subst 8912 8841 8911 8923 8925
= 2458 203
= 2457 1
s 8836
= 1 8843
+ 8836 0
s 8931
= 8932 203
add0 8836
law 8934
refl 8932
law 8936
subst 8933 8931 8836 8935 8937
addS 8836 0
law 8939
subst 8846 8932 8929 8938 8940
refl 8843
law 8942
subst 8930 8843 8929 8941 8943
= 2457 203
= 2456 1
s 8835
= 1 8847
+ 8835 0
s 8949
= 8950 203
add0 8835
law 8952
refl 8950
law 8954
subst 8951 8949 8835 8953 8955
addS 8835 0
law 8957
subst 8850 8950 8947 8956 8958
refl 8847
law 8960
subst 8948 8847 8947 8959 8961
= 2456 203
= 2455 1
s 8834
= 1 8851
+ 8834 0
s 8967
= 8968 203
add0 8834
law 8970
refl 8968
law 8972
subst 8969 8967 8834 8971 8973
addS 8834 0
law 8975
subst 8854 8968 8965 8974 8976
refl 8851
law 8978
subst 8966 8851 8965 8977 8979
= 2455 203
= 2378 1
s 8833
= 1 8855
+ 8833 0
s 8985
= 8986 203
add0 8833
law 8988
refl 8986
law 8990
subst 8987 8985 8833 8989 8991
addS 8833 0
law 8993
subst 8858 8986 8983 8992 8994
refl 8855
law 8996
subst 8984 8855 8983 8995 8997
= 2378 203
= 2377 1
s 7226
= 1 8859
= 8859 1
s 7244
= 9004 203
refl 9004
law 9006
subst 9005 7244 7226 7246 9007
addS 7226 0
law 9009
subst 9003 9004 9001 9008 9010
refl 8859
law 9012
subst 9002 8859 9001 9011 9013
= 2377 203
refl 2377
law 9016
subst 9015 226 7226 7242 9017
subst 9000 9001 8859 9014 9018
subst 9000 8859 8833 8865 9019
refl 2378
law 9021
subst 8999 2377 8833 9020 9022
subst 8982 8983 8855 8998 9023
subst 8982 8855 8834 8874 9024
refl 2455
law 9026
subst 8981 2378 8834 9025 9027
subst 8964 8965 8851 8980 9028
subst 8964 8851 8835 8883 9029
refl 2456
law 9031
subst 8963 2455 8835 9030 9032
subst 8946 8947 8847 8962 9033
subst 8946 8847 8836 8892 9034
refl 2457
law 9036
subst 8945 2456 8836 9035 9037
subst 8928 8929 8843 8944 9038
subst 8928 8843 8837 8901 9039
refl 2458
law 9041
subst 8927 2457 8837 9040 9042
subst 8840 8911 8841 8926 9043
subst 8840 8841 8838 8910 9044
subst 8839 2458 8838 9045 9042
+ 7226 8836
spec 8863 8836 8864
+ 7226 2456
= 9049 8862
refl 9049
law 9051
subst 9050 2456 8836 9035 9052
+ 1 2456
= 8829 9054
refl 8829
law 9056
subst 9055 226 7226 7242 9057
subst 8832 9049 9047 9053 9058
subst 8832 9047 8838 9048 9059
subst 8832 8838 2458 9046 9060
mp 8830 8831 9061
intro 9062
mp 2469 2897 9063
= 633 1
+ 8766 51
= 1158 9066
+ 8292 0
+ 8292 5
+ 2407 0
= 2408 9070
subst 238 5 0 2897 5523
refl 9068
law 9073
subst 9071 0 5 9072 9074
+ 2407 17
= 1 9076
= 8349 633
imp 9078 89
imp 2406 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 2384 9084
imp 9085 89
imp 8347 9086
imp 9087 89
imp 2379 4705
= 8270 633
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 2406 9094
imp 9095 89
imp 2384 9096
imp 9097 89
imp 9089 9098
imp 9099 89
imp 9100 2409
imp 9088 9101
= 8293 987
imp 9103 89
imp 2406 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 2384 9109
imp 9110 89
imp 8291 9111
imp 9112 89
imp 2379 3456
= 8270 987
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 2406 9119
imp 9120 89
imp 2384 9121
imp 9122 89
imp 9114 9123
imp 9124 89
= 8234 633
imp 9125 9126
imp 9113 9127
all 9128
= 568 1203
imp 9130 89
imp 566 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 562 9136
imp 9137 89
imp 558 9138
imp 9139 89
imp 557 2827
= 598 1203
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 542 9146
imp 9147 89
imp 562 9148
imp 9149 89
imp 9141 9150
imp 9151 89
= 543 987
imp 9152 9153
imp 9140 9154
all 9155
all 9156
spec 698 122 2897
spec 9157 2378 9158
spec 9129 17 9159
spec 9102 5 9160
mp 2419 9161 2897
mp 2401 9162 2897
refl 9069
law 9164
subst 9077 9069 122 9163 9165
subst 4949 9069 9068 9075 9166
subst 4705 122 9068 9167 4917
+ 9070 9070
s 9169
= 9170 1
+ 17 2261
+ 17 9172
+ 17 9173
+ 17 9174
+ 17 9175
+ 17 9176
+ 51 9177
= 1 9066
= 9066 1
+ 9177 51
+ 122 2374
+ 122 9182
+ 122 9183
+ 122 9184
+ 122 9185
+ 122 9186
+ 9187 51
= 9188 1
+ 51 9176
+ 17 9190
+ 122 279
+ 51 123
= 9192 9193
spec 6544 51 6545
spec 9194 9176 9195
+ 9176 51
+ 17 9197
+ 9186 51
+ 122 9199
= 9200 123
= 9199 1
+ 51 9175
+ 17 9203
spec 9194 9175 9195
+ 9175 51
+ 17 9206
+ 9185 51
+ 122 9208
= 9209 123
= 9208 1
+ 51 9174
+ 17 9212
spec 9194 9174 9195
+ 9174 51
+ 17 9215
+ 9184 51
+ 122 9217
= 9218 123
= 9217 1
+ 51 9173
+ 17 9221
spec 9194 9173 9195
+ 9173 51
+ 17 9224
+ 9183 51
+ 122 9226
= 9227 123
= 9226 1
+ 51 9172
+ 17 9230
spec 9194 9172 9195
+ 9172 51
+ 17 9233
+ 9182 51
+ 122 9235
= 9236 123
= 9235 1
+ 51 2261
+ 17 9239
spec 9194 2261 9195
+ 2261 51
+ 17 9242
+ 2374 51
+ 122 9244
= 9245 123
= 9244 1
+ 17 4722
spec 9194 17 9195
+ 17 5699
+ 122 5683
= 9251 123
refl 9250
law 9253
subst 9252 5699 4722 5705 9254
+ 2374 1
+ 122 123
= 9256 9257
spec 6566 17 6567
spec 9258 51 9259
subst 9247 9250 9248 9255 9260
subst 9247 9248 9239 9249 9261
refl 9243
law 9263
subst 9246 9242 9239 9262 9264
+ 9182 1
+ 122 9256
= 9266 9267
spec 6566 2261 6567
spec 9268 51 9269
subst 9238 9243 9240 9265 9270
subst 9238 9240 9230 9241 9271
refl 9234
law 9273
subst 9237 9233 9230 9272 9274
+ 9183 1
+ 122 9266
= 9276 9277
spec 6566 9172 6567
spec 9278 51 9279
subst 9229 9234 9231 9275 9280
subst 9229 9231 9221 9232 9281
refl 9225
law 9283
subst 9228 9224 9221 9282 9284
+ 9184 1
+ 122 9276
= 9286 9287
spec 6566 9173 6567
spec 9288 51 9289
subst 9220 9225 9222 9285 9290
subst 9220 9222 9212 9223 9291
refl 9216
law 9293
subst 9219 9215 9212 9292 9294
+ 9185 1
+ 122 9286
= 9296 9297
spec 6566 9174 6567
spec 9298 51 9299
subst 9211 9216 9213 9295 9300
subst 9211 9213 9203 9214 9301
refl 9207
law 9303
subst 9210 9206 9203 9302 9304
+ 9186 1
+ 122 9296
= 9306 9307
spec 6566 9175 6567
spec 9308 51 9309
subst 9202 9207 9204 9305 9310
subst 9202 9204 9190 9205 9311
refl 9198
law 9313
subst 9201 9197 9190 9312 9314
+ 9187 1
+ 122 9306
= 9316 9317
spec 6566 9176 6567
spec 9318 51 9319
subst 9189 9198 9191 9315 9320
subst 9189 9191 9178 9196 9321
= 9066 5941
= 8766 1
* 8838 17
* 8838 122
= 9326 1
* 8837 17
+ 5763 9328
* 8837 122
+ 5750 9330
= 9331 1
+ 17 9328
+ 122 9330
= 9334 123
= 9330 1
* 8836 17
+ 5763 9337
* 8836 122
+ 5750 9339
= 9340 1
+ 17 9337
+ 122 9339
= 9343 123
= 9339 1
* 8835 17
+ 5763 9346
* 8835 122
+ 5750 9348
= 9349 1
+ 17 9346
+ 122 9348
= 9352 123
= 9348 1
* 8834 17
+ 5763 9355
* 8834 122
+ 5750 9357
= 9358 1
+ 17 9355
+ 122 9357
= 9361 123
= 9357 1
* 8833 17
+ 5763 9364
* 8833 122
+ 5750 9366
= 9367 1
+ 17 9364
+ 122 9366
= 9370 123
= 9366 1
* 7226 17
+ 5763 9373
* 7226 122
+ 5750 9375
= 9376 1
+ 17 9373
+ 122 9375
= 9379 123
= 9375 1
+ 5763 5763
+ 5750 5750
= 9383 1
+ 17 5763
+ 122 5750
= 9386 123
spec 56 17 2897
refl 9385
law 9389
subst 9387 5763 17 9388 9390
+ 1 5750
= 9383 9392
refl 9382
law 9394
subst 9393 5763 17 9388 9395
subst 9384 9385 2261 9391 9396
* 7226 1
+ 55 55
= 9398 9399
spec 5916 51 5917
spec 9400 17 9401
subst 9381 9382 2261 9397 9402
refl 9378
law 9404
subst 9380 9373 2261 9403 9405
+ 1 9375
= 9376 9407
refl 9374
law 9409
subst 9408 5763 17 9388 9410
subst 9377 9378 9172 9406 9411
* 8833 1
+ 55 9398
= 9413 9414
spec 5916 7226 5917
spec 9415 17 9416
subst 9372 9374 9172 9412 9417
refl 9369
law 9419
subst 9371 9364 9172 9418 9420
+ 1 9366
= 9367 9422
refl 9365
law 9424
subst 9423 5763 17 9388 9425
subst 9368 9369 9173 9421 9426
* 8834 1
+ 55 9413
= 9428 9429
spec 5916 8833 5917
spec 9430 17 9431
subst 9363 9365 9173 9427 9432
refl 9360
law 9434
subst 9362 9355 9173 9433 9435
+ 1 9357
= 9358 9437
refl 9356
law 9439
subst 9438 5763 17 9388 9440
subst 9359 9360 9174 9436 9441
* 8835 1
+ 55 9428
= 9443 9444
spec 5916 8834 5917
spec 9445 17 9446
subst 9354 9356 9174 9442 9447
refl 9351
law 9449
subst 9353 9346 9174 9448 9450
+ 1 9348
= 9349 9452
refl 9347
law 9454
subst 9453 5763 17 9388 9455
subst 9350 9351 9175 9451 9456
* 8836 1
+ 55 9443
= 9458 9459
spec 5916 8835 5917
spec 9460 17 9461
subst 9345 9347 9175 9457 9462
refl 9342
law 9464
subst 9344 9337 9175 9463 9465
+ 1 9339
= 9340 9467
refl 9338
law 9469
subst 9468 5763 17 9388 9470
subst 9341 9342 9176 9466 9471
* 8837 1
+ 55 9458
= 9473 9474
spec 5916 8836 5917
spec 9475 17 9476
subst 9336 9338 9176 9472 9477
refl 9333
law 9479
subst 9335 9328 9176 9478 9480
+ 1 9330
= 9331 9482
refl 9329
law 9484
subst 9483 5763 17 9388 9485
subst 9332 9333 9177 9481 9486
* 8838 1
+ 55 9473
= 9488 9489
spec 5916 8837 5917
spec 9490 17 9491
subst 9327 9329 9177 9487 9492
= 8766 2675
refl 8756
law 9495
subst 9494 2458 8838 9045 9496
subst 9324 9325 9177 9493 9497
refl 8757
law 9499
subst 9323 8756 9177 9498 9500
subst 9180 9181 9178 9322 9501
subst 9179 8757 9178 9502 9500
s 9177
= 1 9188
+ 9177 0
s 9506
+ 9187 0
s 9508
= 9509 203
add0 9177
law 9511
refl 9507
law 9513
subst 9510 9506 9177 9512 9514
addS 9177 0
law 9516
subst 9189 9507 9504 9515 9517
refl 9181
law 9519
subst 9505 9181 9504 9518 9520
= 9170 203
+ 9068 9068
= 9169 1
+ 9173 9173
+ 9183 9183
= 9526 1
+ 9172 9173
+ 17 9528
+ 9182 9183
+ 122 9530
= 9531 123
= 9530 1
+ 2261 9173
+ 17 9534
+ 2374 9183
+ 122 9536
= 9537 123
spec 9258 9173 9259
refl 9535
law 9540
subst 9538 9534 9175 9539 9541
spec 9268 9173 9269
subst 9533 9535 9176 9542 9543
refl 9529
law 9545
subst 9532 9528 9176 9544 9546
spec 9278 9173 9279
subst 9527 9529 9177 9547 9548
+ 9173 9068
+ 9183 9070
= 9551 9276
= 9070 1
+ 9173 0
add0 9173
law 9555
= 9070 5980
= 2407 1
= 2407 2675
refl 8292
law 9560
subst 9559 2378 8834 9025 9561
subst 9558 9355 9173 9433 9562
subst 9557 8292 9173 9563 9074
subst 9553 9554 9173 9556 9564
refl 9550
law 9566
subst 9552 9068 9173 9565 9567
+ 1 9070
= 9169 9569
refl 9523
law 9571
subst 9570 9068 9173 9565 9572
subst 9524 9550 9525 9568 9573
subst 9524 9525 9177 9549 9574
s 9523
refl 9576
law 9577
subst 9522 9523 9177 9575 9578
subst 9171 9504 9181 9521 9579
subst 9171 9181 9178 9322 9580
subst 9171 9178 8757 9503 9581
subst 9067 9068 122 9168 9582
subst 9065 2375 8757 9583 2897
refl 137
law 9585
subst 3456 137 8757 9584 9586
mp 8758 9064 9587
intro 9588
mp 8761 8828 9589
mp 2482 2897 9590
intro 9591
dne 9592
intro 9593
intro 9594
mp 2504 2897 9595
+ 2264 0
+ 1 9597
+ 9597 9597
= 9598 9599
* 226 122
+ 9601 0
+ 9602 1
= 8 9603
= 5 9602
imp 9604 9605
spec 40 1 2897
spec 39 9597 9607
spec 9606 9597 9608
+ 5 9602
= 9610 1
+ 9597 1
+ 9602 5
= 9613 1
+ 9602 9602
= 1 9615
= 9615 1
+ 2261 2261
spec 9258 2261 9259
+ 2261 9597
+ 2374 9602
= 9621 9256
= 9602 1
+ 2261 0
add0 2261
law 9625
= 9602 5980
= 9601 1
= 9601 2675
refl 2264
law 9630
subst 9629 226 7226 7242 9631
subst 9628 9373 2261 9403 9632
refl 9597
law 9634
subst 9627 2264 2261 9633 9635
subst 9623 9624 2261 9626 9636
refl 9620
law 9638
subst 9622 9597 2261 9637 9639
+ 1 9602
= 9615 9641
refl 9599
law 9643
subst 9642 9597 2261 9637 9644
subst 9617 9620 9618 9640 9645
subst 9617 9618 9173 9619 9646
subst 9616 9599 9173 9647 9644
subst 9553 9173 9599 9648 9565
subst 4949 9068 9599 9649 9167
* 226 9602
s 9651
= 138 9652
imp 9653 89
all 9654
imp 9655 89
+ 9651 1
= 9657 137
imp 9658 89
all 9659
imp 9660 89
+ 4491 0
* 226 9662
+ 9663 1
= 9664 633
imp 9665 89
all 9666
imp 9667 89
s 9663
= 6642 9669
imp 9670 89
all 9671
imp 9672 89
= 137 9603
imp 3286 9674
imp 9673 9675
imp 9668 9676
imp 3209 9677
= 2265 987
imp 9679 89
all 9680
imp 9681 89
+ 987 1
= 9683 2270
imp 9684 89
all 9685
imp 9686 89
= 633 8
imp 8371 9688
imp 9687 9689
imp 9682 9690
imp 3542 9691
all 9692
= 1203 2262
imp 4139 1739
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 1255
imp 9699 89
imp 9701 1269
imp 9702 89
imp 9700 9703
imp 9704 89
imp 1198 9705
imp 2056 9706
all 9707
all 9708
imp 9709 2118
imp 9710 89
imp 9711 89
imp 1179 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 2365
imp 2274 9721
imp 2269 9722
imp 9694 9723
all 9724
all 9725
spec 2372 137 2897
spec 9726 122 9727
spec 9693 9597 9728
spec 9678 1 9729
mp 2376 9730 2897
= 9657 9651
imp 9732 89
all 9733
imp 9734 89
= 9664 9663
imp 9736 89
all 9737
imp 9738 89
= 9664 5
imp 9740 89
all 9741
imp 9742 89
imp 9743 9743
imp 9739 9744
+ 4525 0
* 226 9746
+ 9747 1
= 9748 17
imp 9749 89
all 9750
imp 9751 89
= 9748 5
imp 9753 89
all 9754
imp 9755 89
imp 118 9756
imp 9752 9757
all 9758
* 226 9597
spec 135 9760 2897
spec 9759 9760 9761
spec 9745 122 9762
= 9760 9760
= 9651 1
imp 9765 9743
spec 120 9760 2897
spec 9766 9760 9767
refl 9760
law 9769
mp 9764 9768 9770
mp 9735 9763 9771
+ 9070 1
= 9773 137
imp 9774 89
all 9775
imp 9776 89
= 9657 9070
imp 9778 89
all 9779
imp 9780 89
+ 8348 0
= 9664 9782
imp 9783 89
all 9784
imp 9785 89
+ 9782 1
= 9787 5
imp 9788 89
all 9789
imp 9790 89
imp 9791 9743
imp 9786 9792
spec 9759 9068 9761
spec 9793 122 9794
+ 9760 0
= 9796 9068
spec 9779 0 2897
+ 9651 0
= 9799 1
= 1 9070
subst 9801 9068 9173 9565 9074
= 9799 5980
* 7226 2261
* 7226 2374
= 9805 1
* 51 2261
+ 9807 9807
* 51 2374
+ 9809 9809
= 9810 1
+ 2261 9807
+ 2374 9809
= 9813 9256
= 9809 1
* 51 123
+ 5750 55
= 9816 9817
spec 6094 17 6095
spec 9818 17 9819
subst 9815 9382 2261 9397 9820
refl 9812
law 9822
subst 9814 9807 2261 9821 9823
+ 1 9809
= 9810 9825
refl 9808
law 9827
subst 9826 9807 2261 9821 9828
subst 9811 9812 9618 9824 9829
spec 9400 2261 9401
subst 9806 9808 9618 9830 9831
subst 9806 9618 9173 9619 9832
* 7226 9597
* 7226 9602
= 9835 9398
refl 9834
law 9837
subst 9836 9597 2261 9637 9838
* 1 9602
= 9651 9840
subst 9841 226 7226 7242 9770
subst 9765 9834 9804 9839 9842
subst 9765 9804 9173 9833 9843
refl 9796
law 9845
subst 9803 9760 9173 9844 9846
subst 9800 9554 9173 9556 9847
subst 9800 9173 9068 9802 9848
mp 9797 9798 9849
intro 9850
mp 9781 9795 9851
= 9068 122
imp 9553 9791
spec 120 9068 2897
spec 9854 122 9855
mp 9853 9856 9168
mp 9777 9852 9857
mp 9661 9772 9858
mp 9661 9731 9859
= 9773 9652
imp 9861 89
all 9862
imp 9863 89
= 138 9070
imp 9865 89
all 9866
imp 9867 89
= 6642 9782
imp 9869 89
all 9870
imp 9871 89
= 6642 5
imp 9873 89
all 9874
imp 9875 89
imp 9791 9876
imp 9872 9877
s 9760
= 9683 17
imp 9880 89
all 9881
imp 9882 89
= 9683 5
imp 9884 89
all 9885
imp 9886 89
imp 118 9887
imp 9883 9888
all 9889
spec 135 122 2897
spec 9890 9068 9891
spec 9878 9879 9892
= 122 9068
imp 4949 9876
spec 120 122 2897
spec 9895 9068 9896
mp 9894 9897 9167
mp 9868 9893 9898
+ 9652 1
= 9900 9652
imp 9901 89
all 9902
imp 9903 89
= 9787 9669
imp 9905 89
all 9906
imp 9907 89
+ 9669 1
= 9909 5
imp 9910 89
all 9911
imp 9912 89
imp 9913 9791
imp 9908 9914
* 2378 633
+ 9916 0
+ 9917 1
= 9918 17
imp 9919 89
all 9920
imp 9921 89
= 9918 5
imp 9923 89
all 9924
imp 9925 89
imp 118 9926
imp 9922 9927
all 9928
spec 135 9068 2897
spec 9929 9879 9930
spec 9915 9879 9931
+ 9068 51
= 9933 9879
spec 9862 51 2897
+ 9070 51
= 9936 1
= 1 9652
= 9652 1
s 9173
= 1 9226
s 9554
+ 9183 0
s 9943
= 9944 203
refl 9942
law 9946
subst 9945 9554 9173 9556 9947
addS 9173 0
law 9949
subst 9229 9942 9940 9948 9950
refl 9224
law 9952
subst 9941 9224 9940 9951 9953
= 9652 203
refl 9879
law 9956
subst 9955 9760 9173 9844 9957
subst 9939 9940 9224 9954 9958
subst 9939 9224 9221 9282 9959
subst 9938 9879 9221 9960 9957
= 9936 5941
refl 9933
law 9963
subst 9962 9068 9173 9565 9964
subst 9937 9224 9221 9282 9965
subst 9937 9221 9879 9961 9966
mp 9934 9935 9967
intro 9968
mp 9864 9932 9969
= 9879 9879
imp 9939 9913
spec 120 9879 2897
spec 9972 9879 9973
mp 9971 9974 9957
mp 9904 9970 9975
mp 9864 9899 9976
mp 9656 9860 9977
mp 2453 9978 2897
subst 4705 122 9612 9979 4917
subst 9614 122 9599 9650 9980
+ 1 2261
= 1 9613
+ 2261 1
+ 2374 5
= 9985 1
+ 17 42
+ 122 8
+ 5 123
= 9988 9989
spec 6544 1 6545
spec 9990 17 9991
+ 17 25
+ 122 145
= 9994 123
spec 5703 1 5704
refl 9993
law 9997
subst 9995 25 42 9996 9998
spec 9258 1 9259
subst 9986 9993 9987 9999 10000
subst 9986 9987 9982 9992 10001
= 9613 13
refl 9612
law 10004
subst 10003 9597 2261 9637 10005
subst 9614 9984 9982 10002 10006
subst 9983 9612 9982 10007 10005
= 9610 8
refl 9598
law 10010
subst 10009 9597 2261 9637 10011
subst 9611 9982 9612 10008 10012
subst 9611 9612 9599 9981 10013
mp 9600 9609 10014
subst 253 1 9597 10015 5353
+ 5710 5710
= 9597 10017
= 9602 730
imp 10019 89
spec 10020 5710 2897
+ 5712 5712
= 1 10022
= 10022 1
+ 17 5710
+ 122 5712
= 10026 123
refl 10025
law 10028
subst 10027 5710 17 5716 10029
+ 1 5712
= 10022 10031
refl 10017
law 10033
subst 10032 5710 17 5716 10034
subst 10024 10025 2261 10030 10035
subst 10023 10017 2261 10036 10034
subst 9623 2261 10017 10037 9637
mp 10018 10021 10038
intro 10039
subst 734 9597 1 10016 10040
intro 10041
mp 2505 9596 10042
intro 10043
intro 10044
intro 10045
intro 10046
intro 10047
intro 10048
gen 10049
gen 10050
gen 10051
gen 10052
gen 10053
mp 2548 8755 10054
intro 10055
+ 9601 51
= 10057 730
imp 10058 89
all 10059
imp 10060 89
= 713 10057
imp 10062 89
all 10063
imp 10064 89
spec 1109 17 2897
imp 10061 10065
imp 10065 10061
imp 10068 89
imp 10067 10069
+ 2264 51
spec 743 10071 2897
mp 10067 2897 2897
intro 10073
intro 10074
mp 10070 10072 10075
intro 10076
dne 10077
mp 10061 10078 2897
mp 10065 10066 10079
intro 10080
+ 10071 9597
= 9598 10082
+ 10057 1
= 8 10084
= 5 10057
imp 10085 10086
spec 39 10071 9607
spec 10087 9597 10088
+ 8292 51
+ 2407 51
= 10091 1
+ 10057 9602
= 1 10093
= 10093 1
+ 9239 2261
+ 51 2374
+ 10097 2374
= 10098 1
+ 51 9618
+ 2374 2374
+ 51 10101
= 10102 279
refl 10100
law 10104
subst 10103 9618 9173 9619 10105
+ 10097 1
+ 51 9256
= 10107 10108
spec 5953 2261 5954
spec 10109 2261 10110
subst 10099 10100 9221 10106 10111
+ 9239 9597
+ 10097 9602
= 10114 10107
refl 10113
law 10116
subst 10115 9597 2261 9637 10117
= 10093 9641
= 10057 1
= 10057 5941
refl 10071
law 10122
subst 10121 2264 2261 9633 10123
subst 10120 9242 9239 9262 10124
refl 10082
law 10126
subst 10119 10071 9239 10125 10127
subst 10095 10113 10096 10118 10128
subst 10095 10096 9221 10112 10129
subst 10094 10082 9221 10130 10127
= 10091 5941
refl 10090
law 10133
subst 10132 8292 9173 9563 10134
subst 10092 9224 9221 9282 10135
subst 10092 9221 10082 10131 10136
= 2408 10091
subst 238 5 51 2897 5523
subst 10138 51 5 10139 10134
subst 4949 9069 10090 10140 9166
subst 4949 10090 10082 10137 10141
+ 10091 1
= 10143 137
imp 10144 89
all 10145
imp 10146 89
= 9657 10091
imp 10148 89
all 10149
imp 10150 89
+ 8348 51
= 9664 10152
imp 10153 89
all 10154
imp 10155 89
+ 10152 1
= 10157 5
imp 10158 89
all 10159
imp 10160 89
imp 10161 9743
imp 10156 10162
spec 9759 10090 9761
spec 10163 122 10164
+ 9760 51
= 10166 10090
spec 10149 51 2897
+ 9651 51
= 10169 1
= 1 10091
subst 10171 10090 9221 10136 10134
= 10169 5941
refl 10166
law 10174
subst 10173 9760 9173 9844 10175
subst 10170 9224 9221 9282 10176
subst 10170 9221 10090 10172 10177
mp 10167 10168 10178
intro 10179
mp 10151 10165 10180
= 10090 122
imp 10092 10161
spec 120 10090 2897
spec 10183 122 10184
subst 4705 122 10090 10141 4917
mp 10182 10185 10186
mp 10147 10181 10187
mp 9661 9772 10188
mp 9661 9731 10189
= 10143 9652
imp 10191 89
all 10192
imp 10193 89
= 138 10091
imp 10195 89
all 10196
imp 10197 89
= 6642 10152
imp 10199 89
all 10200
imp 10201 89
imp 10161 9876
imp 10202 10203
spec 9890 10090 9891
spec 10204 9879 10205
= 122 10090
spec 9895 10090 9896
mp 10207 10208 10141
mp 10198 10206 10209
= 10157 9669
imp 10211 89
all 10212
imp 10213 89
imp 9913 10161
imp 10214 10215
+ 9916 51
+ 10217 1
= 10218 17
imp 10219 89
all 10220
imp 10221 89
= 10218 5
imp 10223 89
all 10224
imp 10225 89
imp 118 10226
imp 10222 10227
all 10228
spec 135 10090 2897
spec 10229 9879 10230
spec 10216 9879 10231
+ 10090 0
= 10233 9879
spec 10192 0 2897
+ 10091 0
= 10236 1
+ 9221 0
add0 9221
law 10239
= 10236 5980
refl 10233
law 10242
subst 10241 10090 9221 10136 10243
subst 10237 10238 9221 10240 10244
subst 10237 9221 9879 9961 10245
mp 10234 10235 10246
intro 10247
mp 10194 10232 10248
mp 9904 10249 9975
mp 10194 10210 10250
mp 9656 10190 10251
mp 2453 10252 2897
subst 4705 122 9612 10253 4917
subst 9614 122 10082 10142 10254
subst 9611 9612 10082 10255 10013
mp 10083 10089 10256
subst 734 1 10071 10257 2897
mp 10061 10081 10258
intro 10259
mp 734 10260 2897
intro 10261
dne 10262
intro 10263
mp 2504 2897 10264
= 2377 2457
+ 2378 1
= 10267 2457
imp 10268 89
all 10269
imp 10270 89
= 10267 5
imp 10272 89
all 10273
imp 10274 89
imp 9000 89
imp 10275 10276
spec 199 2377 2897
spec 10277 2457 10278
+ 2378 2377
= 10280 2457
spec 10269 2377 2897
= 10280 1
= 1 2457
subst 10284 2457 8837 9040 9037
+ 8834 8833
= 10286 1
+ 8833 8833
+ 51 10288
= 10289 279
= 10288 1
+ 7226 8833
+ 51 10292
= 10293 279
spec 8863 8833 8864
refl 10293
law 10296
subst 10294 10292 8835 10295 10297
spec 8871 8833 8872
subst 10291 10293 8836 10298 10299
refl 10289
law 10301
subst 10290 10288 8836 10300 10302
spec 8880 8833 8881
subst 10287 10289 8837 10303 10304
+ 8834 2377
= 10306 8878
refl 10306
law 10308
subst 10307 2377 8833 9020 10309
+ 1 2377
= 10280 10311
refl 10280
law 10313
subst 10312 2378 8834 9025 10314
subst 10283 10306 10286 10310 10315
subst 10283 10286 8837 10305 10316
subst 10283 8837 2457 10285 10317
mp 10281 10282 10318
intro 10319
mp 10271 10279 10320
= 2377 137
imp 2459 10322
= 10267 2458
imp 10324 89
all 10325
imp 10326 89
+ 2470 2377
= 10328 633
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 10327 10333
imp 10334 89
imp 2465 10335
imp 10336 89
imp 10323 10337
imp 10338 89
= 2377 633
imp 2459 10340
= 10328 987
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 10327 10346
imp 10347 89
imp 2465 10348
imp 10349 89
imp 10341 10350
imp 10351 89
imp 8784 9000
imp 10352 10353
imp 2459 8378
= 179 2458
imp 10356 89
all 10357
imp 10358 89
+ 2470 17
= 10360 1203
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10359 10365
imp 10366 89
imp 2465 10367
imp 10368 89
imp 10355 10369
imp 10370 89
imp 8803 114
imp 10371 10372
all 10373
= 5 1203
imp 557 10375
= 1012 1646
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 895 10381
imp 10382 89
imp 562 10383
imp 10384 89
imp 10376 10385
imp 10386 89
imp 8821 114
imp 10387 10388
all 10389
all 10390
spec 1028 137 2897
spec 10391 2458 10392
spec 10374 2377 10393
spec 10354 2457 10394
+ 8756 2377
= 10396 137
imp 10397 89
imp 10327 10398
imp 10399 89
spec 8785 2377 8827
+ 2378 2378
= 10402 2458
spec 10325 2378 2897
= 10402 1
+ 8834 8834
= 10406 1
+ 8833 8834
+ 51 10408
= 10409 279
= 10408 1
+ 7226 8834
+ 51 10412
= 10413 279
spec 8863 8834 8864
refl 10413
law 10416
subst 10414 10412 8836 10415 10417
spec 8871 8834 8872
subst 10411 10413 8837 10418 10419
refl 10409
law 10421
subst 10410 10408 8837 10420 10422
spec 8880 8834 8881
subst 10407 10409 8838 10423 10424
+ 8834 2378
= 10426 8878
refl 10426
law 10428
subst 10427 2378 8834 9025 10429
+ 1 2378
= 10402 10431
refl 10402
law 10433
subst 10432 2378 8834 9025 10434
subst 10405 10426 10406 10430 10435
subst 10405 10406 8838 10425 10436
subst 10405 8838 2458 9046 10437
mp 10403 10404 10438
intro 10439
mp 10327 2897 10440
+ 8766 2377
= 1158 10442
+ 10091 10091
s 10444
= 10445 1
+ 51 9178
+ 51 10447
= 1 10442
= 10442 1
+ 9177 8833
+ 9187 8833
= 10452 1
+ 51 9190
+ 51 10454
+ 17 10455
+ 51 9186
+ 51 10457
+ 51 10458
+ 122 10459
= 10460 1
+ 17 10454
+ 51 10462
+ 122 10458
+ 51 10464
= 10465 279
= 10464 1
+ 51 9191
+ 122 10457
+ 51 10469
= 10470 279
refl 10468
law 10472
subst 10471 9191 9178 9196 10473
spec 9194 9190 9195
subst 10467 10468 10447 10474 10475
refl 10463
law 10477
subst 10466 10462 10447 10476 10478
spec 9194 10454 9195
subst 10461 10463 10448 10479 10480
+ 9176 8833
+ 17 10482
+ 9186 8833
+ 122 10484
= 10485 123
= 10484 1
+ 51 9203
+ 51 10488
+ 17 10489
+ 51 9185
+ 51 10491
+ 51 10492
+ 122 10493
= 10494 1
+ 17 10488
+ 51 10496
+ 122 10492
+ 51 10498
= 10499 279
= 10498 1
+ 51 9204
+ 122 10491
+ 51 10503
= 10504 279
refl 10502
law 10506
subst 10505 9204 9190 9205 10507
spec 9194 9203 9195
subst 10501 10502 10454 10508 10509
refl 10497
law 10511
subst 10500 10496 10454 10510 10512
spec 9194 10488 9195
subst 10495 10497 10455 10513 10514
+ 9175 8833
+ 17 10516
+ 9185 8833
+ 122 10518
= 10519 123
= 10518 1
+ 51 9212
+ 51 10522
+ 17 10523
+ 51 9184
+ 51 10525
+ 51 10526
+ 122 10527
= 10528 1
+ 17 10522
+ 51 10530
+ 122 10526
+ 51 10532
= 10533 279
= 10532 1
+ 51 9213
+ 122 10525
+ 51 10537
= 10538 279
refl 10536
law 10540
subst 10539 9213 9203 9214 10541
spec 9194 9212 9195
subst 10535 10536 10488 10542 10543
refl 10531
law 10545
subst 10534 10530 10488 10544 10546
spec 9194 10522 9195
subst 10529 10531 10489 10547 10548
+ 9174 8833
+ 17 10550
+ 9184 8833
+ 122 10552
= 10553 123
= 10552 1
+ 51 9221
+ 51 10556
+ 17 10557
+ 51 9183
+ 51 10559
+ 51 10560
+ 122 10561
= 10562 1
+ 17 10556
+ 51 10564
+ 122 10560
+ 51 10566
= 10567 279
= 10566 1
+ 51 9222
+ 122 10559
+ 51 10571
= 10572 279
refl 10570
law 10574
subst 10573 9222 9212 9223 10575
spec 9194 9221 9195
subst 10569 10570 10522 10576 10577
refl 10565
law 10579
subst 10568 10564 10522 10578 10580
spec 9194 10556 9195
subst 10563 10565 10523 10581 10582
+ 9173 8833
+ 17 10584
+ 9183 8833
+ 122 10586
= 10587 123
= 10586 1
+ 51 9230
+ 51 10590
+ 17 10591
+ 51 9182
+ 51 10593
+ 51 10594
+ 122 10595
= 10596 1
+ 17 10590
+ 51 10598
+ 122 10594
+ 51 10600
= 10601 279
= 10600 1
+ 51 9231
+ 122 10593
+ 51 10605
= 10606 279
refl 10604
law 10608
subst 10607 9231 9221 9232 10609
spec 9194 9230 9195
subst 10603 10604 10556 10610 10611
refl 10599
law 10613
subst 10602 10598 10556 10612 10614
spec 9194 10590 9195
subst 10597 10599 10557 10615 10616
+ 9172 8833
+ 17 10618
+ 9182 8833
+ 122 10620
= 10621 123
= 10620 1
+ 51 9239
+ 51 10624
+ 17 10625
+ 51 10097
+ 51 10627
+ 122 10628
= 10629 1
+ 17 10624
+ 51 10631
+ 122 10627
+ 51 10633
= 10634 279
= 10633 1
+ 51 9240
+ 122 10097
+ 51 10638
= 10639 279
refl 10637
law 10641
subst 10640 9240 9230 9241 10642
spec 9194 9239 9195
subst 10636 10637 10590 10643 10644
refl 10632
law 10646
subst 10635 10631 10590 10645 10647
spec 9194 10624 9195
subst 10630 10632 10591 10648 10649
+ 2261 8833
+ 17 10651
+ 2374 8833
+ 122 10653
= 10654 123
= 10653 1
+ 51 4722
+ 51 10657
+ 17 10658
+ 51 122
+ 51 10660
+ 51 10661
+ 122 10662
= 10663 1
+ 17 10657
+ 51 10665
+ 122 10661
+ 51 10667
= 10668 279
= 10667 1
+ 51 9248
+ 122 10660
+ 51 10672
= 10673 279
refl 10671
law 10675
subst 10674 9248 9239 9249 10676
spec 9194 4722 9195
subst 10670 10671 10624 10677 10678
refl 10666
law 10680
subst 10669 10665 10624 10679 10681
spec 9194 10657 9195
subst 10664 10666 10625 10682 10683
+ 17 8833
+ 17 10685
+ 122 8833
+ 122 10687
= 10688 123
= 10687 1
+ 17 7226
+ 51 10691
+ 122 7226
+ 51 10693
= 10694 279
= 10693 1
+ 51 5699
+ 51 5683
= 10698 279
refl 10697
law 10700
subst 10699 5699 4722 5705 10701
spec 9194 51 9195
subst 10696 10697 10657 10702 10703
refl 10692
law 10705
subst 10695 10691 10657 10704 10706
spec 9194 7226 9195
subst 10690 10692 10658 10707 10708
refl 10686
law 10710
subst 10689 10685 10658 10709 10711
spec 9258 8833 9259
subst 10656 10686 10659 10712 10713
subst 10656 10659 10625 10684 10714
refl 10652
law 10716
subst 10655 10651 10625 10715 10717
spec 9268 8833 9269
subst 10623 10652 10626 10718 10719
subst 10623 10626 10591 10650 10720
refl 10619
law 10722
subst 10622 10618 10591 10721 10723
spec 9278 8833 9279
subst 10589 10619 10592 10724 10725
subst 10589 10592 10557 10617 10726
refl 10585
law 10728
subst 10588 10584 10557 10727 10729
spec 9288 8833 9289
subst 10555 10585 10558 10730 10731
subst 10555 10558 10523 10583 10732
refl 10551
law 10734
subst 10554 10550 10523 10733 10735
spec 9298 8833 9299
subst 10521 10551 10524 10736 10737
subst 10521 10524 10489 10549 10738
refl 10517
law 10740
subst 10520 10516 10489 10739 10741
spec 9308 8833 9309
subst 10487 10517 10490 10742 10743
subst 10487 10490 10455 10515 10744
refl 10483
law 10746
subst 10486 10482 10455 10745 10747
spec 9318 8833 9319
subst 10453 10483 10456 10748 10749
subst 10453 10456 10448 10481 10750
+ 9177 2377
+ 9187 2377
= 10753 9316
refl 10752
law 10755
subst 10754 2377 8833 9020 10756
= 10442 10311
refl 10396
law 10759
subst 10758 8756 9177 9498 10760
subst 10450 10752 10451 10757 10761
subst 10450 10451 10448 10751 10762
subst 10449 10396 10448 10763 10760
+ 10447 51
+ 51 9187
+ 51 10766
+ 10767 51
= 10768 1
+ 9178 51
+ 51 10770
+ 10766 51
+ 51 10772
= 10773 279
= 10772 1
+ 51 9181
+ 51 9188
= 10777 279
refl 10776
law 10779
subst 10778 9181 9178 9322 10780
+ 10766 1
+ 51 9316
= 10782 10783
spec 5953 9177 5954
spec 10784 51 10785
subst 10775 10776 10447 10781 10786
refl 10771
law 10788
subst 10774 10770 10447 10787 10789
+ 10767 1
+ 51 10782
= 10791 10792
spec 5953 9178 5954
spec 10793 51 10794
subst 10769 10771 10448 10790 10795
s 10447
= 1 10768
+ 10447 0
s 10799
+ 10767 0
s 10801
= 10802 203
add0 10447
law 10804
refl 10800
law 10806
subst 10803 10799 10447 10805 10807
addS 10447 0
law 10809
subst 10769 10800 10797 10808 10810
refl 10765
law 10812
subst 10798 10765 10797 10811 10813
= 10445 203
+ 10090 10090
= 10444 1
+ 9221 9221
+ 10559 10559
= 10819 1
+ 9173 9221
+ 51 10821
+ 9183 10559
+ 51 10823
= 10824 279
= 10823 1
+ 9172 9221
+ 17 10827
+ 9182 10559
+ 122 10829
= 10830 123
= 10829 1
+ 2261 9221
+ 17 10833
+ 2374 10559
+ 122 10835
= 10836 123
= 10835 1
+ 17 9222
+ 122 10571
= 10840 123
refl 10839
law 10842
subst 10841 9222 9212 9223 10843
spec 9258 9221 9259
subst 10838 10839 9213 10844 10845
subst 10838 9213 9203 9214 10846
refl 10834
law 10848
subst 10837 10833 9203 10847 10849
spec 9268 9221 9269
subst 10832 10834 9204 10850 10851
subst 10832 9204 9190 9205 10852
refl 10828
law 10854
subst 10831 10827 9190 10853 10855
spec 9278 9221 9279
subst 10826 10828 9191 10856 10857
subst 10826 9191 9178 9196 10858
refl 10822
law 10860
subst 10825 10821 9178 10859 10861
+ 10559 1
+ 51 9276
= 10863 10864
spec 5953 9173 5954
spec 10865 9221 10866
subst 10820 10822 10447 10862 10867
+ 9221 10090
+ 10559 10091
= 10870 10863
refl 10869
law 10872
subst 10871 10090 9221 10136 10873
+ 1 10091
= 10444 10875
refl 10816
law 10877
subst 10876 10090 9221 10136 10878
subst 10817 10869 10818 10874 10879
subst 10817 10818 10447 10868 10880
s 10816
refl 10882
law 10883
subst 10815 10816 10447 10881 10884
subst 10446 10797 10765 10814 10885
subst 10446 10765 10448 10796 10886
subst 10446 10448 10396 10764 10887
subst 10443 10090 122 10186 10888
subst 9065 2375 10396 10889 2897
subst 3456 137 10396 10890 9586
mp 10397 10441 10891
intro 10892
mp 10400 10401 10893
mp 10339 10395 10894
mp 2502 10895 2897
mp 10266 10321 10896
intro 10897
= 2377 51
= 51 2377
= 227 2377
imp 10901 89
all 10902
imp 10903 89
spec 5348 2377 5349
+ 226 51
= 10906 2377
spec 10902 51 2897
= 10906 1
subst 8290 2377 8833 9020 9017
= 10906 5941
refl 10906
law 10912
subst 10911 226 7226 7242 10913
subst 10909 8859 8833 8865 10914
subst 10909 8833 2377 10910 10915
mp 10907 10908 10916
intro 10917
mp 10904 10905 10918
subst 8290 2377 51 2897 9017
mp 10900 10919 10920
intro 10921
spec 10354 51 10394
mp 10339 10923 10894
mp 2482 10924 2897
mp 10899 10922 10925
intro 10926
mp 2483 2897 10927
mp 2502 10898 10928
intro 10929
mp 2503 10930 2897
intro 10931
dne 10932
intro 10933
mp 2505 10265 10934
intro 10935
intro 10936
intro 10937
intro 10938
intro 10939
intro 10940
gen 10941
gen 10942
gen 10943
gen 10944
gen 10945
mp 2538 10056 10946
intro 10947
+ 1 10071
+ 10071 10071
= 10949 10950
spec 10087 10071 10088
+ 5 10057
= 10953 1
+ 10071 1
+ 10057 5
= 10956 1
+ 8292 226
+ 2407 226
= 10959 1
+ 10057 10057
= 1 10961
= 10961 1
+ 9239 9239
+ 10097 10097
= 10965 1
+ 2261 9239
+ 51 10967
+ 2374 10097
+ 51 10969
= 10970 279
= 10969 1
+ 17 9240
+ 122 10638
= 10974 123
refl 10973
law 10976
subst 10975 9240 9230 9241 10977
spec 9258 9239 9259
subst 10972 10973 9231 10978 10979
subst 10972 9231 9221 9232 10980
refl 10968
law 10982
subst 10971 10967 9221 10981 10983
spec 10109 9239 10110
subst 10966 10968 10556 10984 10985
+ 9239 10071
+ 10097 10057
= 10988 10107
refl 10987
law 10990
subst 10989 10071 9239 10125 10991
+ 1 10057
= 10961 10993
refl 10950
law 10995
subst 10994 10071 9239 10125 10996
subst 10963 10987 10964 10992 10997
subst 10963 10964 10556 10986 10998
subst 10962 10950 10556 10999 10996
+ 9173 7226
+ 9183 7226
= 11002 1
+ 9172 7226
+ 17 11004
+ 9182 7226
+ 122 11006
= 11007 123
= 11006 1
+ 2261 7226
+ 17 11010
+ 2374 7226
+ 122 11012
= 11013 123
= 11012 1
+ 17 10691
+ 122 10693
= 11017 123
refl 11016
law 11019
subst 11018 10691 10657 10704 11020
spec 9258 7226 9259
subst 11015 11016 10665 11021 11022
subst 11015 10665 10624 10679 11023
refl 11011
law 11025
subst 11014 11010 10624 11024 11026
spec 9268 7226 9269
subst 11009 11011 10631 11027 11028
subst 11009 10631 10590 10645 11029
refl 11005
law 11031
subst 11008 11004 10590 11030 11032
spec 9278 7226 9279
subst 11003 11005 10598 11033 11034
subst 11003 10598 10556 10612 11035
+ 9173 226
+ 9183 226
= 11038 9276
refl 11037
law 11040
subst 11039 226 7226 7242 11041
+ 1 226
= 10959 11043
refl 10958
law 11045
subst 11044 8292 9173 9563 11046
subst 10960 11037 11001 11042 11047
subst 10960 11001 10556 11036 11048
subst 10960 10556 10950 11000 11049
= 2408 10959
subst 238 5 226 2897 5523
subst 11051 226 5 11052 11046
subst 4949 9069 10958 11053 9166
subst 4949 10958 10950 11050 11054
* 226 10057
s 11056
= 138 11057
imp 11058 89
all 11059
imp 11060 89
+ 11056 1
= 11062 137
imp 11063 89
all 11064
imp 11065 89
+ 4491 51
* 226 11067
+ 11068 1
= 11069 633
imp 11070 89
all 11071
imp 11072 89
s 11068
= 6642 11074
imp 11075 89
all 11076
imp 11077 89
= 137 10084
imp 3286 11079
imp 11078 11080
imp 11073 11081
imp 3209 11082
spec 9693 10071 9728
spec 11083 1 11084
mp 2376 11085 2897
= 11062 11056
imp 11087 89
all 11088
imp 11089 89
= 11069 11068
imp 11091 89
all 11092
imp 11093 89
= 11069 5
imp 11095 89
all 11096
imp 11097 89
imp 11098 11098
imp 11094 11099
+ 4525 51
* 226 11101
+ 11102 1
= 11103 17
imp 11104 89
all 11105
imp 11106 89
= 11103 5
imp 11108 89
all 11109
imp 11110 89
imp 118 11111
imp 11107 11112
all 11113
* 226 10071
spec 135 11115 2897
spec 11114 11115 11116
spec 11100 122 11117
= 11115 11115
= 11056 1
imp 11120 11098
spec 120 11115 2897
spec 11121 11115 11122
refl 11115
law 11124
mp 11119 11123 11125
mp 11090 11118 11126
+ 10959 1
= 11128 137
imp 11129 89
all 11130
imp 11131 89
= 11062 10959
imp 11133 89
all 11134
imp 11135 89
+ 8348 226
= 11069 11137
imp 11138 89
all 11139
imp 11140 89
+ 11137 1
= 11142 5
imp 11143 89
all 11144
imp 11145 89
imp 11146 11098
imp 11141 11147
spec 11114 10958 11116
spec 11148 122 11149
+ 11115 0
= 11151 10958
spec 11134 0 2897
+ 11056 0
= 11154 1
= 1 10959
subst 11156 10958 10556 11049 11046
+ 10556 0
add0 10556
law 11159
= 11154 5980
* 7226 9239
* 7226 10097
= 11163 1
* 51 9239
+ 11165 11165
* 51 10097
+ 11167 11167
= 11168 1
+ 9239 11165
+ 10097 11167
= 11171 10107
= 11167 1
+ 280 9807
+ 280 9809
= 11175 1
+ 51 9807
+ 51 9809
= 11178 279
refl 11177
law 11180
subst 11179 9807 2261 9821 11181
= 11175 9825
refl 11174
law 11184
subst 11183 280 51 6085 11185
subst 11176 11177 9239 11182 11186
spec 6090 2261 6096
subst 11173 11174 9239 11187 11188
refl 11170
law 11190
subst 11172 11165 9239 11189 11191
+ 1 11167
= 11168 11193
refl 11166
law 11195
subst 11194 11165 9239 11189 11196
subst 11169 11170 10964 11192 11197
spec 9400 9239 9401
subst 11164 11166 10964 11198 11199
subst 11164 10964 10556 10986 11200
* 7226 10071
* 7226 10057
= 11203 9398
refl 11202
law 11205
subst 11204 10071 9239 10125 11206
* 1 10057
= 11056 11208
subst 11209 226 7226 7242 11125
subst 11120 11202 11162 11207 11210
subst 11120 11162 10556 11201 11211
refl 11151
law 11213
subst 11161 11115 10556 11212 11214
subst 11155 11158 10556 11160 11215
subst 11155 10556 10958 11157 11216
mp 11152 11153 11217
intro 11218
mp 11136 11150 11219
= 10958 122
imp 10960 11146
spec 120 10958 2897
spec 11222 122 11223
subst 4705 122 10958 11054 4917
mp 11221 11224 11225
mp 11132 11220 11226
mp 11066 11127 11227
mp 11066 11086 11228
= 11128 11057
imp 11230 89
all 11231
imp 11232 89
= 138 10959
imp 11234 89
all 11235
imp 11236 89
= 6642 11137
imp 11238 89
all 11239
imp 11240 89
imp 11146 9876
imp 11241 11242
s 11115
spec 9890 10958 9891
spec 11243 11244 11245
= 122 10958
spec 9895 10958 9896
mp 11247 11248 11054
mp 11237 11246 11249
+ 11057 1
= 11251 11057
imp 11252 89
all 11253
imp 11254 89
= 11142 11074
imp 11256 89
all 11257
imp 11258 89
+ 11074 1
= 11260 5
imp 11261 89
all 11262
imp 11263 89
imp 11264 11146
imp 11259 11265
+ 9916 226
+ 11267 1
= 11268 17
imp 11269 89
all 11270
imp 11271 89
= 11268 5
imp 11273 89
all 11274
imp 11275 89
imp 118 11276
imp 11272 11277
all 11278
spec 135 10958 2897
spec 11279 11244 11280
spec 11266 11244 11281
+ 10958 51
= 11283 11244
spec 11231 51 2897
+ 10959 51
= 11286 1
= 1 11057
= 11057 1
+ 10556 51
+ 10560 51
= 11291 1
+ 9221 51
+ 51 11293
+ 10559 51
+ 51 11295
= 11296 279
= 11295 1
+ 51 9224
+ 51 9226
= 11300 279
refl 11299
law 11302
subst 11301 9224 9221 9282 11303
spec 10865 51 10866
subst 11298 11299 10556 11304 11305
refl 11294
law 11307
subst 11297 11293 10556 11306 11308
+ 10560 1
+ 51 10863
= 11310 11311
spec 5953 9221 5954
spec 11312 51 11313
subst 11292 11294 10557 11309 11314
s 10556
= 1 11291
s 11158
+ 10560 0
s 11319
= 11320 203
refl 11318
law 11322
subst 11321 11158 10556 11160 11323
addS 10556 0
law 11325
subst 11292 11318 11316 11324 11326
refl 11290
law 11328
subst 11317 11290 11316 11327 11329
= 11057 203
refl 11244
law 11332
subst 11331 11115 10556 11212 11333
subst 11289 11316 11290 11330 11334
subst 11289 11290 10557 11315 11335
subst 11288 11244 10557 11336 11333
= 11286 5941
refl 11283
law 11339
subst 11338 10958 10556 11049 11340
subst 11287 11290 10557 11315 11341
subst 11287 10557 11244 11337 11342
mp 11284 11285 11343
intro 11344
mp 11233 11282 11345
= 11244 11244
imp 11289 11264
spec 120 11244 2897
spec 11348 11244 11349
mp 11347 11350 11333
mp 11255 11346 11351
mp 11233 11250 11352
mp 11061 11229 11353
mp 2453 11354 2897
subst 4705 122 10955 11355 4917
subst 10957 122 10950 11055 11356
+ 51 9982
= 1 10956
+ 9239 1
+ 10097 5
= 11361 1
+ 51 9984
+ 51 9985
= 11364 279
refl 11363
law 11366
subst 11365 9984 9982 10002 11367
spec 10109 1 10110
subst 11362 11363 11358 11368 11369
= 10956 13
refl 10955
law 11372
subst 11371 10071 9239 10125 11373
subst 10957 11360 11358 11370 11374
subst 11359 10955 11358 11375 11373
+ 1 9239
+ 5 279
= 11378 5951
spec 34 1 2897
spec 33 51 11380
spec 11379 2261 11381
= 10953 8
refl 10949
law 11384
subst 11383 10071 9239 10125 11385
subst 10954 11377 11358 11382 11386
subst 10954 11358 10955 11376 11387
subst 10954 10955 10950 11357 11388
mp 10951 10952 11389
subst 734 1 10071 11390 2897
mp 10061 10081 11391
intro 11392
mp 734 11393 2897
intro 11394
dne 11395
intro 11396
mp 2504 2897 11397
= 2455 2457
+ 2456 1
= 11400 2457
imp 11401 89
all 11402
imp 11403 89
= 11400 5
imp 11405 89
all 11406
imp 11407 89
imp 8964 89
imp 11408 11409
spec 199 2455 2897
spec 11410 2457 11411
+ 2456 51
= 11413 2457
spec 11402 51 2897
= 11413 1
= 11413 5941
refl 11413
law 11418
subst 11417 2456 8836 9035 11419
subst 11416 8843 8837 8901 11420
subst 11416 8837 2457 10285 11421
mp 11414 11415 11422
intro 11423
mp 11404 11412 11424
= 2455 137
imp 2459 11426
= 11400 2458
imp 11428 89
all 11429
imp 11430 89
+ 2470 2455
= 11432 633
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11431 11437
imp 11438 89
imp 2465 11439
imp 11440 89
imp 11427 11441
imp 11442 89
= 2455 633
imp 2459 11444
= 11432 987
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 11431 11450
imp 11451 89
imp 2465 11452
imp 11453 89
imp 11445 11454
imp 11455 89
imp 8784 8964
imp 11456 11457
spec 10374 2455 10393
spec 11458 2457 11459
+ 8756 2455
= 11461 137
imp 11462 89
imp 11431 11463
imp 11464 89
spec 8785 2455 8827
+ 2456 226
= 11467 2458
spec 11429 226 2897
= 11467 1
+ 8836 7226
= 11471 1
+ 8835 7226
+ 51 11473
= 11474 279
= 11473 1
+ 8834 7226
+ 51 11477
= 11478 279
= 11477 1
+ 8833 7226
+ 51 11481
= 11482 279
= 11481 1
+ 7226 7226
+ 51 11485
= 11486 279
spec 8863 7226 8864
refl 11486
law 11489
subst 11487 11485 8834 11488 11490
spec 8871 7226 8872
subst 11484 11486 8835 11491 11492
refl 11482
law 11494
subst 11483 11481 8835 11493 11495
spec 8880 7226 8881
subst 11480 11482 8836 11496 11497
refl 11478
law 11499
subst 11479 11477 8836 11498 11500
spec 8889 7226 8890
subst 11476 11478 8837 11501 11502
refl 11474
law 11504
subst 11475 11473 8837 11503 11505
spec 8898 7226 8899
subst 11472 11474 8838 11506 11507
+ 8836 226
= 11509 8896
refl 11509
law 11511
subst 11510 226 7226 7242 11512
= 11467 11043
refl 11467
law 11515
subst 11514 2456 8836 9035 11516
subst 11470 11509 11471 11513 11517
subst 11470 11471 8838 11508 11518
subst 11470 8838 2458 9046 11519
mp 11468 11469 11520
intro 11521
mp 11431 2897 11522
+ 8766 2455
= 1158 11524
+ 10959 10959
s 11526
= 11527 1
+ 51 10448
+ 51 11529
= 1 11524
= 11524 1
+ 9177 8835
+ 9187 8835
= 11534 1
+ 51 10455
+ 51 11536
+ 17 11537
+ 51 10459
+ 51 11539
+ 122 11540
= 11541 1
+ 17 11536
+ 51 11543
+ 122 11539
+ 51 11545
= 11546 279
= 11545 1
+ 51 10456
+ 51 10460
= 11550 279
refl 11549
law 11552
subst 11551 10456 10448 10481 11553
spec 9194 10455 9195
subst 11548 11549 11529 11554 11555
refl 11544
law 11557
subst 11547 11543 11529 11556 11558
spec 9194 11536 9195
subst 11542 11544 11530 11559 11560
+ 9176 8835
+ 17 11562
+ 9186 8835
+ 122 11564
= 11565 123
= 11564 1
+ 51 10489
+ 51 11568
+ 17 11569
+ 51 10493
+ 51 11571
+ 122 11572
= 11573 1
+ 17 11568
+ 51 11575
+ 122 11571
+ 51 11577
= 11578 279
= 11577 1
+ 51 10490
+ 51 10494
= 11582 279
refl 11581
law 11584
subst 11583 10490 10455 10515 11585
spec 9194 10489 9195
subst 11580 11581 11536 11586 11587
refl 11576
law 11589
subst 11579 11575 11536 11588 11590
spec 9194 11568 9195
subst 11574 11576 11537 11591 11592
+ 9175 8835
+ 17 11594
+ 9185 8835
+ 122 11596
= 11597 123
= 11596 1
+ 51 10523
+ 51 11600
+ 17 11601
+ 51 10527
+ 51 11603
+ 122 11604
= 11605 1
+ 17 11600
+ 51 11607
+ 122 11603
+ 51 11609
= 11610 279
= 11609 1
+ 51 10524
+ 51 10528
= 11614 279
refl 11613
law 11616
subst 11615 10524 10489 10549 11617
spec 9194 10523 9195
subst 11612 11613 11568 11618 11619
refl 11608
law 11621
subst 11611 11607 11568 11620 11622
spec 9194 11600 9195
subst 11606 11608 11569 11623 11624
+ 9174 8835
+ 17 11626
+ 9184 8835
+ 122 11628
= 11629 123
= 11628 1
+ 51 10557
+ 51 11632
+ 17 11633
+ 51 10561
+ 51 11635
+ 122 11636
= 11637 1
+ 17 11632
+ 51 11639
+ 122 11635
+ 51 11641
= 11642 279
= 11641 1
+ 51 10558
+ 51 10562
= 11646 279
refl 11645
law 11648
subst 11647 10558 10523 10583 11649
spec 9194 10557 9195
subst 11644 11645 11600 11650 11651
refl 11640
law 11653
subst 11643 11639 11600 11652 11654
spec 9194 11632 9195
subst 11638 11640 11601 11655 11656
+ 9173 8835
+ 17 11658
+ 9183 8835
+ 122 11660
= 11661 123
= 11660 1
+ 51 10591
+ 51 11664
+ 17 11665
+ 51 10595
+ 51 11667
+ 122 11668
= 11669 1
+ 17 11664
+ 51 11671
+ 122 11667
+ 51 11673
= 11674 279
= 11673 1
+ 51 10592
+ 51 10596
= 11678 279
refl 11677
law 11680
subst 11679 10592 10557 10617 11681
spec 9194 10591 9195
subst 11676 11677 11632 11682 11683
refl 11672
law 11685
subst 11675 11671 11632 11684 11686
spec 9194 11664 9195
subst 11670 11672 11633 11687 11688
+ 9172 8835
+ 17 11690
+ 9182 8835
+ 122 11692
= 11693 123
= 11692 1
+ 51 10625
+ 51 11696
+ 17 11697
+ 51 10628
+ 51 11699
+ 122 11700
= 11701 1
+ 17 11696
+ 51 11703
+ 122 11699
+ 51 11705
= 11706 279
= 11705 1
+ 51 10626
+ 51 10629
= 11710 279
refl 11709
law 11712
subst 11711 10626 10591 10650 11713
spec 9194 10625 9195
subst 11708 11709 11664 11714 11715
refl 11704
law 11717
subst 11707 11703 11664 11716 11718
spec 9194 11696 9195
subst 11702 11704 11665 11719 11720
+ 2261 8835
+ 17 11722
+ 2374 8835
+ 122 11724
= 11725 123
= 11724 1
+ 51 10658
+ 51 11728
+ 17 11729
+ 51 10662
+ 51 11731
+ 122 11732
= 11733 1
+ 17 11728
+ 51 11735
+ 122 11731
+ 51 11737
= 11738 279
= 11737 1
+ 51 10659
+ 51 10663
= 11742 279
refl 11741
law 11744
subst 11743 10659 10625 10684 11745
spec 9194 10658 9195
subst 11740 11741 11696 11746 11747
refl 11736
law 11749
subst 11739 11735 11696 11748 11750
spec 9194 11728 9195
subst 11734 11736 11697 11751 11752
+ 17 8835
+ 17 11754
+ 122 8835
+ 122 11756
= 11757 123
= 11756 1
+ 17 8834
+ 51 11760
+ 122 8834
+ 51 11762
= 11763 279
= 11762 1
+ 51 10685
+ 51 10687
= 11767 279
refl 11766
law 11769
subst 11768 10685 10658 10709 11770
spec 9194 8833 9195
subst 11765 11766 11728 11771 11772
refl 11761
law 11774
subst 11764 11760 11728 11773 11775
spec 9194 8834 9195
subst 11759 11761 11729 11776 11777
refl 11755
law 11779
subst 11758 11754 11729 11778 11780
spec 9258 8835 9259
subst 11727 11755 11730 11781 11782
subst 11727 11730 11697 11753 11783
refl 11723
law 11785
subst 11726 11722 11697 11784 11786
spec 9268 8835 9269
subst 11695 11723 11698 11787 11788
subst 11695 11698 11665 11721 11789
refl 11691
law 11791
subst 11694 11690 11665 11790 11792
spec 9278 8835 9279
subst 11663 11691 11666 11793 11794
subst 11663 11666 11633 11689 11795
refl 11659
law 11797
subst 11662 11658 11633 11796 11798
spec 9288 8835 9289
subst 11631 11659 11634 11799 11800
subst 11631 11634 11601 11657 11801
refl 11627
law 11803
subst 11630 11626 11601 11802 11804
spec 9298 8835 9299
subst 11599 11627 11602 11805 11806
subst 11599 11602 11569 11625 11807
refl 11595
law 11809
subst 11598 11594 11569 11808 11810
spec 9308 8835 9309
subst 11567 11595 11570 11811 11812
subst 11567 11570 11537 11593 11813
refl 11563
law 11815
subst 11566 11562 11537 11814 11816
spec 9318 8835 9319
subst 11535 11563 11538 11817 11818
subst 11535 11538 11530 11561 11819
+ 9177 2455
+ 9187 2455
= 11822 9316
refl 11821
law 11824
subst 11823 2455 8835 9030 11825
+ 1 2455
= 11524 11827
refl 11461
law 11829
subst 11828 8756 9177 9498 11830
subst 11532 11821 11533 11826 11831
subst 11532 11533 11530 11820 11832
subst 11531 11461 11530 11833 11830
+ 11529 51
+ 51 10767
+ 51 11836
+ 11837 51
= 11838 1
+ 10448 51
+ 51 11840
+ 11836 51
+ 51 11842
= 11843 279
= 11842 1
+ 51 10765
+ 51 10768
= 11847 279
refl 11846
law 11849
subst 11848 10765 10448 10796 11850
+ 11836 1
+ 51 10791
= 11852 11853
spec 5953 10447 5954
spec 11854 51 11855
subst 11845 11846 11529 11851 11856
refl 11841
law 11858
subst 11844 11840 11529 11857 11859
+ 11837 1
+ 51 11852
= 11861 11862
spec 5953 10448 5954
spec 11863 51 11864
subst 11839 11841 11530 11860 11865
s 11529
= 1 11838
+ 11529 0
s 11869
+ 11837 0
s 11871
= 11872 203
add0 11529
law 11874
refl 11870
law 11876
subst 11873 11869 11529 11875 11877
addS 11529 0
law 11879
subst 11839 11870 11867 11878 11880
refl 11835
law 11882
subst 11868 11835 11867 11881 11883
= 11527 203
+ 10958 10958
= 11526 1
+ 10556 10556
+ 10560 10560
= 11889 1
+ 9221 10556
+ 51 11891
+ 10559 10560
+ 51 11893
= 11894 279
= 11893 1
+ 9173 10556
+ 51 11897
+ 9183 10560
+ 51 11899
= 11900 279
= 11899 1
+ 9172 10556
+ 17 11903
+ 9182 10560
+ 122 11905
= 11906 123
= 11905 1
+ 2261 10556
+ 17 11909
+ 2374 10560
+ 122 11911
= 11912 123
= 11911 1
+ 17 10564
+ 122 10566
= 11916 123
refl 11915
law 11918
subst 11917 10564 10522 10578 11919
spec 9258 10556 9259
subst 11914 11915 10530 11920 11921
subst 11914 10530 10488 10544 11922
refl 11910
law 11924
subst 11913 11909 10488 11923 11925
spec 9268 10556 9269
subst 11908 11910 10496 11926 11927
subst 11908 10496 10454 10510 11928
refl 11904
law 11930
subst 11907 11903 10454 11929 11931
spec 9278 10556 9279
subst 11902 11904 10462 11932 11933
subst 11902 10462 10447 10476 11934
refl 11898
law 11936
subst 11901 11897 10447 11935 11937
spec 10865 10556 10866
subst 11896 11898 10448 11938 11939
refl 11892
law 11941
subst 11895 11891 10448 11940 11942
spec 11312 10556 11313
subst 11890 11892 11529 11943 11944
+ 10556 10958
+ 10560 10959
= 11947 11310
refl 11946
law 11949
subst 11948 10958 10556 11049 11950
+ 1 10959
= 11526 11952
refl 11886
law 11954
subst 11953 10958 10556 11049 11955
subst 11887 11946 11888 11951 11956
subst 11887 11888 11529 11945 11957
s 11886
refl 11959
law 11960
subst 11885 11886 11529 11958 11961
subst 11528 11867 11835 11884 11962
subst 11528 11835 11530 11866 11963
subst 11528 11530 11461 11834 11964
subst 11525 10958 122 11225 11965
subst 9065 2375 11461 11966 2897
subst 3456 137 11461 11967 9586
mp 11462 11523 11968
intro 11969
mp 11465 11466 11970
mp 11443 11460 11971
mp 2502 11972 2897
mp 11399 11425 11973
intro 11974
= 2455 51
= 51 2455
= 227 2455
imp 11978 89
all 11979
imp 11980 89
spec 5348 2455 5349
+ 226 2377
= 11983 2455
spec 11979 2377 2897
= 11983 1
= 1 2455
subst 11987 2455 8835 9030 9027
+ 7226 2377
= 11989 8862
refl 11989
law 11991
subst 11990 2377 8833 9020 11992
= 11983 10311
refl 11983
law 11995
subst 11994 226 7226 7242 11996
subst 11986 11989 10292 11993 11997
subst 11986 10292 8835 10295 11998
subst 11986 8835 2455 11988 11999
mp 11984 11985 12000
intro 12001
mp 11981 11982 12002
subst 11987 2455 51 2897 9027
mp 11977 12003 12004
intro 12005
spec 11458 51 11459
mp 11443 12007 11971
mp 2482 12008 2897
mp 11976 12006 12009
intro 12010
mp 2483 2897 12011
mp 2502 11975 12012
intro 12013
mp 2503 12014 2897
intro 12015
dne 12016
intro 12017
mp 2505 11398 12018
intro 12019
intro 12020
intro 12021
intro 12022
intro 12023
intro 12024
gen 12025
gen 12026
gen 12027
gen 12028
gen 12029
mp 2528 10948 12030
intro 12031
spec 1109 1 2897
gen 12033
mp 1110 12032 12034
intro 12035
+ 8756 2457
= 12037 137
imp 12038 89
imp 2490 12039
imp 12040 89
spec 8785 2457 8827
+ 2458 0
= 12043 2458
spec 2488 0 2897
= 12043 1
+ 8838 0
add0 8838
law 12048
= 12043 5980
refl 12043
law 12051
subst 12050 2458 8838 9045 12052
subst 12046 12047 8838 12049 12053
subst 12046 8838 2458 9046 12054
mp 12044 12045 12055
intro 12056
mp 2490 2897 12057
+ 8766 2457
= 1158 12059
+ 8292 2377
+ 2407 2377
= 2408 12062
subst 238 5 2377 2897 5523
refl 12061
law 12065
subst 12063 2377 5 12064 12066
subst 4949 9069 12061 12067 9166
subst 4705 122 12061 12068 4917
+ 12062 12062
s 12070
= 12071 1
+ 51 11530
+ 51 12073
= 1 12059
= 12059 1
+ 9177 8837
+ 9187 8837
= 12078 1
+ 51 11537
+ 51 12080
+ 17 12081
+ 51 11540
+ 51 12083
+ 122 12084
= 12085 1
+ 17 12080
+ 51 12087
+ 122 12083
+ 51 12089
= 12090 279
= 12089 1
+ 51 11538
+ 51 11541
= 12094 279
refl 12093
law 12096
subst 12095 11538 11530 11561 12097
spec 9194 11537 9195
subst 12092 12093 12073 12098 12099
refl 12088
law 12101
subst 12091 12087 12073 12100 12102
spec 9194 12080 9195
subst 12086 12088 12074 12103 12104
+ 9176 8837
+ 17 12106
+ 9186 8837
+ 122 12108
= 12109 123
= 12108 1
+ 51 11569
+ 51 12112
+ 17 12113
+ 51 11572
+ 51 12115
+ 122 12116
= 12117 1
+ 17 12112
+ 51 12119
+ 122 12115
+ 51 12121
= 12122 279
= 12121 1
+ 51 11570
+ 51 11573
= 12126 279
refl 12125
law 12128
subst 12127 11570 11537 11593 12129
spec 9194 11569 9195
subst 12124 12125 12080 12130 12131
refl 12120
law 12133
subst 12123 12119 12080 12132 12134
spec 9194 12112 9195
subst 12118 12120 12081 12135 12136
+ 9175 8837
+ 17 12138
+ 9185 8837
+ 122 12140
= 12141 123
= 12140 1
+ 51 11601
+ 51 12144
+ 17 12145
+ 51 11604
+ 51 12147
+ 122 12148
= 12149 1
+ 17 12144
+ 51 12151
+ 122 12147
+ 51 12153
= 12154 279
= 12153 1
+ 51 11602
+ 51 11605
= 12158 279
refl 12157
law 12160
subst 12159 11602 11569 11625 12161
spec 9194 11601 9195
subst 12156 12157 12112 12162 12163
refl 12152
law 12165
subst 12155 12151 12112 12164 12166
spec 9194 12144 9195
subst 12150 12152 12113 12167 12168
+ 9174 8837
+ 17 12170
+ 9184 8837
+ 122 12172
= 12173 123
= 12172 1
+ 51 11633
+ 51 12176
+ 17 12177
+ 51 11636
+ 51 12179
+ 122 12180
= 12181 1
+ 17 12176
+ 51 12183
+ 122 12179
+ 51 12185
= 12186 279
= 12185 1
+ 51 11634
+ 51 11637
= 12190 279
refl 12189
law 12192
subst 12191 11634 11601 11657 12193
spec 9194 11633 9195
subst 12188 12189 12144 12194 12195
refl 12184
law 12197
subst 12187 12183 12144 12196 12198
spec 9194 12176 9195
subst 12182 12184 12145 12199 12200
+ 9173 8837
+ 17 12202
+ 9183 8837
+ 122 12204
= 12205 123
= 12204 1
+ 51 11665
+ 51 12208
+ 17 12209
+ 51 11668
+ 51 12211
+ 122 12212
= 12213 1
+ 17 12208
+ 51 12215
+ 122 12211
+ 51 12217
= 12218 279
= 12217 1
+ 51 11666
+ 51 11669
= 12222 279
refl 12221
law 12224
subst 12223 11666 11633 11689 12225
spec 9194 11665 9195
subst 12220 12221 12176 12226 12227
refl 12216
law 12229
subst 12219 12215 12176 12228 12230
spec 9194 12208 9195
subst 12214 12216 12177 12231 12232
+ 9172 8837
+ 17 12234
+ 9182 8837
+ 122 12236
= 12237 123
= 12236 1
+ 51 11697
+ 51 12240
+ 17 12241
+ 51 11700
+ 51 12243
+ 122 12244
= 12245 1
+ 17 12240
+ 51 12247
+ 122 12243
+ 51 12249
= 12250 279
= 12249 1
+ 51 11698
+ 51 11701
= 12254 279
refl 12253
law 12256
subst 12255 11698 11665 11721 12257
spec 9194 11697 9195
subst 12252 12253 12208 12258 12259
refl 12248
law 12261
subst 12251 12247 12208 12260 12262
spec 9194 12240 9195
subst 12246 12248 12209 12263 12264
+ 2261 8837
+ 17 12266
+ 2374 8837
+ 122 12268
= 12269 123
= 12268 1
+ 51 11729
+ 51 12272
+ 17 12273
+ 51 11732
+ 51 12275
+ 122 12276
= 12277 1
+ 17 12272
+ 51 12279
+ 122 12275
+ 51 12281
= 12282 279
= 12281 1
+ 51 11730
+ 51 11733
= 12286 279
refl 12285
law 12288
subst 12287 11730 11697 11753 12289
spec 9194 11729 9195
subst 12284 12285 12240 12290 12291
refl 12280
law 12293
subst 12283 12279 12240 12292 12294
spec 9194 12272 9195
subst 12278 12280 12241 12295 12296
+ 17 8837
+ 17 12298
+ 122 8837
+ 122 12300
= 12301 123
= 12300 1
+ 17 8836
+ 51 12304
+ 122 8836
+ 51 12306
= 12307 279
= 12306 1
+ 51 11754
+ 51 11756
= 12311 279
refl 12310
law 12313
subst 12312 11754 11729 11778 12314
spec 9194 8835 9195
subst 12309 12310 12272 12315 12316
refl 12305
law 12318
subst 12308 12304 12272 12317 12319
spec 9194 8836 9195
subst 12303 12305 12273 12320 12321
refl 12299
law 12323
subst 12302 12298 12273 12322 12324
spec 9258 8837 9259
subst 12271 12299 12274 12325 12326
subst 12271 12274 12241 12297 12327
refl 12267
law 12329
subst 12270 12266 12241 12328 12330
spec 9268 8837 9269
subst 12239 12267 12242 12331 12332
subst 12239 12242 12209 12265 12333
refl 12235
law 12335
subst 12238 12234 12209 12334 12336
spec 9278 8837 9279
subst 12207 12235 12210 12337 12338
subst 12207 12210 12177 12233 12339
refl 12203
law 12341
subst 12206 12202 12177 12340 12342
spec 9288 8837 9289
subst 12175 12203 12178 12343 12344
subst 12175 12178 12145 12201 12345
refl 12171
law 12347
subst 12174 12170 12145 12346 12348
spec 9298 8837 9299
subst 12143 12171 12146 12349 12350
subst 12143 12146 12113 12169 12351
refl 12139
law 12353
subst 12142 12138 12113 12352 12354
spec 9308 8837 9309
subst 12111 12139 12114 12355 12356
subst 12111 12114 12081 12137 12357
refl 12107
law 12359
subst 12110 12106 12081 12358 12360
spec 9318 8837 9319
subst 12079 12107 12082 12361 12362
subst 12079 12082 12074 12105 12363
+ 9177 2457
+ 9187 2457
= 12366 9316
refl 12365
law 12368
subst 12367 2457 8837 9040 12369
+ 1 2457
= 12059 12371
refl 12037
law 12373
subst 12372 8756 9177 9498 12374
subst 12076 12365 12077 12370 12375
subst 12076 12077 12074 12364 12376
subst 12075 12037 12074 12377 12374
+ 12073 51
+ 51 11837
+ 51 12380
+ 12381 51
= 12382 1
+ 11530 51
+ 51 12384
+ 12380 51
+ 51 12386
= 12387 279
= 12386 1
+ 51 11835
+ 51 11838
= 12391 279
refl 12390
law 12393
subst 12392 11835 11530 11866 12394
+ 12380 1
+ 51 11861
= 12396 12397
spec 5953 11529 5954
spec 12398 51 12399
subst 12389 12390 12073 12395 12400
refl 12385
law 12402
subst 12388 12384 12073 12401 12403
+ 12381 1
+ 51 12396
= 12405 12406
spec 5953 11530 5954
spec 12407 51 12408
subst 12383 12385 12074 12404 12409
s 12073
= 1 12382
+ 12073 0
s 12413
+ 12381 0
s 12415
= 12416 203
add0 12073
law 12418
refl 12414
law 12420
subst 12417 12413 12073 12419 12421
addS 12073 0
law 12423
subst 12383 12414 12411 12422 12424
refl 12379
law 12426
subst 12412 12379 12411 12425 12427
= 12071 203
+ 12061 12061
= 12070 1
+ 10557 10557
+ 10561 10561
= 12433 1
+ 10556 10557
+ 51 12435
+ 10560 10561
+ 51 12437
= 12438 279
= 12437 1
+ 9221 10557
+ 51 12441
+ 10559 10561
+ 51 12443
= 12444 279
= 12443 1
+ 9173 10557
+ 51 12447
+ 9183 10561
+ 51 12449
= 12450 279
= 12449 1
+ 9172 10557
+ 17 12453
+ 9182 10561
+ 122 12455
= 12456 123
= 12455 1
+ 2261 10557
+ 17 12459
+ 2374 10561
+ 122 12461
= 12462 123
= 12461 1
+ 17 10558
+ 122 10562
= 12466 123
refl 12465
law 12468
subst 12467 10558 10523 10583 12469
spec 9258 10557 9259
subst 12464 12465 10524 12470 12471
subst 12464 10524 10489 10549 12472
refl 12460
law 12474
subst 12463 12459 10489 12473 12475
spec 9268 10557 9269
subst 12458 12460 10490 12476 12477
subst 12458 10490 10455 10515 12478
refl 12454
law 12480
subst 12457 12453 10455 12479 12481
spec 9278 10557 9279
subst 12452 12454 10456 12482 12483
subst 12452 10456 10448 10481 12484
refl 12448
law 12486
subst 12451 12447 10448 12485 12487
spec 10865 10557 10866
subst 12446 12448 11529 12488 12489
refl 12442
law 12491
subst 12445 12441 11529 12490 12492
spec 11312 10557 11313
subst 12440 12442 11530 12493 12494
refl 12436
law 12496
subst 12439 12435 11530 12495 12497
+ 10561 1
+ 51 11310
= 12499 12500
spec 5953 10556 5954
spec 12501 10557 12502
subst 12434 12436 12073 12498 12503
+ 10557 12061
+ 10561 12062
= 12506 12499
= 12062 1
+ 9173 2377
+ 9183 2377
= 12510 9276
refl 12509
law 12512
subst 12511 2377 8833 9020 12513
= 12062 10311
subst 12515 8292 9173 9563 12066
subst 12508 12509 10584 12514 12516
subst 12508 10584 10557 10727 12517
refl 12505
law 12519
subst 12507 12061 10557 12518 12520
+ 1 12062
= 12070 12522
refl 12430
law 12524
subst 12523 12061 10557 12518 12525
subst 12431 12505 12432 12521 12526
subst 12431 12432 12073 12504 12527
s 12430
refl 12529
law 12530
subst 12429 12430 12073 12528 12531
subst 12072 12411 12379 12428 12532
subst 12072 12379 12074 12410 12533
subst 12072 12074 12037 12378 12534
subst 12060 12061 122 12069 12535
subst 9065 2375 12037 12536 2897
subst 3456 137 12037 12537 9586
mp 12038 12058 12538
intro 12539
mp 12041 12042 12540
intro 12541
intro 12542
mp 2504 2897 12543
+ 2264 226
+ 12545 10071
= 10949 12546
+ 9601 226
+ 12548 1
= 8 12549
= 5 12548
imp 12550 12551
spec 39 12545 9607
spec 12552 10071 12553
+ 12548 10057
= 1 12555
= 12555 1
+ 10624 9239
+ 10627 10097
= 12559 1
+ 51 10964
+ 51 10965
= 12562 279
refl 12561
law 12564
subst 12563 10964 10556 10986 12565
+ 10627 1
+ 51 10107
= 12567 12568
spec 5953 9239 5954
spec 12569 9239 12570
subst 12560 12561 10557 12566 12571
+ 10624 10071
+ 10627 10057
= 12574 12567
refl 12573
law 12576
subst 12575 10071 9239 10125 12577
= 12555 10993
= 12548 1
+ 2261 226
+ 2374 226
= 12582 9256
refl 12581
law 12584
subst 12583 226 7226 7242 12585
= 12548 11043
refl 12545
law 12588
subst 12587 2264 2261 9633 12589
subst 12580 12581 11010 12586 12590
subst 12580 11010 10624 11024 12591
refl 12546
law 12593
subst 12579 12545 10624 12592 12594
subst 12557 12573 12558 12578 12595
subst 12557 12558 10557 12572 12596
subst 12556 12546 10557 12597 12594
subst 12508 10557 12546 12598 12518
subst 4949 12061 12546 12599 12068
+ 12062 1
= 12601 137
imp 12602 89
all 12603
imp 12604 89
= 11062 12062
imp 12606 89
all 12607
imp 12608 89
+ 8348 2377
= 11069 12610
imp 12611 89
all 12612
imp 12613 89
+ 12610 1
= 12615 5
imp 12616 89
all 12617
imp 12618 89
imp 12619 11098
imp 12614 12620
spec 11114 12061 11116
spec 12621 122 12622
+ 11115 51
= 12624 12061
spec 12607 51 2897
+ 11056 51
= 12627 1
= 1 12062
subst 12629 12061 10557 12518 12066
= 12627 5941
refl 12624
law 12632
subst 12631 11115 10556 11212 12633
subst 12628 11290 10557 11315 12634
subst 12628 10557 12061 12630 12635
mp 12625 12626 12636
intro 12637
mp 12609 12623 12638
= 12061 122
imp 12508 12619
spec 120 12061 2897
spec 12641 122 12642
mp 12640 12643 12069
mp 12605 12639 12644
mp 11066 11127 12645
mp 11066 11086 12646
= 12601 11057
imp 12648 89
all 12649
imp 12650 89
= 138 12062
imp 12652 89
all 12653
imp 12654 89
= 6642 12610
imp 12656 89
all 12657
imp 12658 89
imp 12619 9876
imp 12659 12660
spec 9890 12061 9891
spec 12661 11244 12662
= 122 12061
spec 9895 12061 9896
mp 12664 12665 12068
mp 12655 12663 12666
= 12615 11074
imp 12668 89
all 12669
imp 12670 89
imp 11264 12619
imp 12671 12672
+ 9916 2377
+ 12674 1
= 12675 17
imp 12676 89
all 12677
imp 12678 89
= 12675 5
imp 12680 89
all 12681
imp 12682 89
imp 118 12683
imp 12679 12684
all 12685
spec 135 12061 2897
spec 12686 11244 12687
spec 12673 11244 12688
+ 12061 0
= 12690 11244
spec 12649 0 2897
+ 12062 0
= 12693 1
+ 10557 0
add0 10557
law 12696
= 12693 5980
refl 12690
law 12699
subst 12698 12061 10557 12518 12700
subst 12694 12695 10557 12697 12701
subst 12694 10557 11244 11337 12702
mp 12691 12692 12703
intro 12704
mp 12651 12689 12705
mp 11255 12706 11351
mp 12651 12667 12707
mp 11061 12647 12708
mp 2453 12709 2897
subst 4705 122 10955 12710 4917
subst 10957 122 12546 12600 12711
subst 10954 10955 12546 12712 11388
mp 12547 12554 12713
subst 253 1 12545 12714 5353
+ 5699 5699
= 12545 12716
= 12548 730
imp 12718 89
spec 12719 5699 2897
+ 5683 5683
= 1 12721
= 12721 1
+ 4722 4722
+ 10660 10660
= 12725 1
+ 10660 1
= 12727 9193
spec 5953 17 5954
spec 12728 4722 12729
subst 12726 10671 10624 10677 12730
+ 4722 5699
+ 10660 5683
= 12733 12727
refl 12732
law 12735
subst 12734 5699 4722 5705 12736
+ 1 5683
= 12721 12738
refl 12716
law 12740
subst 12739 5699 4722 5705 12741
subst 12723 12732 12724 12737 12742
subst 12723 12724 10624 12731 12743
subst 12722 12716 10624 12744 12741
subst 12580 10624 12716 12745 12592
mp 12717 12720 12746
intro 12747
subst 734 12545 1 12715 12748
intro 12749
mp 2505 12544 12750
intro 12751
intro 12752
intro 12753
intro 12754
intro 12755
intro 12756
gen 12757
gen 12758
gen 12759
gen 12760
gen 12761
mp 2518 12036 12762
intro 12763
imp 127 201
imp 1379 2365
imp 12766 89
imp 12765 12767
= 123 122
imp 12769 89
all 12770
imp 12771 89
= 138 137
imp 12773 89
all 12774
imp 12775 89
imp 142 201
= 123 137
imp 12778 89
all 12779
imp 12780 89
= 122 25
imp 12781 12782
imp 12783 89
imp 12777 12784
imp 12785 89
imp 2453 12786
imp 12776 12787
= 25 633
imp 12789 89
all 12790
imp 12791 89
imp 1639 3256
all 12793
all 12794
imp 12795 1755
imp 12796 89
imp 12797 89
imp 1179 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
imp 2320 201
= 138 17
imp 12808 89
all 12809
imp 12810 89
= 5 123
imp 12811 12812
imp 12813 89
imp 12807 12814
imp 12815 89
imp 12806 12816
imp 12792 12817
all 12818
= 1146 137
imp 12820 89
all 12821
imp 12822 89
= 138 2312
imp 12824 89
all 12825
imp 12826 89
= 25 987
imp 12828 89
all 12829
imp 12830 89
imp 1639 4020
all 12832
all 12833
imp 12834 1755
imp 12835 89
imp 12836 89
imp 1179 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 2340
imp 12831 12846
all 12847
all 12848
imp 12827 12849
imp 12823 12850
imp 2376 12851
= 633 2308
imp 4139 2087
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 1255
imp 12858 89
imp 12860 1269
imp 12861 89
imp 12859 12862
imp 12863 89
imp 1198 12864
imp 1639 12865
all 12866
all 12867
imp 12868 1755
imp 12869 89
imp 12870 89
imp 1179 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12879 2340
imp 2320 12880
all 12881
all 12882
imp 2316 12883
imp 2311 12884
imp 12853 12885
all 12886
spec 2349 122 2897
spec 12887 17 12888
spec 12852 5 12889
mp 2263 12890 2897
mp 2269 12891 2897
mp 2274 12892 2897
spec 12819 17 12893
spec 12788 1 12894
spec 102 17 2897
mp 12772 12895 12896
mp 2364 12897 2897
mp 12766 2897 2897
intro 12899
intro 12900
mp 12768 12898 12901
intro 12902
dne 12903
= 25 2264
imp 12905 89
all 12906
imp 12907 89
= 123 9601
imp 12909 89
all 12910
imp 12911 89
+ 9601 1
= 12913 5
imp 12914 89
all 12915
imp 12916 89
imp 12917 131
imp 12912 12918
imp 118 1592
imp 12811 12920
all 12921
spec 135 5 2897
spec 12922 1102 12923
spec 12919 17 12924
= 25 17
imp 12926 89
all 12927
imp 12928 89
imp 131 131
imp 12772 12930
spec 12922 5 12923
spec 12931 1102 12932
= 5 5
imp 675 131
spec 120 5 2897
spec 12935 5 12936
mp 12934 12937 5523
mp 12929 12933 12938
= 9984 2264
imp 12940 89
all 12941
imp 12942 89
= 25 2261
imp 12944 89
all 12945
imp 12946 89
= 123 2374
imp 12948 89
all 12949
imp 12950 89
= 9256 5
imp 12952 89
all 12953
imp 12954 89
imp 12955 131
imp 12951 12956
spec 12922 2307 12923
spec 12957 1102 12958
= 2307 2307
spec 12945 5 2897
refl 2307
law 12962
mp 12960 12961 12963
intro 12964
mp 12947 12959 12965
= 2307 1102
= 2261 1
imp 12968 12955
spec 120 2307 2897
spec 12969 1102 12970
= 1 2264
= 2264 1
* 7226 5
= 9373 1
+ 1165 1165
= 9382 1
+ 5 1165
= 9385 25
spec 56 5 2897
refl 12978
law 12981
subst 12979 1165 5 12980 12982
+ 1 5763
= 9382 12984
refl 12976
law 12986
subst 12985 1165 5 12980 12987
subst 12977 12978 2307 12983 12988
spec 9400 5 9401
subst 12975 12976 2307 12989 12990
= 2264 7318
refl 1102
law 12993
subst 12992 226 7226 7242 12994
subst 12973 12974 2307 12991 12995
subst 12972 1102 2307 12996 12994
mp 12967 12971 12997
mp 12943 12966 12998
mp 12908 12939 12999
mp 12908 12925 13000
mp 2269 13001 2897
mp 1379 12904 13002
intro 13003
intro 13004
intro 13005
intro 13006
gen 13007
gen 13008
gen 13009
gen 13010
mp 2373 12764 13011
intro 13012
= 179 137
imp 13014 89
all 13015
imp 13016 89
imp 1793 2099
all 13018
all 13019
imp 13020 1813
imp 13021 89
imp 13022 89
imp 1179 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 895 201
= 123 178
imp 13033 89
all 13034
imp 13035 89
= 6 25
imp 13036 13037
imp 13038 89
imp 13032 13039
imp 13040 89
imp 13031 13041
imp 13017 13042
all 13043
imp 2343 13044
all 13045
= 2 122
imp 13047 89
all 13048
imp 13049 89
imp 1183 1751
all 13051
all 13052
imp 13053 2037
imp 13054 89
imp 13055 89
imp 1179 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
= 2 17
imp 13065 89
all 13066
imp 13067 89
imp 13068 201
= 25 0
imp 13070 89
all 13071
imp 13072 89
= 0 8
imp 13073 13074
imp 13075 89
imp 13069 13076
imp 13077 89
imp 13064 13078
imp 13050 13079
all 13080
ind 2343
imp 1183 2099
all 13083
all 13084
imp 13085 2037
imp 13086 89
imp 13087 89
imp 1179 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 201
imp 3237 2009
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 1255
imp 13102 89
imp 13104 1269
imp 13105 89
imp 13103 13106
imp 13107 89
imp 1198 13108
imp 1183 13109
all 13110
all 13111
imp 13112 2037
imp 13113 89
imp 13114 89
imp 1179 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 201
all 13124
spec 2051 122 2897
spec 13125 17 13126
spec 13097 1 13127
mp 13064 13128 2897
intro 13129
mp 13069 2897 13130
= 0 13
imp 1311 675
imp 131 13133
spec 224 5 2897
spec 13134 0 13135
mp 13073 13136 2897
spec 107 5 2897
mp 13068 13137 13138
subst 238 5 0 13139 5523
= 0 2
subst 253 1 0 13129 5353
subst 13141 0 1 13142 5427
subst 13132 0 5 13140 13143
intro 13144
mp 13075 13131 13145
intro 13146
intro 13147
intro 13148
gen 13149
mp 13081 13082 13150
imp 2056 3256
all 13152
all 13153
imp 13154 2118
imp 13155 89
imp 13156 89
imp 1179 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 12845 89
all 13168
imp 13169 89
imp 1639 9706
all 13171
all 13172
imp 13173 1755
imp 13174 89
imp 13175 89
imp 1179 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
all 13187
spec 1865 137 2897
spec 13188 122 13189
spec 13170 5 13190
= 463 137
imp 13192 89
all 13193
imp 13194 89
imp 13195 420
= 138 328
imp 13197 89
all 13198
imp 13199 89
= 178 145
imp 13200 13201
imp 13202 89
imp 13196 13203
imp 13204 89
imp 142 89
imp 12781 201
= 17 123
imp 142 13208
imp 13209 89
imp 13207 13210
= 123 633
imp 13212 89
all 13213
imp 13214 89
= 138 987
imp 13216 89
all 13217
imp 13218 89
imp 2423 4020
all 13220
all 13221
imp 13222 2442
imp 13223 89
imp 13224 89
imp 1179 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
= 138 633
imp 13234 89
all 13235
imp 13236 89
imp 13237 201
= 6642 137
imp 13239 89
all 13240
imp 13241 89
= 122 138
imp 13242 13243
imp 13244 89
imp 13238 13245
imp 13246 89
imp 13233 13247
imp 13219 13248
spec 13249 1 2897
= 123 328
imp 13251 89
all 13252
imp 13253 89
= 138 365
imp 13255 89
all 13256
imp 13257 89
imp 1782 1592
imp 13258 13259
= 6642 17
imp 13261 89
all 13262
imp 13263 89
imp 118 9876
imp 13264 13265
all 13266
spec 135 17 2897
spec 13267 178 13268
spec 13260 137 13269
spec 112 17 2897
mp 13254 13270 13271
mp 657 13272 2897
mp 13215 13250 13273
mp 13165 13274 2897
mp 13207 2897 2897
intro 13276
intro 13277
mp 13211 13275 13278
intro 13279
dne 13280
spec 13260 122 13269
mp 13254 13282 13271
imp 9876 89
imp 13284 667
spec 293 122 2897
spec 13285 17 13286
mp 13206 13287 2897
mp 13195 13283 13288
mp 12781 13281 13289
imp 1199 2131
= 1213 2142
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 1211 13296
imp 13297 89
imp 1207 13298
imp 13299 89
imp 13291 13300
imp 13301 89
imp 13302 1232
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13307 204
imp 13308 114
imp 13310 89
imp 13309 13311
imp 2216 3256
all 13313
all 13314
= 366 2222
imp 13316 89
all 13317
imp 13318 89
+ 2227 137
= 17 13320
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 13319 13325
imp 13326 89
imp 13327 89
imp 13315 13328
imp 13329 89
imp 13330 89
imp 1179 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13222 3884
imp 13340 89
imp 13341 89
imp 1179 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
= 179 1733
imp 13351 89
all 13352
imp 13353 89
imp 13354 4020
all 13355
all 13356
* 7892 5
s 13358
= 463 13359
imp 13360 89
all 13361
imp 13362 89
* 1 13359
+ 13364 122
= 17 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13363 13370
imp 13371 89
imp 13372 89
imp 13357 13373
imp 13374 89
imp 13375 89
imp 1179 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
= 1 2142
imp 1980 13385
* 226 634
= 1991 13387
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 1989 13392
imp 13393 89
imp 1985 13394
imp 13395 89
imp 13386 13396
imp 13397 89
imp 13398 2009
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 2248
imp 13403 89
imp 13405 253
imp 13406 89
imp 13404 13407
imp 13408 89
imp 13384 13409
imp 13350 13410
imp 3213 4158
all 13412
all 13413
= 366 3261
imp 13415 89
all 13416
imp 13417 89
+ 3266 137
= 17 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13418 13424
imp 13425 89
imp 13426 89
imp 13414 13427
imp 13428 89
imp 13429 89
imp 1179 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 7795 4158
all 13439
all 13440
* 7922 5
s 13442
= 463 13443
imp 13444 89
all 13445
imp 13446 89
* 1 13443
+ 13448 122
= 17 13449
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 13447 13454
imp 13455 89
imp 13456 89
imp 13441 13457
imp 13458 89
imp 13459 89
imp 1179 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
= 1 13387
imp 1710 13469
* 226 1226
= 1721 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 1719 13476
imp 13477 89
imp 1715 13478
imp 13479 89
imp 13470 13480
imp 13481 89
imp 13482 1739
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 2248
imp 13487 89
imp 13489 253
imp 13490 89
imp 13488 13491
imp 13492 89
imp 13468 13493
imp 13438 13494
all 13495
s 4118
+ 13497 1
= 13498 5
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 4256 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 1255
imp 13508 89
imp 13510 1269
imp 13511 89
imp 13509 13512
imp 13513 89
imp 1198 13514
imp 2056 13515
all 13516
all 13517
imp 13518 2194
imp 13519 89
imp 13520 89
imp 1179 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 2216 13515
all 13530
all 13531
imp 13532 2236
imp 13533 89
imp 13534 89
imp 1179 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 2057 2131
= 2069 2142
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 2067 13549
imp 13550 89
imp 2063 13551
imp 13552 89
imp 13544 13553
imp 13554 89
imp 13555 2087
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 2248
imp 13560 89
imp 13562 253
imp 13563 89
imp 13561 13564
imp 13565 89
imp 13543 13566
imp 13529 13567
all 13568
all 13569
imp 4350 1201
= 4364 1214
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
imp 4362 13576
imp 13577 89
imp 4358 13578
imp 13579 89
imp 13571 13580
imp 13581 89
imp 13582 2087
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 13587 1255
imp 13587 89
imp 13589 1269
imp 13590 89
imp 13588 13591
imp 13592 89
imp 1198 13593
imp 2056 13594
all 13595
all 13596
imp 13597 2194
imp 13598 89
imp 13599 89
imp 1179 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 2216 13594
all 13609
all 13610
imp 13611 2236
imp 13612 89
imp 13613 89
imp 1179 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 3214 2131
= 3226 2142
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 3224 13628
imp 13629 89
imp 3220 13630
imp 13631 89
imp 13623 13632
imp 13633 89
imp 13634 2159
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 2248
imp 13639 89
imp 13641 253
imp 13642 89
imp 13640 13643
imp 13644 89
imp 13622 13645
imp 13608 13646
all 13647
all 13648
all 13649
spec 2259 633 2897
spec 13650 137 13651
spec 13570 17 13652
spec 13496 1 13653
spec 13411 5 13654
mp 13165 13655 2897
mp 13339 13656 2897
mp 13310 2897 2897
intro 13658
intro 13659
mp 13312 13657 13660
intro 13661
dne 13662
imp 13307 142
imp 142 13307
imp 13665 89
imp 13664 13666
s 4491
= 6642 13668
imp 13669 89
all 13670
imp 13671 89
all 4494
imp 13673 89
all 4528
imp 13675 89
s 4525
= 9683 13677
imp 13678 89
all 13679
imp 13680 89
imp 1980 2276
= 1991 1200
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 1989 13687
imp 13688 89
imp 1985 13689
imp 13690 89
imp 13682 13691
imp 13692 89
imp 13693 2009
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 9876
imp 9876 13698
imp 13700 89
imp 13699 13701
imp 13702 89
imp 2140 13703
imp 13681 13704
imp 13676 13705
imp 3542 13706
all 4578
imp 13708 89
= 7816 2270
imp 13710 89
all 13711
imp 13712 89
imp 1710 2276
= 1721 1200
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 1719 13719
imp 13720 89
imp 1715 13721
imp 13722 89
imp 13714 13723
imp 13724 89
imp 13725 1739
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 118
imp 118 13730
imp 13732 89
imp 13731 13733
imp 13734 89
imp 1211 13735
imp 13713 13736
imp 13709 13737
imp 3644 13738
all 13739
= 1646 2262
imp 2057 2276
= 2069 1200
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 2067 13747
imp 13748 89
imp 2063 13749
imp 13750 89
imp 13742 13751
imp 13752 89
imp 13753 1783
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 13758 118
imp 118 13758
imp 13760 89
imp 13759 13761
imp 13762 89
imp 542 13763
imp 2274 13764
imp 2269 13765
imp 13741 13766
all 13767
all 13768
spec 2305 633 2897
spec 13769 137 13770
spec 13740 122 13771
spec 13707 17 13772
mp 3209 13773 2897
mp 13674 13774 2897
mp 13672 13775 2897
mp 657 13776 2897
mp 13664 2897 2897
intro 13778
intro 13779
mp 13667 13777 13780
intro 13781
dne 13782
mp 13307 13783 2897
mp 142 2897 13784
intro 13785
mp 13308 13663 13786
subst 675 1 0 13290 13787
intro 13788
mp 13196 2897 13789
= 6563 138
subst 238 5 1 13787 5523
refl 123
law 13793
subst 13791 1 5 13792 13794
= 137 138
subst 253 1 0 13290 5353
+ 137 0
= 1 13798
add0 122
law 13800
refl 5712
law 13802
subst 13799 5712 122 13801 13803
subst 13796 0 1 13797 13804
subst 4949 123 145 13795 13805
= 8 633
imp 13807 89
all 13808
imp 13809 89
imp 13810 4949
imp 9876 13811
spec 224 122 2897
spec 13812 178 13813
mp 13200 13814 2897
mp 13195 13815 13288
subst 4705 122 178 13816 4917
subst 5700 122 145 13806 13817
intro 13818
mp 13202 13790 13819
intro 13820
mp 13205 2897 13821
intro 13822
= 463 122
imp 13824 89
all 13825
imp 13826 89
spec 191 17 2897
= 366 633
imp 13829 89
all 13830
imp 13831 89
imp 9876 1782
imp 13832 13833
= 2154 17
imp 13835 89
all 13836
imp 13837 89
imp 118 2158
imp 13838 13839
all 13840
spec 135 178 2897
spec 13841 122 13842
spec 13834 17 13843
mp 13195 13844 2897
mp 142 13845 2897
mp 13827 13828 13846
intro 13847
dne 13848
intro 13849
mp 13196 2897 13850
s 123
s 6563
= 13853 1
+ 122 203
+ 137 6
= 13856 138
mp 13309 2897 2897
intro 13858
intro 13859
mp 13312 13657 13860
intro 13861
dne 13862
mp 13665 2897 2897
intro 13864
intro 13865
mp 13667 13777 13866
intro 13867
dne 13868
mp 142 13869 2897
mp 13307 13863 13870
subst 238 5 203 13871 5523
refl 13855
law 13873
subst 13857 203 5 13872 13874
+ 51 5702
= 1 13856
= 13856 1
+ 137 5892
= 13879 1
+ 51 6563
= 13881 279
spec 6554 1 6555
refl 9193
law 13884
subst 13882 123 5702 13883 13885
+ 137 279
+ 51 138
= 13887 13888
+ 633 8
+ 5 6642
= 13890 13891
all 13892
spec 34 122 2897
spec 13893 51 13894
spec 13889 1 13895
subst 13880 9193 13876 13886 13896
subst 13857 203 279 5996 13874
subst 13878 9192 13876 13897 13898
subst 13877 13855 13876 13899 13874
+ 5702 51
+ 5 137
+ 13902 51
= 13903 1
+ 1 10660
spec 11379 122 11381
+ 137 51
+ 5 13907
= 13908 8
spec 6554 51 6555
refl 12738
law 13911
subst 13909 5683 10660 13910 13912
+ 13902 1
= 13914 6542
spec 23 1 2897
spec 22 122 13916
spec 13915 51 13917
subst 13904 12738 13905 13913 13918
subst 13904 13905 13876 13906 13919
s 5702
= 1 13903
+ 5702 0
s 13923
+ 13902 0
s 13925
= 13926 203
add0 5702
law 13928
refl 13924
law 13930
subst 13927 13923 5702 13929 13931
addS 5702 0
law 13933
subst 13904 13924 13921 13932 13934
refl 13901
law 13936
subst 13922 13901 13921 13935 13937
= 13853 203
refl 13852
law 13940
subst 13939 123 5702 13883 13941
subst 13854 13921 13901 13938 13942
subst 13854 13901 13876 13920 13943
subst 13854 13876 13855 13900 13944
subst 13854 13855 145 13875 13945
= 328 203
mp 13209 2897 2897
intro 13948
intro 13949
mp 13211 13275 13950
intro 13951
dne 13952
mp 142 13953 2897
subst 13947 17 123 13954 5783
subst 5700 13852 145 13946 13955
intro 13956
mp 13202 13851 13957
intro 13958
mp 13205 2897 13959
intro 13960
mp 13206 13823 13961
intro 13962
dne 13963
mp 13205 2897 13964
intro 13965
gen 13966
mp 13167 13191 13967
intro 13968
dne 13969
intro 13970
intro 13971
gen 13972
intro 13973
gen 13974
mp 13046 13151 13975
intro 13976
intro 13977
intro 13978
gen 13979
gen 13980
gen 13981
mp 2350 13013 13982
intro 13983
= 366 1200
imp 13985 89
all 13986
imp 13987 89
= 366 137
imp 13989 89
all 13990
imp 13991 89
spec 191 122 2897
+ 1200 1
= 13994 137
imp 13995 89
all 13996
imp 13997 89
= 2154 1214
imp 13999 89
all 14000
imp 14001 89
+ 1214 1
= 14003 5
imp 14004 89
all 14005
imp 14006 89
imp 14007 2158
imp 14002 14008
= 1227 17
imp 14010 89
all 14011
imp 14012 89
imp 118 1231
imp 14013 14014
all 14015
spec 135 328 2897
spec 14016 2275 14017
spec 14009 122 14018
mp 13988 14019 2897
= 12913 137
imp 14021 89
all 14022
imp 14023 89
= 13994 9601
imp 14025 89
all 14026
imp 14027 89
= 14003 4491
imp 14029 89
all 14030
imp 14031 89
= 4492 5
imp 14033 89
all 14034
imp 14035 89
imp 14036 14007
imp 14032 14037
+ 2142 1
= 14039 17
imp 14040 89
all 14041
imp 14042 89
= 14039 5
imp 14044 89
all 14045
imp 14046 89
imp 118 14047
imp 14043 14048
all 14049
spec 135 2275 2897
spec 14050 2264 14051
spec 14038 122 14052
= 14003 1102
imp 14054 89
all 14055
imp 14056 89
imp 7833 14057
imp 502 14058
= 2265 1102
imp 14060 89
all 14061
imp 14062 89
imp 118 14063
imp 502 14064
all 14065
= 2265 158
imp 14067 89
all 14068
imp 14069 89
imp 118 14070
imp 4609 14071
all 14072
all 14073
spec 167 226 2897
spec 14074 226 14075
spec 14066 6 14076
spec 14059 17 14077
spec 102 226 2897
mp 502 14078 14079
imp 127 89
imp 1592 89
imp 14082 566
spec 293 17 2897
spec 14083 5 14084
mp 14081 14085 2897
mp 895 14080 14086
mp 14028 14053 14087
mp 14024 14088 2897
mp 13998 14020 14089
mp 13992 13993 14090
intro 14091
mp 13988 14092 2897
intro 14093
dne 14094
intro 14095
= 2275 2275
imp 951 14097
s 1200
+ 14099 1
= 14100 633
imp 14101 89
all 14102
imp 14103 89
+ 824 1200
= 14105 1200
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14104 14110
imp 14111 89
imp 957 14112
imp 14113 89
imp 14098 14114
imp 14115 89
= 5 1200
imp 2130 14117
+ 990 17
= 14119 1214
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 1639 14124
imp 14125 89
imp 2136 14126
imp 14127 89
imp 14118 14128
imp 14129 89
imp 2130 1201
= 2141 1214
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 2140 14136
imp 14137 89
imp 2136 14138
imp 14139 89
imp 14131 14140
imp 14141 89
imp 14142 114
imp 14130 14143
= 5 1214
imp 1199 14145
+ 1212 17
= 14147 2142
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 2056 14152
imp 14153 89
imp 1207 14154
imp 14155 89
imp 14146 14156
imp 14157 89
imp 13302 114
imp 14158 14159
all 14160
= 5 2142
imp 557 14162
= 1012 13387
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 895 14168
imp 14169 89
imp 562 14170
imp 14171 89
imp 14163 14172
imp 14173 89
imp 557 13385
= 598 13387
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 542 14180
imp 14181 89
imp 562 14182
imp 14183 89
imp 14175 14184
imp 14185 89
imp 14186 114
imp 14174 14187
all 14188
all 14189
spec 1028 2275 2897
spec 14190 137 14191
spec 14161 1 14192
spec 14144 2275 14193
mp 2288 14194 2897
* 137 0
+ 14196 2275
= 14197 2275
imp 14198 89
imp 14104 14199
imp 14200 89
* 633 0
+ 14202 1
= 14203 1200
imp 14204 89
imp 2140 14205
imp 14206 89
imp 14207 14142
+ 988 1
= 14209 1214
imp 14210 89
imp 1211 14211
imp 14212 89
imp 14213 13302
all 14214
= 543 2142
imp 14216 89
imp 542 14217
imp 14218 89
imp 14219 14186
all 14220
all 14221
spec 613 2275 2897
spec 14222 137 14223
spec 14215 0 14224
spec 14208 2275 14225
+ 13668 1
= 14227 633
imp 14228 89
all 14229
imp 14230 89
= 14100 13668
imp 14232 89
all 14233
imp 14234 89
s 1214
+ 14236 1
= 14237 13677
imp 14238 89
all 14239
imp 14240 89
+ 13677 1
= 14242 5
imp 14243 89
all 14244
imp 14245 89
= 14237 5
imp 14247 89
all 14248
imp 14249 89
imp 14246 14250
imp 14241 14251
s 2142
+ 14253 1
= 14254 17
imp 14255 89
all 14256
imp 14257 89
= 14254 5
imp 14259 89
all 14260
imp 14261 89
imp 118 14262
imp 14258 14263
all 14264
s 9601
s 2275
spec 135 14267 2897
spec 14265 14266 14268
spec 14252 137 14269
= 13994 4491
imp 14271 89
all 14272
imp 14273 89
= 14237 6
imp 14275 89
all 14276
imp 14277 89
imp 14007 14278
spec 185 2275 2897
spec 14279 9601 14280
spec 14059 122 14077
mp 502 14282 14079
mp 13017 14283 2897
mp 14274 14281 14284
mp 14235 14270 14285
= 14266 137
= 13668 1
imp 14288 14246
spec 120 14266 2897
spec 14289 137 14290
subst 3456 137 2375 2897 9586
= 1 3208
= 3208 1
+ 3207 51
= 14295 1
spec 13889 122 13895
+ 137 13907
= 14298 138
refl 9251
law 14300
subst 14299 5683 10660 13910 14301
+ 3207 1
+ 137 138
= 14303 14304
+ 1467 1
= 14306 13890
all 14307
spec 23 122 2897
spec 14308 122 14309
spec 14305 51 14310
subst 14296 9251 10672 14302 14311
subst 14296 10672 10097 14297 14312
= 1 14295
+ 2374 0
s 14315
+ 3207 0
s 14317
= 14318 203
add0 2374
law 14320
refl 14316
law 14322
subst 14319 14315 2374 14321 14323
addS 2374 0
law 14325
subst 14296 14316 2375 14324 14326
refl 9244
law 14328
subst 14314 9244 2375 14327 14329
subst 14294 9244 10097 14313 14330
refl 2375
law 14332
subst 14293 2375 10097 14331 14333
= 13668 203
= 4491 1
* 7226 137
= 14337 1
* 51 137
+ 14339 14339
= 14340 1
+ 137 14339
= 14342 138
refl 9386
law 14344
subst 14343 5750 122 5751 14345
+ 1 14339
= 14340 14347
refl 9383
law 14349
subst 14348 5750 122 5751 14350
subst 14341 9386 2374 14346 14351
spec 9400 122 9401
subst 14338 9383 2374 14352 14353
= 4491 5453
refl 9601
law 14356
subst 14355 226 7226 7242 14357
subst 14336 9375 2374 14354 14358
refl 14266
law 14360
subst 14335 9601 2374 14359 14361
subst 14288 2375 9244 14330 14362
subst 14288 9244 10097 14313 14363
subst 14288 10097 2375 14334 14364
subst 14288 2375 137 14292 14365
mp 14287 14291 14366
mp 14231 14286 14367
mp 14104 2897 14368
+ 14202 1200
= 14370 1
+ 51 2307
+ 51 14372
= 1200 1
* 7226 5892
* 7226 4722
= 14376 1
+ 5892 5892
= 12724 1
+ 5 5892
+ 51 14380
= 10671 279
+ 17 279
+ 51 25
= 14383 14384
all 9990
spec 34 5 2897
spec 14386 51 14387
spec 14385 5 14388
refl 14381
law 14390
subst 14382 14380 14372 14389 14391
+ 4722 1
= 14393 14384
spec 5953 5 5954
spec 14394 5892 14395
subst 14379 14381 14373 14392 14396
+ 6045 6045
* 51 4722
+ 14399 14399
= 14400 1
+ 5892 6045
+ 4722 14399
= 14403 14393
= 14399 1
+ 280 5763
= 14406 1
+ 51 5763
= 14408 279
refl 6078
law 14410
subst 14409 1165 5 12980 14411
= 14406 12984
refl 6075
law 14414
subst 14413 280 51 6085 14415
subst 14407 6078 5892 14412 14416
spec 6090 5 6096
subst 14405 6075 5892 14417 14418
refl 14402
law 14420
subst 14404 6045 5892 14419 14421
+ 1 14399
= 14400 14423
refl 14398
law 14425
subst 14424 6045 5892 14419 14426
subst 14401 14402 14378 14422 14427
spec 9400 5892 9401
subst 14377 14398 14378 14428 14429
subst 14377 14378 14373 14397 14430
* 7226 6
* 7226 178
= 14433 9398
= 178 1
= 25 42
spec 15 5 2897
spec 14436 51 14437
= 1 5699
= 5699 1
= 5711 203
add0 5
law 14442
refl 5983
law 14444
subst 14441 5982 5 14443 14445
addS 5 0
law 14447
subst 14440 5983 6 14446 14448
refl 2761
law 14450
subst 14439 2761 6 14449 14451
subst 14435 2761 5892 14438 14452
refl 14432
law 14454
subst 14434 6 5892 14453 14455
* 1 178
= 1200 14457
refl 2275
law 14459
subst 14458 226 7226 7242 14460
subst 14374 14432 14375 14456 14461
subst 14374 14375 14373 14431 14462
subst 1201 2275 14373 14463 14460
+ 0 14373
spec 3 14373 2897
+ 0 2275
+ 0 1200
= 14468 2
refl 14467
law 14470
subst 14469 2275 14373 14463 14471
+ 1 1200
= 14370 14473
mul0 137
law 14475
refl 14197
law 14477
subst 14474 14196 0 14476 14478
subst 14371 14467 14465 14472 14479
subst 14371 14465 14373 14466 14480
subst 14371 14373 2275 14464 14481
mp 14198 14369 14482
intro 14483
mp 14201 14226 14484
mp 14116 14195 14485
subst 2158 1 2275 14486 2897
mp 13988 14096 14487
intro 14488
mp 1782 2897 2897
intro 14490
intro 14491
mp 2289 2897 14492
intro 14493
dne 14494
mp 1782 14489 14495
intro 14496
mp 2288 2897 2897
intro 14498
intro 14499
mp 2289 2897 14500
intro 14501
dne 14502
mp 2288 14497 14503
intro 14504
mp 2290 14505 2897
mp 127 2897 14506
intro 14507
gen 14508
mp 2292 2897 14509
intro 14510
dne 14511
intro 14512
mp 2294 2897 14513
* 226 203
= 14515 14515
imp 4489 14516
+ 14267 1
= 14518 137
imp 14519 89
all 14520
imp 14521 89
+ 786 2275
= 14523 2275
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14522 14528
imp 14529 89
imp 1364 14530
imp 14531 89
imp 14517 14532
imp 14533 89
= 463 2275
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 14534 14539
imp 14540 89
spec 2291 14515 2897
+ 5850 14515
= 14543 14515
imp 14544 89
imp 14522 14545
imp 14546 89
+ 14196 1
= 14548 2275
imp 14549 89
imp 667 14550
imp 14551 89
imp 14552 2288
+ 821 1
= 14554 1200
imp 14555 89
imp 2140 14556
imp 14557 89
imp 14558 14142
all 14559
= 543 1214
imp 14561 89
imp 542 14562
imp 14563 89
imp 557 2131
= 598 2142
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 542 14570
imp 14571 89
imp 562 14572
imp 14573 89
imp 14565 14574
imp 14575 89
imp 14564 14576
all 14577
all 14578
spec 613 14515 2897
spec 14579 122 14580
spec 14560 0 14581
spec 14553 14515 14582
+ 14266 1
= 14584 137
imp 14585 89
all 14586
imp 14587 89
= 14518 14266
imp 14589 89
all 14590
imp 14591 89
= 14227 5
imp 14593 89
all 14594
imp 14595 89
= 14100 5
imp 14597 89
all 14598
imp 14599 89
imp 14596 14600
imp 14235 14601
= 14237 17
imp 14603 89
all 14604
imp 14605 89
imp 118 14250
imp 14606 14607
all 14608
s 14515
spec 135 14610 2897
spec 14609 2270 14611
spec 14602 122 14612
+ 2275 1
= 14614 9601
imp 14615 89
all 14616
imp 14617 89
= 13994 5
imp 14619 89
all 14620
imp 14621 89
= 14100 6
imp 14623 89
all 14624
imp 14625 89
imp 14622 14626
spec 185 14515 2897
spec 14627 2264 14628
= 13994 1102
imp 14630 89
all 14631
imp 14632 89
imp 196 14633
imp 502 14634
spec 14066 203 14076
spec 14635 17 14636
mp 502 14637 14079
mp 542 14638 2897
mp 14618 14629 14639
mp 14592 14613 14640
= 2270 122
= 14266 1
imp 14643 14596
spec 120 2270 2897
spec 14644 122 14645
subst 4705 122 2262 2897 4917
= 1 2375
= 2375 1
= 1 9244
s 9624
= 14316 203
refl 14651
law 14653
subst 14652 9624 2261 9626 14654
addS 2261 0
law 14656
subst 9247 14651 2262 14655 14657
refl 9242
law 14659
subst 14650 9242 2262 14658 14660
subst 14649 9242 9239 9262 14661
refl 2262
law 14663
subst 14648 2262 9239 14662 14664
= 14266 203
refl 2270
law 14667
subst 14666 2264 2261 9633 14668
subst 14643 2262 9242 14661 14669
subst 14643 9242 9239 9262 14670
subst 14643 9239 2262 14665 14671
subst 14643 2262 122 14647 14672
mp 14642 14646 14673
mp 14588 14641 14674
mp 14522 2897 14675
= 14197 1
+ 51 730
+ 51 14678
= 2275 1
* 7226 279
= 14375 1
+ 279 279
= 14378 1
+ 1 279
+ 51 14685
= 14381 279
spec 11379 1 11381
refl 14686
law 14689
subst 14687 14685 14678 14688 14690
spec 5952 279 5955
subst 14684 14686 14679 14691 14692
+ 6042 6042
= 14398 1
+ 279 6042
= 14402 5950
refl 14696
law 14698
subst 14697 6042 279 6098 14699
+ 1 6045
= 14398 14701
refl 14694
law 14703
subst 14702 6042 279 6098 14704
subst 14695 14696 14683 14700 14705
spec 9400 279 9401
subst 14682 14694 14683 14706 14707
subst 14682 14683 14679 14693 14708
* 7226 203
= 14432 9398
refl 14710
law 14712
subst 14711 203 279 5996 14713
= 2275 6112
refl 14515
law 14716
subst 14715 226 7226 7242 14717
subst 14680 14710 14681 14714 14718
subst 14680 14681 14679 14709 14719
subst 2276 14515 14679 14720 14717
+ 0 14679
spec 3 14679 2897
+ 0 14515
= 14467 2
refl 14724
law 14726
subst 14725 14515 14679 14720 14727
+ 1 2275
= 14197 14729
mul0 122
law 14731
refl 14543
law 14733
subst 14730 5850 0 14732 14734
subst 14677 14724 14722 14728 14735
subst 14677 14722 14679 14723 14736
subst 14677 14679 14515 14721 14737
mp 14544 14676 14738
intro 14739
mp 14547 14583 14740
mp 14534 2897 14741
= 463 328
imp 14743 89
all 14744
imp 14745 89
= 366 365
imp 14747 89
all 14748
imp 14749 89
imp 1782 1782
imp 14750 14751
spec 13841 178 13842
spec 14752 14515 14753
= 178 178
imp 5700 1782
spec 120 178 2897
spec 14756 178 14757
mp 14755 14758 5783
mp 14746 14754 14759
s 2312
+ 14761 1
= 14762 2275
imp 14763 89
all 14764
imp 14765 89
= 463 14761
imp 14767 89
all 14768
imp 14769 89
s 2270
= 366 14771
imp 14772 89
all 14773
imp 14774 89
+ 14771 1
= 14776 5
imp 14777 89
all 14778
imp 14779 89
imp 14780 1782
imp 14775 14781
s 713
s 14783
spec 13841 14784 13842
spec 14782 14515 14785
= 123 2312
imp 14787 89
all 14788
imp 14789 89
= 366 6
imp 14791 89
all 14792
imp 14793 89
imp 1592 14794
spec 185 17 2897
spec 14795 14783 14796
+ 2270 1
= 14798 2312
imp 14799 89
all 14800
imp 14801 89
= 138 14266
imp 14803 89
all 14804
imp 14805 89
= 14584 5
imp 14807 89
all 14808
imp 14809 89
imp 14810 1592
imp 14806 14811
spec 13267 2312 13268
spec 14812 14783 14813
mp 2274 14814 2897
= 14584 6
imp 14816 89
all 14817
imp 14818 89
imp 12917 14819
spec 185 1102 2897
spec 14820 713 14821
= 12913 1102
imp 14823 89
all 14824
imp 14825 89
imp 131 14826
imp 502 14827
spec 14066 5 14076
spec 14828 1 14829
mp 502 14830 14079
mp 118 14831 2897
mp 14063 14822 14832
mp 14802 14815 14833
mp 14790 14797 14834
mp 14770 14786 14835
= 14784 14515
= 14761 1
imp 14838 14780
spec 120 14784 2897
spec 14839 14515 14840
+ 14678 51
+ 14372 51
= 14843 1
+ 730 51
+ 51 14845
+ 2307 51
+ 51 14847
= 14848 279
= 14847 1
+ 1 5941
+ 5 2761
= 14852 8
refl 14851
law 14854
subst 14853 5941 279 5946 14855
+ 2307 1
+ 5 8
= 14857 14858
spec 22 1 13916
spec 14859 51 14860
subst 14850 14851 14685 14856 14861
subst 14850 14685 14678 14688 14862
refl 14846
law 14864
subst 14849 14845 14678 14863 14865
+ 14372 1
+ 51 14857
= 14867 14868
spec 5953 730 5954
spec 14869 51 14870
subst 14844 14846 14679 14866 14871
s 14678
= 1 14843
+ 14678 0
s 14875
+ 14372 0
s 14877
= 14878 203
add0 14678
law 14880
refl 14876
law 14882
subst 14879 14875 14678 14881 14883
addS 14678 0
law 14885
subst 14844 14876 14873 14884 14886
refl 14842
law 14888
subst 14874 14842 14873 14887 14889
= 14761 203
= 2312 1
= 1 14847
+ 730 0
s 14894
+ 2307 0
s 14896
= 14897 203
add0 730
law 14899
refl 14895
law 14901
subst 14898 14894 730 14900 14902
addS 730 0
law 14904
subst 14850 14895 1158 14903 14905
refl 14845
law 14907
subst 14893 14845 1158 14906 14908
= 2312 203
= 1102 1
= 12974 1
= 12976 1
+ 1 55
= 12978 8
refl 14914
law 14916
subst 14915 55 1 5909 14917
= 12976 6083
refl 9399
law 14920
subst 14919 55 1 5909 14921
subst 14913 14914 730 14918 14922
spec 9400 1 9401
subst 14912 9399 730 14923 14924
= 1102 64
refl 713
law 14927
subst 14926 226 7226 7242 14928
subst 14911 9398 730 14925 14929
refl 14783
law 14931
subst 14910 713 730 14930 14932
subst 14892 1158 14845 14909 14933
subst 14892 14845 14678 14863 14934
refl 14784
law 14936
subst 14891 14783 14678 14935 14937
subst 14838 14873 14842 14890 14938
subst 14838 14842 14679 14872 14939
subst 14838 14679 14515 14721 14940
mp 14837 14841 14941
mp 14766 14836 14942
mp 14538 14760 14943
mp 14538 14742 14944
intro 14945
mp 14541 14542 14946
intro 14947
intro 14948
mp 2295 14514 14949
intro 14950
intro 14951
intro 14952
intro 14953
intro 14954
gen 14955
gen 14956
gen 14957
gen 14958
mp 2306 13984 14959
intro 14960
+ 1797 1
= 14962 2222
imp 14963 89
all 14964
imp 14965 89
+ 2227 365
= 17 14967
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
imp 14966 14972
imp 14973 89
imp 14974 89
imp 2219 14975
imp 14976 89
imp 14977 89
imp 1179 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 13354 3256
all 14987
all 14988
= 366 13359
imp 14990 89
all 14991
imp 14992 89
+ 13364 137
= 17 14994
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
imp 14993 14999
imp 15000 89
imp 15001 89
imp 14989 15002
imp 15003 89
imp 15004 89
imp 1179 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 14989 13373
imp 15014 89
imp 15015 89
imp 1179 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 15024 114
imp 15013 15025
imp 7795 4020
all 15027
all 15028
= 366 13443
imp 15030 89
all 15031
imp 15032 89
+ 13448 137
= 17 15034
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 15033 15039
imp 15040 89
imp 15041 89
imp 15029 15042
imp 15043 89
imp 15044 89
imp 1179 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15029 13457
imp 15054 89
imp 15055 89
imp 1179 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 114
imp 15053 15065
all 15066
imp 2056 4158
all 15068
all 15069
imp 15070 2194
imp 15071 89
imp 15072 89
imp 1179 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15070 2118
imp 15082 89
imp 15083 89
imp 1179 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 114
imp 15081 15093
all 15094
all 15095
imp 2056 4268
all 15097
all 15098
imp 15099 2194
imp 15100 89
imp 15101 89
imp 1179 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15099 2118
imp 15111 89
imp 15112 89
imp 1179 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15121 114
imp 15110 15122
all 15123
all 15124
all 15125
spec 2211 137 2897
spec 15126 122 15127
spec 15096 178 15128
spec 15067 1 15129
spec 15026 6 15130
mp 2247 15131 2897
imp 2423 3256
all 15133
all 15134
imp 15135 2442
imp 15136 89
imp 15137 89
imp 1179 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 1199 13385
= 1213 13387
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 1211 15152
imp 15153 89
imp 1207 15154
imp 15155 89
imp 15147 15156
imp 15157 89
imp 15158 1232
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
= 334 13359
imp 15164 89
all 15165
imp 15166 89
+ 13364 328
= 17 15168
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 15167 15173
imp 15174 89
imp 15175 89
imp 14989 15176
imp 15177 89
imp 15178 89
imp 1179 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15163 15187
imp 15146 15188
imp 1793 4020
all 15190
all 15191
imp 15192 1843
imp 15193 89
imp 15194 89
imp 1179 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 2014 15203
imp 12845 15204
all 15205
imp 1732 1783
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 1793 9706
all 15212
all 15213
imp 15214 1843
imp 15215 89
imp 15216 89
imp 1179 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15211 15225
imp 13184 15226
all 15227
all 15228
spec 1859 137 2897
spec 15229 122 15230
spec 15206 17 15231
spec 15189 5 15232
mp 2205 15233 2897
mp 2164 15234 2897
mp 14986 15132 15235
intro 15236
mp 2249 2897 15237
imp 2219 13328
imp 15239 89
imp 15240 89
imp 1179 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
spec 15026 5 15130
mp 2247 15250 2897
imp 15163 89
imp 15252 15024
imp 15146 15253
imp 15192 1813
imp 15255 89
imp 15256 89
imp 1179 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 2016 15265
imp 12845 15266
all 15267
imp 15211 89
imp 15214 1813
imp 15270 89
imp 15271 89
imp 1179 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 15269 15280
imp 13184 15281
all 15282
all 15283
spec 1829 137 2897
spec 15284 122 15285
spec 15268 17 15286
spec 15254 5 15287
mp 2205 15288 2897
mp 2166 15289 2897
mp 15249 15251 15290
intro 15291
mp 2250 15238 15292
intro 15293
intro 15294
intro 15295
gen 15296
gen 15297
gen 15298
gen 15299
gen 15300
mp 2260 14961 15301
intro 15302
imp 2247 114
imp 15249 15304
all 15305
all 15306
imp 2209 15307
all 15308
= 366 1166
imp 15310 89
all 15311
imp 15312 89
+ 1171 137
= 17 15314
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
imp 15313 15319
imp 15320 89
imp 15321 89
imp 13053 15322
imp 15323 89
imp 15324 89
imp 1179 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 13064 114
imp 15333 15334
all 15335
all 15336
ind 2209
spec 13097 5 13127
mp 15333 15339 2897
subst 675 0 1 13142 15340
intro 15341
intro 15342
gen 15343
gen 15344
mp 15337 15338 15345
= 17 203
imp 15163 15347
imp 15252 675
imp 15349 89
imp 15348 15350
imp 15351 89
imp 15352 89
imp 15146 15353
imp 15354 89
imp 15355 89
all 15356
imp 3213 4020
all 15358
all 15359
imp 15360 3275
imp 15361 89
imp 15362 89
imp 1179 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 1980 13469
= 1991 13471
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 1989 15377
imp 15378 89
imp 1985 15379
imp 15380 89
imp 15372 15381
imp 15382 89
imp 15383 2009
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 15388 204
imp 15388 89
imp 15390 114
imp 15391 89
imp 15389 15392
imp 15393 89
imp 15394 89
imp 15371 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15024 15400
imp 1710 2131
= 1721 2142
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 1719 15407
imp 15408 89
imp 1715 15409
imp 15410 89
imp 15402 15411
imp 15412 89
imp 15413 1739
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 204
imp 15418 89
imp 15420 114
imp 15421 89
imp 15419 15422
imp 15423 89
imp 15424 89
imp 15092 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 15265 15430
all 15431
imp 13555 2159
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 204
imp 15437 89
imp 15439 114
imp 15440 89
imp 15438 15441
imp 15442 89
imp 15443 89
imp 15121 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15280 15449
all 15450
all 15451
spec 2180 137 2897
spec 15452 122 15453
spec 15432 17 15454
spec 15401 5 15455
mp 15249 15456 2897
imp 15388 15347
imp 15390 675
imp 15459 89
imp 15458 15460
imp 15461 89
imp 15462 89
imp 15371 15463
imp 15464 89
imp 15465 89
all 15466
imp 3971 4158
all 15468
all 15469
imp 15470 7651
imp 15471 89
imp 15472 89
imp 1179 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
= 1 13471
imp 1710 15482
* 226 2003
= 1721 15484
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 1719 15489
imp 15490 89
imp 1715 15491
imp 15492 89
imp 15483 15493
imp 15494 89
imp 15495 1739
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 15500 204
imp 15500 89
imp 15502 114
imp 15503 89
imp 15501 15504
imp 15505 89
imp 15506 89
imp 15481 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15064 15512
imp 1793 4158
all 15514
all 15515
imp 15516 1813
imp 15517 89
imp 15518 89
imp 1179 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 13518 2118
imp 15528 89
imp 15529 89
imp 1179 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 13560 204
imp 13562 114
imp 15540 89
imp 15539 15541
imp 15542 89
imp 15543 89
imp 15538 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15527 15549
all 15550
imp 4256 1739
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 15556 1255
imp 15556 89
imp 15558 1269
imp 15559 89
imp 15557 15560
imp 15561 89
imp 1198 15562
imp 1793 15563
all 15564
all 15565
imp 15566 1813
imp 15567 89
imp 15568 89
imp 1179 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 13597 2118
imp 15578 89
imp 15579 89
imp 1179 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 13639 204
imp 13641 114
imp 15590 89
imp 15589 15591
imp 15592 89
imp 15593 89
imp 15588 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 15577 15599
all 15600
all 15601
spec 2180 633 2897
spec 15602 137 15603
spec 15551 122 15604
spec 15513 5 15605
mp 15013 15606 2897
= 122 17
mp 15459 2897 2897
intro 15609
intro 15610
mp 15461 2897 15611
intro 15612
dne 15613
mp 15390 15614 2897
subst 595 17 1 15615 5867
imp 15360 13427
imp 15617 89
imp 15618 89
imp 1179 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
= 2154 3976
imp 15628 89
all 15629
imp 15630 89
+ 3981 633
= 17 15632
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 15631 15637
imp 15638 89
imp 15639 89
imp 15470 15640
imp 15641 89
imp 15642 89
imp 1179 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15481 675
imp 15651 15652
imp 4085 13515
all 15654
all 15655
imp 15656 4174
imp 15657 89
imp 15658 89
imp 1179 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15656 8414
imp 15668 89
imp 15669 89
imp 1179 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 114
imp 15667 15679
all 15680
spec 15681 5 2897
spec 15653 1 15682
mp 15627 15683 2897
mp 15371 15684 2897
subst 675 1 17 15616 15685
= 122 6
imp 15388 15687
imp 15390 674
imp 15689 89
imp 15688 15690
mp 15689 2897 2897
intro 15692
intro 15693
mp 15691 2897 15694
intro 15695
dne 15696
mp 15390 15697 2897
subst 4949 5 17 15686 15698
mp 15608 2897 15699
intro 15700
mp 15458 2897 2897
intro 15702
intro 15703
mp 15461 2897 15704
intro 15705
dne 15706
mp 15388 15707 2897
subst 595 17 203 15708 5867
= 178 203
refl 6
law 15711
subst 15710 5 1 15685 15712
subst 14435 203 17 15709 15713
mp 15688 2897 2897
intro 15715
intro 15716
mp 15691 2897 15717
intro 15718
dne 15719
mp 15388 15720 2897
subst 4949 6 17 15714 15721
mp 15608 2897 15722
intro 15723
mp 15390 15701 15724
intro 15725
dne 15726
intro 15727
mp 15462 2897 2897
intro 15729
intro 15730
mp 15464 2897 15731
intro 15732
dne 15733
mp 15462 15728 15734
intro 15735
mp 15371 2897 2897
intro 15737
intro 15738
mp 15464 2897 15739
intro 15740
dne 15741
mp 15371 15736 15742
intro 15743
mp 15465 15744 2897
mp 15608 2897 15745
intro 15746
gen 15747
mp 15467 15607 15748
intro 15749
dne 15750
intro 15751
mp 15352 2897 2897
intro 15753
intro 15754
mp 15354 2897 15755
intro 15756
dne 15757
mp 15352 15752 15758
intro 15759
mp 15146 2897 2897
intro 15761
intro 15762
mp 15354 2897 15763
intro 15764
dne 15765
mp 15146 15760 15766
intro 15767
mp 15355 15768 2897
mp 37 2897 15769
intro 15770
gen 15771
mp 15357 15457 15772
intro 15773
dne 15774
intro 15775
intro 15776
gen 15777
gen 15778
intro 15779
gen 15780
mp 15309 15346 15781
gen 15782
gen 15783
mp 2212 15303 15784
intro 15785
imp 15357 89
= 122 203
imp 15388 15788
imp 15390 8126
imp 15790 89
imp 15789 15791
imp 15792 89
imp 15793 89
imp 15371 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
= 137 203
imp 15500 15800
imp 15502 4949
imp 15802 89
imp 15801 15803
imp 15804 89
imp 15805 89
imp 15481 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
spec 15809 1 2897
= 137 1172
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
imp 1170 15817
imp 15818 89
= 987 1248
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 1246 15824
imp 15825 89
imp 3249 15826
= 987 1262
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 1261 15832
imp 15833 89
imp 3251 15834
imp 15835 89
imp 15827 15836
imp 15837 89
imp 7684 15838
imp 2423 15839
all 15840
all 15841
imp 15842 7708
imp 15843 89
imp 15844 89
imp 15819 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
spec 15369 17 2897
= 279 7718
imp 15852 89
all 15853
imp 15854 89
+ 7723 0
= 122 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15855 15861
imp 15862 89
= 1239 7733
imp 15864 89
all 15865
imp 15866 89
+ 7738 6
= 633 15868
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 15867 15873
imp 15874 89
imp 2092 15875
= 7 7733
imp 15877 89
all 15878
imp 15879 89
+ 7738 5
= 633 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 15880 15886
imp 15887 89
imp 2094 15888
imp 15889 89
imp 15876 15890
imp 15891 89
imp 1699 15892
imp 2056 15893
all 15894
all 15895
imp 15896 7604
imp 15897 89
imp 15898 89
imp 15863 15899
imp 15900 89
spec 15848 5 2897
mp 15863 2897 2897
imp 13634 3244
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
= 1239 7776
imp 15909 89
all 15910
imp 15911 89
+ 7781 6
= 987 15913
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
imp 15912 15918
imp 15919 89
imp 15908 15920
imp 15908 89
= 7 7776
imp 15923 89
all 15924
imp 15925 89
+ 7781 5
= 987 15927
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 15926 15932
imp 15933 89
imp 15922 15934
imp 15935 89
imp 15921 15936
imp 15937 89
imp 7774 15938
imp 7761 15939
= 1239 7797
imp 15941 89
all 15942
imp 15943 89
+ 7802 6
= 1203 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 15944 15950
imp 15951 89
imp 4013 15952
= 7 7797
imp 15954 89
all 15955
imp 15956 89
+ 7802 5
= 1203 15958
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 15957 15963
imp 15964 89
imp 4015 15965
imp 15966 89
imp 15953 15967
imp 15968 89
imp 1510 15969
imp 7795 15970
all 15971
spec 15972 5 2897
spec 15940 1 15973
mp 2216 15974 7848
mp 1699 15975 2897
intro 15976
intro 15977
gen 15978
gen 15979
mp 15896 2897 15980
mp 7603 15981 2897
intro 15982
mp 15898 15903 15983
intro 15984
mp 15901 15902 15985
intro 15986
mp 15850 15851 15987
intro 15988
mp 15371 2897 15989
= 1239 7866
imp 15991 89
all 15992
imp 15993 89
+ 7871 6
= 122 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15994 16000
imp 16001 89
spec 7921 203 7991
mp 7891 16003 2897
imp 15388 16002
= 7 7866
imp 16006 89
all 16007
imp 16008 89
+ 7871 5
= 122 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16009 16015
imp 16016 89
imp 15390 16017
imp 16018 89
imp 16005 16019
= 1239 7894
imp 16021 89
all 16022
imp 16023 89
+ 7899 6
= 137 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 16024 16030
imp 16031 89
imp 15500 16032
imp 15502 7919
imp 16034 89
imp 16033 16035
imp 16036 89
imp 8016 16037
imp 8001 16038
imp 2216 15893
all 16040
spec 16041 137 2897
spec 16039 1 16042
mp 7997 16043 8035
mp 7603 16044 2897
mp 16005 2897 2897
intro 16046
intro 16047
mp 16020 16045 16048
intro 16049
dne 16050
mp 15388 16051 2897
mp 16002 16004 16052
intro 16053
mp 15789 2897 16054
spec 7921 1 7991
mp 7891 16056 2897
mp 16018 2897 2897
intro 16058
intro 16059
mp 16020 16045 16060
intro 16061
dne 16062
mp 15390 16063 2897
mp 16017 16057 16064
intro 16065
mp 15790 16055 16066
intro 16067
mp 15793 15990 16068
intro 16069
mp 15796 15812 16070
intro 16071
mp 15811 2897 16072
intro 16073
gen 16074
mp 7605 7619 16075
intro 16076
dne 16077
intro 16078
mp 1814 2897 8052
intro 16080
dne 16081
mp 1812 16079 16082
intro 16083
mp 1796 2897 2897
intro 16085
intro 16086
mp 1814 2897 16087
intro 16088
dne 16089
mp 1796 16084 16090
intro 16091
mp 1815 2897 2897
intro 16093
intro 16094
mp 1817 2897 16095
intro 16096
dne 16097
mp 1815 16092 16098
intro 16099
mp 1179 2897 2897
intro 16101
intro 16102
mp 1817 2897 16103
intro 16104
dne 16105
mp 1179 16100 16106
intro 16107
mp 1818 16108 2897
mp 15799 2897 16109
intro 16110
gen 16111
mp 1820 2897 16112
intro 16113
dne 16114
mp 15787 2897 16115
intro 16116
gen 16117
mp 1823 2897 16118
intro 16119
dne 16120
intro 16121
gen 16122
gen 16123
gen 16124
gen 16125
mp 2181 15786 16126
intro 16127
spec 8128 0 8180
mp 2036 16129 2897
mp 1179 16130 2897
intro 16131
mp 2038 2897 8187
intro 16133
dne 16134
mp 2036 16132 16135
intro 16136
mp 2024 2897 2897
intro 16138
intro 16139
mp 2038 2897 16140
intro 16141
dne 16142
mp 2024 16137 16143
intro 16144
mp 2039 2897 2897
intro 16146
intro 16147
mp 2041 2897 16148
intro 16149
dne 16150
mp 2039 16145 16151
intro 16152
mp 2041 2897 16103
intro 16154
dne 16155
mp 1179 16153 16156
intro 16157
mp 2042 16158 2897
mp 557 2897 16159
intro 16160
gen 16161
mp 2044 2897 16162
intro 16163
dne 16164
mp 420 2897 16165
intro 16166
gen 16167
mp 2047 2897 16168
intro 16169
dne 16170
intro 16171
gen 16172
gen 16173
gen 16174
mp 2052 16128 16175
intro 16176
imp 2644 89
all 16178
imp 16179 89
imp 1977 16180
all 16181
imp 2630 89
all 16183
imp 16184 89
ind 1977
spec 16183 51 2897
spec 1909 1 2897
mp 1909 16187 16188
intro 16189
mp 16185 16186 16190
imp 5452 89
all 16192
imp 16193 89
spec 16192 7318 2897
s 5544
+ 16196 1
= 16197 2222
imp 16198 89
all 16199
imp 16200 89
+ 2227 5544
= 17 16202
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
imp 16201 16207
imp 16208 89
imp 16209 89
imp 5441 16210
imp 16211 89
imp 16212 89
imp 1878 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 2674 16221
s 6653
+ 16223 1
= 16224 1799
imp 16225 89
all 16226
imp 16227 89
+ 1804 6653
= 17 16229
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
imp 16228 16234
imp 16235 89
imp 16236 89
imp 5464 16237
imp 16238 89
imp 16239 89
imp 1878 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 4757 16248
all 16249
spec 1973 17 2897
spec 16250 5 16251
spec 16222 1 16252
mp 1940 16253 2897
mp 1970 16195 16254
intro 16255
mp 16194 2897 16256
intro 16257
gen 16258
mp 1976 2897 16259
intro 16260
dne 16261
intro 16262
gen 16263
mp 16182 16191 16264
gen 16265
mp 1979 16177 16266
intro 16267
* 137 987
s 16269
+ 16270 1
= 16271 2222
imp 16272 89
all 16273
imp 16274 89
+ 2227 16269
= 17 16276
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
imp 16275 16281
imp 16282 89
imp 16283 89
imp 5441 16284
imp 16285 89
imp 16286 89
imp 1878 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 13354 4335
all 16296
all 16297
* 633 1203
s 16299
+ 16300 1
= 16301 13359
imp 16302 89
all 16303
imp 16304 89
+ 13364 16299
= 17 16306
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
imp 16305 16311
imp 16312 89
imp 16313 89
imp 16298 16314
imp 16315 89
imp 16316 89
imp 1878 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
= 7 1381
imp 16326 89
all 16327
imp 16328 89
* 1 1381
+ 16330 5
= 987 16331
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 16329 16336
imp 16337 89
imp 16338 1198
imp 13354 16339
all 16340
all 16341
imp 16342 89
imp 16313 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 1510 1198
imp 7795 16351
all 16352
all 16353
imp 16354 89
imp 13456 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
= 1679 1648
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 1645 16368
imp 16369 89
imp 16370 1198
imp 1639 16371
all 16372
all 16373
imp 16374 89
imp 1635 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
all 16383
all 16384
spec 1671 5 2897
spec 16385 1 16386
spec 1669 328 16387
spec 16363 7429 16388
imp 7795 5087
all 16390
all 16391
* 987 1646
s 16393
+ 16394 1
= 16395 13443
imp 16396 89
all 16397
imp 16398 89
+ 13448 16393
= 17 16400
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
imp 16399 16405
imp 16406 89
imp 16407 89
imp 16392 16408
imp 16409 89
imp 16410 89
imp 1878 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
= 179 3238
imp 16420 89
all 16421
imp 16422 89
imp 16423 7635
all 16424
all 16425
* 1203 1679
s 16427
+ 16428 1
s 1733
* 16430 5
s 16431
= 16429 16432
imp 16433 89
all 16434
imp 16435 89
* 1 16432
+ 16437 16427
= 17 16438
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 16436 16443
imp 16444 89
imp 16445 89
imp 16426 16446
imp 16447 89
imp 16448 89
imp 1878 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
= 122 1871
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 1870 16462
imp 16463 89
= 633 5079
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
imp 5078 16469
imp 16470 89
imp 7612 16471
imp 7795 16472
all 16473
all 16474
= 122 16400
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 16399 16480
imp 16481 89
imp 16482 89
imp 16475 16483
imp 16484 89
imp 16485 89
imp 16464 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
spec 16455 5 2897
spec 16489 1 2897
= 227 8129
imp 16494 89
all 16495
imp 16496 89
+ 8134 51
= 137 16498
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
imp 16497 16503
imp 16504 89
= 279 1226
imp 16506 89
all 16507
imp 16508 89
= 279 2003
imp 16510 89
all 16511
imp 16512 89
s 14339
= 7 16514
imp 16515 89
all 16516
imp 16517 89
* 1 16514
+ 16519 5
= 633 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16518 16525
imp 16526 89
imp 16527 8125
imp 16513 16528
spec 16341 0 2897
spec 16529 51 16530
spec 519 633 2897
mp 16509 16531 16532
mp 16505 16533 2897
mp 1878 2897 16534
imp 10375 89
* 1240 633
s 16537
= 4322 16538
imp 16539 89
all 16540
imp 16541 89
* 1 16538
+ 16543 4320
= 987 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16542 16549
imp 16550 89
+ 1240 1
= 16552 1733
imp 16553 89
all 16554
imp 16555 89
= 334 2081
imp 16557 89
all 16558
imp 16559 89
* 333 987
s 16561
= 7 16562
imp 16563 89
all 16564
imp 16565 89
* 1 16562
+ 16567 5
= 1203 16568
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 16566 16573
imp 16574 89
* 333 137
s 16576
= 7 16577
imp 16578 89
all 16579
imp 16580 89
* 1 16577
+ 16582 5
= 633 16583
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
imp 16581 16588
imp 16589 89
imp 16575 16590
imp 16560 16591
* 1 1646
imp 1655 16338
imp 16423 16594
all 16595
spec 16596 6 2897
spec 16592 16593 16597
= 334 6
imp 16599 89
all 16600
imp 16601 89
imp 7833 16602
spec 185 6 2897
spec 16603 1203 16604
mp 2423 16605 2897
mp 16556 16598 16606
= 463 1679
imp 16608 89
all 16609
imp 16610 89
* 328 987
s 16612
= 7 16613
imp 16614 89
all 16615
imp 16616 89
* 1 16613
+ 16618 5
= 1203 16619
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
imp 16617 16624
imp 16625 89
= 5074 16562
imp 16627 89
all 16628
imp 16629 89
+ 16567 5072
= 1203 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16630 16636
imp 16637 89
imp 16626 16638
imp 16611 16639
* 1240 1203
s 16641
= 7622 16642
imp 16643 89
all 16644
imp 16645 89
* 1 16642
+ 16647 7620
= 1646 16648
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
imp 16646 16653
imp 16654 89
imp 1655 16655
imp 3971 16656
all 16657
spec 16658 5 2897
spec 16640 1 16659
mp 2423 16660 2897
all 16596
= 179 4002
imp 16663 89
all 16664
imp 16665 89
imp 16666 1689
all 16667
all 16668
= 463 2081
imp 16670 89
all 16671
imp 16672 89
imp 1581 16626
imp 16673 16674
imp 16669 16675
= 179 4140
imp 16677 89
all 16678
imp 16679 89
* 178 1679
s 16681
= 7 16682
imp 16683 89
all 16684
imp 16685 89
* 1 16682
+ 16687 5
= 2059 16688
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
imp 16686 16693
imp 16694 89
imp 16695 1655
imp 16680 16696
all 16697
all 16698
imp 16338 1655
imp 16423 16700
imp 16699 16701
all 16702
* 178 2059
s 16704
= 7 16705
imp 16706 89
all 16707
imp 16708 89
* 1 16705
+ 16710 5
= 3216 16711
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
imp 16709 16716
imp 16717 89
imp 16718 1688
imp 961 16719
all 16720
all 16721
imp 1510 1688
imp 895 16723
imp 16722 16724
all 16725
all 16726
* 178 3216
s 16728
= 7 16729
imp 16730 89
all 16731
imp 16732 89
* 1 16729
+ 16734 5
= 3325 16735
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 16733 16740
imp 16741 89
= 2059 1503
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 1501 16747
imp 16748 89
imp 16742 16749
imp 961 16750
all 16751
all 16752
= 1646 1600
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 1598 16758
imp 16759 89
imp 16760 16695
imp 895 16761
imp 16753 16762
all 16763
all 16764
all 16765
* 178 3325
s 16767
= 7 16768
imp 16769 89
all 16770
imp 16771 89
* 1 16768
+ 16773 5
= 4118 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 16772 16779
imp 16780 89
imp 16781 1510
imp 961 16782
all 16783
all 16784
imp 1699 16718
imp 895 16786
imp 16785 16787
all 16788
all 16789
all 16790
all 16791
= 4235 1681
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 1678 16797
imp 16798 89
imp 16799 1510
imp 961 16800
all 16801
all 16802
= 3325 1503
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 1501 16808
imp 16809 89
imp 1699 16810
imp 895 16811
imp 16803 16812
all 16813
all 16814
all 16815
all 16816
all 16817
spec 1708 633 2897
spec 16818 137 16819
spec 16792 122 16820
spec 16766 17 16821
spec 16727 2003 16822
spec 16703 5 16823
spec 16676 1 16824
mp 16662 16825 2897
mp 13354 16826 2897
mp 1198 16827 2897
mp 16338 16661 16828
mp 16551 16607 16829
intro 16830
= 25 1646
imp 16832 89
all 16833
imp 16834 89
imp 676 7833
imp 131 16836
spec 220 5 2897
spec 16837 1203 16838
= 463 6
imp 16840 89
all 16841
imp 16842 89
imp 16843 131
spec 701 5 2897
spec 16844 1203 16845
mp 13354 16846 2897
mp 16835 16839 16847
mp 16536 16848 2897
mp 2423 16831 16849
mp 4334 2897 16850
intro 16851
* 17 2059
s 16853
+ 16854 1
* 1238 137
s 16856
= 16855 16857
imp 16858 89
all 16859
imp 16860 89
* 1 16857
+ 16862 16853
= 633 16863
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 16861 16868
imp 16869 89
subst 238 5 1203 2897 5523
s 2081
* 16872 137
s 16873
= 5074 16874
imp 16875 89
all 16876
imp 16877 89
* 1 16874
+ 16879 5072
= 633 16880
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 16878 16885
imp 16886 89
* 1733 122
s 16888
= 7 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 5
= 137 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
= 2004 16889
imp 16903 89
all 16904
imp 16905 89
+ 16894 1203
= 137 16907
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
imp 16906 16912
imp 16913 89
* 2081 137
s 16915
= 1734 16916
imp 16917 89
all 16918
imp 16919 89
* 1 16916
+ 16921 1646
= 633 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 16920 16927
imp 16928 89
= 7 16916
imp 16930 89
all 16931
imp 16932 89
+ 16921 5
= 633 16934
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 16933 16939
imp 16940 89
= 1203 1
imp 16941 16942
imp 16929 16943
* 3238 633
s 16945
= 179 16946
imp 16947 89
all 16948
imp 16949 89
* 1 16946
+ 16951 17
= 987 16952
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 16950 16957
imp 16958 89
= 7 16946
imp 16960 89
all 16961
imp 16962 89
+ 16951 5
= 987 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16963 16969
imp 16970 89
imp 16971 114
imp 16959 16972
all 16973
= 179 16613
imp 16975 89
all 16976
imp 16977 89
+ 16618 17
= 1203 16979
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 16978 16984
imp 16985 89
imp 16626 114
imp 16986 16987
all 16988
all 16989
= 1646 1454
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 1452 16995
imp 16996 89
= 1646 1574
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 1573 17002
imp 17003 89
imp 17004 114
imp 16997 17005
all 17006
all 17007
all 17008
spec 1587 122 2897
spec 17009 17 17010
spec 16990 1203 17011
spec 16974 987 17012
spec 16944 1 17013
* 1733 633
s 17015
= 2004 17016
imp 17017 89
all 17018
imp 17019 89
* 1 17016
+ 17021 1203
= 987 17022
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 17020 17027
imp 17028 89
= 1734 1733
imp 17030 89
all 17031
imp 17032 89
= 2082 2081
imp 17034 89
all 17035
imp 17036 89
* 2081 987
s 17038
= 7 17039
imp 17040 89
all 17041
imp 17042 89
* 1 17039
+ 17044 5
= 1203 17045
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 17043 17050
imp 17051 89
imp 17052 16941
imp 17037 17053
spec 16596 1203 2897
spec 17054 987 17055
spec 102 2003 2897
mp 17033 17056 17057
mp 17029 17058 2897
mp 16914 17014 17059
= 179 1417
imp 17061 89
all 17062
imp 17063 89
* 1 1417
+ 17065 17
= 633 17066
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 17064 17071
imp 17072 89
subst 17073 5 1203 2897 2897
mp 16902 17060 17074
subst 16887 987 1 17075 2897
subst 16870 1203 5 16871 17076
mp 4334 2897 17077
intro 17078
mp 16536 16852 17079
intro 17080
dne 17081
intro 17082
intro 17083
gen 17084
gen 17085
mp 16298 2897 17086
mp 16313 17087 2897
intro 17088
mp 16316 16535 17089
intro 17090
mp 16319 16493 17091
intro 17092
mp 16491 16492 17093
intro 17094
intro 17095
mp 16342 2897 2897
intro 17097
intro 17098
mp 16344 2897 17099
intro 17100
dne 17101
mp 16342 17096 17102
intro 17103
mp 16313 2897 2897
intro 17105
intro 17106
mp 16344 2897 17107
intro 17108
dne 17109
mp 16313 17104 17110
intro 17111
mp 16345 17112 2897
mp 16457 2897 17113
intro 17114
gen 17115
mp 16347 2897 17116
intro 17117
dne 17118
mp 16419 2897 17119
intro 17120
gen 17121
mp 16350 16389 17122
intro 17123
dne 17124
intro 17125
mp 1635 2897 2897
intro 17127
intro 17128
mp 1930 2897 17129
intro 17130
dne 17131
mp 1635 17126 17132
intro 17133
mp 1929 2897 2897
intro 17135
intro 17136
mp 1930 2897 17137
intro 17138
dne 17139
mp 1929 17134 17140
intro 17141
mp 1931 2897 2897
intro 17143
intro 17144
mp 1933 2897 17145
intro 17146
dne 17147
mp 1931 17142 17148
intro 17149
mp 1933 2897 8076
intro 17151
dne 17152
mp 1878 17150 17153
intro 17154
mp 1934 17155 2897
mp 16325 2897 17156
intro 17157
gen 17158
mp 1936 2897 17159
intro 17160
dne 17161
mp 16295 2897 17162
intro 17163
gen 17164
mp 1939 2897 17165
intro 17166
dne 17167
intro 17168
gen 17169
gen 17170
gen 17171
mp 1974 16268 17172
intro 17173
= 51 1871
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 1870 17179
imp 17180 89
= 51 1191
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
imp 1189 17186
imp 17187 89
* 5 137
s 17189
+ 17190 1
= 17191 1242
imp 17192 89
all 17193
imp 17194 89
+ 1247 17189
= 51 17196
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
imp 17195 17201
imp 17202 89
imp 17188 17203
imp 1183 17204
all 17205
all 17206
imp 17181 89
imp 17207 17208
imp 17209 89
imp 17210 89
imp 17181 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
spec 1907 51 2897
s 280
= 227 17218
imp 17219 89
all 17220
imp 17221 89
* 1 17218
+ 17223 51
= 51 17224
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
imp 17222 17229
imp 17230 89
* 178 51
s 17232
= 7 17233
imp 17234 89
all 17235
imp 17236 89
* 1 17233
+ 17238 5
= 51 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17237 17244
imp 17245 89
s 7320
+ 17247 1
* 1240 51
s 17249
= 17248 17250
imp 17251 89
all 17252
imp 17253 89
* 1 17250
+ 17255 7320
= 51 17256
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
imp 17254 17261
imp 17262 89
imp 17246 17263
imp 1183 17264
all 17265
all 17266
imp 17231 89
imp 17267 17268
imp 17269 89
imp 17270 89
imp 17231 17271
imp 17272 89
spec 17214 51 2897
= 7222 17218
spec 17220 0 2897
= 1 17218
= 17218 1
= 17218 203
refl 17218
law 17280
subst 17279 280 51 6085 17281
subst 17278 226 7226 7242 17282
subst 17277 17218 7226 17283 17281
subst 7225 7226 17218 17284 7251
mp 17275 17276 17285
intro 17286
mp 17222 2897 17287
* 0 17218
+ 17289 51
= 51 17290
spec 17226 0 2897
= 1 17290
= 17290 1
+ 0 51
spec 3 51 2897
= 17290 5941
= 17289 1
* 0 7226
spec 49 7226 2897
= 17289 48
refl 17289
law 17302
subst 17301 17218 7226 17283 17303
subst 17298 17299 0 17300 17304
refl 17290
law 17306
subst 17297 17289 0 17305 17307
subst 17294 17295 51 17296 17308
subst 17293 17290 51 17309 17307
mp 17291 17292 17310
intro 17311
mp 17228 17288 17312
intro 17313
mp 17231 2897 17314
= 179 17
imp 17316 89
all 17317
imp 17318 89
spec 191 5 2897
= 463 0
imp 17321 89
all 17322
imp 17323 89
imp 107 7833
imp 17324 17325
spec 7842 0 7843
spec 17326 5 17327
mp 1183 17328 2897
mp 13068 17329 13138
mp 17319 17320 17330
intro 17331
dne 17332
intro 17333
intro 17334
gen 17335
gen 17336
mp 17267 2897 17337
mp 17231 17338 17314
intro 17339
mp 17270 17315 17340
intro 17341
mp 17273 17274 17342
intro 17343
mp 17216 17217 17344
intro 17345
gen 17346
mp 1910 17174 17347
intro 17348
imp 1824 89
all 17350
imp 17351 89
imp 1863 17352
all 17353
imp 2048 89
all 17355
imp 17356 89
ind 1863
spec 17355 0 2897
imp 2002 1232
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17364 1255
imp 17364 89
imp 17366 1269
imp 17367 89
imp 17365 17368
imp 17369 89
imp 1198 17370
imp 1183 17371
all 17372
all 17373
imp 17374 1278
imp 17375 89
imp 17376 89
imp 1179 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
spec 1290 5 2897
spec 17385 1 17386
mp 1289 17359 17387
intro 17388
mp 17357 17358 17389
imp 2247 89
all 17391
imp 17392 89
spec 17391 1 2897
imp 2166 2247
imp 2129 17395
imp 1793 3256
all 17397
all 17398
imp 17399 1813
imp 17400 89
imp 17401 89
imp 1179 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 1257 17410
imp 12806 17411
all 17412
imp 3346 1739
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 1255
imp 17418 89
imp 17420 1269
imp 17421 89
imp 17419 17422
imp 17423 89
imp 1198 17424
imp 1639 17425
all 17426
all 17427
imp 17428 1755
imp 17429 89
imp 17430 89
imp 1179 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 2002 1783
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 1793 17425
all 17446
all 17447
imp 17448 1813
imp 17449 89
imp 17450 89
imp 1179 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 17445 17459
imp 17439 17460
all 17461
all 17462
spec 1829 122 2897
spec 17463 17 17464
spec 17413 5 17465
spec 17396 1 17466
mp 1766 17467 2897
mp 1789 17468 2897
mp 1824 17394 17469
intro 17470
mp 17393 2897 17471
intro 17472
spec 17391 203 2897
= 334 2222
imp 17475 89
all 17476
imp 17477 89
+ 2227 328
= 17 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17478 17484
imp 17485 89
imp 17486 89
imp 2219 17487
imp 17488 89
imp 17489 89
imp 1179 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 2164 17498
imp 2129 17499
imp 17399 1843
imp 17501 89
imp 17502 89
imp 1179 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 1237 17511
imp 12806 17512
all 17513
imp 17448 1843
imp 17515 89
imp 17516 89
imp 1179 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17444 17525
imp 17439 17526
all 17527
all 17528
spec 1859 122 2897
spec 17529 17 17530
spec 17514 5 17531
spec 17500 1 17532
mp 1766 17533 2897
mp 1788 17534 2897
mp 1854 17474 17535
intro 17536
mp 17393 2897 17537
intro 17538
mp 1789 17473 17539
intro 17540
dne 17541
mp 17393 2897 17542
intro 17543
gen 17544
mp 1862 2897 17545
intro 17546
dne 17547
intro 17548
gen 17549
mp 17354 17390 17550
gen 17551
gen 17552
mp 1866 17349 17553
intro 17554
+ 2220 1
= 17556 13359
imp 17557 89
all 17558
imp 17559 89
+ 13364 634
= 17 17561
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 17560 17566
imp 17567 89
imp 17568 89
imp 14989 17569
imp 17570 89
imp 17571 89
imp 1179 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17568 16343
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
all 17586
spec 16363 178 16388
+ 7892 1
= 17589 13443
imp 17590 89
all 17591
imp 17592 89
+ 13448 1226
= 17 17594
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
imp 17593 17599
imp 17600 89
imp 17601 89
imp 15029 17602
imp 17603 89
imp 17604 89
imp 1179 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 16423 4158
all 17614
all 17615
+ 7922 1
= 17617 16432
imp 17618 89
all 17619
imp 17620 89
+ 16437 2003
= 17 17622
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 17621 17627
imp 17628 89
imp 17629 89
imp 17616 17630
imp 17631 89
imp 17632 89
imp 1179 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 15500 17568
= 2154 13359
imp 17643 89
all 17644
imp 17645 89
+ 13364 633
= 17 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17646 17652
imp 17653 89
imp 15502 17654
imp 17655 89
imp 17642 17656
imp 17657 89
= 122 1172
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
imp 1170 17663
imp 17664 89
= 633 1248
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
imp 1246 17670
imp 17671 89
imp 4013 17672
= 633 1262
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
imp 1261 17678
imp 17679 89
imp 4015 17680
imp 17681 89
imp 17673 17682
imp 17683 89
imp 7612 17684
imp 7795 17685
all 17686
all 17687
= 122 17594
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
imp 17593 17693
imp 17694 89
imp 17695 89
imp 17688 17696
imp 17697 89
imp 17698 89
imp 17665 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
spec 17639 5 2897
spec 17702 1 2897
= 279 8129
imp 17707 89
all 17708
imp 17709 89
+ 8134 0
= 137 17711
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
imp 17710 17716
imp 17717 89
spec 16529 0 16530
mp 16509 17719 16532
mp 17718 17720 2897
mp 1179 2897 17721
= 1239 16538
imp 17723 89
all 17724
imp 17725 89
+ 16543 6
= 987 17727
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 17726 17732
imp 17733 89
spec 16592 203 16597
mp 16556 17735 16606
imp 3249 17734
= 7 16538
imp 17738 89
all 17739
imp 17740 89
+ 16543 5
= 987 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17741 17747
imp 17748 89
imp 3251 17749
imp 17750 89
imp 17737 17751
imp 3323 2131
= 3335 2142
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
imp 3333 17758
imp 17759 89
imp 3329 17760
imp 17761 89
imp 17753 17762
imp 17763 89
imp 17764 4008
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
= 1239 16562
imp 17770 89
all 17771
imp 17772 89
+ 16567 6
= 1203 17774
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
imp 17773 17779
imp 17780 89
imp 17769 17781
imp 17769 89
imp 17783 16575
imp 17784 89
imp 17782 17785
imp 17786 89
imp 16626 17787
imp 16611 17788
= 1239 16642
imp 17790 89
all 17791
imp 17792 89
+ 16647 6
= 1646 17794
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 17793 17799
imp 17800 89
imp 4151 17801
= 7 16642
imp 17803 89
all 17804
imp 17805 89
+ 16647 5
= 1646 17807
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 17806 17812
imp 17813 89
imp 4153 17814
imp 17815 89
imp 17802 17816
imp 17817 89
imp 1655 17818
imp 3971 17819
all 17820
spec 17821 5 2897
spec 17789 1 17822
mp 2423 17823 2897
mp 16338 17824 16828
mp 17737 2897 2897
intro 17826
intro 17827
mp 17752 17825 17828
intro 17829
dne 17830
mp 3249 17831 2897
mp 17734 17736 17832
intro 17833
mp 3250 2897 17834
spec 16592 1 16597
mp 16556 17836 16606
mp 17750 2897 2897
intro 17838
intro 17839
mp 17752 17825 17840
intro 17841
dne 17842
mp 3251 17843 2897
mp 17749 17837 17844
intro 17845
mp 3252 17835 17846
intro 17847
intro 17848
mp 2423 17849 16849
mp 3255 2897 17850
intro 17851
imp 3323 2276
= 3335 1200
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 3333 17858
imp 17859 89
imp 3329 17860
imp 17861 89
imp 17853 17862
imp 17863 89
imp 17864 4008
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
= 16552 16857
imp 17870 89
all 17871
imp 17872 89
+ 16862 178
= 633 17874
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
imp 17873 17879
imp 17880 89
imp 17869 17881
imp 17869 89
= 179 16857
imp 17884 89
all 17885
imp 17886 89
+ 16862 17
= 633 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17887 17893
imp 17894 89
imp 17883 17895
imp 17896 89
imp 17882 17897
imp 17898 89
* 226 2081
= 1 17900
imp 3323 17901
* 226 3238
= 3335 17903
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 3333 17908
imp 17909 89
imp 3329 17910
imp 17911 89
imp 17902 17912
imp 17913 89
imp 17914 4008
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
= 1239 16874
imp 17920 89
all 17921
imp 17922 89
+ 16879 6
= 633 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
imp 17923 17929
imp 17930 89
imp 17919 17931
imp 17919 89
= 7 16874
imp 17934 89
all 17935
imp 17936 89
+ 16879 5
= 633 17938
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
imp 17937 17943
imp 17944 89
imp 17933 17945
imp 17946 89
imp 17932 17947
imp 17948 89
subst 17949 987 1 17075 2897
subst 17899 1203 5 16871 17950
mp 3255 2897 17951
intro 17952
mp 16536 17852 17953
intro 17954
dne 17955
intro 17956
intro 17957
gen 17958
gen 17959
mp 14989 2897 17960
mp 17568 17961 2897
intro 17962
mp 17571 17722 17963
intro 17964
mp 17574 17706 17965
intro 17966
mp 17704 17705 17967
intro 17968
intro 17969
intro 2897
mp 17642 2897 17971
mp 15500 2897 2897
intro 17973
dne 17974
intro 17975
mp 17655 17972 17976
intro 17977
mp 17658 17970 17978
intro 17979
mp 17581 2897 17099
intro 17981
dne 17982
mp 16342 17980 17983
intro 17984
mp 17568 2897 2897
intro 17986
intro 17987
mp 17581 2897 17988
intro 17989
dne 17990
mp 17568 17985 17991
intro 17992
mp 17582 17993 2897
mp 17641 2897 17994
intro 17995
gen 17996
mp 17584 2897 17997
intro 17998
dne 17999
mp 17613 2897 18000
intro 18001
gen 18002
mp 17587 17588 18003
intro 18004
dne 18005
intro 18006
mp 1756 2897 17129
intro 18008
dne 18009
mp 1635 18007 18010
intro 18011
mp 1754 2897 2897
intro 18013
intro 18014
mp 1756 2897 18015
intro 18016
dne 18017
mp 1754 18012 18018
intro 18019
mp 1757 2897 2897
intro 18021
intro 18022
mp 1759 2897 18023
intro 18024
dne 18025
mp 1757 18020 18026
intro 18027
mp 1759 2897 16103
intro 18029
dne 18030
mp 1179 18028 18031
intro 18032
mp 1760 18033 2897
mp 17580 2897 18034
intro 18035
gen 18036
mp 1762 2897 18037
intro 18038
dne 18039
mp 14986 2897 18040
intro 18041
gen 18042
mp 1765 2897 18043
intro 18044
dne 18045
intro 18046
intro 18047
gen 18048
gen 18049
gen 18050
gen 18051
mp 1860 17555 18052
intro 18053
imp 17654 89
imp 14989 18055
imp 18056 89
imp 18057 89
imp 1179 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 17654 16343
imp 18067 89
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
all 18072
spec 16363 17 16388
= 1227 13443
imp 18075 89
all 18076
imp 18077 89
+ 13448 987
= 17 18079
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
imp 18078 18084
imp 18085 89
imp 18086 89
imp 15029 18087
imp 18088 89
imp 18089 89
imp 1179 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
= 2004 16432
imp 18099 89
all 18100
imp 18101 89
+ 16437 1203
= 17 18103
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
imp 18102 18108
imp 18109 89
imp 18110 89
imp 17616 18111
imp 18112 89
imp 18113 89
imp 1179 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
= 122 18079
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 18078 18127
imp 18128 89
imp 18129 89
imp 17688 18130
imp 18131 89
imp 18132 89
imp 17665 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
spec 18120 5 2897
spec 18136 1 2897
mp 17654 17961 2897
intro 18141
mp 18057 17722 18142
intro 18143
mp 18060 18140 18144
intro 18145
mp 18138 18139 18146
intro 18147
intro 18148
mp 17642 2897 17976
mp 17655 18150 17971
intro 18151
mp 17658 18149 18152
intro 18153
mp 18067 2897 17099
intro 18155
dne 18156
mp 16342 18154 18157
intro 18158
mp 17654 2897 2897
intro 18160
intro 18161
mp 18067 2897 18162
intro 18163
dne 18164
mp 17654 18159 18165
intro 18166
mp 18068 18167 2897
mp 18122 2897 18168
intro 18169
gen 18170
mp 18070 2897 18171
intro 18172
dne 18173
mp 18098 2897 18174
intro 18175
gen 18176
mp 18073 18074 18177
intro 18178
dne 18179
intro 18180
mp 1635 18181 18010
intro 18182
mp 1754 18183 18018
intro 18184
mp 1757 18185 18026
intro 18186
mp 1179 18187 18031
intro 18188
mp 1760 18189 2897
mp 18066 2897 18190
intro 18191
gen 18192
mp 1762 2897 18193
intro 18194
dne 18195
mp 15249 2897 18196
intro 18197
gen 18198
mp 1765 2897 18199
intro 18200
dne 18201
intro 18202
intro 18203
gen 18204
gen 18205
gen 18206
gen 18207
mp 1830 18054 18208
intro 18209
* 328 1203
s 18211
= 7 18212
imp 18213 89
all 18214
imp 18215 89
* 1 18212
+ 18217 5
= 1646 18218
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 18216 18223
imp 18224 89
imp 18225 89
all 18226
imp 1688 89
all 18228
imp 18229 89
= 2059 1191
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
imp 1189 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
all 18240
spec 1344 987 2897
spec 18241 633 18242
spec 18230 5 18243
= 179 18212
imp 18245 89
all 18246
imp 18247 89
+ 18217 17
= 1646 18249
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
imp 18248 18254
imp 18255 89
* 365 1646
s 18257
= 7 18258
imp 18259 89
all 18260
imp 18261 89
* 1 18258
+ 18263 5
= 1679 18264
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
imp 18262 18269
imp 18270 89
* 365 987
s 18272
= 179 18273
imp 18274 89
all 18275
imp 18276 89
* 1 18273
+ 18278 17
= 1203 18279
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
imp 18277 18284
imp 18285 89
= 7 18273
imp 18287 89
all 18288
imp 18289 89
+ 18278 5
= 1203 18291
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 18290 18296
imp 18297 89
imp 18298 114
imp 18286 18299
* 634 1203
s 18301
= 179 18302
imp 18303 89
all 18304
imp 18305 89
* 1 18302
+ 18307 17
= 1646 18308
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 18306 18313
imp 18314 89
= 7 18302
imp 18316 89
all 18317
imp 18318 89
+ 18307 5
= 1646 18320
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
imp 18319 18325
imp 18326 89
imp 18327 114
imp 18315 18328
all 18329
* 328 1646
s 18331
= 179 18332
imp 18333 89
all 18334
imp 18335 89
* 1 18332
+ 18337 17
= 1679 18338
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
imp 18336 18343
imp 18344 89
= 7 18332
imp 18346 89
all 18347
imp 18348 89
+ 18337 5
= 1679 18350
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 18349 18355
imp 18356 89
imp 18357 114
imp 18345 18358
all 18359
all 18360
= 2059 1454
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
imp 1452 18366
imp 18367 89
= 2059 1574
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
imp 1573 18373
imp 18374 89
imp 18375 114
imp 18368 18376
all 18377
all 18378
all 18379
spec 1587 633 2897
spec 18380 137 18381
spec 18361 17 18382
spec 18330 1 18383
spec 18300 5 18384
imp 18271 18298
imp 13832 18386
imp 1639 16696
all 18388
spec 18389 17 2897
spec 18387 1 18390
mp 13195 18391 2897
mp 18225 18392 2897
mp 7774 18385 18393
mp 7964 18394 2897
subst 18271 1 5 18395 2897
mp 18256 2897 18396
intro 18397
gen 18398
mp 18227 18244 18399
intro 18400
dne 18401
intro 18402
intro 18403
intro 18404
gen 18405
gen 18406
gen 18407
gen 18408
gen 18409
gen 18410
gen 18411
mp 1709 18210 18412
intro 18413
imp 1368 252
imp 429 18415
all 18416
+ 6250 1
= 18418 5
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
imp 18417 18423
imp 18424 89
imp 18425 89
imp 429 18426
imp 18427 89
imp 18428 89
all 18429
+ 987 122
+ 18431 1
= 18432 5
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 1314 18437
imp 18438 89
imp 18439 89
imp 429 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
spec 1324 123 2897
spec 18445 5 18446
imp 1688 1198
imp 2056 18448
all 18449
all 18450
imp 18451 89
imp 2193 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
imp 1655 1607
imp 1639 18461
all 18462
all 18463
imp 18464 89
all 18465
imp 13810 252
imp 429 18467
all 18468
imp 1688 1607
imp 2056 18470
all 18471
all 18472
imp 18473 89
all 18474
imp 18475 89
imp 9887 18476
imp 18469 18477
imp 429 18478
= 7816 5
imp 18480 89
all 18481
imp 18482 89
imp 16695 1607
imp 961 18484
all 18485
all 18486
imp 18487 89
all 18488
imp 18489 89
imp 18483 18490
imp 1314 18491
imp 429 18492
all 18493
= 3216 1503
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 1501 18499
imp 18500 89
imp 18501 1607
imp 961 18502
all 18503
all 18504
imp 18505 89
all 18506
imp 18507 89
imp 7829 18508
imp 1314 18509
imp 429 18510
all 18511
all 18512
spec 1620 137 2897
spec 18513 122 18514
spec 18494 17 18515
spec 18479 1 18516
mp 429 18517 2897
mp 18417 18518 2897
= 6642 6250
imp 18520 89
all 18521
imp 18522 89
= 9683 18431
imp 18524 89
all 18525
imp 18526 89
imp 18436 9887
imp 18527 18528
= 7816 17
imp 18530 89
all 18531
imp 18532 89
imp 118 18483
imp 18533 18534
all 18535
spec 135 137 2897
spec 18536 6563 18537
spec 18529 1 18538
= 6563 6563
spec 18521 5 2897
refl 6563
law 18542
mp 18540 18541 18543
intro 18544
mp 18523 18539 18545
mp 18422 18546 2897
mp 9876 18519 18547
imp 16695 1198
imp 2423 18549
all 18550
all 18551
imp 18552 89
imp 3194 18553
imp 18554 89
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
* 634 122
s 18562
= 366 18563
imp 18564 89
all 18565
imp 18566 89
* 1 18563
+ 18568 137
= 5 18569
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
imp 18567 18574
imp 18575 89
= 137 16331
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 16329 18581
imp 18582 89
= 122 16331
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 16329 18588
imp 18589 89
imp 18583 18590
imp 2056 18591
all 18592
all 18593
imp 18594 89
imp 18576 18595
imp 18596 89
imp 18597 89
all 18598
imp 13810 235
imp 429 18600
all 18601
= 8 987
imp 18603 89
all 18604
imp 18605 89
imp 18606 1485
imp 429 18607
all 18608
* 1226 137
s 18610
= 179 18611
imp 18612 89
all 18613
imp 18614 89
* 1 18611
+ 18616 17
= 5 18617
imp 18618 89
all 18619
imp 18620 89
imp 18621 89
imp 18615 18622
imp 18623 89
= 633 1503
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
imp 1501 18629
imp 18630 89
imp 18631 1517
imp 2423 18632
all 18633
all 18634
imp 18635 89
imp 18624 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 1311 18641
imp 18609 18642
imp 562 18643
imp 1311 1372
imp 429 18645
all 18646
= 5 7957
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
imp 7956 18652
imp 18653 89
= 987 1648
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
imp 1645 18659
imp 18660 89
= 122 1648
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
imp 1645 18666
imp 18667 89
imp 18661 18668
imp 961 18669
all 18670
all 18671
imp 18672 89
imp 18654 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 1368 18678
imp 18647 18679
imp 1364 18680
all 18681
spec 1533 1 2897
spec 1532 5 18683
spec 18682 122 18684
spec 18644 17 18685
mp 374 18686 2897
mp 18602 18687 2897
= 18432 17
imp 18689 89
all 18690
imp 18691 89
= 123 18431
imp 18693 89
all 18694
imp 18695 89
+ 1203 137
= 138 18697
imp 18698 89
all 18699
imp 18700 89
+ 18697 1
= 18702 5
imp 18703 89
all 18704
imp 18705 89
imp 18706 1592
imp 18701 18707
spec 13267 6250 13268
spec 18708 5 18709
+ 17 633
= 18711 6250
spec 18694 633 2897
spec 5703 633 5704
mp 18712 18713 18714
intro 18715
mp 18696 18710 18716
mp 18692 18717 2897
mp 127 18688 18718
imp 16718 1198
imp 3213 18720
all 18721
all 18722
imp 18723 89
imp 3944 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
spec 18730 1 2897
imp 1688 18590
imp 2056 18734
all 18735
all 18736
imp 18737 89
imp 18576 18738
imp 18739 89
spec 18556 17 2897
mp 18576 2897 2897
= 633 16619
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 16617 18747
imp 18748 89
= 137 16619
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
imp 16617 18754
imp 18755 89
imp 18749 18756
imp 7824 18757
= 633 1648
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 1645 18763
imp 18764 89
imp 18661 18765
imp 3213 18766
all 18767
spec 18768 5 2897
spec 18758 1 18769
mp 2056 18770 2897
* 328 1679
s 18772
= 7 18773
imp 18774 89
all 18775
imp 18776 89
* 1 18773
+ 18778 5
= 2059 18779
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
imp 18777 18784
imp 18785 89
imp 18786 18749
imp 7824 18787
imp 16718 18661
imp 3213 18789
all 18790
spec 18791 5 2897
spec 18788 1 18792
mp 2056 18793 2897
mp 1688 18794 2897
mp 18583 18771 18795
intro 18796
intro 18797
gen 18798
gen 18799
mp 18737 18742 18800
intro 18801
mp 18740 18741 18802
intro 18803
mp 18558 18733 18804
intro 18805
intro 18806
mp 18594 2897 2897
intro 18808
intro 18809
mp 18596 2897 18810
intro 18811
dne 18812
mp 18594 18807 18813
intro 18814
intro 18742
intro 18816
mp 18596 2897 18817
intro 18818
dne 18819
mp 18576 18815 18820
intro 18821
mp 18597 18822 2897
mp 18732 2897 18823
intro 18824
gen 18825
mp 18599 18719 18826
intro 18827
dne 18828
mp 18561 2897 18829
intro 18830
gen 18831
mp 18466 18548 18832
intro 18833
dne 18834
intro 18835
mp 18422 2897 2897
intro 18837
intro 18838
mp 18424 2897 18839
intro 18840
dne 18841
mp 18422 18836 18842
intro 18843
mp 18417 2897 2897
intro 18845
intro 18846
mp 18424 2897 18847
intro 18848
dne 18849
mp 18417 18844 18850
intro 18851
mp 18425 2897 2897
intro 18853
intro 18854
mp 18427 2897 18855
intro 18856
dne 18857
mp 18425 18852 18858
intro 18859
mp 429 2897 2897
intro 18861
intro 18862
mp 18427 2897 18863
intro 18864
dne 18865
mp 429 18860 18866
intro 18867
mp 18428 18868 2897
mp 18460 2897 18869
intro 18870
gen 18871
mp 18430 18447 18872
intro 18873
dne 18874
gen 18875
gen 18876
gen 18877
gen 18878
mp 1672 18414 18879
intro 18880
imp 1655 18590
imp 13017 18882
all 18883
all 18884
imp 18885 89
all 18886
imp 18887 89
imp 1311 18888
all 18889
spec 18889 5 2897
spec 102 5 2897
mp 12929 18891 18892
intro 18893
= 179 365
imp 18895 89
all 18896
imp 18897 89
imp 18898 18882
all 18899
all 18900
imp 18901 89
all 18902
imp 18903 89
imp 542 18904
imp 18889 18905
all 18906
imp 1183 1608
all 18908
all 18909
imp 18910 89
all 18911
imp 18912 89
imp 13068 18913
ind 18889
= 0 1191
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 1189 18920
imp 18921 89
imp 16338 18922
imp 1183 18923
all 18924
all 18925
spec 18911 0 2897
mp 18926 18927 17337
intro 18928
intro 18929
mp 18914 18915 18930
mp 1311 2897 2897
= 179 634
imp 18933 89
all 18934
imp 18935 89
imp 1688 1517
imp 18936 18937
all 18938
all 18939
imp 18940 89
all 18941
imp 18942 89
imp 16626 89
all 18944
imp 1655 89
all 18946
imp 18947 89
= 1679 1191
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
imp 1189 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
all 18958
spec 1344 633 2897
spec 18959 137 18960
spec 18948 5 18961
imp 16695 18668
imp 1793 18963
all 18964
all 18965
imp 18966 89
all 18967
imp 18968 89
* 365 633
s 18970
= 179 18971
imp 18972 89
all 18973
imp 18974 89
* 1 18971
+ 18976 17
= 5 18977
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 18975 18982
imp 18983 89
imp 18765 18668
imp 1639 18985
all 18986
all 18987
imp 18988 89
imp 18984 18989
imp 18990 89
imp 18991 89
all 18992
imp 13810 3455
imp 429 18994
all 18995
* 634 987
s 18997
= 179 18998
imp 18999 89
all 19000
imp 19001 89
* 1 18998
+ 19003 17
= 5 19004
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
imp 19002 19009
imp 19010 89
= 987 1681
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
imp 1678 19016
imp 19017 89
= 122 1681
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
imp 1678 19023
imp 19024 89
imp 19018 19025
imp 2056 19026
all 19027
all 19028
imp 19029 89
imp 19011 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 13810 19035
imp 18996 19036
imp 957 19037
imp 1311 2826
imp 429 19039
all 19040
= 5 18249
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 18248 19046
imp 19047 89
= 1203 16688
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 16686 19053
imp 19054 89
= 122 16688
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
imp 16686 19060
imp 19061 89
imp 19055 19062
imp 961 19063
all 19064
all 19065
imp 19066 89
imp 19048 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 18606 19072
imp 19041 19073
imp 2136 19074
all 19075
= 1646 1503
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
imp 1501 19081
imp 19082 89
imp 19083 1517
imp 961 19084
all 19085
all 19086
imp 19087 89
imp 1495 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 1311 19093
imp 1488 19094
imp 562 19095
all 19096
all 19097
spec 1533 5 2897
spec 19098 122 19099
spec 19076 17 19100
spec 19038 1 19101
mp 1364 19102 2897
= 8 1203
imp 19104 89
all 19105
imp 19106 89
imp 19107 3455
imp 429 19108
spec 19109 1 2897
mp 429 19110 2897
imp 9876 118
imp 12792 19112
spec 135 1 2897
spec 134 122 19114
spec 19113 633 19115
mp 1368 19116 2897
mp 13219 19117 2897
mp 18606 19111 19118
intro 19119
intro 19120
gen 19121
mp 1375 19103 19122
= 7816 137
imp 19124 89
all 19125
imp 19126 89
imp 7829 118
imp 16835 19128
spec 134 987 19114
spec 19129 122 19130
* 365 1203
s 19132
= 7 19133
imp 19134 89
all 19135
imp 19136 89
* 1 19133
+ 19138 5
= 1646 19139
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
imp 19137 19144
imp 19145 89
= 8 1646
imp 19147 89
all 19148
imp 19149 89
imp 19146 19150
= 8 1679
imp 19152 89
all 19153
imp 19154 89
imp 1688 19155
all 19156
= 8 2059
imp 19158 89
all 19159
imp 19160 89
imp 18237 19161
all 19162
all 19163
spec 1538 987 2897
spec 19164 633 19165
spec 19157 17 19166
spec 19151 1 19167
mp 16626 19168 2897
mp 19107 19131 19169
mp 19127 19170 2897
mp 1368 19123 19171
imp 16718 19025
imp 2216 19173
all 19174
all 19175
imp 19176 89
all 19177
imp 19178 89
spec 19177 1 2897
imp 8334 89
= 463 1203
imp 19182 89
all 19183
imp 19184 89
= 987 18350
imp 19186 89
all 19187
imp 19188 89
imp 19189 89
imp 18349 19190
imp 19191 89
= 137 18350
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
imp 18349 19197
imp 19198 89
imp 19192 19199
imp 19185 19200
= 633 16688
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
imp 16686 19206
imp 19207 89
imp 19055 19208
imp 2423 19209
all 19210
spec 19211 5 2897
spec 19201 1 19212
mp 1639 19213 2897
* 328 2059
s 19215
= 7 19216
imp 19217 89
all 19218
imp 19219 89
* 1 19216
+ 19221 5
= 3216 19222
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
imp 19220 19227
imp 19228 89
imp 19229 19192
imp 19185 19230
imp 16742 19055
imp 2423 19232
all 19233
spec 19234 5 2897
spec 19231 1 19235
mp 1639 19236 2897
mp 16695 19237 2897
mp 18765 19214 19238
intro 19239
spec 16837 633 16838
spec 16844 633 16845
mp 1793 19242 2897
mp 12831 19241 19243
mp 19181 19244 2897
mp 1639 19240 19245
mp 18668 2897 19246
intro 19247
* 6 1646
s 19249
= 179 19250
imp 19251 89
all 19252
imp 19253 89
* 1 19250
+ 19255 17
= 137 19256
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 19254 19261
imp 19262 89
subst 238 5 633 2897 5523
* 1226 1679
s 19265
= 7 19266
imp 19267 89
all 19268
imp 19269 89
* 1 19266
+ 19271 5
= 2059 19272
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
imp 19270 19277
imp 19278 89
* 2003 1646
s 19280
= 7 19281
imp 19282 89
all 19283
imp 19284 89
* 1 19281
+ 19286 5
= 137 19287
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 19285 19292
imp 19293 89
= 366 19266
imp 19295 89
all 19296
imp 19297 89
+ 19271 137
= 2059 19299
imp 19300 89
all 19301
imp 19302 89
imp 19303 89
imp 19298 19304
imp 19305 89
* 2003 2059
s 19307
= 2154 19308
imp 19309 89
all 19310
imp 19311 89
* 1 19308
+ 19313 633
= 3216 19314
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
imp 19312 19319
imp 19320 89
= 7 19308
imp 19322 89
all 19323
imp 19324 89
+ 19313 5
= 3216 19326
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
imp 19325 19331
imp 19332 89
imp 19333 4949
imp 19321 19334
* 1733 3216
s 19336
= 179 19337
imp 19338 89
all 19339
imp 19340 89
* 1 19337
+ 19342 17
= 3325 19343
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
imp 19341 19348
imp 19349 89
= 7 19337
imp 19351 89
all 19352
imp 19353 89
+ 19342 5
= 3325 19355
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 19354 19360
imp 19361 89
imp 19362 114
imp 19350 19363
all 19364
* 328 3325
s 19366
= 179 19367
imp 19368 89
all 19369
imp 19370 89
* 1 19367
+ 19372 17
= 4118 19373
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 19371 19378
imp 19379 89
= 7 19367
imp 19381 89
all 19382
imp 19383 89
+ 19372 5
= 4118 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
imp 19384 19390
imp 19391 89
imp 19392 114
imp 19380 19393
all 19394
all 19395
= 4235 1454
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
imp 1452 19401
imp 19402 89
= 4235 1574
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
imp 1573 19408
imp 19409 89
imp 19410 114
imp 19403 19411
all 19412
all 19413
all 19414
spec 1587 1679 2897
spec 19415 1646 19416
spec 19396 633 19417
spec 19365 122 19418
spec 19335 1 19419
mp 19306 19420 2897
mp 19279 19421 2897
subst 19294 122 1 19422 2897
intro 19423
* 6 2059
s 19425
= 179 19426
imp 19427 89
all 19428
imp 19429 89
* 1 19426
+ 19431 17
= 3216 19432
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
imp 19430 19437
imp 19438 89
subst 2827 633 5 19264 5260
subst 19439 5 633 19440 2897
mp 19279 19424 19441
subst 19263 633 5 19264 19442
mp 18668 2897 19443
intro 19444
mp 19181 19248 19445
intro 19446
dne 19447
intro 19448
intro 19449
gen 19450
gen 19451
mp 18966 19180 19452
intro 19453
intro 19454
mp 18988 2897 2897
intro 19456
intro 19457
mp 18990 2897 19458
intro 19459
dne 19460
mp 18988 19455 19461
intro 19462
mp 18984 2897 2897
intro 19464
intro 19465
mp 18990 2897 19466
intro 19467
dne 19468
mp 18984 19463 19469
intro 19470
mp 18991 19471 2897
mp 19179 2897 19472
intro 19473
gen 19474
mp 18993 19172 19475
intro 19476
dne 19477
mp 18969 2897 19478
intro 19479
gen 19480
mp 18945 18962 19481
intro 19482
dne 19483
mp 18943 2897 19484
intro 19485
gen 19486
mp 18887 18932 19487
intro 19488
dne 19489
intro 19490
= 25 178
imp 19492 89
all 19493
imp 19494 89
imp 196 118
imp 19495 19496
spec 134 203 19114
spec 19497 17 19498
spec 112 1 2897
mp 112 19499 19500
mp 542 19501 2897
mp 1311 19491 19502
intro 19503
intro 19504
gen 19505
mp 18907 18931 19506
mp 18890 18894 19507
intro 19508
intro 19509
intro 19510
gen 19511
gen 19512
gen 19513
gen 19514
mp 1621 18881 19515
intro 19516
+ 1462 5
= 19518 633
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
imp 1573 19523
imp 19524 89
+ 1462 17
= 19526 633
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
imp 1452 19531
imp 19532 89
= 463 18971
imp 19534 89
all 19535
imp 19536 89
* 18971 1
+ 19538 122
= 19539 987
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
imp 19537 19544
imp 19545 89
= 7 18971
imp 19547 89
all 19548
imp 19549 89
+ 19538 5
= 19551 987
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
imp 19550 19556
imp 19557 89
imp 19558 675
imp 19546 19559
* 18998 1
+ 19561 17
= 19562 1203
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
imp 19002 19567
imp 19568 89
= 7 18998
imp 19570 89
all 19571
imp 19572 89
+ 19561 5
= 19574 1203
imp 19575 89
all 19576
imp 19577 89
imp 19578 89
imp 19573 19579
imp 19580 89
imp 19581 114
imp 19569 19582
all 19583
= 1544 1646
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
imp 1543 19589
imp 19590 89
= 526 1646
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
imp 524 19596
imp 19597 89
imp 19598 114
imp 19591 19599
all 19600
all 19601
spec 1563 137 2897
spec 19602 1184 19603
spec 19584 5 19604
spec 19560 1 19605
+ 18976 5
= 987 19607
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
imp 19550 19612
imp 19613 89
imp 19614 19558
* 1497 1
+ 19616 5
= 19617 1203
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
imp 1501 19622
imp 19623 89
imp 1510 19624
all 19625
= 1646 1191
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
imp 1189 19631
imp 19632 89
= 1327 1646
imp 19634 89
all 19635
imp 19636 89
imp 19637 89
imp 1189 19638
imp 19639 89
imp 19633 19640
all 19641
all 19642
spec 1568 137 2897
spec 19643 122 19644
spec 19626 17 19645
spec 19615 5 19646
mp 1461 19647 2897
mp 19533 19606 19648
spec 19615 1 19646
mp 1581 19650 2897
mp 19525 19649 19651
intro 19652
intro 19653
gen 19654
gen 19655
gen 19656
gen 19657
gen 19658
mp 1588 19517 19659
intro 19660
mp 1189 2897 2897
intro 19662
intro 19663
mp 1197 2897 19664
intro 19665
dne 19666
mp 1189 2897 19667
mp 1195 2897 2897
intro 19669
intro 19670
mp 1197 2897 19671
intro 19672
dne 19673
spec 19528 1 2897
* 1420 5
+ 19676 17
= 19677 1
subst 3456 137 1191 2897 9586
= 19677 42
= 1462 1453
spec 66 1185 2897
spec 19681 1 19682
refl 1327
law 19684
subst 19680 1326 1190 19683 19685
subst 19678 1191 137 19679 19686
mp 1328 19675 19687
intro 19688
mp 19530 2897 19689
intro 19690
gen 19691
mp 1194 19674 19692
intro 19693
dne 19694
mp 1331 19668 19695
intro 19696
intro 19697
gen 19698
gen 19699
gen 19700
gen 19701
mp 1569 19661 19702
intro 19703
imp 644 89
all 19705
+ 639 17
= 640 19707
= 6553 5702
= 137 122
imp 19709 19710
= 6643 13
= 633 5
imp 19712 19713
all 19714
spec 46 122 2897
spec 19715 17 19716
spec 19711 639 19717
+ 7589 137
= 19719 1
* 634 1
+ 19721 122
+ 7589 122
= 19722 19723
spec 13134 1 13135
= 463 634
imp 19726 89
all 19727
imp 19728 89
= 366 1226
imp 19730 89
all 19731
imp 19732 89
+ 2103 122
= 19734 987
+ 19721 137
= 19736 987
imp 19737 214
imp 19735 19738
imp 19733 19739
= 2154 2003
imp 19741 89
all 19742
imp 19743 89
+ 2427 137
= 19745 1203
* 1226 1
+ 19747 633
= 19748 1203
imp 19749 214
imp 19746 19750
imp 19744 19751
all 19752
= 1227 1733
imp 19754 89
all 19755
imp 19756 89
+ 3260 633
= 19758 1646
* 2003 1
+ 19760 17
= 19761 1646
imp 19762 214
imp 19759 19763
imp 19757 19764
all 19765
all 19766
= 366 2081
imp 19768 89
all 19769
imp 19770 89
+ 3975 122
= 19772 1679
* 1733 1
+ 19774 17
= 19775 1679
imp 19776 214
imp 19773 19777
imp 19771 19778
all 19779
all 19780
all 19781
= 640 2059
= 643 2059
imp 19784 214
imp 19783 19785
imp 638 19786
all 19787
all 19788
all 19789
all 19790
spec 652 633 2897
spec 19791 137 19792
spec 19782 17 19793
spec 19767 122 19794
spec 19753 1 19795
spec 19740 5 19796
mp 19729 19797 2897
mp 644 19798 2897
mp 641 19799 2897
mp 118 19725 19800
= 2154 1226
imp 19802 89
all 19803
imp 19804 89
= 19719 987
= 19722 987
imp 19807 1311
imp 19806 19808
imp 19805 19809
= 1227 2003
imp 19811 89
all 19812
imp 19813 89
+ 2427 633
= 19815 1203
+ 19747 137
= 19817 1203
imp 19818 214
imp 19816 19819
imp 19814 19820
all 19821
= 2004 1733
imp 19823 89
all 19824
imp 19825 89
+ 3260 987
= 19827 1646
imp 19828 19763
imp 19826 19829
all 19830
all 19831
spec 19782 122 19793
spec 19832 17 19833
spec 19822 5 19834
spec 19810 1 19835
mp 638 19836 2897
mp 641 19837 2897
mp 644 19838 2897
mp 214 19801 19839
subst 238 5 1 19840 5523
subst 253 1 5 19841 5353
refl 19707
law 19843
subst 19724 5 1 19842 19844
= 1 19734
refl 643
law 19847
subst 19846 643 633 2897 19848
subst 4914 643 19707 19845 19849
subst 19720 633 19707 19850 2897
mp 19708 19718 19851
mp 15608 2897 19852
intro 19853
gen 19854
mp 19706 2897 19855
intro 19856
dne 19857
mp 37 2897 19858
intro 19859
gen 19860
mp 1547 2897 19861
intro 19862
dne 19863
intro 19864
mp 1555 2897 2897
intro 19866
intro 19867
mp 1557 2897 19868
intro 19869
dne 19870
mp 1555 19865 19871
intro 19872
mp 524 2897 2897
intro 19874
intro 19875
mp 1557 2897 19876
intro 19877
dne 19878
mp 524 19873 19879
intro 19880
mp 1558 19881 2897
intro 19882
mp 1548 2897 2897
intro 19884
intro 19885
mp 1550 2897 19886
intro 19887
dne 19888
mp 1548 19883 19889
intro 19890
mp 1543 2897 2897
intro 19892
intro 19893
mp 1550 2897 19894
intro 19895
dne 19896
mp 1543 19891 19897
intro 19898
mp 1551 19899 2897
intro 19900
intro 19901
gen 19902
gen 19903
gen 19904
gen 19905
mp 1564 19704 19906
intro 19907
+ 5 1190
= 19909 137
spec 12790 1190 2897
* 5 1420
+ 17 19912
= 19913 1
spec 14436 1190 14437
subst 19914 1191 137 19679 19915
mp 19910 19911 19916
intro 19917
mp 12792 2897 19918
intro 19919
gen 19920
mp 1194 19674 19921
intro 19922
dne 19923
intro 19924
gen 19925
gen 19926
gen 19927
gen 19928
mp 1539 19908 19929
intro 19930
* 6 633
s 19932
* 19933 1
* 18971 17
s 19935
= 19934 19936
imp 19937 89
all 19938
imp 19939 89
imp 566 19940
all 19941
imp 19942 89
all 19943
imp 214 1372
imp 429 19945
all 19946
* 6 987
s 19948
* 19949 1
* 16613 17
s 19951
= 19950 19952
imp 19953 89
all 19954
imp 19955 89
imp 542 19956
all 19957
imp 19958 89
all 19959
imp 19960 89
imp 19947 19961
imp 1364 19962
spec 1434 17 2897
spec 19963 5 19964
mp 562 19965 2897
mp 1488 19966 2897
+ 18976 122
= 5 19968
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 19537 19973
imp 19974 89
imp 1655 18668
imp 1639 19976
all 19977
all 19978
imp 19979 89
imp 19975 19980
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
s 19676
* 1419 633
+ 19987 17
* 19986 19988
+ 633 19989
= 19990 1454
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
imp 1452 19995
imp 19996 89
* 18998 122
s 19998
* 18997 1203
+ 20000 137
* 19999 20001
+ 1203 20002
= 20003 1503
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
imp 1501 20008
imp 20009 89
imp 1510 20010
imp 961 20011
all 20012
all 20013
imp 20014 89
imp 19997 20015
imp 20016 89
s 1326
* 1184 137
+ 20019 5
* 20018 20020
+ 137 20021
spec 19983 20022 2897
= 25 1419
imp 20024 89
all 20025
imp 20026 89
imp 131 16843
spec 185 5 2897
spec 20028 1184 20029
= 138 1419
imp 20031 89
all 20032
imp 20033 89
imp 9876 131
imp 13215 20035
spec 12922 122 12923
spec 20036 1184 20037
mp 2320 20038 2897
+ 14339 1
= 20040 1419
imp 20041 89
all 20042
imp 20043 89
= 138 14339
imp 20045 89
all 20046
imp 20047 89
* 51 633
= 6642 20049
imp 20050 89
all 20051
imp 20052 89
+ 20049 1
= 20054 5
imp 20055 89
all 20056
imp 20057 89
imp 20058 9876
imp 20053 20059
spec 9890 5750 9891
spec 20060 1184 20061
= 122 5750
spec 9895 5750 9896
= 1 14339
refl 5750
law 20066
subst 20065 5750 122 5751 20067
mp 20063 20064 20068
mp 20048 20062 20069
= 279 328
imp 20071 89
all 20072
imp 20073 89
= 279 365
imp 20075 89
all 20076
imp 20077 89
= 20054 639
imp 20079 89
all 20080
imp 20081 89
imp 9876 20082
imp 20078 20083
= 279 634
imp 20085 89
all 20086
imp 20087 89
+ 5763 1
= 20089 2103
imp 20090 89
all 20091
imp 20092 89
imp 118 20093
imp 20088 20094
all 20095
= 20089 158
imp 20097 89
all 20098
imp 20099 89
imp 118 20100
imp 562 20101
all 20102
all 20103
spec 167 51 2897
spec 20104 178 20105
spec 20096 122 20106
spec 20084 122 20107
spec 519 17 2897
mp 20074 20108 20109
spec 102 122 2897
mp 12776 20110 20111
mp 20044 20070 20112
mp 20034 20039 20113
mp 20027 20030 20114
mp 1452 2897 20115
* 1 20020
+ 20117 137
* 20118 1185
+ 20119 5
= 20022 20120
spec 19992 20118 2897
s 1462
* 20123 19988
+ 633 20124
* 1 19988
+ 20126 633
* 20127 1420
+ 20128 17
= 20125 20129
s 19538
* 18970 987
+ 20132 5
* 20131 20133
+ 987 20134
* 1 20133
+ 20136 987
* 20137 18971
+ 20138 5
= 20135 20139
all 20140
s 19561
* 18997 17
+ 20143 5
* 20142 20144
+ 17 20145
* 1 20144
+ 20147 17
* 20148 18998
+ 20149 5
= 20146 20150
all 20151
all 20152
spec 1447 1184 2897
spec 20153 137 20154
spec 20141 5 20155
spec 20130 1 20156
mp 20121 20122 20157
intro 20158
mp 19994 20116 20159
intro 20160
mp 19997 2897 20161
= 19616 20002
imp 20163 89
all 20164
imp 20165 89
* 18212 1
= 20167 5
imp 20168 89
all 20169
imp 20170 89
+ 1646 5
= 20172 18249
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
imp 18248 20177
imp 20178 89
imp 20171 20179
imp 18256 20180
+ 20132 122
* 19936 20182
= 179 18258
imp 20184 89
all 20185
imp 20186 89
+ 18263 17
= 1679 20188
imp 20189 89
all 20190
imp 20191 89
imp 20192 89
imp 20187 20193
imp 20194 89
* 18258 1
= 20196 5
imp 20197 89
all 20198
imp 20199 89
+ 1679 5
= 20201 20188
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
imp 20187 20206
imp 20207 89
imp 20200 20208
imp 20195 20209
all 20210
= 179 18773
imp 20212 89
all 20213
imp 20214 89
+ 18778 17
= 2059 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20215 20221
imp 20222 89
* 18773 1
= 20224 5
imp 20225 89
all 20226
imp 20227 89
+ 2059 5
= 20229 20216
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20215 20234
imp 20235 89
imp 20228 20236
imp 20223 20237
all 20238
all 20239
= 3216 1454
imp 20241 89
all 20242
imp 20243 89
imp 20244 89
imp 1452 20245
imp 20246 89
+ 3216 5
= 20248 1454
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
imp 1452 20253
imp 20254 89
imp 1466 20255
imp 20247 20256
all 20257
all 20258
all 20259
spec 1480 987 2897
spec 20260 633 20261
spec 20240 5 20262
spec 20211 1 20263
spec 20181 20183 20264
mp 1510 20265 2897
= 19616 19999
imp 20267 89
all 20268
imp 20269 89
* 1226 1203
s 20271
* 20272 137
s 20273
= 20167 20274
imp 20275 89
all 20276
imp 20277 89
* 20274 5
= 20167 20279
imp 20280 89
all 20281
imp 20282 89
imp 20278 20283
= 20196 17
imp 20285 89
all 20286
imp 20287 89
= 20196 69
imp 20289 89
all 20290
imp 20291 89
imp 20288 20292
all 20293
spec 1306 19933 2897
spec 20294 19936 20295
spec 20284 20182 20296
* 6 1203
s 20298
* 20299 1
= 20300 20274
imp 20301 89
all 20302
imp 20303 89
imp 2140 20304
spec 20305 5 2897
mp 961 20306 2897
mp 20270 20297 20307
mp 20166 20266 20308
intro 20309
intro 20310
gen 20311
gen 20312
mp 20014 20162 20313
intro 20314
mp 20017 20023 20315
intro 20316
mp 19985 2897 20317
intro 20318
gen 20319
mp 19944 19967 20320
intro 20321
dne 20322
intro 20323
intro 20324
intro 20325
gen 20326
gen 20327
gen 20328
gen 20329
mp 1534 19931 20330
intro 20331
mp 1452 2897 2897
intro 20333
intro 20334
mp 1460 2897 20335
intro 20336
dne 20337
mp 1452 2897 20338
mp 1458 2897 2897
intro 20340
intro 20341
mp 1460 2897 20342
intro 20343
dne 20344
+ 987 17
= 20346 19968
imp 20347 89
all 20348
imp 20349 89
= 19538 17
imp 20351 89
all 20352
+ 1203 122
+ 19003 137
= 20354 20355
imp 20356 89
all 20357
imp 20358 89
* 8 18971
+ 20360 122
= 20346 20361
spec 20357 8 2897
* 18 18998
+ 20364 137
= 5702 20365
* 5 18971
+ 20367 122
refl 987
law 20369
subst 3531 987 20368 2897 20370
* 17 18998
+ 20372 137
+ 20373 1
= 20374 20365
* 18998 5
= 1 20376
refl 19538
law 20378
subst 20377 19538 17 2897 20379
subst 595 17 19538 20380 5867
+ 20373 20376
= 20382 1
* 137 633
* 1 20384
* 5 20384
+ 1879 122
+ 20386 20387
+ 5 20388
+ 5490 20389
+ 20385 20390
+ 1 20391
= 1 20365
= 20365 1
+ 20386 1879
+ 5 20395
+ 5490 20396
+ 20385 20397
+ 1 20398
+ 20399 122
* 633 987
* 5 20401
* 17 20401
+ 20403 6634
+ 17 20404
+ 2601 20405
+ 20402 20406
+ 5 20407
+ 20408 137
= 20409 1
+ 20398 122
+ 1 20411
+ 20407 137
+ 5 20413
= 20414 8
= 20413 1
+ 20397 122
+ 20385 20417
+ 20406 137
+ 20402 20419
+ 20402 1
= 20420 20421
= 20419 1
+ 20396 122
+ 5490 20424
+ 20405 137
+ 2601 20426
= 20427 6537
= 20426 1
+ 20395 122
+ 5 20430
+ 20404 137
+ 17 20432
= 20433 25
+ 20404 1
+ 20403 6640
= 20435 20436
* 987 1203
* 122 20438
+ 20439 5
+ 20440 1
+ 20439 8
= 20441 20442
all 20443
spec 23 20386 2897
spec 20444 1879 20445
spec 20437 122 20446
refl 20431
law 20448
subst 20434 20430 20388 20447 20449
+ 20405 1
+ 17 20435
= 20451 20452
= 169 9988
all 20454
spec 23 5 2897
spec 20455 20395 20456
spec 20453 122 20457
subst 20429 20431 20389 20450 20458
refl 20425
law 20460
subst 20428 20424 20389 20459 20461
+ 20406 1
+ 2601 20451
= 20463 20464
spec 6608 20396 6609
spec 20465 122 20466
subst 20423 20425 20390 20462 20467
refl 20418
law 20469
subst 20422 20417 20390 20468 20470
+ 20407 1
+ 20402 20463
= 20472 20473
* 17 20438
+ 20475 5
+ 20476 1
+ 20475 8
= 20477 20478
all 20479
spec 23 20385 2897
spec 20480 20397 20481
spec 20474 122 20482
subst 20416 20418 20391 20471 20483
refl 20412
law 20485
subst 20415 20411 20391 20484 20486
+ 20408 1
+ 5 20472
= 20488 20489
spec 22 20398 13916
spec 20490 122 20491
subst 20410 20412 20392 20487 20492
= 20365 6553
= 20364 1
+ 20384 633
+ 51 20496
* 13 20497
+ 5 17
+ 20401 987
+ 51 20500
* 20499 20501
= 20502 1
+ 20385 5490
+ 1 20504
+ 20505 20396
+ 20402 2601
+ 5 20507
+ 20508 20405
= 20509 1
+ 20504 20396
+ 1 20511
+ 20507 20405
+ 5 20513
= 20514 8
+ 20507 1
+ 20402 6537
= 20516 20517
spec 20480 5490 20481
spec 20518 20396 20519
refl 20512
law 20521
subst 20515 20511 20398 20520 20522
+ 20508 1
+ 5 20516
= 20524 20525
spec 22 20504 13916
spec 20526 20396 20527
subst 20510 20512 20399 20523 20528
* 1 20497
* 5 20497
+ 20530 20531
* 5 20501
* 17 20501
+ 20533 20534
= 20535 1
+ 20505 20531
+ 20508 20534
= 20538 20524
= 20534 1
* 5 20496
+ 6054 20541
* 17 51
* 17 20500
+ 20543 20544
= 20545 1
+ 5 20541
+ 17 20544
= 20548 25
+ 20401 1
* 17 20550
+ 20403 70
= 20551 20552
* 122 8
+ 158 597
= 20554 20555
all 20556
spec 74 5 2897
spec 20557 20384 20558
spec 20553 633 20559
refl 20547
law 20561
subst 20549 20541 20395 20560 20562
+ 1 20544
= 20545 20564
spec 53 5 2897
refl 20542
law 20567
subst 20565 6054 5 20566 20568
subst 20546 20547 20396 20563 20569
* 17 279
+ 20543 70
= 20571 20572
spec 20557 51 20558
spec 20573 20496 20574
subst 20540 20542 20396 20570 20575
refl 20537
law 20577
subst 20539 20531 20396 20576 20578
+ 1 20534
= 20535 20580
= 20533 1
* 1 20496
+ 52 20583
* 5 20500
+ 6054 20585
= 20586 1
+ 1 20583
+ 5 20585
= 20589 8
* 5 20550
+ 20402 59
= 20591 20592
spec 73 20384 6064
spec 20593 633 20594
refl 20588
law 20596
subst 20590 20583 20504 20595 20597
+ 1 20585
= 20586 20599
refl 20584
law 20601
subst 20600 52 1 6057 20602
subst 20587 20588 20505 20598 20603
spec 6063 20496 6065
subst 20582 20584 20505 20604 20605
refl 20532
law 20607
subst 20581 20530 20505 20606 20608
subst 20536 20537 20506 20579 20609
* 20499 1
+ 59 70
= 20611 20612
spec 80 1 2897
spec 79 5 20614
spec 20613 20497 20615
subst 20503 20532 20506 20610 20616
subst 20503 20506 20399 20529 20617
* 13 18971
* 20499 18998
= 20620 20611
= 18998 1
+ 20496 51
+ 20500 51
= 20624 1
+ 51 633
+ 20384 20626
+ 20401 279
+ 51 20550
= 20628 20629
+ 20438 8
+ 20438 1
+ 5 20632
= 20631 20633
all 20634
spec 34 20384 2897
spec 20635 51 20636
spec 20630 633 20637
+ 633 51
+ 20384 20639
+ 987 51
+ 20401 20641
= 20642 20550
+ 1 987
= 9683 20644
spec 15 633 2897
spec 20645 51 20646
refl 20640
law 20648
subst 20643 20639 20626 20647 20649
+ 20500 1
+ 20401 9683
= 20651 20652
+ 20438 5
+ 20654 1
= 20655 20631
all 20656
spec 23 20384 2897
spec 20657 633 20658
spec 20653 51 20659
subst 20625 20640 20627 20650 20660
subst 20625 20627 20497 20638 20661
s 20496
= 1 20624
+ 20496 0
s 20665
+ 20500 0
s 20667
= 20668 203
add0 20496
law 20670
refl 20666
law 20672
subst 20669 20665 20496 20671 20673
addS 20496 0
law 20675
subst 20625 20666 20663 20674 20676
refl 20623
law 20678
subst 20664 20623 20663 20677 20679
= 18998 203
= 18997 1
+ 51 137
* 20683 633
* 20626 987
= 20685 1
+ 633 20384
spec 20645 20384 20646
+ 20049 20384
+ 5752 20401
+ 1 20401
= 20690 20691
spec 56 633 2897
refl 20689
law 20694
subst 20692 20049 633 20693 20695
* 20626 1
+ 55 824
= 20697 20698
spec 5916 137 5917
spec 20699 633 20700
subst 20686 20689 20687 20696 20701
subst 20686 20687 20496 20688 20702
= 18997 6574
= 634 1
spec 6644 51 6645
= 1 20639
= 20639 1
s 13798
+ 633 0
s 20710
= 20711 203
add0 137
law 20713
refl 20709
law 20715
subst 20712 13798 137 20714 20716
addS 137 0
law 20718
subst 20708 20709 365 20717 20719
refl 13907
law 20721
subst 20707 13907 365 20720 20722
subst 20705 13907 20683 20706 20723
refl 18970
law 20725
subst 20704 365 20683 20724 20726
subst 20682 20684 20496 20703 20727
refl 18971
law 20729
subst 20681 18970 20496 20728 20730
subst 20622 20663 20623 20680 20731
subst 20622 20623 20497 20662 20732
refl 20619
law 20734
subst 20621 18971 20497 20733 20735
= 20364 19003
spec 14436 1 14437
refl 20360
law 20739
subst 20737 8 13 20738 20740
subst 20495 20619 20498 20736 20741
subst 20495 20498 20399 20618 20742
refl 20361
law 20744
subst 20494 20360 20399 20743 20745
subst 20394 20400 20392 20493 20746
subst 20393 20361 20392 20747 20745
+ 20389 20505
+ 6634 137
+ 20403 20750
+ 17 20751
+ 20752 20508
= 20753 1
+ 5490 20388
+ 20385 20755
+ 1 20756
+ 5 20757
+ 2601 20751
+ 20402 20759
+ 5 20760
+ 17 20761
= 20762 1
+ 5 20756
+ 1 20764
+ 17 20760
+ 5 20766
= 20767 8
= 20766 1
+ 5 20755
+ 20385 20770
+ 17 20759
+ 20402 20772
= 20773 20421
+ 17 6537
+ 2601 25
= 20775 20776
spec 14386 5490 14387
spec 20777 20388 20778
refl 20771
law 20780
subst 20774 20770 20390 20779 20781
+ 17 20421
+ 20402 25
= 20783 20784
spec 14386 20385 14387
spec 20785 20755 20786
subst 20769 20771 20391 20782 20787
refl 20765
law 20789
subst 20768 20764 20391 20788 20790
spec 14386 1 14387
spec 32 20756 20792
subst 20763 20765 20392 20791 20793
+ 20388 20505
+ 5 20795
+ 20751 20508
+ 17 20797
= 20798 25
= 20797 1
+ 5490 20387
+ 20385 20801
+ 1 20802
+ 20386 20803
+ 2601 20750
+ 20402 20805
+ 5 20806
+ 20403 20807
= 20808 1
+ 20386 20802
+ 1 20810
+ 20403 20806
+ 5 20812
= 20813 8
= 20812 1
+ 20386 20801
+ 20385 20816
+ 20403 20805
+ 20402 20818
= 20819 20421
+ 20403 6537
+ 20403 1
+ 2601 20822
= 20821 20823
+ 20439 1
+ 5 20825
= 20442 20826
all 20827
spec 34 20386 2897
spec 20828 5490 20829
spec 20824 20387 20830
refl 20817
law 20832
subst 20820 20816 20755 20831 20833
+ 20403 20421
+ 20402 20822
= 20835 20836
spec 20828 20385 20829
spec 20837 20801 20838
subst 20815 20817 20756 20834 20839
refl 20811
law 20841
subst 20814 20810 20756 20840 20842
+ 20403 8
+ 5 20822
= 20844 20845
spec 20828 1 20829
spec 20846 20802 20847
subst 20809 20811 20757 20843 20848
+ 20387 20505
+ 20386 20850
+ 20750 20508
+ 20403 20852
= 20853 20822
= 20852 1
+ 20385 6535
+ 1 20856
+ 1879 20857
+ 20402 6591
+ 5 20859
+ 6634 20860
= 20861 1
+ 1879 20856
+ 1 20863
+ 6634 20859
+ 5 20865
= 20866 8
= 20865 1
+ 1879 6535
+ 20385 20869
+ 6634 6591
+ 20402 20871
= 20872 20421
+ 6634 6537
+ 2601 6640
= 20874 20875
+ 6653 1
+ 5 20877
= 6656 20878
all 20879
spec 34 1879 2897
spec 20880 5490 20881
spec 20876 122 20882
refl 20870
law 20884
subst 20873 20869 20801 20883 20885
+ 6634 20421
+ 20402 6640
= 20887 20888
spec 20880 20385 20881
spec 20889 6535 20890
subst 20868 20870 20802 20886 20891
refl 20864
law 20893
subst 20867 20863 20802 20892 20894
+ 6634 8
+ 5 6640
= 20896 20897
spec 20880 1 20881
spec 20898 20856 20899
subst 20862 20864 20803 20895 20900
+ 122 20505
+ 1879 20902
+ 137 20508
+ 6634 20904
= 20905 6640
= 20904 1
+ 122 20504
+ 1 20908
+ 137 20507
+ 5 20910
= 20911 8
= 20910 1
+ 20385 6548
+ 20402 6550
= 20915 20421
refl 20914
law 20917
subst 20916 6548 6535 6556 20918
+ 137 20421
+ 20402 138
= 20920 20921
spec 13893 20385 13894
spec 20922 5490 20923
subst 20913 20914 20856 20919 20924
refl 20909
law 20926
subst 20912 20908 20856 20925 20927
spec 13893 1 13894
spec 6543 20504 20929
subst 20907 20909 20857 20928 20930
refl 20903
law 20932
subst 20906 20902 20857 20931 20933
+ 20750 1
+ 6634 138
= 20935 20936
spec 6658 122 6659
spec 20937 20505 20938
subst 20855 20903 20858 20934 20939
subst 20855 20858 20803 20901 20940
refl 20851
law 20942
subst 20854 20850 20803 20941 20943
+ 20751 1
+ 20403 20935
= 20945 20946
spec 20444 20387 20445
spec 20947 20505 20948
subst 20800 20851 20804 20944 20949
subst 20800 20804 20757 20849 20950
refl 20796
law 20952
subst 20799 20795 20757 20951 20953
+ 20752 1
+ 17 20945
= 20955 20956
spec 20455 20388 20456
spec 20957 20505 20958
subst 20754 20796 20758 20954 20959
subst 20754 20758 20392 20794 20960
+ 20389 19538
+ 20752 20376
= 20963 20955
= 20376 1
* 20497 1
* 20501 5
= 20967 1
* 20496 1
+ 55 20969
* 20500 5
+ 1165 20971
= 20972 1
+ 1 20969
+ 5 20971
= 20975 8
= 20971 1
* 20384 1
+ 20978 824
* 20401 5
+ 20980 988
= 20981 1
+ 20385 824
+ 20402 988
= 20984 20421
refl 20983
law 20986
subst 20985 824 5490 6577 20987
= 20981 6581
= 20980 1
* 137 5490
* 633 2601
= 20992 1
* 5453 633
* 1879 1
* 5 824
= 20995 20996
spec 85 137 7336
spec 20997 633 20998
* 786 633
* 821 987
= 21001 6574
spec 7445 1 7446
refl 21000
law 21004
subst 21002 786 5453 21003 21005
= 1 21001
* 821 1
* 633 59
= 21008 21009
all 7348
spec 86 137 2897
spec 21011 1 21012
spec 21010 633 21013
subst 21007 21000 20991 21014 21005
subst 20993 21000 20994 21006 21015
subst 20993 20994 20385 20999 21016
* 137 824
* 633 988
= 21019 824
refl 21018
law 21021
subst 21020 824 5490 6577 21022
* 20401 1
* 633 990
= 21024 21025
spec 21011 633 21012
spec 21026 1 21027
subst 20990 21018 20991 21023 21028
subst 20990 20991 20385 21017 21029
refl 20979
law 21031
subst 20989 20978 20385 21030 21032
subst 20982 20983 20504 20988 21033
* 20500 1
+ 21024 990
= 21035 21036
* 20654 1
* 20438 1
+ 21039 59
= 21038 21040
all 21041
spec 80 20384 2897
spec 21042 633 21043
spec 21037 1 21044
subst 20977 20979 20504 21034 21045
refl 20974
law 21047
subst 20976 20969 20504 21046 21048
+ 1 20971
= 20972 21050
refl 20970
law 21052
subst 21051 55 1 5909 21053
subst 20973 20974 20505 21049 21054
* 20501 1
+ 55 21035
= 21056 21057
spec 5916 20496 5917
spec 21058 1 21059
subst 20968 20970 20505 21055 21060
= 20376 64
subst 21062 18971 20497 20733 20379
subst 20965 20966 20505 21061 21063
refl 20962
law 21065
subst 20964 19538 20505 21064 21066
+ 1 20376
= 20382 21068
= 20373 1
= 20373 6553
= 20372 1
= 20372 70
refl 20367
law 21074
subst 21073 18971 20497 20733 21075
subst 21072 20531 20396 20576 21076
refl 20368
law 21078
subst 21071 20367 20396 21077 21079
subst 21070 20424 20389 20459 21080
+ 20368 19538
refl 21082
law 21083
subst 21069 20368 20389 21081 21084
subst 20383 20962 20749 21067 21085
subst 20383 20749 20392 20961 21086
subst 20383 20392 20361 20748 21087
subst 20375 19538 17 20381 21088
subst 20366 20368 987 20371 21089
mp 20362 20363 21090
intro 21091
mp 20359 2897 21092
intro 21093
gen 21094
mp 20353 2897 21095
intro 21096
dne 21097
mp 20350 2897 21098
intro 21099
gen 21100
mp 1457 20345 21101
intro 21102
dne 21103
mp 1471 20339 21104
intro 21105
intro 21106
intro 21107
gen 21108
gen 21109
gen 21110
gen 21111
gen 21112
mp 1481 20332 21113
intro 21114
* 1622 659
+ 122 21116
= 21117 1
* 1 7320
* 1 7301
* 17 5591
* 1 21121
+ 17 7301
+ 5 21123
+ 21122 21124
+ 21120 21125
+ 21119 21126
+ 64 21127
* 5 659
+ 21129 122
* 21130 365
+ 21131 17
= 1 21132
= 21132 1
+ 21122 21123
+ 21120 21135
+ 21119 21136
+ 64 21137
+ 21138 5
* 5 7429
* 5 7308
* 137 137
* 122 21142
* 5 21143
+ 122 7308
+ 21144 21145
+ 21141 21146
+ 21140 21147
+ 7500 21148
+ 21149 17
= 21150 1
+ 21137 5
+ 64 21152
+ 21148 17
+ 7500 21154
+ 7500 1
= 21155 21156
= 21154 1
+ 21136 5
+ 21119 21159
+ 21147 17
+ 21140 21161
+ 21140 1
= 21162 21163
= 21161 1
+ 21135 5
+ 21120 21166
+ 21146 17
+ 21141 21168
+ 21141 1
= 21169 21170
= 21168 1
+ 21123 5
+ 21122 21173
+ 21145 17
+ 21144 21175
+ 21144 1
= 21176 21177
= 21175 1
+ 5 7301
+ 17 21180
+ 122 25
+ 17 123
= 21182 21183
spec 6544 5 6545
spec 21184 7301 21185
+ 7301 5
+ 17 21187
+ 7308 17
+ 122 21189
= 21190 123
spec 7311 5 7312
refl 21188
law 21193
subst 21191 21187 21180 21192 21194
+ 21145 1
+ 122 7309
= 21196 21197
spec 6566 7301 6567
spec 21198 5 21199
subst 21179 21188 21181 21195 21200
subst 21179 21181 21124 21186 21201
refl 21174
law 21203
subst 21178 21173 21124 21202 21204
+ 21146 1
+ 21144 21196
= 21206 21207
* 137 5525
* 17 21209
+ 21210 5
+ 21211 1
+ 21210 8
= 21212 21213
all 21214
spec 23 21122 2897
spec 21215 21123 21216
spec 21208 5 21217
subst 21172 21174 21125 21205 21218
refl 21167
law 21220
subst 21171 21166 21125 21219 21221
+ 21147 1
+ 21141 21206
= 21223 21224
* 17 20384
+ 21226 5
+ 21227 1
+ 21226 8
= 21228 21229
all 21230
spec 23 21120 2897
spec 21231 21135 21232
spec 21225 5 21233
subst 21165 21167 21126 21222 21234
refl 21160
law 21236
subst 21164 21159 21126 21235 21237
+ 21148 1
+ 21140 21223
= 21239 21240
* 17 1944
+ 21242 5
+ 21243 1
+ 21242 8
= 21244 21245
all 21246
spec 23 21119 2897
spec 21247 21136 21248
spec 21241 5 21249
subst 21158 21160 21127 21238 21250
refl 21153
law 21252
subst 21157 21152 21127 21251 21253
+ 21149 1
+ 7500 21239
= 21255 21256
+ 21187 1
+ 7301 8
= 21258 21259
all 21260
spec 23 64 2897
spec 21261 21137 21262
spec 21257 5 21263
subst 21151 21153 21128 21254 21264
= 21132 42
= 21131 1
+ 21120 17
+ 64 21268
* 21269 10660
+ 21141 122
+ 7500 21271
* 21272 20683
= 21273 1
+ 64 21119
+ 21275 21136
+ 7500 21140
+ 21277 1
+ 7500 21163
= 21278 21279
spec 21261 21119 21262
spec 21280 21136 21281
* 64 10660
* 21268 10660
+ 21283 21284
* 7500 20683
* 21271 20683
+ 21286 21287
= 21288 1
+ 21275 21284
+ 21277 21287
= 21291 21278
= 21287 1
+ 21120 21122
+ 21294 21123
+ 21141 21144
+ 21296 1
+ 21141 21177
= 21297 21298
spec 21231 21122 21232
spec 21299 21123 21300
* 21120 10660
* 17 10660
+ 21302 21303
* 21141 20683
* 122 20683
+ 21305 21306
= 21307 1
+ 21294 21303
+ 21296 21306
= 21310 21297
= 21306 1
+ 20543 7301
* 122 51
+ 21314 7308
= 21315 7310
spec 53 17 2897
refl 21313
law 21318
subst 21316 20543 17 21317 21319
* 122 279
+ 21314 597
= 21321 21322
* 137 8
+ 668 786
= 21324 21325
all 21326
spec 74 17 2897
spec 21327 51 21328
spec 21323 122 21329
subst 21312 21313 21123 21320 21330
refl 21309
law 21332
subst 21311 21303 21123 21331 21333
+ 1 21306
= 21307 21335
= 21305 1
* 21120 51
* 21120 122
+ 21338 21339
* 21141 51
* 21141 137
+ 21341 21342
= 21343 1
+ 21120 21339
+ 21141 21342
= 21346 21170
= 21342 1
* 7301 122
* 1 21349
* 7308 137
* 5 21351
= 21352 59
* 7308 1
* 122 786
= 21354 21355
* 668 1
* 137 59
= 21357 21358
all 21359
spec 86 17 2897
spec 21360 122 21361
spec 21356 122 21362
refl 21350
law 21364
subst 21353 21349 21121 21363 21365
* 21141 1
* 5 21354
= 21367 21368
spec 85 7301 7336
spec 21369 122 21370
subst 21348 21350 21122 21366 21371
refl 21345
law 21373
subst 21347 21339 21122 21372 21374
+ 1 21342
= 21343 21376
spec 53 21120 2897
refl 21340
law 21379
subst 21377 21338 21120 21378 21380
subst 21344 21345 21294 21375 21381
* 21141 279
+ 21341 21367
= 21383 21384
* 21226 8
* 21226 5
* 21226 1
+ 21387 21388
= 21386 21389
all 21390
spec 74 21120 2897
spec 21391 51 21392
spec 21385 122 21393
subst 21337 21340 21294 21382 21394
refl 21304
law 21396
subst 21336 21302 21294 21395 21397
subst 21308 21309 21295 21334 21398
* 21271 1
+ 21367 597
= 21400 21401
* 21227 1
+ 21388 59
= 21403 21404
all 21405
spec 80 21120 2897
spec 21406 17 21407
spec 21402 10660 21408
subst 21293 21304 21295 21399 21409
subst 21293 21295 21136 21301 21410
refl 21290
law 21412
subst 21292 21284 21136 21411 21413
+ 1 21287
= 21288 21415
= 21286 1
* 64 51
* 64 122
+ 21418 21419
* 7500 51
* 7500 137
+ 21421 21422
= 21423 1
+ 64 21419
+ 7500 21422
= 21426 21156
* 7500 1
* 5 70
= 21428 21429
spec 85 5 7336
spec 21430 122 21431
refl 21425
law 21433
subst 21427 21419 21119 21432 21434
+ 1 21422
= 21423 21436
spec 53 64 2897
refl 21420
law 21439
subst 21437 21418 64 21438 21440
subst 21424 21425 21275 21435 21441
* 7500 279
+ 21421 21428
= 21443 21444
* 7301 8
* 7301 5
* 7301 1
+ 21447 21448
= 21446 21449
all 21450
spec 74 64 2897
spec 21451 51 21452
spec 21445 122 21453
subst 21417 21420 21275 21442 21454
refl 21285
law 21456
subst 21416 21283 21275 21455 21457
subst 21289 21290 21276 21414 21458
* 21272 1
+ 21428 21400
= 21460 21461
* 21187 1
+ 21448 59
= 21463 21464
all 21465
spec 80 64 2897
spec 21466 21268 21467
spec 21462 10660 21468
subst 21274 21285 21276 21459 21469
subst 21274 21276 21138 21282 21470
* 21269 328
* 21272 365
= 21473 21460
= 365 1
= 1 13907
= 13907 1
= 20709 203
refl 5713
law 21479
subst 21478 5712 122 13801 21480
addS 122 0
law 21482
subst 21477 5713 328 21481 21483
refl 5683
law 21485
subst 21476 5683 328 21484 21486
subst 21475 5683 10660 13910 21487
refl 21472
law 21489
subst 21474 328 10660 21488 21490
* 1 365
= 21131 21492
= 21130 1
+ 64 21120
+ 21495 17
+ 7500 21141
+ 21497 1
+ 7500 21170
= 21498 21499
spec 21261 21120 21262
spec 21500 17 21501
= 21130 5702
= 21129 1
* 1 21180
* 5 25
+ 7500 59
= 21506 21507
spec 73 5 6064
spec 21508 7301 21509
= 21129 59
= 659 1
= 659 42
refl 1437
law 21514
subst 21513 567 7301 7375 21515
subst 21512 21187 21180 21192 21516
refl 1440
law 21518
subst 21511 1437 21180 21517 21519
subst 21504 21505 21495 21510 21520
refl 1441
law 21522
subst 21503 1440 21495 21521 21523
subst 21494 21496 21269 21502 21524
refl 1442
law 21526
subst 21493 1441 21269 21525 21527
subst 21267 21472 21270 21491 21528
subst 21267 21270 21138 21471 21529
refl 1443
law 21531
subst 21266 1442 21138 21530 21532
subst 21134 21139 21128 21265 21533
subst 21133 1443 21128 21534 21532
+ 21122 21180
+ 21120 21536
+ 21119 21537
+ 64 21538
+ 17 21539
+ 17 7308
+ 21144 21541
+ 21141 21542
+ 21140 21543
+ 7500 21544
+ 122 21545
= 21546 1
+ 17 21538
+ 64 21548
+ 122 21544
+ 7500 21550
= 21551 21156
= 21550 1
+ 17 21537
+ 21119 21554
+ 122 21543
+ 21140 21556
= 21557 21163
= 21556 1
+ 17 21536
+ 21120 21560
+ 122 21542
+ 21141 21562
= 21563 21170
= 21562 1
+ 21122 21181
+ 122 21541
+ 21144 21567
= 21568 21177
refl 21566
law 21570
subst 21569 21181 21124 21186 21571
+ 122 21177
+ 21144 123
= 21573 21574
spec 6544 21122 6545
spec 21575 21180 21576
subst 21565 21566 21125 21572 21577
refl 21561
law 21579
subst 21564 21560 21125 21578 21580
+ 122 21170
+ 21141 123
= 21582 21583
spec 6544 21120 6545
spec 21584 21536 21585
subst 21559 21561 21126 21581 21586
refl 21555
law 21588
subst 21558 21554 21126 21587 21589
+ 122 21163
+ 21140 123
= 21591 21592
spec 6544 21119 6545
spec 21593 21537 21594
subst 21553 21555 21127 21590 21595
refl 21549
law 21597
subst 21552 21548 21127 21596 21598
+ 122 21156
+ 7500 123
= 21600 21601
spec 6544 64 6545
spec 21602 21538 21603
subst 21547 21549 21128 21599 21604
= 21117 123
= 21116 1
+ 1 2675
+ 51 21608
* 21609 21180
+ 5 17189
+ 51 21611
* 21612 21541
= 21613 1
+ 21119 21294
+ 64 21615
+ 21180 21616
+ 21140 21296
+ 7500 21618
+ 21541 21619
= 21620 1
+ 21122 7301
+ 21120 21622
+ 21119 21623
+ 64 21624
+ 5 21625
+ 21144 7308
+ 21141 21627
+ 21140 21628
+ 7500 21629
+ 17 21630
= 21631 1
+ 5 21624
+ 64 21633
+ 17 21629
+ 7500 21635
= 21636 21156
= 21635 1
+ 5 21623
+ 21119 21639
+ 17 21628
+ 21140 21641
= 21642 21163
= 21641 1
+ 5 21622
+ 21120 21645
+ 17 21627
+ 21141 21647
= 21648 21170
+ 17 21177
+ 21144 25
= 21650 21651
spec 14386 21122 14387
spec 21652 7301 21653
refl 21646
law 21655
subst 21649 21645 21536 21654 21656
+ 17 21170
+ 21141 25
= 21658 21659
spec 14386 21120 14387
spec 21660 21622 21661
subst 21644 21646 21537 21657 21662
refl 21640
law 21664
subst 21643 21639 21537 21663 21665
+ 17 21163
+ 21140 25
= 21667 21668
spec 14386 21119 14387
spec 21669 21623 21670
subst 21638 21640 21538 21666 21671
refl 21634
law 21673
subst 21637 21633 21538 21672 21674
+ 17 21156
+ 7500 25
= 21676 21677
spec 14386 64 14387
spec 21678 21624 21679
subst 21632 21634 21539 21675 21680
+ 7301 21616
+ 5 21682
+ 7308 21619
+ 17 21684
= 21685 25
= 21684 1
+ 7301 21615
+ 64 21688
+ 7308 21618
+ 7500 21690
= 21691 21156
= 21690 1
+ 7301 21294
+ 21119 21694
+ 7308 21296
+ 21140 21696
= 21697 21163
= 21696 1
+ 7301 21122
+ 21120 21700
+ 7308 21144
+ 21141 21702
= 21703 21170
spec 7311 21122 7312
refl 21701
law 21706
subst 21704 21700 21622 21705 21707
+ 7308 21170
+ 21141 7309
= 21709 21710
+ 20384 8
+ 20384 1
+ 5 21713
= 21712 21714
all 21715
spec 34 7301 2897
spec 21716 21120 21717
spec 21711 21122 21718
subst 21699 21701 21623 21708 21719
refl 21695
law 21721
subst 21698 21694 21623 21720 21722
+ 7308 21163
+ 21140 7309
= 21724 21725
spec 21716 21119 21717
spec 21726 21294 21727
subst 21693 21695 21624 21723 21728
refl 21689
law 21730
subst 21692 21688 21624 21729 21731
+ 7308 21156
+ 7500 7309
= 21733 21734
spec 21716 64 21717
spec 21735 21615 21736
subst 21687 21689 21625 21732 21737
refl 21683
law 21739
subst 21686 21682 21625 21738 21740
+ 21541 1
+ 17 7309
= 21742 21743
spec 20455 7301 20456
spec 21744 21616 21745
subst 21621 21683 21626 21741 21746
subst 21621 21626 21539 21681 21747
* 51 21180
* 21608 21180
+ 21749 21750
* 51 21541
* 21611 21541
+ 21752 21753
= 21754 1
+ 21180 21750
+ 21541 21753
= 21757 21742
= 21753 1
+ 21119 21122
+ 21495 21760
+ 21140 21144
+ 21497 21762
= 21763 1
+ 21120 21760
+ 64 21765
+ 21141 21762
+ 7500 21767
= 21768 21156
+ 21141 21163
+ 21140 21170
= 21770 21771
+ 21226 1
+ 5 21773
= 21229 21774
all 21775
spec 34 21120 2897
spec 21776 21119 21777
spec 21772 21122 21778
refl 21766
law 21780
subst 21769 21765 21615 21779 21781
spec 21500 21760 21501
subst 21764 21766 21616 21782 21783
* 2675 21180
+ 21505 21785
* 5 21541
* 17189 21541
+ 21787 21788
= 21789 1
+ 21495 21785
+ 21497 21788
= 21792 21498
= 21788 1
* 2675 5
* 2675 7301
+ 21795 21796
* 17189 17
* 17189 7308
+ 21798 21799
= 21800 1
+ 21119 21796
+ 21140 21799
= 21803 21163
= 21799 1
* 122 7301
* 1 21806
* 137 7308
* 5 21808
= 21809 59
= 21808 1
* 567 122
* 658 137
= 21813 5453
refl 21812
law 21815
subst 21814 567 7301 7375 21816
= 1 21813
* 658 1
* 137 597
= 21819 21820
all 21010
spec 86 122 2897
spec 21822 17 21823
spec 21821 122 21824
subst 21818 21812 21806 21825 21816
subst 21811 21812 21349 21817 21826
subst 21811 21349 21121 21363 21827
refl 21807
law 21829
subst 21810 21806 21121 21828 21830
* 17189 1
* 5 786
= 21832 21833
spec 85 122 7336
spec 21834 7301 21835
subst 21805 21807 21122 21831 21836
refl 21802
law 21838
subst 21804 21796 21122 21837 21839
+ 1 21799
= 21800 21841
= 21798 1
* 1 158
* 5 156
= 21845 59
spec 7373 5 7374
refl 21844
law 21848
subst 21846 158 7320 21847 21849
spec 21834 5 21835
subst 21843 21844 21119 21850 21851
refl 21797
law 21853
subst 21842 21795 21119 21852 21854
subst 21801 21802 21760 21840 21855
* 17189 25
+ 21798 21832
= 21857 21858
* 5534 8
* 5534 5
* 5534 1
+ 21861 21862
= 21860 21863
all 21864
spec 74 2675 2897
spec 21865 5 21866
spec 21859 7301 21867
subst 21794 21797 21760 21856 21868
refl 21791
law 21870
subst 21793 21785 21760 21869 21871
+ 1 21788
= 21789 21873
refl 21786
law 21875
subst 21874 21505 21495 21510 21876
subst 21790 21791 21761 21872 21877
* 21611 1
+ 59 21832
= 21879 21880
spec 79 2675 20614
spec 21881 21180 21882
subst 21759 21786 21761 21878 21883
subst 21759 21761 21616 21784 21884
refl 21756
law 21886
subst 21758 21750 21616 21885 21887
+ 1 21753
= 21754 21889
= 21752 1
* 51 7301
+ 1165 21892
* 51 7308
+ 5763 21894
= 21895 1
+ 5 21892
+ 17 21894
= 21898 25
spec 56 7301 2897
refl 21897
law 21901
subst 21899 21892 7301 21900 21902
+ 1 21894
= 21895 21904
refl 21893
law 21906
subst 21905 1165 5 12980 21907
subst 21896 21897 21180 21903 21908
* 51 25
+ 5763 55
= 21910 21911
spec 6094 5 6095
spec 21912 7301 21913
subst 21891 21893 21180 21909 21914
refl 21751
law 21916
subst 21890 21749 21180 21915 21917
subst 21755 21756 21617 21888 21918
* 21612 1
+ 55 21879
= 21920 21921
spec 5916 21608 5917
spec 21922 21180 21923
subst 21614 21751 21617 21919 21924
subst 21614 21617 21539 21748 21925
* 21609 1437
* 21612 659
= 21928 21920
refl 21927
law 21930
subst 21929 1437 21180 21517 21931
* 1 659
= 21116 21933
= 1622 1
+ 21608 51
+ 21611 51
= 21937 1
+ 51 2675
+ 1 21939
spec 11379 2675 11381
+ 2675 51
+ 1 21942
+ 17189 51
+ 5 21944
= 21945 8
+ 17189 1
+ 1 17189
= 21947 21948
spec 15 2675 2897
spec 21949 51 21950
refl 21943
law 21952
subst 21946 21942 21939 21951 21953
+ 21611 1
+ 5 21947
= 21955 21956
spec 22 2675 13916
spec 21957 51 21958
subst 21938 21943 21940 21954 21959
subst 21938 21940 21609 21941 21960
s 21608
= 1 21937
+ 21608 0
s 21964
+ 21611 0
s 21966
= 21967 203
add0 21608
law 21969
refl 21965
law 21971
subst 21968 21964 21608 21970 21972
addS 21608 0
law 21974
subst 21938 21965 21962 21973 21975
refl 21936
law 21977
subst 21963 21936 21962 21976 21978
= 1622 203
= 639 1
* 10660 1
* 20683 5
= 21983 1
+ 55 597
+ 1165 668
= 21986 1
+ 1 597
+ 5 668
= 21989 8
spec 7373 1 7374
refl 21988
law 21992
subst 21990 597 2675 21991 21993
+ 1 668
= 21986 21995
refl 21985
law 21997
subst 21996 55 1 5909 21998
subst 21987 21988 21608 21994 21999
* 20683 1
+ 55 786
= 22001 22002
spec 5916 122 5917
spec 22003 1 22004
subst 21984 21985 21608 22000 22005
= 639 64
refl 525
law 22008
subst 22007 328 10660 21488 22009
subst 21981 21982 21608 22006 22010
refl 1436
law 22012
subst 21980 525 21608 22011 22013
subst 21935 21962 21936 21979 22014
subst 21935 21936 21609 21961 22015
refl 1438
law 22017
subst 21934 1436 21609 22016 22018
subst 21607 21927 21610 21932 22019
subst 21607 21610 21539 21926 22020
refl 1439
law 22022
subst 21606 1438 21539 22021 22023
subst 21118 21540 21128 21605 22024
subst 21118 21128 1443 21535 22025
gen 22026
gen 22027
gen 22028
gen 22029
mp 1448 21115 22030
intro 22031
imp 542 19940
all 22033
imp 22034 89
all 22035
imp 22036 89
imp 214 22037
all 22038
spec 22038 1 2897
spec 102 1 2897
mp 102 22040 22041
intro 22042
imp 524 19940
all 22044
imp 22045 89
all 22046
imp 22047 89
imp 291 22048
imp 22038 22049
all 22050
= 7 0
imp 22052 89
all 22053
imp 22054 89
imp 22055 1426
all 22056
imp 22057 89
all 22058
imp 22059 89
imp 107 22060
ind 22038
* 6 122
s 22063
* 22064 1
* 1185 0
s 22066
= 22065 22067
imp 22068 89
all 22069
imp 22070 89
imp 22055 22071
all 22072
spec 22058 0 2897
spec 191 1 2897
imp 107 196
imp 1183 22076
= 463 17
imp 22078 89
all 22079
imp 22080 89
imp 118 7833
imp 22081 22082
all 22083
spec 135 203 2897
spec 22084 0 22085
spec 22077 1 22086
mp 22055 22087 2897
mp 107 22088 8593
mp 190 22075 22089
intro 22090
dne 22091
intro 22092
gen 22093
mp 22073 22074 22094
intro 22095
intro 22096
mp 22061 22062 22097
spec 19497 5 19498
mp 112 22099 19500
mp 291 22100 2897
mp 214 2897 22101
= 7 365
imp 22103 89
all 22104
imp 22105 89
* 18998 17
s 22107
= 19950 22108
imp 22109 89
all 22110
imp 22111 89
imp 22106 22112
all 22113
imp 22114 89
all 22115
imp 22116 89
* 1384 5
= 22118 20131
imp 22119 89
all 22120
imp 22121 89
imp 22122 89
all 22123
* 1497 5
= 22125 20142
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
all 22130
imp 22131 89
imp 566 22132
imp 12776 22133
imp 18996 22134
imp 957 22135
imp 18606 2826
imp 429 22137
all 22138
* 1641 5
s 20167
= 22140 22141
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
all 22146
imp 22147 89
imp 291 22148
imp 12792 22149
imp 22139 22150
imp 2136 22151
all 22152
imp 1368 3530
imp 429 22154
all 22155
* 1674 5
* 18332 1
s 22158
= 22157 22159
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
all 22164
imp 22165 89
imp 291 22166
imp 1379 22167
imp 22156 22168
imp 1207 22169
all 22170
all 22171
spec 1400 122 2897
spec 22172 17 22173
spec 22153 17 22174
spec 22136 5 22175
mp 1364 22176 2897
mp 1375 22177 2897
mp 12772 22178 12896
mp 895 22179 2897
= 7 634
imp 22181 89
all 22182
imp 22183 89
* 20272 17
s 22185
= 20300 22186
imp 22187 89
all 22188
imp 22189 89
imp 22184 22190
all 22191
imp 22192 89
all 22193
imp 22194 89
= 7 1226
imp 22196 89
all 22197
imp 22198 89
* 19250 1
* 19281 17
s 22201
= 22200 22202
imp 22203 89
all 22204
imp 22205 89
imp 22199 22206
all 22207
imp 22208 89
all 22209
imp 22210 89
* 137 22186
+ 22212 17
* 20272 22213
s 22214
= 20300 22215
imp 22216 89
all 22217
imp 22218 89
imp 22184 22219
all 22220
* 17 20131
+ 22222 1
spec 22209 22223 2897
* 1674 1
= 22225 5
imp 22226 89
all 22227
imp 22228 89
s 20376
* 19999 22230
* 122 22230
+ 22232 5
* 18998 22233
s 22234
= 1 22215
* 20272 1
s 22237
* 137 22238
+ 22239 1
* 20272 22240
s 22241
* 20274 22238
= 22242 22243
* 19281 1
s 22245
* 5 22246
+ 22247 1
* 19281 22248
s 22249
* 19281 5
s 22251
* 22252 22246
= 22250 22253
all 22254
spec 1411 18998 2897
spec 22255 122 22256
spec 22244 5 22257
refl 22235
law 22259
subst 22236 22235 22231 22258 22260
imp 4705 89
* 20274 22186
= 20300 22263
imp 22264 89
all 22265
imp 22266 89
* 19281 633
s 22268
= 22225 22269
imp 22270 89
all 22271
imp 22272 89
* 22269 5
= 22225 22274
imp 22275 89
all 22276
imp 22277 89
imp 22273 22278
= 20224 17
imp 22280 89
all 22281
imp 22282 89
= 20224 69
imp 22284 89
all 22285
imp 22286 89
imp 22283 22287
all 22288
* 203 987
s 22290
spec 1306 22291 2897
spec 22289 19999 22292
spec 22279 22230 22293
= 22200 22269
imp 22295 89
all 22296
imp 22297 89
imp 2140 22298
spec 22299 1 2897
spec 220 1 2897
spec 219 137 22301
spec 700 137 8540
mp 22184 22303 2897
mp 13810 22302 22304
mp 22262 22305 2897
mp 667 22300 22306
mp 20304 22294 22307
mp 22267 2897 22308
intro 22309
* 19281 122
s 22311
* 22269 22312
= 22200 22313
imp 22314 89
all 22315
imp 22316 89
subst 253 1 137 2897 5353
* 1226 1646
s 22319
* 22320 1
= 22321 5
imp 22322 89
all 22323
imp 22324 89
* 22230 19999
= 1 22263
* 20274 1
* 1 20274
= 22328 22329
spec 66 19999 2897
spec 22330 22230 22331
refl 22231
law 22333
subst 22327 22231 22326 22332 22334
* 18302 1
= 22336 22186
imp 22337 89
all 22338
imp 22339 89
= 22321 22312
imp 22341 89
all 22342
imp 22343 89
* 22312 5
= 22321 22345
imp 22346 89
all 22347
imp 22348 89
imp 22344 22349
* 2003 1679
s 22351
* 22352 1
= 22353 17
imp 22354 89
all 22355
imp 22356 89
= 22353 69
imp 22358 89
all 22359
imp 22360 89
imp 22357 22361
all 22362
spec 1306 18273 2897
spec 22363 22230 22364
spec 22350 19999 22365
* 18273 17
= 22367 22230
spec 22338 17 2897
mp 22368 22369 2897
intro 22370
mp 22340 22366 22371
subst 22325 22326 22231 22335 22372
subst 22317 137 1 22318 22373
mp 22267 2897 22374
intro 22375
mp 22262 22310 22376
intro 22377
dne 22378
subst 22229 22231 22235 22261 22379
intro 22380
gen 22381
mp 22221 22224 22382
intro 22383
mp 22211 2897 22384
intro 22385
gen 22386
mp 22121 2897 22387
intro 22388
dne 22389
mp 22195 2897 22390
intro 22391
gen 22392
mp 22124 22180 22393
intro 22394
dne 22395
mp 22117 2897 22396
intro 22397
gen 22398
mp 22036 22102 22399
intro 22400
dne 22401
intro 22402
intro 22403
gen 22404
mp 22051 22098 22405
mp 22039 22043 22406
intro 22407
intro 22408
gen 22409
gen 22410
mp 1435 22032 22411
intro 22412
s 158
* 17 22414
+ 22415 5
* 122 22416
s 22417
= 22418 1
* 5 453
* 1 22420
+ 7318 7500
+ 22421 22422
+ 51 22423
s 567
* 22425 22414
= 1 22426
= 22426 1
+ 51 7500
+ 51 7318
* 22429 22430
+ 51 7301
+ 51 7320
* 22432 22433
= 22434 1
+ 22421 7500
+ 22430 22436
* 5 21121
+ 22438 7301
+ 22433 22439
= 22440 1
+ 7318 22436
+ 51 22442
+ 7320 22439
+ 51 22444
= 22445 279
+ 22438 1
+ 7320 22447
+ 7320 1
+ 22438 22449
= 22448 22450
+ 7429 8
+ 7429 1
+ 5 22453
= 22452 22454
all 22455
spec 34 7318 2897
spec 22456 22421 22457
spec 22451 7500 22458
refl 22443
law 22460
subst 22446 22442 22423 22459 22461
+ 22433 1
+ 51 22449
= 22463 22464
spec 5953 7318 5954
spec 22465 22436 22466
subst 22441 22443 22424 22462 22467
* 51 22430
* 7500 22430
+ 22469 22470
* 51 22433
* 7301 22433
+ 22472 22473
= 22474 1
+ 22430 22470
+ 22433 22473
= 22477 22463
= 22473 1
+ 7500 22421
+ 7301 1
+ 1 7301
= 22481 22482
spec 15 7500 2897
spec 22483 22421 22484
* 7500 7318
+ 21421 22486
* 7301 51
* 7301 7320
+ 22488 22489
= 22490 1
+ 7500 22486
+ 7301 22489
= 22493 22481
= 22489 1
* 1 453
* 5 22496
* 5 5591
* 17 22498
= 22499 1
* 64 453
spec 21430 453 21431
* 59 453
* 69 5591
* 1 5591
= 22504 22505
= 70 7318
spec 66 5 2897
spec 22507 1 22508
refl 22503
law 22510
subst 22506 59 64 22509 22511
= 1 22504
spec 7466 1 7467
spec 84 453 22514
subst 22513 22503 22497 22515 22511
subst 22500 22503 22501 22512 22516
subst 22500 22501 22421 22502 22517
* 17 7318
* 5 22519
* 122 7320
* 17 22521
= 22522 70
= 22521 1
* 7318 17
* 7320 1
* 5 597
= 22526 22527
spec 85 17 7336
spec 22528 17 22529
* 70 17
* 158 122
= 22532 2675
refl 22531
law 22534
subst 22533 70 7318 7363 22535
= 1 22532
spec 21360 1 21361
spec 7465 17 22538
subst 22537 22531 22519 22539 22535
subst 22524 22531 22525 22536 22540
subst 22524 22525 22496 22530 22541
refl 22520
law 22543
subst 22523 22519 22496 22542 22544
* 17 597
= 21448 22546
spec 7466 17 7467
spec 22547 7318 22548
subst 22495 22520 22497 22545 22549
subst 22495 22497 22421 22518 22550
refl 22492
law 22552
subst 22494 22486 22421 22551 22553
+ 1 22489
= 22490 22555
spec 53 7500 2897
refl 22487
law 22558
subst 22556 21421 7500 22557 22559
subst 22491 22492 22480 22554 22560
* 7301 279
+ 22488 21448
= 22562 22563
* 7308 8
* 7308 5
+ 22566 21354
= 22565 22567
all 22568
spec 74 7500 2897
spec 22569 51 22570
spec 22564 7318 22571
subst 22479 22487 22480 22561 22572
subst 22479 22480 22436 22485 22573
refl 22476
law 22575
subst 22478 22470 22436 22574 22576
+ 1 22473
= 22474 22578
= 22472 1
* 51 7318
+ 280 22581
* 51 7320
+ 280 22583
= 22584 1
+ 51 22581
+ 51 22583
= 22587 279
spec 56 7318 2897
refl 22586
law 22590
subst 22588 22581 7318 22589 22591
+ 1 22583
= 22584 22593
refl 22582
law 22595
subst 22594 280 51 6085 22596
subst 22585 22586 22430 22592 22597
spec 6090 7318 6096
subst 22580 22582 22430 22598 22599
refl 22471
law 22601
subst 22579 22469 22430 22600 22602
subst 22475 22476 22437 22577 22603
* 22432 1
+ 55 21448
= 22605 22606
spec 5916 7500 5917
spec 22607 22430 22608
subst 22435 22471 22437 22604 22609
subst 22435 22437 22424 22468 22610
* 22429 1402
* 22432 22414
= 22613 22605
= 22414 1
+ 7318 51
+ 1 7320
= 22449 22617
spec 15 7318 2897
spec 22618 51 22619
s 7318
+ 7320 51
= 1 22622
= 22622 1
+ 7318 0
s 22625
+ 7320 0
s 22627
= 22628 203
add0 7318
law 22630
refl 22626
law 22632
subst 22629 22625 7318 22631 22633
addS 7318 0
law 22635
subst 22624 22626 22621 22634 22636
refl 22616
law 22638
subst 22623 22616 22621 22637 22639
= 22414 203
refl 1402
law 22642
subst 22641 70 7318 7363 22643
subst 22615 22621 22616 22640 22644
subst 22615 22616 22430 22620 22645
refl 22612
law 22647
subst 22614 1402 22430 22646 22648
* 1 22414
= 22426 22650
= 22425 1
+ 7500 51
spec 22483 51 22484
s 7500
+ 7301 51
= 1 22656
= 22656 1
+ 7500 0
s 22659
+ 7301 0
s 22661
= 22662 203
add0 7500
law 22664
refl 22660
law 22666
subst 22663 22659 7500 22665 22667
addS 7500 0
law 22669
subst 22658 22660 22655 22668 22670
refl 22653
law 22672
subst 22657 22653 22655 22671 22673
= 22425 203
refl 1407
law 22676
subst 22675 69 7500 7521 22677
subst 22652 22655 22653 22674 22678
subst 22652 22653 22429 22654 22679
refl 1408
law 22681
subst 22651 1407 22429 22680 22682
subst 22428 22612 22431 22649 22683
subst 22428 22431 22424 22611 22684
subst 22427 1408 22424 22685 22682
+ 22423 51
+ 7320 7301
+ 22438 22688
+ 22689 51
= 22690 1
+ 51 22422
+ 22421 22692
+ 22438 279
+ 51 22447
= 22694 22695
* 17 21143
+ 22697 8
+ 22697 1
+ 5 22699
= 22698 22700
all 22701
spec 34 22421 2897
spec 22702 51 22703
spec 22696 22422 22704
+ 22422 51
+ 22421 22706
+ 22688 51
+ 22438 22708
= 22709 22447
= 22708 1
+ 7318 22429
+ 7320 279
= 22713 22464
spec 22456 51 22457
spec 22714 7500 22715
+ 7318 22653
+ 7320 22656
= 22718 22449
refl 22717
law 22720
subst 22719 22653 22429 22654 22721
+ 22688 1
+ 7320 22481
= 22723 22724
+ 7429 5
+ 22726 1
= 22727 22452
all 22728
spec 23 7318 2897
spec 22729 7500 22730
spec 22725 51 22731
subst 22711 22717 22712 22722 22732
subst 22711 22712 22692 22716 22733
refl 22707
law 22735
subst 22710 22706 22692 22734 22736
+ 22689 1
+ 22438 22723
= 22738 22739
+ 22697 5
+ 22741 1
= 22742 22698
all 22743
spec 23 22421 2897
spec 22744 22422 22745
spec 22740 51 22746
subst 22691 22707 22693 22737 22747
subst 22691 22693 22424 22705 22748
s 22423
= 1 22690
+ 22423 0
s 22752
+ 22689 0
s 22754
= 22755 203
add0 22423
law 22757
refl 22753
law 22759
subst 22756 22752 22423 22758 22760
addS 22423 0
law 22762
subst 22691 22753 22750 22761 22763
refl 22687
law 22765
subst 22751 22687 22750 22764 22766
= 22418 203
= 22417 1
* 1 7500
+ 22770 5
+ 1 22771
* 17 22772
* 5 7301
+ 22774 17
+ 5 22775
* 122 22776
= 22777 1
* 17 22771
+ 70 22779
* 122 22775
+ 158 22781
= 22782 1
+ 7318 22779
+ 7320 22781
= 22785 22449
= 22781 1
* 17 22770
+ 22788 69
* 122 22774
+ 22790 567
= 22791 1
+ 22421 69
+ 22438 567
= 22794 22447
refl 22793
law 22796
subst 22795 69 7500 7521 22797
+ 1 567
= 22791 22799
= 22790 1
* 17 7500
* 1 22802
* 5 21806
= 22804 59
= 21806 1
* 7500 17
spec 22547 17 22548
* 69 17
= 21812 2675
refl 22809
law 22811
subst 22810 69 7500 7521 22812
= 1 21812
* 567 1
* 122 70
= 22815 22816
spec 21360 5 21361
spec 22817 17 22818
subst 22814 22809 22802 22819 22812
subst 22806 22809 22807 22813 22820
subst 22806 22807 22420 22808 22821
refl 22803
law 22823
subst 22805 22802 22420 22822 22824
* 7318 7500
spec 22528 7500 22529
* 70 7500
* 158 7301
= 22829 21120
refl 22828
law 22831
subst 22830 70 7318 7363 22832
= 1 22829
spec 7465 7500 22538
subst 22834 22828 22788 22835 22832
subst 22801 22828 22826 22833 22836
subst 22801 22826 22803 22827 22837
subst 22801 22803 22421 22825 22838
refl 22789
law 22840
subst 22800 22788 22421 22839 22841
subst 22792 22793 22436 22798 22842
+ 22774 1
* 122 22844
+ 22790 597
= 22845 22846
spec 21327 22770 21328
spec 22847 5 22848
subst 22787 22789 22436 22843 22849
refl 22784
law 22851
subst 22786 22779 22436 22850 22852
+ 1 22781
= 22782 22854
refl 22780
law 22856
subst 22855 70 7318 7363 22857
subst 22783 22784 22442 22853 22858
spec 21327 1 21328
spec 20556 22771 22860
subst 22778 22780 22442 22859 22861
subst 22778 22442 22423 22459 22862
= 22417 597
= 22416 1
+ 22771 1
+ 22775 5
= 22867 1
+ 22770 13
+ 22774 8
+ 5 22844
= 22870 22871
* 17 7308
+ 22873 8
+ 22873 1
+ 5 22875
= 22874 22876
all 22877
spec 34 22770 2897
spec 22878 1 22879
spec 22872 5 22880
+ 22770 8
+ 22774 18
= 22883 22844
refl 22882
law 22885
subst 22884 8 13 20738 22886
+ 22775 1
+ 22774 25
= 22888 22889
+ 22873 5
+ 22891 1
= 22892 22874
all 22893
spec 23 22770 2897
spec 22894 5 22895
spec 22890 1 22896
subst 22868 22882 22869 22887 22897
subst 22868 22869 22772 22881 22898
= 22416 13
= 22415 1
* 5 22430
* 17 22433
= 22903 1
+ 5 22770
spec 14436 22770 14437
* 5 7318
+ 6054 22907
* 17 7320
+ 20543 22909
= 22910 1
+ 5 22907
+ 17 22909
= 22913 25
= 22909 1
* 64 17
spec 21430 17 21431
* 59 17
* 69 122
= 22919 2675
refl 22918
law 22921
subst 22920 59 64 22509 22922
= 1 22919
spec 84 17 22514
subst 22924 22918 22907 22925 22922
subst 22915 22918 22916 22923 22926
subst 22915 22916 22770 22917 22927
refl 22912
law 22929
subst 22914 22907 22770 22928 22930
+ 1 22909
= 22910 22932
refl 22908
law 22934
subst 22933 6054 5 20566 22935
subst 22911 22912 22905 22931 22936
spec 20573 7318 20574
subst 22904 22908 22905 22937 22938
subst 22904 22905 22771 22906 22939
= 22415 70
refl 1403
law 22942
subst 22941 1402 22430 22646 22943
subst 22901 22902 22771 22940 22944
refl 1404
law 22946
subst 22900 1403 22771 22945 22947
subst 22865 22866 22772 22899 22948
refl 1405
law 22950
subst 22864 1404 22772 22949 22951
subst 22769 22773 22423 22863 22952
refl 1406
law 22954
subst 22768 1405 22423 22953 22955
subst 22419 22750 22687 22767 22956
subst 22419 22687 22424 22749 22957
subst 22419 22424 1408 22686 22958
gen 22959
gen 22960
gen 22961
mp 1412 22413 22962
intro 22963
* 16613 5
* 18273 1
s 22966
= 22965 22967
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
all 22972
imp 22973 89
= 58 633
imp 22975 89
all 22976
spec 18995 203 2897
spec 519 1 2897
mp 519 22978 22979
imp 1592 196
imp 13017 22981
spec 22084 17 22085
spec 22982 122 22983
+ 203 5
= 22985 17
spec 540 5 2897
+ 6 17
= 22988 1
+ 51 13
+ 178 5
= 1 22991
= 22991 1
+ 4722 5
= 22994 1
+ 51 18
= 22996 279
refl 5951
law 22998
subst 22997 8 13 20738 22999
spec 14394 1 14395
subst 22995 5951 22990 23000 23001
= 22991 13
refl 7
law 23004
subst 23003 6 5892 14453 23005
subst 22993 5950 22990 23002 23006
subst 22992 7 22990 23007 23005
+ 279 5
spec 5952 5 5955
= 22988 42
refl 22985
law 23012
subst 23011 203 279 5996 23013
subst 22989 23009 22990 23010 23014
subst 22989 22990 7 23008 23015
subst 22989 7 17 2897 23016
mp 22986 22987 23017
intro 23018
mp 542 22984 23019
mp 12781 23020 2897
mp 566 22980 23021
* 19133 5
s 22336
= 23023 23024
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
* 16613 1
* 16612 16612
* 16612 23033
s 23034
= 23032 23035
imp 23036 89
all 23037
= 279 16612
imp 23039 89
all 23040
imp 23041 89
spec 1352 1380 2897
= 279 639
imp 23044 89
all 23045
imp 23046 89
imp 429 23047
imp 20078 23048
spec 1298 178 2897
spec 23049 633 23050
mp 20074 23051 20109
mp 2136 23052 2897
mp 23042 23043 23053
* 634 1646
s 23055
* 23056 5
s 22321
= 23057 23058
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
* 365 17
* 365 19132
* 23066 23067
+ 23068 5
* 19133 23069
= 23070 23024
imp 23071 89
all 23072
imp 23073 89
* 328 5
* 328 16612
* 23075 23076
+ 23077 1
spec 23063 23078 2897
* 16613 23078
* 18273 23077
s 23081
= 23080 23082
spec 23072 23077 2897
= 23070 1
* 16613 23077
+ 23086 23032
* 19133 23068
+ 23088 23023
= 23089 1
+ 23086 23035
* 19132 19132
* 19132 23092
s 23093
+ 23088 23094
= 23095 1
* 1496 23077
s 23097
+ 23086 23098
* 18211 23068
s 23100
+ 23088 23101
= 23102 1
+ 16613 1496
* 23104 23077
s 23105
+ 19133 18211
* 23107 23068
s 23108
* 1 23068
s 23110
= 23109 23111
= 1 18302
= 18302 1
+ 328 178
* 23115 987
s 23116
+ 365 328
* 23118 1203
s 23119
= 23120 1
+ 16612 1496
s 23122
= 1 23107
+ 19133 1
+ 19132 1
s 23126
= 23125 23127
spec 11 16612 2897
spec 23128 1496 23129
refl 23104
law 23131
subst 23124 23104 23123 23130 23132
= 23120 203
* 23118 1
+ 642 525
= 23135 23136
+ 634 5
* 23138 1
+ 19721 59
= 23139 23140
all 23141
spec 80 328 2897
spec 23142 178 23143
spec 23137 987 23144
refl 23117
law 23146
subst 23134 23116 23122 23145 23147
subst 23121 23123 23104 23133 23148
* 1 1203
s 23150
= 18302 23151
+ 328 17
s 23153
= 1 23118
addS 328 17
law 23156
refl 23115
law 23158
subst 23155 23115 23154 23157 23159
= 634 203
+ 365 122
= 1 23162
refl 23153
law 23164
subst 23163 23153 137 2897 23165
refl 365
law 23167
subst 23161 137 23153 23166 23168
subst 20705 23154 23115 23160 23169
refl 18273
law 23171
subst 23152 365 23115 23170 23172
subst 23114 23117 23104 23149 23173
subst 23113 18273 23104 23174 23172
refl 23106
law 23176
subst 23112 23104 18273 23175 23177
+ 23086 23097
s 23179
+ 23088 23100
s 23181
= 23182 203
= 1 23108
* 23107 1
* 19133 1
* 18211 1
+ 23186 23187
= 23185 23188
+ 23056 5
* 23190 1
* 23056 1
+ 23192 59
= 23191 23193
all 23194
spec 80 16613 2897
spec 23195 1496 23196
spec 23189 23077 23197
refl 23105
law 23199
subst 23184 23105 23179 23198 23200
refl 23180
law 23202
subst 23183 23179 23105 23201 23203
addS 23086 23097
law 23205
subst 23103 23180 23106 23204 23206
subst 23103 23106 23082 23178 23207
+ 23088 203
= 23095 23209
= 1 23100
= 23100 1
* 178 23075
* 987 23076
* 23213 23214
* 1203 23067
* 1 23216
= 23217 23093
* 328 23066
= 1 23219
= 23219 1
* 178 5
* 328 23222
* 328 17
* 365 23224
= 23225 642
refl 23223
law 23227
subst 23226 23222 987 2897 23228
+ 22774 7320
+ 7500 23230
+ 5 23231
= 1 23225
= 23225 1
+ 5 7500
* 10660 23235
* 20683 21123
= 23237 1
+ 23235 23230
+ 21123 1
+ 17 22481
= 23240 23241
spec 20455 7500 20456
spec 23242 23230 23243
* 51 23235
* 122 23235
+ 23245 23246
* 51 21123
* 137 21123
+ 23248 23249
= 23250 1
+ 23235 23246
+ 21123 23249
= 23253 23240
= 23249 1
+ 7320 22774
+ 1 7429
= 22453 23257
spec 15 7320 2897
spec 23258 22774 23259
* 122 7500
+ 158 23261
* 137 7301
+ 156 23263
= 23264 1
+ 7320 23261
+ 7429 23263
= 23267 22453
= 23263 1
* 5 567
* 17 658
= 23271 70
refl 23270
law 23273
subst 23272 567 7301 7375 23274
* 7320 17
* 7429 1
* 17 786
= 23277 23278
spec 7466 122 7467
spec 23279 17 23280
* 158 17
* 156 122
= 23283 2675
refl 23282
law 23285
subst 23284 158 7320 21847 23286
= 1 23283
* 156 1
* 137 70
= 23289 23290
spec 21822 5 21823
spec 23291 17 23292
subst 23288 23282 23261 23293 23286
subst 23269 23282 23276 23287 23294
subst 23269 23276 23270 23281 23295
subst 23269 23270 22774 23275 23296
refl 23266
law 23298
subst 23268 23261 22774 23297 23299
+ 1 23263
= 23264 23301
refl 23262
law 23303
subst 23302 158 7320 21847 23304
subst 23265 23266 23256 23300 23305
* 137 25
+ 156 786
= 23307 23308
* 633 8
+ 821 824
= 23310 23311
all 23312
spec 74 122 2897
spec 23313 5 23314
spec 23309 7500 23315
subst 23255 23262 23256 23306 23316
subst 23255 23256 23230 23260 23317
refl 23252
law 23319
subst 23254 23246 23230 23318 23320
+ 1 23249
= 23250 23322
= 23248 1
* 51 7500
+ 1165 23325
+ 5763 21892
= 23327 1
+ 5 23325
+ 17 21892
= 23330 25
spec 56 7500 2897
refl 23329
law 23333
subst 23331 23325 7500 23332 23334
+ 1 21892
= 23327 23336
refl 23326
law 23338
subst 23337 1165 5 12980 23339
subst 23328 23329 23235 23335 23340
spec 21912 7500 21913
subst 23324 23326 23235 23341 23342
refl 23247
law 23344
subst 23323 23245 23235 23343 23345
subst 23251 23252 23239 23321 23346
spec 22003 23235 22004
subst 23238 23247 23239 23347 23348
subst 23238 23239 23232 23244 23349
* 10660 23222
* 20683 23224
= 23352 22001
= 23224 1
* 4722 5
* 10660 17
= 23356 1
+ 1165 69
+ 5763 567
= 23359 1
+ 5 69
+ 17 567
= 23362 25
refl 23361
law 23364
subst 23363 69 7500 7521 23365
= 23359 22799
refl 23358
law 23368
subst 23367 1165 5 12980 23369
subst 23360 23361 23235 23366 23370
= 21982 21985
spec 5916 17 5917
spec 23372 5 23373
subst 23357 23358 23235 23371 23374
= 23224 7318
refl 23222
law 23377
subst 23376 178 4722 5724 23378
subst 23354 23355 23235 23375 23379
refl 23351
law 23381
subst 23353 23222 23235 23380 23382
* 1 23224
= 23225 23384
subst 23385 328 10660 21488 23228
subst 23234 23351 23236 23383 23386
subst 23234 23236 23232 23350 23387
subst 23233 23223 23232 23388 23228
+ 5 7320
* 4722 23390
+ 17 7429
* 10660 23392
= 23393 1
+ 7500 22774
+ 23390 23395
+ 7301 22873
+ 23392 23397
= 23398 1
+ 7320 23395
+ 5 23400
+ 7429 23397
+ 17 23402
= 23403 25
= 23402 1
+ 7500 23256
+ 7429 22873
+ 7301 23407
= 23408 22481
refl 23406
law 23410
subst 23409 23256 23230 23260 23411
+ 7429 22481
+ 7301 22453
= 23413 23414
+ 1944 8
+ 5 7491
= 23416 23417
all 23418
spec 34 7320 2897
spec 23419 7500 23420
spec 23415 22774 23421
subst 23405 23406 23231 23412 23422
refl 23401
law 23424
subst 23404 23400 23231 23423 23425
+ 23392 1
+ 17 22453
= 23427 23428
spec 20455 7320 20456
spec 23429 23395 23430
subst 23399 23401 23232 23426 23431
* 51 23390
* 17 23390
+ 23433 23434
* 51 23392
* 122 23392
+ 23436 23437
= 23438 1
+ 23390 23434
+ 23392 23437
= 23441 23427
= 23437 1
+ 69 22909
* 122 7429
+ 567 23445
= 23446 1
+ 7500 22909
+ 7301 23445
= 23449 22481
= 23445 1
* 7500 122
spec 22547 122 22548
* 567 137
= 23454 5453
refl 22919
law 23456
subst 23455 69 7500 7521 23457
= 1 23454
spec 22817 122 22818
subst 23459 22919 22909 23460 23457
subst 23451 22919 23452 23458 23461
subst 23451 23452 22774 23453 23462
refl 23448
law 23464
subst 23450 22909 22774 23463 23465
+ 1 23445
= 23446 23467
refl 23444
law 23469
subst 23468 69 7500 7521 23470
subst 23447 23448 23395 23466 23471
* 122 25
+ 567 597
= 23473 23474
spec 21327 5 21328
spec 23475 7320 23476
subst 23443 23444 23395 23472 23477
refl 23440
law 23479
subst 23442 23434 23395 23478 23480
+ 1 23437
= 23438 23482
= 23436 1
+ 1165 22583
* 51 7429
+ 5763 23486
= 23487 1
+ 5 22583
+ 17 23486
= 23490 25
spec 56 7320 2897
refl 23489
law 23493
subst 23491 22583 7320 23492 23494
+ 1 23486
= 23487 23496
refl 23485
law 23498
subst 23497 1165 5 12980 23499
subst 23488 23489 23390 23495 23500
spec 21912 7320 21913
subst 23484 23485 23390 23501 23502
refl 23435
law 23504
subst 23483 23433 23390 23503 23505
subst 23439 23440 23396 23481 23506
spec 23372 23390 23373
subst 23394 23435 23396 23507 23508
subst 23394 23396 23232 23432 23509
* 4722 23075
* 10660 23066
= 23512 21982
= 23066 1
* 10660 5
* 20683 17
= 23516 1
+ 1165 158
+ 5763 156
= 23519 1
+ 5 158
+ 17 156
= 23522 25
refl 23521
law 23524
subst 23523 158 7320 21847 23525
+ 1 156
= 23519 23527
refl 23518
law 23529
subst 23528 1165 5 12980 23530
subst 23520 23521 23390 23526 23531
spec 22003 5 22004
subst 23517 23518 23390 23532 23533
= 23066 7318
refl 23075
law 23536
subst 23535 328 10660 21488 23537
subst 23514 23515 23390 23534 23538
refl 23511
law 23540
subst 23513 23075 23390 23539 23541
* 1 23066
= 23219 23543
refl 23213
law 23545
subst 23544 178 4722 5724 23546
subst 23221 23511 23391 23542 23547
subst 23221 23391 23232 23510 23548
subst 23221 23232 23223 23389 23549
subst 23221 23223 16612 23229 23550
subst 23220 23213 16612 23551 23546
* 19132 1
= 23553 23093
= 1 23216
= 23216 1
* 987 328
* 23557 16612
* 1203 365
* 23559 19132
* 1 19132
= 23560 23561
= 1212 23150
spec 66 987 2897
spec 23563 328 23564
refl 23558
law 23566
subst 23562 23557 16612 23565 23567
= 1 23560
* 23559 1
* 1203 642
= 23570 23571
* 2847 1
* 1646 59
= 23573 23574
all 23575
spec 86 987 2897
spec 23576 328 23577
spec 23572 16612 23578
subst 23569 23558 23214 23579 23567
subst 23556 23558 23033 23568 23580
refl 23214
law 23582
subst 23555 23214 23033 23581 23583
refl 23034
law 23585
subst 23554 23033 23214 23584 23586
subst 23218 16612 23213 23552 23587
* 23066 1
* 18211 23589
* 23219 1212
= 23590 23591
* 18257 59
* 639 1990
= 23593 23594
all 23595
* 7589 59
* 2103 70
= 23597 23598
all 23599
all 23600
spec 1359 178 2897
spec 23601 987 23602
spec 23596 23075 23603
spec 23592 23076 23604
subst 23212 23215 23034 23588 23605
refl 23097
law 23607
subst 23211 23097 23034 23606 23608
refl 23091
law 23610
subst 23210 23034 23097 23609 23611
subst 23096 23099 23082 23208 23612
+ 23088 1
= 23089 23614
refl 23087
law 23616
subst 23615 23032 23035 2897 23617
subst 23090 23091 23082 23613 23618
+ 23068 1
* 19133 23620
+ 23088 23186
= 23621 23622
* 23056 8
+ 23057 23192
= 23624 23625
all 23626
spec 74 16613 2897
spec 23627 23077 23628
spec 23623 1 23629
subst 23085 23087 23082 23619 23630
mp 23083 23084 23631
intro 23632
mp 23074 23079 23633
intro 23634
mp 23065 2897 23635
intro 23636
gen 23637
mp 23038 23054 23638
intro 23639
dne 23640
mp 23031 2897 23641
intro 23642
gen 23643
mp 22977 23022 23644
intro 23645
dne 23646
mp 22974 2897 23647
intro 23648
gen 23649
mp 290 2897 23650
intro 23651
dne 23652
intro 23653
intro 23654
intro 23655
intro 23656
gen 23657
gen 23658
gen 23659
gen 23660
mp 1401 22964 23661
intro 23662
* 658 69
= 23664 1
* 122 83
* 122 69
* 137 23667
= 23668 1
* 122 21429
* 156 158
= 1 23671
spec 23291 70 23292
refl 1355
law 23674
subst 23672 1355 23670 23673 23675
= 23668 786
= 23667 1
* 17 158
= 1 23679
= 23679 1
= 23679 70
refl 21429
law 23683
subst 23682 70 7318 7363 23684
subst 23681 22907 22770 22928 23685
subst 23680 21429 22770 23686 23684
* 17 64
= 23261 1
* 1 69
= 23270 59
refl 23690
law 23692
subst 23691 69 7500 7521 23693
* 7318 5
spec 22528 5 22529
* 70 5
= 23282 7318
refl 23697
law 23699
subst 23698 70 7318 7363 23700
= 1 23282
spec 7465 5 22538
subst 23702 23697 23688 23703 23700
subst 23689 23697 23695 23701 23704
subst 23689 23695 23690 23696 23705
subst 23689 23690 22770 23694 23706
= 23667 597
refl 83
law 23709
subst 23708 59 64 22509 23710
subst 23678 23688 22770 23707 23711
subst 23678 22770 21429 23687 23712
refl 23666
law 23714
subst 23677 83 21429 23713 23715
subst 23669 23670 1355 23676 23716
spec 21821 59 21824
subst 23665 23666 1355 23717 23718
gen 23719
gen 23720
gen 23721
gen 23722
mp 1360 23663 23723
intro 23724
* 178 1
* 17 453
s 23727
= 23726 23728
imp 23729 89
all 23730
imp 23731 89
s 59
* 6 23733
= 23734 1347
spec 23730 23733 2897
s 64
* 203 23737
* 1 5869
s 23739
= 23738 23740
* 6 5
s 23742
* 1238 23743
= 23744 1
+ 5869 23739
+ 5869 23746
+ 5869 23747
+ 1 23748
+ 1 23749
+ 1 23750
+ 51 23751
+ 51 23752
* 203 6035
s 23754
* 6 302
s 23756
= 1 23757
= 23757 1
+ 23752 51
+ 299 1346
+ 299 23761
+ 299 23762
+ 5 23763
+ 5 23764
+ 5 23765
+ 51 23766
+ 23767 51
= 23768 1
+ 23751 51
+ 51 23770
+ 23766 51
+ 51 23772
= 23773 279
= 23772 1
+ 51 23750
+ 1 23776
spec 11379 23750 11381
+ 23750 51
+ 1 23779
+ 23765 51
+ 5 23781
= 23782 8
= 23781 1
+ 51 23749
+ 1 23785
spec 11379 23749 11381
+ 23749 51
+ 1 23788
+ 23764 51
+ 5 23790
= 23791 8
= 23790 1
+ 51 23748
+ 1 23794
spec 11379 23748 11381
+ 23748 51
+ 1 23797
+ 23763 51
+ 5 23799
= 23800 8
= 23799 1
+ 51 23747
+ 5869 23803
+ 299 279
+ 51 308
= 23805 23806
+ 453 8
+ 5 454
= 23808 23809
all 23810
spec 34 5869 2897
spec 23811 51 23812
spec 23807 23747 23813
+ 23747 51
+ 5869 23815
+ 23762 51
+ 299 23817
= 23818 308
= 23817 1
+ 51 23746
+ 5869 23821
spec 23807 23746 23813
+ 23746 51
+ 5869 23824
+ 23761 51
+ 299 23826
= 23827 308
= 23826 1
+ 51 23739
+ 5869 23830
spec 23807 23739 23813
+ 23739 51
+ 5869 23833
+ 1346 51
+ 299 23835
= 23836 308
+ 1346 1
+ 1 1346
= 23838 23839
spec 15 23739 2897
spec 23840 51 23841
refl 23834
law 23843
subst 23837 23833 23830 23842 23844
+ 23761 1
+ 299 23838
= 23846 23847
+ 453 5
+ 23849 1
= 23850 23808
all 23851
spec 23 5869 2897
spec 23852 23739 23853
spec 23848 51 23854
subst 23829 23834 23831 23845 23855
subst 23829 23831 23821 23832 23856
refl 23825
law 23858
subst 23828 23824 23821 23857 23859
+ 23762 1
+ 299 23846
= 23861 23862
spec 23852 23746 23853
spec 23863 51 23864
subst 23820 23825 23822 23860 23865
subst 23820 23822 23803 23823 23866
refl 23816
law 23868
subst 23819 23815 23803 23867 23869
+ 23763 1
+ 299 23861
= 23871 23872
spec 23852 23747 23853
spec 23873 51 23874
subst 23802 23816 23804 23870 23875
subst 23802 23804 23794 23814 23876
refl 23798
law 23878
subst 23801 23797 23794 23877 23879
+ 23764 1
+ 5 23871
= 23881 23882
spec 22 23748 13916
spec 23883 51 23884
subst 23793 23798 23795 23880 23885
subst 23793 23795 23785 23796 23886
refl 23789
law 23888
subst 23792 23788 23785 23887 23889
+ 23765 1
+ 5 23881
= 23891 23892
spec 22 23749 13916
spec 23893 51 23894
subst 23784 23789 23786 23890 23895
subst 23784 23786 23776 23787 23896
refl 23780
law 23898
subst 23783 23779 23776 23897 23899
+ 23766 1
+ 5 23891
= 23901 23902
spec 22 23750 13916
spec 23903 51 23904
subst 23775 23780 23777 23900 23905
subst 23775 23777 23752 23778 23906
refl 23771
law 23908
subst 23774 23770 23752 23907 23909
+ 23767 1
+ 51 23901
= 23911 23912
spec 5953 23751 5954
spec 23913 51 23914
subst 23769 23771 23753 23910 23915
s 23752
= 1 23768
+ 23752 0
s 23919
+ 23767 0
s 23921
= 23922 203
add0 23752
law 23924
refl 23920
law 23926
subst 23923 23919 23752 23925 23927
addS 23752 0
law 23929
subst 23769 23920 23917 23928 23930
refl 23760
law 23932
subst 23918 23760 23917 23931 23933
= 23757 203
= 23756 1
* 279 5881
* 5892 6017
= 23938 1
+ 1 23747
+ 5881 23940
+ 5 23762
+ 6017 23942
= 23943 1
+ 5880 23940
+ 51 23945
+ 6016 23942
+ 51 23947
= 23948 279
= 23947 1
+ 5879 23940
+ 1 23951
+ 6015 23942
+ 5 23953
= 23954 8
= 23953 1
+ 5869 23940
+ 1 23957
+ 299 23942
+ 5 23959
= 23960 8
+ 299 8
+ 5 308
= 23962 23963
spec 23811 1 23812
spec 23964 23747 23965
refl 23958
law 23967
subst 23961 23957 23749 23966 23968
+ 6015 1
= 23970 23963
spec 22 5869 13916
spec 23971 23940 23972
subst 23956 23958 23750 23969 23973
refl 23952
law 23975
subst 23955 23951 23750 23974 23976
+ 6016 1
+ 5 23970
= 23978 23979
spec 22 5879 13916
spec 23980 23940 23981
subst 23950 23952 23751 23977 23982
refl 23946
law 23984
subst 23949 23945 23751 23983 23985
+ 51 23978
= 6019 23987
spec 5953 5880 5954
spec 23988 23940 23989
subst 23944 23946 23752 23986 23990
* 51 5881
* 1 5881
+ 23992 23993
* 51 6017
* 5 6017
+ 23995 23996
= 23997 1
+ 5881 23993
+ 6017 23996
= 24000 6019
= 23996 1
* 1 5880
+ 52 24003
* 5 6016
+ 6054 24005
= 24006 1
+ 1 24003
+ 5 24005
= 24009 8
= 24005 1
* 1 5879
+ 5869 24012
* 5 6015
+ 299 24014
= 24015 308
* 5 8
+ 299 59
= 24017 24018
spec 73 1 6064
spec 24019 5869 24020
refl 24013
law 24022
subst 24016 24012 23746 24021 24023
spec 24019 5879 24020
subst 24011 24013 23747 24024 24025
refl 24008
law 24027
subst 24010 24003 23747 24026 24028
+ 1 24005
= 24006 24030
refl 24004
law 24032
subst 24031 52 1 6057 24033
subst 24007 24008 23940 24029 24034
spec 6063 5880 6065
subst 24002 24004 23940 24035 24036
refl 23999
law 24038
subst 24001 23993 23940 24037 24039
+ 1 23996
= 23997 24041
= 23995 1
* 51 5880
+ 280 24044
* 51 6016
+ 280 24046
= 24047 1
+ 51 24044
+ 51 24046
= 24050 279
= 24046 1
* 51 5879
+ 55 24053
* 51 6015
+ 1165 24055
= 24056 1
+ 1 24053
+ 5 24055
= 24059 8
= 24055 1
* 51 5869
+ 55 24062
* 51 299
+ 1165 24064
= 24065 1
+ 1 24062
+ 5 24064
= 24068 8
spec 56 5869 2897
refl 24067
law 24071
subst 24069 24062 5869 24070 24072
+ 1 24064
= 24065 24074
refl 24063
law 24076
subst 24075 55 1 5909 24077
subst 24066 24067 5879 24073 24078
spec 6094 1 6095
spec 6093 5869 24080
subst 24061 24063 5879 24079 24081
refl 24058
law 24083
subst 24060 24053 5879 24082 24084
+ 1 24055
= 24056 24086
refl 24054
law 24088
subst 24087 55 1 5909 24089
subst 24057 24058 5880 24085 24090
spec 6093 5879 24080
subst 24052 24054 5880 24091 24092
refl 24049
law 24094
subst 24051 24044 5880 24093 24095
+ 1 24046
= 24047 24097
refl 24045
law 24099
subst 24098 280 51 6085 24100
subst 24048 24049 5881 24096 24101
spec 6090 5880 6096
subst 24043 24045 5881 24102 24103
refl 23994
law 24105
subst 24042 23992 5881 24104 24106
subst 23998 23999 23941 24040 24107
spec 5915 5881 5918
subst 23939 23994 23941 24108 24109
subst 23939 23941 23752 23991 24110
* 279 6035
* 5892 302
= 24113 5913
refl 24112
law 24115
subst 24114 6035 5881 6118 24116
* 1 302
= 23756 24118
refl 23754
law 24120
subst 24119 203 279 5996 24121
subst 23936 24112 23937 24117 24122
subst 23936 23937 23752 24111 24123
refl 23755
law 24125
subst 23935 23754 23752 24124 24126
subst 23759 23917 23760 23934 24127
subst 23759 23760 23753 23916 24128
subst 23758 23755 23753 24129 24126
+ 51 5879
* 5890 24131
+ 51 6015
* 5893 24133
= 24134 1
+ 1 23940
+ 51 24136
+ 24131 24137
+ 5 23942
+ 51 24139
+ 24133 24140
= 24141 1
+ 5879 24137
+ 51 24143
+ 6015 24140
+ 51 24145
= 24146 279
= 24145 1
+ 5869 24137
+ 1 24149
+ 299 24140
+ 5 24151
= 24152 8
= 24151 1
+ 5869 24136
+ 51 24155
+ 299 24139
+ 51 24157
= 24158 279
= 24157 1
spec 23964 23940 23965
subst 24160 23958 23750 23969 24161
refl 24156
law 24163
subst 24159 24155 23750 24162 24164
spec 23807 24136 23813
subst 24154 24156 23776 24165 24166
refl 24150
law 24168
subst 24153 24149 23776 24167 24169
spec 23971 24137 23972
subst 24148 24150 23777 24170 24171
subst 24148 23777 23752 23778 24172
refl 24144
law 24174
subst 24147 24143 23752 24173 24175
+ 24133 1
+ 51 23970
= 24177 24178
spec 5953 5879 5954
spec 24179 24137 24180
subst 24142 24144 23753 24176 24181
* 51 24131
* 279 24131
+ 24183 24184
* 51 24133
* 5892 24133
+ 24186 24187
= 24188 1
+ 24131 24184
+ 24133 24187
= 24191 24177
= 24187 1
+ 1 23746
+ 24131 24194
+ 5 23761
+ 24133 24196
= 24197 1
+ 5879 24194
+ 51 24199
+ 6015 24196
+ 51 24201
= 24202 279
= 24201 1
+ 5869 24194
+ 1 24205
+ 299 24196
+ 5 24207
= 24208 8
spec 23964 23746 23965
refl 24206
law 24211
subst 24209 24205 23940 24210 24212
spec 23971 24194 23972
subst 24204 24206 24136 24213 24214
refl 24200
law 24216
subst 24203 24199 24136 24215 24217
spec 24179 24194 24180
subst 24198 24200 24137 24218 24219
* 1 24131
+ 24183 24221
* 5 24133
+ 24186 24223
= 24224 1
+ 24131 24221
+ 24133 24223
= 24227 24177
= 24223 1
+ 52 24012
+ 6054 24014
= 24231 1
+ 1 24012
+ 5 24014
= 24234 8
refl 24233
law 24236
subst 24235 24012 23746 24021 24237
+ 1 24014
= 24231 24239
refl 24230
law 24241
subst 24240 52 1 6057 24242
subst 24232 24233 24194 24238 24243
spec 6063 5879 6065
subst 24229 24230 24194 24244 24245
refl 24226
law 24247
subst 24228 24221 24194 24246 24248
+ 1 24223
= 24224 24250
= 24186 1
+ 280 24053
+ 280 24055
= 24254 1
+ 51 24053
+ 51 24055
= 24257 279
refl 24256
law 24259
subst 24258 24053 5879 24082 24260
= 24254 24086
refl 24253
law 24263
subst 24262 280 51 6085 24264
subst 24255 24256 24131 24261 24265
spec 6090 5879 6096
subst 24252 24253 24131 24266 24267
refl 24222
law 24269
subst 24251 24183 24131 24268 24270
subst 24225 24226 24195 24249 24271
spec 5915 24131 5918
subst 24193 24222 24195 24272 24273
subst 24193 24195 24137 24220 24274
refl 24190
law 24276
subst 24192 24184 24137 24275 24277
+ 1 24187
= 24188 24279
refl 24185
law 24281
subst 24280 24183 24131 24268 24282
subst 24189 24190 24138 24278 24283
spec 5932 24131 5933
subst 24135 24185 24138 24284 24285
subst 24135 24138 23753 24182 24286
* 203 1
s 24288
* 5890 24289
* 5893 23743
= 24291 5930
= 23743 1
+ 5879 51
+ 6015 51
= 24295 1
+ 51 5869
+ 1 24297
spec 11379 5869 11381
+ 5869 51
+ 1 24300
+ 299 51
+ 5 24302
= 24303 8
= 308 5907
spec 15 5869 2897
spec 24305 51 24306
refl 24301
law 24308
subst 24304 24300 24297 24307 24309
spec 23971 51 23972
subst 24296 24301 24298 24310 24311
subst 24296 24298 24131 24299 24312
s 5879
= 1 24295
+ 5879 0
s 24316
+ 6015 0
s 24318
= 24319 203
add0 5879
law 24321
refl 24317
law 24323
subst 24320 24316 5879 24322 24324
addS 5879 0
law 24326
subst 24296 24317 24314 24325 24327
refl 24294
law 24329
subst 24315 24294 24314 24328 24330
= 23743 203
= 23742 1
= 23742 64
refl 24288
law 24335
subst 24334 203 279 5996 24336
subst 24333 5896 5879 5920 24337
refl 24289
law 24339
subst 24332 24288 5879 24338 24340
subst 24293 24314 24294 24331 24341
subst 24293 24294 24131 24313 24342
refl 24290
law 24344
subst 24292 24289 24131 24343 24345
* 1 23743
= 23744 24347
* 5882 24289
refl 24349
law 24350
subst 24348 5882 5890 6001 24351
subst 23745 24290 24132 24346 24352
subst 23745 24132 23753 24287 24353
subst 23745 23753 23755 24130 24354
subst 23741 203 5 5875 24355
mp 23735 23736 24356
intro 24357
mp 23732 2897 24358
intro 24359
gen 24360
mp 206 5841 24361
intro 24362
dne 24363
intro 24364
gen 24365
mp 1353 23725 24366
intro 24367
imp 1334 89
all 24369
= 19518 17
imp 24371 89
all 24372
imp 24373 89
imp 24374 89
imp 1573 24375
imp 24376 89
imp 24377 89
all 24378
imp 24379 89
spec 537 5872 2897
spec 24380 17 24381
imp 1581 89
all 24383
imp 24384 89
spec 24383 1 2897
imp 19525 1581
* 1381 1
+ 24388 5
= 24389 987
imp 24390 89
all 24391
imp 24392 89
imp 24393 89
imp 16329 24394
imp 24395 89
imp 24396 16338
all 24397
= 1327 1203
imp 24399 89
all 24400
imp 24401 89
imp 24402 89
imp 1189 24403
imp 24404 89
= 1203 1191
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
imp 1189 24410
imp 24411 89
imp 24405 24412
all 24413
all 24414
spec 1338 122 2897
spec 24415 17 24416
spec 24398 5 24417
spec 24387 1 24418
mp 1334 24419 2897
mp 1198 24386 24420
intro 24421
mp 24385 2897 24422
intro 24423
gen 24424
mp 24370 24382 24425
intro 24426
dne 24427
gen 24428
gen 24429
gen 24430
mp 1345 24368 24431
intro 24432
mp 1333 2897 19664
intro 24434
dne 24435
mp 1189 2897 24436
mp 1331 2897 2897
intro 24438
intro 24439
mp 1333 2897 24440
intro 24441
dne 24442
spec 1456 1 2897
= 1 19677
subst 24445 1327 137 2897 19685
subst 9065 1327 1191 19686 24446
mp 1192 24444 24447
intro 24448
mp 1458 2897 24449
intro 24450
gen 24451
mp 1330 24443 24452
intro 24453
dne 24454
mp 1195 24437 24455
intro 24456
intro 24457
gen 24458
gen 24459
gen 24460
gen 24461
mp 1339 24433 24462
intro 24463
= 8 328
imp 24465 89
all 24466
imp 24467 89
imp 24468 252
imp 429 24469
all 24470
imp 24471 1315
imp 24472 89
imp 24473 89
imp 429 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 1323 24479
all 24480
imp 748 252
imp 429 24482
all 24483
imp 24484 210
imp 24485 89
imp 24486 89
imp 429 24487
imp 24488 89
imp 24489 89
all 24490
imp 24491 89
ind 1323
= 59 178
imp 24494 89
all 24495
imp 24496 89
imp 748 24497
imp 429 24498
all 24499
imp 112 89
imp 24500 24501
imp 24502 89
imp 24503 89
imp 519 24504
imp 24505 89
spec 24490 203 2897
mp 519 2897 22979
= 279 0
imp 24509 89
all 24510
imp 24511 89
spec 191 0 2897
imp 118 429
imp 374 24514
all 24515
spec 135 51 2897
spec 24516 1 24517
spec 24515 0 24518
mp 429 24519 2897
mp 748 24520 2897
mp 24512 24513 24521
intro 24522
dne 24523
intro 24524
intro 24525
gen 24526
mp 24500 2897 24527
mp 112 24528 19500
intro 24529
mp 24503 24508 24530
intro 24531
mp 24506 24507 24532
intro 24533
mp 24492 24493 24534
= 8 365
imp 24536 89
all 24537
imp 24538 89
imp 24539 252
imp 429 24540
all 24541
imp 24542 14082
imp 24543 89
imp 24544 89
imp 429 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
* 5 178
= 279 24551
imp 24552 89
all 24553
imp 24554 89
* 17 328
= 59 24556
imp 24557 89
all 24558
imp 24559 89
imp 24468 24560
imp 429 24561
all 24562
= 123 24551
imp 24564 89
all 24565
imp 24566 89
imp 24567 89
imp 24563 24568
imp 24569 89
imp 24570 89
imp 24555 24571
imp 24572 89
spec 24548 6112 2897
= 279 178
imp 24575 89
all 24576
imp 24577 89
spec 1298 1 2897
spec 1297 6 24579
mp 429 24580 2897
spec 519 5 2897
mp 24578 24581 24582
mp 24555 2897 24583
= 1 178
imp 24585 89
= 70 158
imp 24587 89
all 24588
imp 24589 89
imp 1047 24590
spec 1306 1 2897
spec 1305 5 24592
spec 24591 178 24593
imp 1368 235
imp 429 24595
spec 24596 1 2897
mp 429 24597 2897
spec 700 17 8540
spec 219 178 22301
mp 24468 24600 2897
mp 24586 24601 2897
mp 524 24599 24602
mp 1311 24598 24603
mp 252 24594 24604
mp 24560 2897 24605
intro 24606
= 64 24551
spec 24558 5 2897
= 7318 24556
subst 253 1 178 2897 5353
* 1 328
= 525 24612
spec 66 178 2897
spec 24613 5 24614
subst 24610 178 1 24611 24615
mp 24608 24609 24616
intro 24617
mp 24560 2897 24618
intro 24619
mp 24586 24607 24620
intro 24621
dne 24622
intro 24623
intro 24624
gen 24625
mp 24563 2897 24626
= 8 24551
imp 24628 89
all 24629
imp 24630 89
spec 13267 1 13268
spec 12921 6112 24632
mp 131 24633 2897
spec 435 1 2897
spec 434 6 24635
mp 24578 24636 24582
mp 24631 24634 24637
mp 24567 24627 24638
intro 24639
mp 24570 24584 24640
intro 24641
mp 24573 24574 24642
intro 24643
intro 24644
mp 131 2897 2897
intro 24646
intro 24647
mp 1316 2897 24648
intro 24649
dne 24650
mp 131 24645 24651
intro 24652
mp 1314 2897 2897
intro 24654
intro 24655
mp 1316 2897 24656
intro 24657
dne 24658
mp 1314 24653 24659
intro 24660
mp 1317 2897 2897
intro 24662
intro 24663
mp 1319 2897 24664
intro 24665
dne 24666
mp 1317 24661 24667
intro 24668
mp 1319 2897 18863
intro 24670
dne 24671
mp 429 24669 24672
intro 24673
mp 1320 24674 2897
mp 24550 2897 24675
intro 24676
gen 24677
mp 1322 2897 24678
intro 24679
dne 24680
intro 24681
gen 24682
mp 24481 24535 24683
gen 24684
mp 1325 24464 24685
intro 24686
= 786 567
imp 24688 89
all 24689
imp 24690 89
* 122 64
= 24692 69
spec 24689 64 2897
* 137 7500
= 24695 1
* 597 5
* 668 17
= 24698 7318
refl 24697
law 24700
subst 24699 597 17 2897 24701
= 1 24698
spec 21822 1 21823
spec 21359 5 24704
subst 24703 24697 24692 24705 24701
subst 24696 24697 69 24702 24706
mp 24693 24694 24707
intro 24708
mp 24691 2897 24709
intro 24710
gen 24711
mp 753 2897 24712
intro 24713
dne 24714
intro 24715
gen 24716
gen 24717
gen 24718
mp 1307 24687 24719
intro 24720
+ 280 1
= 24722 69
imp 24723 89
all 24724
imp 24725 89
= 24722 5
imp 24727 89
all 24728
imp 24729 89
imp 24730 429
imp 284 24731
spec 24516 280 24517
spec 24732 59 24733
= 51 280
imp 5346 429
spec 120 51 2897
spec 24736 280 24737
= 1 280
refl 280
law 24740
subst 24739 280 51 6085 24741
mp 24735 24738 24742
mp 284 24734 24743
= 24722 158
imp 24745 89
all 24746
imp 24747 89
imp 429 24748
imp 562 24749
= 20089 668
imp 24751 89
all 24752
imp 24753 89
imp 118 24754
imp 1364 24755
all 24756
spec 20104 5 20105
spec 24757 51 24758
spec 24750 1 24759
mp 374 24760 2897
mp 429 24761 2897
mp 24726 24744 24762
intro 24763
intro 24764
gen 24765
gen 24766
mp 1299 24721 24767
intro 24768
= 0 1172
imp 24770 89
all 24771
imp 24772 89
imp 24773 89
imp 1170 24774
imp 24775 89
imp 14142 2159
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
= 0 1248
imp 24782 89
all 24783
imp 24784 89
imp 24785 89
imp 1246 24786
imp 24787 89
imp 24781 24788
imp 24781 89
= 0 1262
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
imp 1261 24795
imp 24796 89
imp 24790 24797
imp 24798 89
imp 24789 24799
imp 24800 89
imp 18922 24801
imp 1183 24802
all 24803
all 24804
imp 24776 89
imp 24805 24806
imp 24807 89
imp 24808 89
imp 24776 24809
imp 24810 89
imp 24811 89
all 24812
imp 24813 89
spec 1287 0 2897
* 51 0
s 24816
= 279 24817
imp 24818 89
all 24819
imp 24820 89
* 1 24817
+ 24822 0
= 0 24823
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
imp 24821 24828
imp 24829 89
* 178 0
s 24831
= 7 24832
imp 24833 89
all 24834
imp 24835 89
* 1 24832
+ 24837 5
= 0 24838
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
imp 24836 24843
imp 24844 89
* 1240 0
s 24846
= 1239 24847
imp 24848 89
all 24849
imp 24850 89
* 1 24847
+ 24852 6
= 0 24853
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
imp 24851 24858
imp 24859 89
imp 1788 24860
= 7 24847
imp 24862 89
all 24863
imp 24864 89
+ 24852 5
= 0 24866
imp 24867 89
all 24868
imp 24869 89
imp 24870 89
imp 24865 24871
imp 24872 89
imp 1789 24873
imp 24874 89
imp 24861 24875
imp 24876 89
imp 24845 24877
imp 1183 24878
all 24879
all 24880
imp 24830 89
imp 24881 24882
imp 24883 89
imp 24884 89
imp 24830 24885
imp 24886 89
spec 24812 0 2897
= 7229 24817
spec 24819 0 2897
= 7229 1
= 1 24817
= 24817 203
mul0 51
law 24894
refl 24817
law 24896
subst 24893 24816 0 24895 24897
subst 24892 24817 51 24898 24897
subst 24891 51 24817 24899 7233
mp 24889 24890 24900
intro 24901
mp 24821 2897 24902
* 0 24817
+ 24904 0
= 0 24905
spec 24825 0 2897
= 1 24905
= 24905 1
= 24905 5980
= 24904 1
* 0 51
spec 49 51 2897
= 24904 48
refl 24904
law 24915
subst 24914 24817 51 24898 24916
subst 24911 24912 0 24913 24917
refl 24905
law 24919
subst 24910 24904 0 24918 24920
subst 24909 5419 0 5424 24921
subst 24908 24905 0 24922 24920
mp 24906 24907 24923
intro 24924
mp 24827 24903 24925
intro 24926
mp 24830 2897 24927
mp 24881 2897 17337
mp 24830 24929 24927
intro 24930
mp 24884 24928 24931
intro 24932
mp 24887 24888 24933
intro 24934
mp 24814 24815 24935
intro 24936
gen 24937
gen 24938
mp 1291 24769 24939
intro 24940
= 2265 2262
imp 6977 4860
imp 4860 6977
imp 24944 89
imp 24943 24945
spec 1143 17 2897
mp 4615 24947 2897
mp 24944 2897 2897
intro 24949
intro 24950
mp 24946 24948 24951
intro 24952
dne 24953
mp 4860 24954 2897
spec 6976 1 24955
mp 6956 24956 2897
subst 253 1 51 24957 5353
= 10071 1
= 1 2262
= 2262 1
= 9242 1
= 9250 25
refl 14852
law 24964
subst 24963 2761 5892 14438 24965
= 9984 9993
spec 20455 5 20456
spec 24967 51 24968
subst 24962 14852 14380 24966 24969
subst 24962 14380 14372 14389 24970
= 1 9242
= 14651 203
add0 2307
law 24974
refl 14897
law 24976
subst 24973 14896 2307 24975 24977
addS 2307 0
law 24979
subst 24962 14897 2308 24978 24980
refl 14847
law 24982
subst 24972 14847 2308 24981 24983
subst 24961 14847 14372 24971 24984
refl 2308
law 24986
subst 24960 2308 14372 24985 24987
= 10071 5941
refl 1103
law 24990
subst 24989 1102 2307 12996 24991
subst 24959 14847 14372 24971 24992
subst 24959 14372 2308 24988 24993
subst 24942 51 1 24958 24994
+ 2264 5
= 1 24996
imp 703 557
imp 712 14022
imp 24999 89
imp 25000 89
all 25001
imp 25002 89
imp 708 25003
imp 25004 89
imp 24998 25005
imp 25006 89
imp 6975 2266
imp 25007 25008
= 2265 633
imp 25010 89
imp 712 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 708 25016
imp 25017 89
imp 4576 25018
imp 25019 89
imp 703 4705
= 714 633
imp 25022 89
all 25023
imp 25024 89
imp 25025 89
imp 712 25026
imp 25027 89
imp 708 25028
imp 25029 89
imp 25021 25030
imp 25031 89
imp 25032 12820
imp 25020 25033
all 25034
= 568 987
imp 25036 89
imp 566 25037
imp 25038 89
imp 25039 89
all 25040
imp 25041 89
imp 562 25042
imp 25043 89
imp 558 25044
imp 25045 89
imp 557 3456
= 598 987
imp 25048 89
all 25049
imp 25050 89
imp 25051 89
imp 542 25052
imp 25053 89
imp 562 25054
imp 25055 89
imp 25047 25056
imp 25057 89
= 543 633
imp 25058 25059
imp 25046 25060
all 25061
all 25062
spec 698 17 2897
spec 25063 226 25064
spec 25035 5 25065
spec 25009 1 25066
mp 4634 25067 2897
mp 6956 25068 2897
refl 1146
law 25070
subst 24997 1146 17 25069 25071
subst 8126 1146 2308 24995 25072
mp 2309 2897 25073
intro 25074
gen 25075
mp 6958 6963 25076
intro 25077
dne 25078
intro 25079
intro 25080
intro 25081
gen 25082
gen 25083
mp 1164 24941 25084
intro 25085
spec 1135 1 2897
spec 1134 1 25087
mp 1121 25088 2897
spec 92 1 2897
mp 92 25089 25090
intro 25091
spec 1126 1 2897
mp 1122 2897 2897
intro 25094
intro 25095
mp 1125 25093 25096
intro 25097
dne 25098
spec 1100 1 2897
mp 1097 2897 2897
intro 25101
intro 25102
mp 1099 25100 25103
intro 25104
dne 25105
mp 1095 25106 2897
mp 1093 25099 25107
mp 1121 25092 25108
intro 25109
mp 1138 2897 25110
mp 1096 2897 2897
intro 25112
intro 25113
mp 1099 25100 25114
intro 25115
dne 25116
mp 1123 2897 2897
intro 25118
intro 25119
mp 1125 25093 25120
intro 25121
dne 25122
= 226 51
imp 25124 89
mp 256 2897 2897
intro 25126
intro 25127
mp 258 2897 25128
intro 25129
dne 25130
spec 255 226 25131
mp 738 25132 6908
= 51 226
spec 5348 226 5349
mp 502 2897 2897
intro 25136
intro 25137
mp 512 2897 25138
intro 25139
dne 25140
mp 502 25135 25141
subst 507 226 51 2897 4920
mp 25134 25142 25143
intro 25144
mp 25125 25133 25145
subst 507 226 1 25146 4920
mp 507 2897 25147
intro 25148
mp 1093 25099 25149
mp 1121 25123 25150
mp 1093 25117 25151
intro 25152
mp 1139 25111 25153
intro 25154
intro 25155
gen 25156
mp 1144 25086 25157
intro 25158
spec 1129 1 2897
mp 1121 25160 2897
subst 252 5 226 2897 2897
mp 738 25161 25162
intro 25163
intro 25164
intro 25165
gen 25166
gen 25167
mp 1136 25159 25168
intro 25169
mp 1121 25123 2897
mp 738 6820 2897
mp 734 25171 25172
intro 25173
intro 25174
gen 25175
mp 1130 25170 25176
intro 25177
= 17 1117
imp 25179 89
all 25180
imp 25181 89
= 122 1117
imp 25183 89
all 25184
imp 25185 89
= 17 1103
spec 25184 5 2897
= 1 10071
= 10071 2265
subst 253 1 51 6991 5353
subst 25190 51 1 25191 24991
subst 24959 1146 17 25069 25192
subst 25189 1103 17 25193 24991
mp 25187 25188 25194
intro 25195
mp 25186 2897 25196
intro 25197
gen 25198
mp 6958 6963 25199
intro 25200
dne 25201
mp 25182 2897 25202
intro 25203
gen 25204
mp 2896 2899 25205
intro 25206
dne 25207
intro 25208
mp 1122 2897 25209
subst 238 5 1117 2897 5523
spec 1115 1 2897
subst 1093 1117 5 25211 25212
mp 2795 2897 25213
intro 25214
gen 25215
mp 1120 2897 25216
intro 25217
dne 25218
intro 25219
mp 1123 25210 25220
intro 25221
gen 25222
mp 1127 25178 25223
intro 25224
imp 1114 1108
imp 1108 1114
imp 25227 89
imp 25226 25228
spec 743 1117 2897
mp 25226 2897 2897
intro 25231
intro 25232
mp 25229 25230 25233
intro 25234
dne 25235
mp 1114 25236 2897
mp 1108 12033 25237
intro 25238
gen 25239
mp 1116 25225 25240
intro 25241
= 713 10071
imp 25243 89
spec 1106 5 2897
spec 25244 1 25245
mp 1104 25246 2897
mp 89 2897 25247
intro 25248
gen 25249
mp 1106 2897 25250
intro 25251
dne 25252
intro 25253
gen 25254
mp 1110 25242 25255
intro 25256
imp 214 89
s 10071
+ 25259 1
= 25260 10071
imp 25261 89
all 25262
imp 25263 89
spec 191 1103 2897
= 10955 10071
imp 25266 89
all 25267
imp 25268 89
s 10057
+ 25270 1
= 25271 10057
imp 25272 89
all 25273
imp 25274 89
= 10084 5
imp 25276 89
all 25277
imp 25278 89
= 25271 5
imp 25280 89
all 25281
imp 25282 89
imp 25279 25283
imp 25275 25284
s 11067
+ 25286 1
= 25287 17
imp 25288 89
all 25289
imp 25290 89
= 25287 5
imp 25292 89
all 25293
imp 25294 89
imp 118 25295
imp 25291 25296
all 25297
s 1103
spec 135 25299 2897
spec 25298 1103 25300
spec 25285 1103 25301
= 13994 10071
imp 25303 89
all 25304
imp 25305 89
= 25260 1200
imp 25307 89
all 25308
imp 25309 89
= 25271 1214
imp 25311 89
all 25312
imp 25313 89
imp 14007 25283
imp 25314 25315
spec 25298 2275 25300
spec 25316 1103 25317
= 25299 2275
= 25259 1
imp 25320 25283
spec 120 25299 2897
spec 25321 2275 25322
+ 9239 51
= 25324 1
+ 51 9242
= 25326 279
refl 14848
law 25328
subst 25327 14847 14372 24971 25329
= 11360 11363
spec 5953 2307 5954
spec 25331 51 25332
subst 25325 14848 14373 25330 25333
s 14372
= 1 25324
+ 9239 0
s 25337
= 25338 203
add0 14372
law 25340
refl 14878
law 25342
subst 25339 14877 14372 25341 25343
addS 14372 0
law 25345
subst 25325 14878 25335 25344 25346
refl 14843
law 25348
subst 25336 14843 25335 25347 25349
= 25259 203
refl 25299
law 25352
subst 25351 1103 14372 24993 25353
subst 25320 25335 14843 25350 25354
subst 25320 14843 14373 25334 25355
subst 25320 14373 2275 14464 25356
mp 25319 25323 25357
mp 25310 25318 25358
= 1146 10071
imp 25360 89
all 25361
imp 25362 89
= 14003 2264
imp 25364 89
all 25365
imp 25366 89
= 2265 5
imp 25368 89
all 25369
imp 25370 89
imp 25371 14007
imp 25367 25372
spec 14050 713 14051
spec 25373 1103 25374
spec 14059 1 14077
mp 502 25376 14079
spec 293 1 2897
spec 292 5 25378
mp 25258 25379 2897
mp 196 25377 25380
mp 14633 25375 25381
imp 14911 25371
spec 120 713 2897
spec 25383 1103 25384
mp 1104 25385 2897
mp 25363 25382 25386
mp 25306 25359 25387
mp 25264 25302 25388
spec 102 1103 2897
mp 25269 25389 25390
mp 25264 25265 25391
mp 89 2897 25392
intro 25393
= 14798 2264
imp 25395 89
all 25396
imp 25397 89
spec 191 1102 2897
= 2265 2264
imp 25400 89
all 25401
imp 25402 89
= 14584 9601
imp 25404 89
all 25405
imp 25406 89
imp 12917 14810
imp 25407 25408
= 14227 17
imp 25410 89
all 25411
imp 25412 89
imp 118 14596
imp 25413 25414
all 25415
spec 135 2312 2897
spec 25416 1102 25417
spec 25409 1102 25418
= 1146 2264
imp 25420 89
all 25421
imp 25422 89
= 14798 1102
imp 25424 89
all 25425
imp 25426 89
= 14584 2264
imp 25428 89
all 25429
imp 25430 89
imp 25371 14810
imp 25431 25432
spec 25416 713 25417
spec 25433 1102 25434
= 2312 713
= 2270 1
imp 25437 14810
spec 120 2312 2897
spec 25438 713 25439
= 1 1102
subst 25441 713 1103 2897 14928
subst 25189 1103 14372 24993 24991
= 2270 203
refl 2312
law 25445
subst 25444 1102 2307 12996 25446
subst 25437 2308 14847 24984 25447
subst 25437 14847 14372 24971 25448
subst 25437 14372 1103 25443 25449
subst 25437 1103 713 25442 25450
mp 25436 25440 25451
mp 25427 25435 25452
spec 14066 1 14076
spec 14065 5 25454
mp 502 25455 14079
mp 214 25456 2897
mp 25423 25453 25457
mp 25398 25419 25458
spec 102 1102 2897
mp 25403 25459 25460
mp 25398 25399 25461
mp 89 2897 25462
intro 25463
mp 25258 25394 25464
intro 25465
dne 25466
intro 25467
gen 25468
gen 25469
mp 1107 25257 25470
intro 25471
imp 6956 726
spec 728 5 2897
spec 25473 1 25474
mp 725 25475 2897
imp 201 6857
imp 6857 201
imp 25478 89
imp 25477 25479
= 713 122
imp 25481 89
all 25482
imp 25483 89
imp 201 25484
imp 25484 201
imp 25486 89
imp 25485 25487
imp 25488 89
imp 6956 25489
= 70 137
imp 25491 89
all 25492
imp 25493 89
imp 201 25494
imp 25494 201
imp 25496 89
imp 25495 25497
imp 25498 89
imp 1077 25499
all 25500
spec 1055 5 2897
spec 25501 226 25502
spec 25490 1 25503
mp 725 25504 2897
mp 25477 2897 2897
intro 25506
intro 25507
mp 25480 25505 25508
intro 25509
dne 25510
mp 201 25511 2897
mp 6857 6882 25512
mp 2718 2897 25513
intro 25514
mp 202 25476 25515
intro 25516
gen 25517
intro 25518
mp 1096 2897 25519
= 0 51
= 279 51
imp 25522 89
all 25523
imp 25524 89
imp 429 5161
spec 199 0 2897
spec 25526 51 25527
spec 519 0 2897
mp 25525 25528 25529
spec 7049 1 2897
mp 725 25531 2897
imp 6956 201
all 25533
imp 2718 25534
imp 25534 2718
imp 25536 89
imp 25535 25537
spec 1091 5 2897
mp 25535 2897 2897
intro 25540
intro 25541
mp 25538 25539 25542
intro 25543
dne 25544
mp 2718 25545 2897
spec 25533 1 25546
mp 725 25547 2897
subst 253 1 0 25548 5353
subst 5160 1 51 25532 25549
mp 25521 25530 25550
mp 89 2897 25551
intro 25552
gen 25553
mp 7046 7048 25554
intro 25555
dne 25556
intro 25557
intro 25558
mp 1097 25520 25559
intro 25560
gen 25561
mp 1101 25472 25562
intro 25563
+ 122 69
+ 0 70
= 25565 25566
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
imp 627 201
all 25574
imp 429 25575
imp 25573 25576
spec 1083 1 2897
spec 1082 0 25578
spec 25577 226 25579
mp 6354 25580 6909
= 7226 226
spec 706 51 2897
mp 25582 25583 7243
intro 25584
mp 708 25581 25585
intro 25586
mp 1087 2897 25587
spec 25533 1 2897
mp 725 25589 2897
subst 6204 1 0 25590 7093
mp 6828 2897 25591
intro 25592
gen 25593
mp 7046 7048 25594
intro 25595
dne 25596
mp 6354 6821 25597
mp 738 6820 25598
intro 25599
mp 1088 25588 25600
intro 25601
gen 25602
mp 1092 25564 25603
intro 25604
imp 566 114
imp 13017 25606
imp 910 25607
all 25608
spec 900 5 2897
spec 25609 1 25610
spec 898 17 25611
+ 633 158
= 25613 808
imp 25614 89
all 25615
imp 25616 89
imp 25617 89
all 25618
imp 25619 89
+ 987 786
= 785 25621
imp 25622 89
all 25623
imp 25624 89
imp 25625 89
all 25626
imp 25627 89
+ 987 668
= 25629 787
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
imp 25636 794
imp 25628 25637
+ 122 990
= 6524 25639
imp 25640 89
all 25641
imp 25642 89
imp 25643 89
all 25644
imp 25645 89
= 6524 3438
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
all 25651
imp 25652 89
imp 3445 25653
imp 25646 25654
all 25655
all 25656
spec 922 5 2897
spec 25657 1 25658
spec 920 122 25659
spec 25638 17 25660
imp 557 4705
= 598 633
imp 25663 89
all 25664
imp 25665 89
imp 25666 89
imp 542 25667
imp 25668 89
imp 562 25669
imp 25670 89
imp 25662 25671
imp 25672 89
= 795 25621
imp 25674 89
all 25675
imp 25676 89
imp 25677 89
all 25678
imp 25679 89
imp 25673 25680
imp 420 3456
= 616 987
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
imp 291 25687
imp 25688 89
imp 374 25689
imp 25690 89
imp 25682 25691
imp 25692 89
+ 1203 597
= 773 25694
imp 25695 89
all 25696
imp 25697 89
imp 25698 89
all 25699
imp 25700 89
imp 25693 25701
all 25702
spec 818 122 2897
spec 25703 5 25704
spec 25681 1 25705
mp 1077 25706 2897
mp 7086 25661 25707
mp 25620 25708 2897
mp 815 25612 25709
mp 1074 2897 2897
intro 25711
intro 25712
mp 1076 2897 25713
intro 25714
dne 25715
imp 1782 429
imp 20078 25717
spec 24516 178 24517
spec 25718 5 25719
imp 107 519
spec 185 0 2897
spec 25721 17 25722
spec 107 17 2897
mp 13050 25723 25724
mp 20074 25720 25725
mp 22081 25726 2897
mp 374 25716 25727
mp 291 2897 2897
intro 25729
intro 25730
mp 1072 25728 25731
intro 25732
dne 25733
mp 291 25710 25734
mp 22081 25735 2897
intro 25736
gen 25737
intro 25738
intro 25739
gen 25740
gen 25741
gen 25742
mp 1084 25605 25743
intro 25744
+ 137 158
= 25746 774
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
all 25751
imp 25752 89
= 795 4617
imp 25754 89
all 25755
imp 25756 89
imp 25757 89
all 25758
imp 25759 89
imp 25760 762
spec 783 5 2897
spec 25761 17 25762
= 4654 787
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
all 25768
imp 25769 89
= 2785 834
imp 25771 89
all 25772
imp 25773 89
imp 25774 89
all 25775
imp 25776 89
imp 910 25777
all 25778
spec 806 5 2897
spec 25779 1 25780
spec 804 17 25781
+ 633 786
= 795 25783
imp 25784 89
all 25785
imp 25786 89
imp 25787 89
all 25788
imp 25789 89
imp 609 25790
spec 7023 5 7024
spec 25791 1 25792
mp 627 25793 2897
mp 815 25782 25794
subst 25770 1 0 2897 25795
mp 25753 25763 25796
intro 25797
mp 1048 2897 25798
imp 557 201
= 598 0
imp 25801 89
all 25802
imp 25803 89
imp 25804 89
imp 542 25805
imp 25806 89
imp 562 25807
imp 25808 89
imp 25800 25809
imp 25810 89
imp 25811 89
all 25812
imp 1040 89
all 25814
imp 25815 89
spec 631 0 2897
spec 25816 5 25817
imp 4489 201
+ 786 5
= 25820 0
imp 25821 89
all 25822
imp 25823 89
imp 25824 89
imp 566 25825
imp 25826 89
imp 1364 25827
imp 25828 89
imp 25819 25829
imp 25830 89
imp 25831 201
spec 1042 17 2897
spec 25832 1 25833
mp 25811 25834 2897
imp 4661 114
imp 114 4661
imp 25837 89
imp 25836 25838
= 17 137
imp 4489 25840
+ 786 122
= 25842 633
imp 25843 89
all 25844
imp 25845 89
imp 25846 89
imp 13195 25847
imp 25848 89
imp 1364 25849
imp 25850 89
imp 25841 25851
imp 25852 89
imp 4720 675
imp 675 4720
imp 25855 89
imp 25854 25856
imp 25857 89
imp 25831 25858
imp 25853 25859
imp 951 8334
= 962 987
imp 25862 89
all 25863
imp 25864 89
imp 25865 89
imp 961 25866
imp 25867 89
imp 957 25868
imp 25869 89
imp 25861 25870
imp 25871 89
imp 951 201
= 975 0
imp 25874 89
all 25875
imp 25876 89
imp 25877 89
imp 667 25878
imp 25879 89
imp 957 25880
imp 25881 89
imp 25873 25882
imp 25883 89
+ 1203 988
= 25885 4505
imp 25886 89
all 25887
imp 25888 89
imp 25889 89
all 25890
imp 25891 89
imp 25892 114
imp 114 25892
imp 25894 89
imp 25893 25895
imp 25896 89
imp 25884 25897
imp 25872 25898
all 25899
imp 2130 8378
= 14119 1203
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
imp 1639 25906
imp 25907 89
imp 2136 25908
imp 25909 89
imp 25901 25910
imp 25911 89
imp 2130 238
= 2141 122
imp 25914 89
all 25915
imp 25916 89
imp 25917 89
imp 2140 25918
imp 25919 89
imp 2136 25920
imp 25921 89
imp 25913 25922
imp 25923 89
+ 1646 2837
+ 137 1212
= 25925 25926
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
imp 25933 114
imp 114 25933
imp 25935 89
imp 25934 25936
imp 25937 89
imp 25924 25938
imp 25912 25939
all 25940
all 25941
imp 1199 952
= 14147 137
imp 25944 89
all 25945
imp 25946 89
imp 25947 89
imp 2056 25948
imp 25949 89
imp 1207 25950
imp 25951 89
imp 25943 25952
imp 25953 89
imp 1199 238
= 1213 122
imp 25956 89
all 25957
imp 25958 89
imp 25959 89
imp 1211 25960
imp 25961 89
imp 1207 25962
imp 25963 89
imp 25955 25964
imp 25965 89
= 4062 5206
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
all 25971
imp 25972 89
imp 25973 114
imp 114 25973
imp 25975 89
imp 25974 25976
imp 25977 89
imp 25966 25978
imp 25954 25979
all 25980
all 25981
all 25982
spec 1009 17 2897
spec 25983 122 25984
spec 25942 0 25985
spec 25900 5 25986
spec 25860 1 25987
mp 1023 25988 2897
mp 25811 25989 2897
mp 25836 2897 2897
intro 25991
intro 25992
mp 25839 25990 25993
intro 25994
dne 25995
= 597 137
imp 25997 89
all 25998
imp 25999 89
= 786 5
imp 26001 89
all 26002
imp 26003 89
= 2785 4713
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
all 26009
imp 26010 89
imp 26004 26011
spec 853 17 2897
spec 26012 122 26013
mp 26000 26014 2897
mp 4661 25996 26015
subst 675 1 0 25835 26016
mp 420 2897 26017
intro 26018
gen 26019
mp 25813 25818 26020
intro 26021
dne 26022
intro 26023
mp 1049 25799 26024
intro 26025
intro 26026
gen 26027
gen 26028
gen 26029
mp 1056 25745 26030
intro 26031
= 0 0
imp 420 26033
+ 70 0
= 26035 0
imp 26036 89
all 26037
imp 26038 89
imp 26039 89
imp 374 26040
imp 26041 89
imp 374 26042
imp 26043 89
imp 26034 26044
imp 26045 89
= 1012 0
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
imp 895 26051
imp 26052 89
imp 562 26053
imp 26054 89
imp 558 26055
imp 26056 89
imp 25811 114
imp 26057 26058
imp 4489 420
+ 786 17
= 26061 0
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
imp 13017 26066
imp 26067 89
imp 1364 26068
imp 26069 89
imp 26060 26070
imp 26071 89
imp 25831 114
imp 26072 26073
all 26074
all 26059
all 26076
spec 1028 0 2897
spec 26077 5 26078
spec 26075 1 26079
spec 26059 0 26080
mp 1040 26081 2897
intro 5180
mp 26034 2897 26083
mp 374 2897 2897
* 5 0
+ 26086 0
= 26087 0
spec 26037 0 2897
+ 5857 0
= 26090 1
= 26090 5980
mul0 5
law 26093
refl 26087
law 26095
subst 26092 26086 0 26094 26096
subst 26091 5419 0 5424 26097
mp 26088 26089 26098
intro 26099
mp 26039 26085 26100
intro 26101
intro 26102
mp 26043 26084 26103
intro 26104
mp 26046 26082 26105
intro 26106
gen 26107
gen 26108
mp 1043 26032 26109
intro 26110
imp 557 89
imp 13195 1014
imp 26113 89
= 26061 633
imp 26115 89
all 26116
imp 26117 89
imp 26118 89
imp 13017 26119
imp 26120 89
imp 657 26116
imp 26122 89
imp 15608 89
imp 114 26124
+ 668 122
= 26126 633
imp 26127 89
imp 13832 26128
imp 26129 89
= 2154 987
imp 26131 89
all 26132
imp 26133 89
+ 7323 137
= 26135 987
imp 26136 89
imp 26134 26137
imp 26138 89
= 14554 987
imp 26140 89
imp 2140 26141
imp 26142 89
imp 4949 89
imp 37 26144
imp 26145 89
imp 26143 26146
imp 26139 26147
= 1227 1203
imp 26149 89
all 26150
imp 26151 89
+ 7325 633
= 26153 1203
imp 26154 89
imp 26152 26155
imp 26156 89
= 14209 1203
imp 26158 89
imp 1211 26159
imp 26160 89
imp 9065 89
imp 674 26162
imp 26163 89
imp 26161 26164
imp 26157 26165
all 26166
* 1203 137
+ 26168 17
= 26169 1646
imp 26170 89
imp 7824 26171
imp 26172 89
+ 2837 1
= 26174 1646
imp 26175 89
imp 1989 26176
imp 26177 89
= 137 5
imp 26179 676
imp 26180 89
imp 26178 26181
imp 26173 26182
all 26183
all 26184
* 1646 122
+ 26186 17
= 26187 1679
imp 26188 89
imp 16611 26189
imp 26190 89
+ 2847 1
= 26192 1679
imp 26193 89
imp 1719 26194
imp 26195 89
imp 26196 678
imp 26191 26197
all 26198
all 26199
all 26200
= 659 2059
imp 26202 89
imp 657 26203
imp 26204 89
= 669 2059
imp 26206 89
imp 667 26207
imp 26208 89
imp 26209 678
imp 26205 26210
all 26211
all 26212
all 26213
all 26214
spec 685 633 2897
spec 26215 137 26216
spec 26201 5 26217
spec 26185 122 26218
spec 26167 1 26219
spec 26148 17 26220
mp 26130 26221 2897
mp 26123 26222 2897
mp 15608 2897 2897
intro 26224
intro 26225
mp 26125 26223 26226
intro 26227
dne 26228
intro 26229
mp 657 2897 2897
mp 26115 26231 2897
intro 26232
mp 26123 26230 26233
mp 15608 2897 26234
intro 26235
gen 26236
mp 26117 2897 26237
intro 26238
dne 26239
intro 26240
mp 26118 2897 2897
intro 26242
intro 26243
mp 26120 2897 26244
intro 26245
dne 26246
mp 26118 26241 26247
intro 26248
mp 13017 2897 2897
intro 26250
intro 26251
mp 26120 2897 26252
intro 26253
dne 26254
mp 13017 26249 26255
intro 26256
imp 4489 8305
imp 1364 26121
imp 26259 89
imp 26258 26260
mp 26259 2897 2897
intro 26262
intro 26263
mp 26261 2897 26264
intro 26265
dne 26266
mp 4489 2897 5181
intro 26268
mp 5155 5167 26269
mp 1364 26267 26270
mp 26121 26257 26271
intro 26272
mp 13195 2897 2897
mp 1013 26274 2897
intro 26275
mp 26114 26273 26276
mp 37 2897 26277
intro 26278
gen 26279
mp 1015 2897 26280
intro 26281
dne 26282
intro 26283
mp 1016 2897 2897
intro 26285
intro 26286
mp 1018 2897 26287
intro 26288
dne 26289
mp 1016 26284 26290
intro 26291
mp 895 2897 2897
intro 26293
intro 26294
mp 1018 2897 26295
intro 26296
dne 26297
mp 895 26292 26298
intro 26299
mp 1020 2897 2897
intro 26301
intro 26302
mp 1022 2897 26303
intro 26304
dne 26305
= 0 17
imp 26307 89
spec 5163 17 5164
mp 13050 26309 25724
subst 201 0 17 2897 5180
mp 557 2897 26311
intro 26312
mp 26308 26310 26313
mp 562 26306 26314
mp 1019 26300 26315
mp 114 2897 26316
intro 26317
mp 596 2897 2897
intro 26319
intro 26320
mp 608 2897 26321
intro 26322
dne 26323
mp 557 26324 2897
subst 253 1 122 26325 5353
mp 1011 2897 2897
intro 26327
intro 26328
mp 1022 2897 26329
intro 26330
dne 26331
mp 557 26332 2897
subst 675 122 1 26326 26333
mp 114 2897 26334
intro 26335
mp 26112 26318 26336
intro 26337
dne 26338
intro 26339
intro 26340
gen 26341
gen 26342
gen 26343
gen 26344
mp 1029 26111 26345
intro 26346
imp 951 89
= 463 987
imp 26349 89
all 26350
imp 26351 89
imp 2140 675
imp 26352 26353
imp 3484 26354
imp 1211 114
imp 2056 26356
imp 3582 26357
all 26358
spec 900 137 2897
spec 26359 5 26360
spec 26355 1 26361
= 989 3438
imp 26363 89
all 26364
imp 26365 89
imp 26366 89
all 26367
imp 26368 89
= 3477 5605
imp 26370 89
all 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
= 6736 2839
imp 26377 89
all 26378
imp 26379 89
imp 26380 89
all 26381
imp 26382 89
imp 26383 3484
imp 26376 26384
= 4062 4967
imp 26386 89
all 26387
imp 26388 89
imp 26389 89
all 26390
imp 26391 89
imp 3582 4069
imp 26392 26393
all 26394
spec 5592 5 5593
spec 26395 122 26396
spec 26385 1 26397
imp 2130 4705
= 2141 633
imp 26400 89
all 26401
imp 26402 89
imp 26403 89
imp 2140 26404
imp 26405 89
imp 2136 26406
imp 26407 89
imp 26399 26408
imp 26409 89
imp 26410 5669
spec 25703 137 25704
spec 26411 5 26412
mp 973 26413 2897
mp 5517 26398 26414
imp 4966 26383
imp 6743 26416
+ 1203 2847
= 26418 4967
imp 26419 89
all 26420
imp 26421 89
imp 26422 89
all 26423
imp 26424 89
= 26418 3575
imp 26426 89
all 26427
imp 26428 89
imp 26429 89
all 26430
imp 26431 89
imp 3582 26432
imp 26425 26433
all 26434
spec 5592 122 5593
spec 26435 17 26436
spec 26417 1 26437
mp 998 26438 2897
= 5597 991
imp 26440 89
all 26441
imp 26442 89
imp 26443 89
all 26444
imp 26445 89
imp 2846 5205
all 5027
spec 806 137 2897
spec 26448 1 26449
spec 26447 17 26450
imp 2130 595
= 2141 137
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
imp 2140 26457
imp 26458 89
imp 2136 26459
imp 26460 89
imp 26452 26461
imp 26462 89
imp 26463 5019
spec 7023 137 7024
spec 26464 1 26465
mp 986 26466 2897
mp 26446 26451 26467
mp 25653 26439 26468
mp 26369 26415 26469
mp 3445 26362 26470
mp 970 2897 2897
intro 26472
intro 26473
mp 972 2897 26474
intro 26475
dne 26476
= 0 137
imp 26478 89
= 2 633
imp 26480 89
all 26481
imp 26482 89
spec 5163 137 5164
spec 107 137 2897
mp 26483 26484 26485
subst 201 0 137 2897 5180
mp 951 2897 26487
intro 26488
mp 26479 26486 26489
mp 957 26477 26490
mp 961 2897 2897
intro 26492
intro 26493
mp 968 26491 26494
intro 26495
dne 26496
mp 961 26471 26497
mp 983 2897 2897
intro 26499
intro 26500
mp 985 2897 26501
intro 26502
dne 26503
mp 957 26504 26490
mp 667 2897 2897
intro 26506
intro 26507
mp 981 26505 26508
intro 26509
dne 26510
mp 667 26498 26511
mp 114 2897 26512
intro 26513
mp 974 2897 2897
intro 26515
intro 26516
mp 985 2897 26517
intro 26518
dne 26519
mp 951 26520 2897
subst 253 1 17 26521 5353
+ 633 934
+ 137 48
= 26523 26524
imp 26525 89
all 26526
imp 26527 89
imp 26528 89
all 26529
imp 26530 89
imp 26531 15608
imp 15608 26531
imp 26533 89
imp 26532 26534
+ 987 934
= 26536 936
imp 26537 89
all 26538
imp 26539 89
imp 26540 89
all 26541
imp 26542 89
imp 26543 4949
imp 4949 26543
imp 26545 89
imp 26544 26546
imp 26547 89
spec 949 122 2897
spec 26548 17 26549
mp 26532 2897 2897
intro 26551
intro 26552
mp 26535 26550 26553
intro 26554
dne 26555
+ 987 69
+ 633 70
= 26557 26558
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
all 26563
imp 26564 89
subst 26565 137 0 2897 2897
mp 26531 26556 26566
subst 4949 17 1 26522 26567
mp 953 2897 2897
intro 26569
intro 26570
mp 972 2897 26571
intro 26572
dne 26573
mp 951 26574 2897
subst 675 122 1 26568 26575
mp 114 2897 26576
intro 26577
mp 26348 26514 26578
intro 26579
dne 26580
intro 26581
mp 999 2897 26582
= 3424 991
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
= 989 25639
imp 26591 89
all 26592
imp 26593 89
imp 26594 89
all 26595
imp 26596 89
= 6736 25926
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
all 26602
imp 26603 89
imp 3484 26383
imp 26604 26605
spec 26435 5 26436
spec 26606 17 26607
= 4549 25926
imp 26609 89
all 26610
imp 26611 89
imp 26612 89
all 26613
imp 26614 89
imp 3484 26615
spec 26448 5 26449
spec 26616 122 26617
mp 5517 26618 26414
mp 26597 26608 26619
subst 238 5 1 2897 5523
subst 5019 1 5 26621 26467
mp 26590 26620 26622
intro 26623
mp 1000 26583 26624
intro 26625
intro 26626
intro 26627
gen 26628
gen 26629
gen 26630
gen 26631
gen 26632
mp 1010 26347 26633
intro 26634
* 0 17
+ 137 26636
= 26637 1
= 935 1
= 935 123
spec 49 1 2897
refl 936
law 26642
subst 26640 48 0 26641 26643
subst 26639 5710 17 5716 26644
subst 26638 936 17 26645 2897
= 1 26637
= 26637 138
spec 49 5 2897
refl 935
law 26650
subst 26648 934 0 26649 26651
subst 26638 5712 122 13801 26652
subst 26647 935 122 26653 26651
subst 4949 935 17 26646 26654
mp 15608 2897 26655
intro 26656
gen 26657
mp 939 2897 26658
intro 26659
dne 26660
mp 37 2897 26661
intro 26662
gen 26663
mp 942 2897 26664
intro 26665
dne 26666
intro 26667
mp 944 2897 26668
+ 137 934
= 26670 936
imp 26671 89
all 26672
imp 26673 89
imp 26674 89
all 26675
imp 26676 89
+ 17 934
= 26678 936
imp 26679 89
all 26680
imp 26681 89
imp 26682 89
all 26683
imp 26684 89
spec 932 0 2897
spec 26685 5 26686
subst 26677 5 1 2897 26687
intro 26688
mp 945 26669 26689
intro 26690
gen 26691
gen 26692
mp 950 26635 26693
intro 26694
+ 5 5857
+ 5 70
= 26696 26697
imp 26698 89
all 26699
imp 26700 89
spec 929 0 2897
+ 1 26086
= 26703 26703
spec 26699 0 2897
refl 26703
law 26706
mp 26704 26705 26707
intro 26708
mp 26701 26702 26709
intro 26710
gen 26711
gen 26712
mp 933 26695 26713
intro 26714
= 4929 25926
imp 26716 89
all 26717
imp 26718 89
imp 26719 89
all 26720
+ 633 1990
= 26418 26722
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
all 26727
imp 26728 89
+ 1646 3583
+ 987 1720
= 26730 26731
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
all 26736
imp 26737 89
* 1646 143
+ 1203 26739
= 26740 26722
imp 26741 89
all 26742
imp 26743 89
spec 26736 145 2897
* 1203 145
+ 987 26746
* 1203 25
+ 137 26748
= 26747 26749
spec 26742 25 2897
= 26740 1
+ 6759 2837
* 1646 137
+ 1203 26754
* 1646 17
+ 26755 26756
= 26757 1
* 1203 17
+ 633 26759
+ 26760 2837
+ 987 26186
+ 26762 26756
= 26763 1
+ 4929 26759
+ 987 26756
+ 26766 26186
= 26767 1
+ 25926 26759
+ 4062 26186
= 26770 1
+ 6603 137
+ 23150 26772
* 1646 145
+ 633 26774
= 1 26775
= 26775 1
+ 23150 6603
+ 137 26778
* 122 1646
+ 2645 26780
+ 633 26781
= 26782 1
+ 137 6603
+ 23150 26784
+ 633 26780
+ 2645 26786
+ 2645 1
= 26787 26788
spec 6644 6603 6645
refl 26785
law 26791
subst 26789 26784 26772 26790 26792
+ 633 26788
+ 2645 6642
= 26794 26795
+ 987 8
+ 5 9683
= 26797 26798
all 26799
spec 34 137 2897
spec 26800 23150 26801
spec 26796 6603 26802
subst 26783 26785 26773 26793 26803
= 26775 6642
= 26774 1
* 1203 42
* 1646 882
= 26808 1
+ 1212 26759
+ 2847 26186
= 26811 1
+ 23150 26759
+ 2645 26186
= 26814 26788
= 1990 16593
spec 66 1203 2897
spec 26816 17 26817
refl 26813
law 26819
subst 26815 26759 6603 26818 26820
+ 1 26186
= 26811 26822
spec 26816 1 26817
refl 26810
law 26825
subst 26823 1212 23150 26824 26826
subst 26812 26813 26778 26821 26827
* 1646 8
+ 2847 1990
= 26829 26830
* 1679 8
+ 3583 1720
= 26832 26833
all 26834
spec 74 1203 2897
spec 26835 1 26836
spec 26831 17 26837
subst 26809 26810 26778 26828 26838
= 26774 1990
refl 26748
law 26841
subst 26840 25 42 9996 26842
subst 26806 26807 26778 26839 26843
refl 26749
law 26845
subst 26805 26748 26778 26844 26846
subst 26777 26779 26773 26804 26847
subst 26776 26749 26773 26848 26846
+ 23150 137
+ 26850 6603
+ 2645 633
+ 26852 26780
= 26853 1
+ 26852 1
= 26855 26795
* 17 1679
+ 26857 5
+ 26858 1
+ 26857 8
= 26859 26860
all 26861
spec 23 23150 2897
spec 26862 137 26863
spec 26856 6603 26864
subst 26854 26785 26773 26793 26865
+ 26850 26759
+ 26852 26186
= 26868 26855
refl 26867
law 26870
subst 26869 26759 6603 26818 26871
= 26770 26822
= 4062 1
+ 137 23150
spec 6644 23150 6645
= 4062 6642
refl 25926
law 26878
subst 26877 1212 23150 26824 26879
subst 26874 26875 26850 26876 26880
refl 26769
law 26882
subst 26873 25926 26850 26881 26883
subst 26771 26867 26851 26872 26884
subst 26771 26851 26773 26866 26885
subst 26771 26773 26749 26849 26886
= 26767 26822
refl 26765
law 26889
subst 26888 4929 25926 2897 26890
subst 26768 26769 26749 26887 26891
+ 6603 633
+ 1911 26893
= 1 26767
+ 1911 633
+ 26896 6603
* 17 1646
+ 26898 987
+ 26899 26780
= 26900 1
+ 633 6603
+ 1911 26902
+ 987 26780
+ 26898 26904
+ 26898 1
= 26905 26906
spec 20645 6603 20646
refl 26903
law 26909
subst 26907 26902 26893 26908 26910
+ 26899 1
+ 26898 9683
= 26912 26913
* 122 1679
+ 26915 5
+ 26916 1
+ 26915 8
= 26917 26918
all 26919
spec 23 1911 2897
spec 26920 633 26921
spec 26914 6603 26922
subst 26901 26903 26894 26911 26923
+ 26896 26759
+ 26899 26186
= 26926 26912
refl 26925
law 26928
subst 26927 26759 6603 26818 26929
= 26766 1
+ 633 1911
spec 20645 1911 20646
= 26766 9683
spec 26816 5 26817
refl 4929
law 26936
subst 26934 2837 1911 26935 26937
subst 26931 26932 26896 26933 26938
subst 26888 4929 26896 26939 26890
subst 26768 26925 26897 26930 26940
subst 26768 26897 26894 26924 26941
subst 26895 26765 26894 26942 26890
+ 26893 1911
+ 26780 987
+ 26945 26898
= 26946 1
+ 6603 26896
+ 26780 26906
+ 26780 1
+ 26898 26950
= 26949 26951
* 137 1679
+ 26953 8
+ 26953 1
+ 5 26955
= 26954 26956
all 26957
spec 34 6603 2897
spec 26958 1911 26959
spec 26952 633 26960
+ 6603 26932
+ 987 26898
+ 26780 26963
= 26964 26950
refl 26962
law 26966
subst 26965 26932 26896 26933 26967
+ 26945 1
+ 26780 9683
= 26969 26970
+ 26953 5
+ 26972 1
= 26973 26954
all 26974
spec 23 6603 2897
spec 26975 633 26976
spec 26971 1911 26977
subst 26947 26962 26948 26968 26978
subst 26947 26948 26894 26961 26979
+ 26893 2837
+ 26945 26756
= 26982 26969
refl 26981
law 26984
subst 26983 2837 1911 26935 26985
+ 1 26756
= 26763 26987
= 26762 1
= 26762 9683
refl 26760
law 26991
subst 26990 26759 6603 26818 26992
subst 26989 26902 26893 26908 26993
refl 26761
law 26995
subst 26988 26760 26893 26994 26996
subst 26764 26981 26944 26986 26997
subst 26764 26944 26894 26980 26998
subst 26764 26894 26765 26943 26999
subst 26764 26765 26749 26892 27000
= 26757 26987
refl 26753
law 27003
subst 27002 6759 26760 2897 27004
subst 26758 26761 26749 27001 27005
+ 6653 987
+ 1911 27007
= 1 26757
+ 27007 1911
* 137 1646
+ 27011 1203
+ 27012 26898
= 27013 1
+ 1911 987
+ 6653 27015
+ 27011 26906
+ 27011 1
+ 26898 27018
= 27017 27019
* 633 1679
+ 27021 8
+ 27021 1
+ 5 27023
= 27022 27024
all 27025
spec 34 6653 2897
spec 27026 1911 27027
spec 27020 987 27028
+ 987 1911
+ 6653 27030
+ 1203 26898
+ 27011 27032
= 27033 27018
+ 1 1203
= 7816 27035
spec 15 987 2897
spec 27036 1911 27037
refl 27031
law 27039
subst 27034 27030 27015 27038 27040
+ 27012 1
+ 27011 7816
= 27042 27043
+ 27021 5
+ 27045 1
= 27046 27022
all 27047
spec 23 6653 2897
spec 27048 987 27049
spec 27044 1911 27050
subst 27014 27031 27016 27041 27051
subst 27014 27016 27008 27029 27052
+ 27007 2837
+ 27012 26756
= 27055 27042
refl 27054
law 27057
subst 27056 2837 1911 26935 27058
= 26755 1
+ 987 6653
spec 27036 6653 27037
= 26755 7816
spec 26816 122 26817
refl 6759
law 27065
subst 27063 6758 6653 27064 27066
subst 27060 27061 27007 27062 27067
subst 27002 6759 27007 27068 27004
subst 26758 27054 27010 27059 27069
subst 26758 27010 27008 27053 27070
subst 27009 26753 27008 27071 27004
+ 1911 6653
+ 987 27073
+ 26898 27011
+ 1203 27075
= 27076 1
+ 1911 27061
+ 1203 27011
+ 26898 27079
= 27080 26906
refl 27078
law 27082
subst 27081 27061 27007 27062 27083
+ 1203 26906
+ 26898 7816
= 27085 27086
+ 1646 8
+ 5 7825
= 27088 27089
all 27090
spec 34 987 2897
spec 27091 1911 27092
spec 27087 6653 27093
subst 27077 27078 27008 27084 27094
= 26740 7816
= 26739 1
* 1203 882
* 1646 820
= 27099 1
+ 2837 6758
+ 26756 26754
= 27102 1
+ 1911 6758
+ 26898 26754
= 27105 26906
refl 27104
law 27107
subst 27106 6758 6653 27064 27108
+ 1 26754
= 27102 27110
refl 27101
law 27112
subst 27111 2837 1911 26935 27113
subst 27103 27104 27073 27109 27114
* 1646 25
+ 26756 1990
= 27116 27117
spec 26835 5 26836
spec 27118 122 27119
subst 27100 27101 27073 27115 27120
= 26739 1990
spec 6554 5 6555
refl 26746
law 27124
subst 27122 145 882 27123 27125
subst 27097 27098 27073 27121 27126
refl 26747
law 27128
subst 27096 26746 27073 27127 27129
subst 26752 27074 27008 27095 27130
subst 26752 27008 26753 27072 27131
subst 26752 26753 26749 27006 27132
mp 26750 26751 27133
intro 27134
mp 26744 26745 27135
intro 27136
mp 26738 2897 27137
intro 27138
gen 27139
mp 26718 2897 27140
intro 27141
dne 27142
mp 26729 2897 27143
intro 27144
gen 27145
mp 26721 2897 27146
intro 27147
dne 27148
mp 26604 2897 27149
intro 27150
gen 27151
mp 837 2897 27152
intro 27153
dne 27154
mp 26597 2897 27155
intro 27156
gen 27157
mp 840 2897 27158
intro 27159
dne 27160
intro 27161
intro 27162
gen 27163
gen 27164
gen 27165
gen 27166
mp 923 26715 27167
intro 27168
= 463 13902
imp 27170 89
all 27171
imp 27172 89
imp 27173 131
imp 917 27174
+ 5 633
= 179 27176
imp 27177 89
all 27178
imp 27179 89
imp 27180 118
imp 3445 27181
all 27182
spec 890 17 2897
spec 27183 5 27184
spec 27175 1 27185
mp 794 27186 2897
= 123 882
imp 27188 89
all 27189
imp 27190 89
imp 1592 7833
imp 13195 27192
spec 7842 17 7843
spec 27193 42 27194
mp 895 27195 2897
spec 27189 1 2897
mp 14436 27197 9996
intro 27198
mp 27191 27196 27199
mp 886 27187 27200
mp 118 19725 27201
= 7 823
imp 27203 89
all 27204
imp 27205 89
= 179 13902
imp 27207 89
all 27208
imp 27209 89
imp 27210 118
imp 910 27211
spec 27183 1 27184
spec 27212 5 27213
imp 917 2803
= 5597 25639
imp 27216 89
all 27217
imp 27218 89
imp 27219 89
all 27220
imp 27221 89
imp 3445 27222
all 27223
spec 806 17 2897
spec 27224 5 27225
spec 27215 1 27226
mp 794 27227 2897
mp 803 27214 27228
= 123 823
imp 27230 89
all 27231
imp 27232 89
spec 22982 20499 22983
mp 542 27234 2897
= 18 20499
spec 27231 5 2897
spec 5703 5 5704
mp 27236 27237 27238
intro 27239
mp 27233 27235 27240
mp 27206 27229 27241
mp 214 27202 27242
intro 27243
intro 27244
intro 27245
gen 27246
gen 27247
gen 27248
mp 901 27169 27249
intro 27250
+ 882 1
= 27252 17
imp 27253 89
all 27254
imp 27255 89
= 463 820
imp 27257 89
all 27258
imp 27259 89
+ 820 1
= 27261 5
imp 27262 89
all 27263
imp 27264 89
imp 27265 7833
imp 27260 27266
spec 7842 42 7843
spec 27267 5 27268
mp 886 27269 2897
imp 196 27265
imp 910 27271
+ 18711 1
= 27273 5
imp 27274 89
all 27275
imp 27276 89
imp 196 27277
imp 3445 27278
all 27279
spec 880 17 2897
spec 27280 1 27281
spec 27272 5 27282
mp 803 27283 27228
imp 1315 542
spec 293 5 2897
spec 27285 1 27286
mp 210 27287 2897
mp 291 27284 27288
mp 27256 27270 27289
mp 17319 17320 27290
intro 27291
dne 27292
intro 27293
intro 27294
gen 27295
gen 27296
gen 27297
mp 891 27251 27298
intro 27299
imp 7833 131
imp 13254 27301
spec 12922 6 12923
spec 27302 1 27303
spec 112 5 2897
mp 19495 27304 27305
mp 196 27306 2897
= 6560 17
imp 27308 89
all 27309
imp 27310 89
= 169 17
imp 27312 89
all 27313
imp 27314 89
= 6560 145
imp 27316 89
all 27317
imp 27318 89
+ 137 633
+ 27320 1
= 27321 143
imp 27322 89
all 27323
imp 27324 89
= 144 5
imp 27326 89
all 27327
imp 27328 89
= 27321 5
imp 27330 89
all 27331
imp 27332 89
imp 27329 27333
imp 27325 27334
+ 633 987
+ 27336 1
= 27337 17
imp 27338 89
all 27339
imp 27340 89
= 27337 5
imp 27342 89
all 27343
imp 27344 89
imp 118 27345
imp 27341 27346
all 27347
spec 135 823 2897
spec 27348 25 27349
spec 27335 5 27350
= 27321 6563
imp 27352 89
all 27353
imp 27354 89
imp 9876 27355
imp 12776 27356
= 6642 633
imp 27358 89
all 27359
imp 27360 89
= 18418 1467
imp 27362 89
all 27363
imp 27364 89
imp 118 27365
imp 27361 27366
all 27367
= 9683 122
imp 27369 89
all 27370
imp 27371 89
+ 20346 1
= 27373 145
imp 27374 89
all 27375
imp 27376 89
imp 118 27377
imp 27372 27378
all 27379
all 27380
spec 154 17 2897
spec 27381 17 27382
spec 27368 122 27383
spec 27357 1 27384
mp 12772 27385 12896
= 824 5
imp 27387 89
all 27388
imp 27389 89
imp 202 9876
imp 27390 27391
spec 439 122 2897
spec 27392 1 27393
+ 143 824
= 833 27395
imp 27396 89
all 27397
imp 27398 89
imp 27399 89
all 27400
imp 27401 89
imp 27402 26004
imp 26004 27402
imp 27404 89
imp 27403 27405
+ 6250 990
= 989 27407
imp 27408 89
all 27409
imp 27410 89
imp 27411 89
all 27412
imp 27413 89
imp 27414 27390
imp 27390 27414
imp 27416 89
imp 27415 27417
imp 27418 89
+ 855 1212
= 2838 27420
imp 27421 89
all 27422
imp 27423 89
imp 27424 89
all 27425
imp 27426 89
imp 27427 4802
imp 4802 27427
imp 27429 89
imp 27428 27430
imp 27431 89
all 27432
spec 870 122 2897
spec 27433 17 27434
spec 27419 1 27435
mp 27403 2897 2897
intro 27437
intro 27438
mp 27406 27436 27439
intro 27440
dne 27441
= 1 145
refl 25
law 27444
subst 27443 25 5 2897 27445
subst 26369 5 25 27446 2897
mp 27402 27442 27447
mp 26004 27394 27448
mp 202 27449 2897
mp 1592 27386 27450
mp 27319 27351 27451
= 145 1
imp 27453 27329
spec 120 25 2897
spec 27454 5 27455
mp 115 27456 2897
mp 27315 27452 27457
intro 27458
imp 8126 89
imp 1782 27460
spec 199 17 2897
spec 27461 5 27462
mp 22081 27463 2897
= 5712 1
= 5712 123
subst 253 1 0 2897 5353
refl 5710
law 27468
subst 27466 0 1 27467 27469
subst 27465 25 5 2897 27470
= 1 5712
subst 27472 5710 17 5716 27469
subst 8126 5710 5 27471 27473
mp 37 27464 27474
intro 27475
mp 202 27459 27476
mp 27311 2897 27477
intro 27478
gen 27479
mp 117 27307 27480
intro 27481
dne 27482
intro 27483
intro 27484
gen 27485
gen 27486
gen 27487
mp 881 27300 27488
intro 27489
imp 26011 26004
spec 783 17 2897
spec 27491 1 27492
+ 855 668
+ 5712 786
= 27494 27495
imp 27496 89
all 27497
imp 27498 89
imp 27499 89
all 27500
imp 27501 89
+ 823 821
+ 5710 824
= 27503 27504
imp 27505 89
all 27506
imp 27507 89
imp 27508 89
all 27509
imp 27510 89
= 902 4713
imp 27512 89
all 27513
imp 27514 89
imp 27515 89
all 27516
imp 27517 89
imp 27511 27518
+ 820 988
+ 823 990
= 27520 27521
imp 27522 89
all 27523
imp 27524 89
imp 27525 89
all 27526
imp 27527 89
imp 27528 25646
all 27529
+ 820 2837
+ 823 1212
= 27531 27532
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
= 3477 5198
imp 27540 89
all 27541
imp 27542 89
imp 27543 89
all 27544
imp 27545 89
imp 27539 27546
all 27547
all 27548
spec 845 17 2897
spec 27549 1 27550
spec 27530 0 27551
spec 27519 5 27552
+ 6291 821
= 27554 903
imp 27555 89
all 27556
imp 27557 89
imp 27558 89
all 27559
imp 27560 89
= 1 5710
refl 5982
law 27563
subst 27562 5982 5 14443 27564
refl 8
law 27566
spec 27215 8 27226
mp 863 27568 2897
subst 2803 8 8 27567 27569
subst 27561 5 5982 27565 27570
mp 27502 27553 27571
mp 25760 27493 27572
intro 27573
mp 864 2897 27574
= 27494 796
imp 27576 89
all 27577
imp 27578 89
imp 27579 89
all 27580
imp 27581 89
+ 6291 824
= 2785 27583
imp 27584 89
all 27585
imp 27586 89
imp 27587 89
all 27588
imp 27589 89
imp 27561 27590
spec 27224 8 27225
spec 27591 5 27592
+ 13798 824
= 2785 27594
imp 27595 89
all 27596
imp 27597 89
imp 27598 89
all 27599
imp 27600 89
imp 27518 27511
imp 25646 27528
all 27603
imp 27546 27539
all 27605
all 27606
spec 850 17 2897
spec 27607 1 27608
spec 27604 0 27609
spec 27602 5 27610
spec 26012 1 26013
mp 762 27612 2897
mp 25760 27611 27613
subst 27601 8 8 27567 27614
subst 27561 5982 5 14443 27615
mp 27582 27593 27616
intro 27617
mp 865 27575 27618
intro 27619
gen 27620
gen 27621
gen 27622
mp 871 27490 27623
intro 27624
= 785 4617
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
all 27630
imp 27631 89
+ 17 5850
= 27633 774
imp 27634 89
all 27635
imp 27636 89
spec 27630 0 2897
= 26696 25566
spec 27635 1 2897
= 27633 1
= 158 1
+ 0 158
= 1 27643
= 27643 1
+ 0 7318
spec 3 7318 2897
= 27643 2
refl 25566
law 27649
subst 27648 70 7318 7363 27650
subst 27645 27646 7318 27647 27651
subst 27644 25566 7318 27652 27650
subst 27642 7318 25566 27653 7363
= 1 158
refl 70
law 27656
subst 27655 70 5 2897 27657
subst 675 70 25566 27654 27658
= 27633 25
mul0 17
law 27661
refl 26696
law 27663
subst 27660 5857 0 27662 27664
subst 27641 5982 5 14443 27665
subst 27641 5 25566 27659 27666
mp 27639 27640 27667
intro 27668
mp 27637 27638 27669
intro 27670
mp 27632 2897 27671
intro 27672
gen 27673
mp 262 2897 27674
intro 27675
dne 27676
intro 27677
gen 27678
gen 27679
mp 854 27625 27680
intro 27681
+ 6676 988
+ 6532 990
= 27683 27684
imp 27685 89
all 27686
imp 27687 89
imp 27688 89
all 27689
imp 27690 89
+ 137 987
+ 27692 2837
+ 27320 1212
= 27693 27694
imp 27695 89
all 27696
imp 27697 89
imp 27698 89
all 27699
imp 27700 89
= 6699 27684
imp 27702 89
all 27703
imp 27704 89
spec 27699 5 2897
spec 27703 1 2897
= 6699 1
= 1 6572
= 6572 1
subst 27710 6531 6527 6571 6580
subst 27709 825 6527 27711 6579
subst 6772 6527 825 27712 6777
subst 6783 833 834 2897 6785
subst 6769 6751 825 27713 27714
= 1 6768
subst 27716 6750 6630 6787 6785
subst 27708 6675 6630 6698 6703
subst 27708 6630 6750 27717 27718
subst 27708 6750 825 27715 27719
mp 826 27707 27720
intro 27721
mp 27705 27706 27722
intro 27723
mp 27701 2897 27724
intro 27725
gen 27726
mp 837 2897 27727
intro 27728
dne 27729
mp 27691 2897 27730
intro 27731
gen 27732
mp 840 2897 27733
intro 27734
dne 27735
intro 27736
gen 27737
gen 27738
gen 27739
gen 27740
mp 851 27682 27741
intro 27742
subst 27710 6527 6751 6778 27711
subst 27708 825 6751 27744 2897
= 1 6699
subst 27746 822 6630 27718 6702
subst 6769 6630 822 27747 6787
subst 6769 822 6751 27745 27748
mp 6752 6767 27749
mp 835 6749 27750
intro 27751
mp 6747 6748 27752
intro 27753
mp 6743 2897 27754
intro 27755
gen 27756
mp 828 2897 27757
intro 27758
dne 27759
mp 998 2897 27760
intro 27761
gen 27762
mp 831 2897 27763
intro 27764
dne 27765
intro 27766
gen 27767
gen 27768
gen 27769
gen 27770
mp 846 27743 27771
intro 27772
+ 158 1
= 27774 137
imp 27775 89
imp 566 27776
imp 27777 89
imp 27778 89
all 27779
imp 27780 89
imp 562 27781
imp 27782 89
imp 25800 27783
imp 27784 89
imp 27785 89
all 27786
imp 25059 89
imp 542 27788
imp 27789 89
imp 27790 89
all 27791
imp 27792 89
imp 374 27793
imp 27794 89
imp 585 27795
imp 27796 89
imp 27797 89
all 27798
imp 27799 89
spec 593 17 2897
spec 27800 5 27801
= 785 25783
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
all 27807
imp 27808 89
spec 27807 1 2897
+ 122 5857
= 26697 27811
spec 810 0 2897
= 773 1
+ 158 17
= 27815 1
+ 137 5850
= 1 27817
= 27817 1
= 27817 138
refl 27811
law 27821
subst 27820 5857 0 27662 27822
subst 27819 5712 122 13801 27823
subst 27818 27811 122 27824 27822
= 157 633
imp 27826 89
imp 667 27827
imp 27828 89
imp 27829 89
all 27830
imp 27831 89
imp 1364 27832
imp 27833 89
imp 26060 27834
imp 27835 89
imp 4489 4705
= 25820 633
imp 27838 89
all 27839
imp 27840 89
imp 27841 89
imp 566 27842
imp 27843 89
imp 1364 27844
imp 27845 89
imp 27837 27846
imp 27847 89
imp 27848 27775
imp 27836 27849
imp 951 420
+ 7323 1
= 27852 987
imp 27853 89
imp 2140 27854
imp 27855 89
imp 27856 89
all 27857
imp 27858 89
imp 957 27859
imp 27860 89
imp 27851 27861
imp 27862 89
imp 951 3456
= 975 987
imp 27865 89
all 27866
imp 27867 89
imp 27868 89
imp 667 27869
imp 27870 89
imp 957 27871
imp 27872 89
imp 27864 27873
imp 27874 89
imp 27875 670
imp 27863 27876
all 27877
spec 9157 17 9158
spec 27878 1 27879
spec 27850 5 27880
mp 27785 27881 2897
mp 1023 27882 2897
subst 27816 122 27811 27825 27883
+ 7318 5
= 1 27815
= 27815 42
refl 616
law 27888
subst 27887 70 7318 7363 27889
subst 27886 616 27885 27890 27889
+ 5 7318
spec 14436 7318 14437
= 773 25
refl 26697
law 27895
subst 27894 70 7318 7363 27896
subst 27814 27892 27885 27893 27897
subst 27814 27885 616 27891 27898
subst 27814 616 27811 27884 27899
mp 27812 27813 27900
intro 27901
mp 812 27810 27902
intro 27903
mp 27809 2897 27904
intro 27905
gen 27906
mp 27787 27802 27907
intro 27908
dne 27909
intro 27910
gen 27911
gen 27912
gen 27913
mp 819 27773 27914
intro 27915
= 902 2796
imp 27917 89
all 27918
imp 27919 89
imp 27920 89
all 27921
imp 27922 89
= 6524 5510
imp 27924 89
all 27925
imp 27926 89
imp 27927 89
all 27928
imp 27929 89
spec 27928 1 2897
= 787 785
spec 27918 5 2897
+ 137 7323
= 1 27934
refl 785
law 27936
subst 27935 785 787 2897 27937
mp 27932 27933 27938
intro 27939
mp 27920 27931 27940
intro 27941
mp 27930 2897 27942
intro 27943
gen 27944
mp 790 2897 27945
intro 27946
dne 27947
mp 27923 2897 27948
intro 27949
gen 27950
mp 793 2897 27951
intro 27952
dne 27953
intro 27954
gen 27955
gen 27956
gen 27957
mp 807 27916 27958
intro 27959
= 786 122
imp 27961 89
all 27962
imp 27963 89
+ 122 156
= 786 27965
imp 27966 89
all 27967
imp 27968 89
= 786 156
imp 27970 89
all 27971
imp 27972 89
= 824 6563
imp 27974 89
all 27975
imp 27976 89
= 824 137
imp 27978 89
all 27979
imp 27980 89
imp 27977 27981
imp 27390 27982
= 990 18
imp 27984 89
all 27985
imp 27986 89
= 990 17
imp 27988 89
all 27989
imp 27990 89
imp 27987 27991
imp 4802 27992
all 27993
spec 771 122 2897
spec 27994 17 27995
spec 27983 158 27996
= 158 158
spec 27971 5 2897
refl 158
law 28000
mp 27998 27999 28001
intro 28002
mp 27973 27997 28003
= 597 773
spec 27967 1 2897
= 668 1
= 1 27965
refl 773
law 28009
subst 28008 773 774 2897 28010
+ 0 668
= 1 28012
= 28012 1
+ 0 2675
spec 3 2675 2897
= 28012 2
refl 774
law 28018
subst 28017 597 2675 21991 28019
subst 28014 28015 2675 28016 28020
subst 28013 774 2675 28021 28019
subst 28007 2675 774 28022 21991
subst 28007 774 773 28011 28023
mp 28005 28006 28024
intro 28025
mp 27969 28004 28026
mp 27964 2897 28027
intro 28028
gen 28029
mp 777 2897 28030
intro 28031
dne 28032
mp 754 2897 28033
intro 28034
gen 28035
mp 780 2897 28036
intro 28037
dne 28038
intro 28039
gen 28040
gen 28041
mp 784 27960 28042
intro 28043
= 597 20499
imp 28045 89
all 28046
imp 28047 89
= 786 17
imp 28049 89
all 28050
imp 28051 89
= 786 18
imp 28053 89
all 28054
imp 28055 89
imp 28056 26004
imp 28052 28057
= 824 17
imp 28059 89
all 28060
imp 28061 89
= 824 18
imp 28063 89
all 28064
imp 28065 89
imp 28066 27390
imp 28062 28067
all 28068
spec 766 17 2897
spec 28069 1 28070
spec 28058 5 28071
mp 762 28072 2897
subst 26004 8 13 20738 2897
mp 28048 28073 28074
intro 28075
intro 28076
gen 28077
gen 28078
gen 28079
mp 772 28044 28080
intro 28081
= 786 855
imp 28083 89
all 28084
= 824 122
imp 28086 89
all 28087
imp 28088 89
+ 6291 1
= 28090 137
imp 28091 89
all 28092
imp 28093 89
subst 595 17 0 2897 5867
spec 97 137 2897
subst 4802 0 17 28095 28096
intro 28097
= 123 0
imp 28099 89
all 28100
imp 28101 89
spec 749 17 2897
+ 0 137
= 6560 28104
imp 28105 89
all 28106
imp 28107 89
+ 0 5
= 6564 28109
imp 28110 89
all 28111
imp 28112 89
= 138 0
imp 28114 89
all 28115
imp 28116 89
imp 28113 28117
= 14306 18
imp 28119 89
all 28120
imp 28121 89
imp 28122 13264
all 28123
spec 176 17 2897
spec 28124 0 28125
spec 28118 122 28126
= 28090 28104
imp 28128 89
all 28129
imp 28130 89
= 6560 6291
imp 28132 89
all 28133
imp 28134 89
= 27321 6316
imp 28136 89
all 28137
imp 28138 89
+ 6316 1
= 28140 5
imp 28141 89
all 28142
imp 28143 89
imp 28144 27333
imp 28139 28145
+ 0 122
spec 27348 855 27349
spec 28146 28147 28148
= 823 855
= 6532 1
imp 28151 27333
spec 120 823 2897
spec 28152 855 28153
= 1 6291
refl 855
law 28156
subst 28155 855 823 6583 28157
mp 28150 28154 28158
mp 28135 28149 28159
= 138 28104
imp 28161 89
all 28162
imp 28163 89
= 28140 633
imp 28165 89
all 28166
imp 28167 89
imp 9876 28144
imp 28168 28169
+ 987 633
+ 28171 1
= 28172 17
imp 28173 89
all 28174
imp 28175 89
= 28172 5
imp 28177 89
all 28178
imp 28179 89
imp 118 28180
imp 28176 28181
all 28182
spec 135 855 2897
spec 28183 122 28184
spec 28170 28147 28185
mp 28094 28186 2897
= 122 28147
spec 9895 28147 9896
= 1 28104
spec 3 122 2897
refl 28147
law 28192
subst 28190 28147 122 28191 28193
mp 28188 28189 28194
mp 28164 28187 28195
mp 28131 28160 28196
mp 28108 28127 28197
mp 28102 28103 28198
mp 557 28098 28199
intro 28200
= 14554 137
imp 28202 89
all 28203
imp 28204 89
= 28090 821
imp 28206 89
all 28207
imp 28208 89
= 28140 5614
imp 28210 89
all 28211
imp 28212 89
+ 5614 1
= 28214 5
imp 28215 89
all 28216
imp 28217 89
imp 28218 28144
imp 28213 28219
spec 28183 786 28184
spec 28220 122 28221
= 855 786
= 6291 1
imp 28224 28144
spec 120 855 2897
spec 28225 786 28226
= 1 821
refl 786
law 28229
subst 28228 786 855 2897 28230
mp 28223 28227 28231
mp 28209 28222 28232
= 27852 137
imp 28234 89
all 28235
imp 28236 89
= 14554 7323
imp 28238 89
all 28239
imp 28240 89
= 28214 7325
imp 28242 89
all 28243
imp 28244 89
+ 7325 1
= 28246 5
imp 28247 89
all 28248
imp 28249 89
imp 28250 28218
imp 28245 28251
+ 6758 1
= 28253 17
imp 28254 89
all 28255
imp 28256 89
= 28253 5
imp 28258 89
all 28259
imp 28260 89
imp 118 28261
imp 28257 28262
all 28263
spec 135 786 2897
spec 28264 668 28265
spec 28252 122 28266
= 9683 987
imp 28268 89
all 28269
imp 28270 89
= 28214 988
imp 28272 89
all 28273
imp 28274 89
imp 118 28275
imp 28271 28276
= 7816 1203
imp 28278 89
all 28279
imp 28280 89
+ 26759 1
= 28282 2837
imp 28283 89
all 28284
imp 28285 89
imp 118 28286
imp 28281 28287
all 28288
= 7825 122
imp 28290 89
all 28291
imp 28292 89
+ 26756 1
= 28294 158
imp 28295 89
all 28296
imp 28297 89
imp 118 28298
imp 28293 28299
all 28300
all 28301
spec 167 137 2897
spec 28302 137 28303
spec 28289 1 28304
spec 28277 5 28305
spec 102 137 2897
mp 27361 28306 28307
imp 1315 1311
spec 216 5 2897
spec 28309 1 28310
mp 210 28311 2897
mp 214 28308 28312
mp 28241 28267 28313
= 668 122
= 7323 1
imp 28316 28250
spec 120 668 2897
spec 28317 122 28318
mp 28315 28319 2897
mp 28237 28314 28320
mp 28205 28233 28321
mp 28094 28201 28322
mp 28089 2897 28323
intro 28324
= 990 137
imp 28326 89
all 28327
imp 28328 89
spec 28327 1 2897
= 2796 6291
= 6581 6553
= 988 137
imp 28332 28333
+ 1 26759
= 28335 13
= 26759 5
imp 28336 28337
all 28338
spec 46 824 2897
spec 28339 122 28340
spec 28334 137 28341
= 989 1
+ 7323 824
+ 7325 988
= 28345 1
* 633 25
* 987 145
= 28348 1
= 28348 990
refl 28347
law 28351
subst 28350 25 5 2897 28352
subst 28349 821 6291 2897 28353
= 1 28348
* 987 123
+ 7325 990
= 28356 28357
* 1203 8
+ 2837 1212
= 28359 28360
all 28361
spec 74 633 2897
spec 28362 17 28363
spec 28358 1 28364
subst 28355 28347 28344 28365 28352
subst 28346 28347 6291 28354 28366
= 989 6581
= 1 7325
refl 7323
law 28370
subst 28369 7323 137 2897 28371
refl 2796
law 28373
subst 28368 137 7323 28372 28374
subst 28343 28344 6291 28367 28375
mp 28331 28342 28376
mp 28086 28330 28377
intro 28378
mp 28329 2897 28379
intro 28380
gen 28381
mp 117 2897 28382
intro 28383
dne 28384
mp 28089 2897 28385
intro 28386
mp 210 28325 28387
intro 28388
dne 28389
mp 28089 2897 28390
intro 28391
gen 28392
mp 28085 2897 28393
intro 28394
dne 28395
mp 28052 2897 28396
intro 28397
gen 28398
mp 753 2897 28399
intro 28400
dne 28401
intro 28402
intro 28403
gen 28404
gen 28405
gen 28406
mp 767 28082 28407
intro 28408
mp 748 8589 2897
mp 107 28410 8593
intro 28411
gen 28412
mp 750 28409 28413
intro 28414
spec 6855 1 2897
subst 238 5 730 2897 5523
subst 14911 730 5 28417 14930
mp 735 28416 28418
intro 28419
mp 6857 2897 28420
intro 28421
gen 28422
mp 733 2897 28423
intro 28424
dne 28425
intro 28426
mp 739 2897 28427
spec 2716 1 2897
subst 25441 713 5 2897 14928
subst 675 713 730 14930 28430
mp 731 28429 28431
intro 28432
mp 2718 2897 28433
intro 28434
gen 28435
mp 737 2897 28436
intro 28437
dne 28438
intro 28439
mp 740 28428 28440
intro 28441
gen 28442
mp 744 28415 28443
intro 28444
mp 722 2897 2897
intro 28446
intro 28447
mp 724 2897 28448
intro 28449
dne 28450
spec 519 51 2897
mp 708 28451 28452
mp 712 2897 2897
intro 28454
intro 28455
mp 720 28453 28456
intro 28457
dne 28458
mp 712 8580 28459
mp 8578 8579 28460
spec 5163 1 5164
mp 107 28462 8593
subst 201 0 1 2897 5180
mp 201 2897 28464
intro 28465
mp 5161 28463 28466
mp 429 28461 28467
intro 28468
intro 28469
gen 28470
gen 28471
mp 729 28445 28472
intro 28473
+ 5699 1
= 28475 2761
imp 28476 89
all 28477
imp 28478 89
= 6564 18
imp 28480 89
all 28481
imp 28482 89
imp 28483 12811
all 28484
spec 176 5 2897
spec 28485 1 28486
spec 174 51 28487
= 179 2761
imp 28489 89
all 28490
imp 28491 89
= 28475 178
imp 28493 89
all 28494
imp 28495 89
+ 5683 1
= 28497 328
imp 28498 89
all 28499
imp 28500 89
= 28497 5
imp 28502 89
all 28503
imp 28504 89
imp 7833 28505
imp 28501 28506
+ 13907 1
= 28508 17
imp 28509 89
all 28510
imp 28511 89
= 28508 5
imp 28513 89
all 28514
imp 28515 89
imp 118 28516
imp 28512 28517
all 28518
spec 135 2761 2897
spec 28519 6 28520
spec 28507 5941 28521
= 2761 6
imp 14440 28505
spec 120 2761 2897
spec 28524 6 28525
subst 24585 6 5892 14453 15712
subst 14440 5892 6 28527 14438
mp 28523 28526 28528
mp 28496 28522 28529
= 7 2761
imp 28531 89
all 28532
imp 28533 89
= 463 178
imp 28535 89
all 28536
imp 28537 89
imp 196 7833
imp 28538 28539
spec 7842 203 7843
spec 28540 5941 28541
mp 183 28542 2897
= 203 5941
imp 5977 196
spec 120 203 2897
spec 28545 5941 28546
subst 5978 5941 279 5946 5994
subst 5977 279 5941 28548 5996
mp 28544 28547 28549
mp 28534 28543 28550
mp 28492 28530 28551
mp 28479 28488 28552
intro 28553
gen 28554
gen 28555
mp 702 28474 28556
intro 28557
imp 4489 557
+ 658 1
= 28560 633
imp 28561 89
imp 667 28562
imp 28563 89
imp 28564 89
all 28565
imp 28566 89
imp 1364 28567
imp 28568 89
imp 28559 28569
imp 28570 89
imp 27848 572
imp 28571 28572
imp 1364 28573
imp 27875 673
imp 27863 28575
imp 957 28576
all 28577
imp 9153 89
imp 542 28579
imp 28580 89
imp 9152 28581
imp 9140 28582
imp 562 28583
all 28584
all 28585
spec 692 122 2897
spec 28586 17 28587
spec 28578 5 28588
spec 28574 1 28589
mp 562 28590 26314
mp 579 28591 2897
mp 609 28592 2897
mp 544 2897 2897
intro 28594
intro 28595
mp 546 28593 28596
intro 28597
dne 28598
mp 544 2897 28599
intro 28600
= 1437 1
spec 3 1 2897
= 1437 13
= 567 1
= 567 7318
refl 69
law 28607
subst 28606 17 0 2897 28608
subst 28605 934 0 26649 28609
refl 543
law 28611
subst 28604 69 0 28610 28612
subst 28602 2 1 28603 28613
subst 28602 1 122 26325 28614
mp 544 2897 28615
intro 28616
mp 26112 28601 28617
intro 28618
dne 28619
intro 28620
intro 28621
gen 28622
gen 28623
gen 28624
gen 28625
mp 699 28558 28626
intro 28627
mp 576 2897 2897
intro 28629
intro 28630
mp 578 2897 28631
intro 28632
dne 28633
mp 562 28634 2897
= 1437 137
imp 28636 89
imp 13017 28637
imp 28638 89
+ 7271 1
= 28640 987
imp 28641 89
imp 2140 28642
imp 28643 89
= 5 17
imp 28645 89
imp 8126 28646
+ 658 5
= 28648 633
imp 28649 89
imp 961 28650
imp 28651 89
+ 7271 17
= 28653 987
imp 28654 89
imp 26352 28655
imp 28656 89
imp 26143 26181
imp 28657 28658
= 366 1203
imp 28660 89
all 28661
imp 28662 89
* 987 633
+ 28664 122
= 28665 1203
imp 28666 89
imp 28663 28667
imp 28668 89
imp 19713 27460
imp 28670 89
imp 26161 28671
imp 28669 28672
all 28673
* 1203 987
+ 28675 17
= 28676 1646
imp 28677 89
imp 7824 28678
imp 28679 89
= 987 5
imp 28681 676
imp 28682 89
imp 26178 28683
imp 28680 28684
all 28685
all 28686
spec 26201 122 26217
spec 28687 5 28688
spec 28674 1 28689
spec 28659 17 28690
mp 28652 28691 2897
mp 26123 28692 2897
mp 28645 2897 2897
intro 28694
intro 28695
mp 28647 28693 28696
intro 28697
dne 28698
subst 28644 5 17 28699 2897
intro 28700
mp 26123 28701 26233
mp 663 2897 28702
intro 28703
gen 28704
mp 26117 2897 28705
intro 28706
dne 28707
intro 28708
mp 26118 28709 26247
intro 28710
mp 13017 28711 26255
intro 28712
mp 1364 26267 2897
mp 26121 28713 28714
intro 28715
mp 569 2897 2897
intro 28717
intro 28718
mp 571 2897 28719
intro 28720
dne 28721
mp 569 28716 28722
intro 28723
mp 566 2897 2897
intro 28725
intro 28726
mp 571 2897 28727
intro 28728
dne 28729
mp 566 28724 28730
intro 28731
mp 572 28732 2897
mp 28639 2897 28733
intro 28734
gen 28735
mp 574 28635 28736
intro 28737
dne 28738
intro 28739
intro 28740
intro 28741
gen 28742
gen 28743
gen 28744
gen 28745
mp 693 28628 28746
intro 28747
imp 5732 89
all 28749
spec 514 137 2897
spec 25718 137 25719
mp 20074 28752 25725
intro 26231
intro 28754
mp 662 2897 28755
intro 28756
dne 28757
mp 657 28753 28758
mp 957 28751 28759
= 137 17
imp 674 89
imp 28761 28762
imp 28763 89
* 203 137
+ 28765 122
= 28766 987
imp 28767 89
imp 14794 28768
imp 28769 89
* 203 17
+ 28771 5
= 28772 987
imp 28773 89
imp 183 28774
imp 28775 89
= 6642 122
imp 28777 89
all 28778
imp 28779 89
imp 18606 9065
imp 9887 28781
spec 224 137 2897
spec 28782 17 28783
+ 22063 17
= 28785 1203
+ 58 137
= 28787 1203
imp 28788 1368
imp 28786 28789
imp 28538 28790
= 366 328
imp 28792 89
all 28793
imp 28794 89
+ 23222 122
= 28796 1646
+ 23726 633
= 28798 1646
imp 28799 214
imp 28797 28800
imp 28795 28801
all 28802
= 2154 365
imp 28804 89
all 28805
imp 28806 89
+ 23075 137
= 28808 1679
= 1544 1679
imp 28810 214
imp 28809 28811
imp 28807 28812
all 28813
all 28814
= 640 3216
= 643 3216
imp 28817 214
imp 28816 28818
imp 638 28819
all 28820
all 28821
all 28822
all 28823
spec 652 987 2897
spec 28824 1 28825
spec 19790 5 28826
spec 28815 122 28827
spec 28803 17 28828
spec 28791 137 28829
mp 183 28830 2897
mp 28773 28831 2897
mp 28767 28832 2897
mp 28780 28784 28833
= 2154 178
imp 28835 89
all 28836
imp 28837 89
+ 19932 137
= 28839 1203
+ 58 17
= 28841 1203
imp 28842 18606
imp 28840 28843
imp 28838 28844
= 1227 328
imp 28846 89
all 28847
imp 28848 89
+ 23222 633
= 28850 1646
+ 23726 122
= 28852 1646
imp 28853 214
imp 28851 28854
imp 28849 28855
all 28856
= 2004 365
imp 28858 89
all 28859
imp 28860 89
+ 23075 987
= 28862 1679
imp 28863 28811
imp 28861 28864
all 28865
all 28866
spec 19790 122 28826
spec 28867 5 28868
spec 28857 137 28869
spec 28845 17 28870
mp 14794 28871 2897
mp 28767 28872 2897
mp 28773 28873 2897
mp 13215 28834 28874
mp 28761 2897 28875
+ 28765 5
= 28766 28877
= 6553 42
imp 28879 28761
spec 19715 5 19716
spec 28880 28765 28881
= 28839 1
= 28785 28841
subst 3456 137 17 28875 9586
refl 28772
law 28886
subst 28884 17 137 28885 28887
= 1 28785
subst 28889 28772 987 2897 28887
subst 16942 28772 28877 28888 28890
subst 28883 987 28877 28891 2897
mp 28878 28882 28892
mp 674 28876 28893
intro 28894
intro 28895
mp 28773 2897 2897
intro 28897
intro 28898
mp 28775 2897 28899
intro 28900
dne 28901
mp 28773 28896 28902
intro 28903
mp 183 2897 2897
intro 28905
intro 28906
mp 28775 2897 28907
intro 28908
dne 28909
mp 183 28904 28910
intro 28911
+ 2675 17
= 28913 1203
imp 28914 89
imp 7833 28915
imp 28916 89
subst 28917 633 203 2897 2897
mp 28776 28912 28918
intro 28919
mp 28767 2897 2897
intro 28921
intro 28922
mp 28769 2897 28923
intro 28924
dne 28925
mp 28767 28920 28926
intro 28927
mp 14794 2897 2897
intro 28929
intro 28930
mp 28769 2897 28931
intro 28932
dne 28933
mp 14794 28928 28934
intro 28935
+ 5490 137
= 28937 1203
imp 28938 89
imp 2158 28939
imp 28940 89
subst 28941 633 203 2897 2897
mp 28770 28936 28942
mp 28764 2897 28943
intro 28944
gen 28945
mp 28750 28760 28946
intro 28947
dne 28948
intro 28949
intro 28950
gen 28951
gen 28952
gen 28953
gen 28954
gen 28955
gen 28956
mp 686 28748 28957
intro 28958
s 19719
+ 28960 1
= 28961 19719
imp 28962 89
all 28963
imp 28964 89
spec 191 640 2897
+ 19734 1
= 28967 19719
imp 28968 89
all 28969
imp 28970 89
= 28961 19734
imp 28972 89
all 28973
imp 28974 89
+ 8002 633
s 28976
+ 28977 1
* 1226 17
+ 28979 137
= 28978 28980
imp 28981 89
all 28982
imp 28983 89
+ 28980 1
= 28985 5
imp 28986 89
all 28987
imp 28988 89
= 28978 5
imp 28990 89
all 28991
imp 28992 89
imp 28989 28993
imp 28984 28994
* 2003 137
+ 28996 987
s 28997
+ 28998 1
= 28999 17
imp 29000 89
all 29001
imp 29002 89
= 28999 5
imp 29004 89
all 29005
imp 29006 89
imp 118 29007
imp 29003 29008
all 29009
s 640
spec 135 29011 2897
spec 29010 643 29012
spec 28995 640 29013
+ 7589 634
+ 29015 1
= 29016 19734
imp 29017 89
all 29018
imp 29019 89
= 28961 29015
imp 29021 89
all 29022
imp 29023 89
+ 8002 1226
= 28978 29025
imp 29026 89
all 29027
imp 29028 89
+ 29025 1
= 29030 5
imp 29031 89
all 29032
imp 29033 89
imp 29034 28993
imp 29029 29035
+ 639 365
spec 29010 29037 29012
spec 29036 643 29038
+ 7589 365
+ 29040 1
= 29041 29015
imp 29042 89
all 29043
imp 29044 89
= 28961 29040
imp 29046 89
all 29047
imp 29048 89
+ 8002 634
= 28978 29050
imp 29051 89
all 29052
imp 29053 89
+ 29050 1
= 29055 5
imp 29056 89
all 29057
imp 29058 89
imp 29059 28993
imp 29054 29060
+ 639 328
spec 29010 29062 29012
spec 29061 29037 29063
= 29011 29062
= 28960 1
imp 29066 28993
spec 120 29011 2897
spec 29067 29062 29068
= 1 29040
addS 639 122
law 29071
refl 29062
law 29073
subst 29070 29062 29011 29072 29074
mp 29065 29069 29075
mp 29049 29064 29076
+ 7589 1
= 29078 7589
imp 29079 89
all 29080
imp 29081 89
+ 8002 1
= 29083 8002
imp 29084 89
all 29085
imp 29086 89
+ 8002 5
= 29055 29088
imp 29089 89
all 29090
imp 29091 89
imp 2158 29092
imp 29087 29093
+ 28996 1
= 29095 28996
imp 29096 89
all 29097
imp 29098 89
+ 28996 17
+ 29100 1
+ 28996 5
= 29101 29102
imp 29103 89
all 29104
imp 29105 89
imp 118 29106
imp 29099 29107
all 29108
+ 17015 1
= 29110 122
imp 29111 89
all 29112
imp 29113 89
+ 17015 17
+ 29115 1
= 29116 145
imp 29117 89
all 29118
imp 29119 89
imp 118 29120
imp 29114 29121
all 29122
all 29123
spec 154 639 2897
spec 29124 639 29125
spec 29109 328 29126
spec 29094 365 29127
spec 102 639 2897
mp 29082 29128 29129
mp 638 29130 2897
mp 29045 29077 29131
mp 29024 29039 29132
+ 2103 1
= 29134 19734
imp 29135 89
all 29136
imp 29137 89
= 29016 2103
imp 29139 89
all 29140
imp 29141 89
= 29030 28979
imp 29143 89
all 29144
imp 29145 89
+ 28979 1
= 29147 5
imp 29148 89
all 29149
imp 29150 89
imp 29151 29034
imp 29146 29152
+ 28996 2003
+ 29154 1
= 29155 17
imp 29156 89
all 29157
imp 29158 89
= 29155 5
imp 29160 89
all 29161
imp 29162 89
imp 118 29163
imp 29159 29164
all 29165
spec 135 29037 2897
spec 29166 642 29167
spec 29153 643 29168
* 634 178
+ 29170 1
= 29171 2103
imp 29172 89
all 29173
imp 29174 89
= 29016 29170
imp 29176 89
all 29177
imp 29178 89
* 1226 328
= 29030 29180
imp 29181 89
all 29182
imp 29183 89
+ 29180 1
= 29185 5
imp 29186 89
all 29187
imp 29188 89
imp 29189 29034
imp 29184 29190
* 365 6
spec 29166 29192 29167
spec 29191 642 29193
= 29037 29192
= 29015 1
imp 29196 29034
spec 120 29037 2897
spec 29197 29192 29198
= 1 29170
mulS 365 5
law 29201
refl 29192
law 29203
subst 29200 29192 29037 29202 29204
mp 29195 29199 29205
mp 29179 29194 29206
= 29185 2427
imp 29208 89
all 29209
imp 29210 89
imp 7833 29211
imp 8001 29212
= 2004 2003
imp 29214 89
all 29215
imp 29216 89
* 2003 17
+ 29218 1
= 29219 3260
imp 29220 89
all 29221
imp 29222 89
imp 118 29223
imp 29217 29224
all 29225
= 1734 122
imp 29227 89
all 29228
imp 29229 89
* 1733 17
+ 29231 1
= 29232 158
imp 29233 89
all 29234
imp 29235 89
imp 118 29236
imp 29230 29237
all 29238
all 29239
spec 167 365 2897
spec 29240 365 29241
spec 29226 6 29242
spec 29213 1 29243
mp 7997 29244 8035
mp 196 29245 2897
mp 29175 29207 29246
mp 29142 29169 29247
= 643 643
spec 29136 17 2897
mp 29249 29250 19848
intro 29251
mp 29138 29248 29252
mp 29020 29133 29253
mp 28975 29014 29254
= 643 640
= 19734 1
imp 29257 28989
spec 120 643 2897
spec 29258 640 29259
= 1 19719
refl 640
law 29262
subst 29261 640 633 2897 29263
subst 29257 633 640 29264 2897
mp 29256 29260 29265
mp 28971 29255 29266
mp 28965 28966 29267
intro 29268
mp 196 29269 25380
intro 29270
dne 29271
intro 29272
intro 29273
intro 29274
gen 29275
gen 29276
gen 29277
gen 29278
gen 29279
gen 29280
mp 653 28959 29281
intro 29282
imp 8254 89
all 29284
imp 29285 89
imp 429 29286
spec 555 5 2897
spec 29287 1 29288
mp 429 29289 28467
imp 609 89
all 29291
imp 29292 89
imp 27848 89
all 29294
imp 29295 89
spec 29294 1 2897
imp 572 27848
imp 673 27875
all 29299
imp 28581 9152
all 29301
all 29302
spec 613 122 2897
spec 29303 17 29304
spec 29300 5 29305
spec 29298 1 29306
mp 547 29307 2897
mp 609 29297 29308
intro 29309
mp 29296 2897 29310
intro 29311
gen 29312
mp 549 2897 29313
intro 29314
dne 29315
mp 29293 2897 29316
intro 29317
gen 29318
mp 552 29290 29319
intro 29320
dne 29321
mp 630 2897 29322
intro 29323
imp 201 12934
+ 59 17
= 29326 17
imp 29327 89
all 29328
imp 29329 89
imp 29330 89
imp 196 29331
imp 29332 89
imp 429 29333
imp 29334 89
imp 29325 29335
imp 29336 89
spec 628 5 2897
intro 5523
mp 29325 2897 29339
spec 25526 1 25527
mp 429 29341 2897
mp 5160 29342 27467
intro 29343
dne 29344
intro 29345
mp 29334 29340 29346
intro 29347
mp 29337 29338 29348
intro 29349
mp 630 2897 29350
intro 29351
mp 202 29324 29352
intro 29353
dne 29354
gen 29355
gen 29356
mp 632 29283 29357
intro 29358
spec 25526 17 25527
imp 196 429
imp 24578 29361
spec 24516 203 24517
spec 29362 17 29363
spec 25721 1 25722
mp 107 29365 8593
mp 519 29364 29366
mp 542 2897 2897
intro 29368
intro 29369
mp 546 2897 29370
intro 29371
dne 29372
mp 542 29367 29373
mp 562 29360 29374
mp 26307 29375 28095
intro 29376
dne 29377
intro 29378
mp 596 2897 29379
mp 542 2897 29373
spec 600 5 2897
mp 546 2897 28596
intro 29383
dne 29384
mp 544 29382 29385
intro 29386
mp 602 29381 29387
intro 29388
intro 29389
mp 606 29380 29390
intro 29391
intro 29392
gen 29393
gen 29394
gen 29395
gen 29396
mp 614 29359 29397
intro 29398
imp 27787 89
imp 673 89
all 29401
imp 29402 89
imp 1364 29403
imp 29404 89
imp 25819 29405
imp 29406 89
imp 29407 89
all 29408
imp 29409 89
spec 29408 5 2897
imp 572 28571
imp 673 27863
all 29413
imp 28581 9140
all 29415
all 29416
spec 583 122 2897
spec 29417 17 29418
spec 29414 5 29419
spec 29412 1 29420
mp 547 29421 2897
mp 579 29411 29422
intro 29423
mp 29410 2897 29424
intro 29425
gen 29426
mp 549 2897 29427
intro 29428
dne 29429
mp 29400 2897 29430
intro 29431
gen 29432
mp 552 29290 29433
intro 29434
dne 29435
mp 592 2897 29436
intro 29437
imp 201 26033
+ 26086 1
= 29440 17
imp 29441 89
imp 291 29442
imp 29443 89
imp 29444 89
all 29445
imp 29446 89
imp 429 29447
imp 29448 89
imp 29439 29449
imp 29450 89
spec 590 0 2897
mp 29439 2897 26083
mp 29448 29453 29346
intro 29454
mp 29451 29452 29455
intro 29456
mp 592 2897 29457
intro 29458
mp 202 29438 29459
intro 29460
dne 29461
gen 29462
gen 29463
mp 594 29399 29464
intro 29465
mp 558 2897 29379
spec 573 1 2897
mp 547 29468 2897
intro 29469
intro 29470
mp 576 29467 29471
intro 29472
intro 29473
gen 29474
gen 29475
gen 29476
gen 29477
mp 584 29466 29478
intro 29479
imp 27781 89
all 29481
imp 29482 89
imp 27793 89
all 29484
imp 29485 89
= 7 178
imp 29487 89
all 29488
imp 29489 89
+ 23726 5
= 29491 137
imp 29492 89
all 29493
imp 29494 89
imp 29495 89
imp 29490 29496
imp 29497 89
imp 29498 89
all 29499
spec 537 1 2897
spec 536 17 29501
+ 23075 1
= 29503 633
imp 29504 89
imp 22106 29505
imp 29506 89
imp 29507 89
all 29508
imp 29509 89
imp 29510 89
all 29511
imp 29512 89
+ 639 1
= 29514 987
imp 29515 89
imp 22184 29516
imp 29517 89
imp 29518 89
all 29519
imp 29520 89
imp 29521 89
all 29522
imp 29523 89
spec 29522 1 2897
imp 1543 29493
imp 29526 89
spec 29508 5 2897
mp 29492 19892 2897
intro 29529
mp 29527 29528 29530
intro 29531
mp 29510 29525 29532
intro 29533
mp 29524 2897 29534
intro 29535
gen 29536
mp 29494 2897 29537
intro 29538
dne 29539
intro 29540
mp 29495 2897 2897
intro 29542
intro 29543
mp 29497 2897 29544
intro 29545
dne 29546
mp 29495 29541 29547
intro 29548
mp 29490 2897 2897
intro 29550
intro 29551
mp 29497 2897 29552
intro 29553
dne 29554
mp 29490 29549 29555
intro 29556
mp 29498 29557 2897
mp 29513 2897 29558
intro 29559
gen 29560
mp 29500 29502 29561
intro 29562
dne 29563
subst 29486 203 5 5875 29564
mp 29483 2897 29565
intro 29566
gen 29567
mp 206 5841 29568
intro 29569
dne 29570
intro 29571
gen 29572
gen 29573
mp 556 29480 29574
intro 29575
= 526 178
imp 29577 89
all 29578
imp 29579 89
imp 29580 89
imp 524 29581
imp 29582 89
imp 29583 89
all 29584
imp 29585 89
imp 536 29586
all 29587
= 29491 0
imp 29589 89
all 29590
imp 29591 89
imp 29592 89
imp 29490 29593
imp 29594 89
imp 29595 89
all 29596
imp 29597 89
ind 536
+ 58 0
= 29600 0
imp 29601 89
all 29602
imp 29603 89
imp 29604 89
imp 519 29605
imp 29606 89
spec 29596 0 2897
+ 5870 0
= 29609 0
spec 29602 0 2897
* 6 0
+ 29612 0
= 29613 1
mul0 203
law 29615
add0 5870
law 29617
subst 29614 5870 0 29616 29618
mp 29610 29611 29619
intro 29620
mp 29604 24508 29621
intro 29622
mp 29607 29608 29623
intro 29624
mp 29598 29599 29625
+ 642 5
= 29627 328
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
imp 22106 29632
imp 29633 89
imp 29634 89
all 29635
imp 29636 89
mp 530 2897 2897
intro 29638
intro 29639
mp 532 2897 29640
intro 29641
dne 29642
+ 19721 5
= 29644 365
imp 29645 89
all 29646
imp 29647 89
imp 29648 89
imp 22184 29649
imp 29650 89
imp 29651 89
all 29652
imp 29653 89
= 6 328
imp 29655 89
= 16552 365
imp 29657 89
all 29658
imp 29659 89
+ 642 178
= 29661 328
imp 29662 89
all 29663
imp 29664 89
imp 29665 89
imp 29660 29666
imp 29667 89
spec 29652 6 2897
imp 14435 89
= 334 5
imp 29671 89
all 29672
imp 29673 89
imp 29670 29674
imp 7833 29675
spec 220 6 2897
spec 29676 328 29677
mp 18898 29678 2897
mp 29656 29679 2897
mp 29660 2897 29680
+ 525 6
= 29682 178
spec 29663 1 2897
+ 639 178
= 29685 1
s 526
s 19707
= 29688 203
refl 29687
law 29690
subst 29689 526 17 2897 29691
addS 525 5
law 29693
subst 29686 29687 178 29692 29694
mp 29683 29684 29695
intro 29696
mp 29665 29681 29697
intro 29698
mp 29668 29669 29699
intro 29700
mp 29654 2897 29701
intro 29702
+ 642 0
= 29704 328
imp 29705 89
all 29706
imp 29707 89
imp 29708 89
imp 20078 29709
imp 29710 89
spec 29652 0 2897
spec 519 122 2897
mp 20078 2897 29713
* 328 203
+ 29715 0
= 29716 178
spec 29706 203 2897
+ 29192 0
= 29719 1
+ 525 328
= 29037 1
+ 64 1
+ 64 178
= 29723 29724
= 1 365
subst 24585 6 328 2897 15712
refl 328
law 29728
subst 29726 328 6 29727 29729
+ 58 6
refl 29731
law 29732
subst 29725 6 328 29730 29733
subst 29722 29682 178 29695 29734
mulS 328 1
law 29736
add0 29715
law 29738
subst 29720 29715 29721 29737 29739
subst 29720 29721 178 29735 29740
mp 29717 29718 29741
intro 29742
mp 29708 29714 29743
intro 29744
mp 29711 29712 29745
intro 29746
mp 29654 2897 29747
intro 29748
mp 29656 29703 29749
intro 29750
dne 29751
mp 29654 2897 29752
intro 29753
gen 29754
mp 529 29643 29755
intro 29756
dne 29757
intro 29758
mp 532 2897 19876
intro 29760
dne 29761
mp 524 29759 29762
mp 29637 2897 29763
intro 29764
gen 29765
mp 535 2897 29766
intro 29767
dne 29768
intro 29769
gen 29770
mp 29588 29626 29771
gen 29772
mp 538 29576 29773
intro 29774
gen 29366
mp 520 29775 29776
intro 29777
spec 208 1 2897
mp 202 29779 29344
intro 29780
gen 29781
mp 515 29778 29782
intro 29783
imp 8578 2894
imp 248 29785
all 29786
* 226 226
= 8529 29788
imp 29789 89
all 29790
imp 29791 89
= 8529 302
imp 29793 89
all 29794
imp 29795 89
imp 214 2894
imp 248 29797
all 29798
imp 29799 513
imp 29796 29800
imp 502 29801
spec 497 226 2897
spec 29802 51 29803
mp 502 29804 7254
+ 2377 51
= 29806 29788
spec 29790 51 2897
= 29806 1
= 1 29788
= 29788 1
* 7226 7226
= 29812 1
* 51 7226
+ 29814 29814
= 29815 1
+ 7226 29814
= 29817 8862
= 29814 1
+ 280 280
= 29820 1
+ 51 280
= 29822 279
refl 29822
law 29824
subst 29823 280 51 6085 29825
+ 1 280
= 29820 29827
refl 29820
law 29829
subst 29828 280 51 6085 29830
subst 29821 29822 7226 29826 29831
spec 6090 51 6096
subst 29819 29820 7226 29832 29833
refl 29817
law 29835
subst 29818 29814 7226 29834 29836
+ 1 29814
= 29815 29838
refl 29815
law 29840
subst 29839 29814 7226 29834 29841
subst 29816 29817 11485 29837 29842
spec 9400 7226 9401
subst 29813 29815 11485 29843 29844
subst 29813 11485 8834 11488 29845
* 7226 226
= 29847 9398
refl 29847
law 29849
subst 29848 226 7226 7242 29850
* 1 226
= 29788 29852
refl 29788
law 29854
subst 29853 226 7226 7242 29855
subst 29811 29847 29812 29851 29856
subst 29811 29812 8834 29846 29857
subst 29810 29788 8834 29858 29855
= 29806 5941
refl 29806
law 29861
subst 29860 2377 8833 9020 29862
subst 29809 8855 8834 8874 29863
subst 29809 8834 29788 29859 29864
mp 29807 29808 29865
intro 29866
mp 29792 29805 29867
= 227 51
imp 29869 89
all 29870
imp 29871 89
spec 191 51 2897
imp 118 248
imp 231 29874
all 29875
spec 135 226 2897
spec 29876 1 29877
spec 29875 51 29878
mp 248 29879 2897
mp 8578 29880 2897
mp 29872 29873 29881
intro 29882
intro 29883
intro 29884
gen 29885
mp 29787 29868 29886
mp 513 29784 29887
intro 29888
= 308 137
imp 29890 89
all 29891
imp 29892 89
= 366 302
imp 29894 89
all 29895
imp 29896 89
imp 29897 89
imp 29893 29898
imp 29899 89
imp 29900 118
all 29901
imp 29902 490
imp 248 29903
all 29904
imp 29905 89
imp 231 29906
imp 29907 89
imp 244 29908
imp 29908 244
imp 29910 89
imp 29909 29911
spec 488 5 2897
mp 29910 2897 2897
intro 29914
intro 29915
mp 29912 29913 29916
intro 29917
dne 29918
mp 231 2897 2897
imp 1485 89
imp 1311 29921
imp 248 29922
spec 29923 1 2897
mp 248 29924 2897
imp 7833 89
imp 29926 1311
spec 297 5 2897
spec 29927 1 29928
imp 29900 89
all 29930
spec 350 17 2897
* 328 328
+ 29933 1
= 29934 137
imp 29935 89
all 29936
imp 29937 89
= 366 29933
imp 29939 89
all 29940
imp 29941 89
* 365 365
= 2154 29943
imp 29944 89
all 29945
imp 29946 89
+ 29943 1
= 29948 5
imp 29949 89
all 29950
imp 29951 89
imp 29952 2158
imp 29947 29953
* 178 178
spec 14016 29955 14017
spec 29954 122 29956
mp 29942 29957 2897
= 29934 299
imp 29959 89
all 29960
imp 29961 89
= 29948 453
imp 29963 89
all 29964
imp 29965 89
= 454 5
imp 29967 89
all 29968
imp 29969 89
imp 29970 29952
imp 29966 29971
* 634 634
+ 29973 1
= 29974 17
imp 29975 89
all 29976
imp 29977 89
= 29974 5
imp 29979 89
all 29980
imp 29981 89
imp 118 29982
imp 29978 29983
all 29984
spec 135 29955 2897
spec 29985 5869 29986
spec 29972 122 29987
= 29948 69
imp 29989 89
all 29990
imp 29991 89
imp 1782 29992
imp 7839 29993
= 2154 122
imp 29995 89
all 29996
imp 29997 89
= 29078 158
imp 29999 89
all 30000
imp 30001 89
imp 118 30002
imp 29998 30003
all 30004
= 1227 122
imp 30006 89
all 30007
imp 30008 89
= 29147 158
imp 30010 89
all 30011
imp 30012 89
imp 118 30013
imp 30009 30014
all 30015
all 30016
spec 167 178 2897
spec 30017 1 30018
spec 30005 178 30019
spec 29994 1 30020
imp 131 1782
imp 370 30022
spec 13841 5 13842
spec 30023 1 30024
mp 22081 30025 2897
= 308 633
imp 30027 89
all 30028
imp 30029 89
= 2154 302
imp 30031 89
all 30032
imp 30033 89
imp 30034 89
imp 30030 30035
imp 30036 89
imp 30037 131
spec 30038 1 2897
mp 29900 30039 2897
mp 118 30026 30040
mp 7833 30021 30041
mp 7833 30042 30041
mp 29962 29988 30043
mp 29893 2897 2897
intro 30045
intro 30046
mp 29899 2897 30047
intro 30048
dne 30049
mp 29893 30044 30050
mp 29938 29958 30051
mp 13992 13993 30052
mp 89 2897 30053
intro 30054
gen 30055
mp 29931 29932 30056
intro 30057
dne 30058
intro 30059
mp 295 29929 30060
mp 214 29925 30061
mp 235 30062 2897
intro 30063
intro 30064
intro 30065
gen 30066
mp 29905 29920 30067
intro 30068
mp 29908 29919 30069
intro 30070
intro 30071
intro 30072
gen 30073
gen 30074
mp 498 29889 30075
intro 30076
mp 248 2897 5341
imp 470 89
all 30079
spec 350 5 2897
imp 7833 354
imp 4609 30082
imp 762 30083
spec 363 5 2897
spec 30084 17 30085
mp 1047 30086 2897
mp 231 30087 2897
spec 28540 17 28541
spec 20028 1 20029
imp 29900 131
spec 30091 1 2897
mp 470 30092 2897
mp 118 30090 30093
mp 183 30089 30094
imp 29900 566
spec 399 17 2897
mp 4609 2897 2897
intro 30098
intro 30099
mp 4614 2897 30100
intro 30101
dne 30102
mp 4609 30097 30103
spec 30096 1 30104
mp 470 30105 2897
mp 542 30095 30106
mp 895 30088 30107
mp 4615 30108 2897
mp 89 2897 30109
intro 30110
gen 30111
mp 30080 30081 30112
intro 30113
dne 30114
intro 30115
intro 30116
intro 30117
gen 30118
mp 480 30078 30119
intro 30120
intro 30121
mp 484 2897 30122
spec 451 1 2897
mp 248 30124 2897
mp 354 30125 2897
imp 30037 118
all 30127
imp 30128 29921
imp 248 30129
spec 30130 1 2897
imp 5347 248
imp 429 30132
spec 220 51 2897
spec 30133 1 30134
spec 424 1 2897
spec 423 17 30136
= 64 17
spec 233 5 2897
= 7500 1
= 1 69
refl 59
law 30142
subst 30141 59 64 22509 30143
subst 30140 59 17 2897 30144
mp 30138 30139 30145
intro 30146
mp 235 30137 30147
imp 248 429
imp 708 30149
spec 24516 226 24517
spec 30150 17 30151
spec 112 51 2897
mp 708 30152 30153
mp 4609 30154 2897
mp 562 29360 30155
mp 26307 30156 28095
intro 30157
mp 26112 30148 30158
mp 201 30159 28464
intro 30160
mp 5161 28463 30161
mp 429 30135 30162
imp 7833 676
spec 199 5 2897
spec 30164 17 30165
mp 895 30166 2897
= 70 17
subst 30168 51 1 5354 20566
subst 30141 59 5 30169 30143
subst 675 59 17 2897 30170
mp 28645 30167 30171
intro 30172
subst 236 51 1 2897 5174
mp 236 30173 30174
intro 30175
mp 5347 30163 30176
mp 248 30131 30177
= 454 137
imp 30179 89
all 30180
imp 30181 89
+ 5591 1
= 30183 633
imp 30184 89
all 30185
imp 30186 89
imp 30187 30038
= 454 987
imp 30189 89
all 30190
imp 30191 89
= 308 987
imp 30193 89
all 30194
imp 30195 89
= 1227 302
imp 30197 89
all 30198
imp 30199 89
imp 30200 89
imp 30196 30201
imp 30202 89
imp 30203 118
imp 30192 30204
all 30205
spec 474 122 2897
spec 30206 5 30207
spec 30188 1 30208
all 570
imp 30210 89
= 454 567
imp 30212 89
all 30213
imp 30214 89
= 30183 658
imp 30216 89
all 30217
imp 30218 89
= 28560 5
imp 30220 89
all 30221
imp 30222 89
= 30183 5
imp 30224 89
all 30225
imp 30226 89
imp 30223 30227
imp 30219 30228
+ 21142 1
= 30230 17
imp 30231 89
all 30232
imp 30233 89
= 30230 5
imp 30235 89
all 30236
imp 30237 89
imp 118 30238
imp 30234 30239
all 30240
spec 135 299 2897
spec 30241 69 30242
spec 30229 122 30243
= 30183 668
imp 30245 89
all 30246
imp 30247 89
imp 131 30248
imp 12781 30249
= 157 821
imp 30251 89
all 30252
imp 30253 89
imp 118 30254
imp 13237 30255
all 30256
= 27852 158
imp 30258 89
all 30259
imp 30260 89
imp 118 30261
imp 28780 30262
all 30263
all 30264
spec 167 5 2897
spec 30265 17 30266
spec 30257 5 30267
spec 30250 5 30268
imp 14082 1368
spec 216 17 2897
spec 30270 5 30271
mp 14081 30272 2897
mp 1379 30269 30273
mp 12929 30274 18892
mp 30215 30244 30275
= 69 122
imp 28605 30223
spec 120 69 2897
spec 30278 122 30279
mp 30277 30280 2897
mp 30211 30276 30281
mp 30182 30209 30282
mp 29900 30283 2897
intro 30284
gen 30285
mp 29902 30178 30286
mp 235 30287 30147
mp 89 2897 30288
intro 30289
all 30091
spec 30130 5 2897
mp 231 30292 2897
= 30183 137
imp 30294 89
all 30295
imp 30296 89
= 30230 633
imp 30298 89
all 30299
imp 30300 89
imp 30037 1592
imp 30301 30302
spec 30206 17 30207
spec 30303 1 30304
= 30183 567
imp 30306 89
all 30307
imp 30308 89
= 30230 658
imp 30310 89
all 30311
imp 30312 89
imp 30223 30238
imp 30313 30314
+ 5525 1
= 30316 17
imp 30317 89
all 30318
imp 30319 89
= 30316 5
imp 30321 89
all 30322
imp 30323 89
imp 118 30324
imp 30320 30325
all 30326
spec 135 453 2897
spec 30327 69 30328
spec 30315 122 30329
= 30230 668
imp 30331 89
all 30332
imp 30333 89
imp 1592 30334
imp 12776 30335
= 27852 821
imp 30337 89
all 30338
imp 30339 89
imp 118 30340
imp 27361 30341
all 30342
= 28214 158
imp 30344 89
all 30345
imp 30346 89
imp 118 30347
imp 27372 30348
all 30349
all 30350
spec 167 17 2897
spec 30351 17 30352
spec 30343 17 30353
spec 30336 5 30354
mp 12772 30355 12896
mp 127 30356 2897
mp 30309 30330 30357
mp 30211 30358 30281
mp 30297 30305 30359
mp 29900 30360 2897
intro 30361
gen 30362
mp 30291 30293 30363
mp 1047 30364 2897
mp 89 2897 30365
intro 30366
mp 210 30290 30367
intro 30368
dne 30369
mp 89 2897 30370
intro 30371
gen 30372
mp 251 2897 30373
intro 30374
dne 30375
intro 30376
mp 442 2897 25731
intro 30378
dne 30379
mp 291 30377 30380
intro 30381
mp 442 2897 5338
intro 30383
dne 30384
mp 248 30382 30385
intro 30386
mp 443 2897 2897
intro 30388
intro 30389
mp 445 2897 30390
intro 30391
dne 30392
mp 443 30387 30393
intro 30394
mp 252 2897 2897
intro 30396
intro 30397
mp 445 2897 30398
intro 30399
dne 30400
mp 252 30395 30401
intro 30402
mp 446 30403 2897
mp 89 2897 30404
intro 30405
gen 30406
mp 448 30126 30407
intro 30408
dne 30409
intro 30410
dne 30411
intro 30412
mp 480 2897 2897
intro 30414
intro 30415
mp 482 2897 30416
intro 30417
dne 30418
mp 480 30413 30419
intro 30420
mp 482 2897 5338
intro 30422
dne 30423
mp 248 30421 30424
intro 30425
mp 483 30426 2897
intro 30427
mp 485 30123 30428
intro 30429
gen 30430
mp 489 30077 30431
intro 30432
spec 296 5 8563
+ 302 1
= 30435 122
imp 30436 89
all 30437
imp 30438 89
= 366 29955
imp 30440 89
all 30441
imp 30442 89
+ 29955 1
= 30444 5
imp 30445 89
all 30446
imp 30447 89
imp 30448 1782
imp 30443 30449
spec 13841 6035 13842
spec 30450 17 30451
mp 467 2897 2897
intro 30453
intro 30454
mp 469 2897 30455
intro 30456
dne 30457
mp 467 30452 30458
= 30435 453
imp 30460 89
all 30461
imp 30462 89
= 30444 5591
imp 30464 89
all 30465
imp 30466 89
imp 30227 30448
imp 30467 30468
= 29934 17
imp 30470 89
all 30471
imp 30472 89
= 29934 5
imp 30474 89
all 30475
imp 30476 89
imp 118 30477
imp 30473 30478
all 30479
spec 135 6035 2897
spec 30480 299 30481
spec 30469 17 30482
= 30444 158
imp 30484 89
all 30485
imp 30486 89
imp 196 30487
imp 895 30488
+ 23224 1
= 30490 668
imp 30491 89
all 30492
imp 30493 89
imp 118 30494
imp 13195 30495
all 30496
+ 23066 1
= 30498 158
imp 30499 89
all 30500
imp 30501 89
imp 118 30502
imp 370 30503
all 30504
all 30505
spec 167 203 2897
spec 30506 5 30507
spec 30497 203 30508
spec 30489 5 30509
mp 291 30510 2897
mp 291 30511 2897
mp 30463 30483 30512
mp 458 30513 2897
mp 30439 30459 30514
mp 13827 13828 30515
intro 30516
mp 441 30434 30517
intro 30518
intro 30519
gen 30520
gen 30521
gen 30522
mp 475 30433 30523
intro 30524
spec 412 1 2897
mp 248 30526 2897
mp 354 30527 2897
imp 542 89
imp 248 30529
imp 30530 89
imp 30531 89
imp 235 30532
imp 30533 89
imp 30534 89
all 30535
imp 30536 89
spec 30535 1 2897
spec 423 5 30136
mp 252 30539 2897
= 0 5
spec 25526 5 25527
spec 30150 5 30151
mp 708 30543 30153
mp 231 30544 2897
mp 374 30542 30545
mp 30541 30546 9072
intro 30547
mp 421 30540 30548
mp 201 30549 28464
intro 30550
mp 5161 28463 30551
mp 429 30135 30552
mp 236 2897 30174
intro 30554
mp 5347 30553 30555
mp 248 2897 30556
spec 219 5 22301
spec 439 1 2897
spec 438 5 30559
mp 252 30560 2897
mp 421 30561 30548
mp 214 30558 30562
mp 401 30563 2897
mp 291 30557 30564
intro 30565
mp 443 30396 30566
intro 30567
mp 446 30538 30568
intro 30569
intro 30570
mp 401 2897 2897
intro 30572
intro 30573
mp 403 2897 30574
intro 30575
dne 30576
mp 401 30571 30577
intro 30578
mp 237 2897 2897
intro 30580
intro 30581
mp 403 2897 30582
intro 30583
dne 30584
mp 237 30579 30585
intro 30586
mp 404 2897 2897
intro 30588
intro 30589
mp 406 2897 30590
intro 30591
dne 30592
mp 404 30587 30593
intro 30594
mp 406 2897 30398
intro 30596
dne 30597
mp 252 30595 30598
intro 30599
mp 407 30600 2897
mp 30537 2897 30601
intro 30602
gen 30603
mp 409 30528 30604
intro 30605
dne 30606
intro 30607
intro 30608
gen 30609
mp 452 30525 30610
intro 30611
= 27774 17
imp 30613 89
all 30614
imp 30615 89
= 123 158
imp 30617 89
all 30618
imp 30619 89
= 138 156
imp 30621 89
all 30622
imp 30623 89
= 157 5
imp 30625 89
all 30626
imp 30627 89
imp 30628 1592
imp 30624 30629
spec 13267 70 13268
spec 30630 5 30631
= 138 668
imp 30633 89
all 30634
imp 30635 89
imp 429 30636
spec 435 17 2897
spec 30637 1 30638
mp 429 30639 28467
mp 30620 30632 30640
imp 27642 30628
spec 120 70 2897
spec 30642 5 30643
mp 260 30644 2897
mp 30616 30641 30645
intro 30646
= 158 597
subst 30648 1 0 2897 27657
subst 27642 5857 0 27662 30649
subst 675 70 0 30650 27658
mp 420 2897 30651
intro 30652
mp 202 30647 30653
mp 127 2897 30654
intro 30655
gen 30656
mp 262 2897 30657
intro 30658
dne 30659
intro 30660
intro 30661
gen 30662
gen 30663
mp 440 30612 30664
intro 30665
+ 20543 1
= 30667 69
imp 30668 89
all 30669
imp 30670 89
= 25 20543
imp 30672 89
all 30673
imp 30674 89
= 123 21314
imp 30676 89
all 30677
imp 30678 89
+ 21314 1
= 30680 5
imp 30681 89
all 30682
imp 30683 89
imp 30684 131
imp 30679 30685
spec 12922 6054 12923
spec 30686 59 30687
= 5 6054
spec 12935 6054 12936
= 1 20543
refl 6054
law 30692
subst 30691 6054 5 20566 30693
mp 30689 30690 30694
mp 30675 30688 30695
= 30680 158
imp 30697 89
all 30698
imp 30699 89
imp 429 30700
imp 12772 30701
= 157 668
imp 30703 89
all 30704
imp 30705 89
imp 118 30706
imp 12776 30707
all 30708
spec 30265 5 30266
spec 30709 51 30710
spec 30702 1 30711
mp 12929 30712 18892
mp 429 30713 2897
mp 30671 30696 30714
intro 30715
gen 30716
gen 30717
mp 436 30666 30718
intro 30719
spec 418 1 2897
subst 252 5 0 2897 2897
mp 417 30721 30722
mp 201 2897 30723
intro 30724
intro 30725
intro 30726
gen 30727
gen 30728
mp 425 30720 30729
intro 30730
= 1 934
refl 48
law 30733
subst 30732 48 5 2897 30734
subst 675 48 0 26641 30735
mp 420 2897 30736
intro 30737
gen 30738
mp 416 2897 30739
intro 30740
dne 30741
intro 30742
gen 30743
mp 419 30731 30744
intro 30745
imp 238 89
imp 30747 89
imp 237 30748
imp 30749 89
imp 30750 89
imp 235 30751
imp 30752 89
imp 30753 89
all 30754
imp 30755 89
spec 30754 1 2897
mp 401 30580 2897
intro 30758
mp 404 30396 30759
intro 30760
mp 407 30757 30761
intro 30762
mp 30756 2897 30763
intro 30764
dne 30765
intro 30766
intro 30767
gen 30768
mp 256 5336 30769
intro 30770
mp 259 2897 30771
intro 30772
dne 30773
intro 30774
intro 30775
gen 30776
mp 413 30746 30777
intro 30778
imp 470 542
imp 4609 30780
spec 396 5 2897
spec 30781 1 30782
mp 231 30783 2897
mp 327 30784 2897
intro 30785
gen 30786
intro 30787
gen 30788
mp 400 30779 30789
intro 30790
= 454 17
imp 30792 89
all 30793
imp 30794 89
= 179 453
imp 30796 89
all 30797
imp 30798 89
= 463 5591
imp 30800 89
all 30801
imp 30802 89
imp 30227 7833
imp 30803 30804
spec 7842 299 7843
spec 30805 5 30806
spec 392 5 2897
mp 231 30808 2897
mp 30799 30807 30809
= 454 299
imp 30811 89
all 30812
imp 30813 89
= 30183 453
imp 30815 89
all 30816
imp 30817 89
imp 29970 30227
imp 30818 30819
spec 30241 5869 30242
spec 30820 5 30821
= 30183 69
imp 30823 89
all 30824
imp 30825 89
imp 131 30826
imp 127 30827
spec 30265 1 30266
spec 165 5 30829
spec 30828 1 30830
mp 118 30831 2897
mp 118 30832 2897
mp 30814 30822 30833
mp 320 2897 2897
intro 30835
intro 30836
mp 326 2897 30837
intro 30838
dne 30839
mp 320 30834 30840
mp 30795 30810 30841
mp 17319 17320 30842
intro 30843
mp 210 27287 30844
intro 30845
intro 30846
gen 30847
gen 30848
mp 397 30791 30849
intro 30850
+ 1166 1
= 30852 299
imp 30853 89
all 30854
imp 30855 89
= 7 1166
imp 30857 89
all 30858
imp 30859 89
= 179 7718
imp 30861 89
all 30862
imp 30863 89
+ 7718 1
= 30865 5
imp 30866 89
all 30867
imp 30868 89
imp 30869 196
imp 30864 30870
s 55
spec 22084 30872 22085
spec 30871 5869 30873
= 203 30872
spec 28545 30872 28546
= 1 1166
= 1166 1
= 1166 203
refl 30872
law 30880
subst 30879 55 1 5909 30881
subst 30878 203 5941 5995 30882
subst 30878 5941 279 5946 30883
subst 30877 30872 279 30884 30881
subst 5977 279 30872 30885 5996
mp 30875 30876 30886
mp 30860 30874 30887
= 30865 453
imp 30889 89
all 30890
imp 30891 89
imp 29970 30869
imp 30892 30893
+ 8129 1
= 30895 17
imp 30896 89
all 30897
imp 30898 89
= 30895 5
imp 30900 89
all 30901
imp 30902 89
imp 118 30903
imp 30899 30904
all 30905
spec 135 30872 2897
spec 30906 5869 30907
spec 30894 5869 30908
= 30865 69
imp 30910 89
all 30911
imp 30912 89
imp 118 30913
imp 374 30914
imp 231 30915
= 30865 158
imp 30917 89
all 30918
imp 30919 89
imp 118 30920
imp 374 30921
imp 4609 30922
all 30923
all 30924
spec 386 51 2897
spec 30925 1 30926
spec 30924 1 30927
spec 30916 1 30928
mp 248 30929 2897
spec 30150 1 30151
mp 708 30931 30153
mp 248 30932 2897
mp 429 30930 30933
mp 102 30934 22041
mp 30856 30909 30935
= 5869 5869
= 299 1
imp 30938 29970
spec 120 5869 2897
spec 30939 5869 30940
refl 5869
law 30942
mp 30937 30941 30943
mp 312 30936 30944
mp 30856 30888 30945
intro 30946
gen 30947
mp 393 30851 30948
intro 30949
= 376 23066
imp 30951 89
all 30952
imp 30953 89
s 7259
+ 30955 1
= 30956 18562
imp 30957 89
all 30958
imp 30959 89
+ 18562 1
= 30961 5
imp 30962 89
all 30963
imp 30964 89
= 30956 5
imp 30966 89
all 30967
imp 30968 89
imp 30965 30969
imp 30960 30970
s 7269
+ 30972 1
= 30973 17
imp 30974 89
all 30975
imp 30976 89
= 30973 5
imp 30978 89
all 30979
imp 30980 89
imp 118 30981
imp 30977 30982
all 30983
spec 135 22414 2897
spec 30984 23075 30985
spec 30971 70 30986
+ 156 51
+ 30988 1
= 30989 23066
imp 30990 89
all 30991
imp 30992 89
= 376 30988
imp 30994 89
all 30995
imp 30996 89
+ 7259 51
= 30956 30998
imp 30999 89
all 31000
imp 31001 89
+ 30998 1
= 31003 5
imp 31004 89
all 31005
imp 31006 89
imp 31007 30969
imp 31002 31008
+ 158 51
spec 30984 31010 30985
spec 31009 23075 31011
= 22414 31010
= 375 1
imp 31014 30969
spec 120 22414 2897
spec 31015 31010 31016
= 1 30988
= 30988 1
spec 23258 51 23259
= 30988 5941
refl 31010
law 31022
subst 31021 158 7320 21847 31023
subst 31019 22622 22433 31020 31024
subst 31018 31010 22433 31025 31023
+ 7429 51
= 1 31027
= 31027 1
+ 7429 0
s 31030
= 31031 203
add0 7320
law 31033
refl 22628
law 31035
subst 31032 22627 7320 31034 31036
addS 7320 0
law 31038
subst 31029 22628 17247 31037 31039
refl 22622
law 31041
subst 31028 22622 17247 31040 31042
= 375 203
refl 22414
law 31045
subst 31044 158 7320 21847 31046
subst 31014 17247 22622 31043 31047
subst 31014 22622 22433 31020 31048
subst 31014 22433 31010 31026 31049
mp 31013 31017 31050
mp 30997 31012 31051
+ 156 17
+ 31053 1
= 31054 23066
imp 31055 89
all 31056
imp 31057 89
= 30989 31053
imp 31059 89
all 31060
imp 31061 89
+ 7259 122
= 31003 31063
imp 31064 89
all 31065
imp 31066 89
+ 31063 1
= 31068 5
imp 31069 89
all 31070
imp 31071 89
imp 31072 31007
imp 31067 31073
+ 7269 51
+ 31075 1
= 31076 17
imp 31077 89
all 31078
imp 31079 89
= 31076 5
imp 31081 89
all 31082
imp 31083 89
imp 118 31084
imp 31080 31085
all 31086
+ 158 5
spec 135 31010 2897
spec 31087 31088 31089
spec 31074 23075 31090
= 157 156
imp 31092 89
all 31093
imp 31094 89
+ 7259 1
= 31096 7259
imp 31097 89
all 31098
imp 31099 89
+ 7259 5
= 31003 31101
imp 31102 89
all 31103
imp 31104 89
imp 429 31105
imp 31100 31106
+ 7269 1
= 31108 7269
imp 31109 89
all 31110
imp 31111 89
+ 7269 17
+ 31113 1
+ 7269 5
= 31114 31115
imp 31116 89
all 31117
imp 31118 89
imp 118 31119
imp 31112 31120
all 31121
* 1203 633
+ 31123 1
= 31124 122
imp 31125 89
all 31126
imp 31127 89
+ 31123 17
+ 31129 1
= 31130 145
imp 31131 89
all 31132
imp 31133 89
imp 118 31134
imp 31128 31135
all 31136
all 31137
spec 154 158 2897
spec 31138 158 31139
spec 31122 51 31140
spec 31107 5 31141
spec 102 158 2897
mp 31095 31142 31143
mp 374 31144 2897
mp 31062 31091 31145
= 31088 23075
= 31053 1
imp 31148 31072
spec 120 31088 2897
spec 31149 23075 31150
= 1 23066
subst 31152 23075 23390 23539 23537
+ 7320 5
spec 23258 5 23259
= 31053 42
refl 31088
law 31157
subst 31156 158 7320 21847 31158
subst 31148 31154 23390 31155 31159
subst 31148 23390 23075 31153 31160
mp 31147 31151 31161
mp 31058 31146 31162
mp 30993 31052 31163
mp 30954 30987 31164
= 2154 137
imp 31166 89
all 31167
imp 31168 89
= 30961 668
imp 31170 89
all 31171
imp 31172 89
imp 131 31173
imp 31169 31174
= 1227 633
imp 31176 89
all 31177
imp 31178 89
= 29147 821
imp 31180 89
all 31181
imp 31182 89
imp 118 31183
imp 31179 31184
all 31185
= 2004 122
imp 31187 89
all 31188
imp 31189 89
= 29219 158
imp 31191 89
all 31192
imp 31193 89
imp 118 31194
imp 31190 31195
all 31196
all 31197
spec 167 328 2897
spec 31198 17 31199
spec 31186 5 31200
spec 31175 1 31201
mp 370 31202 2897
mp 118 31203 2897
mp 30502 31165 31204
intro 31205
intro 31206
intro 31207
gen 31208
gen 31209
gen 31210
gen 31211
mp 387 30950 31212
intro 31213
imp 8101 89
imp 676 354
imp 31215 31216
imp 762 31217
spec 358 5 2897
spec 31218 1 31219
mp 263 31220 2897
spec 5348 5 5349
mp 231 31222 2897
mp 2912 31223 10139
intro 31224
mp 353 31221 31225
spec 30164 1 30165
mp 196 31227 2897
mp 197 31226 31228
intro 31229
intro 31230
intro 31231
gen 31232
gen 31233
mp 364 31214 31234
intro 31235
spec 255 5 25131
mp 263 31237 2897
mp 353 31238 2897
mp 114 2897 31239
intro 31240
intro 31241
intro 31242
intro 31243
gen 31244
gen 31245
mp 359 31236 31246
intro 31247
= 308 178
imp 31249 89
all 31250
imp 31251 89
= 16552 302
imp 31253 89
all 31254
imp 31255 89
imp 31256 89
imp 31252 31257
imp 31258 89
imp 31259 89
all 31260
imp 31261 89
imp 350 31262
all 31263
= 308 0
imp 31265 89
all 31266
imp 31267 89
= 279 302
imp 31269 89
all 31270
imp 31271 89
imp 31272 89
imp 31268 31273
imp 31274 89
imp 31275 89
all 31276
imp 31277 89
ind 350
spec 31276 0 2897
mp 287 31280 2897
intro 31281
mp 31278 31279 31282
= 308 365
imp 31284 89
all 31285
imp 31286 89
= 14962 302
imp 31288 89
all 31289
imp 31290 89
imp 31291 89
imp 31287 31292
imp 31293 89
imp 31294 89
all 31295
imp 31296 89
imp 470 31297
spec 346 5 2897
spec 31298 1 31299
mp 327 31300 2897
mp 344 2897 31301
intro 31302
gen 31303
mp 349 2897 31304
intro 31305
dne 31306
intro 31307
gen 31308
mp 31264 31283 31309
mp 351 31248 31310
intro 31311
= 30435 178
imp 31313 89
all 31314
imp 31315 89
* 1238 1238
= 16552 31317
imp 31318 89
all 31319
imp 31320 89
imp 31321 89
imp 31316 31322
imp 31323 89
spec 342 203 2897
* 1240 1240
= 7 31326
imp 31327 89
all 31328
imp 31329 89
imp 31330 89
imp 30448 31331
imp 31332 89
= 8 29955
imp 31334 89
all 31335
imp 31336 89
imp 31337 6036
imp 30448 31338
spec 224 6035 2897
spec 31339 6 31340
imp 29674 89
imp 31342 24468
spec 297 6 2897
spec 31343 6035 31344
mp 31257 31345 2897
mp 31316 31341 31346
mp 324 2897 2897
intro 31348
intro 31349
mp 326 2897 31350
intro 31351
dne 31352
mp 324 31347 31353
spec 315 203 2897
subst 31333 6035 6 31354 31355
mp 31324 31325 31356
intro 31357
mp 344 2897 31358
intro 31359
spec 342 1 2897
imp 131 29970
imp 458 31362
= 30183 17
imp 31364 89
all 31365
imp 31366 89
imp 118 30227
imp 31367 31368
all 31369
spec 135 5869 2897
spec 31370 5 31371
spec 31363 6 31372
mp 320 31373 30840
mp 19495 31374 27305
mp 31252 2897 31375
mp 31256 31376 2897
intro 31377
mp 31259 31361 31378
intro 31379
mp 344 2897 31380
intro 31381
mp 31257 31360 31382
intro 31383
dne 31384
intro 31385
gen 31386
gen 31387
mp 347 31312 31388
intro 31389
spec 102 5869 2897
mp 312 2897 31391
spec 306 1 2897
mp 306 31392 31393
intro 31394
gen 31395
mp 316 31390 31396
intro 31397
s 5869
+ 31399 730
= 31400 6035
spec 304 730 2897
+ 300 2307
= 31403 1
= 1 302
subst 31405 6035 5881 6118 6115
+ 24297 730
+ 51 299
+ 31408 2307
= 31409 1
+ 5869 730
+ 51 31411
+ 299 2307
+ 51 31413
= 31414 279
= 31413 1
+ 5869 1
+ 1 31417
+ 299 5
+ 5 31419
= 31420 8
spec 24305 1 24306
refl 31418
law 31423
subst 31421 31417 5879 31422 31424
spec 23964 1 23965
subst 31416 31418 5880 31425 31426
refl 31412
law 31428
subst 31415 31411 5880 31427 31429
+ 31408 1
= 31431 23806
spec 5953 5869 5954
spec 31432 730 31433
subst 31410 31412 5881 31430 31434
+ 1 2307
= 31403 31436
= 300 1
= 1 24302
= 24302 1
+ 5869 0
s 31441
+ 299 0
s 31443
= 31444 203
add0 5869
law 31446
refl 31442
law 31448
subst 31445 31441 5869 31447 31449
addS 5869 0
law 31451
subst 31440 31442 31399 31450 31452
refl 24300
law 31454
subst 31439 24300 31399 31453 31455
subst 31438 24300 24297 24307 31456
refl 31400
law 31458
subst 31437 31399 24297 31457 31459
subst 31404 31407 5881 31435 31460
subst 31404 5881 6035 31406 31461
mp 31401 31402 31462
intro 31463
gen 31464
mp 307 31398 31465
intro 31466
mp 196 2897 25380
intro 31468
dne 31469
intro 31470
gen 31471
gen 31472
mp 298 31467 31473
intro 31474
mp 214 30558 28312
spec 12935 1 12936
subst 253 1 5 2897 5353
mp 114 31477 31478
mp 118 2897 31479
intro 31480
mp 401 31476 31481
intro 31482
gen 31483
gen 31484
mp 294 31475 31485
intro 31486
+ 273 0
= 31488 0
spec 276 0 2897
= 31488 1
= 31488 5980
mul0 0
law 31493
refl 31488
law 31495
subst 31492 273 0 31494 31496
subst 31491 5419 0 5424 31497
mp 31489 31490 31498
intro 31499
mp 278 2897 31500
= 7229 280
spec 282 0 2897
subst 24891 51 280 24742 7233
mp 31502 31503 31504
intro 31505
mp 284 31501 31506
intro 31507
mp 287 31487 31508
intro 31509
intro 29920
intro 31511
mp 243 2897 31512
intro 31513
dne 31514
mp 231 31222 31515
mp 2912 31516 10139
intro 31517
mp 353 31238 31518
intro 31519
mp 264 2897 31520
spec 92 5 2897
subst 762 5 1 2897 31522
intro 31523
mp 265 31521 31524
intro 31525
intro 31526
intro 31527
gen 31528
gen 31529
mp 272 31510 31530
intro 31531
spec 7842 1 7843
spec 22083 5 31533
spec 16837 1 16838
mp 118 31535 2897
mp 197 31536 2897
mp 196 31534 31537
mp 214 31538 2897
mp 17319 17320 31539
intro 31540
dne 31541
intro 31542
intro 31543
gen 31544
gen 31545
mp 225 31532 31546
intro 31547
mp 202 29779 2897
spec 368 1 2897
+ 365 5
= 31551 1
= 1 143
refl 145
law 31554
subst 31553 145 17 2897 31555
subst 595 17 145 31556 5867
= 31551 138
+ 20683 5
= 31559 1
+ 20683 1
= 31561 13888
spec 5953 122 5954
spec 31562 1 31563
subst 31560 9193 13876 13886 31564
= 31551 13
refl 463
law 31567
subst 31566 328 10660 21488 31568
subst 31552 12727 13876 31565 31569
subst 31552 13876 13855 13900 31570
subst 31558 203 5 5875 31571
subst 31552 145 17 31557 31572
mp 22078 31550 31573
intro 31574
mp 370 2897 31575
intro 31576
gen 31577
mp 206 31549 31578
intro 31579
dne 31580
mp 22081 2897 31581
intro 31582
= 122 123
subst 31584 0 1 27467 27473
subst 8126 25 5 2897 31585
mp 37 2897 31586
intro 31587
dne 31588
mp 22081 2897 31589
intro 31590
mp 202 31583 31591
intro 31592
dne 31593
mp 22081 2897 31594
intro 31595
gen 31596
mp 117 2897 31597
intro 31598
dne 31599
intro 31600
intro 31601
gen 31602
gen 31603
mp 221 31548 31604
intro 31605
= 8 178
imp 31607 89
all 31608
imp 31609 89
imp 295 31610
all 31611
imp 216 31612
all 31613
imp 107 89
imp 31615 748
all 31616
ind 216
mp 107 2897 8593
intro 31619
dne 31620
intro 31621
gen 31622
mp 31617 31618 31623
= 25 328
imp 31625 89
all 31626
imp 31627 89
spec 185 1 2897
spec 184 17 31629
spec 30270 1 2897
spec 14795 1 14796
mp 131 31632 2897
subst 1782 203 5 5875 31633
mp 22081 2897 31634
intro 31635
mp 1315 31631 31636
mp 1311 31630 31637
subst 24539 203 5 5875 31638
mp 31628 2897 31639
intro 31640
gen 31641
mp 206 31549 31642
intro 31643
dne 31644
mp 31610 2897 31645
intro 31646
spec 107 6 2897
subst 24468 0 1 27467 31648
mp 31610 2897 31649
intro 31650
mp 202 31647 31651
intro 31652
dne 31653
intro 31654
gen 31655
intro 31656
gen 31657
mp 31614 31624 31658
mp 217 31606 31659
intro 31660
= 203 0
imp 31662 89
= 6 203
imp 31664 89
all 31665
imp 31666 89
imp 31663 31667
imp 208 31668
all 31669
imp 26033 89
= 0 203
imp 31672 89
all 31673
imp 31674 89
imp 31671 31675
ind 208
mp 26033 2897 5180
intro 31678
dne 31679
intro 31680
mp 31676 31677 31681
= 203 203
spec 31665 1 2897
refl 203
law 31685
mp 31683 31684 31686
intro 31687
intro 31688
intro 31689
gen 31690
mp 31670 31682 31691
mp 209 31661 31692
intro 31693
mp 196 31534 2897
spec 120 1 2897
spec 119 5 31696
mp 253 31697 26621
mp 214 31695 31698
mp 17319 17320 31699
intro 31700
intro 31701
gen 31702
gen 31703
mp 200 31694 31704
intro 31705
nz 1
law 31707
+ 5 203
= 31709 5982
+ 1 6
= 31711 5980
= 6 0
imp 31712 31713
+ 1 178
= 31715 13
= 178 5
imp 31716 31717
all 31718
spec 46 203 2897
spec 31719 0 31720
spec 31714 5 31721
+ 17 6
= 31723 1
subst 22993 5 5982 27565 2897
+ 17 5892
= 31726 1
spec 14385 1 14388
subst 31727 5951 22990 23000 31728
= 31723 25
refl 31709
law 31731
subst 31730 203 279 5996 31732
subst 31724 11378 22990 31729 31733
subst 31724 22990 7 23008 31734
subst 31724 7 5982 31725 31735
mp 31710 31722 31736
mp 31662 31708 31737
mp 89 2897 31738
intro 31739
gen 31740
mp 189 2897 31741
intro 31742
dne 31743
intro 31744
gen 31745
mp 192 31706 31746
intro 31747
spec 28536 1 2897
+ 328 5
= 31750 203
subst 238 5 25 27446 5523
= 31750 1
+ 51 42
s 25
s 145
= 1 31756
= 31756 1
+ 42 51
+ 882 51
= 31760 1
+ 1 4722
spec 11379 17 11381
+ 1 5699
+ 5 5683
= 31765 8
refl 31764
law 31767
subst 31766 5699 4722 5705 31768
= 27252 9989
spec 22 17 13916
spec 31770 51 31771
subst 31761 31764 31762 31769 31772
subst 31761 31762 31754 31763 31773
s 42
= 1 31760
+ 42 0
s 31777
+ 882 0
s 31779
= 31780 203
add0 42
law 31782
refl 31778
law 31784
subst 31781 31777 42 31783 31785
addS 42 0
law 31787
subst 31761 31778 31775 31786 31788
refl 31759
law 31790
subst 31776 31759 31775 31789 31791
= 31756 203
refl 31755
law 31794
subst 31793 25 42 9996 31795
subst 31758 31775 31759 31792 31796
subst 31758 31759 31754 31774 31797
subst 31757 31755 31754 31798 31795
+ 10660 5
= 31800 1
+ 51 145
= 31802 279
refl 14384
law 31804
subst 31803 25 42 9996 31805
spec 12728 1 12729
subst 31801 14384 31754 31806 31807
= 31750 13
refl 179
law 31810
subst 31809 178 4722 5724 31811
subst 31753 14393 31754 31808 31812
subst 31753 31754 31755 31799 31813
subst 31751 25 5 31752 31814
mp 180 31749 31815
intro 31816
mp 28538 2897 31817
intro 31818
gen 31819
mp 117 2897 31820
intro 31821
dne 31822
intro 31823
gen 31824
gen 31825
mp 186 31748 31826
intro 31827
spec 140 1 2897
+ 123 5
= 31830 18
= 6564 123
= 6563 122
imp 31832 31833
= 18418 8
= 6250 5
imp 31835 31836
all 31837
spec 40 123 2897
spec 31838 17 31839
spec 31834 5 31840
+ 6563 17
= 31842 1
+ 1 882
+ 143 5
= 1 31845
= 31845 1
+ 820 5
= 31848 1
+ 5 5702
spec 32 122 20792
+ 17 6563
= 31852 25
refl 9989
law 31854
subst 31853 123 5702 13883 31855
+ 17 138
= 27261 31857
spec 20455 122 20456
spec 31858 1 31859
subst 31849 9989 31850 31856 31860
subst 31849 31850 31844 31851 31861
= 31845 13
refl 169
law 31864
subst 31863 145 882 27123 31865
subst 31847 27252 31844 31862 31866
subst 31846 169 31844 31867 31865
+ 5702 5
+ 13902 17
= 31870 1
+ 1 145
+ 5 143
= 31873 8
refl 31872
law 31875
subst 31874 145 882 27123 31876
spec 13915 5 13917
subst 31871 31872 31844 31877 31878
= 31842 42
refl 31830
law 31881
subst 31880 123 5702 13883 31882
subst 31843 31869 31844 31879 31883
subst 31843 31844 169 31868 31884
subst 31843 169 18 2897 31885
mp 31831 31841 31886
mp 124 31829 31887
intro 31888
mp 142 2897 31889
intro 31890
gen 31891
mp 172 2897 31892
intro 31893
dne 31894
intro 31895
gen 31896
gen 31897
gen 31898
mp 177 31828 31899
intro 31900
= 31096 156
imp 31902 89
all 31903
imp 31904 89
= 31108 7259
imp 31906 89
all 31907
imp 31908 89
+ 7320 786
+ 7259 31910
= 31911 156
spec 31907 31910 2897
+ 7429 64
+ 7269 31914
= 31915 2675
= 1 20346
refl 1467
law 31918
subst 31917 1467 137 2897 31919
subst 3456 137 1467 31920 9586
* 20346 5
+ 7429 31922
+ 7269 31923
* 20346 1
= 31924 31925
= 1 6563
subst 31927 123 17 2897 13794
subst 595 17 123 31928 5867
= 31924 1
+ 7320 1944
+ 5490 31931
+ 64 31932
* 1467 123
* 20346 6563
= 1 31935
= 31935 1
* 27176 5702
+ 17 987
* 31939 13902
= 31940 1
+ 64 7320
+ 5490 1944
+ 31942 31943
+ 7500 7429
+ 2601 16269
+ 31945 31946
= 31947 1
+ 7320 31943
+ 64 31949
+ 7429 31946
+ 7500 31951
= 31952 21156
+ 7429 6537
+ 2601 22453
= 31954 31955
spec 23419 5490 23420
spec 31956 1944 31957
refl 31950
law 31959
subst 31953 31949 31932 31958 31960
+ 31945 1
+ 7500 22453
= 31962 31963
spec 21261 7320 21262
spec 31964 31943 31965
subst 31948 31950 31933 31961 31966
* 5 5702
* 633 5702
+ 31968 31969
* 17 13902
* 987 13902
+ 31971 31972
= 31973 1
+ 31942 31969
+ 31945 31972
= 31976 31962
= 31972 1
+ 824 7259
+ 988 7269
= 31980 1
+ 5490 7259
+ 2601 7269
= 31983 6537
spec 6575 122 6576
refl 31982
law 31986
subst 31984 7259 1944 31985 31987
+ 1 7269
= 31980 31989
refl 31979
law 31991
subst 31990 824 5490 6577 31992
subst 31981 31982 31943 31988 31993
* 987 8
+ 988 990
= 31995 31996
spec 28362 1 28363
spec 31997 122 31998
subst 31978 31979 31943 31994 31999
refl 31975
law 32001
subst 31977 31969 31943 32000 32002
+ 1 31972
= 31973 32004
= 31971 1
+ 59 7320
+ 69 7429
= 32008 23257
refl 32007
law 32010
subst 32009 59 64 22509 32011
spec 20557 1 20558
spec 72 122 32013
subst 32006 32007 31942 32012 32014
refl 31970
law 32016
subst 32005 31968 31942 32015 32017
subst 31974 31975 31944 32003 32018
* 31939 1
+ 70 990
= 32020 32021
* 145 1
+ 597 59
= 32023 32024
all 32025
spec 80 5 2897
spec 32026 633 32027
spec 32022 5702 32028
subst 31941 31970 31944 32019 32029
subst 31941 31944 31933 31967 32030
* 27176 123
* 31939 6563
= 32033 32020
refl 32032
law 32035
subst 32034 123 5702 13883 32036
* 1 6563
= 31935 32038
spec 20645 5 20646
refl 31934
law 32041
subst 32039 1467 27176 32040 32042
subst 31937 32032 31938 32037 32043
subst 31937 31938 31933 32031 32044
subst 31936 31934 31933 32045 32042
+ 5490 7320
+ 64 32047
+ 1944 32048
+ 2601 7429
+ 7500 32050
+ 16269 32051
= 32052 1
+ 1944 32047
+ 64 32054
+ 16269 32050
+ 7500 32056
= 32057 21156
= 32056 1
+ 1944 7320
+ 5490 32060
+ 16269 7429
+ 2601 32062
= 32063 6537
+ 16269 1
+ 1 16269
= 32065 32066
spec 15 1944 2897
spec 32067 7320 32068
refl 32061
law 32070
subst 32064 32060 31931 32069 32071
+ 16269 6537
+ 2601 32065
= 32073 32074
+ 16299 8
+ 16299 1
+ 5 32077
= 32076 32078
all 32079
spec 34 1944 2897
spec 32080 5490 32081
spec 32075 7320 32082
subst 32059 32061 31932 32072 32083
refl 32055
law 32085
subst 32058 32054 31932 32084 32086
+ 16269 21156
+ 7500 32065
= 32088 32089
spec 32080 64 32081
spec 32090 32047 32091
subst 32053 32055 31933 32087 32092
* 1467 1
+ 7320 32094
+ 1944 32095
+ 16269 31923
= 32097 32065
= 31923 1
+ 64 5490
+ 7320 32100
+ 7500 2601
+ 7429 32102
= 32103 1
+ 7320 5490
+ 64 32105
+ 7429 2601
+ 7500 32107
= 32108 21156
spec 23258 5490 23259
refl 32106
law 32111
subst 32109 32105 32047 32110 32112
+ 7429 21156
= 32114 31963
spec 23419 64 23420
spec 32115 5490 32116
subst 32104 32106 32048 32113 32117
= 31923 22453
= 31922 1
* 27176 1
* 31939 5
= 32122 1
+ 59 824
+ 69 988
= 32125 1
+ 64 824
+ 7500 988
= 32128 21156
refl 32127
law 32130
subst 32129 824 5490 6577 32131
= 32125 6581
refl 32124
law 32134
subst 32133 59 64 22509 32135
subst 32126 32127 32100 32132 32136
spec 32022 1 32028
subst 32123 32124 32100 32137 32138
= 31922 64
refl 32094
law 32141
subst 32140 1467 27176 32040 32142
subst 32120 32121 32100 32139 32143
refl 32095
law 32145
subst 32119 32094 32100 32144 32146
subst 32099 32101 32048 32118 32147
refl 32096
law 32149
subst 32098 32095 32048 32148 32150
+ 1 31923
= 31924 32152
+ 7259 32095
refl 32154
law 32155
subst 32153 7259 1944 31985 32156
subst 31930 32096 32049 32151 32157
subst 31930 32049 31933 32093 32158
subst 31930 31933 31934 32046 32159
subst 31926 123 17 31929 32160
subst 31916 1467 137 31921 32161
mp 31912 31913 32162
intro 32163
mp 31909 2897 32164
intro 32165
gen 32166
mp 126 2897 32167
intro 32168
dne 32169
mp 31905 2897 32170
intro 32171
gen 32172
mp 141 2897 32173
intro 32174
dne 32175
intro 32176
intro 32177
gen 32178
gen 32179
gen 32180
gen 32181
mp 168 31901 32182
intro 32183
+ 6491 1
= 32185 143
imp 32186 89
all 32187
imp 32188 89
+ 6501 1
= 32190 6491
imp 32191 89
all 32192
imp 32193 89
+ 6491 8
= 32195 143
spec 32192 8 2897
+ 6501 18
= 32198 5702
= 32198 27373
= 32198 1
+ 5 6676
+ 1 32202
+ 1467 123
+ 20346 6563
= 1 32205
= 32205 1
+ 27176 5702
+ 31939 13902
= 32209 1
+ 1 6676
+ 5 32211
spec 32 6676 20792
+ 633 5702
+ 5 32214
+ 987 13902
+ 17 32216
= 32217 25
= 32216 1
+ 1 6491
+ 5 6501
= 32221 8
spec 20645 122 20646
refl 32220
law 32224
subst 32222 6491 6676 32223 32225
+ 1203 8
+ 5 7816
= 32227 32228
all 32229
spec 34 633 2897
spec 32230 1 32231
spec 26799 122 32232
subst 32219 32220 32211 32226 32233
refl 32215
law 32235
subst 32218 32214 32211 32234 32236
+ 31939 1
+ 17 9683
= 32238 32239
spec 20455 633 20456
spec 32240 5702 32241
subst 32210 32215 32212 32237 32242
subst 32210 32212 32203 32213 32243
+ 27176 123
+ 31939 6563
= 32246 32238
refl 32245
law 32248
subst 32247 123 5702 13883 32249
+ 1 6563
= 32205 32251
refl 32204
law 32253
subst 32252 1467 27176 32040 32254
subst 32207 32245 32208 32250 32255
subst 32207 32208 32203 32244 32256
subst 32206 32204 32203 32257 32254
+ 6676 13
+ 27692 20499
= 32260 1
+ 1 27176
+ 122 32262
+ 5 31939
+ 137 32264
= 32265 1
+ 122 27176
+ 1 32267
+ 137 31939
+ 5 32269
= 32270 8
+ 137 25
= 32272 31857
spec 13893 5 13894
spec 32273 633 32274
refl 32268
law 32276
subst 32271 32267 32202 32275 32277
spec 6543 27176 20929
subst 32266 32268 32203 32278 32279
+ 633 13
+ 122 32281
+ 987 20499
+ 137 32283
= 32284 138
= 32283 1
+ 1 1467
+ 5 20346
= 32288 8
refl 32287
law 32290
subst 32289 1467 27176 32040 32291
spec 26799 5 32232
subst 32286 32287 32262 32292 32293
refl 32282
law 32295
subst 32285 32281 32262 32294 32296
+ 27692 1
+ 137 9683
= 32298 32299
spec 14308 633 14309
spec 32300 13 32301
subst 32261 32282 32263 32297 32302
subst 32261 32263 32203 32280 32303
+ 6676 8
+ 27692 18
= 32306 32298
refl 32305
law 32308
subst 32307 8 13 20738 32309
+ 1 18
= 32198 32311
refl 32195
law 32313
subst 32312 6491 6676 32223 32314
subst 32201 32305 32259 32310 32315
subst 32201 32259 32203 32304 32316
subst 32201 32203 32204 32258 32317
subst 32200 123 17 31929 32318
subst 32199 1467 137 31921 32319
mp 32196 32197 32320
intro 32321
mp 32194 2897 32322
intro 32323
gen 32324
mp 126 2897 32325
intro 32326
dne 32327
mp 32189 2897 32328
intro 32329
gen 32330
mp 141 2897 32331
intro 32332
dne 32333
intro 32334
intro 32335
gen 32336
gen 32337
gen 32338
gen 32339
mp 155 32184 32340
intro 32341
= 6541 17
spec 28778 8 2897
+ 633 18
= 32345 1
= 32345 13
= 1 6250
subst 32348 6563 122 2897 18543
subst 4705 122 6563 32349 4917
+ 1 13902
+ 6250 5
= 1 32352
= 32352 1
+ 18711 5
= 32355 1
+ 5 6553
spec 32 137 20792
+ 17 1467
= 32359 25
spec 6644 1 6645
refl 6542
law 32362
subst 32360 138 6553 32361 32363
+ 17 6642
= 27273 32365
spec 20455 137 20456
spec 32366 1 32367
subst 32356 6542 32357 32364 32368
subst 32356 32357 32351 32358 32369
= 32352 13
spec 6644 5 6645
refl 6564
law 32373
subst 32371 6563 13902 32372 32374
subst 32354 13914 32351 32370 32375
subst 32353 6564 32351 32376 32374
+ 137 13
+ 633 20499
= 32379 1
+ 5 6250
= 32381 8
refl 32251
law 32383
subst 32382 6563 13902 32372 32384
spec 26800 1 26801
spec 13892 5 32386
subst 32380 32251 32351 32385 32387
= 32345 6642
refl 6541
law 32390
subst 32389 8 13 20738 32391
subst 32346 32378 32351 32388 32392
subst 32346 32351 6564 32377 32393
subst 32347 6563 122 32350 32394
subst 32346 123 17 31929 32395
mp 32343 32344 32396
intro 32397
mp 28780 2897 32398
intro 32399
gen 32400
mp 126 2897 32401
intro 32402
dne 32403
mp 12811 2897 32404
intro 32405
gen 32406
mp 126 2897 32407
intro 32408
dne 32409
intro 32410
intro 32411
gen 32412
gen 32413
gen 32414
mp 136 32342 32415
intro 32416
= 5982 1
spec 116 0 2897
= 5710 1
subst 32420 5 1 2897 14443
mp 32418 32419 32421
intro 32422
intro 32423
gen 32424
gen 32425
mp 121 32417 32426
intro 32427
= 5941 203
spec 110 51 2897
subst 2248 203 279 5996 31686
subst 5979 279 203 32431 5946
mp 32429 32430 32432
intro 32433
gen 32434
mp 113 32428 32435
intro 32436
spec 105 1 2897
mp 3 32438 28603
intro 32439
gen 32440
mp 108 32437 32441
intro 32442
= 5980 1
spec 100 0 2897
mp 32444 32445 5986
intro 32446
gen 32447
mp 103 32443 32448
intro 32449
= 5862 0
spec 95 0 2897
mul0 1
law 32453
mp 32451 32452 32454
intro 32455
gen 32456
mp 98 32450 32457
intro 32458
spec 90 51 2897
mp 53 32460 6057
intro 32461
gen 32462
mp 93 32459 32463
intro 32464
* 69 203
* 5 203
* 17 32467
= 32466 32468
imp 84 32469
all 32470
* 59 0
* 5 5862
= 32472 32473
ind 84
* 69 0
= 32476 1
= 5857 70
= 1 26086
refl 5862
law 32480
subst 32479 5862 0 32454 32481
refl 26086
law 32483
subst 32478 0 5862 32482 32484
= 1 5857
subst 32486 26086 0 26094 32484
subst 5160 26086 32473 32485 32487
mul0 59
law 32489
subst 32477 0 32473 32488 32490
mp 32474 32475 32491
* 567 6
= 32493 1
+ 82 69
* 567 5
+ 32496 567
= 32497 1
+ 83 69
+ 23667 567
= 32500 1
+ 59 5
* 17 32502
+ 69 17
* 122 32504
= 32505 597
* 17 6
= 1 32507
mulS 5 1
law 32509
refl 32467
law 32511
subst 32508 32467 32502 32510 32512
refl 32503
law 32514
subst 32506 32502 32467 32513 32515
= 1 32505
* 122 543
+ 23667 597
= 32518 32519
spec 21327 59 21328
spec 32520 5 32521
subst 32517 32503 32499 32522 32515
subst 32501 32503 32468 32516 32523
= 32497 22799
refl 32495
law 32526
subst 32525 82 83 2897 32527
subst 32498 32499 32468 32524 32528
mulS 69 1
law 32530
subst 32494 32495 32468 32529 32531
intro 32532
gen 32533
mp 32471 32492 32534
gen 32535
gen 32536
mp 87 32465 32537
intro 32538
* 855 5
= 32540 1
* 1 18
* 5 855
= 32543 1
+ 7318 64
+ 7320 7500
= 32546 1
+ 70 64
+ 158 7500
= 32549 27774
spec 66 1 2897
spec 65 5 32551
refl 32548
law 32553
subst 32550 64 59 32552 32554
+ 1 7500
= 32546 32556
spec 65 17 32551
refl 32545
law 32559
subst 32557 7318 70 32558 32560
subst 32547 32548 77 32555 32561
* 5 123
+ 7320 59
= 32563 32564
spec 73 17 6064
spec 32565 5 32566
subst 32544 32545 77 32562 32567
* 855 1
* 1 855
= 32569 32570
spec 66 18 2897
spec 32571 1 32572
subst 32541 32542 77 32568 32573
gen 32574
gen 32575
gen 32576
mp 81 32539 32577
intro 32578
* 17 31709
* 17 203
+ 69 32581
= 32580 32582
imp 72 32583
all 32584
* 5 5980
+ 59 26086
= 32586 32587
ind 72
* 17 5982
= 32590 1
= 69 1
+ 59 0
+ 69 0
= 32594 543
refl 32593
law 32596
subst 32595 0 26086 32487 32597
= 1 32594
add0 59
law 32600
subst 32599 32593 59 32601 32597
subst 32592 32593 32587 32598 32602
= 32590 70
refl 32586
law 32605
subst 32604 5980 1 5986 32606
subst 32591 59 32587 32603 32607
mp 32588 32589 32608
* 122 31723
= 32610 1
* 17 9
s 18
* 122 32613
= 32614 1
+ 68 17
* 122 18
+ 32617 122
= 32618 1
+ 71 17
+ 567 158
+ 32621 122
= 32622 1
+ 70 17
+ 69 32624
+ 158 122
+ 567 32626
= 32627 568
* 122 6
= 1 32629
mulS 17 1
law 32631
refl 32581
law 32633
subst 32630 32581 32624 32632 32634
refl 32625
law 32636
subst 32628 32624 32581 32635 32637
+ 32621 1
+ 567 27774
= 32639 32640
+ 28648 1
+ 658 8
= 32642 32643
all 32644
spec 23 69 2897
spec 32645 70 32646
spec 32641 17 32647
subst 32623 32625 32582 32638 32648
= 32618 5702
refl 32616
law 32651
subst 32650 68 71 2897 32652
subst 32619 32620 32582 32649 32653
mulS 17 8
law 32655
subst 32615 32616 32582 32654 32656
= 32610 597
addS 5 1
law 32659
refl 32580
law 32661
subst 32658 31709 9 32660 32662
subst 32611 32612 32582 32657 32663
intro 32664
gen 32665
mp 32585 32609 32666
gen 32667
gen 32668
mp 75 32579 32669
intro 32670
= 32467 5872
imp 65 32672
all 32673
= 5862 48
ind 65
= 26086 1
subst 30732 48 0 26641 30734
subst 32677 0 48 32678 32454
mp 32675 32676 32679
= 32507 1
= 32504 1
+ 64 5
* 6 17
= 1 32684
spec 62 1 2897
spec 61 5 32686
refl 5872
law 32688
subst 32685 5872 32683 32687 32689
= 32504 42
refl 32502
law 32692
subst 32691 59 64 2897 32693
subst 32682 32683 5872 32690 32694
subst 32681 32502 5872 32695 32510
intro 32696
gen 32697
mp 32674 32680 32698
gen 32699
mp 67 32671 32700
intro 32701
* 6 203
+ 32467 203
= 32703 32704
imp 61 32705
all 32706
+ 5862 0
= 5870 32708
ind 61
= 29612 1
= 1 26087
add0 5862
law 32713
refl 32708
law 32715
subst 32712 32708 5862 32714 32716
subst 5160 5862 32708 32717 32482
subst 32711 0 32708 32718 29616
mp 32709 32710 32719
* 178 6
= 32721 1
+ 23222 178
= 32723 1
+ 60 6
+ 69 5
+ 32726 178
= 32727 1
+ 60 5
s 32729
+ 32726 17
s 32731
= 32732 1
+ 32502 1
s 32734
+ 32504 5
s 32736
= 32737 1
+ 32502 203
+ 32504 6
= 32740 31711
refl 32739
law 32742
subst 32741 32502 32467 32513 32743
= 1 32740
addS 32502 1
law 32746
subst 32745 32739 32735 32747 32743
subst 32738 32739 32704 32744 32748
= 32732 203
+ 32726 1
+ 543 5
= 32751 32752
+ 1437 1
+ 568 5
= 32754 32755
all 32756
spec 29 59 2897
spec 32757 1 32758
spec 32753 5 32759
refl 32730
law 32761
subst 32750 32729 32734 32760 32762
subst 32733 32735 32704 32749 32763
addS 60 5
law 32765
subst 32728 32730 32704 32764 32766
= 32723 31715
subst 32768 58 60 2897 29733
subst 32724 32725 32704 32767 32769
mulS 6 1
law 32771
subst 32722 29731 32704 32770 32772
intro 32773
gen 32774
mp 32707 32720 32775
gen 32776
mp 63 32702 32777
intro 32778
* 51 203
= 32780 203
imp 56 32781
all 32782
= 24816 0
ind 56
mp 32784 32785 24895
* 51 6
= 32787 1
+ 55 51
+ 1165 51
= 32790 1
+ 55 0
s 32792
+ 1165 0
s 32794
= 32795 1
subst 30879 55 1 2897 30881
= 32795 203
add0 55
law 32799
refl 32793
law 32801
subst 32798 32792 55 32800 32802
subst 32796 30872 203 32797 32803
addS 55 0
law 32805
subst 32791 32793 203 32804 32806
mulS 51 1
law 32808
subst 32788 32789 203 32807 32809
intro 32810
gen 32811
mp 32783 32786 32812
mp 57 32779 32813
intro 32814
= 6054 1
+ 5862 1
+ 26086 5
= 32818 1
= 32818 13
refl 32817
law 32821
subst 32820 5862 0 32454 32822
subst 32819 2 1 28603 32823
mulS 1 0
law 32825
subst 32816 32817 1 32824 32826
gen 32827
mp 54 32815 32828
intro 32829
* 0 203
= 32831 0
imp 49 32832
all 32833
= 273 0
ind 49
mp 32835 32836 31494
* 0 6
= 32838 1
+ 48 0
+ 934 0
= 32841 1
add0 48
law 32843
subst 32842 48 0 2897 32844
mulS 0 1
law 32846
subst 32839 32840 0 32845 32847
intro 32848
gen 32849
mp 32834 32837 32850
mp 50 32830 32851
intro 32852
= 123 25
imp 32854 15608
= 138 8
imp 32856 26179
all 32857
spec 40 17 2897
spec 32858 5 32859
spec 32855 1 32860
= 882 1
spec 14 5 5945
subst 32862 13 8 32863 2897
subst 27453 42 8 32864 9996
mp 36 32861 32865
intro 32866
gen 32867
gen 32868
gen 32869
mp 47 32853 32870
intro 32871
+ 17 203
= 32873 31709
imp 32874 37
imp 38 32875
all 32876
= 5982 5980
imp 32878 114
ind 38
subst 32420 5980 1 5986 2897
subst 675 5982 1 32881 27565
intro 32882
mp 32879 32880 32883
= 31755 9
inj 25 8
law 32886
+ 122 6
= 32888 1
subst 32889 31709 9 32660 2897
= 1 32888
addS 17 1
law 32892
refl 32873
law 32894
subst 32891 32873 31755 32893 32895
subst 31758 32873 9 32890 32896
mp 32885 32887 32897
mp 36 2897 32898
intro 32899
intro 32900
gen 32901
mp 32877 32884 32902
gen 32903
gen 32904
mp 41 32872 32905
intro 32906
+ 122 18
= 32908 1
+ 855 5
= 32910 1
+ 20499 1
= 872 21183
spec 20455 17 20456
spec 32913 1 32914
= 32910 13
refl 19
law 32917
subst 32916 18 20499 27238 32918
subst 32911 32912 31 32915 32919
= 1 32910
+ 855 1
= 32922 21182
spec 6566 5 6567
spec 32923 1 32924
subst 32921 19 20 32925 32918
subst 32909 19 31 32920 32926
gen 32927
gen 32928
gen 32929
mp 35 32907 32930
intro 32931
+ 17 13
+ 145 17
= 1 32934
spec 6566 1 6567
spec 20454 5 32936
refl 26
law 32938
subst 32935 26 32933 32937 32939
= 32908 123
refl 20
law 32942
subst 32941 8 13 20738 32943
subst 32909 32933 26 32940 32944
subst 32911 20 26 32945 32925
gen 32946
gen 32947
gen 32948
mp 30 32932 32949
intro 32950
+ 18 203
+ 17 31709
= 32952 32953
imp 21 32954
all 32955
+ 8 0
+ 5 5980
= 32957 32958
ind 21
+ 18 0
= 32961 1
= 18 25
= 1 5982
refl 5980
law 32965
subst 32964 5980 1 5986 32966
subst 32963 1 5980 32967 27567
add0 8
law 32969
subst 32962 8 32958 32968 32970
mp 32959 32960 32971
+ 855 6
= 32973 1
s 19
s 32910
= 32976 1
s 20
s 32908
= 32979 1
+ 17 9
+ 122 32613
= 32982 123
= 1 31723
subst 32984 31709 9 32660 31732
refl 32981
law 32986
subst 32983 9 31709 32985 32987
= 1 32982
addS 17 8
law 32990
subst 32989 32981 32978 32991 32987
subst 32980 32981 32953 32988 32992
= 32976 203
refl 32975
law 32995
subst 32994 19 20 2897 32996
subst 32977 32978 32953 32993 32997
addS 18 1
law 32999
subst 32974 32975 32953 32998 33000
intro 33001
gen 33002
mp 32956 32972 33003
gen 33004
gen 33005
mp 24 32951 33006
intro 33007
= 31709 22985
imp 14 33009
all 33010
= 5980 2
ind 14
= 1 28109
refl 2
law 33015
subst 33014 2 1 28603 33016
subst 32418 1 2 33017 5986
mp 33012 33013 33018
= 32613 1
s 13
= 1 22988
spec 11 1 2897
spec 10 5 33023
subst 33022 22985 33021 33024 23013
= 32613 203
refl 9
law 33027
subst 33026 8 13 2897 33028
subst 33020 33021 22985 33025 33029
subst 31724 9 22985 33030 32660
intro 33031
gen 33032
mp 33011 33019 33033
gen 33034
mp 16 33008 33035
intro 33036
+ 6 203
s 31709
= 33038 33039
imp 10 33040
all 33041
+ 203 0
= 33043 5981
ind 10
+ 6 0
= 33046 1
subst 31664 1 5980 32967 31686
add0 203
law 33049
subst 33047 203 5981 33048 33050
mp 33044 33045 33051
+ 178 6
= 33053 1
s 7
s 22991
= 33056 1
s 9
s 32613
= 33059 203
refl 33058
law 33061
subst 33060 9 31709 32985 33062
= 33056 203
refl 33055
law 33065
subst 33064 7 9 2897 33066
subst 33057 33058 33039 33063 33067
addS 6 1
law 33069
subst 33054 33055 33039 33068 33070
intro 33071
gen 33072
mp 33042 33052 33073
gen 33074
mp 12 33037 33075
intro 33076
+ 0 203
= 33078 203
imp 3 33079
all 33080
= 5419 0
ind 3
mp 33082 33083 5424
+ 0 6
= 33085 1
s 2
s 28109
= 33088 203
refl 33087
law 33090
subst 33089 2 1 2897 33091
addS 0 1
law 33093
subst 33086 33087 203 33092 33094
intro 33095
gen 33096
mp 33081 33084 33097
mp 4 33077 33098"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → ((n1 = (Nat.succ (n3 + n3))) → ((((∀ n7 : Nat, (((n1 * n7) = n2) → False)) → False) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((((((n1 = 0) → (n11 = (n2 * (Nat.succ n9)))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n1) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → (((∀ n12 : Nat, ((((n1 * n12) + n11) = (n2 * (Nat.succ n9))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n11) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → (((((∀ n11 : Nat, (((((((n1 = 0) → (n11 = (n2 * (Nat.succ n9)))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n1) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → (((∀ n12 : Nat, ((((n1 * n12) + n11) = (n2 * (Nat.succ n9))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n11) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n3 + n3))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n3 + n3)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + (n1 * n7)) = (n6 + (n1 * n8))) → False)) → False) → False)) → False))))))))))))) → ((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n2))) → False)) → False) → (((∀ n9 : Nat, ((n1 = ((n9 * (Nat.succ ((Nat.succ n7) * n2))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n2 * n5)) = (0 + (n2 * n6))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + (n2 * n6)) = (n1 + (n2 * n7))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + (n2 * n6)) = (n1 + (n2 * n7))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n2)))) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n1 + (n2 * n6)) = (0 + (n2 * n7))) → False)) → False) → False)) → False) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((Nat.succ 0) + n3) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n4) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n2 * n6)) = (n3 + (n2 * n7))) → False)) → False) → False)) → False) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n2 * n6)) = ((Nat.succ 0) + (n2 * n7))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False))) → (((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → ((n1 = (Nat.succ (n3 + n3))) → (((∃ n7 : Nat, ((n1 * n7) = n2)) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n11 : Nat, ((((n1 = 0) → (n11 = (n2 * (Nat.succ n9)))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n1)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n1)) ∧ (∃ n12 : Nat, (((n1 * n12) + n11) = (n2 * (Nat.succ n9))))))) ∧ (∃ n12 : Nat, (((Nat.succ n3) + n12) = n11)))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∃ n11 : Nat, ((((n1 = 0) → (n11 = (n2 * (Nat.succ n9)))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n1)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n1)) ∧ (∃ n12 : Nat, (((n1 * n12) + n11) = (n2 * (Nat.succ n9))))))) ∧ (∃ n12 : Nat, (((Nat.succ n3) + n12) = n11)))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n3 + n3))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n3 + n3)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n4 + (n1 * n7)) = (n6 + (n1 * n8))))))))))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n2)))) ∧ (∃ n9 : Nat, (n1 = ((n9 * (Nat.succ ((Nat.succ n7) * n2))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8))))))))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n2 * n5)) = (0 + (n2 * n6))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n2))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + (n2 * n6)) = (n1 + (n2 * n7)))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6)))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + (n2 * n6)) = (n1 + (n2 * n7)))))))))))))))) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n2)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n2))))) → (((∃ n6 : Nat, (∃ n7 : Nat, ((n1 + (n2 * n6)) = (0 + (n2 * n7))))) → False) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n4) + n6) = n2))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n2 * n6)) = (n3 + (n2 * n7))))) → False) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n2 * n6)) = ((Nat.succ 0) + (n2 * n7)))))))))))))))))) → (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3)))))) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0))))))) ∧ (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0)))))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))))))))))))) :=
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
