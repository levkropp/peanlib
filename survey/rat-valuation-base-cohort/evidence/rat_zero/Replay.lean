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
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
= 3 3
imp 13 11
s 4
+ 15 1
* 4 10
s 17
= 16 18
imp 19 6
all 20
imp 21 6
v n2
* 1 18
+ 24 4
= 23 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 22 30
imp 31 6
s 23
+ 33 1
v n7
= 34 35
imp 36 6
all 37
imp 38 6
s 10
+ 40 1
* 33 0
s 42
= 41 43
imp 44 6
all 45
imp 46 6
v n4
* 1 43
+ 49 10
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
v n8
* 10 58
s 59
+ 60 1
s 33
* 62 0
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 48 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 39 78
all 79
all 80
s 0
+ 82 1
v n5
s 84
* 85 10
s 86
= 83 87
imp 88 6
all 89
imp 90 6
* 1 87
+ 92 0
= 23 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 81 101
imp 102 6
imp 103 6
imp 32 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
* 1 10
= 113 3
imp 114 6
imp 112 115
imp 116 6
imp 117 6
all 118
imp 119 6
= 16 0
imp 121 6
all 122
imp 123 6
imp 13 6
* 0 1
= 126 10
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 124 132
imp 133 6
imp 120 134
imp 135 6
imp 136 6
imp 14 137
imp 138 6
imp 139 6
imp 12 140
imp 141 6
imp 142 6
all 143
imp 144 6
= 1 3
imp 145 146
all 147
= 4 3
imp 149 11
= 113 4
imp 151 6
imp 112 152
imp 153 6
imp 154 6
all 155
imp 156 6
imp 149 6
imp 158 131
imp 124 159
imp 160 6
imp 157 161
imp 162 6
imp 163 6
imp 150 164
imp 165 6
imp 166 6
imp 12 167
imp 168 6
imp 169 6
all 170
imp 171 6
imp 172 146
all 173
imp 174 6
imp 148 175
imp 176 6
all 177"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
= 118 51
imp 236 89
all 237
imp 238 89
= 5 0
imp 239 240
= 0 0
imp 242 240
s 51
+ 244 1
* 51 5
s 246
= 245 247
imp 248 89
all 249
imp 250 89
* 1 247
+ 252 51
= 17 253
imp 254 89
all 255
imp 256 89
imp 257 89
imp 251 258
imp 259 89
v n7
= 174 261
imp 262 89
all 263
imp 264 89
* 173 117
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 132 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
v n8
* 5 281
s 282
+ 283 1
s 173
* 285 117
s 286
= 284 287
imp 288 89
all 289
imp 290 89
* 1 287
+ 292 282
= 132 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 291 298
imp 299 89
imp 280 300
imp 265 301
all 302
all 303
s 117
+ 305 1
v n5
s 307
* 308 5
s 309
= 306 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 117
= 17 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
imp 323 89
imp 304 324
imp 325 89
imp 326 89
imp 260 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 332 89
all 333
imp 334 89
= 64 0
imp 336 89
imp 335 337
imp 338 89
imp 339 89
all 340
imp 341 89
= 245 117
imp 343 89
all 344
imp 345 89
imp 242 89
* 117 1
= 348 5
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 346 354
imp 355 89
imp 342 356
imp 357 89
imp 358 89
imp 243 359
imp 360 89
imp 361 89
imp 241 362
imp 363 89
imp 364 240
all 365
all 366
all 367
imp 364 89
all 369
imp 370 89
imp 371 196
all 372
all 373
= 174 0
imp 375 89
all 376
imp 377 89
* 5 307
s 379
+ 380 1
= 381 287
imp 382 89
all 383
imp 384 89
+ 292 379
= 132 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 280 393
imp 378 394
all 395
all 396
imp 260 89
imp 397 398
imp 399 89
imp 400 89
imp 260 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
+ 51 1
= 411 6
imp 412 89
all 413
imp 414 89
all 415
= 411 17
imp 417 89
all 418
imp 419 89
= 411 5
imp 421 89
all 422
imp 423 89
= 411 69
imp 425 89
all 426
imp 427 89
imp 424 428
imp 420 429
all 430
all 431
= 348 17
imp 433 89
all 434
imp 435 89
= 348 69
imp 437 89
all 438
imp 439 89
imp 436 440
all 441
all 442
all 443
imp 178 113
all 445
all 446
= 25 69
imp 448 89
all 449
imp 450 89
imp 424 451
all 452
all 453
= 8 117
imp 455 89
all 456
imp 457 89
= 59 17
imp 459 89
all 460
imp 461 89
imp 458 462
imp 424 463
all 464
imp 126 89
imp 465 466
imp 467 89
imp 468 89
imp 424 469
imp 470 89
imp 471 89
all 472
imp 473 89
all 474
all 475
= 7 305
imp 477 89
all 478
imp 479 89
* 305 1
+ 481 5
= 482 17
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
* 267 1
+ 495 5
= 496 132
imp 497 89
all 498
imp 499 89
imp 500 89
imp 271 501
imp 502 89
imp 503 280
all 504
all 505
all 506
all 507
imp 280 89
all 509
imp 510 89
all 511
all 512
all 513
imp 424 202
all 515
* 5 5
* 5 517
s 518
= 58 519
imp 520 89
all 521
imp 522 89
imp 424 523
all 524
* 117 17
* 526 59
* 153 70
= 527 528
all 529
all 530
all 531
all 532
= 411 132
imp 534 89
all 535
imp 536 89
= 8 132
imp 538 89
all 539
imp 540 89
= 59 307
imp 542 89
all 543
imp 544 89
imp 541 545
imp 424 546
all 547
= 25 117
imp 549 89
all 550
imp 551 89
= 7 17
imp 553 89
all 554
imp 555 89
* 173 307
s 557
* 558 5
* 305 307
s 560
* 561 1
s 562
= 559 563
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 556 570
imp 552 571
imp 548 572
imp 537 573
all 574
all 575
all 576
all 577
s 70
* 5 579
+ 580 1
* 17 581
s 582
s 69
* 584 579
= 583 585
all 586
all 587
all 588
= 59 117
imp 590 89
all 591
imp 592 89
imp 209 593
imp 424 594
all 595
= 7 117
imp 597 89
all 598
imp 599 89
* 6 132
s 601
* 602 1
* 305 132
s 604
* 605 17
s 606
= 603 607
imp 608 89
all 609
imp 610 89
imp 600 611
all 612
imp 613 89
all 614
imp 615 89
imp 596 616
imp 420 617
all 618
all 619
s 481
+ 526 5
* 621 622
+ 17 623
* 1 622
+ 625 17
* 626 305
+ 627 5
= 624 628
all 629
all 630
all 631
all 632
= 174 605
imp 634 89
all 635
imp 636 89
* 1 605
+ 638 17
= 307 639
imp 640 89
all 641
imp 642 89
imp 643 89
imp 637 644
imp 645 89
* 605 1
= 647 5
imp 648 89
all 649
imp 650 89
+ 307 5
= 652 639
imp 653 89
all 654
imp 655 89
imp 656 89
imp 637 657
imp 658 89
imp 651 659
imp 646 660
all 661
all 662
all 663
all 664
all 665
= 411 117
imp 667 89
all 668
imp 669 89
= 59 132
imp 671 89
all 672
imp 673 89
imp 458 674
imp 424 675
all 676
= 5 639
imp 678 89
all 679
imp 680 89
imp 681 89
imp 637 682
imp 683 89
= 174 307
imp 685 89
all 686
imp 687 89
v n6
* 173 689
s 690
= 7 691
imp 692 89
all 693
imp 694 89
* 1 691
+ 696 5
= 261 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 695 702
imp 703 89
= 117 697
imp 705 89
all 706
imp 707 89
imp 708 89
imp 695 709
imp 710 89
imp 704 711
imp 688 712
all 713
all 714
imp 715 89
imp 684 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 458 721
imp 677 722
imp 670 723
all 724
all 725
all 726
all 727
imp 280 541
all 729
all 730
all 731
all 732
imp 205 556
all 734
all 735
s 132
+ 737 1
= 738 308
imp 739 89
all 740
imp 741 89
* 737 5
+ 743 117
= 744 307
* 737 1
+ 746 17
= 747 307
imp 748 209
imp 745 749
imp 742 750
all 751
all 752
all 753
all 754
all 755
all 756
= 174 305
imp 758 89
all 759
imp 760 89
+ 481 17
= 762 132
imp 763 89
all 764
imp 765 89
imp 766 89
imp 761 767
imp 768 89
= 482 132
imp 770 89
all 771
imp 772 89
imp 773 89
imp 480 774
imp 775 89
imp 776 109
imp 769 777
all 778
all 779
all 780
all 781
imp 280 503
all 783
all 784
all 785
all 786
= 7 605
imp 788 89
all 789
imp 790 89
+ 638 5
= 307 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 791 797
imp 798 89
imp 799 109
imp 646 800
all 801
all 802
all 803
all 804
all 805
= 133 5
imp 807 89
all 808
imp 809 89
* 173 132
s 811
= 7 812
imp 813 89
all 814
imp 815 89
* 1 812
+ 817 5
= 117 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 816 823
imp 824 89
imp 704 825
imp 688 826
all 827
all 828
imp 829 89
all 830
imp 831 89
imp 810 832
imp 465 833
imp 424 834
all 835
all 836
all 837
all 838
s 743
= 306 840
imp 841 89
all 842
imp 843 89
* 1 840
+ 845 117
= 17 846
imp 847 89
all 848
imp 849 89
imp 850 89
imp 844 851
imp 852 89
= 174 689
imp 854 89
all 855
imp 856 89
* 173 261
s 858
= 7 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 5
= 281 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 280
imp 857 873
all 874
all 875
imp 876 89
imp 853 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
all 885
all 886
all 887
all 888
* 173 281
s 890
= 7 891
imp 892 89
all 893
imp 894 89
v n9
* 1 891
+ 897 5
= 896 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 895 903
imp 904 89
imp 905 704
imp 688 906
all 907
all 908
= 174 117
imp 910 89
all 911
imp 912 89
= 307 818
imp 914 89
all 915
imp 916 89
imp 917 89
imp 816 918
imp 919 89
imp 920 704
imp 913 921
imp 909 922
all 923
all 924
all 925
all 926
all 927
all 928
all 929
* 5 261
s 931
+ 932 1
= 933 287
imp 934 89
all 935
imp 936 89
+ 292 931
= 132 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
imp 280 945
imp 857 946
all 947
all 948
imp 853 89
imp 949 950
imp 951 89
imp 952 89
imp 260 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
s 689
= 174 962
imp 963 89
all 964
imp 965 89
imp 966 946
all 967
all 968
* 117 307
s 970
+ 971 1
s 737
* 973 5
s 974
= 972 975
imp 976 89
all 977
imp 978 89
* 1 975
+ 980 970
= 17 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
imp 988 89
imp 969 989
imp 990 89
imp 991 89
imp 260 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 961 1000
all 1001
all 1002
all 1003
imp 961 89
all 1005
imp 1006 89
all 1007
all 1008
= 70 5
imp 1010 89
all 1011
imp 1012 89
imp 1013 352
imp 436 1014
all 1015
all 1016
all 1017
* 5 689
s 1019
+ 1020 1
= 1021 287
imp 1022 89
all 1023
imp 1024 89
+ 292 1019
= 132 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 280 1033
imp 378 1034
all 1035
all 1036
= 306 247
imp 1038 89
all 1039
imp 1040 89
+ 252 117
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1041 1047
imp 1048 89
imp 1049 89
imp 1037 1050
imp 1051 89
imp 1052 89
imp 260 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
= 1 51
imp 1061 1062
all 1063
all 1064
= 306 975
imp 1066 89
all 1067
imp 1068 89
+ 980 117
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 969 1078
imp 1079 89
imp 1080 89
imp 260 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
* 1 117
= 5 1090
imp 1091 89
imp 335 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1089 1097
all 1098
all 1099
all 1100
= 738 310
imp 1102 89
all 1103
imp 1104 89
+ 315 132
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 1113 89
imp 304 1114
imp 1115 89
imp 1116 89
imp 260 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 335 109
imp 1125 1126
all 1127
all 1128
all 1129
all 1130
* 5 896
s 1132
+ 1133 1
= 1134 287
imp 1135 89
all 1136
imp 1137 89
+ 292 1132
= 132 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 280 1146
imp 857 1147
all 1148
all 1149
imp 1150 950
imp 1151 89
imp 1152 89
imp 260 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
+ 281 689
= 174 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 1147
all 1167
all 1168
* 307 117
s 1170
+ 1171 1
+ 689 132
s 1173
* 1174 5
s 1175
= 1172 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 1170
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1169 1190
imp 1191 89
imp 1192 89
imp 260 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1161 1201
all 1202
all 1203
imp 961 1204
all 1205
all 1206
all 1207
= 174 281
imp 1209 89
all 1210
imp 1211 89
imp 1212 1147
all 1213
all 1214
* 962 5
s 1216
= 738 1217
imp 1218 89
all 1219
imp 1220 89
* 1 1217
+ 1222 132
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1221 1228
imp 1229 89
imp 1230 89
imp 1215 1231
imp 1232 89
imp 1233 89
imp 260 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 265 1147
all 1243
all 1244
imp 1245 324
imp 1246 89
imp 1247 89
imp 260 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 1013
imp 1242 1257
imp 137 1258
all 1259
all 1260
all 1261
all 1262
all 1263
= 17 0
imp 1265 89
* 526 1
= 1267 153
imp 1268 89
all 1269
imp 1270 89
imp 1271 1013
imp 1266 1272
all 1273
all 1274
all 1275
= 245 307
imp 1277 89
all 1278
imp 1279 89
v n10
* 5 1281
s 1282
+ 1283 1
= 1284 287
imp 1285 89
all 1286
imp 1287 89
+ 292 1282
= 132 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1288 1294
imp 1295 89
imp 280 1296
imp 265 1297
all 1298
all 1299
imp 1300 324
imp 1301 89
imp 1302 89
imp 260 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
= 64 117
imp 1311 1312
all 1313
* 307 1
= 1315 5
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
= 174 896
imp 1321 89
all 1322
imp 1323 89
imp 1324 1297
all 1325
all 1326
s 261
* 1328 5
s 1329
= 306 1330
imp 1331 89
all 1332
imp 1333 89
* 1 1330
+ 1335 117
= 17 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
imp 1343 89
imp 1327 1344
imp 1345 89
imp 1346 89
imp 260 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 674
all 1356
= 133 17
imp 1358 89
all 1359
imp 1360 89
imp 1357 1361
imp 1361 1357
imp 1363 89
imp 1362 1364
imp 1365 89
imp 1320 1366
imp 1314 1367
imp 1266 1368
imp 1280 1369
all 1370
all 1371
all 1372
all 1373
all 1374
+ 307 1
= 1376 51
imp 1377 89
all 1378
imp 1379 89
imp 1380 1265
= 117 0
imp 1382 1265
imp 1212 1297
all 1384
all 1385
= 306 1217
imp 1387 89
all 1388
imp 1389 89
+ 1222 117
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1398 89
imp 1386 1399
imp 1400 89
imp 1401 89
imp 260 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
* 1 17
= 1411 132
imp 1412 89
imp 1410 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1382 89
= 1315 17
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1419 1424
imp 1280 1425
imp 1426 89
imp 1418 1427
imp 1428 89
imp 1429 89
imp 1383 1430
imp 1431 89
imp 1432 89
imp 1381 1433
imp 1434 89
imp 1256 1312
imp 1435 1436
all 1437
all 1438
all 1439
all 1440
all 1441
= 133 51
imp 1443 89
all 1444
imp 1445 89
imp 1446 240
imp 1265 240
imp 1312 89
imp 1256 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
= 245 132
imp 1455 89
all 1456
imp 1457 89
* 132 1
= 1459 5
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1266 1464
imp 1458 1465
imp 1466 89
imp 1454 1467
imp 1468 89
imp 1469 89
imp 1448 1470
imp 1471 89
imp 1472 89
imp 1447 1473
imp 1474 89
all 1436
imp 1475 1476
all 1477
all 1478
all 1479
all 1480
imp 1475 1466
all 1482
all 1483
all 1484
all 1485
imp 1256 674
all 1487
imp 1475 1488
all 1489
all 1490
all 1491
all 1492
imp 1475 1447
all 1494
all 1495
all 1496
all 1497
+ 689 1
= 1499 51
imp 1500 89
all 1501
imp 1502 89
imp 1503 1382
= 132 0
imp 1505 1382
v n11
* 5 1507
s 1508
+ 1509 1
= 1510 287
imp 1511 89
all 1512
imp 1513 89
+ 292 1508
= 132 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 280 1522
imp 1324 1523
all 1524
all 1525
imp 1526 1344
imp 1527 89
imp 1528 89
imp 260 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
= 1090 307
imp 1538 89
imp 1537 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
= 245 689
imp 1545 89
all 1546
imp 1547 89
imp 1505 89
* 689 1
= 1550 117
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1548 1556
imp 1557 89
imp 1544 1558
imp 1559 89
imp 1560 89
imp 1506 1561
imp 1562 89
imp 1563 89
imp 1504 1564
imp 1565 89
imp 1503 240
imp 1505 240
imp 265 1523
all 1569
all 1570
imp 1571 324
imp 1572 89
imp 1573 89
imp 260 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
= 64 307
imp 1583 89
imp 1582 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
= 1550 5
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1549 1594
imp 1548 1595
imp 1596 89
imp 1589 1597
imp 1598 89
imp 1599 89
imp 1568 1600
imp 1601 89
imp 1602 89
imp 1567 1603
imp 1604 89
= 117 5
imp 1605 1606
imp 1566 1607
all 1608
all 1609
all 1610
all 1611
all 1612
all 1613
imp 1013 89
imp 1475 89
all 1616
imp 1617 89
imp 1618 196
all 1619
imp 1615 1620
all 1621
all 1622
imp 197 113
imp 1013 1624
all 1625
all 1626
= 48 5
imp 1628 89
all 1629
imp 1630 89
imp 1631 196
all 1632
imp 462 109
imp 1013 1634
all 1635
all 1636
= 59 51
imp 1638 89
all 1639
imp 1640 89
imp 1641 1062
all 1642
= 25 51
imp 1644 89
all 1645
imp 1646 89
imp 1647 1620
all 1648
all 1649
= 51 0
imp 1651 240
= 64 51
imp 1653 89
imp 335 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1651 89
imp 1660 353
imp 346 1661
imp 1662 89
imp 1659 1663
imp 1664 89
imp 1665 89
imp 1652 1666
imp 1667 89
imp 1668 89
imp 241 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 196
all 1675
all 1676
hyp
spec 373 1 1678
mp 373 1678 1679
spec 1676 1 1678
mp 1676 1680 1681
intro 1682
gen 1683
intro 1684
= 8 51
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1641 89
spec 1622 1 1678
spec 1621 51 1692
spec 115 1 1678
spec 114 51 1694
spec 1642 1 1678
mp 1641 1696 1678
mp 1062 1695 1697
mp 1689 1678 1698
intro 1699
mp 1691 1693 1700
mp 1676 1678 1701
intro 1702
spec 1649 1 1678
spec 1648 51 1704
mp 1689 1705 1678
mp 1676 1678 1706
intro 1707
mp 1690 1703 1708
intro 1709
dne 1710
gen 1711
mp 1677 1685 1712
intro 1713
= 64 132
imp 1715 89
imp 1410 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1419 1320
imp 1280 1722
imp 1723 89
imp 1721 1724
imp 1725 89
imp 1726 89
imp 1383 1727
imp 1728 89
imp 1729 89
imp 1381 1730
imp 1731 89
imp 1732 1381
imp 1605 1567
all 1734
+ 261 1
= 1736 51
imp 1737 89
all 1738
imp 1739 89
imp 1740 240
v n12
* 5 1742
s 1743
+ 1744 1
= 1745 287
imp 1746 89
all 1747
imp 1748 89
+ 292 1743
= 132 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
imp 280 1757
imp 265 1758
all 1759
all 1760
imp 1761 324
imp 1762 89
imp 1763 89
imp 260 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 1449
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 245 261
imp 1778 89
all 1779
imp 1780 89
* 261 1
= 1782 5
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1266 1787
imp 1781 1788
imp 1789 89
imp 1777 1790
imp 1791 89
imp 1792 89
imp 1448 1793
imp 1794 89
imp 1795 89
imp 1741 1796
imp 1797 89
imp 1798 1741
all 1799
all 1800
spec 1497 117 1678
spec 1801 17 1802
spec 1735 5 1803
spec 1733 1 1804
mp 1475 1805 1678
mp 1446 1806 1678
mp 240 1678 1807
intro 1808
gen 1809
mp 1617 1678 1810
intro 1811
dne 1812
intro 1813
gen 1814
intro 1815
gen 1816
gen 1817
mp 1650 1714 1818
intro 1819
spec 1636 1 1678
spec 1635 51 1821
mp 1641 1822 1678
spec 92 1 1678
mp 92 1823 1824
intro 1825
gen 1826
mp 1643 1820 1827
intro 1828
imp 240 89
= 17 1
imp 458 1831
imp 126 1832
spec 219 5 1678
spec 1833 1 1834
imp 197 126
imp 352 1836
spec 1626 5 1678
spec 1837 1 1838
mp 1013 1839 1678
mp 197 1840 1678
mp 113 1835 1841
spec 1626 1 1678
spec 1625 5 1843
mp 462 1844 1678
mp 1830 1845 1678
mp 209 1842 1846
mp 109 1678 1847
intro 1848
= 1 5
= 1 17
refl 5
law 1852
subst 1851 5 0 1678 1853
subst 109 0 5 1854 1678
intro 1855
= 48 17
imp 1857 89
all 1858
imp 1859 89
spec 1632 5 1678
subst 593 1 0 1678 1678
mp 1860 1861 1862
mp 240 1856 1863
refl 1
law 1865
subst 1850 1 5 1864 1866
mp 109 1678 1867
intro 1868
mp 197 1849 1869
intro 1870
dne 1871
mp 109 1678 1872
intro 1873
subst 1850 1 0 1678 1866
subst 1831 0 1 1875 1678
intro 1876
spec 1632 1 1678
subst 462 5 0 1678 1678
mp 1631 1878 1879
mp 196 1877 1880
mp 109 1678 1881
intro 1882
mp 1830 1874 1883
intro 1884
dne 1885
intro 1886
intro 1887
gen 1888
gen 1889
mp 1637 1829 1890
intro 1891
spec 49 1 1678
* 0 5
= 1 1894
refl 48
law 1896
subst 1895 48 5 1678 1897
subst 1831 48 0 1893 1898
mp 240 1678 1899
intro 1900
gen 1901
mp 1630 1678 1902
intro 1903
dne 1904
intro 1905
gen 1906
mp 1633 1892 1907
intro 1908
+ 153 1
= 1910 17
imp 1911 89
all 1912
imp 1913 89
= 118 153
imp 1915 89
all 1916
imp 1917 89
= 133 151
imp 1919 89
all 1920
imp 1921 89
= 152 5
imp 1923 89
all 1924
imp 1925 89
imp 1926 810
imp 1922 1927
= 1376 17
imp 1929 89
all 1930
imp 1931 89
= 1376 5
imp 1933 89
all 1934
imp 1935 89
imp 113 1936
imp 1932 1937
all 1938
spec 130 17 1678
spec 1939 70 1940
spec 1928 5 1941
* 132 5
= 133 1943
imp 1944 89
all 1945
imp 1946 89
imp 424 1947
spec 453 17 1678
spec 1948 1 1949
= 0 1
imp 1951 89
imp 1952 424
imp 102 1953
spec 215 0 1678
spec 1954 1 1955
spec 102 1 1678
mp 102 1956 1957
refl 0
law 1959
subst 196 0 1 1678 1960
mp 196 1678 1961
intro 1962
mp 1952 1958 1963
mp 424 1950 1964
mp 1918 1942 1965
= 153 1
imp 1967 1926
spec 115 70 1678
spec 1968 5 1969
mp 1010 1970 1678
mp 1914 1966 1971
intro 1972
* 17 0
mul0 17
law 1975
= 153 348
refl 70
law 1978
subst 1977 1 0 1678 1979
subst 1967 1974 0 1976 1980
= 1 153
subst 1982 70 5 1678 1979
subst 1831 70 0 1981 1983
mp 240 1678 1984
intro 1985
mp 197 1973 1986
mp 122 1678 1987
intro 1988
gen 1989
mp 1012 1678 1990
intro 1991
dne 1992
intro 1993
intro 1994
gen 1995
gen 1996
mp 1627 1909 1997
intro 1998
imp 1446 242
imp 1265 242
imp 378 1147
all 2002
all 2003
imp 2004 1050
imp 2005 89
imp 2006 89
imp 260 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
= 1090 117
imp 2016 89
imp 2015 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
= 1459 117
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 1266 2027
imp 1458 2028
imp 2029 89
imp 2022 2030
imp 2031 89
imp 2032 89
imp 2001 2033
imp 2034 89
imp 2035 89
imp 2000 2036
imp 2037 89
imp 1380 242
imp 1382 242
imp 378 1297
all 2041
all 2042
imp 2043 1050
imp 2044 89
imp 2045 89
imp 260 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 1716
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 1724
imp 2060 89
imp 2061 89
imp 2040 2062
imp 2063 89
imp 2064 89
imp 2039 2065
imp 2066 89
imp 2067 1265
imp 1435 2068
imp 1740 1505
= 307 0
imp 2071 1505
= 174 1281
imp 2073 89
all 2074
imp 2075 89
imp 2076 1758
all 2077
all 2078
s 281
* 2080 5
s 2081
= 306 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 117
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
imp 2095 89
imp 2079 2096
imp 2097 89
imp 2098 89
imp 260 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
= 1090 689
imp 2108 89
imp 2107 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2071 89
= 1782 117
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2115 2120
imp 1781 2121
imp 2122 89
imp 2114 2123
imp 2124 89
imp 2125 89
imp 2072 2126
imp 2127 89
imp 2128 89
imp 2070 2129
imp 2130 89
imp 2071 240
= 64 689
imp 2133 89
imp 1772 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2115 1787
imp 1781 2140
imp 2141 89
imp 2139 2142
imp 2143 89
imp 2144 89
imp 2132 2145
imp 2146 89
imp 2147 89
imp 1741 2148
imp 2149 89
= 132 5
imp 2150 2151
imp 2131 2152
all 2153
all 2154
+ 281 1
= 2156 51
imp 2157 89
all 2158
imp 2159 89
imp 2160 1382
= 689 0
imp 2162 1382
v n13
* 5 2164
s 2165
+ 2166 1
= 2167 287
imp 2168 89
all 2169
imp 2170 89
+ 292 2165
= 132 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 280 2179
imp 1324 2180
all 2181
all 2182
imp 2183 1344
imp 2184 89
imp 2185 89
imp 260 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
= 1090 261
imp 2195 89
imp 2194 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
= 245 281
imp 2202 89
all 2203
imp 2204 89
imp 2162 89
* 281 1
= 2207 117
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2205 2213
imp 2214 89
imp 2201 2215
imp 2216 89
imp 2217 89
imp 2163 2218
imp 2219 89
imp 2220 89
imp 2161 2221
imp 2222 89
imp 2160 240
imp 2162 240
imp 265 2180
all 2226
all 2227
imp 2228 324
imp 2229 89
imp 2230 89
imp 260 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
= 64 261
imp 2240 89
imp 2239 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
= 2207 5
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2206 2251
imp 2205 2252
imp 2253 89
imp 2246 2254
imp 2255 89
imp 2256 89
imp 2225 2257
imp 2258 89
imp 2259 89
imp 2224 2260
imp 2261 89
imp 2262 1606
imp 2223 2263
all 2264
all 2265
all 2266
+ 896 1
= 2268 51
imp 2269 89
all 2270
imp 2271 89
imp 2272 1382
v n14
* 5 2274
s 2275
+ 2276 1
= 2277 287
imp 2278 89
all 2279
imp 2280 89
+ 292 2275
= 132 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 280 2289
imp 1324 2290
all 2291
all 2292
imp 2293 1344
imp 2294 89
imp 2295 89
imp 260 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 1539
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
= 245 896
imp 2310 89
all 2311
imp 2312 89
* 896 1
= 2314 117
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 1549 2319
imp 2313 2320
imp 2321 89
imp 2309 2322
imp 2323 89
imp 2324 89
imp 1506 2325
imp 2326 89
imp 2327 89
imp 2273 2328
imp 2329 89
imp 2272 240
imp 265 2290
all 2332
all 2333
imp 2334 324
imp 2335 89
imp 2336 89
imp 260 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 1584
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
= 2314 5
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 1549 2355
imp 2313 2356
imp 2357 89
imp 2350 2358
imp 2359 89
imp 2360 89
imp 1568 2361
imp 2362 89
imp 2363 89
imp 2331 2364
imp 2365 89
imp 2366 1606
imp 2330 2367
all 2368
all 2369
all 2370
all 2371
spec 1613 117 1678
spec 2372 17 2373
spec 2267 5 2374
spec 2155 1 2375
spec 1609 0 2376
spec 2069 17 2377
mp 1475 2378 1678
intro 1960
mp 2000 1678 2380
mp 2001 1678 2380
imp 378 301
all 2383
all 2384
imp 2385 398
imp 2386 89
imp 2387 89
imp 260 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
* 51 17
= 2397 17
imp 2398 89
imp 2396 2399
imp 2400 89
spec 2020 51 1678
spec 409 117 1678
mp 2396 1678 2403
spec 56 17 1678
mp 2398 2404 2405
intro 2406
mp 2401 2402 2407
intro 2408
mp 2022 1678 2409
intro 1678
intro 2411
mp 2029 2410 2412
intro 2413
mp 2032 2382 2414
intro 2415
mp 2035 2381 2416
intro 2417
mp 2038 2379 2418
mp 240 1678 2419
intro 2420
gen 2421
mp 1617 1678 2422
intro 2423
dne 2424
intro 2425
gen 2426
intro 2427
gen 2428
gen 2429
mp 1623 1999 2430
intro 2431
imp 1503 89
= 25 132
imp 2434 89
all 2435
imp 2436 89
= 8 307
imp 2438 89
all 2439
imp 2440 89
= 132 1
imp 2441 2442
imp 1936 2443
spec 219 117 1678
spec 2444 5 2445
= 59 689
imp 2447 89
all 2448
imp 2449 89
imp 1537 2450
all 2451
imp 2452 1361
imp 1361 2452
imp 2454 89
imp 2453 2455
imp 1582 1583
all 2457
imp 1212 1758
all 2459
all 2460
imp 2461 1399
imp 2462 89
imp 2463 89
imp 260 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 2133
all 2473
= 59 261
imp 2475 89
all 2476
imp 2477 89
imp 2107 2478
all 2479
= 1376 117
imp 2481 89
all 2482
imp 2483 89
imp 2480 2484
imp 2484 2480
imp 2486 89
imp 2485 2487
imp 2488 89
imp 1787 2489
imp 2474 2490
imp 2115 2491
imp 1781 2492
imp 2239 2240
all 2494
= 174 1507
imp 2496 89
all 2497
imp 2498 89
imp 2499 2180
all 2500
all 2501
s 896
* 2503 5
s 2504
= 306 2505
imp 2506 89
all 2507
imp 2508 89
* 1 2505
+ 2510 117
= 17 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2509 2516
imp 2517 89
imp 2518 89
imp 2502 2519
imp 2520 89
imp 2521 89
imp 260 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
= 59 281
imp 2531 89
all 2532
imp 2533 89
imp 2530 2534
all 2535
= 1499 17
imp 2537 89
all 2538
imp 2539 89
imp 2536 2540
imp 2540 2536
imp 2542 89
imp 2541 2543
imp 2544 89
imp 2251 2545
imp 2495 2546
imp 2206 2547
imp 2205 2548
all 2549
imp 2345 1312
all 2551
= 174 1742
imp 2553 89
all 2554
imp 2555 89
imp 2556 2290
all 2557
all 2558
s 1281
* 2560 5
s 2561
= 306 2562
imp 2563 89
all 2564
imp 2565 89
* 1 2562
+ 2567 117
= 17 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2566 2573
imp 2574 89
imp 2575 89
imp 2559 2576
imp 2577 89
imp 2578 89
imp 260 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 674
all 2588
= 1736 17
imp 2590 89
all 2591
imp 2592 89
imp 2589 2593
imp 2593 2589
imp 2595 89
imp 2594 2596
imp 2597 89
imp 2355 2598
imp 2552 2599
imp 1266 2600
imp 2313 2601
all 2602
all 2603
= 245 1281
imp 2605 89
all 2606
imp 2607 89
v n15
* 5 2609
s 2610
+ 2611 1
= 2612 287
imp 2613 89
all 2614
imp 2615 89
+ 292 2610
= 132 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2616 2622
imp 2623 89
imp 280 2624
imp 265 2625
all 2626
all 2627
imp 2628 324
imp 2629 89
imp 2630 89
imp 260 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 1312
all 2640
* 1281 1
= 2642 5
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 1324 2625
all 2648
all 2649
imp 2650 1344
imp 2651 89
imp 2652 89
imp 260 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 674
all 2662
imp 2663 1361
imp 1361 2663
imp 2665 89
imp 2664 2666
imp 2667 89
imp 2647 2668
imp 2641 2669
imp 1266 2670
imp 2608 2671
all 2672
all 2673
all 2674
spec 1374 307 1678
spec 2675 117 2676
spec 2604 132 2677
spec 2550 5 2678
spec 2493 1 2679
= 1736 5
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
= 7 261
imp 2686 89
all 2687
imp 2688 89
imp 2685 2689
spec 735 307 1678
spec 2690 51 2691
mp 2433 2692 1678
mp 1548 2680 2693
mp 1549 2694 1678
imp 1740 1265
imp 2071 1265
imp 2472 2134
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 2142
imp 2703 89
imp 2704 89
imp 2697 2705
imp 2706 89
imp 2707 89
imp 2696 2708
imp 2709 89
imp 2710 2474
imp 2262 2495
all 2712
imp 2345 1449
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 1266 2355
imp 2313 2719
imp 2720 89
imp 2718 2721
imp 2722 89
imp 2723 89
imp 1448 2724
imp 2725 89
imp 2726 89
imp 2331 2727
imp 2728 89
imp 2729 2552
all 2730
all 2731
spec 1480 307 1678
spec 2732 132 2733
spec 2713 5 2734
spec 2711 1 2735
mp 1605 2736 1678
mp 2458 2695 2737
imp 2710 2141
imp 2262 2253
all 2740
imp 2729 2720
all 2742
all 2743
spec 1485 307 1678
spec 2744 132 2745
spec 2741 5 2746
spec 2739 1 2747
mp 1605 2748 1678
mp 1548 2749 2693
mp 1549 2750 1678
mp 1594 2738 2751
mp 2453 1678 1678
intro 2753
intro 2754
mp 2456 2752 2755
intro 2756
dne 2757
imp 2107 2134
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 2142
imp 2764 89
imp 2765 89
imp 2072 2766
imp 2767 89
imp 2768 89
imp 2070 2769
imp 2770 89
imp 2771 2480
imp 2239 2534
all 2773
imp 2262 2774
all 2775
imp 2345 674
all 2777
imp 2729 2778
all 2779
all 2780
spec 1492 307 1678
spec 2781 132 2782
spec 2776 117 2783
spec 2772 17 2784
mp 1566 2785 1678
mp 2452 2758 2786
mp 1361 2446 2787
imp 1582 2450
all 2789
imp 2790 2437
imp 2437 2790
imp 2792 89
imp 2791 2793
imp 1537 1538
all 2795
imp 2107 2133
all 2797
imp 2472 2478
all 2799
= 118 307
imp 2801 89
all 2802
imp 2803 89
imp 2800 2804
imp 2804 2800
imp 2806 89
imp 2805 2807
imp 2808 89
imp 1787 2809
imp 2798 2810
imp 2115 2811
imp 1781 2812
imp 2194 2534
all 2814
imp 2815 1361
imp 1361 2815
imp 2817 89
imp 2816 2818
imp 2819 89
imp 2251 2820
imp 2495 2821
imp 2206 2822
imp 2205 2823
all 2824
imp 2076 2290
all 2826
all 2827
imp 2828 2096
imp 2829 89
imp 2830 89
imp 260 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 674
all 2840
imp 2841 1932
imp 1932 2841
imp 2843 89
imp 2842 2844
imp 2845 89
imp 2355 2846
imp 2552 2847
imp 1266 2848
imp 2313 2849
all 2850
all 2851
spec 2675 5 2676
spec 2852 132 2853
spec 2825 117 2854
spec 2813 17 2855
mp 1548 2856 2693
mp 1549 2857 1678
imp 2771 2798
spec 2713 117 2734
spec 2859 17 2860
mp 1566 2861 1678
mp 2796 2858 2862
imp 2771 2141
spec 2741 117 2746
spec 2864 17 2865
mp 1566 2866 1678
mp 1548 2867 2693
mp 1549 2868 1678
mp 1555 2863 2869
mp 2791 1678 1678
intro 2871
intro 2872
mp 2794 2870 2873
intro 2874
dne 2875
imp 2710 2800
spec 2776 5 2783
spec 2877 1 2878
mp 1605 2879 1678
mp 2790 2876 2880
mp 2437 2788 2881
mp 1606 1678 2882
intro 2883
imp 1582 337
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 347 1594
imp 1548 2890
imp 2891 89
imp 2889 2892
imp 2893 89
imp 2894 89
imp 243 2895
imp 2896 89
imp 2897 89
imp 1567 2898
imp 2899 89
imp 242 1265
imp 2472 337
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 347 1787
imp 1781 2907
imp 2908 89
imp 2906 2909
imp 2910 89
imp 2911 89
imp 2901 2912
imp 2913 89
imp 2914 89
imp 2696 2915
imp 2916 89
imp 2917 1265
imp 2239 337
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 347 2251
imp 2205 2924
imp 2925 89
imp 2923 2926
imp 2927 89
imp 2928 89
imp 243 2929
imp 2930 89
imp 2931 89
imp 2224 2932
imp 2933 89
imp 2934 240
all 2935
spec 367 307 1678
spec 2936 5 2937
spec 2918 1 2938
imp 196 1265
= 1411 5
imp 2941 89
imp 2472 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
= 1782 17
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 197 2952
imp 1781 2953
imp 2954 89
imp 2947 2955
imp 2956 89
imp 2957 89
imp 2940 2958
imp 2959 89
imp 2960 89
imp 2696 2961
imp 2962 89
subst 2963 132 0 1678 1678
mp 2900 2939 2964
subst 1851 5 0 2965 1853
imp 242 1382
= 1090 0
imp 2968 89
imp 1537 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 347 1555
imp 1548 2975
imp 2976 89
imp 2974 2977
imp 2978 89
imp 2979 89
imp 2967 2980
imp 2981 89
imp 2982 89
imp 1504 2983
imp 2984 89
imp 242 1505
imp 2107 337
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 2909
imp 2992 89
imp 2993 89
imp 2986 2994
imp 2995 89
imp 2996 89
imp 2070 2997
imp 2998 89
imp 2999 1505
spec 2936 117 2937
spec 3000 17 3001
imp 196 1505
* 1 132
= 3004 5
imp 3005 89
imp 2107 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
= 1782 132
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 197 3016
imp 1781 3017
imp 3018 89
imp 3011 3019
imp 3020 89
imp 3021 89
imp 3003 3022
imp 3023 89
imp 3024 89
imp 2070 3025
imp 3026 89
subst 3027 132 0 1678 1678
mp 2985 3002 3028
subst 2442 0 5 2966 3029
mp 1606 1678 3030
intro 3031
mp 1549 2884 3032
intro 3033
dne 3034
mp 1606 1678 3035
intro 3036
imp 2710 2696
imp 2262 2224
all 3039
imp 2729 2331
all 3041
all 3042
spec 1497 307 1678
spec 3043 132 3044
spec 3040 5 3045
spec 3038 1 3046
mp 1605 3047 1678
mp 1503 3048 1678
subst 1851 5 0 3049 1853
imp 2771 2070
spec 3040 117 3045
spec 3051 17 3052
mp 1566 3053 1678
mp 1503 3054 1678
subst 2442 0 5 3050 3055
mp 1606 1678 3056
intro 3057
mp 2433 3037 3058
intro 3059
dne 3060
intro 3061
intro 3062
gen 3063
gen 3064
gen 3065
gen 3066
gen 3067
gen 3068
mp 1614 2432 3069
intro 3070
mp 1446 1678 1678
intro 3072
mp 1466 1678 1678
intro 3074
intro 3075
mp 1468 1678 3076
intro 3077
dne 3078
mp 1466 3073 3079
intro 3080
mp 1454 1678 1678
intro 3082
intro 3083
mp 1468 1678 3084
intro 3085
dne 3086
mp 1454 3081 3087
intro 3088
mp 1469 1678 1678
intro 3090
intro 3091
mp 1471 1678 3092
intro 3093
dne 3094
mp 1469 3089 3095
intro 3096
mp 1448 1678 1678
intro 3098
intro 3099
mp 1471 1678 3100
intro 3101
dne 3102
mp 1448 3097 3103
intro 3104
mp 1472 1678 1678
intro 3106
intro 3107
mp 1474 1678 3108
intro 3109
dne 3110
mp 1472 3105 3111
intro 3112
mp 1447 1678 1678
intro 3114
intro 3115
mp 1474 1678 3116
intro 3117
dne 3118
mp 1447 3113 3119
intro 3120
mp 1475 3121 1678
intro 3122
intro 3123
gen 3124
gen 3125
gen 3126
gen 3127
mp 1498 3071 3128
intro 3129
spec 672 5 1678
imp 1410 1412
imp 1566 3132
= 1411 689
imp 3134 89
imp 2107 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 2115 2952
imp 1781 3141
imp 3142 89
imp 3140 3143
imp 3144 89
imp 3145 89
imp 2072 3146
imp 3147 89
imp 3148 89
imp 2070 3149
imp 3150 89
imp 1537 1583
imp 3151 3152
all 3153
imp 2160 1265
imp 2162 1265
imp 1212 2180
all 3157
all 3158
imp 3159 1399
imp 3160 89
imp 3161 89
imp 260 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
= 1411 261
imp 3171 89
imp 3170 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
= 2207 17
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 2206 3182
imp 2205 3183
imp 3184 89
imp 3177 3185
imp 3186 89
imp 3187 89
imp 3156 3188
imp 3189 89
imp 3190 89
imp 3155 3191
imp 3192 89
imp 1772 2133
imp 3193 3194
all 3195
all 3196
imp 2272 1265
imp 1212 2290
all 3199
all 3200
imp 3201 1399
imp 3202 89
imp 3203 89
imp 260 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 1413
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
= 2314 17
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 1419 3222
imp 2313 3223
imp 3224 89
imp 3217 3225
imp 3226 89
imp 3227 89
imp 1383 3228
imp 3229 89
imp 3230 89
imp 3198 3231
imp 3232 89
imp 2239 1312
imp 3233 3234
all 3235
all 3236
all 3237
spec 1441 132 1678
spec 3238 117 3239
spec 3197 17 3240
spec 3154 5 3241
spec 3133 1 3242
mp 1435 3243 1678
mp 1256 3244 1678
mp 1312 3131 3245
intro 3246
intro 3247
gen 3248
intro 3249
gen 3250
gen 3251
gen 3252
gen 3253
mp 1493 3130 3254
intro 3255
mp 1458 1678 1678
mp 1266 3257 1678
intro 3258
mp 1466 3259 3079
intro 3260
mp 1454 3261 3087
intro 3262
mp 1469 3263 3095
intro 3264
mp 1448 3265 3103
intro 3266
mp 1472 3267 3111
intro 3268
mp 1447 3269 3119
intro 3270
mp 1475 3271 1678
intro 3272
intro 3273
intro 3274
gen 3275
gen 3276
gen 3277
gen 3278
mp 1486 3256 3279
intro 3280
intro 3245
gen 3282
intro 3283
gen 3284
gen 3285
gen 3286
gen 3287
mp 1481 3281 3288
intro 3289
* 5 17
= 3291 132
imp 1386 1231
imp 3293 89
imp 3294 89
imp 260 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
= 738 1330
imp 3304 89
all 3305
imp 3306 89
+ 1335 132
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
imp 3315 89
imp 1526 3316
imp 3317 89
imp 3318 89
imp 260 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 1537 109
imp 3327 3328
= 738 2082
imp 3330 89
all 3331
imp 3332 89
+ 2087 132
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3333 3339
imp 3340 89
imp 3341 89
imp 2079 3342
imp 3343 89
imp 3344 89
imp 260 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 2107 109
imp 3353 3354
all 3355
imp 2228 1114
imp 3357 89
imp 3358 89
imp 260 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 2239 109
imp 3367 3368
all 3369
all 3370
spec 1130 307 1678
spec 3371 117 3372
spec 3356 1 3373
spec 3329 5 3374
mp 1410 3375 1678
mp 3303 3376 1678
subst 1538 1 5 3377 1678
intro 3378
mp 1412 1678 1678
intro 3380
intro 3381
mp 1414 1678 3382
intro 3383
dne 3384
mp 1412 3379 3385
intro 3386
mp 1410 1678 1678
intro 3388
intro 3389
mp 1414 1678 3390
intro 3391
dne 3392
mp 1410 3387 3393
intro 3394
mp 1415 3395 1678
mp 3292 1678 3396
intro 3397
gen 3398
mp 1417 1678 3399
intro 3400
dne 3401
intro 3402
mp 1426 1678 1678
intro 3404
intro 3405
mp 1428 1678 3406
intro 3407
dne 3408
mp 1426 3403 3409
intro 3410
mp 1418 1678 1678
intro 3412
intro 3413
mp 1428 1678 3414
intro 3415
dne 3416
mp 1418 3411 3417
intro 3418
mp 1429 1678 1678
intro 3420
intro 3421
mp 1431 1678 3422
intro 3423
dne 3424
mp 1429 3419 3425
intro 3426
mp 1383 1678 1678
intro 3428
intro 3429
mp 1431 1678 3430
intro 3431
dne 3432
mp 1383 3427 3433
intro 3434
mp 1432 1678 1678
intro 3436
intro 3437
mp 1434 1678 3438
intro 3439
dne 3440
mp 1432 3435 3441
intro 3442
mp 1381 1678 1678
intro 3444
intro 3445
mp 1434 1678 3446
intro 3447
dne 3448
mp 1381 3443 3449
intro 3450
mp 1435 3451 1678
intro 3452
intro 3453
gen 3454
gen 3455
gen 3456
gen 3457
gen 3458
mp 1442 3290 3459
intro 3460
imp 1311 89
all 3462
imp 857 1523
all 3464
all 3465
imp 3466 950
imp 3467 89
imp 3468 89
imp 260 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
spec 1008 132 1678
spec 3480 5 3481
imp 2076 1523
all 3483
all 3484
imp 3485 2096
imp 3486 89
imp 3487 89
imp 260 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 857 1758
all 3499
all 3500
imp 3501 950
imp 3502 89
imp 3503 89
imp 260 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
spec 1008 307 1678
spec 3515 132 3516
* 17 261
* 3518 1
= 3519 307
imp 3520 89
all 3521
imp 3522 89
* 17 117
= 3519 3524
imp 3525 89
all 3526
imp 3527 89
* 117 281
* 3529 1
= 3530 153
imp 3531 89
all 3532
imp 3533 89
imp 3534 2250
imp 1266 3535
* 151 1
= 3537 1943
imp 3538 89
all 3539
imp 3540 89
imp 3541 1013
imp 1419 3542
all 3543
spec 1275 5 1678
spec 3544 689 3545
spec 3536 17 3546
= 307 1
spec 49 17 1678
subst 2968 0 5 1854 3549
= 1 3524
refl 3291
law 3552
subst 3551 3291 132 1678 3553
subst 3548 3291 0 3550 3554
mp 1505 1678 3555
intro 3556
mp 1830 3547 3557
= 3530 5
imp 3559 89
all 3560
imp 3561 89
subst 3562 132 3291 3554 1678
mp 3528 3558 3563
mp 2119 1678 3564
intro 3565
= 3519 5
imp 3567 89
all 3568
imp 3569 89
= 3530 17
imp 3571 89
all 3572
imp 3573 89
imp 1013 3562
imp 3574 3575
* 132 896
* 3577 1
= 3578 17
imp 3579 89
all 3580
imp 3581 89
= 3578 5
imp 3583 89
all 3584
imp 3585 89
imp 1013 3586
imp 3582 3587
all 3588
spec 1017 1019 1678
spec 3589 1 3590
spec 3576 132 3591
= 174 2080
imp 3593 89
all 3594
imp 3595 89
imp 3596 1523
all 3597
all 3598
s 3577
+ 3600 1
s 962
* 3602 5
s 3603
= 3601 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 3577
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
imp 3599 3618
imp 3619 89
imp 3620 89
imp 260 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
= 738 689
imp 3630 89
all 3631
imp 3632 89
+ 308 1
= 3634 261
imp 3635 89
all 3636
imp 3637 89
= 174 2503
imp 3639 89
all 3640
imp 3641 89
imp 3642 1758
all 3643
all 3644
* 307 1281
s 3646
+ 3647 1
s 1328
* 3649 5
s 3650
= 3648 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 3646
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
imp 3664 89
imp 3645 3665
imp 3666 89
imp 3667 89
imp 260 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 2499 1758
all 3677
all 3678
imp 3679 2519
imp 3680 89
imp 3681 89
imp 260 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 3562
imp 3676 3691
imp 3638 3692
+ 962 1
= 3694 281
imp 3695 89
all 3696
imp 3697 89
= 174 2560
imp 3699 89
all 3700
imp 3701 89
imp 3702 2180
all 3703
all 3704
s 2080
* 3706 5
s 3707
= 738 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 132
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
imp 3721 89
imp 3705 3722
imp 3723 89
imp 3724 89
imp 260 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 2556 2180
all 3734
all 3735
imp 3736 2576
imp 3737 89
imp 3738 89
imp 260 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 1013
imp 3733 3748
imp 3698 3749
all 3750
+ 1328 1
= 3752 117
imp 3753 89
all 3754
imp 3755 89
s 1507
= 174 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 2290
all 3762
all 3763
s 2503
* 3765 5
s 3766
= 738 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 132
= 17 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
imp 3780 89
imp 3764 3781
imp 3782 89
imp 3783 89
imp 260 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 2345 1013
imp 3792 3793
imp 3756 3794
all 3795
all 3796
imp 1212 2625
all 3798
all 3799
imp 3800 1231
imp 3801 89
imp 3802 89
imp 260 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 2639 1013
imp 3811 3812
imp 137 3813
all 3814
all 3815
all 3816
spec 1263 689 1678
spec 3817 305 3818
spec 3797 307 3819
spec 3751 1019 3820
spec 3693 1 3821
= 1499 132
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
spec 2690 117 2691
mp 3827 3828 1678
mp 3633 3822 3829
imp 1212 1523
all 3831
all 3832
imp 3833 1231
imp 3834 89
imp 3835 89
imp 260 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 1324 1758
all 3845
all 3846
imp 3847 1344
imp 3848 89
imp 3849 89
imp 260 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
* 117 1281
s 3859
+ 3860 1
= 3861 3651
imp 3862 89
all 3863
imp 3864 89
+ 3656 3859
= 17 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3865 3871
imp 3872 89
imp 3873 89
imp 3645 3874
imp 3875 89
imp 3876 89
imp 260 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3858 3885
imp 857 2180
all 3887
all 3888
imp 3889 950
imp 3890 89
imp 3891 89
imp 260 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 966 2180
all 3901
all 3902
* 117 1507
s 3904
+ 3905 1
= 3906 975
imp 3907 89
all 3908
imp 3909 89
+ 980 3904
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
imp 3918 89
imp 3903 3919
imp 3920 89
imp 3921 89
imp 260 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3900 3930
all 3931
spec 1003 689 1678
spec 3932 117 3933
spec 3886 5 3934
mp 3844 3935 1678
mp 3629 3830 3936
mp 3496 3937 1678
mp 3570 3592 3938
imp 3690 2450
spec 3940 1 1678
mp 3496 3941 1678
mp 545 3939 3942
mp 3523 3566 3943
intro 3944
imp 3858 1538
spec 3946 5 1678
mp 3844 3947 1678
mp 3292 3945 3948
mp 89 1678 3949
intro 3950
gen 3951
mp 3498 3517 3952
intro 3953
dne 3954
mp 89 1678 3955
intro 3956
gen 3957
mp 3463 3482 3958
intro 3959
dne 3960
intro 3961
dne 3962
intro 3963
mp 1362 1678 3964
imp 3833 1399
imp 3966 89
imp 3967 89
imp 260 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
spec 3515 17 3516
= 70 307
imp 3980 89
all 3981
imp 3982 89
= 1459 17
imp 3984 89
all 3985
imp 3986 89
imp 1013 1463
imp 3987 3988
all 3989
spec 1017 5 1678
spec 3990 1 3991
spec 1015 132 3992
imp 3485 3342
imp 3994 89
imp 3995 89
imp 260 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
= 1736 307
imp 4005 89
all 4006
imp 4007 89
= 3634 2505
imp 4009 89
all 4010
imp 4011 89
+ 2510 307
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 4020 89
imp 3679 4021
imp 4022 89
imp 4023 89
imp 260 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 3858 352
imp 4032 4033
imp 4008 4034
= 2156 689
imp 4036 89
all 4037
imp 4038 89
= 738 2562
imp 4040 89
all 4041
imp 4042 89
+ 2567 132
= 17 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4043 4049
imp 4050 89
imp 4051 89
imp 3736 4052
imp 4053 89
imp 4054 89
imp 260 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 2076 2180
all 4064
all 4065
imp 4066 2096
imp 4067 89
imp 4068 89
imp 260 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 1013
imp 4063 4078
imp 4039 4079
all 4080
= 2268 117
imp 4082 89
all 4083
imp 4084 89
= 174 2164
imp 4086 89
all 4087
imp 4088 89
imp 4089 2290
all 4090
all 4091
* 3757 5
s 4093
= 738 4094
imp 4095 89
all 4096
imp 4097 89
* 1 4094
+ 4099 132
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4098 4105
imp 4106 89
imp 4107 89
imp 4092 4108
imp 4109 89
imp 4110 89
imp 260 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 3793
imp 4085 4120
all 4121
all 4122
spec 3817 307 3818
spec 4123 117 4124
spec 4081 5 4125
spec 4035 1 4126
mp 3826 4127 1678
mp 4004 4128 1678
mp 3976 4129 1678
mp 1013 3993 4130
spec 543 17 1678
spec 3946 1 1678
mp 3976 4133 1678
mp 1412 4132 4134
intro 4135
mp 545 4131 4136
mp 3983 1678 4137
intro 4138
gen 4139
mp 3978 3979 4140
intro 4141
dne 4142
intro 4143
gen 4144
intro 4145
mp 1363 3965 4146
intro 4147
intro 4148
intro 4149
intro 4150
intro 4151
gen 4152
gen 4153
gen 4154
gen 4155
gen 4156
mp 1375 3461 4157
intro 4158
spec 434 1 1678
= 132 198
imp 4161 89
all 4162
spec 203 117 1678
mp 1419 4164 1678
= 153 17
* 153 198
= 4167 225
* 151 198
* 117 198
= 4169 4170
= 151 117
imp 4171 4172
* 1170 198
= 4174 226
= 1170 5
imp 4175 4176
all 4177
spec 234 153 1678
spec 4178 17 4179
spec 4173 1 4180
= 3537 348
* 151 307
= 4183 1
* 132 117
* 4185 5
* 17 132
* 307 132
* 4188 17
= 4189 1
* 1 307
= 1315 4191
spec 66 132 1678
spec 4192 17 4193
subst 4190 151 4187 4194 1678
* 117 132
* 5 4196
= 1 4189
* 4196 5
* 132 307
* 4200 17
= 4201 1
* 5 132
* 117 4203
* 17 307
* 132 4205
= 4206 1
* 5 117
* 4208 132
* 4187 1
* 17 1459
= 4210 4211
* 153 1
* 117 59
= 4213 4214
all 4215
spec 86 5 1678
spec 4216 117 4217
spec 4212 132 4218
* 153 132
= 4183 4191
= 1459 3004
spec 66 117 1678
spec 4222 5 4223
refl 4220
law 4225
subst 4221 153 4208 4224 4226
= 1 4183
* 132 70
= 3537 4229
* 307 5
* 4231 1
* 307 59
= 4232 4233
all 4234
spec 86 117 1678
spec 4235 5 4236
spec 4230 132 4237
subst 4228 4220 4204 4238 4226
subst 4207 4220 4209 4227 4239
subst 4207 4209 4197 4219 4240
* 117 1943
* 307 17
* 132 4243
= 4244 1459
spec 4192 5 4193
refl 4242
law 4247
subst 4245 1943 4203 4246 4248
* 4200 1
* 132 1315
= 4250 4251
spec 4235 132 4236
spec 4252 5 4253
subst 4202 4242 4204 4249 4254
subst 4202 4204 4197 4241 4255
= 4189 1411
spec 4192 117 4193
refl 4186
law 4259
subst 4257 4185 4196 4258 4260
subst 4190 4199 4197 4256 4261
subst 4198 4186 4197 4262 4260
subst 4184 4209 4197 4219 4227
subst 4184 4197 4186 4263 4264
subst 4184 4186 4187 4195 4265
subst 4182 132 198 1678 4266
mp 4168 4181 4267
mp 4166 1678 4268
intro 4269
gen 4270
mp 4163 4165 4271
intro 4272
dne 4273
mp 1010 4160 4274
intro 4275
mp 436 1678 4276
intro 4277
gen 4278
mp 1270 1678 4279
intro 4280
dne 4281
intro 4282
intro 4283
gen 4284
gen 4285
gen 4286
mp 1276 4159 4287
intro 4288
spec 3515 1 3516
= 3634 1330
imp 4291 89
all 4292
imp 4293 89
+ 1335 307
= 17 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
imp 4302 89
imp 1526 4303
imp 4304 89
imp 4305 89
imp 260 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
* 689 117
s 4315
+ 4316 1
= 4317 1330
imp 4318 89
all 4319
imp 4320 89
+ 1335 4315
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4321 4327
imp 4328 89
imp 4329 89
imp 1526 4330
imp 4331 89
imp 4332 89
imp 260 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
* 261 132
s 4342
+ 4343 1
= 4344 2082
imp 4345 89
all 4346
imp 4347 89
+ 2087 4342
= 17 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
imp 4356 89
imp 2079 4357
imp 4358 89
imp 4359 89
imp 260 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
= 1943 1
imp 2107 4369
imp 4368 4370
= 738 2505
imp 4372 89
all 4373
imp 4374 89
+ 2510 132
= 17 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 4383 89
imp 2502 4384
imp 4385 89
imp 4386 89
imp 260 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 2530 109
imp 4395 4396
all 4397
imp 2334 1114
imp 4399 89
imp 4400 89
imp 260 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 2345 109
imp 4409 4410
all 4411
all 4412
spec 1130 689 1678
spec 4413 132 4414
spec 4398 348 4415
spec 4371 17 4416
imp 688 1758
all 4418
all 4419
* 305 5
s 4421
= 4344 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 4342
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
imp 4435 89
imp 4420 4436
imp 4437 89
imp 4438 89
imp 260 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
+ 1507 261
= 174 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 1758
all 4453
all 4454
* 261 117
s 4456
+ 4457 1
+ 896 307
s 4459
* 4460 5
s 4461
= 4458 4462
imp 4463 89
all 4464
imp 4465 89
* 1 4462
+ 4467 4456
= 17 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4466 4473
imp 4474 89
imp 4475 89
imp 4455 4476
imp 4477 89
imp 4478 89
imp 260 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 1772 4487
+ 1742 689
= 174 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 2180
all 4494
all 4495
* 281 117
s 4497
+ 4498 1
+ 1281 132
s 4500
* 4501 5
s 4502
= 4499 4503
imp 4504 89
all 4505
imp 4506 89
* 1 4503
+ 4508 4497
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4507 4514
imp 4515 89
imp 4516 89
imp 4496 4517
imp 4518 89
imp 4519 89
imp 260 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 3900 4528
all 4529
= 3694 2082
imp 4531 89
all 4532
imp 4533 89
+ 2087 689
= 17 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
imp 4542 89
imp 3485 4543
imp 4544 89
imp 4545 89
imp 260 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 857 2290
all 4555
all 4556
imp 4557 950
imp 4558 89
imp 4559 89
imp 260 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
+ 2164 689
= 174 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 2290
all 4574
all 4575
+ 1507 132
s 4577
* 4578 5
s 4579
= 1172 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 1170
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 4593 89
imp 4576 4594
imp 4595 89
imp 4596 89
imp 260 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4568 4605
all 4606
all 4607
imp 3690 4608
imp 857 2625
all 4610
all 4611
imp 4612 950
imp 4613 89
imp 4614 89
imp 260 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 1166 2625
all 4624
all 4625
imp 4626 1190
imp 4627 89
imp 4628 89
imp 260 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4623 4637
all 4638
all 4639
imp 3900 4640
all 4641
spec 1207 689 1678
spec 4642 307 4643
spec 4609 117 4644
mp 4554 4645 1678
spec 4530 5 4646
spec 4488 1 4647
mp 3477 4648 1678
subst 4447 652 132 1678 4649
mp 4341 4417 4650
mp 4314 4651 1678
= 348 348
= 1459 1943
imp 4654 89
spec 4655 1 1678
refl 348
law 4657
mp 4653 4656 4658
intro 4659
subst 1319 348 17 4652 4660
mp 2026 1678 4661
intro 4662
gen 4663
mp 3479 4290 4664
intro 4665
dne 4666
mp 436 1678 4667
intro 4668
gen 4669
mp 136 1678 4670
intro 4671
dne 4672
intro 4673
intro 4674
intro 4675
gen 4676
gen 4677
gen 4678
gen 4679
gen 4680
mp 1264 4289 4681
intro 4682
imp 966 1147
all 4684
all 4685
imp 4686 1078
imp 4687 89
imp 4688 89
imp 260 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
+ 281 962
= 174 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 1147
all 4703
all 4704
+ 689 737
s 4706
* 4707 5
s 4708
= 1172 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 1170
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
imp 4722 89
imp 4705 4723
imp 4724 89
imp 4725 89
imp 260 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4697 4734
all 4735
imp 1203 4736
all 4737
imp 2385 1050
imp 4739 89
imp 4740 89
imp 260 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
+ 261 0
= 174 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 301
all 4755
all 4756
s 4185
+ 4758 1
+ 307 0
s 4760
* 4761 5
s 4762
= 4759 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 4185
= 17 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
imp 4776 89
imp 4757 4777
imp 4778 89
imp 4779 89
imp 260 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4749 4788
all 4789
ind 1203
+ 281 0
= 174 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 1147
all 4797
all 4798
+ 689 0
s 4800
* 4801 5
s 4802
= 306 4803
imp 4804 89
all 4805
imp 4806 89
* 1 4803
+ 4808 117
= 17 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4807 4814
imp 4815 89
imp 4816 89
imp 4799 4817
imp 4818 89
imp 4819 89
imp 260 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
= 1 69
= 70 17
imp 2015 1062
spec 1064 117 1678
spec 4831 1 4832
mp 4749 4833 1678
subst 1850 1 51 4834 1866
spec 53 5 1678
subst 4830 51 1 4835 4836
refl 59
law 4838
subst 4829 59 5 4837 4839
imp 688 1147
all 4841
all 4842
= 3634 4422
imp 4844 89
all 4845
imp 4846 89
+ 4427 307
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
imp 4855 89
imp 4843 4856
imp 4857 89
imp 4858 89
imp 260 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
+ 17 0
+ 117 0
= 1 4869
add0 17
law 4871
refl 4868
law 4873
subst 4870 4868 17 4872 4874
subst 4867 17 4868 4875 1678
subst 4828 5 59 4840 4876
intro 4877
gen 4878
mp 4790 4791 4879
= 5 4191
imp 4881 89
imp 1311 4882
imp 4883 89
imp 4884 89
all 4885
= 174 1328
imp 4887 89
all 4888
imp 4889 89
imp 4890 1297
all 4891
all 4892
s 308
* 4894 5
s 4895
= 306 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 117
= 17 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
imp 4909 89
imp 4893 4910
imp 4911 89
imp 4912 89
imp 260 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
* 1 689
= 5 4922
imp 4923 89
imp 3976 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4921 4929
imp 966 1523
all 4931
all 4932
imp 4933 1078
imp 4934 89
imp 4935 89
imp 260 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
* 1 261
= 5 4945
imp 4946 89
imp 1772 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4944 4952
all 4953
spec 1100 132 1678
spec 4954 5 4955
spec 4930 1 4956
mp 4697 4957 1678
+ 896 1328
= 174 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 1297
all 4964
all 4965
* 689 132
s 4967
+ 4968 1
+ 261 308
s 4970
* 4971 5
s 4972
= 4969 4973
imp 4974 89
all 4975
imp 4976 89
* 1 4973
+ 4978 4967
= 17 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4977 4984
imp 4985 89
imp 4986 89
imp 4966 4987
imp 4988 89
imp 4989 89
imp 260 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
+ 1281 2080
= 174 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 1523
all 5004
all 5005
s 4698
* 5007 5
s 5008
= 306 5009
imp 5010 89
all 5011
imp 5012 89
* 1 5009
+ 5014 117
= 17 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5013 5020
imp 5021 89
imp 5022 89
imp 5006 5023
imp 5024 89
imp 5025 89
imp 260 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
* 348 307
* 1943 689
= 5036 1
* 117 4191
* 132 1019
= 5039 1459
subst 1851 5 4191 1678 1853
refl 5038
law 5042
subst 5040 4191 5 5041 5043
* 1 970
= 1 5039
= 5039 1
* 1090 307
* 4203 1
* 5 1459
= 5049 5050
spec 86 1 1678
spec 85 117 5052
spec 5051 307 5053
= 5036 4922
spec 4222 1 4223
refl 5035
law 5057
subst 5055 348 1090 5056 5058
= 1 5036
* 1943 1
* 132 59
= 5061 5062
spec 4235 1 4236
spec 5063 307 5064
subst 5060 5035 5038 5065 5058
subst 5047 5035 5048 5059 5066
subst 5047 5048 5045 5054 5067
subst 5046 5038 5045 5068 5043
subst 5037 5048 5045 5054 5059
subst 5037 5045 5038 5069 5070
subst 5037 5038 153 5044 5071
imp 688 1523
all 5073
all 5074
* 4342 896
s 5076
+ 5077 1
= 5078 4422
imp 5079 89
all 5080
imp 5081 89
+ 4427 5076
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
imp 5090 89
imp 5075 5091
imp 5092 89
imp 5093 89
imp 260 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
s 138
+ 132 173
+ 307 117
s 5105
= 5106 1
+ 17 132
+ 51 5108
+ 307 305
= 1 5110
= 5110 1
+ 51 17
+ 132 5113
+ 51 117
+ 307 5115
= 5116 1
+ 51 138
+ 51 5105
= 5119 411
+ 1 307
= 1376 5121
spec 15 132 1678
spec 5122 17 5123
refl 5118
law 5125
subst 5120 138 5108 5124 5126
+ 307 411
+ 51 1376
= 5128 5129
+ 689 8
+ 5 1499
= 5131 5132
all 5133
spec 34 132 1678
spec 5134 51 5135
spec 5130 17 5136
subst 5117 5118 5109 5127 5137
= 5110 1376
= 305 1
+ 17 51
+ 1 117
= 118 5142
spec 15 17 1678
spec 5143 51 5144
+ 117 51
= 1 5146
= 5146 1
s 4868
s 4869
= 5150 198
refl 5149
law 5152
subst 5151 4868 17 4872 5153
addS 17 0
law 5155
subst 5148 5149 173 5154 5156
refl 5141
law 5158
subst 5147 5141 173 5157 5159
subst 5140 5141 5113 5145 5160
refl 5104
law 5162
subst 5139 173 5113 5161 5163
subst 5112 5114 5109 5138 5164
subst 5111 5104 5109 5165 5163
+ 5108 51
+ 117 307
+ 5168 51
= 5169 1
+ 51 132
+ 17 5171
+ 117 411
+ 51 118
= 5173 5174
+ 132 8
+ 5 133
= 5176 5177
all 5178
spec 34 17 1678
spec 5179 51 5180
spec 5175 132 5181
+ 132 51
+ 17 5183
+ 307 51
+ 117 5185
= 5186 118
spec 5122 51 5123
refl 5184
law 5189
subst 5187 5183 5171 5188 5190
+ 5168 1
+ 117 1376
= 5192 5193
+ 132 5
+ 5195 1
= 5196 5176
all 5197
spec 23 17 1678
spec 5198 132 5199
spec 5194 51 5200
subst 5170 5184 5172 5191 5201
subst 5170 5172 5109 5182 5202
s 5108
= 1 5169
+ 5108 0
s 5206
+ 5168 0
s 5208
= 5209 198
add0 5108
law 5211
refl 5207
law 5213
subst 5210 5206 5108 5212 5214
addS 5108 0
law 5216
subst 5170 5207 5204 5215 5217
refl 5167
law 5219
subst 5205 5167 5204 5218 5220
= 5106 198
refl 5103
law 5223
subst 5222 138 5108 5124 5224
subst 5107 5204 5167 5221 5225
subst 5107 5167 5109 5203 5226
subst 5107 5109 5104 5166 5227
+ 896 261
= 174 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 1297
all 5234
all 5235
+ 261 307
s 5237
* 5238 5
s 5239
= 4317 5240
imp 5241 89
all 5242
imp 5243 89
* 1 5240
+ 5245 4315
= 17 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5244 5251
imp 5252 89
imp 5253 89
imp 5236 5254
imp 5255 89
imp 5256 89
imp 260 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
+ 1281 281
= 174 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 1523
all 5271
all 5272
s 1162
* 5274 5
s 5275
= 306 5276
imp 5277 89
all 5278
imp 5279 89
* 1 5276
+ 5281 117
= 17 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5280 5287
imp 5288 89
imp 5289 89
imp 5273 5290
imp 5291 89
imp 5292 89
imp 260 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
s 5266
= 174 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 1523
all 5307
all 5308
* 117 896
s 5310
+ 5311 1
s 5274
* 5313 5
s 5314
= 5312 5315
imp 5316 89
all 5317
imp 5318 89
* 1 5315
+ 5320 5310
= 17 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
imp 5328 89
imp 5309 5329
imp 5330 89
imp 5331 89
imp 260 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5301 5340
imp 966 1758
all 5342
all 5343
= 3861 975
imp 5345 89
all 5346
imp 5347 89
+ 980 3859
= 17 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5348 5354
imp 5355 89
imp 5356 89
imp 5344 5357
imp 5358 89
imp 5359 89
imp 260 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 3512 5368
all 5369
spec 1003 307 1678
spec 5370 138 5371
spec 5341 348 5372
= 4458 5276
imp 5374 89
all 5375
imp 5376 89
+ 5281 4456
= 17 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5377 5383
imp 5384 89
imp 5385 89
imp 5273 5386
imp 5387 89
imp 5388 89
imp 260 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 3976 5397
spec 5398 1 1678
mp 1311 5399 1678
mp 5265 5373 5400
subst 5102 5103 5104 5228 5401
subst 5034 5035 153 5072 5402
intro 5403
mp 4881 1678 1678
intro 5405
intro 5406
mp 4883 1678 5407
intro 5408
dne 5409
mp 4881 5404 5410
intro 5411
mp 1311 1678 1678
intro 5413
intro 5414
mp 4883 1678 5415
intro 5416
dne 5417
mp 1311 5412 5418
intro 5419
mp 4884 5420 1678
mp 4998 1678 5421
intro 5422
gen 5423
mp 4886 4958 5424
intro 5425
dne 5426
intro 5427
gen 5428
intro 5429
gen 5430
mp 4738 4880 5431
intro 5432
gen 5433
gen 5434
gen 5435
mp 1208 4683 5436
intro 5437
imp 4890 301
all 5439
all 5440
= 738 4896
imp 5442 89
all 5443
imp 5444 89
+ 4901 132
= 17 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5445 5451
imp 5452 89
imp 5453 89
imp 5441 5454
imp 5455 89
imp 5456 89
imp 260 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5441 4910
imp 5466 89
imp 5467 89
imp 260 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 109
imp 5465 5477
all 5478
all 5479
imp 1129 5480
all 5481
imp 378 946
all 5483
all 5484
= 738 247
imp 5486 89
all 5487
imp 5488 89
+ 252 132
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 5497 89
imp 5485 5498
imp 5499 89
imp 5500 89
imp 260 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5485 1050
imp 5510 89
imp 5511 89
imp 260 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 109
imp 5509 5521
all 5522
all 5523
ind 1129
imp 4749 1062
spec 1064 17 1678
spec 5526 1 5527
mp 5520 5528 1678
subst 1850 1 51 5529 1866
spec 5526 5 5527
mp 5509 5531 1678
subst 1831 51 1 5530 5532
intro 5533
intro 5534
gen 5535
gen 5536
mp 5524 5525 5537
imp 1215 1399
imp 5539 89
imp 5540 89
imp 260 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
= 17 3004
imp 5550 89
imp 5549 5551
imp 5552 89
imp 5553 89
all 5554
imp 3596 1147
all 5556
all 5557
= 306 3604
imp 5559 89
all 5560
imp 5561 89
+ 3609 117
= 17 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 89
imp 5558 5571
imp 5572 89
imp 5573 89
imp 260 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 1355 4882
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5582 5587
imp 966 1297
all 5589
all 5590
imp 5591 1078
imp 5592 89
imp 5593 89
imp 260 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 1582 4924
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5602 5607
all 5608
spec 1100 117 1678
spec 5609 17 5610
spec 5588 5 5611
mp 5465 5612 1678
= 17 4191
imp 5614 89
imp 1355 5615
imp 5616 89
imp 5617 89
all 5618
= 738 3604
imp 5620 89
all 5621
imp 5622 89
+ 3609 132
= 17 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5623 5629
imp 5630 89
imp 5631 89
imp 5558 5632
imp 5633 89
imp 5634 89
imp 260 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 3642 1297
all 5644
all 5645
= 306 3651
imp 5647 89
all 5648
imp 5649 89
+ 3656 117
= 17 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
imp 5658 89
imp 5646 5659
imp 5660 89
imp 5661 89
imp 260 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 3496 4924
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5670 5675
spec 4954 117 4955
spec 5676 5 5677
mp 5643 5678 1678
= 117 17
* 17 689
= 5681 1
= 1 117
mp 5614 1678 1678
intro 5684
intro 5685
mp 5616 1678 5686
intro 5687
dne 5688
refl 17
law 5690
subst 5683 17 4191 5689 5691
= 5681 4922
imp 1327 3316
imp 5694 89
imp 5695 89
imp 260 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
= 3634 2082
imp 5705 89
all 5706
imp 5707 89
+ 2087 307
= 17 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5708 5714
imp 5715 89
imp 5716 89
imp 3485 5717
imp 5718 89
imp 5719 89
imp 260 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 3496 1831
imp 5728 5729
imp 3679 4384
imp 5731 89
imp 5732 89
imp 260 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 3690 109
imp 5741 5742
all 5743
spec 5744 5 1678
spec 5730 1 5745
= 117 379
imp 5747 89
imp 5704 5748
mp 5704 1678 1678
intro 5750
intro 5751
mp 5749 1678 5752
intro 5753
dne 5754
mp 5704 5746 5755
mp 1355 1678 1678
intro 5757
intro 5758
mp 5616 1678 5759
intro 5760
dne 5761
mp 1355 5756 5762
refl 379
law 5764
subst 5693 5 1 5763 5765
subst 5682 4191 17 5692 5766
mp 5747 1678 1678
intro 5768
intro 5769
mp 5749 1678 5770
intro 5771
dne 5772
subst 2442 379 17 5767 5773
mp 5680 1678 5774
intro 5775
gen 5776
mp 5619 5679 5777
intro 5778
dne 5779
mp 37 1678 5780
intro 5781
gen 5782
mp 5555 5613 5783
intro 5784
dne 5785
intro 5786
intro 5787
gen 5788
gen 5789
intro 5790
gen 5791
mp 5482 5538 5792
gen 5793
mp 1131 5438 5794
intro 5795
imp 5555 89
= 117 4191
imp 5798 89
imp 1355 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
* 308 17
s 5805
= 7 5806
imp 5807 89
all 5808
imp 5809 89
* 1 5806
+ 5811 5
= 117 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5810 5817
imp 5818 89
imp 5819 89
all 5820
= 307 273
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 271 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
all 5831
spec 513 5 1678
spec 5832 1 5833
spec 511 117 5834
= 132 4922
imp 5836 89
imp 3496 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
spec 5840 1 1678
= 132 253
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 251 5848
imp 5849 89
= 689 273
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 271 5855
imp 5856 89
= 689 1139
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 1138 5862
imp 5863 89
imp 5857 5864
imp 1212 5865
all 5866
all 5867
= 174 1217
imp 5869 89
all 5870
imp 5871 89
+ 1222 17
= 132 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
imp 5880 89
imp 5868 5881
imp 5882 89
imp 5883 89
imp 5850 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
spec 1353 17 1678
s 2397
= 245 5891
imp 5892 89
all 5893
imp 5894 89
* 1 5891
+ 5896 51
= 117 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5895 5902
imp 5903 89
* 285 132
s 5905
= 284 5906
imp 5907 89
all 5908
imp 5909 89
* 1 5906
+ 5911 282
= 307 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5910 5917
imp 5918 89
imp 920 5919
imp 265 5920
all 5921
all 5922
imp 5923 5820
imp 5924 89
imp 5925 89
imp 5904 5926
imp 5927 89
spec 5887 5 1678
mp 5904 1678 1678
= 306 2080
imp 5931 89
all 5932
imp 5933 89
= 7 561
imp 5935 89
all 5936
imp 5937 89
* 1 561
+ 5939 5
= 689 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
s 305
* 5948 307
s 5949
= 1134 5950
imp 5951 89
all 5952
imp 5953 89
* 1 5950
+ 5955 1132
= 689 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5954 5961
imp 5962 89
imp 5947 5963
imp 5934 5964
* 285 689
s 5966
= 1284 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 1282
= 261 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
imp 704 5980
imp 3642 5981
all 5982
spec 5983 5 1678
spec 5965 1 5984
= 1736 1328
imp 5986 89
all 5987
imp 5988 89
= 306 281
imp 5990 89
all 5991
imp 5992 89
= 2156 5
imp 5994 89
all 5995
imp 5996 89
= 306 5
imp 5998 89
all 5999
imp 6000 89
imp 5997 6001
imp 5993 6002
= 738 17
imp 6004 89
all 6005
imp 6006 89
= 738 5
imp 6008 89
all 6009
imp 6010 89
imp 113 6011
imp 6007 6012
all 6013
spec 130 6 1678
spec 6014 689 6015
spec 6003 962 6016
mp 265 6017 1678
spec 107 689 1678
mp 5989 6018 6019
mp 4890 5985 6020
mp 920 6021 1678
intro 6022
intro 6023
gen 6024
gen 6025
mp 5923 1678 6026
mp 5819 6027 1678
intro 6028
mp 5925 5930 6029
intro 6030
mp 5928 5929 6031
intro 6032
mp 5889 5890 6033
intro 6034
mp 1355 1678 6035
* 4894 17
s 6037
= 1021 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 1019
= 117 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
= 738 6038
imp 6052 89
all 6053
imp 6054 89
+ 6043 132
= 117 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6055 6061
imp 6062 89
* 3602 117
s 6064
= 3634 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 307
= 132 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
= 7 6065
imp 6079 89
all 6080
imp 6081 89
+ 6070 5
= 132 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6082 6088
imp 6089 89
imp 6090 2442
imp 6078 6091
* 3649 132
s 6093
= 174 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 17
= 307 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
= 7 6094
imp 6108 89
all 6109
imp 6110 89
+ 6099 5
= 307 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6111 6117
imp 6118 89
imp 6119 109
imp 6107 6120
all 6121
= 174 561
imp 6123 89
all 6124
imp 6125 89
+ 5939 17
= 689 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6126 6132
imp 6133 89
imp 5947 109
imp 6134 6135
all 6136
all 6137
= 261 639
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 637 6143
imp 6144 89
= 261 792
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 791 6150
imp 6151 89
imp 6152 109
imp 6145 6153
all 6154
all 6155
all 6156
spec 805 17 1678
spec 6157 5 6158
spec 6138 737 6159
spec 6122 117 6160
spec 6092 4191 6161
mp 6063 6162 1678
= 3634 308
imp 6164 89
all 6165
imp 6166 89
= 3694 962
imp 6168 89
all 6169
imp 6170 89
* 962 117
s 6172
= 7 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 5
= 132 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
= 933 6065
imp 6187 89
all 6188
imp 6189 89
+ 6070 931
= 132 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 6186 6198
imp 6171 6199
imp 4890 5920
all 6201
spec 6202 132 1678
spec 6200 1 6203
spec 97 737 1678
mp 6167 6204 6205
mp 5819 6206 1678
mp 6051 6163 6207
mp 5798 6036 6208
intro 6209
mp 5801 5843 6210
intro 6211
mp 5842 1678 6212
intro 6213
gen 6214
mp 5821 5835 6215
intro 6216
dne 6217
intro 6218
mp 1077 1678 1678
intro 6220
intro 6221
mp 1079 1678 6222
intro 6223
dne 6224
mp 1077 6219 6225
intro 6226
mp 969 1678 1678
intro 6228
intro 6229
mp 1079 1678 6230
intro 6231
dne 6232
mp 969 6227 6233
intro 6234
mp 1080 1678 1678
intro 6236
intro 6237
mp 1082 1678 6238
intro 6239
dne 6240
mp 1080 6235 6241
intro 6242
mp 260 1678 1678
intro 6244
intro 6245
mp 1082 1678 6246
intro 6247
dne 6248
mp 260 6243 6249
intro 6250
mp 1083 6251 1678
mp 5804 1678 6252
intro 6253
gen 6254
mp 1085 1678 6255
intro 6256
dne 6257
mp 5797 1678 6258
intro 6259
gen 6260
mp 1088 1678 6261
intro 6262
dne 6263
intro 6264
gen 6265
gen 6266
gen 6267
mp 1101 5796 6268
intro 6269
= 5 51
= 17 51
= 738 5891
imp 6273 89
all 6274
imp 6275 89
+ 5896 132
= 117 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6276 6282
imp 6283 89
= 7 5891
imp 6285 89
all 6286
imp 6287 89
+ 5896 5
= 117 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
= 117 1
imp 6296 6297
imp 6284 6298
* 51 117
s 6300
= 174 6301
imp 6302 89
all 6303
imp 6304 89
* 1 6301
+ 6306 17
= 132 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6305 6312
imp 6313 89
= 7 6301
imp 6315 89
all 6316
imp 6317 89
+ 6306 5
= 132 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
imp 6326 109
imp 6314 6327
all 6328
= 689 639
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 637 6334
imp 6335 89
= 689 792
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 791 6341
imp 6342 89
imp 6343 109
imp 6336 6344
all 6345
all 6346
all 6347
spec 805 5 1678
spec 6348 1 6349
spec 803 0 6350
spec 6329 17 6351
spec 6299 51 6352
mp 1049 6353 1678
mp 260 6354 1678
intro 6355
mp 1049 1678 1678
intro 6357
intro 6358
mp 1051 1678 6359
intro 6360
dne 6361
mp 1049 6356 6362
intro 6363
mp 1037 1678 1678
intro 6365
intro 6366
mp 1051 1678 6367
intro 6368
dne 6369
mp 1037 6364 6370
intro 6371
mp 1052 1678 1678
intro 6373
intro 6374
mp 1054 1678 6375
intro 6376
dne 6377
mp 1052 6372 6378
intro 6379
mp 1054 1678 6246
intro 6381
dne 6382
mp 260 6380 6383
intro 6384
mp 1055 6385 1678
mp 6272 1678 6386
intro 6387
gen 6388
mp 1057 1678 6389
intro 6390
dne 6391
mp 6271 1678 6392
intro 6393
gen 6394
mp 1060 1678 6395
intro 6396
dne 6397
intro 6398
gen 6399
gen 6400
mp 1065 6270 6401
intro 6402
= 1315 117
imp 6404 89
all 6405
imp 6406 89
= 5062 17
spec 6405 59 1678
* 307 69
= 6410 1
* 4243 5
= 6412 1
= 6412 64
refl 5061
law 6415
subst 6414 1943 117 1678 6416
subst 6413 348 17 1678 6417
= 1 6412
* 4243 1
* 307 70
= 6420 6421
* 689 5
* 6423 1
* 689 59
= 6424 6425
all 6426
spec 86 132 1678
spec 6427 5 6428
spec 6422 1 6429
subst 6419 5061 5062 6430 6416
subst 6411 5061 17 6418 6431
mp 6408 6409 6432
intro 6433
mp 6407 1678 6434
intro 6435
gen 6436
mp 435 1678 6437
intro 6438
dne 6439
mp 3987 1678 6440
intro 6441
gen 6442
mp 435 1678 6443
intro 6444
dne 6445
intro 6446
intro 6447
gen 6448
gen 6449
gen 6450
mp 1018 6403 6451
intro 6452
imp 1089 89
all 6454
imp 6455 89
imp 1007 6456
all 6457
imp 1061 89
all 6459
imp 6460 89
ind 1007
spec 6459 51 1678
spec 409 1 1678
mp 409 6463 6464
intro 6465
mp 6461 6462 6466
imp 5476 89
all 6468
imp 6469 89
spec 6468 1411 1678
* 117 689
s 6472
+ 6473 1
= 6474 4896
imp 6475 89
all 6476
imp 6477 89
+ 4901 6472
= 17 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 89
imp 5441 6487
imp 6488 89
imp 6489 89
imp 260 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 335 6498
* 117 261
s 6500
+ 6501 1
= 6502 975
imp 6503 89
all 6504
imp 6505 89
+ 980 6500
= 17 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6506 6512
imp 6513 89
imp 6514 89
imp 4686 6515
imp 6516 89
imp 6517 89
imp 260 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 1161 6526
all 6527
spec 1003 17 1678
spec 6528 5 6529
spec 6499 1 6530
mp 961 6531 1678
mp 1000 6471 6532
intro 6533
mp 6470 1678 6534
intro 6535
gen 6536
mp 1006 1678 6537
intro 6538
dne 6539
intro 6540
gen 6541
mp 6458 6467 6542
gen 6543
mp 1009 6453 6544
intro 6545
* 132 689
s 6547
+ 6548 1
= 6549 4896
imp 6550 89
all 6551
imp 6552 89
+ 4901 6547
= 17 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
imp 6561 89
imp 5441 6562
imp 6563 89
imp 6564 89
imp 260 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
* 307 261
s 6574
+ 6575 1
= 6576 3604
imp 6577 89
all 6578
imp 6579 89
+ 3609 6574
= 17 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 89
imp 5558 6589
imp 6590 89
imp 6591 89
imp 260 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
= 7 558
imp 6601 89
all 6602
imp 6603 89
* 1 558
+ 6605 5
= 689 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6604 6611
imp 6612 89
imp 6613 280
imp 3596 6614
all 6615
all 6616
imp 6617 89
imp 6588 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 704 280
imp 3642 6626
all 6627
all 6628
imp 6629 89
imp 5658 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
= 896 865
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 863 6643
imp 6644 89
imp 6645 280
imp 857 6646
all 6647
all 6648
imp 6649 89
imp 853 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
all 6658
all 6659
spec 888 5 1678
spec 6660 1 6661
spec 886 305 6662
spec 6638 4187 6663
* 689 281
s 6665
+ 6666 1
= 6667 3651
imp 6668 89
all 6669
imp 6670 89
+ 3656 6665
= 17 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6671 6677
imp 6678 89
imp 6679 89
imp 5646 6680
imp 6681 89
imp 6682 89
imp 260 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 3702 1523
all 6692
all 6693
* 261 896
s 6695
+ 6696 1
= 6697 3708
imp 6698 89
all 6699
imp 6700 89
+ 3713 6695
= 17 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6701 6707
imp 6708 89
imp 6709 89
imp 6694 6710
imp 6711 89
imp 6712 89
imp 260 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
= 117 253
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 251 6726
imp 6727 89
= 307 1289
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 1288 6733
imp 6734 89
imp 5828 6735
imp 3642 6736
all 6737
all 6738
= 117 6672
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6671 6744
imp 6745 89
imp 6746 89
imp 6739 6747
imp 6748 89
imp 6749 89
imp 6728 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
spec 6719 5 1678
spec 6753 1 1678
= 245 6301
imp 6758 89
all 6759
imp 6760 89
+ 6306 51
= 132 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6761 6767
imp 6768 89
= 411 962
imp 6770 89
all 6771
imp 6772 89
= 411 1328
imp 6774 89
all 6775
imp 6776 89
* 51 132
s 6778
= 7 6779
imp 6780 89
all 6781
imp 6782 89
* 1 6779
+ 6784 5
= 307 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
imp 6792 6296
imp 6777 6793
spec 6616 0 1678
spec 6794 51 6795
spec 415 307 1678
mp 6773 6796 6797
mp 6769 6798 1678
mp 260 1678 6799
= 5 261
imp 6801 89
* 285 307
s 6803
= 1134 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 1132
= 689 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
+ 285 1
= 6818 2080
imp 6819 89
all 6820
imp 6821 89
+ 5948 1
= 6823 2503
imp 6824 89
all 6825
imp 6826 89
* 5948 689
s 6828
= 7 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 5
= 261 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
* 5948 132
s 6843
= 7 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 5
= 307 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6842 6857
imp 6827 6858
* 1 281
imp 872 6613
imp 3702 6861
all 6862
spec 6863 6 1678
spec 6859 6860 6864
= 6823 6
imp 6866 89
all 6867
imp 6868 89
imp 6001 6869
spec 180 6 1678
spec 6870 261 6871
mp 1212 6872 1678
mp 6822 6865 6873
= 306 896
imp 6875 89
all 6876
imp 6877 89
* 305 689
s 6879
= 7 6880
imp 6881 89
all 6882
imp 6883 89
* 1 6880
+ 6885 5
= 261 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6884 6891
imp 6892 89
= 1284 6829
imp 6894 89
all 6895
imp 6896 89
+ 6834 1282
= 261 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6897 6903
imp 6904 89
imp 6893 6905
imp 6878 6906
* 285 261
s 6908
= 1510 6909
imp 6910 89
all 6911
imp 6912 89
* 1 6909
+ 6914 1508
= 281 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6913 6920
imp 6921 89
imp 872 6922
imp 2076 6923
all 6924
spec 6925 5 1678
spec 6907 1 6926
mp 1212 6927 1678
all 6863
imp 3761 906
all 6930
all 6931
= 306 2503
imp 6933 89
all 6934
imp 6935 89
imp 799 6893
imp 6936 6937
imp 6932 6938
s 1742
= 174 6940
imp 6941 89
all 6942
imp 6943 89
* 173 896
s 6945
= 7 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 5
= 1281 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
imp 6959 872
imp 6944 6960
all 6961
all 6962
imp 6613 872
imp 3702 6964
imp 6963 6965
all 6966
* 173 1281
s 6968
= 7 6969
imp 6970 89
all 6971
imp 6972 89
* 1 6969
+ 6974 5
= 1507 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6973 6980
imp 6981 89
imp 6982 905
imp 688 6983
all 6984
all 6985
imp 704 905
imp 913 6987
imp 6986 6988
all 6989
all 6990
* 173 1507
s 6992
= 7 6993
imp 6994 89
all 6995
imp 6996 89
* 1 6993
+ 6998 5
= 1742 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6997 7004
imp 7005 89
= 1281 697
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 695 7011
imp 7012 89
imp 7006 7013
imp 688 7014
all 7015
all 7016
= 281 818
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 816 7022
imp 7023 89
imp 7024 6959
imp 913 7025
imp 7017 7026
all 7027
all 7028
all 7029
* 173 1742
s 7031
= 7 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 5
= 2164 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
imp 7045 704
imp 688 7046
all 7047
all 7048
imp 920 6982
imp 913 7050
imp 7049 7051
all 7052
all 7053
all 7054
all 7055
= 2274 898
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 895 7061
imp 7062 89
imp 7063 704
imp 688 7064
all 7065
all 7066
= 1742 697
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 695 7072
imp 7073 89
imp 920 7074
imp 913 7075
imp 7067 7076
all 7077
all 7078
all 7079
all 7080
all 7081
spec 929 307 1678
spec 7082 132 7083
spec 7056 117 7084
spec 7030 17 7085
spec 6991 1328 7086
spec 6967 5 7087
spec 6939 1 7088
mp 6929 7089 1678
mp 3596 7090 1678
mp 280 7091 1678
mp 6613 6928 7092
mp 6817 6874 7093
intro 7094
= 25 281
imp 7096 89
all 7097
imp 7098 89
imp 1831 89
imp 7100 6001
imp 126 7101
spec 215 5 1678
spec 7102 261 7103
= 306 6
imp 7105 89
all 7106
imp 7107 89
imp 7108 126
spec 446 5 1678
spec 7109 261 7110
mp 3596 7111 1678
mp 7099 7104 7112
mp 6802 7113 1678
mp 1212 7095 7114
mp 1146 1678 7115
intro 7116
* 17 1281
s 7118
+ 7119 1
s 6
* 7121 132
s 7122
= 7120 7123
imp 7124 89
all 7125
imp 7126 89
* 1 7123
+ 7128 7118
= 307 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
subst 1851 5 261 1678 1853
* 3765 132
s 7138
= 1284 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 1282
= 307 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
* 2080 117
s 7153
= 7 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 5
= 132 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
= 3752 7154
imp 7168 89
all 7169
imp 7170 89
+ 7159 261
= 132 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7171 7177
imp 7178 89
+ 2080 1
* 2503 132
s 7181
= 7180 7182
imp 7183 89
all 7184
imp 7185 89
* 1 7182
+ 7187 281
= 307 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
= 7 7182
imp 7196 89
all 7197
imp 7198 89
+ 7187 5
= 307 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7199 7205
imp 7206 89
= 261 1
imp 7207 7208
imp 7195 7209
* 2560 307
s 7211
= 174 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 17
= 689 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
= 7 7212
imp 7226 89
all 7227
imp 7228 89
+ 7217 5
= 689 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7229 7235
imp 7236 89
imp 7237 109
imp 7225 7238
all 7239
= 174 6880
imp 7241 89
all 7242
imp 7243 89
+ 6885 17
= 261 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7244 7250
imp 7251 89
imp 6893 109
imp 7252 7253
all 7254
all 7255
= 281 639
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 637 7261
imp 7262 89
= 281 792
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 791 7268
imp 7269 89
imp 7270 109
imp 7263 7271
all 7272
all 7273
all 7274
spec 805 117 1678
spec 7275 17 7276
spec 7256 261 7277
spec 7240 689 7278
spec 7210 1 7279
* 2080 307
s 7281
= 3752 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 261
= 689 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
= 7180 2080
imp 7296 89
all 7297
imp 7298 89
+ 2503 1
= 7300 2503
imp 7301 89
all 7302
imp 7303 89
* 2503 689
s 7305
= 7 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 5
= 261 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
imp 7319 7207
imp 7304 7320
spec 6863 261 1678
spec 7321 689 7322
spec 97 1328 1678
mp 7299 7323 7324
mp 7295 7325 1678
mp 7179 7280 7326
= 174 602
imp 7328 89
all 7329
imp 7330 89
* 1 602
+ 7332 17
= 307 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7331 7338
imp 7339 89
subst 7340 5 261 1678 1678
mp 7167 7327 7341
subst 7152 689 1 7342 1678
subst 7136 261 5 7137 7343
mp 1146 1678 7344
intro 7345
mp 6802 7117 7346
intro 7347
dne 7348
intro 7349
intro 7350
gen 7351
gen 7352
mp 5558 1678 7353
mp 6588 7354 1678
intro 7355
mp 6591 6800 7356
intro 7357
mp 6594 6757 7358
intro 7359
mp 6755 6756 7360
intro 7361
intro 7362
mp 6617 1678 1678
intro 7364
intro 7365
mp 6619 1678 7366
intro 7367
dne 7368
mp 6617 7363 7369
intro 7370
mp 6588 1678 1678
intro 7372
intro 7373
mp 6619 1678 7374
intro 7375
dne 7376
mp 6588 7371 7377
intro 7378
mp 6620 7379 1678
mp 6721 1678 7380
intro 7381
gen 7382
mp 6622 1678 7383
intro 7384
dne 7385
mp 6691 1678 7386
intro 7387
gen 7388
mp 6625 6664 7389
intro 7390
dne 7391
intro 7392
mp 853 1678 1678
intro 7394
intro 7395
mp 951 1678 7396
intro 7397
dne 7398
mp 853 7393 7399
intro 7400
mp 949 1678 1678
intro 7402
intro 7403
mp 951 1678 7404
intro 7405
dne 7406
mp 949 7401 7407
intro 7408
mp 952 1678 1678
intro 7410
intro 7411
mp 954 1678 7412
intro 7413
dne 7414
mp 952 7409 7415
intro 7416
mp 954 1678 6246
intro 7418
dne 7419
mp 260 7417 7420
intro 7421
mp 955 7422 1678
mp 6600 1678 7423
intro 7424
gen 7425
mp 957 1678 7426
intro 7427
dne 7428
mp 6573 1678 7429
intro 7430
gen 7431
mp 960 1678 7432
intro 7433
dne 7434
intro 7435
gen 7436
gen 7437
gen 7438
mp 1004 6546 7439
intro 7440
* 305 261
s 7442
= 7 7443
imp 7444 89
all 7445
imp 7446 89
* 1 7443
+ 7448 5
= 281 7449
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7447 7454
imp 7455 89
imp 7456 89
all 7457
imp 905 89
all 7459
imp 7460 89
= 1281 273
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 271 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
all 7471
spec 513 689 1678
spec 7472 307 7473
spec 7461 5 7474
= 174 7443
imp 7476 89
all 7477
imp 7478 89
+ 7448 17
= 281 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7479 7485
imp 7486 89
* 737 281
s 7488
= 7 7489
imp 7490 89
all 7491
imp 7492 89
* 1 7489
+ 7494 5
= 896 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7493 7500
imp 7501 89
* 737 689
s 7503
= 174 7504
imp 7505 89
all 7506
imp 7507 89
* 1 7504
+ 7509 17
= 261 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7508 7515
imp 7516 89
= 7 7504
imp 7518 89
all 7519
imp 7520 89
+ 7509 5
= 261 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
imp 7529 109
imp 7517 7530
* 308 261
s 7532
= 174 7533
imp 7534 89
all 7535
imp 7536 89
* 1 7533
+ 7538 17
= 281 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7537 7544
imp 7545 89
= 7 7533
imp 7547 89
all 7548
imp 7549 89
+ 7538 5
= 281 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7550 7556
imp 7557 89
imp 7558 109
imp 7546 7559
all 7560
* 305 281
s 7562
= 174 7563
imp 7564 89
all 7565
imp 7566 89
* 1 7563
+ 7568 17
= 896 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7567 7574
imp 7575 89
= 7 7563
imp 7577 89
all 7578
imp 7579 89
+ 7568 5
= 896 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 7588 109
imp 7576 7589
all 7590
all 7591
= 1281 639
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 637 7597
imp 7598 89
= 1281 792
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 791 7604
imp 7605 89
imp 7606 109
imp 7599 7607
all 7608
all 7609
all 7610
spec 805 307 1678
spec 7611 132 7612
spec 7592 17 7613
spec 7561 1 7614
spec 7531 5 7615
= 306 132
imp 7617 89
all 7618
imp 7619 89
= 738 307
imp 7621 89
all 7622
imp 7623 89
imp 7502 7529
imp 7624 7625
imp 857 6960
all 7627
spec 7628 17 1678
spec 7626 1 7629
mp 7620 7630 1678
mp 7456 7631 1678
mp 5947 7616 7632
mp 6134 7633 1678
subst 7502 1 5 7634 1678
mp 7487 1678 7635
intro 7636
gen 7637
mp 7458 7475 7638
intro 7639
dne 7640
intro 7641
intro 7642
intro 7643
gen 7644
gen 7645
gen 7646
gen 7647
gen 7648
gen 7649
gen 7650
mp 930 7441 7651
intro 7652
imp 541 462
imp 424 7654
all 7655
+ 307 17
+ 7657 1
= 7658 5
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7656 7663
imp 7664 89
imp 7665 89
imp 424 7666
imp 7667 89
imp 7668 89
all 7669
+ 689 117
+ 7671 1
= 7672 5
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 465 7677
imp 7678 89
imp 7679 89
imp 424 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
spec 475 118 1678
spec 7685 5 7686
imp 905 280
imp 265 7688
all 7689
all 7690
imp 7691 89
imp 1113 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 872 825
imp 857 7701
all 7702
all 7703
imp 7704 89
all 7705
imp 2441 462
imp 424 7707
all 7708
= 1499 5
imp 7710 89
all 7711
imp 7712 89
imp 905 825
imp 265 7714
all 7715
all 7716
imp 7717 89
all 7718
imp 7719 89
imp 7713 7720
imp 7709 7721
imp 424 7722
imp 6959 825
imp 688 7724
all 7725
all 7726
imp 7727 89
all 7728
imp 7729 89
imp 2684 7730
imp 465 7731
imp 424 7732
all 7733
= 1507 697
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 695 7739
imp 7740 89
imp 7741 825
imp 688 7742
all 7743
all 7744
imp 7745 89
all 7746
imp 7747 89
imp 5997 7748
imp 465 7749
imp 424 7750
all 7751
all 7752
spec 838 132 1678
spec 7753 117 7754
spec 7734 17 7755
spec 7723 1 7756
mp 424 7757 1678
mp 7656 7758 1678
= 1376 7657
imp 7760 89
all 7761
imp 7762 89
= 1499 7671
imp 7764 89
all 7765
imp 7766 89
imp 7676 7713
imp 7767 7768
imp 113 2684
imp 2593 7770
all 7771
spec 130 132 1678
spec 7772 5195 7773
spec 7769 1 7774
= 5195 5195
spec 7761 5 1678
refl 5195
law 7778
mp 7776 7777 7779
intro 7780
mp 7763 7775 7781
mp 7662 7782 1678
mp 1936 7759 7783
= 3634 1217
imp 7785 89
all 7786
imp 7787 89
+ 1222 307
= 17 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7788 7794
imp 7795 89
imp 6959 280
imp 1212 7797
all 7798
all 7799
imp 7800 89
imp 7796 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
* 308 117
s 7810
= 738 7811
imp 7812 89
all 7813
imp 7814 89
* 1 7811
+ 7816 132
= 5 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
= 132 6606
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 6604 7829
imp 7830 89
= 117 6606
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 6604 7836
imp 7837 89
imp 7831 7838
imp 265 7839
all 7840
all 7841
imp 7842 89
imp 7824 7843
imp 7844 89
imp 7845 89
all 7846
imp 2441 593
imp 424 7848
all 7849
= 8 689
imp 7851 89
all 7852
imp 7853 89
imp 7854 674
imp 424 7855
all 7856
* 962 132
s 7858
= 174 7859
imp 7860 89
all 7861
imp 7862 89
* 1 7859
+ 7864 17
= 5 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7863 7870
imp 7871 89
= 307 697
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 695 7877
imp 7878 89
imp 7879 711
imp 1212 7880
all 7881
all 7882
imp 7883 89
imp 7872 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 458 7889
imp 7857 7890
imp 670 7891
imp 458 545
imp 424 7893
all 7894
= 5 6127
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 6126 7900
imp 7901 89
= 689 865
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 863 7907
imp 7908 89
= 117 865
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 863 7914
imp 7915 89
imp 7909 7916
imp 688 7917
all 7918
all 7919
imp 7920 89
imp 7902 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 541 7926
imp 7895 7927
imp 537 7928
all 7929
spec 727 1 1678
spec 726 5 7931
spec 7930 117 7932
spec 7892 17 7933
mp 420 7934 1678
mp 7850 7935 1678
= 7672 17
imp 7937 89
all 7938
imp 7939 89
= 118 7671
imp 7941 89
all 7942
imp 7943 89
+ 261 132
= 133 7945
imp 7946 89
all 7947
imp 7948 89
+ 7945 1
= 7950 5
imp 7951 89
all 7952
imp 7953 89
imp 7954 810
imp 7949 7955
spec 1939 7657 1940
spec 7956 5 7957
+ 17 307
= 7959 7657
spec 7942 307 1678
spec 5143 307 5144
mp 7960 7961 7962
intro 7963
mp 7944 7958 7964
mp 7940 7965 1678
mp 122 7936 7966
= 3694 1330
imp 7968 89
all 7969
imp 7970 89
+ 1335 689
= 17 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7971 7977
imp 7978 89
imp 6982 280
imp 1324 7980
all 7981
all 7982
imp 7983 89
imp 7979 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
spec 7990 1 1678
imp 905 7838
imp 265 7994
all 7995
all 7996
imp 7997 89
imp 7824 7998
imp 7999 89
spec 7804 17 1678
mp 7824 1678 1678
= 307 6886
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 6884 8007
imp 8008 89
= 132 6886
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 6884 8014
imp 8015 89
imp 8009 8016
imp 5993 8017
= 307 865
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 863 8023
imp 8024 89
imp 7909 8025
imp 1324 8026
all 8027
spec 8028 5 1678
spec 8018 1 8029
mp 265 8030 1678
* 305 896
s 8032
= 7 8033
imp 8034 89
all 8035
imp 8036 89
* 1 8033
+ 8038 5
= 1281 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8037 8044
imp 8045 89
imp 8046 8009
imp 5993 8047
imp 6982 7909
imp 1324 8049
all 8050
spec 8051 5 1678
spec 8048 1 8052
mp 265 8053 1678
mp 905 8054 1678
mp 7831 8031 8055
intro 8056
intro 8057
gen 8058
gen 8059
mp 7997 8002 8060
intro 8061
mp 8000 8001 8062
intro 8063
mp 7806 7993 8064
intro 8065
intro 8066
mp 7842 1678 1678
intro 8068
intro 8069
mp 7844 1678 8070
intro 8071
dne 8072
mp 7842 8067 8073
intro 8074
intro 8002
intro 8076
mp 7844 1678 8077
intro 8078
dne 8079
mp 7824 8075 8080
intro 8081
mp 7845 8082 1678
mp 7992 1678 8083
intro 8084
gen 8085
mp 7847 7967 8086
intro 8087
dne 8088
mp 7809 1678 8089
intro 8090
gen 8091
mp 7706 7784 8092
intro 8093
dne 8094
intro 8095
mp 7662 1678 1678
intro 8097
intro 8098
mp 7664 1678 8099
intro 8100
dne 8101
mp 7662 8096 8102
intro 8103
mp 7656 1678 1678
intro 8105
intro 8106
mp 7664 1678 8107
intro 8108
dne 8109
mp 7656 8104 8110
intro 8111
mp 7665 1678 1678
intro 8113
intro 8114
mp 7667 1678 8115
intro 8116
dne 8117
mp 7665 8112 8118
intro 8119
mp 424 1678 1678
intro 8121
intro 8122
mp 7667 1678 8123
intro 8124
dne 8125
mp 424 8120 8126
intro 8127
mp 7668 8128 1678
mp 7700 1678 8129
intro 8130
gen 8131
mp 7670 7687 8132
intro 8133
dne 8134
gen 8135
gen 8136
gen 8137
gen 8138
mp 889 7653 8139
intro 8140
= 174 132
imp 8142 89
all 8143
imp 8144 89
imp 872 7838
imp 8145 8146
all 8147
all 8148
imp 8149 89
all 8150
imp 8151 89
imp 458 8152
all 8153
= 25 17
imp 8155 89
all 8156
imp 8157 89
spec 8153 5 1678
spec 97 5 1678
mp 8158 8159 8160
intro 8161
= 174 737
imp 8163 89
all 8164
imp 8165 89
imp 8166 8146
all 8167
all 8168
imp 8169 89
all 8170
imp 8171 89
imp 600 8172
imp 8153 8173
all 8174
= 2 17
imp 8176 89
all 8177
imp 8178 89
imp 378 826
all 8180
all 8181
imp 8182 89
all 8183
imp 8184 89
imp 8179 8185
ind 8153
= 0 273
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 271 8192
imp 8193 89
imp 6613 8194
imp 378 8195
all 8196
all 8197
spec 8183 0 1678
= 174 17
imp 8200 89
all 8201
imp 8202 89
spec 186 5 1678
= 306 0
imp 8205 89
all 8206
imp 8207 89
imp 102 6001
imp 8208 8209
spec 6014 0 6015
spec 8210 5 8211
mp 378 8212 1678
spec 102 5 1678
mp 8179 8213 8214
mp 8203 8204 8215
intro 8216
dne 8217
intro 8218
intro 8219
gen 8220
gen 8221
mp 8198 8199 8222
intro 8223
intro 8224
mp 8186 8187 8225
mp 458 1678 1678
= 174 308
imp 8228 89
all 8229
imp 8230 89
imp 905 711
imp 8231 8232
all 8233
all 8234
imp 8235 89
all 8236
imp 8237 89
imp 6893 89
all 8239
imp 872 89
all 8241
imp 8242 89
= 896 273
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 271 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
all 8253
spec 513 307 1678
spec 8254 132 8255
spec 8243 5 8256
imp 6959 7916
imp 966 8258
all 8259
all 8260
imp 8261 89
all 8262
imp 8263 89
* 737 307
s 8265
= 174 8266
imp 8267 89
all 8268
imp 8269 89
* 1 8266
+ 8271 17
= 5 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8270 8277
imp 8278 89
imp 8025 7916
imp 857 8280
all 8281
all 8282
imp 8283 89
imp 8279 8284
imp 8285 89
imp 8286 89
all 8287
= 411 307
imp 8289 89
all 8290
imp 8291 89
imp 2441 2450
imp 424 8293
all 8294
* 308 689
s 8296
= 174 8297
imp 8298 89
all 8299
imp 8300 89
* 1 8297
+ 8302 17
= 5 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8301 8308
imp 8309 89
= 689 898
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 895 8315
imp 8316 89
= 117 898
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 895 8322
imp 8323 89
imp 8317 8324
imp 265 8325
all 8326
all 8327
imp 8328 89
imp 8310 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 2441 8334
imp 8295 8335
imp 8292 8336
= 411 689
imp 8338 89
all 8339
imp 8340 89
imp 458 2478
imp 424 8342
all 8343
= 5 7480
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 7479 8349
imp 8350 89
= 261 6952
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 6950 8356
imp 8357 89
= 117 6952
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 6950 8363
imp 8364 89
imp 8358 8365
imp 688 8366
all 8367
all 8368
imp 8369 89
imp 8351 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 7854 8375
imp 8344 8376
imp 8341 8377
all 8378
= 281 697
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 695 8384
imp 8385 89
imp 8386 711
imp 688 8387
all 8388
all 8389
imp 8390 89
imp 684 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 458 8396
imp 677 8397
imp 670 8398
all 8399
all 8400
spec 727 5 1678
spec 8401 117 8402
spec 8379 17 8403
spec 8337 1 8404
mp 537 8405 1678
= 8 261
imp 8407 89
all 8408
imp 8409 89
imp 8410 2450
imp 424 8411
spec 8412 1 1678
mp 424 8413 1678
= 133 689
imp 8415 89
all 8416
imp 8417 89
= 25 307
imp 8419 89
all 8420
imp 8421 89
imp 1936 113
imp 8422 8423
spec 130 1 1678
spec 129 117 8425
spec 8424 307 8426
mp 541 8427 1678
mp 8418 8428 1678
mp 7854 8414 8429
intro 8430
intro 8431
gen 8432
mp 548 8406 8433
= 1736 132
imp 8435 89
all 8436
imp 8437 89
imp 5997 113
imp 7099 8439
spec 129 689 8425
spec 8440 117 8441
* 737 261
s 8443
= 7 8444
imp 8445 89
all 8446
imp 8447 89
* 1 8444
+ 8449 5
= 281 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8448 8455
imp 8456 89
= 8 281
imp 8458 89
all 8459
imp 8460 89
imp 8457 8461
= 8 896
imp 8463 89
all 8464
imp 8465 89
imp 905 8466
all 8467
= 8 1281
imp 8469 89
all 8470
imp 8471 89
imp 7468 8472
all 8473
all 8474
spec 732 689 1678
spec 8475 307 8476
spec 8468 17 8477
spec 8462 1 8478
mp 6893 8479 1678
mp 8410 8442 8480
mp 8438 8481 1678
mp 541 8434 8482
imp 6982 8324
imp 4890 8484
all 8485
all 8486
imp 8487 89
all 8488
imp 8489 89
spec 8488 1 1678
= 5 307
imp 8492 89
= 306 261
imp 8494 89
all 8495
imp 8496 89
= 689 7581
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 7580 8502
imp 8503 89
= 132 7581
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 7580 8509
imp 8510 89
imp 8504 8511
imp 8497 8512
= 307 6952
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 6950 8518
imp 8519 89
imp 8358 8520
imp 1212 8521
all 8522
spec 8523 5 1678
spec 8513 1 8524
mp 857 8525 1678
* 305 1281
s 8527
= 7 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 5
= 1507 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
imp 8541 8504
imp 8497 8542
imp 7006 8358
imp 1212 8544
all 8545
spec 8546 5 1678
spec 8543 1 8547
mp 857 8548 1678
mp 6959 8549 1678
mp 8025 8526 8550
intro 8551
= 25 689
imp 8553 89
all 8554
imp 8555 89
spec 7102 307 7103
spec 7109 307 7110
mp 966 8558 1678
mp 8556 8557 8559
mp 8493 8560 1678
mp 857 8552 8561
mp 7916 1678 8562
intro 8563
* 6 281
s 8565
= 174 8566
imp 8567 89
all 8568
imp 8569 89
* 1 8566
+ 8571 17
= 132 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8570 8577
imp 8578 89
subst 1851 5 307 1678 1853
* 962 896
s 8581
= 7 8582
imp 8583 89
all 8584
imp 8585 89
* 1 8582
+ 8587 5
= 1281 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 8586 8593
imp 8594 89
* 1328 281
s 8596
= 7 8597
imp 8598 89
all 8599
imp 8600 89
* 1 8597
+ 8602 5
= 132 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8601 8608
imp 8609 89
= 738 8582
imp 8611 89
all 8612
imp 8613 89
+ 8587 132
= 1281 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8614 8620
imp 8621 89
* 1328 1281
s 8623
= 3634 8624
imp 8625 89
all 8626
imp 8627 89
* 1 8624
+ 8629 307
= 1507 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8628 8635
imp 8636 89
= 7 8624
imp 8638 89
all 8639
imp 8640 89
+ 8629 5
= 1507 8642
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 8641 8647
imp 8648 89
imp 8649 2442
imp 8637 8650
* 2080 1507
s 8652
= 174 8653
imp 8654 89
all 8655
imp 8656 89
* 1 8653
+ 8658 17
= 1742 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8657 8664
imp 8665 89
= 7 8653
imp 8667 89
all 8668
imp 8669 89
+ 8658 5
= 1742 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8670 8676
imp 8677 89
imp 8678 109
imp 8666 8679
all 8680
* 305 1742
s 8682
= 174 8683
imp 8684 89
all 8685
imp 8686 89
* 1 8683
+ 8688 17
= 2164 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8687 8694
imp 8695 89
= 7 8683
imp 8697 89
all 8698
imp 8699 89
+ 8688 5
= 2164 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8700 8706
imp 8707 89
imp 8708 109
imp 8696 8709
all 8710
all 8711
= 2274 639
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 637 8717
imp 8718 89
= 2274 792
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 791 8724
imp 8725 89
imp 8726 109
imp 8719 8727
all 8728
all 8729
all 8730
spec 805 896 1678
spec 8731 281 8732
spec 8712 307 8733
spec 8681 117 8734
spec 8651 1 8735
mp 8622 8736 1678
mp 8595 8737 1678
subst 8610 117 1 8738 1678
intro 8739
* 6 1281
s 8741
= 174 8742
imp 8743 89
all 8744
imp 8745 89
* 1 8742
+ 8747 17
= 1507 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8746 8753
imp 8754 89
= 1 689
refl 307
law 8757
subst 8756 307 5 8580 8758
subst 8755 5 307 8759 1678
mp 8595 8740 8760
subst 8579 307 5 8580 8761
mp 7916 1678 8762
intro 8763
mp 8493 8564 8764
intro 8765
dne 8766
intro 8767
intro 8768
gen 8769
gen 8770
mp 8261 8491 8771
intro 8772
intro 8773
mp 8283 1678 1678
intro 8775
intro 8776
mp 8285 1678 8777
intro 8778
dne 8779
mp 8283 8774 8780
intro 8781
mp 8279 1678 1678
intro 8783
intro 8784
mp 8285 1678 8785
intro 8786
dne 8787
mp 8279 8782 8788
intro 8789
mp 8286 8790 1678
mp 8490 1678 8791
intro 8792
gen 8793
mp 8288 8483 8794
intro 8795
dne 8796
mp 8264 1678 8797
intro 8798
gen 8799
mp 8240 8257 8800
intro 8801
dne 8802
mp 8238 1678 8803
intro 8804
gen 8805
mp 8151 8227 8806
intro 8807
dne 8808
intro 8809
= 25 173
imp 8811 89
all 8812
imp 8813 89
imp 191 113
imp 8814 8815
spec 129 198 8425
spec 8816 17 8817
spec 107 1 1678
mp 107 8818 8819
mp 600 8820 1678
mp 458 8810 8821
intro 8822
intro 8823
gen 8824
mp 8175 8226 8825
mp 8154 8162 8826
intro 8827
intro 8828
intro 8829
gen 8830
gen 8831
gen 8832
gen 8833
mp 839 8141 8834
intro 8835
+ 647 5
= 8837 307
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 791 8842
imp 8843 89
+ 647 17
= 8845 307
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 637 8850
imp 8851 89
= 306 8266
imp 8853 89
all 8854
imp 8855 89
* 8266 1
+ 8857 117
= 8858 689
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 8856 8863
imp 8864 89
= 7 8266
imp 8866 89
all 8867
imp 8868 89
+ 8857 5
= 8870 689
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8869 8875
imp 8876 89
imp 8877 1831
imp 8865 8878
* 8297 1
+ 8880 17
= 8881 261
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8301 8886
imp 8887 89
= 7 8297
imp 8889 89
all 8890
imp 8891 89
+ 8880 5
= 8893 261
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8892 8898
imp 8899 89
imp 8900 109
imp 8888 8901
all 8902
= 762 281
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 761 8908
imp 8909 89
= 482 281
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 480 8915
imp 8916 89
imp 8917 109
imp 8910 8918
all 8919
all 8920
spec 781 132 1678
spec 8921 266 8922
spec 8903 5 8923
spec 8879 1 8924
+ 8271 5
= 689 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8869 8931
imp 8932 89
imp 8933 8877
* 691 1
+ 8935 5
= 8936 261
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 695 8941
imp 8942 89
imp 704 8943
all 8944
= 281 273
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 271 8950
imp 8951 89
= 496 281
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 271 8957
imp 8958 89
imp 8952 8959
all 8960
all 8961
spec 786 132 1678
spec 8962 117 8963
spec 8945 17 8964
spec 8934 5 8965
mp 646 8966 1678
mp 8852 8925 8967
spec 8934 1 8965
mp 799 8969 1678
mp 8844 8968 8970
intro 8971
intro 8972
gen 8973
gen 8974
gen 8975
gen 8976
gen 8977
mp 806 8836 8978
intro 8979
mp 271 1678 1678
intro 8981
intro 8982
mp 279 1678 8983
intro 8984
dne 8985
mp 271 1678 8986
mp 277 1678 1678
intro 8988
intro 8989
mp 279 1678 8990
intro 8991
dne 8992
spec 8847 1 1678
* 605 5
+ 8995 17
= 8996 1
= 1 307
refl 132
law 8999
subst 8998 132 273 1678 9000
= 8996 42
= 647 638
spec 66 267 1678
spec 9003 1 9004
refl 496
law 9006
subst 9002 495 272 9005 9007
subst 8997 273 132 9001 9008
mp 497 8994 9009
intro 9010
mp 8849 1678 9011
intro 9012
gen 9013
mp 276 8993 9014
intro 9015
dne 9016
mp 500 8987 9017
intro 9018
intro 9019
gen 9020
gen 9021
gen 9022
gen 9023
mp 787 8980 9024
intro 9025
imp 748 89
all 9027
+ 743 17
= 744 9029
+ 1 132
= 9031 5142
= 132 117
imp 9032 9033
= 5121 13
= 307 5
imp 9035 9036
all 9037
spec 46 117 1678
spec 9038 17 9039
spec 9034 743 9040
+ 5805 132
= 9042 1
= 689 1
* 308 1
+ 9045 117
+ 5805 117
= 9046 9047
= 306 308
imp 9049 89
all 9050
imp 9051 89
= 738 962
imp 9053 89
all 9054
imp 9055 89
+ 309 117
= 9057 689
+ 9045 132
= 9059 689
imp 9060 209
imp 9058 9061
imp 9056 9062
= 3634 1328
imp 9064 89
all 9065
imp 9066 89
+ 1216 132
= 9068 261
* 962 1
+ 9070 307
= 9071 261
imp 9072 209
imp 9069 9073
imp 9067 9074
all 9075
= 3694 2080
imp 9077 89
all 9078
imp 9079 89
+ 1329 307
= 9081 281
* 1328 1
+ 9083 17
= 9084 281
imp 9085 209
imp 9082 9086
imp 9080 9087
all 9088
all 9089
= 738 2503
imp 9091 89
all 9092
imp 9093 89
+ 2081 117
= 9095 896
* 2080 1
+ 9097 17
= 9098 896
imp 9099 209
imp 9096 9100
imp 9094 9101
all 9102
all 9103
all 9104
= 744 1281
= 747 1281
imp 9107 209
imp 9106 9108
imp 742 9109
all 9110
all 9111
all 9112
all 9113
spec 756 307 1678
spec 9114 132 9115
spec 9105 17 9116
spec 9090 117 9117
spec 9076 1 9118
spec 9063 5 9119
mp 9052 9120 1678
mp 748 9121 1678
mp 745 9122 1678
mp 113 1835 9123
= 3634 962
imp 9125 89
all 9126
imp 9127 89
= 9042 689
= 9046 689
imp 9130 458
imp 9129 9131
imp 9128 9132
= 3694 1328
imp 9134 89
all 9135
imp 9136 89
+ 1216 307
= 9138 261
+ 9070 132
= 9140 261
imp 9141 209
imp 9139 9142
imp 9137 9143
all 9144
= 3752 2080
imp 9146 89
all 9147
imp 9148 89
+ 1329 689
= 9150 281
imp 9151 9086
imp 9149 9152
all 9153
all 9154
spec 9105 117 9116
spec 9155 17 9156
spec 9145 5 9157
spec 9133 1 9158
mp 742 9159 1678
mp 745 9160 1678
mp 748 9161 1678
mp 209 9124 9162
subst 1851 5 1 9163 1853
subst 1850 1 5 9164 1866
refl 9029
law 9166
subst 9048 5 1 9165 9167
= 1 9057
refl 747
law 9170
subst 9169 747 307 1678 9171
subst 9044 747 9029 9168 9172
subst 9043 307 9029 9173 1678
mp 9030 9041 9174
mp 5680 1678 9175
intro 9176
gen 9177
mp 9028 1678 9178
intro 9179
dne 9180
mp 37 1678 9181
intro 9182
gen 9183
mp 765 1678 9184
intro 9185
dne 9186
intro 9187
mp 773 1678 1678
intro 9189
intro 9190
mp 775 1678 9191
intro 9192
dne 9193
mp 773 9188 9194
intro 9195
mp 480 1678 1678
intro 9197
intro 9198
mp 775 1678 9199
intro 9200
dne 9201
mp 480 9196 9202
intro 9203
mp 776 9204 1678
intro 9205
mp 766 1678 1678
intro 9207
intro 9208
mp 768 1678 9209
intro 9210
dne 9211
mp 766 9206 9212
intro 9213
mp 761 1678 1678
intro 9215
intro 9216
mp 768 1678 9217
intro 9218
dne 9219
mp 761 9214 9220
intro 9221
mp 769 9222 1678
intro 9223
intro 9224
gen 9225
gen 9226
gen 9227
gen 9228
mp 782 9026 9229
intro 9230
s 9042
+ 9232 1
= 9233 9042
imp 9234 89
all 9235
imp 9236 89
spec 186 744 1678
+ 9057 1
= 9239 9042
imp 9240 89
all 9241
imp 9242 89
= 9233 9057
imp 9244 89
all 9245
imp 9246 89
+ 6172 307
s 9248
+ 9249 1
* 962 17
+ 9251 132
= 9250 9252
imp 9253 89
all 9254
imp 9255 89
+ 9252 1
= 9257 5
imp 9258 89
all 9259
imp 9260 89
= 9250 5
imp 9262 89
all 9263
imp 9264 89
imp 9261 9265
imp 9256 9266
* 1328 132
+ 9268 689
s 9269
+ 9270 1
= 9271 17
imp 9272 89
all 9273
imp 9274 89
= 9271 5
imp 9276 89
all 9277
imp 9278 89
imp 113 9279
imp 9275 9280
all 9281
s 744
spec 130 9283 1678
spec 9282 747 9284
spec 9267 744 9285
+ 5805 308
+ 9287 1
= 9288 9057
imp 9289 89
all 9290
imp 9291 89
= 9233 9287
imp 9293 89
all 9294
imp 9295 89
+ 6172 962
= 9250 9297
imp 9298 89
all 9299
imp 9300 89
+ 9297 1
= 9302 5
imp 9303 89
all 9304
imp 9305 89
imp 9306 9265
imp 9301 9307
+ 743 737
spec 9282 9309 9284
spec 9308 747 9310
+ 5805 737
+ 9312 1
= 9313 9287
imp 9314 89
all 9315
imp 9316 89
= 9233 9312
imp 9318 89
all 9319
imp 9320 89
+ 6172 308
= 9250 9322
imp 9323 89
all 9324
imp 9325 89
+ 9322 1
= 9327 5
imp 9328 89
all 9329
imp 9330 89
imp 9331 9265
imp 9326 9332
+ 743 305
spec 9282 9334 9284
spec 9333 9309 9335
= 9283 9334
= 9232 1
imp 9338 9265
spec 115 9283 1678
spec 9339 9334 9340
= 1 9312
addS 743 117
law 9343
refl 9334
law 9345
subst 9342 9334 9283 9344 9346
mp 9337 9341 9347
mp 9321 9336 9348
+ 5805 1
= 9350 5805
imp 9351 89
all 9352
imp 9353 89
+ 6172 1
= 9355 6172
imp 9356 89
all 9357
imp 9358 89
= 3634 5
imp 9360 89
all 9361
imp 9362 89
+ 6172 5
= 9327 9364
imp 9365 89
all 9366
imp 9367 89
imp 9363 9368
imp 9359 9369
+ 9268 1
= 9371 9268
imp 9372 89
all 9373
imp 9374 89
+ 9268 17
+ 9376 1
+ 9268 5
= 9377 9378
imp 9379 89
all 9380
imp 9381 89
imp 113 9382
imp 9375 9383
all 9384
+ 7281 1
= 9386 117
imp 9387 89
all 9388
imp 9389 89
+ 7281 17
+ 9391 1
= 9392 140
imp 9393 89
all 9394
imp 9395 89
imp 113 9396
imp 9390 9397
all 9398
all 9399
spec 149 743 1678
spec 9400 743 9401
spec 9385 305 9402
spec 9370 737 9403
spec 97 743 1678
mp 9354 9404 9405
mp 742 9406 1678
mp 9317 9349 9407
mp 9296 9311 9408
+ 309 1
= 9410 9057
imp 9411 89
all 9412
imp 9413 89
= 9288 309
imp 9415 89
all 9416
imp 9417 89
= 9302 9251
imp 9419 89
all 9420
imp 9421 89
+ 9251 1
= 9423 5
imp 9424 89
all 9425
imp 9426 89
imp 9427 9306
imp 9422 9428
+ 9268 1328
+ 9430 1
= 9431 17
imp 9432 89
all 9433
imp 9434 89
= 9431 5
imp 9436 89
all 9437
imp 9438 89
imp 113 9439
imp 9435 9440
all 9441
spec 130 9309 1678
spec 9442 746 9443
spec 9429 747 9444
* 308 173
+ 9446 1
= 9447 309
imp 9448 89
all 9449
imp 9450 89
= 9288 9446
imp 9452 89
all 9453
imp 9454 89
* 962 305
= 9302 9456
imp 9457 89
all 9458
imp 9459 89
+ 9456 1
= 9461 5
imp 9462 89
all 9463
imp 9464 89
imp 9465 9306
imp 9460 9466
* 737 6
spec 9442 9468 9443
spec 9467 746 9469
= 9309 9468
= 9287 1
imp 9472 9306
spec 115 9309 1678
spec 9473 9468 9474
= 1 9446
mulS 737 5
law 9477
refl 9468
law 9479
subst 9476 9468 9309 9478 9480
mp 9471 9475 9481
mp 9455 9470 9482
= 9461 1216
imp 9484 89
all 9485
imp 9486 89
imp 6001 9487
imp 6171 9488
= 3752 1328
imp 9490 89
all 9491
imp 9492 89
* 1328 17
+ 9494 1
= 9495 1329
imp 9496 89
all 9497
imp 9498 89
imp 113 9499
imp 9493 9500
all 9501
= 7180 117
imp 9503 89
all 9504
imp 9505 89
* 2080 17
+ 9507 1
= 9508 153
imp 9509 89
all 9510
imp 9511 89
imp 113 9512
imp 9506 9513
all 9514
all 9515
spec 162 737 1678
spec 9516 737 9517
spec 9502 6 9518
spec 9489 1 9519
mp 6167 9520 6205
mp 191 9521 1678
mp 9451 9483 9522
mp 9418 9445 9523
= 747 747
spec 9412 17 1678
mp 9525 9526 9171
intro 9527
mp 9414 9524 9528
mp 9292 9409 9529
mp 9247 9286 9530
= 747 744
= 9057 1
imp 9533 9261
spec 115 747 1678
spec 9534 744 9535
= 1 9042
refl 744
law 9538
subst 9537 744 307 1678 9539
subst 9533 307 744 9540 1678
mp 9532 9536 9541
mp 9243 9531 9542
mp 9237 9238 9543
intro 9544
imp 209 89
spec 735 1 1678
spec 734 5 9547
mp 9546 9548 1678
mp 191 9545 9549
intro 9550
dne 9551
intro 9552
intro 9553
intro 9554
gen 9555
gen 9556
gen 9557
gen 9558
gen 9559
gen 9560
mp 757 9231 9561
intro 9562
imp 1850 89
spec 215 1 1678
spec 214 5 9565
imp 466 458
spec 211 5 1678
spec 9567 1 9568
mp 205 9569 1678
mp 209 9566 9570
imp 1831 126
spec 115 5 1678
spec 9572 1 9573
subst 1850 1 5 1678 1866
mp 109 9574 9575
mp 113 1678 9576
intro 9577
mp 9564 9571 9578
intro 9579
gen 9580
gen 9581
mp 736 9563 9582
intro 9583
+ 5 272
= 9585 132
spec 8420 272 1678
* 5 605
+ 17 9588
= 9589 1
= 25 42
spec 15 5 1678
spec 9591 272 9592
subst 9590 273 132 9001 9593
mp 9586 9587 9594
intro 9595
mp 8422 1678 9596
intro 9597
gen 9598
mp 276 8993 9599
intro 9600
dne 9601
intro 9602
gen 9603
gen 9604
gen 9605
gen 9606
mp 733 9584 9607
intro 9608
= 7 132
imp 9610 89
all 9611
imp 9612 89
* 6 307
s 9614
* 9615 1
* 8266 17
s 9617
= 9616 9618
imp 9619 89
all 9620
imp 9621 89
imp 9613 9622
all 9623
imp 9624 89
all 9625
imp 209 545
imp 424 9627
all 9628
* 6 689
s 9630
* 9631 1
* 6880 17
s 9633
= 9632 9634
imp 9635 89
all 9636
imp 9637 89
imp 600 9638
all 9639
imp 9640 89
all 9641
imp 9642 89
imp 9629 9643
imp 537 9644
spec 619 17 1678
spec 9645 5 9646
mp 670 9647 1678
mp 677 9648 1678
+ 8271 117
= 5 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 8856 9655
imp 9656 89
imp 872 7916
imp 857 9658
all 9659
all 9660
imp 9661 89
imp 9657 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
s 8995
* 604 307
+ 9669 17
* 9668 9670
+ 307 9671
= 9672 639
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 637 9677
imp 9678 89
* 8297 117
s 9680
* 8296 261
+ 9682 132
* 9681 9683
+ 261 9684
= 9685 697
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 695 9690
imp 9691 89
imp 704 9692
imp 688 9693
all 9694
all 9695
imp 9696 89
imp 9679 9697
imp 9698 89
s 495
* 266 132
+ 9701 5
* 9700 9702
+ 132 9703
spec 9665 9704 1678
= 25 604
imp 9706 89
all 9707
imp 9708 89
imp 126 7108
spec 180 5 1678
spec 9710 266 9711
= 133 604
imp 9713 89
all 9714
imp 9715 89
imp 1936 126
imp 2804 9717
imp 113 810
imp 1361 9719
all 9720
spec 130 5 1678
spec 9721 117 9722
spec 9718 266 9723
mp 2437 9724 1678
+ 6778 1
= 9726 604
imp 9727 89
all 9728
imp 9729 89
= 133 6778
imp 9731 89
all 9732
imp 9733 89
* 51 307
= 1376 9735
imp 9736 89
all 9737
imp 9738 89
+ 9735 1
= 9740 5
imp 9741 89
all 9742
imp 9743 89
imp 9744 1936
imp 9739 9745
imp 113 7713
imp 2540 9747
all 9748
spec 130 117 1678
spec 9749 6300 9750
spec 9746 266 9751
= 117 6300
imp 2442 1936
spec 115 117 1678
spec 9754 6300 9755
= 1 6778
spec 56 117 1678
refl 6300
law 9759
subst 9757 6300 117 9758 9760
mp 9753 9756 9761
mp 9734 9752 9762
= 133 132
imp 9764 89
all 9765
imp 9766 89
= 411 305
imp 9768 89
all 9769
imp 9770 89
= 411 737
imp 9772 89
all 9773
imp 9774 89
= 9740 743
imp 9776 89
all 9777
imp 9778 89
imp 1936 9779
imp 9775 9780
= 411 308
imp 9782 89
all 9783
imp 9784 89
+ 2397 1
= 9786 309
imp 9787 89
all 9788
imp 9789 89
imp 113 9790
imp 9785 9791
all 9792
= 9786 153
imp 9794 89
all 9795
imp 9796 89
imp 113 9797
imp 670 9798
all 9799
all 9800
spec 162 51 1678
spec 9801 173 9802
spec 9793 117 9803
spec 9781 117 9804
spec 415 17 1678
mp 9771 9805 9806
spec 97 117 1678
mp 9767 9807 9808
mp 9730 9763 9809
mp 9716 9725 9810
mp 9709 9712 9811
mp 637 1678 9812
* 1 9702
+ 9814 132
* 9815 267
+ 9816 5
= 9704 9817
spec 9674 9815 1678
s 647
* 9820 9670
+ 307 9821
* 1 9670
+ 9823 307
* 9824 605
+ 9825 17
= 9822 9826
s 8857
* 8265 689
+ 9829 5
* 9828 9830
+ 689 9831
* 1 9830
+ 9833 689
* 9834 8266
+ 9835 5
= 9832 9836
all 9837
s 8880
* 8296 17
+ 9840 5
* 9839 9841
+ 17 9842
* 1 9841
+ 9844 17
* 9845 8297
+ 9846 5
= 9843 9847
all 9848
all 9849
spec 632 266 1678
spec 9850 132 9851
spec 9838 5 9852
spec 9827 1 9853
mp 9818 9819 9854
intro 9855
mp 9676 9813 9856
intro 9857
mp 9679 1678 9858
= 8935 9684
imp 9860 89
all 9861
imp 9862 89
* 7443 1
= 9864 5
imp 9865 89
all 9866
imp 9867 89
+ 281 5
= 9869 7480
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 7479 9874
imp 9875 89
imp 9868 9876
imp 7487 9877
+ 9829 117
* 9618 9879
= 174 7489
imp 9881 89
all 9882
imp 9883 89
+ 7494 17
= 896 9885
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 9884 9890
imp 9891 89
* 7489 1
= 9893 5
imp 9894 89
all 9895
imp 9896 89
+ 896 5
= 9898 9885
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9884 9903
imp 9904 89
imp 9897 9905
imp 9892 9906
all 9907
= 174 8033
imp 9909 89
all 9910
imp 9911 89
+ 8038 17
= 1281 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 9912 9918
imp 9919 89
* 8033 1
= 9921 5
imp 9922 89
all 9923
imp 9924 89
+ 1281 5
= 9926 9913
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 9912 9931
imp 9932 89
imp 9925 9933
imp 9920 9934
all 9935
all 9936
= 1507 639
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 637 9942
imp 9943 89
+ 1507 5
= 9945 639
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 637 9950
imp 9951 89
imp 651 9952
imp 9944 9953
all 9954
all 9955
all 9956
spec 665 689 1678
spec 9957 307 9958
spec 9937 5 9959
spec 9908 1 9960
spec 9878 9880 9961
mp 704 9962 1678
= 8935 9681
imp 9964 89
all 9965
imp 9966 89
* 962 261
s 9968
* 9969 132
s 9970
= 9864 9971
imp 9972 89
all 9973
imp 9974 89
* 9971 5
= 9864 9976
imp 9977 89
all 9978
imp 9979 89
imp 9975 9980
= 9893 17
imp 9982 89
all 9983
imp 9984 89
= 9893 69
imp 9986 89
all 9987
imp 9988 89
imp 9985 9989
all 9990
spec 443 9615 1678
spec 9991 9618 9992
spec 9981 9879 9993
= 7 689
imp 9995 89
all 9996
imp 9997 89
* 6 261
s 9999
* 10000 1
= 10001 9971
imp 10002 89
all 10003
imp 10004 89
imp 9998 10005
spec 10006 5 1678
mp 688 10007 1678
mp 9967 9994 10008
mp 9863 9963 10009
intro 10010
intro 10011
gen 10012
gen 10013
mp 9696 9859 10014
intro 10015
mp 9699 9705 10016
intro 10017
mp 9667 1678 10018
intro 10019
gen 10020
mp 9626 9649 10021
intro 10022
dne 10023
intro 10024
intro 10025
intro 10026
gen 10027
gen 10028
gen 10029
gen 10030
mp 728 9609 10031
intro 10032
mp 637 1678 1678
intro 10034
intro 10035
mp 645 1678 10036
intro 10037
dne 10038
mp 637 1678 10039
mp 643 1678 1678
intro 10041
intro 10042
mp 645 1678 10043
intro 10044
dne 10045
+ 689 17
= 10047 9650
imp 10048 89
all 10049
imp 10050 89
= 8857 17
imp 10052 89
all 10053
+ 261 117
+ 8302 132
= 10055 10056
imp 10057 89
all 10058
imp 10059 89
* 8 8266
+ 10061 117
= 10047 10062
spec 10058 8 1678
* 18 8297
+ 10065 132
= 5142 10066
* 5 8266
+ 10068 117
= 1 261
refl 689
law 10071
subst 10070 689 10069 1678 10072
* 17 8297
+ 10074 132
+ 10075 1
= 10076 10066
* 8297 5
= 1 10078
refl 8857
law 10080
subst 10079 8857 17 1678 10081
subst 5683 17 8857 10082 5691
+ 10075 10078
= 10084 1
* 1 4200
* 5 4200
+ 379 117
+ 10087 10088
+ 5 10089
+ 4191 10090
+ 10086 10091
+ 1 10092
= 1 10066
= 10066 1
+ 10087 379
+ 5 10096
+ 4191 10097
+ 10086 10098
+ 1 10099
+ 10100 117
* 307 689
* 5 10102
* 17 10102
+ 10104 5681
+ 17 10105
+ 1019 10106
+ 10103 10107
+ 5 10108
+ 10109 132
= 10110 1
+ 10099 117
+ 1 10112
+ 10108 132
+ 5 10114
= 10115 8
= 10114 1
+ 10098 117
+ 10086 10118
+ 10107 132
+ 10103 10120
+ 10103 1
= 10121 10122
= 10120 1
+ 10097 117
+ 4191 10125
+ 10106 132
+ 1019 10127
+ 1019 1
= 10128 10129
= 10127 1
+ 10096 117
+ 5 10132
+ 10105 132
+ 17 10134
= 10135 25
+ 10105 1
+ 5681 1
+ 10104 10138
= 10137 10139
* 689 261
* 117 10141
+ 10142 5
+ 10143 1
+ 10142 8
= 10144 10145
all 10146
spec 23 10087 1678
spec 10147 379 10148
spec 10140 117 10149
refl 10133
law 10151
subst 10136 10132 10089 10150 10152
+ 10106 1
+ 17 10137
= 10154 10155
+ 117 8
= 164 10157
all 10158
spec 23 5 1678
spec 10159 10096 10160
spec 10156 117 10161
subst 10131 10133 10090 10153 10162
refl 10126
law 10164
subst 10130 10125 10090 10163 10165
+ 10107 1
+ 1019 10154
= 10167 10168
+ 3518 5
+ 10170 1
+ 3518 8
= 10171 10172
all 10173
spec 23 4191 1678
spec 10174 10097 10175
spec 10169 117 10176
subst 10124 10126 10091 10166 10177
refl 10119
law 10179
subst 10123 10118 10091 10178 10180
+ 10108 1
+ 10103 10167
= 10182 10183
* 17 10141
+ 10185 5
+ 10186 1
+ 10185 8
= 10187 10188
all 10189
spec 23 10086 1678
spec 10190 10098 10191
spec 10184 117 10192
subst 10117 10119 10092 10181 10193
refl 10113
law 10195
subst 10116 10112 10092 10194 10196
+ 10109 1
+ 5 10182
= 10198 10199
spec 23 1 1678
spec 22 10099 10201
spec 10200 117 10202
subst 10111 10113 10093 10197 10203
= 10066 9031
= 10065 1
+ 4200 307
+ 51 10207
* 13 10208
+ 5 17
+ 10102 689
+ 51 10211
* 10210 10212
= 10213 1
+ 10086 4191
+ 1 10215
+ 10216 10097
+ 10103 1019
+ 5 10218
+ 10219 10106
= 10220 1
+ 10215 10097
+ 1 10222
+ 10218 10106
+ 5 10224
= 10225 8
+ 10218 1
+ 10103 10129
= 10227 10228
spec 10190 4191 10191
spec 10229 10097 10230
refl 10223
law 10232
subst 10226 10222 10099 10231 10233
+ 10219 1
+ 5 10227
= 10235 10236
spec 22 10215 10201
spec 10237 10097 10238
subst 10221 10223 10100 10234 10239
* 1 10208
* 5 10208
+ 10241 10242
* 5 10212
* 17 10212
+ 10244 10245
= 10246 1
+ 10216 10242
+ 10219 10245
= 10249 10235
= 10245 1
* 5 51
* 5 10207
+ 10252 10253
* 17 51
* 17 10211
+ 10255 10256
= 10257 1
+ 5 10253
+ 17 10256
= 10260 25
+ 10102 1
* 17 10262
+ 10104 70
= 10263 10264
* 117 8
+ 153 348
= 10266 10267
all 10268
spec 74 5 1678
spec 10269 4200 10270
spec 10265 307 10271
refl 10259
law 10273
subst 10261 10253 10096 10272 10274
+ 1 10256
= 10257 10276
refl 10254
law 10278
subst 10277 10252 5 4836 10279
subst 10258 10259 10097 10275 10280
* 17 411
+ 10255 70
= 10282 10283
spec 10269 51 10270
spec 10284 10207 10285
subst 10251 10254 10097 10281 10286
refl 10248
law 10288
subst 10250 10242 10097 10287 10289
+ 1 10245
= 10246 10291
= 10244 1
* 1 10207
+ 52 10294
* 5 10211
+ 10252 10296
= 10297 1
+ 1 10294
+ 5 10296
= 10300 8
* 5 10262
+ 10103 59
= 10302 10303
spec 74 1 1678
spec 73 4200 10305
spec 10304 307 10306
refl 10299
law 10308
subst 10301 10294 10215 10307 10309
+ 1 10296
= 10297 10311
spec 53 1 1678
refl 10295
law 10314
subst 10312 52 1 10313 10315
subst 10298 10299 10216 10310 10316
* 5 411
+ 10252 59
= 10318 10319
spec 73 51 10305
spec 10320 10207 10321
subst 10293 10295 10216 10317 10322
refl 10243
law 10324
subst 10292 10241 10216 10323 10325
subst 10247 10248 10217 10290 10326
* 10210 1
+ 59 70
= 10328 10329
spec 80 1 1678
spec 79 5 10331
spec 10330 10208 10332
subst 10214 10243 10217 10327 10333
subst 10214 10217 10100 10240 10334
* 13 8266
* 10210 8297
= 10337 10328
= 8297 1
+ 10207 51
+ 10211 51
= 10341 1
+ 51 307
+ 4200 10343
+ 10102 411
+ 51 10262
= 10345 10346
+ 10141 8
+ 10141 1
+ 5 10349
= 10348 10350
all 10351
spec 34 4200 1678
spec 10352 51 10353
spec 10347 307 10354
+ 4200 5185
+ 689 51
+ 10102 10357
= 10358 10262
+ 1 689
= 1499 10360
spec 15 307 1678
spec 10361 51 10362
refl 10356
law 10364
subst 10359 5185 10343 10363 10365
+ 10211 1
+ 10102 1499
= 10367 10368
+ 10141 5
+ 10370 1
= 10371 10348
all 10372
spec 23 4200 1678
spec 10373 307 10374
spec 10369 51 10375
subst 10342 10356 10344 10366 10376
subst 10342 10344 10208 10355 10377
s 10207
= 1 10341
+ 10207 0
s 10381
+ 10211 0
s 10383
= 10384 198
add0 10207
law 10386
refl 10382
law 10388
subst 10385 10381 10207 10387 10389
addS 10207 0
law 10391
subst 10342 10382 10379 10390 10392
refl 10340
law 10394
subst 10380 10340 10379 10393 10395
= 8297 198
= 8296 1
* 5171 307
* 10343 689
= 10400 1
+ 307 4200
spec 10361 4200 10362
+ 9735 4200
* 51 689
+ 10405 10102
+ 1 10102
= 10406 10407
spec 56 307 1678
refl 10404
law 10410
subst 10408 9735 307 10409 10411
* 10343 1
+ 55 1315
= 10413 10414
+ 51 5
* 10416 1
+ 55 59
= 10417 10418
all 10419
spec 80 51 1678
spec 10420 132 10421
spec 10415 307 10422
subst 10401 10404 10402 10412 10423
subst 10401 10402 10207 10403 10424
= 8296 4922
= 308 1
= 1 5185
= 5185 1
+ 132 0
s 10430
= 4761 198
add0 132
law 10433
refl 10431
law 10435
subst 10432 10430 132 10434 10436
addS 132 0
law 10438
subst 10429 10431 737 10437 10439
refl 5183
law 10441
subst 10428 5183 737 10440 10442
subst 10427 5183 5171 5188 10443
refl 8265
law 10445
subst 10426 737 5171 10444 10446
subst 10398 10399 10207 10425 10447
refl 8266
law 10449
subst 10397 8265 10207 10448 10450
subst 10339 10379 10340 10396 10451
subst 10339 10340 10208 10378 10452
refl 10336
law 10454
subst 10338 8266 10208 10453 10455
= 10065 8302
spec 9591 1 9592
refl 10061
law 10459
subst 10457 8 13 10458 10460
subst 10206 10336 10209 10456 10461
subst 10206 10209 10100 10335 10462
refl 10062
law 10464
subst 10205 10061 10100 10463 10465
subst 10095 10101 10093 10204 10466
subst 10094 10062 10093 10467 10465
+ 10090 10216
+ 5681 132
+ 10104 10470
+ 17 10471
+ 10472 10219
= 10473 1
+ 4191 10089
+ 10086 10475
+ 1 10476
+ 5 10477
+ 1019 10471
+ 10103 10479
+ 5 10480
+ 17 10481
= 10482 1
+ 5 10476
+ 1 10484
+ 17 10480
+ 5 10486
= 10487 8
= 10486 1
+ 5 10475
+ 10086 10490
+ 17 10479
+ 10103 10492
= 10493 10122
+ 17 10129
+ 1019 25
= 10495 10496
+ 5 118
= 10157 10498
all 10499
spec 34 5 1678
spec 10500 4191 10501
spec 10497 10089 10502
refl 10491
law 10504
subst 10494 10490 10091 10503 10505
+ 17 10122
+ 10103 25
= 10507 10508
spec 10500 10086 10501
spec 10509 10475 10510
subst 10489 10491 10092 10506 10511
refl 10485
law 10513
subst 10488 10484 10092 10512 10514
spec 10500 1 10501
spec 32 10476 10516
subst 10483 10485 10093 10515 10517
+ 10089 10216
+ 5 10519
+ 10471 10219
+ 17 10521
= 10522 25
= 10521 1
+ 4191 10088
+ 10086 10525
+ 1 10526
+ 10087 10527
+ 1019 10470
+ 10103 10529
+ 5 10530
+ 10104 10531
= 10532 1
+ 10087 10526
+ 1 10534
+ 10104 10530
+ 5 10536
= 10537 8
= 10536 1
+ 10087 10525
+ 10086 10540
+ 10104 10529
+ 10103 10542
= 10543 10122
+ 10104 10129
+ 10104 1
+ 1019 10546
= 10545 10547
+ 10142 1
+ 5 10549
= 10145 10550
all 10551
spec 34 10087 1678
spec 10552 4191 10553
spec 10548 10088 10554
refl 10541
law 10556
subst 10544 10540 10475 10555 10557
+ 10104 10122
+ 10103 10546
= 10559 10560
spec 10552 10086 10553
spec 10561 10525 10562
subst 10539 10541 10476 10558 10563
refl 10535
law 10565
subst 10538 10534 10476 10564 10566
+ 10104 8
+ 5 10546
= 10568 10569
spec 10552 1 10553
spec 10570 10526 10571
subst 10533 10535 10477 10567 10572
+ 10088 10216
+ 10087 10574
+ 10470 10219
+ 10104 10576
= 10577 10546
= 10576 1
+ 4191 117
+ 10086 10580
+ 1 10581
+ 379 10582
+ 1019 132
+ 10103 10584
+ 5 10585
+ 5681 10586
= 10587 1
+ 379 10581
+ 1 10589
+ 5681 10585
+ 5 10591
= 10592 8
= 10591 1
+ 379 10580
+ 10086 10595
+ 5681 10584
+ 10103 10597
= 10598 10122
+ 5681 10129
+ 1019 10138
= 10600 10601
+ 6500 8
+ 6500 1
+ 5 10604
= 10603 10605
all 10606
spec 34 379 1678
spec 10607 4191 10608
spec 10602 117 10609
refl 10596
law 10611
subst 10599 10595 10525 10610 10612
+ 5681 10122
+ 10103 10138
= 10614 10615
spec 10607 10086 10608
spec 10616 10580 10617
subst 10594 10596 10526 10613 10618
refl 10590
law 10620
subst 10593 10589 10526 10619 10621
+ 5681 8
+ 5 10138
= 10623 10624
spec 10607 1 10608
spec 10625 10581 10626
subst 10588 10590 10527 10622 10627
+ 117 10216
+ 379 10629
+ 132 10219
+ 5681 10631
= 10632 10138
= 10631 1
+ 117 10215
+ 1 10635
+ 132 10218
+ 5 10637
= 10638 8
= 10637 1
+ 117 4191
+ 10086 10641
+ 132 1019
+ 10103 10643
= 10644 10122
= 133 9031
spec 15 117 1678
spec 10646 4191 10647
refl 10642
law 10649
subst 10645 10641 10580 10648 10650
+ 132 10122
+ 10103 133
= 10652 10653
+ 307 8
+ 5 1376
= 10655 10656
all 10657
spec 34 117 1678
spec 10658 10086 10659
spec 10654 4191 10660
subst 10640 10642 10581 10651 10661
refl 10636
law 10663
subst 10639 10635 10581 10662 10664
spec 10658 1 10659
spec 5178 10215 10666
subst 10634 10636 10582 10665 10667
refl 10630
law 10669
subst 10633 10629 10582 10668 10670
+ 10470 1
+ 5681 133
= 10672 10673
+ 6500 5
+ 10675 1
= 10676 10603
all 10677
spec 23 379 1678
spec 10678 117 10679
spec 10674 10216 10680
subst 10579 10630 10583 10671 10681
subst 10579 10583 10527 10628 10682
refl 10575
law 10684
subst 10578 10574 10527 10683 10685
+ 10471 1
+ 10104 10672
= 10687 10688
spec 10147 10088 10148
spec 10689 10216 10690
subst 10524 10575 10528 10686 10691
subst 10524 10528 10477 10573 10692
refl 10520
law 10694
subst 10523 10519 10477 10693 10695
+ 10472 1
+ 17 10687
= 10697 10698
spec 10159 10089 10160
spec 10699 10216 10700
subst 10474 10520 10478 10696 10701
subst 10474 10478 10093 10518 10702
+ 10090 8857
+ 10472 10078
= 10705 10697
= 10078 1
* 10208 1
* 10212 5
= 10709 1
* 10207 1
+ 55 10711
* 10211 5
+ 246 10713
= 10714 1
+ 1 10711
+ 5 10713
= 10717 8
= 10713 1
+ 4250 1315
* 10102 5
+ 10721 6423
= 10722 1
+ 10086 1315
+ 10103 6423
= 10725 10122
= 1550 4922
spec 66 307 1678
spec 10727 1 10728
refl 10724
law 10730
subst 10726 1315 4191 10729 10731
+ 1 6423
= 10722 10733
= 10721 1
* 132 4191
* 307 1019
= 10737 1
* 3004 307
* 379 1
* 5 1315
= 10740 10741
spec 85 132 5052
spec 10742 307 10743
* 1459 307
* 4231 689
= 10746 4922
spec 4192 1 4193
refl 10745
law 10749
subst 10747 1459 3004 10748 10750
= 1 10746
spec 6427 1 6428
spec 4234 307 10753
subst 10752 10745 10736 10754 10750
subst 10738 10745 10739 10751 10755
subst 10738 10739 10086 10744 10756
* 307 6423
= 10758 1315
refl 4251
law 10760
subst 10759 1315 4191 10729 10761
* 10102 1
* 307 1550
= 10763 10764
spec 6427 307 6428
spec 10765 1 10766
subst 10735 4251 10736 10762 10767
subst 10735 10736 10086 10757 10768
refl 10720
law 10770
subst 10734 4250 10086 10769 10771
subst 10723 10724 10215 10732 10772
* 10211 1
+ 10763 1550
= 10774 10775
* 10370 1
* 10141 1
+ 10778 59
= 10777 10779
all 10780
spec 80 4200 1678
spec 10781 307 10782
spec 10776 1 10783
subst 10719 10720 10215 10773 10784
refl 10716
law 10786
subst 10718 10711 10215 10785 10787
+ 1 10713
= 10714 10789
spec 56 1 1678
refl 10712
law 10792
subst 10790 55 1 10791 10793
subst 10715 10716 10216 10788 10794
* 10212 1
+ 55 10774
= 10796 10797
spec 10420 10207 10421
spec 10798 1 10799
subst 10710 10712 10216 10795 10800
= 10078 64
subst 10802 8266 10208 10453 10081
subst 10707 10708 10216 10801 10803
refl 10704
law 10805
subst 10706 8857 10216 10804 10806
+ 1 10078
= 10084 10808
= 10075 1
= 10075 9031
= 10074 1
= 10074 70
refl 10068
law 10814
subst 10813 8266 10208 10453 10815
subst 10812 10242 10097 10287 10816
refl 10069
law 10818
subst 10811 10068 10097 10817 10819
subst 10810 10125 10090 10163 10820
+ 10069 8857
refl 10822
law 10823
subst 10809 10069 10090 10821 10824
subst 10085 10704 10469 10807 10825
subst 10085 10469 10093 10703 10826
subst 10085 10093 10062 10468 10827
subst 10077 8857 17 10083 10828
subst 10067 10069 689 10073 10829
mp 10063 10064 10830
intro 10831
mp 10060 1678 10832
intro 10833
gen 10834
mp 10054 1678 10835
intro 10836
dne 10837
mp 10051 1678 10838
intro 10839
gen 10840
mp 642 10046 10841
intro 10842
dne 10843
mp 656 10040 10844
intro 10845
intro 10846
intro 10847
gen 10848
gen 10849
gen 10850
gen 10851
gen 10852
mp 666 10033 10853
intro 10854
+ 4185 17
* 840 10856
+ 117 10857
= 10858 1
* 1 4208
* 1 3524
* 117 117
* 17 10862
* 1 10863
+ 17 3524
+ 5 10865
+ 10864 10866
+ 10861 10867
+ 10860 10868
+ 64 10869
* 5 10856
+ 10871 117
* 10872 737
+ 10873 17
= 1 10874
= 10874 1
+ 10864 10865
+ 10861 10877
+ 10860 10878
+ 64 10879
+ 10880 5
* 5 4187
* 132 132
* 117 10883
* 5 10884
+ 117 4196
+ 10885 10886
+ 4197 10887
+ 10882 10888
+ 3291 10889
+ 10890 17
= 10891 1
+ 10879 5
+ 64 10893
+ 10889 17
+ 3291 10895
+ 3291 1
= 10896 10897
= 10895 1
+ 10878 5
+ 10860 10900
+ 10888 17
+ 10882 10902
+ 10882 1
= 10903 10904
= 10902 1
+ 10877 5
+ 10861 10907
+ 10887 17
+ 4197 10909
+ 4197 1
= 10910 10911
= 10909 1
+ 10865 5
+ 10864 10914
+ 10886 17
+ 10885 10916
+ 10885 1
= 10917 10918
= 10916 1
+ 5 3524
+ 17 10921
+ 117 25
+ 17 118
= 10923 10924
spec 5179 5 5180
spec 10925 3524 10926
+ 3524 5
+ 17 10928
+ 4196 17
+ 117 10930
= 10931 118
+ 4196 1
+ 1 4196
= 10933 10934
spec 15 3524 1678
spec 10935 5 10936
refl 10929
law 10938
subst 10932 10928 10921 10937 10939
+ 10886 1
+ 117 10933
= 10941 10942
spec 5198 3524 5199
spec 10943 5 10944
subst 10920 10929 10922 10940 10945
subst 10920 10922 10866 10927 10946
refl 10915
law 10948
subst 10919 10914 10866 10947 10949
+ 10887 1
+ 10885 10941
= 10951 10952
* 307 307
* 132 10954
* 17 10955
+ 10956 5
+ 10957 1
+ 10956 8
= 10958 10959
all 10960
spec 23 10864 1678
spec 10961 10865 10962
spec 10953 5 10963
subst 10913 10915 10867 10950 10964
refl 10908
law 10966
subst 10912 10907 10867 10965 10967
+ 10888 1
+ 4197 10951
= 10969 10970
* 17 4200
+ 10972 5
+ 10973 1
+ 10972 8
= 10974 10975
all 10976
spec 23 10861 1678
spec 10977 10877 10978
spec 10971 5 10979
subst 10906 10908 10868 10968 10980
refl 10901
law 10982
subst 10905 10900 10868 10981 10983
+ 10889 1
+ 10882 10969
= 10985 10986
* 17 970
+ 10988 5
+ 10989 1
+ 10988 8
= 10990 10991
all 10992
spec 23 10860 1678
spec 10993 10878 10994
spec 10987 5 10995
subst 10899 10901 10869 10984 10996
refl 10894
law 10998
subst 10898 10893 10869 10997 10999
+ 10890 1
+ 3291 10985
= 11001 11002
+ 10928 1
+ 3524 8
= 11004 11005
all 11006
spec 23 64 1678
spec 11007 10879 11008
spec 11003 5 11009
subst 10892 10894 10870 11000 11010
= 10874 42
= 10873 1
+ 10861 17
+ 64 11014
* 11015 5115
+ 4197 117
+ 3291 11017
* 11018 5171
= 11019 1
+ 64 10860
+ 11021 10878
+ 3291 10882
+ 11023 1
+ 3291 10904
= 11024 11025
spec 11007 10860 11008
spec 11026 10878 11027
* 64 5115
* 11014 5115
+ 11029 11030
* 3291 5171
* 11017 5171
+ 11032 11033
= 11034 1
+ 11021 11030
+ 11023 11033
= 11037 11024
= 11033 1
+ 10861 10864
+ 11040 10865
+ 4197 10885
+ 11042 1
+ 4197 10918
= 11043 11044
spec 10977 10864 10978
spec 11045 10865 11046
* 10861 5115
* 17 5115
+ 11048 11049
* 4197 5171
* 117 5171
+ 11051 11052
= 11053 1
+ 11040 11049
+ 11042 11052
= 11056 11043
= 11052 1
+ 10255 3524
* 117 51
+ 11060 4196
= 11061 10934
spec 53 17 1678
refl 11059
law 11064
subst 11062 10255 17 11063 11065
* 117 411
+ 11060 348
= 11067 11068
* 132 8
+ 1943 1459
= 11070 11071
all 11072
spec 74 17 1678
spec 11073 51 11074
spec 11069 117 11075
subst 11058 11059 10865 11066 11076
refl 11055
law 11078
subst 11057 11049 10865 11077 11079
+ 1 11052
= 11053 11081
= 11051 1
* 10861 51
* 10861 117
+ 11084 11085
* 4197 51
* 4197 132
+ 11087 11088
= 11089 1
+ 10861 11085
+ 4197 11088
= 11092 10911
= 11088 1
* 3524 117
* 1 11095
* 4196 132
* 5 11097
= 11098 59
* 4196 1
* 117 1459
= 11100 11101
all 5063
spec 86 17 1678
spec 11103 117 11104
spec 11102 117 11105
refl 11096
law 11107
subst 11099 11095 10863 11106 11108
* 4197 1
* 5 11100
= 11110 11111
spec 85 3524 5052
spec 11112 117 11113
subst 11094 11096 10864 11109 11114
refl 11091
law 11116
subst 11093 11085 10864 11115 11117
+ 1 11088
= 11089 11119
spec 53 10861 1678
refl 11086
law 11122
subst 11120 11084 10861 11121 11123
subst 11090 11091 11040 11118 11124
* 4197 411
+ 11087 11110
= 11126 11127
* 10972 8
* 10972 5
* 10972 1
+ 11130 11131
= 11129 11132
all 11133
spec 74 10861 1678
spec 11134 51 11135
spec 11128 117 11136
subst 11083 11086 11040 11125 11137
refl 11050
law 11139
subst 11082 11048 11040 11138 11140
subst 11054 11055 11041 11080 11141
* 11017 1
+ 11110 348
= 11143 11144
* 10973 1
+ 11131 59
= 11146 11147
all 11148
spec 80 10861 1678
spec 11149 17 11150
spec 11145 5115 11151
subst 11039 11050 11041 11142 11152
subst 11039 11041 10878 11047 11153
refl 11036
law 11155
subst 11038 11030 10878 11154 11156
+ 1 11033
= 11034 11158
= 11032 1
* 64 51
* 64 117
+ 11161 11162
* 3291 51
* 3291 132
+ 11164 11165
= 11166 1
+ 64 11162
+ 3291 11165
= 11169 10897
* 3291 1
* 5 70
= 11171 11172
spec 85 5 5052
spec 11173 117 11174
refl 11168
law 11176
subst 11170 11162 10860 11175 11177
+ 1 11165
= 11166 11179
spec 53 64 1678
refl 11163
law 11182
subst 11180 11161 64 11181 11183
subst 11167 11168 11021 11178 11184
* 3291 411
+ 11164 11171
= 11186 11187
* 3524 8
* 3524 5
* 3524 1
+ 11190 11191
= 11189 11192
all 11193
spec 74 64 1678
spec 11194 51 11195
spec 11188 117 11196
subst 11160 11163 11021 11185 11197
refl 11031
law 11199
subst 11159 11029 11021 11198 11200
subst 11035 11036 11022 11157 11201
* 11018 1
+ 11171 11143
= 11203 11204
* 10928 1
+ 11191 59
= 11206 11207
all 11208
spec 80 64 1678
spec 11209 11014 11210
spec 11205 5115 11211
subst 11020 11031 11022 11202 11212
subst 11020 11022 10880 11028 11213
* 11015 305
* 11018 737
= 11216 11203
= 737 1
spec 10646 51 10647
= 1 5183
= 5183 1
= 10431 198
add0 117
law 11223
refl 5150
law 11225
subst 11222 4869 117 11224 11226
addS 117 0
law 11228
subst 11221 5150 305 11227 11229
refl 5146
law 11231
subst 11220 5146 305 11230 11232
subst 11218 5146 5115 11219 11233
refl 11215
law 11235
subst 11217 305 5115 11234 11236
* 1 737
= 10873 11238
= 10872 1
+ 64 10861
+ 11241 17
+ 3291 4197
+ 11243 1
+ 3291 10911
= 11244 11245
spec 11007 10861 11008
spec 11246 17 11247
= 10872 5142
= 10871 1
* 1 10921
* 5 25
+ 3291 59
= 11252 11253
spec 73 5 10305
spec 11254 3524 11255
= 10871 59
= 10856 1
= 10856 42
spec 4222 17 4223
refl 622
law 11261
subst 11259 526 3524 11260 11262
subst 11258 10928 10921 10937 11263
refl 625
law 11265
subst 11257 622 10921 11264 11266
subst 11250 11251 11241 11256 11267
refl 626
law 11269
subst 11249 625 11241 11268 11270
subst 11240 11242 11015 11248 11271
refl 627
law 11273
subst 11239 626 11015 11272 11274
subst 11013 11215 11016 11237 11275
subst 11013 11016 10880 11214 11276
refl 628
law 11278
subst 11012 627 10880 11277 11279
subst 10876 10881 10870 11011 11280
subst 10875 628 10870 11281 11279
+ 10864 10921
+ 10861 11283
+ 10860 11284
+ 64 11285
+ 17 11286
+ 17 4196
+ 10885 11288
+ 4197 11289
+ 10882 11290
+ 3291 11291
+ 117 11292
= 11293 1
+ 17 11285
+ 64 11295
+ 117 11291
+ 3291 11297
= 11298 10897
= 11297 1
+ 17 11284
+ 10860 11301
+ 117 11290
+ 10882 11303
= 11304 10904
= 11303 1
+ 17 11283
+ 10861 11307
+ 117 11289
+ 4197 11309
= 11310 10911
= 11309 1
+ 10864 10922
+ 117 11288
+ 10885 11314
= 11315 10918
refl 11313
law 11317
subst 11316 10922 10866 10927 11318
+ 117 10918
+ 10885 118
= 11320 11321
spec 5179 10864 5180
spec 11322 10921 11323
subst 11312 11313 10867 11319 11324
refl 11308
law 11326
subst 11311 11307 10867 11325 11327
+ 117 10911
+ 4197 118
= 11329 11330
spec 5179 10861 5180
spec 11331 11283 11332
subst 11306 11308 10868 11328 11333
refl 11302
law 11335
subst 11305 11301 10868 11334 11336
+ 117 10904
+ 10882 118
= 11338 11339
spec 5179 10860 5180
spec 11340 11284 11341
subst 11300 11302 10869 11337 11342
refl 11296
law 11344
subst 11299 11295 10869 11343 11345
+ 117 10897
+ 3291 118
= 11347 11348
spec 5179 64 5180
spec 11349 11285 11350
subst 11294 11296 10870 11346 11351
= 10858 118
= 10857 1
+ 1 1090
+ 51 11355
* 11356 10921
+ 5 4203
+ 51 11358
* 11359 11288
= 11360 1
+ 10860 11040
+ 64 11362
+ 10921 11363
+ 10882 11042
+ 3291 11365
+ 11288 11366
= 11367 1
+ 10864 3524
+ 10861 11369
+ 10860 11370
+ 64 11371
+ 5 11372
+ 10885 4196
+ 4197 11374
+ 10882 11375
+ 3291 11376
+ 17 11377
= 11378 1
+ 5 11371
+ 64 11380
+ 17 11376
+ 3291 11382
= 11383 10897
= 11382 1
+ 5 11370
+ 10860 11386
+ 17 11375
+ 10882 11388
= 11389 10904
= 11388 1
+ 5 11369
+ 10861 11392
+ 17 11374
+ 4197 11394
= 11395 10911
+ 17 10918
+ 10885 25
= 11397 11398
spec 10500 10864 10501
spec 11399 3524 11400
refl 11393
law 11402
subst 11396 11392 11283 11401 11403
+ 17 10911
+ 4197 25
= 11405 11406
spec 10500 10861 10501
spec 11407 11369 11408
subst 11391 11393 11284 11404 11409
refl 11387
law 11411
subst 11390 11386 11284 11410 11412
+ 17 10904
+ 10882 25
= 11414 11415
spec 10500 10860 10501
spec 11416 11370 11417
subst 11385 11387 11285 11413 11418
refl 11381
law 11420
subst 11384 11380 11285 11419 11421
+ 17 10897
+ 3291 25
= 11423 11424
spec 10500 64 10501
spec 11425 11371 11426
subst 11379 11381 11286 11422 11427
+ 3524 11363
+ 5 11429
+ 4196 11366
+ 17 11431
= 11432 25
= 11431 1
+ 3524 11362
+ 64 11435
+ 4196 11365
+ 3291 11437
= 11438 10897
= 11437 1
+ 3524 11040
+ 10860 11441
+ 4196 11042
+ 10882 11443
= 11444 10904
= 11443 1
+ 3524 10864
+ 10861 11447
+ 4196 10885
+ 4197 11449
= 11450 10911
spec 10935 10864 10936
refl 11448
law 11453
subst 11451 11447 11369 11452 11454
+ 4196 10911
+ 4197 10933
= 11456 11457
+ 4200 8
+ 4200 1
+ 5 11460
= 11459 11461
all 11462
spec 34 3524 1678
spec 11463 10861 11464
spec 11458 10864 11465
subst 11446 11448 11370 11455 11466
refl 11442
law 11468
subst 11445 11441 11370 11467 11469
+ 4196 10904
+ 10882 10933
= 11471 11472
spec 11463 10860 11464
spec 11473 11040 11474
subst 11440 11442 11371 11470 11475
refl 11436
law 11477
subst 11439 11435 11371 11476 11478
+ 4196 10897
+ 3291 10933
= 11480 11481
spec 11463 64 11464
spec 11482 11362 11483
subst 11434 11436 11372 11479 11484
refl 11430
law 11486
subst 11433 11429 11372 11485 11487
+ 11288 1
+ 17 10933
= 11489 11490
spec 10159 3524 10160
spec 11491 11363 11492
subst 11368 11430 11373 11488 11493
subst 11368 11373 11286 11428 11494
* 51 10921
* 11355 10921
+ 11496 11497
* 51 11288
* 11358 11288
+ 11499 11500
= 11501 1
+ 10921 11497
+ 11288 11500
= 11504 11489
= 11500 1
+ 10860 10864
+ 11241 11507
+ 10882 10885
+ 11243 11509
= 11510 1
+ 10861 11507
+ 64 11512
+ 4197 11509
+ 3291 11514
= 11515 10897
+ 4197 10904
+ 10882 10911
= 11517 11518
+ 10972 1
+ 5 11520
= 10975 11521
all 11522
spec 34 10861 1678
spec 11523 10860 11524
spec 11519 10864 11525
refl 11513
law 11527
subst 11516 11512 11362 11526 11528
spec 11246 11507 11247
subst 11511 11513 11363 11529 11530
* 1090 10921
+ 11251 11532
* 5 11288
* 4203 11288
+ 11534 11535
= 11536 1
+ 11241 11532
+ 11243 11535
= 11539 11244
= 11535 1
* 1090 5
* 1090 3524
+ 11542 11543
* 4203 17
* 4203 4196
+ 11545 11546
= 11547 1
+ 10860 11543
+ 10882 11546
= 11550 10904
= 11546 1
* 117 3524
* 1 11553
* 132 4196
* 5 11555
= 11556 59
= 11555 1
* 526 117
* 4185 132
= 11560 3004
refl 11559
law 11562
subst 11561 526 3524 11260 11563
= 1 11560
* 4185 1
* 132 348
= 11566 11567
spec 4235 17 4236
spec 11568 117 11569
subst 11565 11559 11553 11570 11563
subst 11558 11559 11095 11564 11571
subst 11558 11095 10863 11106 11572
refl 11554
law 11574
subst 11557 11553 10863 11573 11575
spec 5051 3524 5053
subst 11552 11554 10864 11576 11577
refl 11549
law 11579
subst 11551 11543 10864 11578 11580
+ 1 11546
= 11547 11582
= 11545 1
* 1 153
* 5 151
= 11586 59
refl 11585
law 11588
subst 11587 153 4208 4224 11589
spec 5051 5 5053
subst 11584 11585 10860 11590 11591
refl 11544
law 11593
subst 11583 11542 10860 11592 11594
subst 11548 11549 11507 11581 11595
* 4203 25
+ 11545 5049
= 11597 11598
* 4205 8
* 4205 5
* 4205 1
+ 11601 11602
= 11600 11603
all 11604
spec 74 1090 1678
spec 11605 5 11606
spec 11599 3524 11607
subst 11541 11544 11507 11596 11608
refl 11538
law 11610
subst 11540 11532 11507 11609 11611
+ 1 11535
= 11536 11613
refl 11533
law 11615
subst 11614 11251 11241 11256 11616
subst 11537 11538 11508 11612 11617
* 11358 1
+ 59 5049
= 11619 11620
spec 79 1090 10331
spec 11621 10921 11622
subst 11506 11533 11508 11618 11623
subst 11506 11508 11363 11531 11624
refl 11503
law 11626
subst 11505 11497 11363 11625 11627
+ 1 11500
= 11501 11629
= 11499 1
* 51 3524
+ 246 11632
* 51 4196
+ 2397 11634
= 11635 1
+ 5 11632
+ 17 11634
= 11638 25
spec 56 3524 1678
refl 11637
law 11641
subst 11639 11632 3524 11640 11642
+ 1 11634
= 11635 11644
spec 56 5 1678
refl 11633
law 11647
subst 11645 246 5 11646 11648
subst 11636 11637 10921 11643 11649
* 51 25
+ 2397 55
= 11651 11652
* 51 8
+ 246 55
= 11654 11655
all 11656
spec 74 51 1678
spec 11657 5 11658
spec 11653 3524 11659
subst 11631 11633 10921 11650 11660
refl 11498
law 11662
subst 11630 11496 10921 11661 11663
subst 11502 11503 11364 11628 11664
* 11359 1
+ 55 11619
= 11666 11667
spec 10420 11355 10421
spec 11668 10921 11669
subst 11361 11498 11364 11665 11670
subst 11361 11364 11286 11495 11671
* 11356 622
* 11359 10856
= 11674 11666
refl 11673
law 11676
subst 11675 622 10921 11264 11677
* 1 10856
= 10857 11679
= 840 1
+ 11355 51
+ 11358 51
= 11683 1
+ 51 1090
+ 1 11685
+ 5 411
+ 51 8
= 11687 11688
spec 34 1 1678
spec 33 51 11690
spec 11689 1090 11691
+ 1090 51
+ 1 11693
+ 4203 51
+ 5 11695
= 11696 8
+ 4203 1
+ 1 4203
= 11698 11699
spec 15 1090 1678
spec 11700 51 11701
refl 11694
law 11703
subst 11697 11693 11685 11702 11704
+ 11358 1
+ 5 11698
= 11706 11707
spec 22 1090 10201
spec 11708 51 11709
subst 11684 11694 11686 11705 11710
subst 11684 11686 11356 11692 11711
s 11355
= 1 11683
+ 11355 0
s 11715
+ 11358 0
s 11717
= 11718 198
add0 11355
law 11720
refl 11716
law 11722
subst 11719 11715 11355 11721 11723
addS 11355 0
law 11725
subst 11684 11716 11713 11724 11726
refl 11682
law 11728
subst 11714 11682 11713 11727 11729
= 840 198
= 743 1
* 5115 1
* 5171 5
= 11734 1
+ 55 348
+ 246 1943
= 11737 1
+ 1 348
+ 5 1943
= 11740 8
refl 11739
law 11742
subst 11741 348 1090 5056 11743
+ 1 1943
= 11737 11745
refl 11736
law 11747
subst 11746 55 1 10791 11748
subst 11738 11739 11355 11744 11749
* 5171 1
+ 55 1459
= 11751 11752
spec 10420 117 10421
spec 11753 1 11754
subst 11735 11736 11355 11750 11755
= 743 64
refl 481
law 11758
subst 11757 305 5115 11234 11759
subst 11732 11733 11355 11756 11760
refl 621
law 11762
subst 11731 481 11355 11761 11763
subst 11681 11713 11682 11730 11764
subst 11681 11682 11356 11712 11765
refl 623
law 11767
subst 11680 621 11356 11766 11768
subst 11354 11673 11357 11678 11769
subst 11354 11357 11286 11672 11770
refl 624
law 11772
subst 11353 623 11286 11771 11773
subst 10859 11287 10870 11352 11774
subst 10859 10870 628 11282 11775
gen 11776
gen 11777
gen 11778
gen 11779
mp 633 10855 11780
intro 11781
imp 600 9622
all 11783
imp 11784 89
all 11785
imp 11786 89
imp 209 11787
all 11788
spec 11788 1 1678
spec 97 1 1678
mp 97 11790 11791
intro 11792
imp 480 9622
all 11794
imp 11795 89
all 11796
imp 11797 89
imp 556 11798
imp 11788 11799
all 11800
= 7 0
imp 11802 89
all 11803
imp 11804 89
imp 11805 611
all 11806
imp 11807 89
all 11808
imp 11809 89
imp 102 11810
ind 11788
* 6 117
s 11813
* 11814 1
* 267 0
s 11816
= 11815 11817
imp 11818 89
all 11819
imp 11820 89
imp 11805 11821
all 11822
spec 11808 0 1678
spec 186 1 1678
imp 102 191
imp 378 11826
= 306 17
imp 11828 89
all 11829
imp 11830 89
imp 113 6001
imp 11831 11832
all 11833
spec 130 198 1678
spec 11834 0 11835
spec 11827 1 11836
mp 11805 11837 1678
mp 102 11838 1957
mp 185 11825 11839
intro 11840
dne 11841
intro 11842
gen 11843
mp 11823 11824 11844
intro 11845
intro 11846
mp 11811 11812 11847
spec 8816 5 8817
mp 107 11849 8819
mp 556 11850 1678
mp 209 1678 11851
= 7 737
imp 11853 89
all 11854
imp 11855 89
* 8297 17
s 11857
= 9632 11858
imp 11859 89
all 11860
imp 11861 89
imp 11856 11862
all 11863
imp 11864 89
all 11865
imp 11866 89
* 561 5
= 11868 9828
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
= 118 117
imp 11875 89
all 11876
imp 11877 89
* 691 5
= 11879 9839
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 9613 11886
imp 9767 11887
imp 8295 11888
imp 8292 11889
imp 7854 2478
imp 424 11891
all 11892
* 859 5
s 9864
= 11894 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 556 11902
imp 8422 11903
imp 11893 11904
imp 8341 11905
all 11906
= 411 261
imp 11908 89
all 11909
imp 11910 89
imp 541 2534
imp 424 11912
all 11913
* 891 5
* 7563 1
s 11916
= 11915 11917
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 556 11924
imp 552 11925
imp 11914 11926
imp 11911 11927
all 11928
all 11929
spec 577 117 1678
spec 11930 17 11931
spec 11907 17 11932
spec 11890 5 11933
mp 537 11934 1678
mp 548 11935 1678
spec 97 17 1678
mp 11878 11936 11937
mp 913 11938 1678
= 7 308
imp 11940 89
all 11941
imp 11942 89
* 9969 17
s 11944
= 10001 11945
imp 11946 89
all 11947
imp 11948 89
imp 11943 11949
all 11950
imp 11951 89
all 11952
imp 11953 89
= 7 962
imp 11955 89
all 11956
imp 11957 89
* 8566 1
* 8597 17
s 11960
= 11959 11961
imp 11962 89
all 11963
imp 11964 89
imp 11958 11965
all 11966
imp 11967 89
all 11968
imp 11969 89
* 132 11945
+ 11971 17
* 9969 11972
s 11973
= 10001 11974
imp 11975 89
all 11976
imp 11977 89
imp 11943 11978
all 11979
* 17 9828
+ 11981 1
spec 11968 11982 1678
* 891 1
= 11984 5
imp 11985 89
all 11986
imp 11987 89
s 10078
* 9681 11989
* 117 11989
+ 11991 5
* 8297 11992
s 11993
= 1 11974
* 9969 1
s 11996
* 132 11997
+ 11998 1
* 9969 11999
s 12000
* 9971 11997
= 12001 12002
* 8597 1
s 12004
* 5 12005
+ 12006 1
* 8597 12007
s 12008
* 8597 5
s 12010
* 12011 12005
= 12009 12012
all 12013
spec 588 8297 1678
spec 12014 117 12015
spec 12003 5 12016
refl 11994
law 12018
subst 11995 11994 11990 12017 12019
= 1 132
imp 12021 89
* 9971 11945
= 10001 12023
imp 12024 89
all 12025
imp 12026 89
* 8597 307
s 12028
= 11984 12029
imp 12030 89
all 12031
imp 12032 89
* 12029 5
= 11984 12034
imp 12035 89
all 12036
imp 12037 89
imp 12033 12038
= 9921 17
imp 12040 89
all 12041
imp 12042 89
= 9921 69
imp 12044 89
all 12045
imp 12046 89
imp 12043 12047
all 12048
* 198 689
s 12050
spec 443 12051 1678
spec 12049 9681 12052
spec 12039 11989 12053
= 7 307
imp 12055 89
all 12056
imp 12057 89
= 11959 12029
imp 12059 89
all 12060
imp 12061 89
imp 9998 12062
spec 12063 1 1678
spec 214 132 9565
spec 446 1 1678
spec 445 132 12066
mp 11943 12067 1678
mp 2441 12065 12068
mp 12022 12069 1678
mp 12058 12064 12070
mp 10005 12054 12071
mp 12027 1678 12072
intro 12073
* 8597 117
s 12075
* 12029 12076
= 11959 12077
imp 12078 89
all 12079
imp 12080 89
subst 1850 1 132 1678 1866
* 962 281
s 12083
* 12084 1
= 12085 5
imp 12086 89
all 12087
imp 12088 89
* 11989 9681
= 1 12023
* 9971 1
* 1 9971
= 12092 12093
spec 66 9681 1678
spec 12094 11989 12095
refl 11990
law 12097
subst 12091 11990 12090 12096 12098
* 7533 1
= 12100 11945
imp 12101 89
all 12102
imp 12103 89
= 12085 12076
imp 12105 89
all 12106
imp 12107 89
* 12076 5
= 12085 12109
imp 12110 89
all 12111
imp 12112 89
imp 12108 12113
* 1328 896
s 12115
* 12116 1
= 12117 17
imp 12118 89
all 12119
imp 12120 89
= 12117 69
imp 12122 89
all 12123
imp 12124 89
imp 12121 12125
all 12126
spec 443 7504 1678
spec 12127 11989 12128
spec 12114 9681 12129
* 7504 17
= 12131 11989
spec 12102 17 1678
mp 12132 12133 1678
intro 12134
mp 12104 12130 12135
subst 12089 12090 11990 12099 12136
subst 12081 132 1 12082 12137
mp 12027 1678 12138
intro 12139
mp 12022 12074 12140
intro 12141
dne 12142
subst 11988 11990 11994 12020 12143
intro 12144
gen 12145
mp 11980 11983 12146
intro 12147
mp 11970 1678 12148
intro 12149
gen 12150
mp 11871 1678 12151
intro 12152
dne 12153
mp 11954 1678 12154
intro 12155
gen 12156
mp 11874 11939 12157
intro 12158
dne 12159
mp 11867 1678 12160
intro 12161
gen 12162
mp 11786 11852 12163
intro 12164
dne 12165
intro 12166
intro 12167
gen 12168
mp 11801 11848 12169
mp 11789 11793 12170
intro 12171
intro 12172
gen 12173
gen 12174
mp 620 11782 12175
intro 12176
s 153
* 17 12178
+ 12179 5
* 117 12180
s 12181
= 12182 1
* 17 17
* 5 12184
* 1 12185
+ 1411 3291
+ 12186 12187
+ 51 12188
s 526
* 12190 12178
= 1 12191
= 12191 1
+ 51 3291
+ 51 1411
* 12194 12195
+ 51 3524
+ 51 4208
* 12197 12198
= 12199 1
+ 12186 3291
+ 12195 12201
* 5 10863
+ 12203 3524
+ 12198 12204
= 12205 1
+ 1411 12201
+ 51 12207
+ 4208 12204
+ 51 12209
= 12210 411
+ 12203 1
+ 4208 12212
+ 4208 1
+ 12203 12214
= 12213 12215
+ 4187 8
+ 4187 1
+ 5 12218
= 12217 12219
all 12220
spec 34 1411 1678
spec 12221 12186 12222
spec 12216 3291 12223
refl 12208
law 12225
subst 12211 12207 12188 12224 12226
+ 12198 1
+ 51 12214
= 12228 12229
+ 10416 1
= 12231 11688
all 12232
spec 23 51 1678
spec 12233 1411 12234
spec 12230 12201 12235
subst 12206 12208 12189 12227 12236
* 51 12195
* 3291 12195
+ 12238 12239
* 51 12198
* 3524 12198
+ 12241 12242
= 12243 1
+ 12195 12239
+ 12198 12242
= 12246 12228
= 12242 1
+ 3291 12186
+ 3524 1
+ 1 3524
= 12250 12251
spec 15 3291 1678
spec 12252 12186 12253
* 3291 1411
+ 11164 12255
* 3524 51
* 3524 4208
+ 12257 12258
= 12259 1
+ 3291 12255
+ 3524 12258
= 12262 12250
= 12258 1
* 1 12184
* 5 12265
* 5 10862
* 17 12267
= 12268 1
* 64 12184
spec 11173 12184 11174
* 59 12184
* 69 10862
* 1 10862
= 12273 12274
= 70 1411
spec 66 5 1678
spec 12276 1 12277
refl 12272
law 12279
subst 12275 59 64 12278 12280
= 1 12273
spec 4216 1 4217
spec 84 12184 12283
subst 12282 12272 12266 12284 12280
subst 12269 12272 12270 12281 12285
subst 12269 12270 12186 12271 12286
* 17 1411
* 5 12288
* 117 4208
* 17 12290
= 12291 70
= 12290 1
* 1411 17
* 4208 1
* 5 348
= 12295 12296
spec 85 17 5052
spec 12297 17 12298
* 70 17
* 153 117
= 12301 1090
= 348 1090
spec 66 17 1678
spec 12303 1 12304
refl 12300
law 12306
subst 12302 70 1411 12305 12307
= 1 12301
spec 11103 1 11104
spec 4215 17 12310
subst 12309 12300 12288 12311 12307
subst 12293 12300 12294 12308 12312
subst 12293 12294 12265 12299 12313
refl 12289
law 12315
subst 12292 12288 12265 12314 12316
* 17 348
= 11191 12318
spec 4216 17 4217
spec 12319 1411 12320
subst 12264 12289 12266 12317 12321
subst 12264 12266 12186 12287 12322
refl 12261
law 12324
subst 12263 12255 12186 12323 12325
+ 1 12258
= 12259 12327
spec 53 3291 1678
refl 12256
law 12330
subst 12328 11164 3291 12329 12331
subst 12260 12261 12249 12326 12332
* 3524 411
+ 12257 11191
= 12334 12335
* 4196 8
+ 4199 11100
= 12337 12338
all 12339
spec 74 3291 1678
spec 12340 51 12341
spec 12336 1411 12342
subst 12248 12256 12249 12333 12343
subst 12248 12249 12201 12254 12344
refl 12245
law 12346
subst 12247 12239 12201 12345 12347
+ 1 12242
= 12243 12349
= 12241 1
* 51 51
* 51 1411
+ 12352 12353
* 51 4208
+ 12352 12355
= 12356 1
+ 51 12353
+ 51 12355
= 12359 411
spec 56 1411 1678
refl 12358
law 12362
subst 12360 12353 1411 12361 12363
+ 1 12355
= 12356 12365
spec 56 51 1678
refl 12354
law 12368
subst 12366 12352 51 12367 12369
subst 12357 12358 12195 12364 12370
* 51 411
+ 12352 55
= 12372 12373
spec 11657 51 11658
spec 12374 1411 12375
subst 12351 12354 12195 12371 12376
refl 12240
law 12378
subst 12350 12238 12195 12377 12379
subst 12244 12245 12202 12348 12380
* 12197 1
+ 55 11191
= 12382 12383
spec 10420 3291 10421
spec 12384 12195 12385
subst 12200 12240 12202 12381 12386
subst 12200 12202 12189 12237 12387
* 12194 579
* 12197 12178
= 12390 12382
= 12178 1
+ 1411 51
+ 1 4208
= 12214 12394
spec 15 1411 1678
spec 12395 51 12396
s 1411
+ 4208 51
= 1 12399
= 12399 1
+ 1411 0
s 12402
+ 4208 0
s 12404
= 12405 198
add0 1411
law 12407
refl 12403
law 12409
subst 12406 12402 1411 12408 12410
addS 1411 0
law 12412
subst 12401 12403 12398 12411 12413
refl 12393
law 12415
subst 12400 12393 12398 12414 12416
= 12178 198
refl 579
law 12419
subst 12418 70 1411 12305 12420
subst 12392 12398 12393 12417 12421
subst 12392 12393 12195 12397 12422
refl 12389
law 12424
subst 12391 579 12195 12423 12425
* 1 12178
= 12191 12427
= 12190 1
+ 3291 51
spec 12252 51 12253
s 3291
+ 3524 51
= 1 12433
= 12433 1
+ 3291 0
s 12436
+ 3524 0
s 12438
= 12439 198
add0 3291
law 12441
refl 12437
law 12443
subst 12440 12436 3291 12442 12444
addS 3291 0
law 12446
subst 12435 12437 12432 12445 12447
refl 12430
law 12449
subst 12434 12430 12432 12448 12450
= 12190 198
spec 12303 5 12304
refl 584
law 12454
subst 12452 69 3291 12453 12455
subst 12429 12432 12430 12451 12456
subst 12429 12430 12194 12431 12457
refl 585
law 12459
subst 12428 584 12194 12458 12460
subst 12193 12389 12196 12426 12461
subst 12193 12196 12189 12388 12462
subst 12192 585 12189 12463 12460
+ 12188 51
+ 4208 3524
+ 12203 12466
+ 12467 51
= 12468 1
+ 51 12187
+ 12186 12470
+ 12203 411
+ 51 12212
= 12472 12473
* 17 10884
+ 12475 8
+ 12475 1
+ 5 12477
= 12476 12478
all 12479
spec 34 12186 1678
spec 12480 51 12481
spec 12474 12187 12482
+ 12187 51
+ 12186 12484
+ 12466 51
+ 12203 12486
= 12487 12212
= 12486 1
+ 1411 12194
+ 4208 411
= 12491 12229
spec 12221 51 12222
spec 12492 3291 12493
+ 1411 12430
+ 4208 12433
= 12496 12214
refl 12495
law 12498
subst 12497 12430 12194 12431 12499
+ 12466 1
+ 4208 12250
= 12501 12502
+ 4187 5
+ 12504 1
= 12505 12217
all 12506
spec 23 1411 1678
spec 12507 3291 12508
spec 12503 51 12509
subst 12489 12495 12490 12500 12510
subst 12489 12490 12470 12494 12511
refl 12485
law 12513
subst 12488 12484 12470 12512 12514
+ 12467 1
+ 12203 12501
= 12516 12517
+ 12475 5
+ 12519 1
= 12520 12476
all 12521
spec 23 12186 1678
spec 12522 12187 12523
spec 12518 51 12524
subst 12469 12485 12471 12515 12525
subst 12469 12471 12189 12483 12526
s 12188
= 1 12468
+ 12188 0
s 12530
+ 12467 0
s 12532
= 12533 198
add0 12188
law 12535
refl 12531
law 12537
subst 12534 12530 12188 12536 12538
addS 12188 0
law 12540
subst 12469 12531 12528 12539 12541
refl 12465
law 12543
subst 12529 12465 12528 12542 12544
= 12182 198
= 12181 1
* 1 3291
+ 12548 5
+ 1 12549
* 17 12550
* 5 3524
+ 12552 17
+ 5 12553
* 117 12554
= 12555 1
* 17 12549
+ 70 12557
* 117 12553
+ 153 12559
= 12560 1
+ 1411 12557
+ 4208 12559
= 12563 12214
= 12559 1
* 17 12548
+ 12566 69
* 117 12552
+ 12568 526
= 12569 1
+ 12186 69
+ 12203 526
= 12572 12212
refl 12571
law 12574
subst 12573 69 3291 12453 12575
+ 1 526
= 12569 12577
= 12568 1
* 17 3291
* 1 12580
* 5 11553
= 12582 59
= 11553 1
* 3291 17
spec 12319 17 12320
* 69 17
= 11559 1090
refl 12587
law 12589
subst 12588 69 3291 12453 12590
= 1 11559
* 117 70
= 1267 12593
spec 11103 5 11104
spec 12594 17 12595
subst 12592 12587 12580 12596 12590
subst 12584 12587 12585 12591 12597
subst 12584 12585 12185 12586 12598
refl 12581
law 12600
subst 12583 12580 12185 12599 12601
* 1411 3291
spec 12297 3291 12298
* 70 3291
* 153 3524
= 12606 10861
refl 12605
law 12608
subst 12607 70 1411 12305 12609
= 1 12606
spec 4215 3291 12310
subst 12611 12605 12566 12612 12609
subst 12579 12605 12603 12610 12613
subst 12579 12603 12581 12604 12614
subst 12579 12581 12186 12602 12615
refl 12567
law 12617
subst 12578 12566 12186 12616 12618
subst 12570 12571 12201 12576 12619
+ 12552 1
* 117 12621
+ 12568 348
= 12622 12623
spec 11073 12548 11074
spec 12624 5 12625
subst 12565 12567 12201 12620 12626
refl 12562
law 12628
subst 12564 12557 12201 12627 12629
+ 1 12559
= 12560 12631
refl 12558
law 12633
subst 12632 70 1411 12305 12634
subst 12561 12562 12207 12630 12635
spec 11073 1 11074
spec 10268 12549 12637
subst 12556 12558 12207 12636 12638
subst 12556 12207 12188 12224 12639
= 12181 348
= 12180 1
+ 12549 1
+ 12553 5
= 12644 1
+ 12548 13
+ 12552 8
+ 5 12621
= 12647 12648
* 17 4196
+ 12650 8
+ 12650 1
+ 5 12652
= 12651 12653
all 12654
spec 34 12548 1678
spec 12655 1 12656
spec 12649 5 12657
+ 12548 8
+ 12552 18
= 12660 12621
refl 12659
law 12662
subst 12661 8 13 10458 12663
+ 12553 1
+ 12552 25
= 12665 12666
+ 12650 5
+ 12668 1
= 12669 12651
all 12670
spec 23 12548 1678
spec 12671 5 12672
spec 12667 1 12673
subst 12645 12659 12646 12664 12674
subst 12645 12646 12550 12658 12675
= 12180 13
= 12179 1
* 5 12195
* 17 12198
= 12680 1
+ 5 12548
spec 9591 12548 9592
* 5 1411
+ 10252 12684
* 17 4208
+ 10255 12686
= 12687 1
+ 5 12684
+ 17 12686
= 12690 25
= 12686 1
* 64 17
spec 11173 17 11174
* 59 17
* 69 117
= 12696 1090
refl 12695
law 12698
subst 12697 59 64 12278 12699
= 1 12696
spec 84 17 12283
subst 12701 12695 12684 12702 12699
subst 12692 12695 12693 12700 12703
subst 12692 12693 12548 12694 12704
refl 12689
law 12706
subst 12691 12684 12548 12705 12707
+ 1 12686
= 12687 12709
refl 12685
law 12711
subst 12710 10252 5 4836 12712
subst 12688 12689 12682 12708 12713
spec 10284 1411 10285
subst 12681 12685 12682 12714 12715
subst 12681 12682 12549 12683 12716
= 12179 70
refl 580
law 12719
subst 12718 579 12195 12423 12720
subst 12678 12679 12549 12717 12721
refl 581
law 12723
subst 12677 580 12549 12722 12724
subst 12642 12643 12550 12676 12725
refl 582
law 12727
subst 12641 581 12550 12726 12728
subst 12547 12551 12188 12640 12729
refl 583
law 12731
subst 12546 582 12188 12730 12732
subst 12183 12528 12465 12545 12733
subst 12183 12465 12189 12527 12734
subst 12183 12189 585 12464 12735
gen 12736
gen 12737
gen 12738
mp 589 12177 12739
intro 12740
* 6880 5
* 7504 1
s 12743
= 12742 12744
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
= 58 307
imp 12752 89
all 12753
spec 8294 198 1678
spec 415 1 1678
mp 415 12755 12756
= 118 132
imp 12758 89
all 12759
imp 12760 89
imp 810 191
imp 8145 12762
spec 11834 17 11835
spec 12763 117 12764
+ 198 5
= 12766 17
spec 598 5 1678
+ 6 17
= 12769 1
+ 51 13
+ 173 5
= 1 12772
= 12772 1
+ 5113 5
= 12775 1
+ 51 18
= 12777 411
refl 11688
law 12779
subst 12778 8 13 10458 12780
+ 5113 1
+ 51 25
= 12782 12783
spec 12233 5 12234
spec 12784 1 12785
subst 12776 11688 12771 12781 12786
= 12772 13
= 173 1
+ 5 51
spec 9591 51 9592
= 1 5141
= 5141 1
+ 5 0
s 12794
= 5149 198
add0 5
law 12797
refl 12795
law 12799
subst 12796 12794 5 12798 12800
addS 5 0
law 12802
subst 12793 12795 6 12801 12803
refl 12790
law 12805
subst 12792 12790 6 12804 12806
subst 12789 12790 10416 12791 12807
refl 7
law 12809
subst 12788 6 10416 12808 12810
subst 12774 12231 12771 12787 12811
subst 12773 7 12771 12812 12810
+ 411 5
spec 12233 1 12234
spec 12232 5 12815
= 12769 42
= 6 1
+ 1 51
spec 15 1 1678
spec 14 51 12820
= 1 12790
= 12790 1
+ 1 0
s 12824
= 12795 198
add0 1
law 12827
refl 12825
law 12829
subst 12826 12824 1 12828 12830
addS 1 0
law 12832
subst 12823 12825 198 12831 12833
refl 12819
law 12835
subst 12822 12819 198 12834 12836
subst 12818 12819 411 12821 12837
refl 12766
law 12839
subst 12817 198 411 12838 12840
subst 12770 12814 12771 12816 12841
subst 12770 12771 7 12813 12842
subst 12770 7 17 1678 12843
mp 12767 12768 12844
intro 12845
mp 600 12765 12846
mp 12761 12847 1678
mp 9613 12757 12848
* 8444 5
s 12100
= 12850 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
* 6880 1
* 6879 6879
* 6879 12860
s 12861
= 12859 12862
imp 12863 89
all 12864
= 411 6879
imp 12866 89
all 12867
imp 12868 89
spec 524 557 1678
= 411 743
imp 12871 89
all 12872
imp 12873 89
imp 424 12874
imp 9775 12875
spec 431 173 1678
spec 12876 307 12877
mp 9771 12878 9806
mp 8341 12879 1678
mp 12869 12870 12880
* 308 281
s 12882
* 12883 5
s 12085
= 12884 12885
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
* 737 17
* 737 8443
* 12893 12894
+ 12895 5
* 8444 12896
= 12897 12851
imp 12898 89
all 12899
imp 12900 89
* 305 6879
* 4421 12902
+ 12903 1
spec 12890 12904 1678
* 6880 12904
* 7504 12903
s 12907
= 12906 12908
spec 12899 12903 1678
= 12897 1
* 6880 12903
+ 12912 12859
* 8444 12895
+ 12914 12850
= 12915 1
+ 12912 12862
* 8443 8443
* 8443 12918
s 12919
+ 12914 12920
= 12921 1
* 690 12903
s 12923
+ 12912 12924
* 7442 12895
s 12926
+ 12914 12927
= 12928 1
+ 6880 690
* 12930 12903
s 12931
+ 8444 7442
* 12933 12895
s 12934
* 1 12895
s 12936
= 12935 12937
= 1 7533
= 7533 1
+ 305 173
* 12941 689
s 12942
+ 737 305
* 12944 261
s 12945
= 12946 1
+ 6879 690
s 12948
= 1 12933
+ 8444 1
+ 8443 1
s 12952
= 12951 12953
spec 11 6879 1678
spec 12954 690 12955
refl 12930
law 12957
subst 12950 12930 12949 12956 12958
= 12946 198
* 12944 1
+ 746 481
= 12961 12962
+ 308 5
* 12964 1
+ 9045 59
= 12965 12966
all 12967
spec 80 305 1678
spec 12968 173 12969
spec 12963 689 12970
refl 12943
law 12972
subst 12960 12942 12948 12971 12973
subst 12947 12949 12930 12959 12974
s 4945
= 7533 12976
+ 305 17
s 12978
= 1 12944
addS 305 17
law 12981
refl 12941
law 12983
subst 12980 12941 12979 12982 12984
= 308 198
+ 737 117
= 1 12987
refl 12978
law 12989
subst 12988 12978 132 1678 12990
refl 737
law 12992
subst 12986 132 12978 12991 12993
subst 10427 12979 12941 12985 12994
refl 7504
law 12996
subst 12977 737 12941 12995 12997
subst 12940 12943 12930 12975 12998
subst 12939 7504 12930 12999 12997
refl 12932
law 13001
subst 12938 12930 7504 13000 13002
+ 12912 12923
s 13004
+ 12914 12926
s 13006
= 13007 198
= 1 12934
* 12933 1
* 8444 1
* 7442 1
+ 13011 13012
= 13010 13013
+ 12883 5
* 13015 1
* 12883 1
+ 13017 59
= 13016 13018
all 13019
spec 80 6880 1678
spec 13020 690 13021
spec 13014 12903 13022
refl 12931
law 13024
subst 13009 12931 13004 13023 13025
refl 13005
law 13027
subst 13008 13004 12931 13026 13028
addS 12912 12923
law 13030
subst 12929 13005 12932 13029 13031
subst 12929 12932 12908 13003 13032
+ 12914 198
= 12921 13034
= 1 12926
= 12926 1
* 173 4421
* 689 12902
* 13038 13039
* 261 12894
* 1 13041
= 13042 12919
* 305 12893
= 1 13044
= 13044 1
* 173 5
* 305 13047
* 305 17
* 737 13049
= 13050 746
refl 13048
law 13052
subst 13051 13047 689 1678 13053
+ 12552 4208
+ 3291 13055
+ 5 13056
= 1 13050
= 13050 1
+ 5 3291
* 5115 13060
* 5171 10865
= 13062 1
+ 13060 13055
+ 10865 1
+ 17 12250
= 13065 13066
spec 10159 3291 10160
spec 13067 13055 13068
* 51 13060
* 117 13060
+ 13070 13071
* 51 10865
* 132 10865
+ 13073 13074
= 13075 1
+ 13060 13071
+ 10865 13074
= 13078 13065
= 13074 1
+ 4208 12552
+ 1 4187
= 12218 13082
spec 15 4208 1678
spec 13083 12552 13084
* 117 3291
+ 153 13086
* 132 3524
+ 151 13088
= 13089 1
+ 4208 13086
+ 4187 13088
= 13092 12218
= 13088 1
* 5 526
* 17 4185
= 13096 70
refl 13095
law 13098
subst 13097 526 3524 11260 13099
* 4208 17
spec 4212 17 4218
* 153 17
* 151 117
= 13104 1090
refl 13103
law 13106
subst 13105 153 4208 4224 13107
= 1 13104
spec 4230 17 4237
subst 13109 13103 13086 13110 13107
subst 13094 13103 13101 13108 13111
subst 13094 13101 13095 13102 13112
subst 13094 13095 12552 13100 13113
refl 13091
law 13115
subst 13093 13086 12552 13114 13116
+ 1 13088
= 13089 13118
refl 13087
law 13120
subst 13119 153 4208 4224 13121
subst 13090 13091 13081 13117 13122
* 132 25
+ 151 1459
= 13124 13125
* 307 8
+ 4231 1315
= 13127 13128
all 13129
spec 74 117 1678
spec 13130 5 13131
spec 13126 3291 13132
subst 13080 13087 13081 13123 13133
subst 13080 13081 13055 13085 13134
refl 13077
law 13136
subst 13079 13071 13055 13135 13137
+ 1 13074
= 13075 13139
= 13073 1
* 51 3291
+ 246 13142
+ 2397 11632
= 13144 1
+ 5 13142
+ 17 11632
= 13147 25
spec 56 3291 1678
refl 13146
law 13150
subst 13148 13142 3291 13149 13151
+ 1 11632
= 13144 13153
refl 13143
law 13155
subst 13154 246 5 11646 13156
subst 13145 13146 13060 13152 13157
spec 11653 3291 11659
subst 13141 13143 13060 13158 13159
refl 13072
law 13161
subst 13140 13070 13060 13160 13162
subst 13076 13077 13064 13138 13163
spec 11753 13060 11754
subst 13063 13072 13064 13164 13165
subst 13063 13064 13057 13069 13166
* 5115 13047
* 5171 13049
= 13169 11751
= 13049 1
* 5113 5
* 5115 17
= 13173 1
+ 246 69
+ 2397 526
= 13176 1
+ 5 69
+ 17 526
= 13179 25
refl 13178
law 13181
subst 13180 69 3291 12453 13182
= 13176 12577
refl 13175
law 13185
subst 13184 246 5 11646 13186
subst 13177 13178 13060 13183 13187
= 11733 11736
spec 10420 17 10421
spec 13189 5 13190
subst 13174 13175 13060 13188 13191
= 13049 1411
refl 13047
law 13194
subst 13193 173 5113 5161 13195
subst 13171 13172 13060 13192 13196
refl 13168
law 13198
subst 13170 13047 13060 13197 13199
* 1 13049
= 13050 13201
subst 13202 305 5115 11234 13053
subst 13059 13168 13061 13200 13203
subst 13059 13061 13057 13167 13204
subst 13058 13048 13057 13205 13053
+ 5 4208
* 5113 13207
+ 17 4187
* 5115 13209
= 13210 1
+ 3291 12552
+ 13207 13212
+ 3524 12650
+ 13209 13214
= 13215 1
+ 4208 13212
+ 5 13217
+ 4187 13214
+ 17 13219
= 13220 25
= 13219 1
+ 3291 13081
+ 4187 12650
+ 3524 13224
= 13225 12250
refl 13223
law 13227
subst 13226 13081 13055 13085 13228
+ 4187 12250
+ 3524 12218
= 13230 13231
+ 970 8
+ 970 1
+ 5 13234
= 13233 13235
all 13236
spec 34 4208 1678
spec 13237 3291 13238
spec 13232 12552 13239
subst 13222 13223 13056 13229 13240
refl 13218
law 13242
subst 13221 13217 13056 13241 13243
+ 13209 1
+ 17 12218
= 13245 13246
spec 10159 4208 10160
spec 13247 13212 13248
subst 13216 13218 13057 13244 13249
* 51 13207
* 17 13207
+ 13251 13252
* 51 13209
* 117 13209
+ 13254 13255
= 13256 1
+ 13207 13252
+ 13209 13255
= 13259 13245
= 13255 1
+ 69 12686
* 117 4187
+ 526 13263
= 13264 1
+ 3291 12686
+ 3524 13263
= 13267 12250
= 13263 1
* 3291 117
spec 12319 117 12320
* 526 132
= 13272 3004
refl 12696
law 13274
subst 13273 69 3291 12453 13275
= 1 13272
spec 12594 117 12595
subst 13277 12696 12686 13278 13275
subst 13269 12696 13270 13276 13279
subst 13269 13270 12552 13271 13280
refl 13266
law 13282
subst 13268 12686 12552 13281 13283
+ 1 13263
= 13264 13285
refl 13262
law 13287
subst 13286 69 3291 12453 13288
subst 13265 13266 13212 13284 13289
* 117 25
+ 526 348
= 13291 13292
spec 11073 5 11074
spec 13293 4208 13294
subst 13261 13262 13212 13290 13295
refl 13258
law 13297
subst 13260 13252 13212 13296 13298
+ 1 13255
= 13256 13300
= 13254 1
+ 246 12355
* 51 4187
+ 2397 13304
= 13305 1
+ 5 12355
+ 17 13304
= 13308 25
spec 56 4208 1678
refl 13307
law 13311
subst 13309 12355 4208 13310 13312
+ 1 13304
= 13305 13314
refl 13303
law 13316
subst 13315 246 5 11646 13317
subst 13306 13307 13207 13313 13318
spec 11653 4208 11659
subst 13302 13303 13207 13319 13320
refl 13253
law 13322
subst 13301 13251 13207 13321 13323
subst 13257 13258 13213 13299 13324
spec 13189 13207 13190
subst 13211 13253 13213 13325 13326
subst 13211 13213 13057 13250 13327
* 5113 4421
* 5115 12893
= 13330 11733
= 12893 1
* 5115 5
* 5171 17
= 13334 1
+ 246 153
+ 2397 151
= 13337 1
+ 5 153
+ 17 151
= 13340 25
refl 13339
law 13342
subst 13341 153 4208 4224 13343
+ 1 151
= 13337 13345
refl 13336
law 13347
subst 13346 246 5 11646 13348
subst 13338 13339 13207 13344 13349
spec 11753 5 11754
subst 13335 13336 13207 13350 13351
= 12893 1411
refl 4421
law 13354
subst 13353 305 5115 11234 13355
subst 13332 13333 13207 13352 13356
refl 13329
law 13358
subst 13331 4421 13207 13357 13359
* 1 12893
= 13044 13361
refl 13038
law 13363
subst 13362 173 5113 5161 13364
subst 13046 13329 13208 13360 13365
subst 13046 13208 13057 13328 13366
subst 13046 13057 13048 13206 13367
subst 13046 13048 6879 13054 13368
subst 13045 13038 6879 13369 13364
* 8443 1
= 13371 12919
= 1 13041
= 13041 1
* 689 305
* 13375 6879
* 261 737
* 13377 8443
* 1 8443
= 13378 13379
= 1782 4945
spec 66 689 1678
spec 13381 305 13382
refl 13376
law 13384
subst 13380 13375 6879 13383 13385
= 1 13378
* 13377 1
* 261 746
= 13388 13389
* 281 5
* 13391 1
* 281 59
= 13392 13393
all 13394
spec 86 689 1678
spec 13395 305 13396
spec 13390 6879 13397
subst 13387 13376 13039 13398 13385
subst 13374 13376 12860 13386 13399
refl 13039
law 13401
subst 13373 13039 12860 13400 13402
refl 12861
law 13404
subst 13372 12860 13039 13403 13405
subst 13043 6879 13038 13370 13406
* 12893 1
* 7442 13408
* 13044 1782
= 13409 13410
* 7488 59
* 743 2207
= 13412 13413
all 13414
* 5805 59
* 309 70
= 13416 13417
all 13418
all 13419
spec 532 173 1678
spec 13420 689 13421
spec 13415 4421 13422
spec 13411 12902 13423
subst 13037 13040 12861 13407 13424
refl 12923
law 13426
subst 13036 12923 12861 13425 13427
refl 12917
law 13429
subst 13035 12861 12923 13428 13430
subst 12922 12925 12908 13033 13431
+ 12914 1
= 12915 13433
refl 12913
law 13435
subst 13434 12859 12862 1678 13436
subst 12916 12917 12908 13432 13437
+ 12895 1
* 8444 13439
+ 12914 13011
= 13440 13441
* 12883 8
+ 12884 13017
= 13443 13444
all 13445
spec 74 6880 1678
spec 13446 12903 13447
spec 13442 1 13448
subst 12911 12913 12908 13438 13449
mp 12909 12910 13450
intro 13451
mp 12901 12905 13452
intro 13453
mp 12892 1678 13454
intro 13455
gen 13456
mp 12865 12881 13457
intro 13458
dne 13459
mp 12858 1678 13460
intro 13461
gen 13462
mp 12754 12849 13463
intro 13464
dne 13465
mp 12751 1678 13466
intro 13467
gen 13468
mp 555 1678 13469
intro 13470
dne 13471
intro 13472
intro 13473
intro 13474
intro 13475
gen 13476
gen 13477
gen 13478
gen 13479
mp 578 12741 13480
intro 13481
* 4185 69
= 13483 1
* 117 83
* 117 69
* 132 13486
= 13487 1
* 117 11172
* 151 153
= 1 13490
spec 4230 70 4237
refl 528
law 13493
subst 13491 528 13489 13492 13494
= 13487 1459
= 13486 1
* 17 153
= 1 13498
= 13498 1
= 13498 70
refl 11172
law 13502
subst 13501 70 1411 12305 13503
subst 13500 12684 12548 12705 13504
subst 13499 11172 12548 13505 13503
* 17 64
= 13086 1
* 1 69
= 13095 59
refl 13509
law 13511
subst 13510 69 3291 12453 13512
* 1411 5
spec 12297 5 12298
* 70 5
= 13103 1411
refl 13516
law 13518
subst 13517 70 1411 12305 13519
= 1 13103
spec 4215 5 12310
subst 13521 13516 13507 13522 13519
subst 13508 13516 13514 13520 13523
subst 13508 13514 13509 13515 13524
subst 13508 13509 12548 13513 13525
= 13486 348
refl 83
law 13528
subst 13527 59 64 12278 13529
subst 13497 13507 12548 13526 13530
subst 13497 12548 11172 13506 13531
refl 13485
law 13533
subst 13496 83 11172 13532 13534
subst 13488 13489 528 13495 13535
spec 11568 59 11569
subst 13484 13485 528 13536 13537
gen 13538
gen 13539
gen 13540
gen 13541
mp 533 13482 13542
intro 13543
spec 515 1 1678
mp 424 13545 1678
* 173 1
* 17 12184
s 13548
= 13547 13549
imp 13550 89
all 13551
imp 13552 89
s 59
* 6 13554
= 13555 519
spec 13551 13554 1678
s 64
* 198 13558
* 1 1
* 1 13560
s 13561
= 13559 13562
subst 1851 5 198 1678 1853
* 6 5
s 13565
* 7121 13566
= 13567 1
+ 13560 13561
+ 13560 13569
+ 13560 13570
+ 1 13571
+ 1 13572
+ 1 13573
+ 51 13574
+ 51 13575
* 198 198
* 198 13577
s 13578
* 6 6
* 6 13580
s 13581
= 1 13582
= 13582 1
+ 13575 51
+ 517 518
+ 517 13586
+ 517 13587
+ 5 13588
+ 5 13589
+ 5 13590
+ 51 13591
+ 13592 51
= 13593 1
+ 13574 51
+ 51 13595
+ 13591 51
+ 51 13597
= 13598 411
= 13597 1
+ 51 13573
+ 1 13601
spec 11689 13573 11691
+ 13573 51
+ 1 13604
+ 13590 51
+ 5 13606
= 13607 8
= 13606 1
+ 51 13572
+ 1 13610
spec 11689 13572 11691
+ 13572 51
+ 1 13613
+ 13589 51
+ 5 13615
= 13616 8
= 13615 1
+ 51 13571
+ 1 13619
spec 11689 13571 11691
+ 13571 51
+ 1 13622
+ 13588 51
+ 5 13624
= 13625 8
= 13624 1
+ 51 13570
+ 13560 13628
+ 517 411
+ 517 1
+ 51 13631
= 13630 13632
+ 12184 8
+ 12184 1
+ 5 13635
= 13634 13636
all 13637
spec 34 13560 1678
spec 13638 51 13639
spec 13633 13570 13640
+ 13570 51
+ 13560 13642
+ 13587 51
+ 517 13644
= 13645 13631
= 13644 1
+ 51 13569
+ 13560 13648
spec 13633 13569 13640
+ 13569 51
+ 13560 13651
+ 13586 51
+ 517 13653
= 13654 13631
= 13653 1
+ 51 13561
+ 13560 13657
spec 13633 13561 13640
+ 13561 51
+ 13560 13660
+ 518 51
+ 517 13662
= 13663 13631
+ 518 1
+ 1 518
= 13665 13666
spec 15 13561 1678
spec 13667 51 13668
refl 13661
law 13670
subst 13664 13660 13657 13669 13671
+ 13586 1
+ 517 13665
= 13673 13674
+ 12184 5
+ 13676 1
= 13677 13634
all 13678
spec 23 13560 1678
spec 13679 13561 13680
spec 13675 51 13681
subst 13656 13661 13658 13672 13682
subst 13656 13658 13648 13659 13683
refl 13652
law 13685
subst 13655 13651 13648 13684 13686
+ 13587 1
+ 517 13673
= 13688 13689
spec 13679 13569 13680
spec 13690 51 13691
subst 13647 13652 13649 13687 13692
subst 13647 13649 13628 13650 13693
refl 13643
law 13695
subst 13646 13642 13628 13694 13696
+ 13588 1
+ 517 13688
= 13698 13699
spec 13679 13570 13680
spec 13700 51 13701
subst 13627 13643 13629 13697 13702
subst 13627 13629 13619 13641 13703
refl 13623
law 13705
subst 13626 13622 13619 13704 13706
+ 13589 1
+ 5 13698
= 13708 13709
spec 22 13571 10201
spec 13710 51 13711
subst 13618 13623 13620 13707 13712
subst 13618 13620 13610 13621 13713
refl 13614
law 13715
subst 13617 13613 13610 13714 13716
+ 13590 1
+ 5 13708
= 13718 13719
spec 22 13572 10201
spec 13720 51 13721
subst 13609 13614 13611 13717 13722
subst 13609 13611 13601 13612 13723
refl 13605
law 13725
subst 13608 13604 13601 13724 13726
+ 13591 1
+ 5 13718
= 13728 13729
spec 22 13573 10201
spec 13730 51 13731
subst 13600 13605 13602 13727 13732
subst 13600 13602 13575 13603 13733
refl 13596
law 13735
subst 13599 13595 13575 13734 13736
+ 13592 1
+ 51 13728
= 13738 13739
spec 12233 13574 12234
spec 13740 51 13741
subst 13594 13596 13576 13737 13742
s 13575
= 1 13593
+ 13575 0
s 13746
+ 13592 0
s 13748
= 13749 198
add0 13575
law 13751
refl 13747
law 13753
subst 13750 13746 13575 13752 13754
addS 13575 0
law 13756
subst 13594 13747 13744 13755 13757
refl 13585
law 13759
subst 13745 13585 13744 13758 13760
= 13582 198
= 13581 1
+ 1 13560
+ 1 13764
+ 51 13765
* 411 13766
+ 5 517
+ 5 13768
+ 51 13769
* 10416 13770
= 13771 1
+ 1 13570
+ 13766 13773
+ 5 13587
+ 13770 13775
= 13776 1
+ 13765 13773
+ 51 13778
+ 13769 13775
+ 51 13780
= 13781 411
= 13780 1
+ 13764 13773
+ 1 13784
+ 13768 13775
+ 5 13786
= 13787 8
= 13786 1
+ 13560 13773
+ 1 13790
+ 517 13775
+ 5 13792
= 13793 8
+ 517 8
+ 5 13631
= 13795 13796
spec 13638 1 13639
spec 13797 13570 13798
refl 13791
law 13800
subst 13794 13790 13572 13799 13801
+ 13768 1
= 13803 13796
spec 22 13560 10201
spec 13804 13773 13805
subst 13789 13791 13573 13802 13806
refl 13785
law 13808
subst 13788 13784 13573 13807 13809
+ 13769 1
+ 5 13803
= 13811 13812
spec 22 13764 10201
spec 13813 13773 13814
subst 13783 13785 13574 13810 13815
refl 13779
law 13817
subst 13782 13778 13574 13816 13818
+ 13770 1
+ 51 13811
= 13820 13821
spec 12233 13765 12234
spec 13822 13773 13823
subst 13777 13779 13575 13819 13824
* 51 13766
* 1 13766
+ 13826 13827
* 51 13770
* 5 13770
+ 13829 13830
= 13831 1
+ 13766 13827
+ 13770 13830
= 13834 13820
= 13830 1
* 1 13765
+ 52 13837
* 5 13769
+ 10252 13839
= 13840 1
+ 1 13837
+ 5 13839
= 13843 8
= 13839 1
* 1 13764
+ 13560 13846
* 5 13768
+ 517 13848
= 13849 13631
* 5 8
+ 517 59
= 13851 13852
spec 73 1 10305
spec 13853 13560 13854
refl 13847
law 13856
subst 13850 13846 13569 13855 13857
spec 13853 13764 13854
subst 13845 13847 13570 13858 13859
refl 13842
law 13861
subst 13844 13837 13570 13860 13862
+ 1 13839
= 13840 13864
refl 13838
law 13866
subst 13865 52 1 10313 13867
subst 13841 13842 13773 13863 13868
spec 10320 13765 10321
subst 13836 13838 13773 13869 13870
refl 13833
law 13872
subst 13835 13827 13773 13871 13873
+ 1 13830
= 13831 13875
= 13829 1
* 51 13765
+ 12352 13878
* 51 13769
+ 12352 13880
= 13881 1
+ 51 13878
+ 51 13880
= 13884 411
= 13880 1
* 51 13764
+ 55 13887
* 51 13768
+ 246 13889
= 13890 1
+ 1 13887
+ 5 13889
= 13893 8
= 13889 1
* 51 13560
+ 55 13896
* 51 517
+ 246 13898
= 13899 1
+ 1 13896
+ 5 13898
= 13902 8
spec 56 13560 1678
refl 13901
law 13905
subst 13903 13896 13560 13904 13906
+ 1 13898
= 13899 13908
refl 13897
law 13910
subst 13909 55 1 10791 13911
subst 13900 13901 13764 13907 13912
spec 11657 1 11658
spec 11656 13560 13914
subst 13895 13897 13764 13913 13915
refl 13892
law 13917
subst 13894 13887 13764 13916 13918
+ 1 13889
= 13890 13920
refl 13888
law 13922
subst 13921 55 1 10791 13923
subst 13891 13892 13765 13919 13924
spec 11656 13764 13914
subst 13886 13888 13765 13925 13926
refl 13883
law 13928
subst 13885 13878 13765 13927 13929
+ 1 13880
= 13881 13931
refl 13879
law 13933
subst 13932 12352 51 12367 13934
subst 13882 13883 13766 13930 13935
spec 12374 13765 12375
subst 13877 13879 13766 13936 13937
refl 13828
law 13939
subst 13876 13826 13766 13938 13940
subst 13832 13833 13774 13874 13941
spec 10420 1 10421
spec 10419 13766 13943
subst 13772 13828 13774 13942 13944
subst 13772 13774 13575 13825 13945
* 411 13577
* 10416 13580
= 13948 10417
= 13580 1
* 411 411
* 10416 10416
= 13952 1
+ 411 13764
spec 12232 13764 12815
* 1 411
+ 12372 13956
* 51 10416
* 5 10416
+ 13958 13959
= 13960 1
+ 411 13956
+ 10416 13959
= 13963 12231
= 13959 1
+ 52 13560
+ 10252 517
+ 1 517
= 13967 13968
refl 13966
law 13970
subst 13969 52 1 10313 13971
spec 10320 1 10321
subst 13965 13966 13764 13972 13973
refl 13962
law 13975
subst 13964 13956 13764 13974 13976
+ 1 13959
= 13960 13978
= 13958 1
+ 12352 246
= 13981 1
+ 51 55
+ 51 246
= 13984 411
refl 13983
law 13986
subst 13985 55 1 10791 13987
+ 1 246
= 13981 13989
refl 12373
law 13991
subst 13990 12352 51 12367 13992
subst 13982 13983 411 13988 13993
spec 12374 1 12375
subst 13980 12373 411 13994 13995
refl 13957
law 13997
subst 13979 12372 411 13996 13998
subst 13961 13962 13954 13977 13999
spec 10419 411 13943
subst 13953 13957 13954 14000 14001
subst 13953 13954 13766 13955 14002
* 411 198
* 10416 6
= 14005 10417
refl 14004
law 14007
subst 14006 198 411 12838 14008
* 1 6
= 13580 14010
refl 13577
law 14012
subst 14011 198 411 12838 14013
subst 13950 14004 13951 14009 14014
subst 13950 13951 13766 14003 14015
refl 13947
law 14017
subst 13949 13577 13766 14016 14018
* 1 13580
= 13581 14020
refl 13578
law 14022
subst 14021 198 411 12838 14023
subst 13763 13947 13767 14019 14024
subst 13763 13767 13575 13946 14025
refl 13579
law 14027
subst 13762 13578 13575 14026 14028
subst 13584 13744 13585 13761 14029
subst 13584 13585 13576 13743 14030
subst 13583 13579 13576 14031 14028
+ 51 411
+ 51 13764
* 14033 14034
+ 51 10416
+ 51 13768
* 14036 14037
= 14038 1
+ 1 13773
+ 51 14040
+ 14034 14041
+ 5 13775
+ 51 14043
+ 14037 14044
= 14045 1
+ 13764 14041
+ 51 14047
+ 13768 14044
+ 51 14049
= 14050 411
= 14049 1
+ 13560 14041
+ 1 14053
+ 517 14044
+ 5 14055
= 14056 8
= 14055 1
+ 13560 14040
+ 51 14059
+ 517 14043
+ 51 14061
= 14062 411
= 14061 1
spec 13797 13773 13798
subst 14064 13791 13573 13802 14065
refl 14060
law 14067
subst 14063 14059 13573 14066 14068
spec 13633 14040 13640
subst 14058 14060 13601 14069 14070
refl 14054
law 14072
subst 14057 14053 13601 14071 14073
spec 13804 14041 13805
subst 14052 14054 13602 14074 14075
subst 14052 13602 13575 13603 14076
refl 14048
law 14078
subst 14051 14047 13575 14077 14079
+ 14037 1
+ 51 13803
= 14081 14082
spec 12233 13764 12234
spec 14083 14041 14084
subst 14046 14048 13576 14080 14085
* 51 14034
* 411 14034
+ 14087 14088
* 51 14037
* 10416 14037
+ 14090 14091
= 14092 1
+ 14034 14088
+ 14037 14091
= 14095 14081
= 14091 1
+ 1 13569
+ 14034 14098
+ 5 13586
+ 14037 14100
= 14101 1
+ 13764 14098
+ 51 14103
+ 13768 14100
+ 51 14105
= 14106 411
= 14105 1
+ 13560 14098
+ 1 14109
+ 517 14100
+ 5 14111
= 14112 8
spec 13797 13569 13798
refl 14110
law 14115
subst 14113 14109 13773 14114 14116
spec 13804 14098 13805
subst 14108 14110 14040 14117 14118
refl 14104
law 14120
subst 14107 14103 14040 14119 14121
spec 14083 14098 14084
subst 14102 14104 14041 14122 14123
* 1 14034
+ 14087 14125
* 5 14037
+ 14090 14127
= 14128 1
+ 14034 14125
+ 14037 14127
= 14131 14081
= 14127 1
+ 52 13846
+ 10252 13848
= 14135 1
+ 1 13846
+ 5 13848
= 14138 8
refl 14137
law 14140
subst 14139 13846 13569 13855 14141
+ 1 13848
= 14135 14143
refl 14134
law 14145
subst 14144 52 1 10313 14146
subst 14136 14137 14098 14142 14147
spec 10320 13764 10321
subst 14133 14134 14098 14148 14149
refl 14130
law 14151
subst 14132 14125 14098 14150 14152
+ 1 14127
= 14128 14154
= 14090 1
+ 12352 13887
+ 12352 13889
= 14158 1
+ 51 13887
+ 51 13889
= 14161 411
refl 14160
law 14163
subst 14162 13887 13764 13916 14164
= 14158 13920
refl 14157
law 14167
subst 14166 12352 51 12367 14168
subst 14159 14160 14034 14165 14169
spec 12374 13764 12375
subst 14156 14157 14034 14170 14171
refl 14126
law 14173
subst 14155 14087 14034 14172 14174
subst 14129 14130 14099 14153 14175
spec 10419 14034 13943
subst 14097 14126 14099 14176 14177
subst 14097 14099 14041 14124 14178
refl 14094
law 14180
subst 14096 14088 14041 14179 14181
+ 1 14091
= 14092 14183
refl 14089
law 14185
subst 14184 14087 14034 14172 14186
subst 14093 14094 14042 14182 14187
* 14036 1
+ 55 10417
= 14189 14190
spec 10420 411 10421
spec 14191 14034 14192
subst 14039 14089 14042 14188 14193
subst 14039 14042 13576 14086 14194
* 198 1
s 14196
* 14033 14197
* 14036 13566
= 14199 14189
= 13566 1
+ 13764 51
+ 13768 51
= 14203 1
+ 51 13560
+ 1 14205
spec 11689 13560 11691
+ 13560 51
+ 1 14208
+ 517 51
+ 5 14210
= 14211 8
= 13631 13968
spec 15 13560 1678
spec 14213 51 14214
refl 14209
law 14216
subst 14212 14208 14205 14215 14217
spec 13804 51 13805
subst 14204 14209 14206 14218 14219
subst 14204 14206 14034 14207 14220
s 13764
= 1 14203
+ 13764 0
s 14224
+ 13768 0
s 14226
= 14227 198
add0 13764
law 14229
refl 14225
law 14231
subst 14228 14224 13764 14230 14232
addS 13764 0
law 14234
subst 14204 14225 14222 14233 14235
refl 14202
law 14237
subst 14223 14202 14222 14236 14238
= 13566 198
= 13565 1
* 411 1
* 10416 5
= 14243 1
+ 55 13560
+ 246 517
= 14246 13968
refl 14245
law 14248
subst 14247 55 1 10791 14249
spec 10419 1 13943
subst 14244 14245 13764 14250 14251
= 13565 64
refl 14196
law 14254
subst 14253 198 411 12838 14255
subst 14241 14242 13764 14252 14256
refl 14197
law 14258
subst 14240 14196 13764 14257 14259
subst 14201 14222 14202 14239 14260
subst 14201 14202 14034 14221 14261
refl 14198
law 14263
subst 14200 14197 14034 14262 14264
* 1 13566
= 13567 14266
s 198
= 7121 1
+ 411 51
+ 10416 51
= 14271 1
+ 51 12819
+ 51 12790
= 14274 411
refl 14273
law 14276
subst 14275 12819 411 12821 14277
spec 12232 51 12815
subst 14272 14273 14033 14278 14279
s 411
= 1 14271
+ 411 0
s 14283
+ 10416 0
s 14285
= 14286 198
add0 411
law 14288
refl 14284
law 14290
subst 14287 14283 411 14289 14291
addS 411 0
law 14293
subst 14272 14284 14281 14292 14294
refl 14270
law 14296
subst 14282 14270 14281 14295 14297
= 7121 198
refl 14268
law 14300
subst 14299 198 411 12838 14301
subst 14269 14281 14270 14298 14302
subst 14269 14270 14033 14280 14303
* 14268 14197
refl 14305
law 14306
subst 14267 14268 14033 14304 14307
subst 13568 14198 14035 14265 14308
subst 13568 14035 13576 14195 14309
subst 13568 13576 13579 14032 14310
subst 13563 198 5 13564 14311
mp 13556 13557 14312
intro 14313
mp 13553 1678 14314
intro 14315
gen 14316
mp 201 13546 14317
intro 14318
dne 14319
intro 14320
gen 14321
mp 525 13544 14322
intro 14323
spec 203 1 1678
imp 424 1952
spec 194 0 1678
spec 14326 1 14327
mp 424 14328 1678
mp 1951 14329 1875
intro 14330
mp 197 14325 14331
intro 14332
gen 14333
mp 516 14324 14334
intro 14335
imp 503 89
all 14337
= 8837 17
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 791 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
* 198 5
spec 493 14349 1678
spec 14348 17 14350
imp 799 89
all 14352
imp 14353 89
spec 14352 1 1678
imp 8844 799
* 558 1
+ 14357 5
= 14358 689
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 6604 14363
imp 14364 89
imp 14365 6613
all 14366
= 496 261
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
imp 271 14372
imp 14373 89
= 261 273
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 271 14379
imp 14380 89
imp 14374 14381
all 14382
all 14383
spec 507 117 1678
spec 14384 17 14385
spec 14367 5 14386
spec 14356 1 14387
mp 503 14388 1678
mp 280 14355 14389
intro 14390
mp 14354 1678 14391
intro 14392
gen 14393
mp 14338 14351 14394
intro 14395
dne 14396
gen 14397
gen 14398
gen 14399
mp 514 14336 14400
intro 14401
mp 502 1678 8983
intro 14403
dne 14404
mp 271 1678 14405
mp 500 1678 1678
intro 14407
intro 14408
mp 502 1678 14409
intro 14410
dne 14411
spec 641 1 1678
= 1 8996
subst 14414 496 132 1678 9007
subst 3548 496 273 9008 14415
mp 274 14413 14416
intro 14417
mp 643 1678 14418
intro 14419
gen 14420
mp 499 14412 14421
intro 14422
dne 14423
mp 277 14406 14424
intro 14425
intro 14426
gen 14427
gen 14428
gen 14429
gen 14430
mp 508 14402 14431
intro 14432
= 482 173
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 480 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 492 14443
all 14444
= 7 173
imp 14446 89
all 14447
imp 14448 89
+ 13547 5
= 14450 0
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14449 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
ind 492
+ 58 0
= 14462 0
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 415 14467
imp 14468 89
spec 14458 0 1678
mp 415 1678 12756
* 198 0
+ 14472 0
= 14473 0
spec 14464 0 1678
* 6 0
+ 14476 0
= 14477 1
mul0 198
law 14479
add0 14472
law 14481
subst 14478 14472 0 14480 14482
mp 14474 14475 14483
intro 14484
mp 14466 14471 14485
intro 14486
mp 14469 14470 14487
intro 14488
mp 14460 14461 14489
+ 746 5
= 14491 305
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 11856 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
mp 486 1678 1678
intro 14502
intro 14503
mp 488 1678 14504
intro 14505
dne 14506
+ 9045 5
= 14508 737
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 11943 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
= 6 305
imp 14519 89
= 6818 737
imp 14521 89
all 14522
imp 14523 89
+ 746 173
= 14525 305
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14524 14530
imp 14531 89
spec 14516 6 1678
imp 12789 89
= 6823 5
imp 14535 89
all 14536
imp 14537 89
imp 14534 14538
imp 6001 14539
spec 215 6 1678
spec 14540 305 14541
mp 8166 14542 1678
mp 14520 14543 1678
mp 14524 1678 14544
+ 481 6
= 14546 173
spec 14527 1 1678
+ 743 173
= 14549 1
s 482
s 9029
= 14552 198
refl 14551
law 14554
subst 14553 482 17 1678 14555
addS 481 5
law 14557
subst 14550 14551 173 14556 14558
mp 14547 14548 14559
intro 14560
mp 14529 14545 14561
intro 14562
mp 14532 14533 14563
intro 14564
mp 14518 1678 14565
intro 14566
+ 746 0
= 14568 305
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 9775 14573
imp 14574 89
spec 14516 0 1678
spec 415 117 1678
mp 9775 1678 14577
* 305 198
+ 14579 0
= 14580 173
spec 14570 198 1678
+ 9468 0
= 14583 1
+ 481 305
= 9309 1
+ 64 1
+ 64 173
= 14587 14588
= 1 737
= 1 173
refl 6
law 14592
subst 14591 6 305 1678 14593
refl 305
law 14595
subst 14590 305 6 14594 14596
+ 58 6
refl 14598
law 14599
subst 14589 6 305 14597 14600
subst 14586 14546 173 14559 14601
mulS 305 1
law 14603
add0 14579
law 14605
subst 14584 14579 14585 14604 14606
subst 14584 14585 173 14602 14607
mp 14581 14582 14608
intro 14609
mp 14572 14578 14610
intro 14611
mp 14575 14576 14612
intro 14613
mp 14518 1678 14614
intro 14615
mp 14520 14567 14616
intro 14617
dne 14618
mp 14518 1678 14619
intro 14620
gen 14621
mp 485 14507 14622
intro 14623
dne 14624
intro 14625
mp 488 1678 9199
intro 14627
dne 14628
mp 480 14626 14629
mp 14501 1678 14630
intro 14631
gen 14632
mp 491 1678 14633
intro 14634
dne 14635
intro 14636
gen 14637
mp 14445 14490 14638
gen 14639
mp 494 14433 14640
intro 14641
= 8 305
imp 14643 89
all 14644
imp 14645 89
imp 14646 462
imp 424 14647
all 14648
imp 14649 466
imp 14650 89
imp 14651 89
imp 424 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 474 14657
all 14658
imp 221 89
all 14660
imp 14661 89
imp 14662 462
imp 424 14663
all 14664
imp 14665 205
imp 14666 89
imp 14667 89
imp 424 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
ind 474
= 59 173
imp 14675 89
all 14676
imp 14677 89
imp 14662 14678
imp 424 14679
all 14680
imp 107 89
imp 14681 14682
imp 14683 89
imp 14684 89
imp 415 14685
imp 14686 89
spec 14671 198 1678
= 411 0
imp 14689 89
all 14690
imp 14691 89
spec 186 0 1678
imp 113 424
imp 420 14694
all 14695
spec 130 51 1678
spec 14696 1 14697
spec 14695 0 14698
mp 424 14699 1678
mp 14662 14700 1678
mp 14692 14693 14701
intro 14702
dne 14703
intro 14704
intro 14705
gen 14706
mp 14681 1678 14707
mp 107 14708 8819
intro 14709
mp 14684 14471 14710
intro 14711
mp 14687 14688 14712
intro 14713
mp 14673 14674 14714
= 8 737
imp 14716 89
all 14717
imp 14718 89
imp 14719 462
imp 424 14720
all 14721
imp 810 89
imp 14722 14723
imp 14724 89
imp 14725 89
imp 424 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
* 5 173
= 411 14732
imp 14733 89
all 14734
imp 14735 89
* 17 305
= 59 14737
imp 14738 89
all 14739
imp 14740 89
imp 14646 14741
imp 424 14742
all 14743
= 118 14732
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14744 14749
imp 14750 89
imp 14751 89
imp 14736 14752
imp 14753 89
spec 14729 14010 1678
= 411 173
imp 14756 89
all 14757
imp 14758 89
spec 431 1 1678
spec 430 6 14760
mp 424 14761 1678
spec 415 5 1678
mp 14759 14762 14763
mp 14736 1678 14764
imp 14591 89
= 70 117
imp 14767 89
all 14768
imp 14769 89
= 70 153
imp 14771 89
all 14772
imp 14773 89
imp 14770 14774
spec 443 1 1678
spec 442 5 14776
spec 14775 173 14777
imp 541 593
imp 424 14779
spec 14780 1 1678
mp 424 14781 1678
spec 445 17 12066
spec 214 173 9565
mp 14646 14784 1678
mp 14766 14785 1678
mp 480 14783 14786
mp 458 14782 14787
mp 462 14778 14788
mp 14741 1678 14789
intro 14790
= 64 14732
spec 14739 5 1678
= 1411 14737
subst 1850 1 173 1678 1866
* 1 305
= 481 14796
spec 66 173 1678
spec 14797 5 14798
subst 14794 173 1 14795 14799
mp 14792 14793 14800
intro 14801
mp 14741 1678 14802
intro 14803
mp 14766 14791 14804
intro 14805
dne 14806
intro 14807
intro 14808
gen 14809
mp 14744 1678 14810
= 8 14732
imp 14812 89
all 14813
imp 14814 89
spec 1939 1 1940
spec 9720 14010 14816
mp 126 14817 1678
spec 453 1 1678
spec 452 6 14819
mp 14759 14820 14763
mp 14815 14818 14821
mp 14748 14811 14822
intro 14823
mp 14751 14765 14824
intro 14825
mp 14754 14755 14826
intro 14827
intro 14828
mp 126 1678 1678
intro 14830
intro 14831
mp 467 1678 14832
intro 14833
dne 14834
mp 126 14829 14835
intro 14836
mp 465 1678 1678
intro 14838
intro 14839
mp 467 1678 14840
intro 14841
dne 14842
mp 465 14837 14843
intro 14844
mp 468 1678 1678
intro 14846
intro 14847
mp 470 1678 14848
intro 14849
dne 14850
mp 468 14845 14851
intro 14852
mp 470 1678 8123
intro 14854
dne 14855
mp 424 14853 14856
intro 14857
mp 471 14858 1678
mp 14731 1678 14859
intro 14860
gen 14861
mp 473 1678 14862
intro 14863
dne 14864
intro 14865
gen 14866
mp 14659 14715 14867
gen 14868
mp 476 14642 14869
intro 14870
+ 10255 1
= 14872 69
imp 14873 89
all 14874
imp 14875 89
= 25 10255
imp 14877 89
all 14878
imp 14879 89
= 118 11060
imp 14881 89
all 14882
imp 14883 89
+ 11060 1
= 14885 5
imp 14886 89
all 14887
imp 14888 89
imp 14889 126
imp 14884 14890
spec 9721 10252 9722
spec 14891 59 14892
= 5 10252
spec 9572 10252 9573
= 1 10255
refl 10252
law 14897
subst 14896 10252 5 4836 14898
mp 14894 14895 14899
mp 14880 14893 14900
= 14885 153
imp 14902 89
all 14903
imp 14904 89
imp 424 14905
imp 11878 14906
= 152 1943
imp 14908 89
all 14909
imp 14910 89
imp 113 14911
imp 9767 14912
all 14913
+ 4243 1
= 14915 153
imp 14916 89
all 14917
imp 14918 89
imp 113 14919
imp 2484 14920
all 14921
all 14922
spec 162 5 1678
spec 14923 5 14924
spec 14914 51 14925
spec 14907 1 14926
mp 8158 14927 8160
mp 424 14928 1678
mp 14876 14901 14929
intro 14930
gen 14931
gen 14932
mp 454 14871 14933
intro 14934
+ 5141 1
= 14936 12790
imp 14937 89
all 14938
imp 14939 89
= 5196 18
imp 14941 89
all 14942
imp 14943 89
imp 14944 1361
all 14945
spec 171 5 1678
spec 14946 1 14947
spec 169 51 14948
= 174 12790
imp 14950 89
all 14951
imp 14952 89
= 14936 173
imp 14954 89
all 14955
imp 14956 89
+ 5146 1
= 14958 305
imp 14959 89
all 14960
imp 14961 89
= 14958 5
imp 14963 89
all 14964
imp 14965 89
imp 6001 14966
imp 14962 14967
+ 5183 1
= 14969 17
imp 14970 89
all 14971
imp 14972 89
= 14969 5
imp 14974 89
all 14975
imp 14976 89
imp 113 14977
imp 14973 14978
all 14979
spec 130 12790 1678
spec 14980 6 14981
spec 14968 12819 14982
= 12790 6
imp 12793 14966
spec 115 12790 1678
spec 14985 6 14986
subst 14591 6 10416 12808 14593
subst 12793 10416 6 14988 12791
mp 14984 14987 14989
mp 14957 14983 14990
= 7 12790
imp 14992 89
all 14993
imp 14994 89
= 306 173
imp 14996 89
all 14997
imp 14998 89
imp 191 6001
imp 14999 15000
spec 6014 198 6015
spec 15001 12819 15002
mp 178 15003 1678
= 198 12819
imp 12818 191
spec 115 198 1678
spec 15006 12819 15007
subst 12822 12819 411 12821 12836
subst 12818 411 12819 15009 12838
mp 15005 15008 15010
mp 14995 15004 15011
mp 14953 14991 15012
mp 14940 14949 15013
intro 15014
gen 15015
gen 15016
mp 447 14935 15017
intro 15018
= 1459 526
imp 15020 89
all 15021
imp 15022 89
* 117 64
= 15024 69
spec 15021 64 1678
* 132 3291
= 15027 1
* 348 5
* 1943 17
= 15030 1411
refl 15029
law 15032
subst 15031 348 17 1678 15033
= 1 15030
spec 5063 5 5064
subst 15035 15029 15024 15036 15033
subst 15028 15029 69 15034 15037
mp 15025 15026 15038
intro 15039
mp 15023 1678 15040
intro 15041
gen 15042
mp 435 1678 15043
intro 15044
dne 15045
intro 15046
gen 15047
gen 15048
gen 15049
mp 444 15019 15050
intro 15051
+ 12352 1
= 15053 69
imp 15054 89
all 15055
imp 15056 89
= 411 12352
imp 15058 89
all 15059
imp 15060 89
= 15053 5
imp 15062 89
all 15063
imp 15064 89
imp 15065 424
imp 15061 15066
spec 14696 12352 14697
spec 15067 59 15068
= 51 12352
= 51 1
imp 15071 424
spec 115 51 1678
spec 15072 12352 15073
= 1 12352
refl 12352
law 15076
subst 15075 12352 51 12367 15077
mp 15070 15074 15078
mp 15061 15069 15079
= 15053 153
imp 15081 89
all 15082
imp 15083 89
imp 424 15084
imp 670 15085
= 9786 1943
imp 15087 89
all 15088
imp 15089 89
imp 113 15090
imp 537 15091
all 15092
spec 9801 5 9802
spec 15093 51 15094
spec 15086 1 15095
mp 420 15096 1678
mp 424 15097 1678
mp 15057 15080 15098
intro 15099
intro 15100
gen 15101
gen 15102
mp 432 15052 15103
intro 15104
imp 102 415
spec 180 0 1678
spec 15106 1 15107
mp 102 15108 1957
gen 15109
mp 416 15105 15110
intro 15111
= 51 253
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 251 15117
imp 15118 89
= 51 273
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 271 15124
imp 15125 89
s 4203
+ 15127 1
= 15128 287
imp 15129 89
all 15130
imp 15131 89
+ 292 4203
= 51 15133
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 15132 15138
imp 15139 89
imp 15126 15140
imp 378 15141
all 15142
all 15143
imp 15119 89
imp 15144 15145
imp 15146 89
imp 15147 89
imp 15119 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
spec 407 51 1678
s 12352
= 245 15155
imp 15156 89
all 15157
imp 15158 89
* 1 15155
+ 15160 51
= 51 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15159 15166
imp 15167 89
* 173 51
s 15169
= 7 15170
imp 15171 89
all 15172
imp 15173 89
* 1 15170
+ 15175 5
= 51 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15174 15181
imp 15182 89
s 4208
+ 15184 1
* 285 51
s 15186
= 15185 15187
imp 15188 89
all 15189
imp 15190 89
* 1 15187
+ 15192 4208
= 51 15193
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 15191 15198
imp 15199 89
imp 15183 15200
imp 378 15201
all 15202
all 15203
imp 15168 89
imp 15204 15205
imp 15206 89
imp 15207 89
imp 15168 15208
imp 15209 89
spec 15151 51 1678
+ 244 0
= 15212 15155
spec 15157 0 1678
= 15212 1
+ 51 51
= 1 15155
= 15155 1
= 1 15216
= 15216 1
+ 51 0
s 15221
= 15222 198
add0 51
law 15224
refl 15222
law 15226
subst 15223 15221 51 15225 15227
addS 51 0
law 15229
subst 15220 15222 244 15228 15230
refl 15216
law 15232
subst 15219 15216 244 15231 15233
= 15155 198
refl 15155
law 15236
subst 15235 12352 51 12367 15237
subst 15218 244 15216 15234 15238
subst 15217 15155 15216 15239 15237
+ 15216 0
add0 15216
law 15242
= 15212 12824
refl 15212
law 15245
subst 15244 244 15216 15234 15246
subst 15215 15241 15216 15243 15247
subst 15215 15216 15155 15240 15248
mp 15213 15214 15249
intro 15250
mp 15159 1678 15251
* 0 15155
+ 15253 51
= 51 15254
spec 15163 0 1678
= 1 15254
= 15254 1
+ 0 51
spec 3 51 1678
= 15254 12819
= 15253 1
* 0 15216
spec 49 15216 1678
= 15253 48
refl 15253
law 15266
subst 15265 15155 15216 15239 15267
subst 15262 15263 0 15264 15268
refl 15254
law 15270
subst 15261 15253 0 15269 15271
subst 15258 15259 51 15260 15272
subst 15257 15254 51 15273 15271
mp 15255 15256 15274
intro 15275
mp 15165 15252 15276
intro 15277
mp 15168 1678 15278
mp 15204 1678 8222
mp 15168 15280 15278
intro 15281
mp 15207 15279 15282
intro 15283
mp 15210 15211 15284
intro 15285
mp 15153 15154 15286
intro 15287
gen 15288
mp 410 15112 15289
intro 15290
imp 1446 1265
imp 5549 337
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 347 1464
imp 1458 15298
imp 15299 89
imp 15297 15300
imp 15301 89
imp 15302 89
imp 2901 15303
imp 15304 89
imp 15305 89
imp 15292 15306
imp 15307 89
imp 15308 1265
imp 1380 240
imp 1311 337
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
imp 347 1320
imp 1280 15316
imp 15317 89
imp 15315 15318
imp 15319 89
imp 15320 89
imp 243 15321
imp 15322 89
imp 15323 89
imp 15310 15324
imp 15325 89
imp 15326 240
all 15327
spec 367 17 1678
spec 15328 5 15329
spec 15309 1 15330
mp 364 15331 1678
mp 240 1678 15332
intro 15333
gen 15334
mp 370 1678 15335
intro 15336
dne 15337
intro 15338
gen 15339
gen 15340
mp 374 15291 15341
intro 15342
mp 242 1678 1960
intro 15344
mp 355 1678 1678
intro 15346
intro 15347
mp 357 1678 15348
intro 15349
dne 15350
mp 355 15345 15351
intro 15352
mp 342 1678 1678
intro 15354
intro 15355
mp 357 1678 15356
intro 15357
dne 15358
mp 342 15353 15359
intro 15360
mp 358 1678 1678
intro 15362
intro 15363
mp 360 1678 15364
intro 15365
dne 15366
mp 358 15361 15367
intro 15368
mp 243 1678 1678
intro 15370
intro 15371
mp 360 1678 15372
intro 15373
dne 15374
mp 243 15369 15375
intro 15376
mp 361 1678 1678
intro 15378
intro 15379
mp 363 1678 15380
intro 15381
dne 15382
mp 361 15377 15383
intro 15384
mp 241 1678 1678
intro 15386
intro 15387
mp 363 1678 15388
intro 15389
dne 15390
mp 241 15385 15391
intro 15392
mp 364 15393 1678
intro 15394
gen 15395
gen 15396
gen 15397
mp 368 15343 15398
intro 15399
imp 122 89
= 226 225
= 225 4170
= 17 117
imp 15403 15404
imp 12761 15405
= 4170 226
imp 15407 1606
imp 1361 15408
all 15409
spec 231 5 1678
spec 15410 17 15411
spec 15406 1 15412
imp 14723 541
spec 211 17 1678
spec 15414 5 15415
mp 15401 15416 1678
mp 552 15413 15417
* 117 6
= 1 15419
refl 225
law 15421
subst 15420 225 226 1678 15422
mp 15402 15418 15423
subst 1851 5 17 15424 1853
mp 37 1678 15425
intro 15426
= 4170 225
imp 15428 5680
imp 137 15429
* 132 198
= 15431 226
imp 15432 2151
imp 1932 15433
all 15434
spec 231 17 1678
spec 15435 5 15436
spec 15430 1 15437
mp 122 15438 1678
mp 227 15439 1678
mp 37 1678 15440
intro 15441
mp 15401 15427 15442
intro 15443
dne 15444
intro 15445
gen 15446
gen 15447
gen 15448
mp 235 15400 15449
intro 15450
= 14010 0
= 132 133
= 1 10430
refl 4869
law 15455
subst 15454 4869 117 11224 15456
subst 15453 0 1 1875 15457
subst 2442 118 17 1678 15458
intro 15459
= 14587 0
= 10897 0
imp 15462 196
spec 223 64 1678
spec 15463 1 15464
+ 3291 5
= 15466 1
= 1 14732
mulS 1 5
law 15469
refl 14010
law 15471
subst 15468 14010 14587 15470 15472
subst 15467 14010 0 1678 15473
mp 15461 15465 15474
mp 196 15460 15475
intro 15476
+ 15419 14010
+ 15419 0
= 15478 15479
+ 1 14732
= 15481 12824
= 14732 0
imp 15482 15483
+ 1 14737
= 15485 13
= 14737 5
imp 15486 15487
all 15488
spec 46 14010 1678
spec 15489 0 15490
spec 15484 15419 15491
* 132 173
+ 15493 14732
= 15494 1
* 118 6
* 5195 173
= 15497 1
* 17 6
* 117 173
= 15500 1
+ 15493 0
= 1 15502
add0 15419
law 15504
refl 15479
law 15506
subst 15503 15479 15419 15505 15507
= 1 15493
refl 15419
law 15510
subst 15509 15419 15499 1678 15511
subst 15501 15419 15479 15508 15512
* 1 173
= 15497 15514
refl 15496
law 15516
subst 15515 118 17 1678 15517
subst 15498 15499 15479 15513 15518
+ 4208 117
+ 64 15520
+ 1 15521
= 1 15497
* 5142 10416
+ 5 132
* 15525 5113
= 15526 1
+ 1 64
+ 15528 15520
+ 13060 1
+ 5 10897
= 15530 15531
spec 22 64 10201
spec 15532 15520 15533
* 1 10416
* 117 10416
+ 15535 15536
* 5 5113
* 132 5113
+ 15538 15539
= 15540 1
+ 15528 15536
+ 13060 15539
= 15543 15530
= 15539 1
+ 117 4208
spec 10646 4208 10647
+ 11060 153
* 132 51
+ 15549 151
= 15550 1
+ 117 153
+ 132 151
= 15553 133
refl 15552
law 15555
subst 15554 153 4208 4224 15556
= 15550 13345
spec 53 117 1678
refl 15548
law 15560
subst 15558 11060 117 15559 15561
subst 15551 15552 15546 15557 15562
* 132 411
+ 15549 1459
= 15564 15565
spec 13130 51 13131
spec 15566 5 15567
subst 15545 15548 15546 15563 15568
subst 15545 15546 15520 15547 15569
refl 15542
law 15571
subst 15544 15536 15520 15570 15572
+ 1 15539
= 15540 15574
= 15538 1
+ 52 64
+ 10252 3291
+ 1 3291
= 15578 15579
refl 15577
law 15581
subst 15580 52 1 10313 15582
spec 10320 5 10321
subst 15576 15577 15528 15583 15584
refl 15537
law 15586
subst 15575 15535 15528 15585 15587
subst 15541 15542 15529 15573 15588
* 15525 1
+ 59 1459
= 15590 15591
spec 79 117 10331
spec 15592 10416 15593
subst 15527 15537 15529 15589 15594
subst 15527 15529 15522 15534 15595
* 5142 6
* 15525 173
= 15598 15590
refl 15597
law 15600
subst 15599 6 10416 12808 15601
spec 10646 1 10647
subst 15515 118 5142 15603 15517
subst 15498 15597 15524 15602 15604
subst 15498 15524 15522 15596 15605
subst 15523 15496 15522 15606 15517
+ 15520 15528
+ 4187 132
+ 15609 13060
= 15610 1
+ 64 117
+ 1 15612
+ 4208 15613
+ 3291 132
+ 5 15615
+ 4187 15616
= 15617 1
+ 4208 15612
+ 1 15619
+ 4187 15615
+ 5 15621
= 15622 8
+ 4187 10897
+ 3291 12218
= 15624 15625
spec 13237 64 13238
spec 15626 117 15627
refl 15620
law 15629
subst 15623 15619 15521 15628 15630
spec 13237 1 13238
spec 12220 15612 15632
subst 15618 15620 15522 15631 15633
+ 117 15528
+ 4208 15635
+ 132 13060
+ 4187 15637
= 15638 12218
= 15637 1
+ 117 64
+ 1 15641
+ 132 3291
+ 5 15643
= 15644 8
spec 10646 64 10647
refl 15642
law 15647
subst 15645 15641 15612 15646 15648
spec 5178 64 10666
subst 15640 15642 15613 15649 15650
refl 15636
law 15652
subst 15639 15635 15613 15651 15653
+ 15609 1
+ 4187 133
= 15655 15656
+ 970 5
+ 15658 1
= 15659 13233
all 15660
spec 23 4208 1678
spec 15661 117 15662
spec 15657 15528 15663
subst 15611 15636 15614 15654 15664
subst 15611 15614 15522 15634 15665
+ 15520 14010
+ 15609 14732
= 15668 15655
= 14732 1
= 14732 59
subst 15671 6 10416 12808 15472
subst 15670 15535 15528 15585 15672
refl 15667
law 15674
subst 15669 14010 15528 15673 15675
= 15494 15481
= 15493 1
= 15493 1459
subst 15679 6 10416 12808 15511
subst 15678 15536 15520 15570 15680
refl 15478
law 15682
subst 15677 15419 15520 15681 15683
subst 15495 15667 15608 15676 15684
subst 15495 15608 15522 15666 15685
subst 15495 15522 15496 15607 15686
subst 15495 15496 15479 15519 15687
mp 15480 15492 15688
mp 15452 15477 15689
mp 5680 1678 15690
intro 15691
gen 15692
mp 121 1678 15693
intro 15694
dne 15695
intro 15696
intro 15697
gen 15698
gen 15699
gen 15700
mp 232 15451 15701
intro 15702
+ 5 198
= 15704 0
= 198 0
imp 15705 15706
imp 222 15707
all 15708
= 12824 0
imp 15710 242
ind 222
mp 15711 15712 2380
= 9 0
nz 8
law 15715
s 18
= 15717 1
+ 17 6
= 1 15719
addS 5 1
law 15721
refl 15704
law 15723
subst 15720 15704 9 15722 15724
subst 15718 15704 0 1678 15725
mp 15714 15716 15726
intro 15727
dne 15728
intro 15729
intro 15730
gen 15731
mp 15709 15713 15732
gen 15733
mp 224 15703 15734
intro 15735
spec 6014 1 6015
spec 11833 5 15737
spec 7102 1 7103
mp 113 15739 1678
mp 192 15740 1678
mp 191 15738 15741
mp 209 15742 1678
mp 8203 8204 15743
intro 15744
dne 15745
intro 15746
intro 15747
gen 15748
gen 15749
mp 220 15736 15750
intro 15751
mp 197 14325 1678
= 738 117
imp 15754 89
all 15755
imp 15756 89
spec 15755 1 1678
+ 737 5
= 15759 1
= 1 138
refl 140
law 15762
subst 15761 140 17 1678 15763
subst 5683 17 140 15764 5691
= 15759 133
+ 51 5142
+ 117 198
+ 132 6
= 1 15769
= 15769 1
+ 132 10416
= 15772 1
+ 51 5195
= 15774 411
refl 5174
law 15776
subst 15775 118 5142 15603 15777
+ 132 411
+ 51 133
= 15779 15780
spec 10658 51 10659
spec 15781 1 15782
subst 15773 5174 15767 15778 15783
= 15769 133
refl 15768
law 15786
subst 15785 198 411 12838 15787
subst 15771 5173 15767 15784 15788
subst 15770 15768 15767 15789 15787
+ 5115 1
+ 5171 5
= 15792 1
+ 5171 1
= 15794 15780
spec 12233 117 12234
spec 15795 1 15796
subst 15793 5174 15767 15778 15797
= 15759 13
refl 306
law 15800
subst 15799 305 5115 11234 15801
subst 15760 15791 15767 15798 15802
subst 15760 15767 15768 15790 15803
subst 15766 198 5 13564 15804
subst 15760 140 17 15765 15805
mp 11828 15758 15806
intro 15807
mp 15757 1678 15808
intro 15809
gen 15810
mp 201 15753 15811
intro 15812
dne 15813
mp 11831 1678 15814
intro 15815
= 117 118
subst 15817 0 1 1875 4875
subst 6297 25 5 1678 15818
mp 37 1678 15819
intro 15820
dne 15821
mp 11831 1678 15822
intro 15823
mp 197 15816 15824
intro 15825
dne 15826
mp 11831 1678 15827
intro 15828
gen 15829
mp 112 1678 15830
intro 15831
dne 15832
intro 15833
intro 15834
gen 15835
gen 15836
mp 216 15752 15837
intro 15838
imp 191 89
= 8 173
imp 15841 89
all 15842
imp 15843 89
imp 15840 15844
all 15845
imp 211 15846
all 15847
imp 102 89
imp 15849 14662
all 15850
ind 211
mp 102 1678 1957
intro 15853
dne 15854
intro 15855
gen 15856
mp 15851 15852 15857
= 25 305
imp 15859 89
all 15860
imp 15861 89
spec 180 1 1678
spec 179 17 15863
spec 15414 1 1678
= 738 6
imp 15866 89
all 15867
imp 15868 89
imp 810 15869
spec 180 17 1678
spec 15870 1 15871
mp 126 15872 1678
subst 6011 198 5 13564 15873
mp 11831 1678 15874
intro 15875
mp 466 15865 15876
mp 458 15864 15877
subst 14719 198 5 13564 15878
mp 15862 1678 15879
intro 15880
gen 15881
mp 201 15753 15882
intro 15883
dne 15884
mp 15844 1678 15885
intro 15886
spec 102 6 1678
subst 14646 0 1 1875 15888
mp 15844 1678 15889
intro 15890
mp 197 15887 15891
intro 15892
dne 15893
intro 15894
gen 15895
intro 15896
gen 15897
mp 15848 15858 15898
mp 212 15839 15899
intro 15900
imp 15706 89
= 6 198
imp 15903 89
all 15904
imp 15905 89
imp 15902 15906
imp 203 15907
all 15908
= 0 198
imp 15910 89
all 15911
imp 15912 89
imp 347 15913
ind 203
dne 15345
intro 15916
mp 15914 15915 15917
= 198 198
spec 15904 1 1678
refl 198
law 15921
mp 15919 15920 15922
intro 15923
intro 15924
intro 15925
gen 15926
mp 15909 15918 15927
mp 204 15901 15928
intro 15929
mp 191 15738 1678
spec 114 5 1694
subst 1851 5 1 1678 1853
mp 1850 15932 15933
mp 209 15931 15934
mp 8203 8204 15935
intro 15936
intro 15937
gen 15938
gen 15939
mp 195 15930 15940
intro 15941
nz 1
law 15943
= 15704 12794
+ 1 6
= 15946 12824
= 6 0
imp 15947 15948
+ 1 173
= 15950 13
= 173 5
imp 15951 15952
all 15953
spec 46 198 1678
spec 15954 0 15955
spec 15949 5 15956
= 15719 1
= 1 4868
refl 12794
law 15960
subst 15959 12794 5 12798 15961
subst 12774 5 12794 15962 1678
+ 17 10416
= 15964 1
+ 17 411
= 15966 12783
spec 10500 51 10501
spec 15967 1 15968
subst 15965 11688 12771 12781 15969
= 15719 25
subst 15971 198 411 12838 15724
subst 15958 11687 12771 15970 15972
subst 15958 12771 7 12813 15973
subst 15958 7 12794 15963 15974
mp 15945 15957 15975
mp 15706 15944 15976
mp 89 1678 15977
intro 15978
gen 15979
mp 184 1678 15980
intro 15981
dne 15982
intro 15983
gen 15984
mp 187 15942 15985
intro 15986
spec 14997 1 1678
+ 305 5
= 15989 198
= 1 140
refl 25
law 15992
subst 15991 25 5 1678 15993
subst 1851 5 25 15994 1853
= 15989 1
+ 51 42
s 25
s 140
= 1 15999
= 15999 1
+ 42 51
+ 5 117
+ 16003 51
= 16004 1
+ 1 5113
spec 11689 17 11691
+ 1 5141
+ 5 5146
= 16009 8
refl 16008
law 16011
subst 16010 5141 5113 5145 16012
+ 16003 1
= 16014 10498
spec 22 17 10201
spec 16015 51 16016
subst 16005 16008 16006 16013 16017
subst 16005 16006 15997 16007 16018
s 42
= 1 16004
+ 42 0
s 16022
+ 16003 0
s 16024
= 16025 198
add0 42
law 16027
refl 16023
law 16029
subst 16026 16022 42 16028 16030
addS 42 0
law 16032
subst 16005 16023 16020 16031 16033
refl 16002
law 16035
subst 16021 16002 16020 16034 16036
= 15999 198
spec 5143 1 5144
refl 15998
law 16040
subst 16038 25 42 16039 16041
subst 16001 16020 16002 16037 16042
subst 16001 16002 15997 16019 16043
subst 16000 15998 15997 16044 16041
+ 5115 5
= 16046 1
+ 51 140
= 16048 411
refl 12783
law 16050
subst 16049 25 42 16039 16051
= 15791 5174
spec 12233 17 12234
spec 16053 1 16054
subst 16047 12783 15997 16052 16055
= 15989 13
refl 174
law 16058
subst 16057 173 5113 5161 16059
subst 15996 12782 15997 16056 16060
subst 15996 15997 15998 16045 16061
subst 15990 25 5 15995 16062
mp 175 15988 16063
intro 16064
mp 14999 1678 16065
intro 16066
gen 16067
mp 112 1678 16068
intro 16069
dne 16070
intro 16071
gen 16072
gen 16073
mp 181 15987 16074
intro 16075
spec 135 1 1678
+ 118 5
= 16078 18
= 5196 118
= 5195 117
imp 16080 16081
= 7658 8
= 7657 5
imp 16083 16084
all 16085
spec 40 118 1678
spec 16086 17 16087
spec 16082 5 16088
+ 5195 17
= 16090 1
+ 1 16003
+ 138 5
= 1 16093
= 16093 1
+ 5108 5
= 16096 1
+ 5 5142
spec 32 117 10516
+ 17 5195
= 16100 25
refl 10498
law 16102
subst 16101 118 5142 15603 16103
+ 5108 1
+ 17 133
= 16105 16106
spec 10159 117 10160
spec 16107 1 16108
subst 16097 10498 16098 16104 16109
subst 16097 16098 16092 16099 16110
= 16093 13
spec 10646 5 10647
refl 164
law 16114
subst 16112 140 16003 16113 16115
subst 16095 16014 16092 16111 16116
subst 16094 164 16092 16117 16115
+ 5142 5
+ 15525 17
= 16120 1
+ 1 140
+ 5 138
= 16123 8
refl 16122
law 16125
subst 16124 140 16003 16113 16126
+ 15525 1
= 16128 5177
spec 22 117 10201
spec 16129 5 16130
subst 16121 16122 16092 16127 16131
= 16090 42
refl 16078
law 16134
subst 16133 118 5142 15603 16135
subst 16091 16119 16092 16132 16136
subst 16091 16092 164 16118 16137
subst 16091 164 18 1678 16138
mp 16079 16089 16139
mp 119 16077 16140
intro 16141
mp 137 1678 16142
intro 16143
gen 16144
mp 167 1678 16145
intro 16146
dne 16147
intro 16148
gen 16149
gen 16150
gen 16151
mp 172 16076 16152
intro 16153
+ 1170 1
= 16155 151
imp 16156 89
all 16157
imp 16158 89
+ 4967 1
= 16160 1170
imp 16161 89
all 16162
imp 16163 89
+ 4208 1459
+ 1170 16165
= 16166 151
spec 16162 16165 1678
+ 4187 64
+ 4967 16169
= 16170 1090
= 1 10047
refl 652
law 16173
subst 16172 652 132 1678 16174
subst 8998 132 652 16175 9000
* 10047 5
+ 4187 16177
+ 4967 16178
* 10047 1
= 16179 16180
= 1 5195
refl 118
law 16183
subst 16182 118 17 1678 16184
subst 5683 17 118 16185 5691
= 16179 1
+ 4208 970
+ 4191 16188
+ 64 16189
* 652 118
* 10047 5195
= 1 16192
= 16192 1
+ 5 307
* 16195 5142
+ 17 689
* 16197 15525
= 16198 1
+ 64 4208
+ 4191 970
+ 16200 16201
+ 3291 4187
+ 1019 6547
+ 16203 16204
= 16205 1
+ 4208 16201
+ 64 16207
+ 4187 16204
+ 3291 16209
= 16210 10897
+ 4187 10129
+ 1019 12218
= 16212 16213
spec 13237 4191 13238
spec 16214 970 16215
refl 16208
law 16217
subst 16211 16207 16189 16216 16218
+ 16203 1
= 16220 15625
spec 11007 4208 11008
spec 16221 16201 16222
subst 16206 16208 16190 16219 16223
* 5 5142
* 307 5142
+ 16225 16226
* 17 15525
* 689 15525
+ 16228 16229
= 16230 1
+ 16200 16226
+ 16203 16229
= 16233 16220
= 16229 1
+ 1315 1170
+ 6423 4967
= 16237 1
+ 4191 1170
+ 1019 4967
= 16240 10129
spec 10727 117 10728
refl 16239
law 16243
subst 16241 1170 970 16242 16244
+ 1 4967
= 16237 16246
refl 16236
law 16248
subst 16247 1315 4191 10729 16249
subst 16238 16239 16201 16245 16250
* 689 8
+ 6423 1550
= 16252 16253
* 261 8
* 261 5
+ 16256 1782
= 16255 16257
all 16258
spec 74 307 1678
spec 16259 1 16260
spec 16254 117 16261
subst 16235 16236 16201 16251 16262
refl 16232
law 16264
subst 16234 16226 16201 16263 16265
+ 1 16229
= 16230 16267
= 16228 1
+ 59 4208
+ 69 4187
= 16271 13082
refl 16270
law 16273
subst 16272 59 64 12278 16274
spec 10269 1 10270
spec 72 117 16276
subst 16269 16270 16200 16275 16277
refl 16227
law 16279
subst 16268 16225 16200 16278 16280
subst 16231 16232 16202 16266 16281
* 16197 1
+ 70 1550
= 16283 16284
* 140 1
+ 348 59
= 16286 16287
all 16288
spec 80 5 1678
spec 16289 307 16290
spec 16285 5142 16291
subst 16199 16227 16202 16282 16292
subst 16199 16202 16190 16224 16293
* 16195 118
* 16197 5195
= 16296 16283
refl 16295
law 16298
subst 16297 118 5142 15603 16299
* 1 5195
= 16192 16301
spec 10361 5 10362
refl 16191
law 16304
subst 16302 652 16195 16303 16305
subst 16194 16295 16196 16300 16306
subst 16194 16196 16190 16294 16307
subst 16193 16191 16190 16308 16305
+ 4191 4208
+ 64 16310
+ 970 16311
+ 1019 4187
+ 3291 16313
+ 6547 16314
= 16315 1
+ 970 16310
+ 64 16317
+ 6547 16313
+ 3291 16319
= 16320 10897
= 16319 1
+ 970 4208
+ 4191 16323
+ 6547 4187
+ 1019 16325
= 16326 10129
+ 6547 1
+ 1 6547
= 16328 16329
spec 15 970 1678
spec 16330 4208 16331
refl 16324
law 16333
subst 16327 16323 16188 16332 16334
+ 6547 10129
+ 1019 16328
= 16336 16337
+ 6574 8
+ 6574 1
+ 5 16340
= 16339 16341
all 16342
spec 34 970 1678
spec 16343 4191 16344
spec 16338 4208 16345
subst 16322 16324 16189 16335 16346
refl 16318
law 16348
subst 16321 16317 16189 16347 16349
+ 6547 10897
+ 3291 16328
= 16351 16352
spec 16343 64 16344
spec 16353 16310 16354
subst 16316 16318 16190 16350 16355
* 652 1
+ 4208 16357
+ 970 16358
+ 6547 16178
= 16360 16328
= 16178 1
+ 64 4191
+ 4208 16363
+ 3291 1019
+ 4187 16365
= 16366 1
+ 4208 4191
+ 64 16368
+ 4187 1019
+ 3291 16370
= 16371 10897
spec 13083 4191 13084
refl 16369
law 16374
subst 16372 16368 16310 16373 16375
spec 15626 4191 15627
subst 16367 16369 16311 16376 16377
= 16178 12218
= 16177 1
* 16195 1
* 16197 5
= 16382 1
+ 59 1315
+ 69 6423
= 16385 1
+ 64 1315
+ 3291 6423
= 16388 10897
refl 16387
law 16390
subst 16389 1315 4191 10729 16391
= 16385 10733
refl 16384
law 16394
subst 16393 59 64 12278 16395
subst 16386 16387 16363 16392 16396
spec 16285 1 16291
subst 16383 16384 16363 16397 16398
= 16177 64
refl 16357
law 16401
subst 16400 652 16195 16303 16402
subst 16380 16381 16363 16399 16403
refl 16358
law 16405
subst 16379 16357 16363 16404 16406
subst 16362 16364 16311 16378 16407
refl 16359
law 16409
subst 16361 16358 16311 16408 16410
+ 1 16178
= 16179 16412
+ 1170 16358
refl 16414
law 16415
subst 16413 1170 970 16242 16416
subst 16187 16359 16312 16411 16417
subst 16187 16312 16190 16356 16418
subst 16187 16190 16191 16309 16419
subst 16181 118 17 16186 16420
subst 16171 652 132 16176 16421
mp 16167 16168 16422
intro 16423
mp 16164 1678 16424
intro 16425
gen 16426
mp 121 1678 16427
intro 16428
dne 16429
mp 16159 1678 16430
intro 16431
gen 16432
mp 136 1678 16433
intro 16434
dne 16435
intro 16436
intro 16437
gen 16438
gen 16439
gen 16440
gen 16441
mp 163 16154 16442
intro 16443
+ 5105 1
= 16445 138
imp 16446 89
all 16447
imp 16448 89
+ 1173 1
= 16450 5105
imp 16451 89
all 16452
imp 16453 89
+ 5105 8
= 16455 138
spec 16452 8 1678
+ 1173 18
= 16458 5142
+ 10047 1
= 16458 16460
= 16458 1
+ 5 5168
+ 1 16463
+ 652 118
+ 10047 5195
= 1 16466
= 16466 1
+ 16195 5142
+ 16197 15525
= 16470 1
+ 1 5168
+ 5 16472
spec 32 5168 10516
+ 307 5142
+ 5 16475
+ 689 15525
+ 17 16477
= 16478 25
= 16477 1
+ 1 5105
+ 5 1173
= 16482 8
spec 10361 117 10362
refl 16481
law 16485
subst 16483 5105 5168 16484 16486
+ 261 8
+ 5 1736
= 16488 16489
all 16490
spec 34 307 1678
spec 16491 1 16492
spec 5133 117 16493
subst 16480 16481 16472 16487 16494
refl 16476
law 16496
subst 16479 16475 16472 16495 16497
+ 16197 1
+ 17 1499
= 16499 16500
spec 10159 307 10160
spec 16501 5142 16502
subst 16471 16476 16473 16498 16503
subst 16471 16473 16464 16474 16504
+ 16195 118
+ 16197 5195
= 16507 16499
refl 16506
law 16509
subst 16508 118 5142 15603 16510
+ 1 5195
= 16466 16512
refl 16465
law 16514
subst 16513 652 16195 16303 16515
subst 16468 16506 16469 16511 16516
subst 16468 16469 16464 16505 16517
subst 16467 16465 16464 16518 16515
+ 5168 13
+ 132 689
+ 16521 10210
= 16522 1
+ 1 16195
+ 117 16524
+ 5 16197
+ 132 16526
= 16527 1
+ 117 16195
+ 1 16529
+ 132 16197
+ 5 16531
= 16532 8
+ 132 25
= 16534 16106
spec 10658 5 10659
spec 16535 307 16536
refl 16530
law 16538
subst 16533 16529 16463 16537 16539
spec 5178 16195 10666
subst 16528 16530 16464 16540 16541
+ 307 13
+ 117 16543
+ 689 10210
+ 132 16545
= 16546 133
= 16545 1
+ 1 652
+ 5 10047
= 16550 8
refl 16549
law 16552
subst 16551 652 16195 16303 16553
spec 5133 5 16493
subst 16548 16549 16524 16554 16555
refl 16544
law 16557
subst 16547 16543 16524 16556 16558
+ 16521 1
+ 132 1499
= 16560 16561
+ 652 1
= 16563 10655
all 16564
spec 23 117 1678
spec 16565 307 16566
spec 16562 13 16567
subst 16523 16544 16525 16559 16568
subst 16523 16525 16464 16542 16569
+ 5168 8
+ 16521 18
= 16572 16560
refl 16571
law 16574
subst 16573 8 13 10458 16575
+ 1 18
= 16458 16577
refl 16455
law 16579
subst 16578 5105 5168 16484 16580
subst 16462 16571 16520 16576 16581
subst 16462 16520 16464 16570 16582
subst 16462 16464 16465 16519 16583
subst 16461 118 17 16186 16584
subst 16459 652 132 16176 16585
mp 16456 16457 16586
intro 16587
mp 16454 1678 16588
intro 16589
gen 16590
mp 121 1678 16591
intro 16592
dne 16593
mp 16449 1678 16594
intro 16595
gen 16596
mp 136 1678 16597
intro 16598
dne 16599
intro 16600
intro 16601
gen 16602
gen 16603
gen 16604
gen 16605
mp 150 16444 16606
intro 16607
= 5176 17
spec 2482 8 1678
+ 307 18
= 16611 1
= 16611 13
= 1 7657
subst 16614 5195 117 1678 7779
refl 117
law 16616
subst 12021 117 5195 16615 16617
+ 1 15525
+ 7657 5
= 1 16620
= 16620 1
+ 7959 5
= 16623 1
+ 5 9031
spec 32 132 10516
+ 17 652
= 16627 25
spec 5122 1 5123
refl 5177
law 16630
subst 16628 133 9031 16629 16631
+ 7959 1
+ 17 1376
= 16633 16634
spec 10159 132 10160
spec 16635 1 16636
subst 16624 5177 16625 16632 16637
subst 16624 16625 16619 16626 16638
= 16620 13
spec 5122 5 5123
refl 5196
law 16642
subst 16640 5195 15525 16641 16643
subst 16622 16128 16619 16639 16644
subst 16621 5196 16619 16645 16643
+ 132 13
+ 307 10210
= 16648 1
+ 5 7657
= 16650 8
refl 16512
law 16652
subst 16651 5195 15525 16641 16653
spec 5134 1 5135
spec 10657 5 16655
subst 16649 16512 16619 16654 16656
= 16611 1376
refl 5176
law 16659
subst 16658 8 13 10458 16660
subst 16612 16647 16619 16657 16661
subst 16612 16619 5196 16646 16662
subst 16613 5195 117 16618 16663
subst 16612 118 17 16186 16664
mp 16609 16610 16665
intro 16666
mp 2484 1678 16667
intro 16668
gen 16669
mp 121 1678 16670
intro 16671
dne 16672
mp 1361 1678 16673
intro 16674
gen 16675
mp 121 1678 16676
intro 16677
dne 16678
intro 16679
intro 16680
gen 16681
gen 16682
gen 16683
mp 131 16608 16684
intro 16685
= 12794 1
spec 111 0 1678
= 4868 1
subst 16689 5 1 1678 12798
mp 16687 16688 16690
intro 16691
intro 16692
gen 16693
gen 16694
mp 116 16686 16695
intro 16696
= 12819 198
spec 105 51 1678
= 1 6
subst 16700 198 411 12838 15922
subst 12823 411 198 16701 12821
mp 16698 16699 16702
intro 16703
gen 16704
mp 108 16697 16705
intro 16706
spec 100 1 1678
spec 3 1 1678
mp 3 16708 16709
intro 16710
gen 16711
mp 103 16707 16712
intro 16713
= 12824 1
spec 95 0 1678
mp 16715 16716 12828
intro 16717
gen 16718
mp 98 16714 16719
intro 16720
spec 90 1 1678
mp 56 16722 10791
intro 16723
gen 16724
mp 93 16721 16725
intro 16726
* 69 198
* 17 226
= 16728 16729
imp 84 16730
all 16731
* 59 0
* 1 0
* 5 16734
= 16733 16735
ind 84
* 69 0
= 16738 1
* 5 0
= 1974 70
= 1 16740
mul0 1
law 16743
refl 16734
law 16745
subst 16742 16734 0 16744 16746
refl 16740
law 16748
subst 16741 0 16734 16747 16749
= 1 1974
mul0 5
law 16752
subst 16751 16740 0 16753 16749
subst 1951 16740 16735 16750 16754
mul0 59
law 16756
subst 16739 0 16735 16755 16757
mp 16736 16737 16758
* 526 6
= 16760 1
+ 82 69
* 526 5
+ 16763 526
= 16764 1
+ 83 69
+ 13486 526
= 16767 1
+ 59 5
* 17 16769
+ 69 17
* 117 16771
= 16772 348
= 1 15499
mulS 5 1
law 16775
refl 226
law 16777
subst 16774 226 16769 16776 16778
refl 16770
law 16780
subst 16773 16769 226 16779 16781
= 1 16772
+ 69 1
* 117 16784
+ 13486 348
= 16785 16786
spec 11073 59 11074
spec 16787 5 16788
subst 16783 16770 16766 16789 16781
subst 16768 16770 16729 16782 16790
= 16764 12577
refl 16762
law 16793
subst 16792 82 83 1678 16794
subst 16765 16766 16729 16791 16795
mulS 69 1
law 16797
subst 16761 16762 16729 16796 16798
intro 16799
gen 16800
mp 16732 16759 16801
gen 16802
gen 16803
mp 87 16727 16804
intro 16805
+ 117 17
* 16807 5
= 16808 1
* 1 18
* 5 16807
= 16811 1
+ 1411 64
+ 4208 3291
= 16814 1
+ 70 64
+ 153 3291
= 16817 1910
spec 66 1 1678
spec 65 5 16819
refl 16816
law 16821
subst 16818 64 59 16820 16822
= 16814 15579
spec 65 17 16819
refl 16813
law 16826
subst 16824 1411 70 16825 16827
subst 16815 16816 77 16823 16828
* 5 118
+ 4208 59
= 16830 16831
spec 73 17 10305
spec 16832 5 16833
subst 16812 16813 77 16829 16834
* 16807 1
* 1 16807
= 16836 16837
spec 66 18 1678
spec 16838 1 16839
subst 16809 16810 77 16835 16840
gen 16841
gen 16842
gen 16843
mp 81 16806 16844
intro 16845
* 17 15704
+ 69 225
= 16847 16848
imp 72 16849
all 16850
* 5 12824
+ 59 16740
= 16852 16853
ind 72
* 17 12794
= 16856 1
= 69 1
+ 59 0
+ 69 0
= 16860 16784
refl 16859
law 16862
subst 16861 0 16740 16754 16863
= 1 16860
add0 59
law 16866
subst 16865 16859 59 16867 16863
subst 16858 16859 16853 16864 16868
= 16856 70
refl 16852
law 16871
subst 16870 12824 1 12828 16872
subst 16857 59 16853 16869 16873
mp 16854 16855 16874
* 117 15719
= 16876 1
* 17 9
* 117 15717
= 16879 1
+ 68 17
* 117 18
+ 16882 117
= 16883 1
+ 71 17
+ 526 153
+ 16886 117
= 16887 1
+ 70 17
+ 69 16889
+ 153 117
+ 526 16891
+ 526 1
= 16892 16893
mulS 17 1
law 16895
subst 15420 225 16889 16896 15422
refl 16890
law 16898
subst 16894 16889 225 16897 16899
+ 16886 1
+ 526 1910
= 16901 16902
+ 4185 5
+ 16904 1
+ 4185 8
= 16905 16906
all 16907
spec 23 69 1678
spec 16908 70 16909
spec 16903 17 16910
subst 16888 16890 16848 16900 16911
= 16883 5142
refl 16881
law 16914
subst 16913 68 71 1678 16915
subst 16884 16885 16848 16912 16916
mulS 17 8
law 16918
subst 16880 16881 16848 16917 16919
= 16876 348
refl 16847
law 16922
subst 16921 15704 9 15722 16923
subst 16877 16878 16848 16920 16924
intro 16925
gen 16926
mp 16851 16875 16927
gen 16928
gen 16929
mp 75 16846 16930
intro 16931
= 226 14349
imp 65 16933
all 16934
= 16734 48
ind 65
= 16740 1
subst 1895 48 0 1893 1897
subst 16938 0 48 16939 16744
mp 16936 16937 16940
= 15499 1
= 16771 1
+ 64 5
* 6 17
= 1 16945
spec 62 1 1678
spec 61 5 16947
refl 14349
law 16949
subst 16946 14349 16944 16948 16950
= 16771 42
refl 16769
law 16953
subst 16952 59 64 1678 16954
subst 16943 16944 14349 16951 16955
subst 16942 16769 14349 16956 16776
intro 16957
gen 16958
mp 16935 16941 16959
gen 16960
mp 67 16932 16961
intro 16962
* 6 198
+ 226 198
= 16964 16965
imp 61 16966
all 16967
+ 16734 0
= 14472 16969
ind 61
= 14476 1
+ 16740 0
= 1 16973
add0 16734
law 16975
refl 16969
law 16977
subst 16974 16969 16734 16976 16978
subst 1951 16734 16969 16979 16747
subst 16972 0 16969 16980 14480
mp 16970 16971 16981
* 173 6
= 16983 1
+ 13047 173
= 16985 1
+ 60 6
+ 69 5
+ 16988 173
= 16989 1
+ 60 5
s 16991
+ 16988 17
s 16993
= 16994 1
+ 16769 1
s 16996
+ 16771 5
s 16998
= 16999 1
+ 16769 198
+ 16771 6
= 17002 15946
refl 17001
law 17004
subst 17003 16769 226 16779 17005
= 1 17002
addS 16769 1
law 17008
subst 17007 17001 16997 17009 17005
subst 17000 17001 16965 17006 17010
= 16994 198
+ 16988 1
+ 16784 5
= 17013 17014
+ 622 1
+ 16893 5
= 17016 17017
all 17018
spec 29 59 1678
spec 17019 1 17020
spec 17015 5 17021
refl 16992
law 17023
subst 17012 16991 16996 17022 17024
subst 16995 16997 16965 17011 17025
addS 60 5
law 17027
subst 16990 16992 16965 17026 17028
= 16985 15950
subst 17030 58 60 1678 14600
subst 16986 16987 16965 17029 17031
mulS 6 1
law 17033
subst 16984 14598 16965 17032 17034
intro 17035
gen 17036
mp 16968 16982 17037
gen 17038
mp 63 16963 17039
intro 17040
* 51 198
= 17042 198
imp 56 17043
all 17044
* 51 0
= 17046 0
ind 56
mul0 51
law 17049
mp 17047 17048 17050
* 51 6
= 17052 1
+ 55 51
+ 246 51
= 17055 1
+ 55 0
s 17057
+ 246 0
s 17059
= 17060 1
s 55
= 247 198
refl 17062
law 17064
subst 17063 55 1 1678 17065
= 17060 198
add0 55
law 17068
refl 17058
law 17070
subst 17067 17057 55 17069 17071
subst 17061 17062 198 17066 17072
addS 55 0
law 17074
subst 17056 17058 198 17073 17075
mulS 51 1
law 17077
subst 17053 17054 198 17076 17078
intro 17079
gen 17080
mp 17045 17051 17081
mp 57 17041 17082
intro 17083
= 10252 1
+ 16734 1
+ 16740 5
= 17087 1
= 17087 13
refl 17086
law 17090
subst 17089 16734 0 16744 17091
subst 17088 2 1 16709 17092
mulS 1 0
law 17094
subst 17085 17086 1 17093 17095
gen 17096
mp 54 17084 17097
intro 17098
* 0 198
= 17100 0
imp 49 17101
all 17102
* 0 0
= 17104 0
ind 49
mul0 0
law 17107
mp 17105 17106 17108
* 0 6
= 17110 1
+ 48 0
+ 1894 0
= 17113 1
add0 48
law 17115
subst 17114 48 0 1678 17116
mulS 0 1
law 17118
subst 17111 17112 0 17117 17119
intro 17120
gen 17121
mp 17103 17109 17122
mp 50 17099 17123
intro 17124
= 118 25
imp 17126 5680
= 133 8
imp 17128 2151
all 17129
spec 40 17 1678
spec 17130 5 17131
spec 17127 1 17132
= 140 1
= 16003 1
spec 14 5 12820
subst 17135 13 8 17136 1678
subst 17134 42 8 17137 16039
mp 36 17133 17138
intro 17139
gen 17140
gen 17141
gen 17142
mp 47 17125 17143
intro 17144
+ 17 198
= 17146 15704
imp 17147 37
imp 38 17148
all 17149
= 12794 12824
imp 17151 109
ind 38
subst 16689 12824 1 12828 1678
subst 1831 12794 1 17154 15962
intro 17155
mp 17152 17153 17156
= 15998 9
inj 25 8
law 17159
+ 117 6
= 17161 1
subst 17162 15704 9 15722 1678
= 1 17161
addS 17 1
law 17165
refl 17146
law 17167
subst 17164 17146 15998 17166 17168
subst 16001 17146 9 17163 17169
mp 17158 17160 17170
mp 36 1678 17171
intro 17172
intro 17173
gen 17174
mp 17150 17157 17175
gen 17176
gen 17177
mp 41 17145 17178
intro 17179
+ 117 18
= 17181 1
+ 16807 5
= 17183 1
+ 10210 1
+ 17 117
+ 17186 1
= 17187 10924
spec 10159 17 10160
spec 17188 1 17189
= 17183 13
spec 5143 5 5144
refl 19
law 17193
subst 17191 18 10210 17192 17194
subst 17184 17185 31 17190 17195
= 1 17183
+ 16807 1
= 17198 10923
spec 5198 5 5199
spec 17199 1 17200
subst 17197 19 20 17201 17194
subst 17182 19 31 17196 17202
gen 17203
gen 17204
gen 17205
mp 35 17180 17206
intro 17207
+ 17 13
+ 140 17
= 1 17210
spec 5198 1 5199
spec 10158 5 17212
refl 26
law 17214
subst 17211 26 17209 17213 17215
= 17181 118
refl 20
law 17218
subst 17217 8 13 10458 17219
subst 17182 17209 26 17216 17220
subst 17184 20 26 17221 17201
gen 17222
gen 17223
gen 17224
mp 30 17208 17225
intro 17226
+ 18 198
+ 17 15704
= 17228 17229
imp 21 17230
all 17231
+ 8 0
+ 5 12824
= 17233 17234
ind 21
+ 18 0
= 17237 1
= 18 25
= 1 12794
refl 12824
law 17241
subst 17240 12824 1 12828 17242
refl 8
law 17244
subst 17239 1 12824 17243 17245
add0 8
law 17247
subst 17238 8 17234 17246 17248
mp 17235 17236 17249
+ 16807 6
= 17251 1
s 19
s 17183
= 17254 1
s 20
s 17181
= 17257 1
+ 17 9
+ 117 15717
= 17260 118
refl 17259
law 17262
subst 17261 9 15704 15725 17263
= 1 17260
addS 17 8
law 17266
subst 17265 17259 17256 17267 17263
subst 17258 17259 17229 17264 17268
= 17254 198
refl 17253
law 17271
subst 17270 19 20 1678 17272
subst 17255 17256 17229 17269 17273
addS 18 1
law 17275
subst 17252 17253 17229 17274 17276
intro 17277
gen 17278
mp 17232 17250 17279
gen 17280
gen 17281
mp 24 17227 17282
intro 17283
= 15704 12766
imp 14 17285
all 17286
= 12824 2
ind 14
+ 0 5
= 1 17290
refl 2
law 17292
subst 17291 2 1 16709 17293
subst 16687 1 2 17294 12828
mp 17288 17289 17295
s 13
= 1 12769
spec 11 1 1678
spec 10 5 17299
subst 17298 12766 17297 17300 12840
= 15717 198
refl 9
law 17303
subst 17302 8 13 1678 17304
subst 15718 17297 12766 17301 17305
subst 15958 9 12766 17306 15722
intro 17307
gen 17308
mp 17287 17296 17309
gen 17310
mp 16 17284 17311
intro 17312
+ 6 198
s 15704
= 17314 17315
imp 10 17316
all 17317
+ 198 0
= 17319 12825
ind 10
+ 6 0
= 17322 1
subst 15903 1 12824 17243 15922
add0 198
law 17325
subst 17323 198 12825 17324 17326
mp 17320 17321 17327
+ 173 6
= 17329 1
s 7
s 12772
= 17332 1
s 9
s 15717
= 17335 198
refl 17334
law 17337
subst 17336 9 15704 15725 17338
= 17332 198
refl 17331
law 17341
subst 17340 7 9 1678 17342
subst 17333 17334 17315 17339 17343
addS 6 1
law 17345
subst 17330 17331 17315 17344 17346
intro 17347
gen 17348
mp 17318 17328 17349
gen 17350
mp 12 17313 17351
intro 17352
+ 0 198
= 17354 198
imp 3 17355
all 17356
+ 0 0
= 17358 0
ind 3
add0 0
law 17361
mp 17359 17360 17362
+ 0 6
= 17364 1
s 2
s 17290
= 17367 198
refl 17366
law 17369
subst 17368 2 1 1678 17370
addS 0 1
law 17372
subst 17365 17366 198 17371 17373
intro 17374
gen 17375
mp 17357 17363 17376
mp 4 17353 17377"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = 0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = 0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = 0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = 0))))) :=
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
