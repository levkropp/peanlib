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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n10
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
v n9
= 12 13
imp 14 6
all 15
imp 16 6
v n2
s 18
+ 19 2
* 0 13
+ 21 10
s 22
v n13
* 23 24
s 25
= 20 26
imp 27 6
all 28
imp 29 6
v n14
* 2 26
+ 32 18
= 31 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 30 38
imp 39 6
v n1
s 41
+ 42 2
v n11
* 23 44
s 45
= 43 46
imp 47 6
all 48
imp 49 6
v n12
* 2 46
+ 52 41
= 51 53
imp 54 6
all 55
imp 56 6
imp 57 6
imp 50 58
imp 59 6
+ 18 41
+ 61 2
v n8
= 62 63
imp 64 6
all 65
imp 66 6
* 41 2
z
= 68 69
imp 70 6
imp 67 71
imp 72 6
imp 60 73
imp 40 74
imp 17 75
imp 9 76
all 77
all 78
all 79
all 80
s 69
s 82
+ 83 2
* 82 41
s 85
= 84 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 82
= 18 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
= 20 13
imp 100 6
all 101
imp 102 6
* 19 10
s 104
= 43 105
imp 106 6
all 107
imp 108 6
* 2 105
+ 110 41
= 0 111
imp 112 6
all 113
imp 114 6
imp 115 6
imp 109 116
imp 117 6
v n7
s 119
* 41 120
s 121
+ 122 2
s 19
* 124 10
s 125
= 123 126
imp 127 6
all 128
imp 129 6
* 2 126
+ 131 121
= 0 132
imp 133 6
all 134
imp 135 6
imp 136 6
imp 130 137
imp 138 6
imp 118 139
imp 103 140
all 141
all 142
* 120 41
s 144
= 3 145
imp 146 6
all 147
imp 148 6
* 2 145
+ 150 0
= 18 151
imp 152 6
all 153
imp 154 6
imp 155 6
imp 149 156
imp 157 6
imp 158 6
imp 143 159
imp 160 6
imp 161 6
imp 99 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
all 168
imp 169 6
= 20 4
imp 171 6
all 172
imp 173 6
* 13 63
* 175 119
s 176
* 41 177
s 178
+ 179 2
= 180 126
imp 181 6
all 182
imp 183 6
+ 131 178
= 0 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 184 190
imp 191 6
imp 118 192
imp 174 193
all 194
all 195
s 63
* 197 41
s 198
= 12 199
imp 200 6
all 201
imp 202 6
* 2 199
+ 204 10
= 18 205
imp 206 6
all 207
imp 208 6
imp 209 6
imp 203 210
imp 211 6
imp 212 6
imp 196 213
imp 214 6
imp 215 6
imp 99 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
v n6
= 20 225
imp 226 6
all 227
imp 228 6
v n5
= 43 230
imp 231 6
all 232
imp 233 6
+ 82 2
* 82 230
s 236
= 235 237
imp 238 6
all 239
imp 240 6
* 2 237
+ 242 69
= 225 243
imp 244 6
all 245
imp 246 6
imp 247 6
imp 241 248
imp 249 6
s 4
+ 251 2
v n17
s 253
* 254 230
s 255
= 252 256
imp 257 6
all 258
imp 259 6
* 2 256
+ 261 4
= 225 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 260 267
imp 268 6
v n21
= 3 270
imp 271 6
all 272
imp 273 6
* 1 44
s 275
= 12 276
imp 277 6
all 278
imp 279 6
* 2 276
+ 281 10
= 51 282
imp 283 6
all 284
imp 285 6
imp 286 6
imp 280 287
imp 288 6
* 1 13
s 290
= 20 291
imp 292 6
all 293
imp 294 6
* 2 291
+ 296 18
= 4 297
imp 298 6
all 299
imp 300 6
imp 301 6
imp 295 302
imp 303 6
s 1
* 305 13
s 306
= 43 307
imp 308 6
all 309
imp 310 6
* 2 307
+ 312 41
= 4 313
imp 314 6
all 315
imp 316 6
imp 317 6
imp 311 318
imp 319 6
v n19
s 321
= 12 322
imp 323 6
all 324
imp 325 6
v n18
s 327
* 328 41
+ 329 18
= 2 330
imp 331 6
imp 326 332
imp 333 6
imp 320 334
imp 304 335
imp 289 336
imp 274 337
all 338
all 339
all 340
all 341
imp 342 6
imp 269 343
imp 344 6
imp 345 6
imp 250 346
imp 347 6
v n20
= 20 349
imp 350 6
all 351
imp 352 6
* 19 230
s 354
= 43 355
imp 356 6
all 357
imp 358 6
* 2 355
+ 360 41
= 225 361
imp 362 6
all 363
imp 364 6
imp 365 6
imp 359 366
imp 367 6
= 235 86
imp 369 6
all 370
imp 371 6
+ 91 69
= 18 373
imp 374 6
all 375
imp 376 6
imp 377 6
imp 372 378
imp 379 6
s 270
* 381 41
s 382
= 12 383
imp 384 6
all 385
imp 386 6
* 2 383
+ 388 10
= 18 389
imp 390 6
all 391
imp 392 6
imp 393 6
imp 387 394
imp 395 6
v n22
= 43 397
imp 398 6
all 399
imp 400 6
* 11 0
s 402
= 20 403
imp 404 6
all 405
imp 406 6
* 2 403
+ 408 18
= 230 409
imp 410 6
all 411
imp 412 6
imp 413 6
imp 407 414
imp 415 6
v n28
* 44 417
+ 418 119
s 419
v n32
* 420 421
s 422
= 3 423
imp 424 6
all 425
imp 426 6
v n33
* 2 423
+ 429 0
= 428 430
imp 431 6
all 432
imp 433 6
imp 434 6
imp 427 435
imp 436 6
v n30
* 420 438
s 439
= 12 440
imp 441 6
all 442
imp 443 6
v n31
* 2 440
+ 446 10
= 445 447
imp 448 6
all 449
imp 450 6
imp 451 6
imp 444 452
imp 453 6
* 120 327
s 455
= 20 456
imp 457 6
all 458
imp 459 6
* 2 456
+ 461 18
= 321 462
imp 463 6
all 464
imp 465 6
imp 466 6
imp 460 467
imp 468 6
+ 18 2
v n26
= 470 471
imp 472 6
all 473
imp 474 6
+ 41 2
v n25
= 476 477
imp 475 478
+ 471 2
= 480 18
imp 481 6
all 482
imp 483 6
= 2 69
imp 484 485
imp 486 6
imp 479 487
imp 488 6
* 10 41
* 18 2
+ 490 491
= 0 492
imp 493 6
imp 489 494
imp 495 6
imp 496 6
imp 469 497
imp 498 6
imp 499 6
imp 454 500
imp 501 6
imp 502 6
imp 437 503
imp 504 6
imp 505 6
all 506
imp 507 6
imp 508 6
all 509
imp 510 6
imp 511 6
all 512
imp 513 6
imp 514 6
all 515
imp 516 6
s 61
+ 518 2
s 11
* 520 0
s 521
= 519 522
imp 523 6
all 524
imp 525 6
* 2 522
+ 527 61
= 230 528
imp 529 6
all 530
imp 531 6
imp 532 6
imp 526 533
imp 534 6
imp 535 6
imp 517 536
imp 537 6
imp 538 6
imp 416 539
imp 540 6
imp 541 6
all 542
imp 543 6
imp 544 6
all 545
imp 546 6
imp 401 547
all 548
imp 549 6
imp 396 550
imp 551 6
imp 552 6
imp 380 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 558 6
all 559
imp 560 6
imp 368 561
imp 353 562
all 563
all 564
s 13
+ 566 2
s 329
= 567 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 13
= 18 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
= 3 397
imp 582 6
all 583
imp 584 6
* 1 119
s 586
= 12 587
imp 588 6
all 589
imp 590 6
* 2 587
+ 592 10
= 63 593
imp 594 6
all 595
imp 596 6
imp 597 6
imp 591 598
imp 599 6
* 1 230
s 601
= 20 602
imp 603 6
all 604
imp 605 6
* 2 602
+ 607 18
= 225 608
imp 609 6
all 610
imp 611 6
imp 612 6
imp 606 613
imp 614 6
* 305 230
s 616
= 43 617
imp 618 6
all 619
imp 620 6
* 2 617
+ 622 41
= 225 623
imp 624 6
all 625
imp 626 6
imp 627 6
imp 621 628
imp 629 6
* 270 349
* 631 321
s 632
= 12 633
imp 634 6
all 635
imp 636 6
* 349 321
* 638 327
s 639
* 640 41
+ 641 18
= 2 642
imp 643 6
imp 637 644
imp 645 6
imp 630 646
imp 615 647
imp 600 648
imp 585 649
all 650
all 651
all 652
all 653
imp 654 6
imp 581 655
imp 656 6
imp 657 6
imp 380 658
imp 659 6
imp 660 6
imp 565 661
imp 662 6
imp 663 6
imp 348 664
imp 665 6
imp 666 6
all 667
imp 668 6
imp 669 6
all 670
imp 671 6
imp 672 6
all 673
imp 674 6
imp 675 6
all 676
imp 677 6
imp 678 6
all 679
imp 680 6
imp 681 6
all 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
imp 690 6
imp 234 691
imp 692 6
imp 118 693
imp 229 694
all 695
all 696
imp 697 6
all 698
imp 699 6
imp 700 6
all 701
imp 702 6
imp 224 703
imp 170 704
imp 81 705
all 706
all 707
all 708
all 709
all 710
all 711
all 712
all 713
all 714
all 715
= 12 0
imp 717 6
all 718
imp 719 6
= 12 119
imp 721 6
all 722
imp 723 6
= 20 119
imp 725 6
all 726
imp 727 6
= 18 41
imp 729 6
= 43 403
imp 731 6
all 732
imp 733 6
+ 408 41
= 230 735
imp 736 6
all 737
imp 738 6
imp 739 6
imp 734 740
imp 741 6
* 19 0
s 743
= 43 744
imp 745 6
all 746
imp 747 6
* 2 744
+ 749 41
= 230 750
imp 751 6
all 752
imp 753 6
imp 754 6
imp 748 755
imp 756 6
imp 757 6
imp 742 758
imp 759 6
imp 760 6
imp 730 761
imp 762 6
imp 763 6
imp 728 764
imp 765 6
imp 766 6
imp 724 767
imp 768 6
imp 769 6
all 770
imp 771 6
imp 772 6
all 773
imp 774 6
imp 775 6
all 776
imp 777 6
imp 720 778
imp 697 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
all 787
all 788
all 789
all 790
all 791
* 19 225
s 793
= 43 794
imp 795 6
all 796
imp 797 6
* 2 794
+ 799 41
= 119 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 798 805
imp 806 6
= 43 63
imp 808 6
all 809
imp 810 6
s 349
* 812 230
s 813
= 252 814
imp 815 6
all 816
imp 817 6
* 2 814
+ 819 4
= 225 820
imp 821 6
all 822
imp 823 6
imp 824 6
imp 818 825
imp 826 6
v n24
= 3 828
imp 829 6
all 830
imp 831 6
s 397
= 12 833
imp 834 6
all 835
imp 836 6
+ 382 18
= 2 838
imp 839 6
imp 837 840
imp 841 6
imp 320 842
imp 304 843
imp 289 844
imp 832 845
all 846
all 847
all 848
all 849
imp 850 6
imp 827 851
imp 852 6
imp 853 6
imp 250 854
imp 855 6
v n23
= 20 857
imp 858 6
all 859
imp 860 6
s 828
* 862 41
s 863
= 12 864
imp 865 6
all 866
imp 867 6
* 2 864
+ 869 10
= 18 870
imp 871 6
all 872
imp 873 6
imp 874 6
imp 868 875
imp 876 6
= 43 477
imp 878 6
all 879
imp 880 6
* 44 445
+ 882 119
s 883
v n35
* 884 885
s 886
= 3 887
imp 888 6
all 889
imp 890 6
v n36
* 2 887
+ 893 0
= 892 894
imp 895 6
all 896
imp 897 6
imp 898 6
imp 891 899
imp 900 6
* 884 428
s 902
= 12 903
imp 904 6
all 905
imp 906 6
v n34
* 2 903
+ 909 10
= 908 910
imp 911 6
all 912
imp 913 6
imp 914 6
imp 907 915
imp 916 6
v n29
= 470 918
imp 919 6
all 920
imp 921 6
= 476 417
imp 922 923
+ 918 2
= 925 18
imp 926 6
all 927
imp 928 6
imp 929 485
imp 930 6
imp 924 931
imp 932 6
imp 933 494
imp 934 6
imp 935 6
imp 469 936
imp 937 6
imp 938 6
imp 917 939
imp 940 6
imp 941 6
imp 901 942
imp 943 6
imp 944 6
all 945
imp 946 6
imp 947 6
all 948
imp 949 6
imp 950 6
all 951
imp 952 6
imp 953 6
all 954
imp 955 6
imp 956 536
imp 957 6
imp 958 6
imp 416 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 881 967
all 968
imp 969 6
imp 877 970
imp 971 6
imp 972 6
imp 380 973
imp 974 6
imp 975 6
all 976
imp 977 6
imp 978 6
all 979
imp 980 6
imp 368 981
imp 861 982
all 983
all 984
= 567 383
imp 986 6
all 987
imp 988 6
+ 388 13
= 18 990
imp 991 6
all 992
imp 993 6
imp 994 6
imp 989 995
imp 996 6
= 3 477
imp 998 6
all 999
imp 1000 6
* 828 857
* 1002 397
s 1003
= 12 1004
imp 1005 6
all 1006
imp 1007 6
* 857 397
* 1009 270
s 1010
* 1011 41
+ 1012 18
= 2 1013
imp 1014 6
imp 1008 1015
imp 1016 6
imp 630 1017
imp 615 1018
imp 600 1019
imp 1001 1020
all 1021
all 1022
all 1023
all 1024
imp 1025 6
imp 997 1026
imp 1027 6
imp 1028 6
imp 380 1029
imp 1030 6
imp 1031 6
imp 985 1032
imp 1033 6
imp 1034 6
imp 856 1035
imp 1036 6
imp 1037 6
all 1038
imp 1039 6
imp 1040 6
all 1041
imp 1042 6
imp 1043 6
all 1044
imp 1045 6
imp 1046 6
all 1047
imp 1048 6
imp 1049 6
all 1050
imp 1051 6
imp 1052 6
all 1053
imp 1054 6
imp 1055 6
all 1056
imp 1057 6
imp 1058 6
all 1059
imp 1060 6
imp 1061 6
imp 811 1062
imp 1063 6
imp 807 1064
imp 103 1065
all 1066
all 1067
v n16
= 20 1069
imp 1070 6
all 1071
imp 1072 6
s 31
= 43 1074
imp 1075 6
all 1076
imp 1077 6
imp 368 1078
imp 1073 1079
all 1080
all 1081
imp 118 1078
imp 1073 1083
all 1084
all 1085
= 12 253
imp 1087 6
all 1088
imp 1089 6
* 11 225
s 1091
= 20 1092
imp 1093 6
all 1094
imp 1095 6
* 2 1092
+ 1097 18
= 119 1098
imp 1099 6
all 1100
imp 1101 6
imp 1102 6
imp 1096 1103
imp 1104 6
= 41 2
imp 1106 6
imp 1107 6
imp 742 1108
imp 1109 6
imp 1110 6
imp 1105 1111
imp 1112 6
imp 1113 6
imp 1090 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 6
all 1123
imp 1124 6
= 43 1069
imp 1126 6
all 1127
imp 1128 6
= 12 568
imp 1130 6
all 1131
imp 1132 6
+ 573 10
= 18 1134
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
imp 1133 1139
imp 1140 6
= 43 321
imp 1142 6
all 1143
imp 1144 6
* 44 477
+ 1146 119
s 1147
* 1148 918
s 1149
= 3 1150
imp 1151 6
all 1152
imp 1153 6
* 2 1150
+ 1155 0
= 438 1156
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
imp 1154 1161
imp 1162 6
v n27
* 1148 1164
s 1165
= 12 1166
imp 1167 6
all 1168
imp 1169 6
* 2 1166
+ 1171 10
= 417 1172
imp 1173 6
all 1174
imp 1175 6
imp 1176 6
imp 1170 1177
imp 1178 6
* 120 31
s 1180
= 20 1181
imp 1182 6
all 1183
imp 1184 6
v n15
* 2 1181
+ 1187 18
= 1186 1188
imp 1189 6
all 1190
imp 1191 6
imp 1192 6
imp 1185 1193
imp 1194 6
= 470 857
imp 1196 6
all 1197
imp 1198 6
= 476 397
imp 1199 1200
+ 857 2
= 1202 18
imp 1203 6
all 1204
imp 1205 6
imp 1206 485
imp 1207 6
imp 1201 1208
imp 1209 6
imp 1210 494
imp 1211 6
imp 1212 6
imp 1195 1213
imp 1214 6
imp 1215 6
imp 1179 1216
imp 1217 6
imp 1218 6
imp 1163 1219
imp 1220 6
imp 1221 6
all 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1230 6
all 1231
imp 1232 6
imp 1233 536
imp 1234 6
imp 1235 6
imp 416 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
imp 1145 1244
all 1245
imp 1246 6
imp 1141 1247
imp 1248 6
imp 1249 6
imp 380 1250
imp 1251 6
imp 1252 6
all 1253
imp 1254 6
imp 1255 6
all 1256
imp 1257 6
* 120 51
s 1259
= 20 1260
imp 1261 6
all 1262
imp 1263 6
* 2 1260
+ 1265 18
= 24 1266
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
imp 1264 1271
imp 1272 6
imp 1273 1213
imp 1274 6
imp 1275 6
imp 1179 1276
imp 1277 6
imp 1278 6
imp 1163 1279
imp 1280 6
imp 1281 6
all 1282
imp 1283 6
imp 1284 6
all 1285
imp 1286 6
imp 1287 6
all 1288
imp 1289 6
imp 1290 6
all 1291
imp 1292 6
imp 1293 536
imp 1294 6
imp 1295 6
imp 416 1296
imp 1297 6
imp 1298 6
all 1299
imp 1300 6
imp 1301 6
all 1302
imp 1303 6
imp 1145 1304
all 1305
imp 1306 6
imp 1141 1307
imp 1308 6
imp 1309 6
imp 380 1310
imp 1311 6
imp 1312 6
all 1313
imp 1314 6
imp 1315 6
all 1316
imp 1317 6
imp 1318 6
imp 1258 1319
imp 1320 6
imp 1321 6
all 1322
imp 1323 6
imp 1129 1324
all 1325
imp 1326 6
imp 1125 1327
imp 1328 6
imp 1329 6
imp 1086 1330
imp 1331 6
imp 1332 6
imp 1082 1333
imp 1334 6
imp 1335 6
all 1336
imp 1337 6
imp 1338 6
all 1339
imp 1340 6
imp 1341 6
all 1342
imp 1343 6
imp 1344 6
all 1345
imp 1346 6
imp 757 1347
imp 742 1348
imp 730 1349
imp 728 1350
imp 724 1351
imp 1068 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
all 1365
all 1366
all 1367
= 43 18
imp 1369 6
all 1370
imp 1371 6
= 20 44
imp 1373 6
all 1374
imp 1375 6
= 43 566
imp 1377 6
all 1378
imp 1379 6
imp 368 1380
imp 1376 1381
all 1382
all 1383
imp 118 1380
imp 1376 1385
all 1386
all 1387
= 12 51
imp 1389 6
all 1390
imp 1391 6
imp 1392 1114
imp 1393 6
imp 1394 6
all 1395
imp 1396 6
imp 1397 6
all 1398
imp 1399 6
imp 1400 6
all 1401
imp 1402 6
= 43 44
imp 1404 6
all 1405
imp 1406 6
s 24
* 1408 41
s 1409
= 12 1410
imp 1411 6
all 1412
imp 1413 6
* 2 1410
+ 1415 10
= 18 1416
imp 1417 6
all 1418
imp 1419 6
imp 1420 6
imp 1414 1421
imp 1422 6
= 43 31
imp 1424 6
all 1425
imp 1426 6
* 44 349
+ 1428 119
s 1429
* 1430 828
s 1431
= 3 1432
imp 1433 6
all 1434
imp 1435 6
* 2 1432
+ 1437 0
= 477 1438
imp 1439 6
all 1440
imp 1441 6
imp 1442 6
imp 1436 1443
imp 1444 6
* 1430 397
s 1446
= 12 1447
imp 1448 6
all 1449
imp 1450 6
* 2 1447
+ 1452 10
= 857 1453
imp 1454 6
all 1455
imp 1456 6
imp 1457 6
imp 1451 1458
imp 1459 6
= 470 327
imp 1461 6
all 1462
imp 1463 6
= 476 253
imp 1464 1465
+ 327 2
= 1467 18
imp 1468 6
all 1469
imp 1470 6
imp 1471 485
imp 1472 6
imp 1466 1473
imp 1474 6
imp 1475 494
imp 1476 6
imp 1477 6
imp 1195 1478
imp 1479 6
imp 1480 6
imp 1460 1481
imp 1482 6
imp 1483 6
imp 1445 1484
imp 1485 6
imp 1486 6
all 1487
imp 1488 6
imp 1489 6
all 1490
imp 1491 6
imp 1492 6
all 1493
imp 1494 6
imp 1495 6
all 1496
imp 1497 6
imp 1498 536
imp 1499 6
imp 1500 6
imp 416 1501
imp 1502 6
imp 1503 6
all 1504
imp 1505 6
imp 1506 6
all 1507
imp 1508 6
imp 1427 1509
all 1510
imp 1511 6
imp 1423 1512
imp 1513 6
imp 1514 6
imp 380 1515
imp 1516 6
imp 1517 6
all 1518
imp 1519 6
imp 1520 6
all 1521
imp 1522 6
imp 1273 1478
imp 1524 6
imp 1525 6
imp 1460 1526
imp 1527 6
imp 1528 6
imp 1445 1529
imp 1530 6
imp 1531 6
all 1532
imp 1533 6
imp 1534 6
all 1535
imp 1536 6
imp 1537 6
all 1538
imp 1539 6
imp 1540 6
all 1541
imp 1542 6
imp 1543 536
imp 1544 6
imp 1545 6
imp 416 1546
imp 1547 6
imp 1548 6
all 1549
imp 1550 6
imp 1551 6
all 1552
imp 1553 6
imp 1427 1554
all 1555
imp 1556 6
imp 1423 1557
imp 1558 6
imp 1559 6
imp 380 1560
imp 1561 6
imp 1562 6
all 1563
imp 1564 6
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
imp 1523 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
imp 1407 1574
all 1575
imp 1576 6
imp 1403 1577
imp 1578 6
imp 1579 6
imp 1388 1580
imp 1581 6
imp 1582 6
imp 1384 1583
imp 1584 6
imp 1585 6
all 1586
imp 1587 6
imp 1588 6
all 1589
imp 1590 6
imp 1591 6
all 1592
imp 1593 6
imp 1594 6
all 1595
imp 1596 6
imp 1372 1597
imp 224 1598
imp 170 1599
imp 81 1600
all 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
all 1610
imp 1368 1611
imp 792 1612
imp 716 1613"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n10
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
v n9
= 12 13
imp 14 6
all 15
imp 16 6
v n2
s 18
+ 19 2
* 0 13
+ 21 10
s 22
v n13
* 23 24
s 25
= 20 26
imp 27 6
all 28
imp 29 6
v n14
* 2 26
+ 32 18
= 31 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 30 38
imp 39 6
v n1
s 41
+ 42 2
v n11
* 23 44
s 45
= 43 46
imp 47 6
all 48
imp 49 6
v n12
* 2 46
+ 52 41
= 51 53
imp 54 6
all 55
imp 56 6
imp 57 6
imp 50 58
imp 59 6
+ 18 41
+ 61 2
v n8
= 62 63
imp 64 6
all 65
imp 66 6
* 41 2
z
= 68 69
imp 70 6
imp 67 71
imp 72 6
imp 60 73
imp 40 74
imp 17 75
imp 9 76
all 77
all 78
all 79
all 80
s 69
s 82
+ 83 2
* 82 41
s 85
= 84 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 82
= 18 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
= 20 13
imp 100 6
all 101
imp 102 6
* 19 10
s 104
= 43 105
imp 106 6
all 107
imp 108 6
* 2 105
+ 110 41
= 0 111
imp 112 6
all 113
imp 114 6
imp 115 6
imp 109 116
imp 117 6
v n7
s 119
* 41 120
s 121
+ 122 2
s 19
* 124 10
s 125
= 123 126
imp 127 6
all 128
imp 129 6
* 2 126
+ 131 121
= 0 132
imp 133 6
all 134
imp 135 6
imp 136 6
imp 130 137
imp 138 6
imp 118 139
imp 103 140
all 141
all 142
* 120 41
s 144
= 3 145
imp 146 6
all 147
imp 148 6
* 2 145
+ 150 0
= 18 151
imp 152 6
all 153
imp 154 6
imp 155 6
imp 149 156
imp 157 6
imp 158 6
imp 143 159
imp 160 6
imp 161 6
imp 99 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
all 168
imp 169 6
= 20 4
imp 171 6
all 172
imp 173 6
* 13 63
* 175 119
s 176
* 41 177
s 178
+ 179 2
= 180 126
imp 181 6
all 182
imp 183 6
+ 131 178
= 0 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 184 190
imp 191 6
imp 118 192
imp 174 193
all 194
all 195
s 63
* 197 41
s 198
= 12 199
imp 200 6
all 201
imp 202 6
* 2 199
+ 204 10
= 18 205
imp 206 6
all 207
imp 208 6
imp 209 6
imp 203 210
imp 211 6
imp 212 6
imp 196 213
imp 214 6
imp 215 6
imp 99 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
v n6
= 20 225
imp 226 6
all 227
imp 228 6
v n5
= 43 230
imp 231 6
all 232
imp 233 6
+ 82 2
* 82 230
s 236
= 235 237
imp 238 6
all 239
imp 240 6
* 2 237
+ 242 69
= 225 243
imp 244 6
all 245
imp 246 6
imp 247 6
imp 241 248
imp 249 6
s 4
+ 251 2
v n17
s 253
* 254 230
s 255
= 252 256
imp 257 6
all 258
imp 259 6
* 2 256
+ 261 4
= 225 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 260 267
imp 268 6
v n21
= 3 270
imp 271 6
all 272
imp 273 6
* 1 44
s 275
= 12 276
imp 277 6
all 278
imp 279 6
* 2 276
+ 281 10
= 51 282
imp 283 6
all 284
imp 285 6
imp 286 6
imp 280 287
imp 288 6
* 1 13
s 290
= 20 291
imp 292 6
all 293
imp 294 6
* 2 291
+ 296 18
= 4 297
imp 298 6
all 299
imp 300 6
imp 301 6
imp 295 302
imp 303 6
s 1
* 305 13
s 306
= 43 307
imp 308 6
all 309
imp 310 6
* 2 307
+ 312 41
= 4 313
imp 314 6
all 315
imp 316 6
imp 317 6
imp 311 318
imp 319 6
v n19
s 321
= 12 322
imp 323 6
all 324
imp 325 6
v n18
s 327
* 328 41
+ 329 18
= 2 330
imp 331 6
imp 326 332
imp 333 6
imp 320 334
imp 304 335
imp 289 336
imp 274 337
all 338
all 339
all 340
all 341
imp 342 6
imp 269 343
imp 344 6
imp 345 6
imp 250 346
imp 347 6
v n20
= 20 349
imp 350 6
all 351
imp 352 6
* 19 230
s 354
= 43 355
imp 356 6
all 357
imp 358 6
* 2 355
+ 360 41
= 225 361
imp 362 6
all 363
imp 364 6
imp 365 6
imp 359 366
imp 367 6
= 235 86
imp 369 6
all 370
imp 371 6
+ 91 69
= 18 373
imp 374 6
all 375
imp 376 6
imp 377 6
imp 372 378
imp 379 6
s 270
* 381 41
s 382
= 12 383
imp 384 6
all 385
imp 386 6
* 2 383
+ 388 10
= 18 389
imp 390 6
all 391
imp 392 6
imp 393 6
imp 387 394
imp 395 6
v n22
= 43 397
imp 398 6
all 399
imp 400 6
* 11 0
s 402
= 20 403
imp 404 6
all 405
imp 406 6
* 2 403
+ 408 18
= 230 409
imp 410 6
all 411
imp 412 6
imp 413 6
imp 407 414
imp 415 6
v n28
* 44 417
+ 418 119
s 419
v n32
* 420 421
s 422
= 3 423
imp 424 6
all 425
imp 426 6
v n33
* 2 423
+ 429 0
= 428 430
imp 431 6
all 432
imp 433 6
imp 434 6
imp 427 435
imp 436 6
v n30
* 420 438
s 439
= 12 440
imp 441 6
all 442
imp 443 6
v n31
* 2 440
+ 446 10
= 445 447
imp 448 6
all 449
imp 450 6
imp 451 6
imp 444 452
imp 453 6
* 120 327
s 455
= 20 456
imp 457 6
all 458
imp 459 6
* 2 456
+ 461 18
= 321 462
imp 463 6
all 464
imp 465 6
imp 466 6
imp 460 467
imp 468 6
+ 18 2
v n26
= 470 471
imp 472 6
all 473
imp 474 6
+ 41 2
v n25
= 476 477
imp 475 478
+ 471 2
= 480 18
imp 481 6
all 482
imp 483 6
= 2 69
imp 484 485
imp 486 6
imp 479 487
imp 488 6
* 10 41
* 18 2
+ 490 491
= 0 492
imp 493 6
imp 489 494
imp 495 6
imp 496 6
imp 469 497
imp 498 6
imp 499 6
imp 454 500
imp 501 6
imp 502 6
imp 437 503
imp 504 6
imp 505 6
all 506
imp 507 6
imp 508 6
all 509
imp 510 6
imp 511 6
all 512
imp 513 6
imp 514 6
all 515
imp 516 6
s 61
+ 518 2
s 11
* 520 0
s 521
= 519 522
imp 523 6
all 524
imp 525 6
* 2 522
+ 527 61
= 230 528
imp 529 6
all 530
imp 531 6
imp 532 6
imp 526 533
imp 534 6
imp 535 6
imp 517 536
imp 537 6
imp 538 6
imp 416 539
imp 540 6
imp 541 6
all 542
imp 543 6
imp 544 6
all 545
imp 546 6
imp 401 547
all 548
imp 549 6
imp 396 550
imp 551 6
imp 552 6
imp 380 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 558 6
all 559
imp 560 6
imp 368 561
imp 353 562
all 563
all 564
s 13
+ 566 2
s 329
= 567 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 13
= 18 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
= 3 397
imp 582 6
all 583
imp 584 6
* 1 119
s 586
= 12 587
imp 588 6
all 589
imp 590 6
* 2 587
+ 592 10
= 63 593
imp 594 6
all 595
imp 596 6
imp 597 6
imp 591 598
imp 599 6
* 1 230
s 601
= 20 602
imp 603 6
all 604
imp 605 6
* 2 602
+ 607 18
= 225 608
imp 609 6
all 610
imp 611 6
imp 612 6
imp 606 613
imp 614 6
* 305 230
s 616
= 43 617
imp 618 6
all 619
imp 620 6
* 2 617
+ 622 41
= 225 623
imp 624 6
all 625
imp 626 6
imp 627 6
imp 621 628
imp 629 6
* 270 349
* 631 321
s 632
= 12 633
imp 634 6
all 635
imp 636 6
* 349 321
* 638 327
s 639
* 640 41
+ 641 18
= 2 642
imp 643 6
imp 637 644
imp 645 6
imp 630 646
imp 615 647
imp 600 648
imp 585 649
all 650
all 651
all 652
all 653
imp 654 6
imp 581 655
imp 656 6
imp 657 6
imp 380 658
imp 659 6
imp 660 6
imp 565 661
imp 662 6
imp 663 6
imp 348 664
imp 665 6
imp 666 6
all 667
imp 668 6
imp 669 6
all 670
imp 671 6
imp 672 6
all 673
imp 674 6
imp 675 6
all 676
imp 677 6
imp 678 6
all 679
imp 680 6
imp 681 6
all 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
imp 690 6
imp 234 691
imp 692 6
imp 118 693
imp 229 694
all 695
all 696
imp 697 6
all 698
imp 699 6
imp 700 6
all 701
imp 702 6
imp 224 703
imp 170 704
imp 81 705
all 706
all 707
all 708
all 709
all 710
all 711
all 712
all 713
all 714
all 715
imp 716 706
all 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
all 725
all 726
= 12 0
imp 728 6
all 729
imp 730 6
= 12 119
imp 732 6
all 733
imp 734 6
= 20 119
imp 736 6
all 737
imp 738 6
= 18 41
imp 740 6
= 43 403
imp 742 6
all 743
imp 744 6
+ 408 41
= 230 746
imp 747 6
all 748
imp 749 6
imp 750 6
imp 745 751
imp 752 6
* 19 0
s 754
= 43 755
imp 756 6
all 757
imp 758 6
* 2 755
+ 760 41
= 230 761
imp 762 6
all 763
imp 764 6
imp 765 6
imp 759 766
imp 767 6
imp 768 6
imp 753 769
imp 770 6
imp 771 6
imp 741 772
imp 773 6
imp 774 6
imp 739 775
imp 776 6
imp 777 6
imp 735 778
imp 779 6
imp 780 6
all 781
imp 782 6
imp 783 6
all 784
imp 785 6
imp 786 6
all 787
imp 788 6
imp 731 789
imp 697 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
imp 803 791
all 804
all 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
all 815
* 19 225
s 817
= 43 818
imp 819 6
all 820
imp 821 6
* 2 818
+ 823 41
= 119 824
imp 825 6
all 826
imp 827 6
imp 828 6
imp 822 829
imp 830 6
= 43 63
imp 832 6
all 833
imp 834 6
s 349
* 836 230
s 837
= 252 838
imp 839 6
all 840
imp 841 6
* 2 838
+ 843 4
= 225 844
imp 845 6
all 846
imp 847 6
imp 848 6
imp 842 849
imp 850 6
v n24
= 3 852
imp 853 6
all 854
imp 855 6
s 397
= 12 857
imp 858 6
all 859
imp 860 6
+ 382 18
= 2 862
imp 863 6
imp 861 864
imp 865 6
imp 320 866
imp 304 867
imp 289 868
imp 856 869
all 870
all 871
all 872
all 873
imp 874 6
imp 851 875
imp 876 6
imp 877 6
imp 250 878
imp 879 6
v n23
= 20 881
imp 882 6
all 883
imp 884 6
s 852
* 886 41
s 887
= 12 888
imp 889 6
all 890
imp 891 6
* 2 888
+ 893 10
= 18 894
imp 895 6
all 896
imp 897 6
imp 898 6
imp 892 899
imp 900 6
= 43 477
imp 902 6
all 903
imp 904 6
* 44 445
+ 906 119
s 907
v n35
* 908 909
s 910
= 3 911
imp 912 6
all 913
imp 914 6
v n36
* 2 911
+ 917 0
= 916 918
imp 919 6
all 920
imp 921 6
imp 922 6
imp 915 923
imp 924 6
* 908 428
s 926
= 12 927
imp 928 6
all 929
imp 930 6
v n34
* 2 927
+ 933 10
= 932 934
imp 935 6
all 936
imp 937 6
imp 938 6
imp 931 939
imp 940 6
v n29
= 470 942
imp 943 6
all 944
imp 945 6
= 476 417
imp 946 947
+ 942 2
= 949 18
imp 950 6
all 951
imp 952 6
imp 953 485
imp 954 6
imp 948 955
imp 956 6
imp 957 494
imp 958 6
imp 959 6
imp 469 960
imp 961 6
imp 962 6
imp 941 963
imp 964 6
imp 965 6
imp 925 966
imp 967 6
imp 968 6
all 969
imp 970 6
imp 971 6
all 972
imp 973 6
imp 974 6
all 975
imp 976 6
imp 977 6
all 978
imp 979 6
imp 980 536
imp 981 6
imp 982 6
imp 416 983
imp 984 6
imp 985 6
all 986
imp 987 6
imp 988 6
all 989
imp 990 6
imp 905 991
all 992
imp 993 6
imp 901 994
imp 995 6
imp 996 6
imp 380 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 1002 6
all 1003
imp 1004 6
imp 368 1005
imp 885 1006
all 1007
all 1008
= 567 383
imp 1010 6
all 1011
imp 1012 6
+ 388 13
= 18 1014
imp 1015 6
all 1016
imp 1017 6
imp 1018 6
imp 1013 1019
imp 1020 6
= 3 477
imp 1022 6
all 1023
imp 1024 6
* 852 881
* 1026 397
s 1027
= 12 1028
imp 1029 6
all 1030
imp 1031 6
* 881 397
* 1033 270
s 1034
* 1035 41
+ 1036 18
= 2 1037
imp 1038 6
imp 1032 1039
imp 1040 6
imp 630 1041
imp 615 1042
imp 600 1043
imp 1025 1044
all 1045
all 1046
all 1047
all 1048
imp 1049 6
imp 1021 1050
imp 1051 6
imp 1052 6
imp 380 1053
imp 1054 6
imp 1055 6
imp 1009 1056
imp 1057 6
imp 1058 6
imp 880 1059
imp 1060 6
imp 1061 6
all 1062
imp 1063 6
imp 1064 6
all 1065
imp 1066 6
imp 1067 6
all 1068
imp 1069 6
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
all 1074
imp 1075 6
imp 1076 6
all 1077
imp 1078 6
imp 1079 6
all 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
imp 835 1086
imp 1087 6
imp 831 1088
imp 103 1089
all 1090
all 1091
v n16
= 20 1093
imp 1094 6
all 1095
imp 1096 6
s 31
= 43 1098
imp 1099 6
all 1100
imp 1101 6
imp 368 1102
imp 1097 1103
all 1104
all 1105
imp 118 1102
imp 1097 1107
all 1108
all 1109
= 12 253
imp 1111 6
all 1112
imp 1113 6
* 11 225
s 1115
= 20 1116
imp 1117 6
all 1118
imp 1119 6
* 2 1116
+ 1121 18
= 119 1122
imp 1123 6
all 1124
imp 1125 6
imp 1126 6
imp 1120 1127
imp 1128 6
= 41 2
imp 1130 6
imp 1131 6
imp 753 1132
imp 1133 6
imp 1134 6
imp 1129 1135
imp 1136 6
imp 1137 6
imp 1114 1138
imp 1139 6
imp 1140 6
all 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
= 43 1093
imp 1150 6
all 1151
imp 1152 6
= 12 568
imp 1154 6
all 1155
imp 1156 6
+ 573 10
= 18 1158
imp 1159 6
all 1160
imp 1161 6
imp 1162 6
imp 1157 1163
imp 1164 6
= 43 321
imp 1166 6
all 1167
imp 1168 6
* 44 477
+ 1170 119
s 1171
* 1172 942
s 1173
= 3 1174
imp 1175 6
all 1176
imp 1177 6
* 2 1174
+ 1179 0
= 438 1180
imp 1181 6
all 1182
imp 1183 6
imp 1184 6
imp 1178 1185
imp 1186 6
v n27
* 1172 1188
s 1189
= 12 1190
imp 1191 6
all 1192
imp 1193 6
* 2 1190
+ 1195 10
= 417 1196
imp 1197 6
all 1198
imp 1199 6
imp 1200 6
imp 1194 1201
imp 1202 6
* 120 31
s 1204
= 20 1205
imp 1206 6
all 1207
imp 1208 6
v n15
* 2 1205
+ 1211 18
= 1210 1212
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
imp 1209 1217
imp 1218 6
= 470 881
imp 1220 6
all 1221
imp 1222 6
= 476 397
imp 1223 1224
+ 881 2
= 1226 18
imp 1227 6
all 1228
imp 1229 6
imp 1230 485
imp 1231 6
imp 1225 1232
imp 1233 6
imp 1234 494
imp 1235 6
imp 1236 6
imp 1219 1237
imp 1238 6
imp 1239 6
imp 1203 1240
imp 1241 6
imp 1242 6
imp 1187 1243
imp 1244 6
imp 1245 6
all 1246
imp 1247 6
imp 1248 6
all 1249
imp 1250 6
imp 1251 6
all 1252
imp 1253 6
imp 1254 6
all 1255
imp 1256 6
imp 1257 536
imp 1258 6
imp 1259 6
imp 416 1260
imp 1261 6
imp 1262 6
all 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1169 1268
all 1269
imp 1270 6
imp 1165 1271
imp 1272 6
imp 1273 6
imp 380 1274
imp 1275 6
imp 1276 6
all 1277
imp 1278 6
imp 1279 6
all 1280
imp 1281 6
* 120 51
s 1283
= 20 1284
imp 1285 6
all 1286
imp 1287 6
* 2 1284
+ 1289 18
= 24 1290
imp 1291 6
all 1292
imp 1293 6
imp 1294 6
imp 1288 1295
imp 1296 6
imp 1297 1237
imp 1298 6
imp 1299 6
imp 1203 1300
imp 1301 6
imp 1302 6
imp 1187 1303
imp 1304 6
imp 1305 6
all 1306
imp 1307 6
imp 1308 6
all 1309
imp 1310 6
imp 1311 6
all 1312
imp 1313 6
imp 1314 6
all 1315
imp 1316 6
imp 1317 536
imp 1318 6
imp 1319 6
imp 416 1320
imp 1321 6
imp 1322 6
all 1323
imp 1324 6
imp 1325 6
all 1326
imp 1327 6
imp 1169 1328
all 1329
imp 1330 6
imp 1165 1331
imp 1332 6
imp 1333 6
imp 380 1334
imp 1335 6
imp 1336 6
all 1337
imp 1338 6
imp 1339 6
all 1340
imp 1341 6
imp 1342 6
imp 1282 1343
imp 1344 6
imp 1345 6
all 1346
imp 1347 6
imp 1153 1348
all 1349
imp 1350 6
imp 1149 1351
imp 1352 6
imp 1353 6
imp 1110 1354
imp 1355 6
imp 1356 6
imp 1106 1357
imp 1358 6
imp 1359 6
all 1360
imp 1361 6
imp 1362 6
all 1363
imp 1364 6
imp 1365 6
all 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 768 1371
imp 753 1372
imp 741 1373
imp 739 1374
imp 735 1375
imp 1092 1376
all 1377
all 1378
all 1379
all 1380
all 1381
all 1382
all 1383
all 1384
all 1385
all 1386
all 1387
all 1388
all 1389
all 1390
all 1391
imp 1392 1377
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
= 43 18
imp 1409 6
all 1410
imp 1411 6
= 20 44
imp 1413 6
all 1414
imp 1415 6
= 43 566
imp 1417 6
all 1418
imp 1419 6
imp 368 1420
imp 1416 1421
all 1422
all 1423
imp 118 1420
imp 1416 1425
all 1426
all 1427
= 12 51
imp 1429 6
all 1430
imp 1431 6
imp 1432 1138
imp 1433 6
imp 1434 6
all 1435
imp 1436 6
imp 1437 6
all 1438
imp 1439 6
imp 1440 6
all 1441
imp 1442 6
= 43 44
imp 1444 6
all 1445
imp 1446 6
s 24
* 1448 41
s 1449
= 12 1450
imp 1451 6
all 1452
imp 1453 6
* 2 1450
+ 1455 10
= 18 1456
imp 1457 6
all 1458
imp 1459 6
imp 1460 6
imp 1454 1461
imp 1462 6
= 43 31
imp 1464 6
all 1465
imp 1466 6
* 44 349
+ 1468 119
s 1469
* 1470 852
s 1471
= 3 1472
imp 1473 6
all 1474
imp 1475 6
* 2 1472
+ 1477 0
= 477 1478
imp 1479 6
all 1480
imp 1481 6
imp 1482 6
imp 1476 1483
imp 1484 6
* 1470 397
s 1486
= 12 1487
imp 1488 6
all 1489
imp 1490 6
* 2 1487
+ 1492 10
= 881 1493
imp 1494 6
all 1495
imp 1496 6
imp 1497 6
imp 1491 1498
imp 1499 6
= 470 327
imp 1501 6
all 1502
imp 1503 6
= 476 253
imp 1504 1505
+ 327 2
= 1507 18
imp 1508 6
all 1509
imp 1510 6
imp 1511 485
imp 1512 6
imp 1506 1513
imp 1514 6
imp 1515 494
imp 1516 6
imp 1517 6
imp 1219 1518
imp 1519 6
imp 1520 6
imp 1500 1521
imp 1522 6
imp 1523 6
imp 1485 1524
imp 1525 6
imp 1526 6
all 1527
imp 1528 6
imp 1529 6
all 1530
imp 1531 6
imp 1532 6
all 1533
imp 1534 6
imp 1535 6
all 1536
imp 1537 6
imp 1538 536
imp 1539 6
imp 1540 6
imp 416 1541
imp 1542 6
imp 1543 6
all 1544
imp 1545 6
imp 1546 6
all 1547
imp 1548 6
imp 1467 1549
all 1550
imp 1551 6
imp 1463 1552
imp 1553 6
imp 1554 6
imp 380 1555
imp 1556 6
imp 1557 6
all 1558
imp 1559 6
imp 1560 6
all 1561
imp 1562 6
imp 1297 1518
imp 1564 6
imp 1565 6
imp 1500 1566
imp 1567 6
imp 1568 6
imp 1485 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
imp 1574 6
all 1575
imp 1576 6
imp 1577 6
all 1578
imp 1579 6
imp 1580 6
all 1581
imp 1582 6
imp 1583 536
imp 1584 6
imp 1585 6
imp 416 1586
imp 1587 6
imp 1588 6
all 1589
imp 1590 6
imp 1591 6
all 1592
imp 1593 6
imp 1467 1594
all 1595
imp 1596 6
imp 1463 1597
imp 1598 6
imp 1599 6
imp 380 1600
imp 1601 6
imp 1602 6
all 1603
imp 1604 6
imp 1605 6
all 1606
imp 1607 6
imp 1608 6
imp 1563 1609
imp 1610 6
imp 1611 6
all 1612
imp 1613 6
imp 1447 1614
all 1615
imp 1616 6
imp 1443 1617
imp 1618 6
imp 1619 6
imp 1428 1620
imp 1621 6
imp 1622 6
imp 1424 1623
imp 1624 6
imp 1625 6
all 1626
imp 1627 6
imp 1628 6
all 1629
imp 1630 6
imp 1631 6
all 1632
imp 1633 6
imp 1634 6
all 1635
imp 1636 6
imp 1412 1637
imp 224 1638
imp 170 1639
imp 81 1640
imp 1392 1641
imp 803 1642
imp 716 1643
all 1644
all 1645
all 1646
all 1647
all 1648
all 1649
all 1650
all 1651
all 1652
all 1653
= 3 44
imp 1655 6
all 1656
imp 1657 6
= 12 4
imp 1659 6
all 1660
imp 1661 6
* 0 4
+ 1663 10
s 1664
* 1665 31
s 1666
= 20 1667
imp 1668 6
all 1669
imp 1670 6
* 2 1667
+ 1672 18
= 1210 1673
imp 1674 6
all 1675
imp 1676 6
imp 1677 6
imp 1671 1678
imp 1679 6
* 1665 51
s 1681
= 43 1682
imp 1683 6
all 1684
imp 1685 6
* 2 1682
+ 1687 41
= 24 1688
imp 1689 6
all 1690
imp 1691 6
imp 1692 6
imp 1686 1693
imp 1694 6
= 62 13
imp 1696 6
all 1697
imp 1698 6
imp 1699 71
imp 1700 6
imp 1695 1701
imp 1680 1702
imp 1662 1703
imp 1658 1704
all 1705
all 1706
all 1707
all 1708
* 41 197
s 1710
+ 1711 2
= 1712 126
imp 1713 6
all 1714
imp 1715 6
+ 131 1710
= 0 1717
imp 1718 6
all 1719
imp 1720 6
imp 1721 6
imp 1716 1722
imp 1723 6
imp 118 1724
imp 174 1725
all 1726
all 1727
s 230
+ 1729 2
= 1730 199
imp 1731 6
all 1732
imp 1733 6
+ 204 230
= 18 1735
imp 1736 6
all 1737
imp 1738 6
imp 1739 6
imp 1734 1740
imp 1741 6
imp 1742 6
imp 1728 1743
imp 1744 6
imp 1745 6
imp 99 1746
imp 1747 6
imp 1748 6
all 1749
imp 1750 6
imp 1751 6
all 1752
imp 1753 6
* 4 13
* 1755 63
s 1756
* 41 1757
s 1758
+ 1759 2
= 1760 126
imp 1761 6
all 1762
imp 1763 6
+ 131 1758
= 0 1765
imp 1766 6
all 1767
imp 1768 6
imp 1769 6
imp 1764 1770
imp 1771 6
imp 118 1772
imp 1416 1773
all 1774
all 1775
* 566 41
s 1777
= 12 1778
imp 1779 6
all 1780
imp 1781 6
* 2 1778
+ 1783 10
= 18 1784
imp 1785 6
all 1786
imp 1787 6
imp 1788 6
imp 1782 1789
imp 1790 6
imp 1791 6
imp 1776 1792
imp 1793 6
imp 1794 6
imp 99 1795
imp 1796 6
imp 1797 6
all 1798
imp 1799 6
imp 1800 6
all 1801
imp 1802 6
= 43 10
imp 1804 6
all 1805
imp 1806 6
= 20 51
imp 1808 6
all 1809
imp 1810 6
= 43 251
imp 1812 6
all 1813
imp 1814 6
imp 368 1815
imp 1811 1816
all 1817
all 1818
imp 118 1815
imp 1811 1820
all 1821
all 1822
= 12 24
imp 1824 6
all 1825
imp 1826 6
imp 1827 1138
imp 1828 6
imp 1829 6
all 1830
imp 1831 6
imp 1832 6
all 1833
imp 1834 6
imp 1835 6
all 1836
imp 1837 6
= 43 51
imp 1839 6
all 1840
imp 1841 6
* 1098 41
s 1843
= 12 1844
imp 1845 6
all 1846
imp 1847 6
* 2 1844
+ 1849 10
= 18 1850
imp 1851 6
all 1852
imp 1853 6
imp 1854 6
imp 1848 1855
imp 1856 6
= 43 1210
imp 1858 6
all 1859
imp 1860 6
* 44 270
+ 1862 119
s 1863
* 1864 477
s 1865
= 3 1866
imp 1867 6
all 1868
imp 1869 6
* 2 1866
+ 1871 0
= 471 1872
imp 1873 6
all 1874
imp 1875 6
imp 1876 6
imp 1870 1877
imp 1878 6
* 1864 881
s 1880
= 12 1881
imp 1882 6
all 1883
imp 1884 6
* 2 1881
+ 1886 10
= 852 1887
imp 1888 6
all 1889
imp 1890 6
imp 1891 6
imp 1885 1892
imp 1893 6
= 470 321
imp 1895 6
all 1896
imp 1897 6
= 476 327
imp 1898 1899
+ 321 2
= 1901 18
imp 1902 6
all 1903
imp 1904 6
imp 1905 485
imp 1906 6
imp 1900 1907
imp 1908 6
imp 1909 494
imp 1910 6
imp 1911 6
imp 1219 1912
imp 1913 6
imp 1914 6
imp 1894 1915
imp 1916 6
imp 1917 6
imp 1879 1918
imp 1919 6
imp 1920 6
all 1921
imp 1922 6
imp 1923 6
all 1924
imp 1925 6
imp 1926 6
all 1927
imp 1928 6
imp 1929 6
all 1930
imp 1931 6
imp 1932 536
imp 1933 6
imp 1934 6
imp 416 1935
imp 1936 6
imp 1937 6
all 1938
imp 1939 6
imp 1940 6
all 1941
imp 1942 6
imp 1861 1943
all 1944
imp 1945 6
imp 1857 1946
imp 1947 6
imp 1948 6
imp 380 1949
imp 1950 6
imp 1951 6
all 1952
imp 1953 6
imp 1954 6
all 1955
imp 1956 6
imp 1297 1912
imp 1958 6
imp 1959 6
imp 1894 1960
imp 1961 6
imp 1962 6
imp 1879 1963
imp 1964 6
imp 1965 6
all 1966
imp 1967 6
imp 1968 6
all 1969
imp 1970 6
imp 1971 6
all 1972
imp 1973 6
imp 1974 6
all 1975
imp 1976 6
imp 1977 536
imp 1978 6
imp 1979 6
imp 416 1980
imp 1981 6
imp 1982 6
all 1983
imp 1984 6
imp 1985 6
all 1986
imp 1987 6
imp 1861 1988
all 1989
imp 1990 6
imp 1857 1991
imp 1992 6
imp 1993 6
imp 380 1994
imp 1995 6
imp 1996 6
all 1997
imp 1998 6
imp 1999 6
all 2000
imp 2001 6
imp 2002 6
imp 1957 2003
imp 2004 6
imp 2005 6
all 2006
imp 2007 6
imp 1842 2008
all 2009
imp 2010 6
imp 1838 2011
imp 2012 6
imp 2013 6
imp 1823 2014
imp 2015 6
imp 2016 6
imp 1819 2017
imp 2018 6
imp 2019 6
all 2020
imp 2021 6
imp 2022 6
all 2023
imp 2024 6
imp 2025 6
all 2026
imp 2027 6
imp 2028 6
all 2029
imp 2030 6
imp 1807 2031
imp 1803 2032
imp 1754 2033
imp 1709 2034
imp 1392 2035
imp 803 2036
imp 716 2037
= 3 51
imp 2039 6
all 2040
imp 2041 6
= 12 44
imp 2043 6
all 2044
imp 2045 6
* 0 44
+ 2047 10
s 2048
* 2049 1210
s 2050
= 20 2051
imp 2052 6
all 2053
imp 2054 6
* 2 2051
+ 2056 18
= 1093 2057
imp 2058 6
all 2059
imp 2060 6
imp 2061 6
imp 2055 2062
imp 2063 6
* 2049 24
s 2065
= 43 2066
imp 2067 6
all 2068
imp 2069 6
* 2 2066
+ 2071 41
= 31 2072
imp 2073 6
all 2074
imp 2075 6
imp 2076 6
imp 2070 2077
imp 2078 6
= 62 4
imp 2080 6
all 2081
imp 2082 6
imp 2083 71
imp 2084 6
imp 2079 2085
imp 2064 2086
imp 2046 2087
imp 2042 2088
all 2089
all 2090
all 2091
all 2092
* 41 566
s 2094
+ 2095 2
= 2096 126
imp 2097 6
all 2098
imp 2099 6
+ 131 2094
= 0 2101
imp 2102 6
all 2103
imp 2104 6
imp 2105 6
imp 2100 2106
imp 2107 6
imp 118 2108
imp 1416 2109
all 2110
all 2111
= 3 1778
imp 2113 6
all 2114
imp 2115 6
+ 1783 0
= 18 2117
imp 2118 6
all 2119
imp 2120 6
imp 2121 6
imp 2116 2122
imp 2123 6
imp 2124 6
imp 2112 2125
imp 2126 6
imp 2127 6
imp 99 2128
imp 2129 6
imp 2130 6
all 2131
imp 2132 6
imp 2133 6
all 2134
imp 2135 6
* 44 4
* 2137 13
s 2138
* 41 2139
s 2140
+ 2141 2
= 2142 126
imp 2143 6
all 2144
imp 2145 6
+ 131 2140
= 0 2147
imp 2148 6
all 2149
imp 2150 6
imp 2151 6
imp 2146 2152
imp 2153 6
imp 118 2154
imp 1811 2155
all 2156
all 2157
* 251 41
s 2159
= 12 2160
imp 2161 6
all 2162
imp 2163 6
* 2 2160
+ 2165 10
= 18 2166
imp 2167 6
all 2168
imp 2169 6
imp 2170 6
imp 2164 2171
imp 2172 6
imp 2173 6
imp 2158 2174
imp 2175 6
imp 2176 6
imp 99 2177
imp 2178 6
imp 2179 6
all 2180
imp 2181 6
imp 2182 6
all 2183
imp 2184 6
= 20 24
imp 2186 6
all 2187
imp 2188 6
s 44
= 43 2190
imp 2191 6
all 2192
imp 2193 6
imp 368 2194
imp 2189 2195
all 2196
all 2197
imp 118 2194
imp 2189 2199
all 2200
all 2201
= 12 31
imp 2203 6
all 2204
imp 2205 6
imp 2206 1138
imp 2207 6
imp 2208 6
all 2209
imp 2210 6
imp 2211 6
all 2212
imp 2213 6
imp 2214 6
all 2215
imp 2216 6
= 43 24
imp 2218 6
all 2219
imp 2220 6
s 1210
* 2222 41
s 2223
= 12 2224
imp 2225 6
all 2226
imp 2227 6
* 2 2224
+ 2229 10
= 18 2230
imp 2231 6
all 2232
imp 2233 6
imp 2234 6
imp 2228 2235
imp 2236 6
* 44 397
+ 2238 119
s 2239
* 2240 471
s 2241
= 3 2242
imp 2243 6
all 2244
imp 2245 6
* 2 2242
+ 2247 0
= 1188 2248
imp 2249 6
all 2250
imp 2251 6
imp 2252 6
imp 2246 2253
imp 2254 6
* 2240 852
s 2256
= 12 2257
imp 2258 6
all 2259
imp 2260 6
* 2 2257
+ 2262 10
= 477 2263
imp 2264 6
all 2265
imp 2266 6
imp 2267 6
imp 2261 2268
imp 2269 6
= 470 349
imp 2271 6
all 2272
imp 2273 6
= 476 321
imp 2274 2275
+ 349 2
= 2277 18
imp 2278 6
all 2279
imp 2280 6
imp 2281 485
imp 2282 6
imp 2276 2283
imp 2284 6
imp 2285 494
imp 2286 6
imp 2287 6
imp 1219 2288
imp 2289 6
imp 2290 6
imp 2270 2291
imp 2292 6
imp 2293 6
imp 2255 2294
imp 2295 6
imp 2296 6
all 2297
imp 2298 6
imp 2299 6
all 2300
imp 2301 6
imp 2302 6
all 2303
imp 2304 6
imp 2305 6
all 2306
imp 2307 6
imp 2308 536
imp 2309 6
imp 2310 6
imp 416 2311
imp 2312 6
imp 2313 6
all 2314
imp 2315 6
imp 2316 6
all 2317
imp 2318 6
imp 1153 2319
all 2320
imp 2321 6
imp 2237 2322
imp 2323 6
imp 2324 6
imp 380 2325
imp 2326 6
imp 2327 6
all 2328
imp 2329 6
imp 2330 6
all 2331
imp 2332 6
imp 1297 2288
imp 2334 6
imp 2335 6
imp 2270 2336
imp 2337 6
imp 2338 6
imp 2255 2339
imp 2340 6
imp 2341 6
all 2342
imp 2343 6
imp 2344 6
all 2345
imp 2346 6
imp 2347 6
all 2348
imp 2349 6
imp 2350 6
all 2351
imp 2352 6
imp 2353 536
imp 2354 6
imp 2355 6
imp 416 2356
imp 2357 6
imp 2358 6
all 2359
imp 2360 6
imp 2361 6
all 2362
imp 2363 6
imp 1153 2364
all 2365
imp 2366 6
imp 2237 2367
imp 2368 6
imp 2369 6
imp 380 2370
imp 2371 6
imp 2372 6
all 2373
imp 2374 6
imp 2375 6
all 2376
imp 2377 6
imp 2378 6
imp 2333 2379
imp 2380 6
imp 2381 6
all 2382
imp 2383 6
imp 2221 2384
all 2385
imp 2386 6
imp 2217 2387
imp 2388 6
imp 2389 6
imp 2202 2390
imp 2391 6
imp 2392 6
imp 2198 2393
imp 2394 6
imp 2395 6
all 2396
imp 2397 6
imp 2398 6
all 2399
imp 2400 6
imp 2401 6
all 2402
imp 2403 6
imp 2404 6
all 2405
imp 2406 6
imp 1412 2407
imp 2185 2408
imp 2136 2409
imp 2093 2410
imp 1392 2411
imp 803 2412
imp 716 2413
all 2414
= 3 24
imp 2416 6
all 2417
imp 2418 6
* 0 51
+ 2420 10
s 2421
* 2422 1093
s 2423
= 20 2424
imp 2425 6
all 2426
imp 2427 6
* 2 2424
+ 2429 18
= 253 2430
imp 2431 6
all 2432
imp 2433 6
imp 2434 6
imp 2428 2435
imp 2436 6
* 2422 31
s 2438
= 43 2439
imp 2440 6
all 2441
imp 2442 6
* 2 2439
+ 2444 41
= 1210 2445
imp 2446 6
all 2447
imp 2448 6
imp 2449 6
imp 2443 2450
imp 2451 6
= 62 44
imp 2453 6
all 2454
imp 2455 6
imp 2456 71
imp 2457 6
imp 2452 2458
imp 2437 2459
imp 1432 2460
imp 2419 2461
all 2462
all 2463
all 2464
all 2465
imp 1811 140
all 2467
all 2468
= 3 2160
imp 2470 6
all 2471
imp 2472 6
+ 2165 0
= 18 2474
imp 2475 6
all 2476
imp 2477 6
imp 2478 6
imp 2473 2479
imp 2480 6
imp 2481 6
imp 2469 2482
imp 2483 6
imp 2484 6
imp 99 2485
imp 2486 6
imp 2487 6
all 2488
imp 2489 6
imp 2490 6
all 2491
imp 2492 6
* 51 44
* 2494 119
s 2495
* 41 2496
s 2497
+ 2498 2
= 2499 126
imp 2500 6
all 2501
imp 2502 6
+ 131 2497
= 0 2504
imp 2505 6
all 2506
imp 2507 6
imp 2508 6
imp 2503 2509
imp 2510 6
imp 118 2511
imp 2189 2512
all 2513
all 2514
* 2190 41
s 2516
= 12 2517
imp 2518 6
all 2519
imp 2520 6
* 2 2517
+ 2522 10
= 18 2523
imp 2524 6
all 2525
imp 2526 6
imp 2527 6
imp 2521 2528
imp 2529 6
imp 2530 6
imp 2515 2531
imp 2532 6
imp 2533 6
imp 99 2534
imp 2535 6
imp 2536 6
all 2537
imp 2538 6
imp 2539 6
all 2540
imp 2541 6
= 20 31
imp 2543 6
all 2544
imp 2545 6
imp 2546 1421
all 2547
all 2548
imp 2546 1425
all 2550
all 2551
= 12 1210
imp 2553 6
all 2554
imp 2555 6
imp 2556 1138
imp 2557 6
imp 2558 6
all 2559
imp 2560 6
imp 2561 6
all 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
s 1093
* 2568 41
s 2569
= 12 2570
imp 2571 6
all 2572
imp 2573 6
* 2 2570
+ 2575 10
= 18 2576
imp 2577 6
all 2578
imp 2579 6
imp 2580 6
imp 2574 2581
imp 2582 6
= 43 253
imp 2584 6
all 2585
imp 2586 6
* 44 881
+ 2588 119
s 2589
* 2590 1188
s 2591
= 3 2592
imp 2593 6
all 2594
imp 2595 6
* 2 2592
+ 2597 0
= 417 2598
imp 2599 6
all 2600
imp 2601 6
imp 2602 6
imp 2596 2603
imp 2604 6
* 2590 477
s 2606
= 12 2607
imp 2608 6
all 2609
imp 2610 6
* 2 2607
+ 2612 10
= 471 2613
imp 2614 6
all 2615
imp 2616 6
imp 2617 6
imp 2611 2618
imp 2619 6
imp 2620 1521
imp 2621 6
imp 2622 6
imp 2605 2623
imp 2624 6
imp 2625 6
all 2626
imp 2627 6
imp 2628 6
all 2629
imp 2630 6
imp 2631 6
all 2632
imp 2633 6
imp 2634 6
all 2635
imp 2636 6
imp 2637 536
imp 2638 6
imp 2639 6
imp 416 2640
imp 2641 6
imp 2642 6
all 2643
imp 2644 6
imp 2645 6
all 2646
imp 2647 6
imp 2587 2648
all 2649
imp 2650 6
imp 2583 2651
imp 2652 6
imp 2653 6
imp 380 2654
imp 2655 6
imp 2656 6
all 2657
imp 2658 6
imp 2659 6
all 2660
imp 2661 6
imp 2620 1566
imp 2663 6
imp 2664 6
imp 2605 2665
imp 2666 6
imp 2667 6
all 2668
imp 2669 6
imp 2670 6
all 2671
imp 2672 6
imp 2673 6
all 2674
imp 2675 6
imp 2676 6
all 2677
imp 2678 6
imp 2679 536
imp 2680 6
imp 2681 6
imp 416 2682
imp 2683 6
imp 2684 6
all 2685
imp 2686 6
imp 2687 6
all 2688
imp 2689 6
imp 2587 2690
all 2691
imp 2692 6
imp 2583 2693
imp 2694 6
imp 2695 6
imp 380 2696
imp 2697 6
imp 2698 6
all 2699
imp 2700 6
imp 2701 6
all 2702
imp 2703 6
imp 2704 6
imp 2662 2705
imp 2706 6
imp 2707 6
all 2708
imp 2709 6
imp 1467 2710
all 2711
imp 2712 6
imp 2567 2713
imp 2714 6
imp 2715 6
imp 2552 2716
imp 2717 6
imp 2718 6
imp 2549 2719
imp 2720 6
imp 2721 6
all 2722
imp 2723 6
imp 2724 6
all 2725
imp 2726 6
imp 2727 6
all 2728
imp 2729 6
imp 2730 6
all 2731
imp 2732 6
imp 1412 2733
imp 2542 2734
imp 2493 2735
imp 2466 2736
imp 1392 2737
imp 803 2738
imp 716 2739
all 2740
all 2741
= 3 31
imp 2743 6
all 2744
imp 2745 6
* 0 24
+ 2747 10
s 2748
* 2749 253
s 2750
= 20 2751
imp 2752 6
all 2753
imp 2754 6
* 2 2751
+ 2756 18
= 327 2757
imp 2758 6
all 2759
imp 2760 6
imp 2761 6
imp 2755 2762
imp 2763 6
* 2749 1210
s 2765
= 43 2766
imp 2767 6
all 2768
imp 2769 6
* 2 2766
+ 2771 41
= 1093 2772
imp 2773 6
all 2774
imp 2775 6
imp 2776 6
imp 2770 2777
imp 2778 6
imp 2779 73
imp 2764 2780
imp 1827 2781
imp 2746 2782
all 2783
all 2784
all 2785
all 2786
imp 2189 140
all 2788
all 2789
= 3 2517
imp 2791 6
all 2792
imp 2793 6
+ 2522 0
= 18 2795
imp 2796 6
all 2797
imp 2798 6
imp 2799 6
imp 2794 2800
imp 2801 6
imp 2802 6
imp 2790 2803
imp 2804 6
imp 2805 6
imp 99 2806
imp 2807 6
imp 2808 6
all 2809
imp 2810 6
imp 2811 6
all 2812
imp 2813 6
* 24 63
* 2815 119
s 2816
* 41 2817
s 2818
+ 2819 2
= 2820 126
imp 2821 6
all 2822
imp 2823 6
+ 131 2818
= 0 2825
imp 2826 6
all 2827
imp 2828 6
imp 2829 6
imp 2824 2830
imp 2831 6
imp 118 2832
imp 2546 2833
all 2834
all 2835
s 51
* 2837 41
s 2838
= 12 2839
imp 2840 6
all 2841
imp 2842 6
* 2 2839
+ 2844 10
= 18 2845
imp 2846 6
all 2847
imp 2848 6
imp 2849 6
imp 2843 2850
imp 2851 6
imp 2852 6
imp 2836 2853
imp 2854 6
imp 2855 6
imp 99 2856
imp 2857 6
imp 2858 6
all 2859
imp 2860 6
imp 2861 6
all 2862
imp 2863 6
= 20 1210
imp 2865 6
all 2866
imp 2867 6
imp 2868 1421
all 2869
all 2870
imp 2868 1425
all 2872
all 2873
= 12 1093
imp 2875 6
all 2876
imp 2877 6
imp 2878 1138
imp 2879 6
imp 2880 6
all 2881
imp 2882 6
imp 2883 6
all 2884
imp 2885 6
imp 2886 6
all 2887
imp 2888 6
* 254 41
s 2890
= 12 2891
imp 2892 6
all 2893
imp 2894 6
* 2 2891
+ 2896 10
= 18 2897
imp 2898 6
all 2899
imp 2900 6
imp 2901 6
imp 2895 2902
imp 2903 6
= 43 327
imp 2905 6
all 2906
imp 2907 6
* 44 852
+ 2909 119
s 2910
* 2911 417
s 2912
= 3 2913
imp 2914 6
all 2915
imp 2916 6
* 2 2913
+ 2918 0
= 942 2919
imp 2920 6
all 2921
imp 2922 6
imp 2923 6
imp 2917 2924
imp 2925 6
* 2911 471
s 2927
= 12 2928
imp 2929 6
all 2930
imp 2931 6
* 2 2928
+ 2933 10
= 1188 2934
imp 2935 6
all 2936
imp 2937 6
imp 2938 6
imp 2932 2939
imp 2940 6
imp 2941 1521
imp 2942 6
imp 2943 6
imp 2926 2944
imp 2945 6
imp 2946 6
all 2947
imp 2948 6
imp 2949 6
all 2950
imp 2951 6
imp 2952 6
all 2953
imp 2954 6
imp 2955 6
all 2956
imp 2957 6
imp 2958 536
imp 2959 6
imp 2960 6
imp 416 2961
imp 2962 6
imp 2963 6
all 2964
imp 2965 6
imp 2966 6
all 2967
imp 2968 6
imp 2908 2969
all 2970
imp 2971 6
imp 2904 2972
imp 2973 6
imp 2974 6
imp 380 2975
imp 2976 6
imp 2977 6
all 2978
imp 2979 6
imp 2980 6
all 2981
imp 2982 6
imp 2941 1566
imp 2984 6
imp 2985 6
imp 2926 2986
imp 2987 6
imp 2988 6
all 2989
imp 2990 6
imp 2991 6
all 2992
imp 2993 6
imp 2994 6
all 2995
imp 2996 6
imp 2997 6
all 2998
imp 2999 6
imp 3000 536
imp 3001 6
imp 3002 6
imp 416 3003
imp 3004 6
imp 3005 6
all 3006
imp 3007 6
imp 3008 6
all 3009
imp 3010 6
imp 2908 3011
all 3012
imp 3013 6
imp 2904 3014
imp 3015 6
imp 3016 6
imp 380 3017
imp 3018 6
imp 3019 6
all 3020
imp 3021 6
imp 3022 6
all 3023
imp 3024 6
imp 3025 6
imp 2983 3026
imp 3027 6
imp 3028 6
all 3029
imp 3030 6
imp 1861 3031
all 3032
imp 3033 6
imp 2889 3034
imp 3035 6
imp 3036 6
imp 2874 3037
imp 3038 6
imp 3039 6
imp 2871 3040
imp 3041 6
imp 3042 6
all 3043
imp 3044 6
imp 3045 6
all 3046
imp 3047 6
imp 3048 6
all 3049
imp 3050 6
imp 3051 6
all 3052
imp 3053 6
imp 1412 3054
imp 2864 3055
imp 2814 3056
imp 2787 3057
imp 1392 3058
imp 803 3059
imp 716 3060
all 3061
all 3062
all 3063
= 3 1210
imp 3065 6
all 3066
imp 3067 6
* 23 327
s 3069
= 20 3070
imp 3071 6
all 3072
imp 3073 6
* 2 3070
+ 3075 18
= 321 3076
imp 3077 6
all 3078
imp 3079 6
imp 3080 6
imp 3074 3081
imp 3082 6
* 23 1093
s 3084
= 43 3085
imp 3086 6
all 3087
imp 3088 6
* 2 3085
+ 3090 41
= 253 3091
imp 3092 6
all 3093
imp 3094 6
imp 3095 6
imp 3089 3096
imp 3097 6
imp 3098 73
imp 3083 3099
imp 17 3100
imp 3068 3101
all 3102
all 3103
all 3104
all 3105
imp 2868 193
all 3107
all 3108
imp 1463 6
imp 3109 3110
imp 3111 6
imp 3112 6
imp 99 3113
imp 3114 6
imp 3115 6
all 3116
imp 3117 6
imp 3118 6
all 3119
imp 3120 6
* 1470 942
s 3122
= 3 3123
imp 3124 6
all 3125
imp 3126 6
* 2 3123
+ 3128 0
= 438 3129
imp 3130 6
all 3131
imp 3132 6
imp 3133 6
imp 3127 3134
imp 3135 6
* 1470 1188
s 3137
= 12 3138
imp 3139 6
all 3140
imp 3141 6
* 2 3138
+ 3143 10
= 417 3144
imp 3145 6
all 3146
imp 3147 6
imp 3148 6
imp 3142 3149
imp 3150 6
imp 3151 1521
imp 3152 6
imp 3153 6
imp 3136 3154
imp 3155 6
imp 3156 6
all 3157
imp 3158 6
imp 3159 6
all 3160
imp 3161 6
imp 3162 6
all 3163
imp 3164 6
imp 3165 6
all 3166
imp 3167 6
imp 3168 536
imp 3169 6
imp 3170 6
imp 416 3171
imp 3172 6
imp 3173 6
all 3174
imp 3175 6
imp 3176 6
all 3177
imp 3178 6
imp 1467 3179
all 3180
imp 3181 6
imp 1463 3182
imp 3183 6
imp 3184 6
imp 380 3185
imp 3186 6
imp 3187 6
all 3188
imp 3189 6
imp 3190 6
all 3191
imp 3192 6
imp 3151 1566
imp 3194 6
imp 3195 6
imp 3136 3196
imp 3197 6
imp 3198 6
all 3199
imp 3200 6
imp 3201 6
all 3202
imp 3203 6
imp 3204 6
all 3205
imp 3206 6
imp 3207 6
all 3208
imp 3209 6
imp 3210 536
imp 3211 6
imp 3212 6
imp 416 3213
imp 3214 6
imp 3215 6
all 3216
imp 3217 6
imp 3218 6
all 3219
imp 3220 6
imp 1467 3221
all 3222
imp 3223 6
imp 1463 3224
imp 3225 6
imp 3226 6
imp 380 3227
imp 3228 6
imp 3229 6
all 3230
imp 3231 6
imp 3232 6
all 3233
imp 3234 6
imp 3235 6
imp 3193 3236
imp 3237 6
imp 3238 6
all 3239
imp 3240 6
imp 1153 3241
all 3242
imp 3243 6
imp 1443 3244
imp 3245 6
imp 3246 6
imp 1428 3247
imp 3248 6
imp 3249 6
imp 1424 3250
imp 3251 6
imp 3252 6
all 3253
imp 3254 6
imp 3255 6
all 3256
imp 3257 6
imp 3258 6
all 3259
imp 3260 6
imp 3261 6
all 3262
imp 3263 6
imp 1412 3264
imp 3121 3265
imp 170 3266
imp 3106 3267
imp 1392 3268
imp 803 3269
imp 716 3270
all 3271
all 3272
all 3273
all 3274
* 23 321
s 3276
= 20 3277
imp 3278 6
all 3279
imp 3280 6
* 2 3277
+ 3282 18
= 349 3283
imp 3284 6
all 3285
imp 3286 6
imp 3287 6
imp 3281 3288
imp 3289 6
* 23 253
s 3291
= 43 3292
imp 3293 6
all 3294
imp 3295 6
* 2 3292
+ 3297 41
= 327 3298
imp 3299 6
all 3300
imp 3301 6
imp 3302 6
imp 3296 3303
imp 3304 6
imp 3305 73
imp 3290 3306
imp 17 3307
imp 9 3308
all 3309
all 3310
all 3311
all 3312
* 1470 438
s 3314
= 3 3315
imp 3316 6
all 3317
imp 3318 6
* 2 3315
+ 3320 0
= 445 3321
imp 3322 6
all 3323
imp 3324 6
imp 3325 6
imp 3319 3326
imp 3327 6
* 1470 417
s 3329
= 12 3330
imp 3331 6
all 3332
imp 3333 6
* 2 3330
+ 3335 10
= 942 3336
imp 3337 6
all 3338
imp 3339 6
imp 3340 6
imp 3334 3341
imp 3342 6
imp 3343 1521
imp 3344 6
imp 3345 6
imp 3328 3346
imp 3347 6
imp 3348 6
all 3349
imp 3350 6
imp 3351 6
all 3352
imp 3353 6
imp 3354 6
all 3355
imp 3356 6
imp 3357 6
all 3358
imp 3359 6
imp 3360 536
imp 3361 6
imp 3362 6
imp 416 3363
imp 3364 6
imp 3365 6
all 3366
imp 3367 6
imp 3368 6
all 3369
imp 3370 6
imp 1467 3371
all 3372
imp 3373 6
imp 1463 3374
imp 3375 6
imp 3376 6
imp 380 3377
imp 3378 6
imp 3379 6
all 3380
imp 3381 6
imp 3382 6
all 3383
imp 3384 6
imp 3343 1566
imp 3386 6
imp 3387 6
imp 3328 3388
imp 3389 6
imp 3390 6
all 3391
imp 3392 6
imp 3393 6
all 3394
imp 3395 6
imp 3396 6
all 3397
imp 3398 6
imp 3399 6
all 3400
imp 3401 6
imp 3402 536
imp 3403 6
imp 3404 6
imp 416 3405
imp 3406 6
imp 3407 6
all 3408
imp 3409 6
imp 3410 6
all 3411
imp 3412 6
imp 1467 3413
all 3414
imp 3415 6
imp 1463 3416
imp 3417 6
imp 3418 6
imp 380 3419
imp 3420 6
imp 3421 6
all 3422
imp 3423 6
imp 3424 6
all 3425
imp 3426 6
imp 3427 6
imp 3385 3428
imp 3429 6
imp 3430 6
all 3431
imp 3432 6
imp 1447 3433
all 3434
imp 3435 6
imp 1443 3436
imp 3437 6
imp 3438 6
imp 1428 3439
imp 3440 6
imp 3441 6
imp 1424 3442
imp 3443 6
imp 3444 6
all 3445
imp 3446 6
imp 3447 6
all 3448
imp 3449 6
imp 3450 6
all 3451
imp 3452 6
imp 3453 6
all 3454
imp 3455 6
imp 1412 3456
imp 224 3457
imp 170 3458
imp 3313 3459
imp 1392 3460
imp 803 3461
imp 716 3462
all 3463
all 3464
all 3465
all 3466
all 3467
* 23 349
s 3469
= 20 3470
imp 3471 6
all 3472
imp 3473 6
* 2 3470
+ 3475 18
= 270 3476
imp 3477 6
all 3478
imp 3479 6
imp 3480 6
imp 3474 3481
imp 3482 6
= 321 53
imp 3484 6
all 3485
imp 3486 6
imp 3487 6
imp 50 3488
imp 3489 6
imp 3490 73
imp 3483 3491
imp 17 3492
imp 9 3493
all 3494
all 3495
all 3496
all 3497
* 1470 445
s 3499
= 3 3500
imp 3501 6
all 3502
imp 3503 6
* 2 3500
+ 3505 0
= 421 3506
imp 3507 6
all 3508
imp 3509 6
imp 3510 6
imp 3504 3511
imp 3512 6
= 438 1493
imp 3514 6
all 3515
imp 3516 6
imp 3517 6
imp 1491 3518
imp 3519 6
imp 3520 1521
imp 3521 6
imp 3522 6
imp 3513 3523
imp 3524 6
imp 3525 6
all 3526
imp 3527 6
imp 3528 6
all 3529
imp 3530 6
imp 3531 6
all 3532
imp 3533 6
imp 3534 6
all 3535
imp 3536 6
imp 3537 536
imp 3538 6
imp 3539 6
imp 416 3540
imp 3541 6
imp 3542 6
all 3543
imp 3544 6
imp 3545 6
all 3546
imp 3547 6
imp 1467 3548
all 3549
imp 3550 6
imp 1463 3551
imp 3552 6
imp 3553 6
imp 380 3554
imp 3555 6
imp 3556 6
all 3557
imp 3558 6
imp 3559 6
all 3560
imp 3561 6
imp 3520 1566
imp 3563 6
imp 3564 6
imp 3513 3565
imp 3566 6
imp 3567 6
all 3568
imp 3569 6
imp 3570 6
all 3571
imp 3572 6
imp 3573 6
all 3574
imp 3575 6
imp 3576 6
all 3577
imp 3578 6
imp 3579 536
imp 3580 6
imp 3581 6
imp 416 3582
imp 3583 6
imp 3584 6
all 3585
imp 3586 6
imp 3587 6
all 3588
imp 3589 6
imp 1467 3590
all 3591
imp 3592 6
imp 1463 3593
imp 3594 6
imp 3595 6
imp 380 3596
imp 3597 6
imp 3598 6
all 3599
imp 3600 6
imp 3601 6
all 3602
imp 3603 6
imp 3604 6
imp 3562 3605
imp 3606 6
imp 3607 6
all 3608
imp 3609 6
imp 1447 3610
all 3611
imp 3612 6
imp 1443 3613
imp 3614 6
imp 3615 6
imp 1428 3616
imp 3617 6
imp 3618 6
imp 1424 3619
imp 3620 6
imp 3621 6
all 3622
imp 3623 6
imp 3624 6
all 3625
imp 3626 6
imp 3627 6
all 3628
imp 3629 6
imp 3630 6
all 3631
imp 3632 6
imp 1412 3633
imp 224 3634
imp 170 3635
imp 3498 3636
imp 1392 3637
imp 803 3638
imp 716 3639
all 3640
all 3641
all 3642
all 3643
all 3644
all 3645
* 23 270
s 3647
= 20 3648
imp 3649 6
all 3650
imp 3651 6
* 2 3648
+ 3653 18
= 397 3654
imp 3655 6
all 3656
imp 3657 6
imp 3658 6
imp 3652 3659
imp 3660 6
imp 3661 74
imp 17 3662
imp 9 3663
all 3664
all 3665
all 3666
all 3667
* 1470 421
s 3669
= 3 3670
imp 3671 6
all 3672
imp 3673 6
* 2 3670
+ 3675 0
= 428 3676
imp 3677 6
all 3678
imp 3679 6
imp 3680 6
imp 3674 3681
imp 3682 6
imp 3683 1524
imp 3684 6
imp 3685 6
all 3686
imp 3687 6
imp 3688 6
all 3689
imp 3690 6
imp 3691 6
all 3692
imp 3693 6
imp 3694 6
all 3695
imp 3696 6
imp 3697 536
imp 3698 6
imp 3699 6
imp 416 3700
imp 3701 6
imp 3702 6
all 3703
imp 3704 6
imp 3705 6
all 3706
imp 3707 6
imp 1467 3708
all 3709
imp 3710 6
imp 1463 3711
imp 3712 6
imp 3713 6
imp 380 3714
imp 3715 6
imp 3716 6
all 3717
imp 3718 6
imp 3719 6
all 3720
imp 3721 6
imp 3683 1569
imp 3723 6
imp 3724 6
all 3725
imp 3726 6
imp 3727 6
all 3728
imp 3729 6
imp 3730 6
all 3731
imp 3732 6
imp 3733 6
all 3734
imp 3735 6
imp 3736 536
imp 3737 6
imp 3738 6
imp 416 3739
imp 3740 6
imp 3741 6
all 3742
imp 3743 6
imp 3744 6
all 3745
imp 3746 6
imp 1467 3747
all 3748
imp 3749 6
imp 1463 3750
imp 3751 6
imp 3752 6
imp 380 3753
imp 3754 6
imp 3755 6
all 3756
imp 3757 6
imp 3758 6
all 3759
imp 3760 6
imp 3761 6
imp 3722 3762
imp 3763 6
imp 3764 6
all 3765
imp 3766 6
imp 1447 3767
all 3768
imp 3769 6
imp 1443 3770
imp 3771 6
imp 3772 6
imp 1428 3773
imp 3774 6
imp 3775 6
imp 1424 3776
imp 3777 6
imp 3778 6
all 3779
imp 3780 6
imp 3781 6
all 3782
imp 3783 6
imp 3784 6
all 3785
imp 3786 6
imp 3787 6
all 3788
imp 3789 6
imp 1412 3790
imp 224 3791
imp 170 3792
imp 3668 3793
imp 1392 3794
imp 803 3795
imp 716 3796
all 3797
all 3798
all 3799
all 3800
all 3801
all 3802
all 3803
= 881 33
imp 3805 6
all 3806
imp 3807 6
imp 3808 6
imp 30 3809
imp 3810 6
imp 3811 74
imp 17 3812
imp 9 3813
all 3814
all 3815
all 3816
all 3817
= 932 1478
imp 3819 6
all 3820
imp 3821 6
imp 3822 6
imp 1476 3823
imp 3824 6
imp 3825 1524
imp 3826 6
imp 3827 6
all 3828
imp 3829 6
imp 3830 6
all 3831
imp 3832 6
imp 3833 6
all 3834
imp 3835 6
imp 3836 6
all 3837
imp 3838 6
imp 3839 536
imp 3840 6
imp 3841 6
imp 416 3842
imp 3843 6
imp 3844 6
all 3845
imp 3846 6
imp 3847 6
all 3848
imp 3849 6
imp 1467 3850
all 3851
imp 3852 6
imp 1463 3853
imp 3854 6
imp 3855 6
imp 380 3856
imp 3857 6
imp 3858 6
all 3859
imp 3860 6
imp 3861 6
all 3862
imp 3863 6
imp 3825 1569
imp 3865 6
imp 3866 6
all 3867
imp 3868 6
imp 3869 6
all 3870
imp 3871 6
imp 3872 6
all 3873
imp 3874 6
imp 3875 6
all 3876
imp 3877 6
imp 3878 536
imp 3879 6
imp 3880 6
imp 416 3881
imp 3882 6
imp 3883 6
all 3884
imp 3885 6
imp 3886 6
all 3887
imp 3888 6
imp 1467 3889
all 3890
imp 3891 6
imp 1463 3892
imp 3893 6
imp 3894 6
imp 380 3895
imp 3896 6
imp 3897 6
all 3898
imp 3899 6
imp 3900 6
all 3901
imp 3902 6
imp 3903 6
imp 3864 3904
imp 3905 6
imp 3906 6
all 3907
imp 3908 6
imp 1447 3909
all 3910
imp 3911 6
imp 1443 3912
imp 3913 6
imp 3914 6
imp 1428 3915
imp 3916 6
imp 3917 6
imp 1424 3918
imp 3919 6
imp 3920 6
all 3921
imp 3922 6
imp 3923 6
all 3924
imp 3925 6
imp 3926 6
all 3927
imp 3928 6
imp 3929 6
all 3930
imp 3931 6
imp 1412 3932
imp 224 3933
imp 170 3934
imp 3818 3935
imp 1392 3936
imp 803 3937
imp 716 3938
all 3939
all 3940
all 3941
all 3942
all 3943
all 3944
all 3945
all 3946
hyp
spec 1653 13 3948
spec 3947 63 3949
spec 3804 119 3950
spec 3646 225 3951
spec 3468 230 3952
spec 3275 0 3953
spec 3064 10 3954
spec 2742 18 3955
spec 2415 41 3956
spec 2038 2 3957
mp 716 3958 3948
mp 803 3959 3948
mp 1392 3960 3948
gen 3961
gen 3962
gen 3963
gen 3964
gen 3965
gen 3966
gen 3967
gen 3968
gen 3969
gen 3970
intro 3971
intro 3972
intro 3973
intro 3974
* 328 230
s 3976
= 252 3977
imp 3978 6
all 3979
imp 3980 6
* 2 3977
+ 3982 4
= 225 3983
imp 3984 6
all 3985
imp 3986 6
imp 3987 6
imp 3981 3988
imp 3989 6
= 12 836
imp 3991 6
all 3992
imp 3993 6
* 322 41
+ 3995 18
= 2 3996
imp 3997 6
imp 3994 3998
imp 3999 6
imp 320 4000
imp 304 4001
imp 289 4002
imp 585 4003
all 4004
all 4005
all 4006
all 4007
imp 4008 6
imp 3990 4009
imp 4010 6
imp 4011 6
imp 250 4012
imp 4013 6
= 20 270
imp 4015 6
all 4016
imp 4017 6
* 857 41
s 4019
= 12 4020
imp 4021 6
all 4022
imp 4023 6
* 2 4020
+ 4025 10
= 18 4026
imp 4027 6
all 4028
imp 4029 6
imp 4030 6
imp 4024 4031
imp 4032 6
= 43 881
imp 4034 6
all 4035
imp 4036 6
* 44 942
+ 4038 119
s 4039
* 4040 428
s 4041
= 3 4042
imp 4043 6
all 4044
imp 4045 6
* 2 4042
+ 4047 0
= 932 4048
imp 4049 6
all 4050
imp 4051 6
imp 4052 6
imp 4046 4053
imp 4054 6
* 4040 445
s 4056
= 12 4057
imp 4058 6
all 4059
imp 4060 6
* 2 4057
+ 4062 10
= 421 4063
imp 4064 6
all 4065
imp 4066 6
imp 4067 6
imp 4061 4068
imp 4069 6
= 470 1188
imp 4071 6
all 4072
imp 4073 6
= 476 471
imp 4074 4075
+ 1188 2
= 4077 18
imp 4078 6
all 4079
imp 4080 6
imp 4081 485
imp 4082 6
imp 4076 4083
imp 4084 6
imp 4085 494
imp 4086 6
imp 4087 6
imp 469 4088
imp 4089 6
imp 4090 6
imp 4070 4091
imp 4092 6
imp 4093 6
imp 4055 4094
imp 4095 6
imp 4096 6
all 4097
imp 4098 6
imp 4099 6
all 4100
imp 4101 6
imp 4102 6
all 4103
imp 4104 6
imp 4105 6
all 4106
imp 4107 6
imp 4108 536
imp 4109 6
imp 4110 6
imp 416 4111
imp 4112 6
imp 4113 6
all 4114
imp 4115 6
imp 4116 6
all 4117
imp 4118 6
imp 4037 4119
all 4120
imp 4121 6
imp 4033 4122
imp 4123 6
imp 4124 6
imp 380 4125
imp 4126 6
imp 4127 6
all 4128
imp 4129 6
imp 4130 6
all 4131
imp 4132 6
imp 368 4133
imp 4018 4134
all 4135
all 4136
s 3995
= 567 4138
imp 4139 6
all 4140
imp 4141 6
* 2 4138
+ 4143 13
= 18 4144
imp 4145 6
all 4146
imp 4147 6
imp 4148 6
imp 4142 4149
imp 4150 6
= 3 881
imp 4152 6
all 4153
imp 4154 6
* 397 270
* 4156 349
s 4157
= 12 4158
imp 4159 6
all 4160
imp 4161 6
* 633 41
+ 4163 18
= 2 4164
imp 4165 6
imp 4162 4166
imp 4167 6
imp 630 4168
imp 615 4169
imp 600 4170
imp 4155 4171
all 4172
all 4173
all 4174
all 4175
imp 4176 6
imp 4151 4177
imp 4178 6
imp 4179 6
imp 380 4180
imp 4181 6
imp 4182 6
imp 4137 4183
imp 4184 6
imp 4185 6
imp 4014 4186
imp 4187 6
imp 4188 6
all 4189
imp 4190 6
imp 4191 6
all 4192
imp 4193 6
imp 4194 6
all 4195
imp 4196 6
imp 4197 6
all 4198
imp 4199 6
imp 4200 6
all 4201
imp 4202 6
imp 4203 6
all 4204
imp 4205 6
imp 4206 6
all 4207
imp 4208 6
imp 4209 6
all 4210
imp 4211 6
imp 4212 6
imp 234 4213
imp 4214 6
imp 118 4215
imp 739 4216
all 4217
all 4218
imp 4219 6
all 4220
imp 4221 6
imp 4222 6
all 4223
imp 4224 6
imp 1803 4225
imp 1754 4226
imp 1709 4227
imp 716 4228
* 322 230
s 4230
= 252 4231
imp 4232 6
all 4233
imp 4234 6
* 2 4231
+ 4236 4
= 225 4237
imp 4238 6
all 4239
imp 4240 6
imp 4241 6
imp 4235 4242
imp 4243 6
= 12 381
imp 4245 6
all 4246
imp 4247 6
* 836 41
+ 4249 18
= 2 4250
imp 4251 6
imp 4248 4252
imp 4253 6
imp 320 4254
imp 304 4255
imp 289 4256
imp 4155 4257
all 4258
all 4259
all 4260
all 4261
imp 4262 6
imp 4244 4263
imp 4264 6
imp 4265 6
imp 250 4266
imp 4267 6
= 20 397
imp 4269 6
all 4270
imp 4271 6
s 881
* 4273 41
s 4274
= 12 4275
imp 4276 6
all 4277
imp 4278 6
* 2 4275
+ 4280 10
= 18 4281
imp 4282 6
all 4283
imp 4284 6
imp 4285 6
imp 4279 4286
imp 4287 6
= 43 852
imp 4289 6
all 4290
imp 4291 6
* 44 438
+ 4293 119
s 4294
* 4295 932
s 4296
= 3 4297
imp 4298 6
all 4299
imp 4300 6
* 2 4297
+ 4302 0
= 909 4303
imp 4304 6
all 4305
imp 4306 6
imp 4307 6
imp 4301 4308
imp 4309 6
* 4295 421
s 4311
= 12 4312
imp 4313 6
all 4314
imp 4315 6
* 2 4312
+ 4317 10
= 428 4318
imp 4319 6
all 4320
imp 4321 6
imp 4322 6
imp 4316 4323
imp 4324 6
= 470 417
imp 4326 6
all 4327
imp 4328 6
= 476 1188
imp 4329 4330
+ 417 2
= 4332 18
imp 4333 6
all 4334
imp 4335 6
imp 4336 485
imp 4337 6
imp 4331 4338
imp 4339 6
imp 4340 494
imp 4341 6
imp 4342 6
imp 469 4343
imp 4344 6
imp 4345 6
imp 4325 4346
imp 4347 6
imp 4348 6
imp 4310 4349
imp 4350 6
imp 4351 6
all 4352
imp 4353 6
imp 4354 6
all 4355
imp 4356 6
imp 4357 6
all 4358
imp 4359 6
imp 4360 6
all 4361
imp 4362 6
imp 4363 536
imp 4364 6
imp 4365 6
imp 416 4366
imp 4367 6
imp 4368 6
all 4369
imp 4370 6
imp 4371 6
all 4372
imp 4373 6
imp 4292 4374
all 4375
imp 4376 6
imp 4288 4377
imp 4378 6
imp 4379 6
imp 380 4380
imp 4381 6
imp 4382 6
all 4383
imp 4384 6
imp 4385 6
all 4386
imp 4387 6
imp 368 4388
imp 4272 4389
all 4390
all 4391
s 4249
= 567 4393
imp 4394 6
all 4395
imp 4396 6
* 2 4393
+ 4398 13
= 18 4399
imp 4400 6
all 4401
imp 4402 6
imp 4403 6
imp 4397 4404
imp 4405 6
= 12 1035
imp 4407 6
all 4408
imp 4409 6
* 4158 41
+ 4411 18
= 2 4412
imp 4413 6
imp 4410 4414
imp 4415 6
imp 630 4416
imp 615 4417
imp 600 4418
imp 856 4419
all 4420
all 4421
all 4422
all 4423
imp 4424 6
imp 4406 4425
imp 4426 6
imp 4427 6
imp 380 4428
imp 4429 6
imp 4430 6
imp 4392 4431
imp 4432 6
imp 4433 6
imp 4268 4434
imp 4435 6
imp 4436 6
all 4437
imp 4438 6
imp 4439 6
all 4440
imp 4441 6
imp 4442 6
all 4443
imp 4444 6
imp 4445 6
all 4446
imp 4447 6
imp 4448 6
all 4449
imp 4450 6
imp 4451 6
all 4452
imp 4453 6
imp 4454 6
all 4455
imp 4456 6
imp 4457 6
all 4458
imp 4459 6
imp 4460 6
imp 234 4461
imp 4462 6
imp 118 4463
imp 229 4464
all 4465
all 4466
imp 4467 6
all 4468
imp 4469 6
imp 4470 6
all 4471
imp 4472 6
imp 2185 4473
imp 2136 4474
imp 2093 4475
imp 716 4476
all 4477
imp 856 337
all 4479
all 4480
all 4481
all 4482
imp 4483 6
imp 851 4484
imp 4485 6
imp 4486 6
imp 250 4487
imp 4488 6
imp 941 500
imp 4490 6
imp 4491 6
imp 925 4492
imp 4493 6
imp 4494 6
all 4495
imp 4496 6
imp 4497 6
all 4498
imp 4499 6
imp 4500 6
all 4501
imp 4502 6
imp 4503 6
all 4504
imp 4505 6
imp 4506 536
imp 4507 6
imp 4508 6
imp 416 4509
imp 4510 6
imp 4511 6
all 4512
imp 4513 6
imp 4514 6
all 4515
imp 4516 6
imp 905 4517
all 4518
imp 4519 6
imp 901 4520
imp 4521 6
imp 4522 6
imp 380 4523
imp 4524 6
imp 4525 6
all 4526
imp 4527 6
imp 4528 6
all 4529
imp 4530 6
imp 368 4531
imp 885 4532
all 4533
all 4534
* 1026 321
s 4536
= 12 4537
imp 4538 6
all 4539
imp 4540 6
* 1033 327
s 4542
* 4543 41
+ 4544 18
= 2 4545
imp 4546 6
imp 4541 4547
imp 4548 6
imp 630 4549
imp 615 4550
imp 600 4551
imp 1025 4552
all 4553
all 4554
all 4555
all 4556
imp 4557 6
imp 1021 4558
imp 4559 6
imp 4560 6
imp 380 4561
imp 4562 6
imp 4563 6
imp 4535 4564
imp 4565 6
imp 4566 6
imp 4489 4567
imp 4568 6
imp 4569 6
all 4570
imp 4571 6
imp 4572 6
all 4573
imp 4574 6
imp 4575 6
all 4576
imp 4577 6
imp 4578 6
all 4579
imp 4580 6
imp 4581 6
all 4582
imp 4583 6
imp 4584 6
all 4585
imp 4586 6
imp 4587 6
all 4588
imp 4589 6
imp 4590 6
all 4591
imp 4592 6
imp 4593 6
imp 234 4594
imp 4595 6
imp 118 4596
imp 229 4597
all 4598
all 4599
imp 4600 6
all 4601
imp 4602 6
imp 4603 6
all 4604
imp 4605 6
imp 2542 4606
imp 2493 4607
imp 2466 4608
imp 716 4609
all 4610
all 4611
* 381 230
s 4613
= 252 4614
imp 4615 6
all 4616
imp 4617 6
* 2 4614
+ 4619 4
= 225 4620
imp 4621 6
all 4622
imp 4623 6
imp 4624 6
imp 4618 4625
imp 4626 6
imp 1025 337
all 4628
all 4629
all 4630
all 4631
imp 4632 6
imp 4627 4633
imp 4634 6
imp 4635 6
imp 250 4636
imp 4637 6
= 20 852
imp 4639 6
all 4640
imp 4641 6
s 477
* 4643 41
s 4644
= 12 4645
imp 4646 6
all 4647
imp 4648 6
* 2 4645
+ 4650 10
= 18 4651
imp 4652 6
all 4653
imp 4654 6
imp 4655 6
imp 4649 4656
imp 4657 6
= 43 471
imp 4659 6
all 4660
imp 4661 6
* 44 421
+ 4663 119
s 4664
* 4665 916
s 4666
= 3 4667
imp 4668 6
all 4669
imp 4670 6
v n37
* 2 4667
+ 4673 0
= 4672 4674
imp 4675 6
all 4676
imp 4677 6
imp 4678 6
imp 4671 4679
imp 4680 6
* 4665 932
s 4682
= 12 4683
imp 4684 6
all 4685
imp 4686 6
* 2 4683
+ 4688 10
= 909 4689
imp 4690 6
all 4691
imp 4692 6
imp 4693 6
imp 4687 4694
imp 4695 6
imp 4696 500
imp 4697 6
imp 4698 6
imp 4681 4699
imp 4700 6
imp 4701 6
all 4702
imp 4703 6
imp 4704 6
all 4705
imp 4706 6
imp 4707 6
all 4708
imp 4709 6
imp 4710 6
all 4711
imp 4712 6
imp 4713 536
imp 4714 6
imp 4715 6
imp 416 4716
imp 4717 6
imp 4718 6
all 4719
imp 4720 6
imp 4721 6
all 4722
imp 4723 6
imp 4662 4724
all 4725
imp 4726 6
imp 4658 4727
imp 4728 6
imp 4729 6
imp 380 4730
imp 4731 6
imp 4732 6
all 4733
imp 4734 6
imp 4735 6
all 4736
imp 4737 6
imp 368 4738
imp 4642 4739
all 4740
all 4741
= 567 4020
imp 4743 6
all 4744
imp 4745 6
+ 4025 13
= 18 4747
imp 4748 6
all 4749
imp 4750 6
imp 4751 6
imp 4746 4752
imp 4753 6
= 3 471
imp 4755 6
all 4756
imp 4757 6
* 477 349
* 4759 321
s 4760
= 12 4761
imp 4762 6
all 4763
imp 4764 6
* 852 321
* 4766 327
s 4767
* 4768 41
+ 4769 18
= 2 4770
imp 4771 6
imp 4765 4772
imp 4773 6
imp 630 4774
imp 615 4775
imp 600 4776
imp 4758 4777
all 4778
all 4779
all 4780
all 4781
imp 4782 6
imp 4754 4783
imp 4784 6
imp 4785 6
imp 380 4786
imp 4787 6
imp 4788 6
imp 4742 4789
imp 4790 6
imp 4791 6
imp 4638 4792
imp 4793 6
imp 4794 6
all 4795
imp 4796 6
imp 4797 6
all 4798
imp 4799 6
imp 4800 6
all 4801
imp 4802 6
imp 4803 6
all 4804
imp 4805 6
imp 4806 6
all 4807
imp 4808 6
imp 4809 6
all 4810
imp 4811 6
imp 4812 6
all 4813
imp 4814 6
imp 4815 6
all 4816
imp 4817 6
imp 4818 6
imp 234 4819
imp 4820 6
imp 118 4821
imp 229 4822
all 4823
all 4824
imp 4825 6
all 4826
imp 4827 6
imp 4828 6
all 4829
imp 4830 6
imp 2864 4831
imp 2814 4832
imp 2787 4833
imp 716 4834
all 4835
all 4836
all 4837
= 20 477
imp 4839 6
all 4840
imp 4841 6
* 420 4672
s 4843
= 3 4844
imp 4845 6
all 4846
imp 4847 6
v n38
* 2 4844
+ 4850 0
= 4849 4851
imp 4852 6
all 4853
imp 4854 6
imp 4855 6
imp 4848 4856
imp 4857 6
* 420 909
s 4859
= 12 4860
imp 4861 6
all 4862
imp 4863 6
* 2 4860
+ 4865 10
= 916 4866
imp 4867 6
all 4868
imp 4869 6
imp 4870 6
imp 4864 4871
imp 4872 6
imp 4873 500
imp 4874 6
imp 4875 6
imp 4858 4876
imp 4877 6
imp 4878 6
all 4879
imp 4880 6
imp 4881 6
all 4882
imp 4883 6
imp 4884 6
all 4885
imp 4886 6
imp 4887 6
all 4888
imp 4889 6
imp 4890 536
imp 4891 6
imp 4892 6
imp 416 4893
imp 4894 6
imp 4895 6
all 4896
imp 4897 6
imp 4898 6
all 4899
imp 4900 6
imp 401 4901
all 4902
imp 4903 6
imp 396 4904
imp 4905 6
imp 4906 6
imp 380 4907
imp 4908 6
imp 4909 6
all 4910
imp 4911 6
imp 4912 6
all 4913
imp 4914 6
imp 368 4915
imp 4842 4916
all 4917
all 4918
= 567 4275
imp 4920 6
all 4921
imp 4922 6
+ 4280 13
= 18 4924
imp 4925 6
all 4926
imp 4927 6
imp 4928 6
imp 4923 4929
imp 4930 6
= 3 1188
imp 4932 6
all 4933
imp 4934 6
imp 4935 649
all 4936
all 4937
all 4938
all 4939
imp 4940 6
imp 4931 4941
imp 4942 6
imp 4943 6
imp 380 4944
imp 4945 6
imp 4946 6
imp 4919 4947
imp 4948 6
imp 4949 6
imp 348 4950
imp 4951 6
imp 4952 6
all 4953
imp 4954 6
imp 4955 6
all 4956
imp 4957 6
imp 4958 6
all 4959
imp 4960 6
imp 4961 6
all 4962
imp 4963 6
imp 4964 6
all 4965
imp 4966 6
imp 4967 6
all 4968
imp 4969 6
imp 4970 6
all 4971
imp 4972 6
imp 4973 6
all 4974
imp 4975 6
imp 4976 6
imp 234 4977
imp 4978 6
imp 118 4979
imp 229 4980
all 4981
all 4982
imp 4983 6
all 4984
imp 4985 6
imp 4986 6
all 4987
imp 4988 6
imp 3121 4989
imp 170 4990
imp 3106 4991
imp 716 4992
all 4993
all 4994
all 4995
all 4996
* 420 4849
s 4998
= 3 4999
imp 5000 6
all 5001
imp 5002 6
v n39
* 2 4999
+ 5005 0
= 5004 5006
imp 5007 6
all 5008
imp 5009 6
imp 5010 6
imp 5003 5011
imp 5012 6
* 420 916
s 5014
= 12 5015
imp 5016 6
all 5017
imp 5018 6
* 2 5015
+ 5020 10
= 4672 5021
imp 5022 6
all 5023
imp 5024 6
imp 5025 6
imp 5019 5026
imp 5027 6
imp 5028 500
imp 5029 6
imp 5030 6
imp 5013 5031
imp 5032 6
imp 5033 6
all 5034
imp 5035 6
imp 5036 6
all 5037
imp 5038 6
imp 5039 6
all 5040
imp 5041 6
imp 5042 6
all 5043
imp 5044 6
imp 5045 536
imp 5046 6
imp 5047 6
imp 416 5048
imp 5049 6
imp 5050 6
all 5051
imp 5052 6
imp 5053 6
all 5054
imp 5055 6
imp 401 5056
all 5057
imp 5058 6
imp 396 5059
imp 5060 6
imp 5061 6
imp 380 5062
imp 5063 6
imp 5064 6
all 5065
imp 5066 6
imp 5067 6
all 5068
imp 5069 6
imp 368 5070
imp 353 5071
all 5072
all 5073
imp 5074 661
imp 5075 6
imp 5076 6
imp 348 5077
imp 5078 6
imp 5079 6
all 5080
imp 5081 6
imp 5082 6
all 5083
imp 5084 6
imp 5085 6
all 5086
imp 5087 6
imp 5088 6
all 5089
imp 5090 6
imp 5091 6
all 5092
imp 5093 6
imp 5094 6
all 5095
imp 5096 6
imp 5097 6
all 5098
imp 5099 6
imp 5100 6
all 5101
imp 5102 6
imp 5103 6
imp 234 5104
imp 5105 6
imp 118 5106
imp 229 5107
all 5108
all 5109
imp 5110 6
all 5111
imp 5112 6
imp 5113 6
all 5114
imp 5115 6
imp 224 5116
imp 170 5117
imp 3313 5118
imp 716 5119
all 5120
all 5121
all 5122
all 5123
all 5124
* 420 5004
s 5126
= 3 5127
imp 5128 6
all 5129
imp 5130 6
v n40
* 2 5127
+ 5133 0
= 5132 5134
imp 5135 6
all 5136
imp 5137 6
imp 5138 6
imp 5131 5139
imp 5140 6
= 4849 447
imp 5142 6
all 5143
imp 5144 6
imp 5145 6
imp 444 5146
imp 5147 6
imp 5148 500
imp 5149 6
imp 5150 6
imp 5141 5151
imp 5152 6
imp 5153 6
all 5154
imp 5155 6
imp 5156 6
all 5157
imp 5158 6
imp 5159 6
all 5160
imp 5161 6
imp 5162 6
all 5163
imp 5164 6
imp 5165 536
imp 5166 6
imp 5167 6
imp 416 5168
imp 5169 6
imp 5170 6
all 5171
imp 5172 6
imp 5173 6
all 5174
imp 5175 6
imp 401 5176
all 5177
imp 5178 6
imp 396 5179
imp 5180 6
imp 5181 6
imp 380 5182
imp 5183 6
imp 5184 6
all 5185
imp 5186 6
imp 5187 6
all 5188
imp 5189 6
imp 368 5190
imp 353 5191
all 5192
all 5193
imp 5194 661
imp 5195 6
imp 5196 6
imp 348 5197
imp 5198 6
imp 5199 6
all 5200
imp 5201 6
imp 5202 6
all 5203
imp 5204 6
imp 5205 6
all 5206
imp 5207 6
imp 5208 6
all 5209
imp 5210 6
imp 5211 6
all 5212
imp 5213 6
imp 5214 6
all 5215
imp 5216 6
imp 5217 6
all 5218
imp 5219 6
imp 5220 6
all 5221
imp 5222 6
imp 5223 6
imp 234 5224
imp 5225 6
imp 118 5226
imp 229 5227
all 5228
all 5229
imp 5230 6
all 5231
imp 5232 6
imp 5233 6
all 5234
imp 5235 6
imp 224 5236
imp 170 5237
imp 3498 5238
imp 716 5239
all 5240
all 5241
all 5242
all 5243
all 5244
all 5245
* 420 5132
s 5247
= 3 5248
imp 5249 6
all 5250
imp 5251 6
v n41
* 2 5248
+ 5254 0
= 5253 5255
imp 5256 6
all 5257
imp 5258 6
imp 5259 6
imp 5252 5260
imp 5261 6
imp 5262 503
imp 5263 6
imp 5264 6
all 5265
imp 5266 6
imp 5267 6
all 5268
imp 5269 6
imp 5270 6
all 5271
imp 5272 6
imp 5273 6
all 5274
imp 5275 6
imp 5276 536
imp 5277 6
imp 5278 6
imp 416 5279
imp 5280 6
imp 5281 6
all 5282
imp 5283 6
imp 5284 6
all 5285
imp 5286 6
imp 401 5287
all 5288
imp 5289 6
imp 396 5290
imp 5291 6
imp 5292 6
imp 380 5293
imp 5294 6
imp 5295 6
all 5296
imp 5297 6
imp 5298 6
all 5299
imp 5300 6
imp 368 5301
imp 353 5302
all 5303
all 5304
imp 5305 661
imp 5306 6
imp 5307 6
imp 348 5308
imp 5309 6
imp 5310 6
all 5311
imp 5312 6
imp 5313 6
all 5314
imp 5315 6
imp 5316 6
all 5317
imp 5318 6
imp 5319 6
all 5320
imp 5321 6
imp 5322 6
all 5323
imp 5324 6
imp 5325 6
all 5326
imp 5327 6
imp 5328 6
all 5329
imp 5330 6
imp 5331 6
all 5332
imp 5333 6
imp 5334 6
imp 234 5335
imp 5336 6
imp 118 5337
imp 229 5338
all 5339
all 5340
imp 5341 6
all 5342
imp 5343 6
imp 5344 6
all 5345
imp 5346 6
imp 224 5347
imp 170 5348
imp 3668 5349
imp 716 5350
all 5351
all 5352
all 5353
all 5354
all 5355
all 5356
all 5357
v n42
= 5359 430
imp 5360 6
all 5361
imp 5362 6
imp 5363 6
imp 427 5364
imp 5365 6
imp 5366 503
imp 5367 6
imp 5368 6
all 5369
imp 5370 6
imp 5371 6
all 5372
imp 5373 6
imp 5374 6
all 5375
imp 5376 6
imp 5377 6
all 5378
imp 5379 6
imp 5380 536
imp 5381 6
imp 5382 6
imp 416 5383
imp 5384 6
imp 5385 6
all 5386
imp 5387 6
imp 5388 6
all 5389
imp 5390 6
imp 401 5391
all 5392
imp 5393 6
imp 396 5394
imp 5395 6
imp 5396 6
imp 380 5397
imp 5398 6
imp 5399 6
all 5400
imp 5401 6
imp 5402 6
all 5403
imp 5404 6
imp 368 5405
imp 353 5406
all 5407
all 5408
imp 5409 661
imp 5410 6
imp 5411 6
imp 348 5412
imp 5413 6
imp 5414 6
all 5415
imp 5416 6
imp 5417 6
all 5418
imp 5419 6
imp 5420 6
all 5421
imp 5422 6
imp 5423 6
all 5424
imp 5425 6
imp 5426 6
all 5427
imp 5428 6
imp 5429 6
all 5430
imp 5431 6
imp 5432 6
all 5433
imp 5434 6
imp 5435 6
all 5436
imp 5437 6
imp 5438 6
imp 234 5439
imp 5440 6
imp 118 5441
imp 229 5442
all 5443
all 5444
imp 5445 6
all 5446
imp 5447 6
imp 5448 6
all 5449
imp 5450 6
imp 224 5451
imp 170 5452
imp 3818 5453
imp 716 5454
all 5455
all 5456
all 5457
all 5458
all 5459
all 5460
all 5461
all 5462
spec 726 13 3948
spec 5463 63 5464
spec 5358 119 5465
spec 5246 225 5466
spec 5125 230 5467
spec 4997 0 5468
spec 4838 10 5469
spec 4612 18 5470
spec 4478 41 5471
spec 4229 2 5472
mp 716 5473 3948
mp 81 5474 3948
mp 170 5475 3948
mp 224 5476 3948
= 230 111
imp 5478 6
all 5479
imp 5480 6
imp 5481 6
imp 109 5482
imp 5483 6
= 43 225
imp 5485 6
all 5486
imp 5487 6
imp 5488 4213
imp 5489 6
imp 5484 5490
imp 739 5491
all 5492
all 5493
= 3 230
imp 5495 6
all 5496
imp 5497 6
= 12 63
imp 5499 6
all 5500
imp 5501 6
= 20 63
imp 5503 6
all 5504
imp 5505 6
= 225 746
imp 5507 6
all 5508
imp 5509 6
imp 5510 6
imp 745 5511
imp 5512 6
= 225 761
imp 5514 6
all 5515
imp 5516 6
imp 5517 6
imp 759 5518
imp 5519 6
imp 5520 6
imp 5513 5521
imp 5522 6
imp 5523 6
imp 741 5524
imp 5525 6
imp 5526 6
imp 5506 5527
imp 5528 6
imp 5529 6
imp 5502 5530
imp 5531 6
imp 5532 6
all 5533
imp 5534 6
imp 5535 6
all 5536
imp 5537 6
imp 5538 6
all 5539
imp 5540 6
imp 5498 5541
imp 5494 5542
imp 803 5543
= 43 119
imp 5545 6
all 5546
imp 5547 6
imp 5548 4461
imp 5549 6
imp 118 5550
imp 5506 5551
all 5552
all 5553
= 1730 225
imp 5555 6
all 5556
imp 5557 6
imp 103 775
imp 5559 6
imp 5560 6
imp 17 5561
imp 5562 6
imp 5563 6
all 5564
imp 5565 6
imp 5566 6
all 5567
imp 5568 6
imp 5569 6
all 5570
imp 5571 6
imp 5558 5572
imp 5554 5573
imp 803 5574
all 5575
imp 234 1086
imp 5577 6
imp 118 5578
imp 103 5579
all 5580
all 5581
imp 174 775
imp 5583 6
imp 5584 6
imp 1662 5585
imp 5586 6
imp 5587 6
all 5588
imp 5589 6
imp 5590 6
all 5591
imp 5592 6
imp 5593 6
all 5594
imp 5595 6
imp 735 5596
imp 5582 5597
imp 803 5598
all 5599
all 5600
= 12 4273
imp 5602 6
all 5603
imp 5604 6
+ 4019 18
= 2 5606
imp 5607 6
imp 5605 5608
imp 5609 6
imp 320 5610
imp 304 5611
imp 289 5612
imp 1025 5613
all 5614
all 5615
all 5616
all 5617
imp 5618 6
imp 4627 5619
imp 5620 6
imp 5621 6
imp 250 5622
imp 5623 6
= 470 438
imp 5625 6
all 5626
imp 5627 6
= 476 942
imp 5628 5629
+ 438 2
= 5631 18
imp 5632 6
all 5633
imp 5634 6
imp 5635 485
imp 5636 6
imp 5630 5637
imp 5638 6
imp 5639 494
imp 5640 6
imp 5641 6
imp 469 5642
imp 5643 6
imp 5644 6
imp 4696 5645
imp 5646 6
imp 5647 6
imp 4681 5648
imp 5649 6
imp 5650 6
all 5651
imp 5652 6
imp 5653 6
all 5654
imp 5655 6
imp 5656 6
all 5657
imp 5658 6
imp 5659 6
all 5660
imp 5661 6
imp 5662 536
imp 5663 6
imp 5664 6
imp 416 5665
imp 5666 6
imp 5667 6
all 5668
imp 5669 6
imp 5670 6
all 5671
imp 5672 6
imp 4662 5673
all 5674
imp 5675 6
imp 4658 5676
imp 5677 6
imp 5678 6
imp 380 5679
imp 5680 6
imp 5681 6
all 5682
imp 5683 6
imp 5684 6
all 5685
imp 5686 6
imp 368 5687
imp 4642 5688
all 5689
all 5690
* 477 852
* 5692 881
s 5693
= 12 5694
imp 5695 6
all 5696
imp 5697 6
* 1028 41
+ 5699 18
= 2 5700
imp 5701 6
imp 5698 5702
imp 5703 6
imp 630 5704
imp 615 5705
imp 600 5706
imp 4758 5707
all 5708
all 5709
all 5710
all 5711
imp 5712 6
imp 4754 5713
imp 5714 6
imp 5715 6
imp 380 5716
imp 5717 6
imp 5718 6
imp 5691 5719
imp 5720 6
imp 5721 6
imp 5624 5722
imp 5723 6
imp 5724 6
all 5725
imp 5726 6
imp 5727 6
all 5728
imp 5729 6
imp 5730 6
all 5731
imp 5732 6
imp 5733 6
all 5734
imp 5735 6
imp 5736 6
all 5737
imp 5738 6
imp 5739 6
all 5740
imp 5741 6
imp 5742 6
all 5743
imp 5744 6
imp 5745 6
all 5746
imp 5747 6
imp 5748 6
imp 234 5749
imp 5750 6
imp 118 5751
imp 229 5752
all 5753
all 5754
imp 5755 790
imp 803 5756
all 5757
all 5758
all 5759
* 857 230
s 5761
= 252 5762
imp 5763 6
all 5764
imp 5765 6
* 2 5762
+ 5767 4
= 225 5768
imp 5769 6
all 5770
imp 5771 6
imp 5772 6
imp 5766 5773
imp 5774 6
imp 4758 337
all 5776
all 5777
all 5778
all 5779
imp 5780 6
imp 5775 5781
imp 5782 6
imp 5783 6
imp 250 5784
imp 5785 6
s 471
* 5787 41
s 5788
= 12 5789
imp 5790 6
all 5791
imp 5792 6
* 2 5789
+ 5794 10
= 18 5795
imp 5796 6
all 5797
imp 5798 6
imp 5799 6
imp 5793 5800
imp 5801 6
= 43 1188
imp 5803 6
all 5804
imp 5805 6
* 44 428
+ 5807 119
s 5808
* 5809 4672
s 5810
= 3 5811
imp 5812 6
all 5813
imp 5814 6
* 2 5811
+ 5816 0
= 4849 5817
imp 5818 6
all 5819
imp 5820 6
imp 5821 6
imp 5815 5822
imp 5823 6
* 5809 909
s 5825
= 12 5826
imp 5827 6
all 5828
imp 5829 6
* 2 5826
+ 5831 10
= 916 5832
imp 5833 6
all 5834
imp 5835 6
imp 5836 6
imp 5830 5837
imp 5838 6
imp 5839 500
imp 5840 6
imp 5841 6
imp 5824 5842
imp 5843 6
imp 5844 6
all 5845
imp 5846 6
imp 5847 6
all 5848
imp 5849 6
imp 5850 6
all 5851
imp 5852 6
imp 5853 6
all 5854
imp 5855 6
imp 5856 536
imp 5857 6
imp 5858 6
imp 416 5859
imp 5860 6
imp 5861 6
all 5862
imp 5863 6
imp 5864 6
all 5865
imp 5866 6
imp 5806 5867
all 5868
imp 5869 6
imp 5802 5870
imp 5871 6
imp 5872 6
imp 380 5873
imp 5874 6
imp 5875 6
all 5876
imp 5877 6
imp 5878 6
all 5879
imp 5880 6
imp 368 5881
imp 4842 5882
all 5883
all 5884
* 471 477
* 5886 321
s 5887
= 12 5888
imp 5889 6
all 5890
imp 5891 6
* 5692 327
s 5893
* 5894 41
+ 5895 18
= 2 5896
imp 5897 6
imp 5892 5898
imp 5899 6
imp 630 5900
imp 615 5901
imp 600 5902
imp 4935 5903
all 5904
all 5905
all 5906
all 5907
imp 5908 6
imp 4931 5909
imp 5910 6
imp 5911 6
imp 380 5912
imp 5913 6
imp 5914 6
imp 5885 5915
imp 5916 6
imp 5917 6
imp 5786 5918
imp 5919 6
imp 5920 6
all 5921
imp 5922 6
imp 5923 6
all 5924
imp 5925 6
imp 5926 6
all 5927
imp 5928 6
imp 5929 6
all 5930
imp 5931 6
imp 5932 6
all 5933
imp 5934 6
imp 5935 6
all 5936
imp 5937 6
imp 5938 6
all 5939
imp 5940 6
imp 5941 6
all 5942
imp 5943 6
imp 5944 6
imp 234 5945
imp 5946 6
imp 118 5947
imp 229 5948
all 5949
all 5950
imp 5951 790
imp 803 5952
all 5953
all 5954
all 5955
all 5956
* 4273 230
s 5958
= 252 5959
imp 5960 6
all 5961
imp 5962 6
* 2 5959
+ 5964 4
= 225 5965
imp 5966 6
all 5967
imp 5968 6
imp 5969 6
imp 5963 5970
imp 5971 6
imp 4935 337
all 5973
all 5974
all 5975
all 5976
imp 5977 6
imp 5972 5978
imp 5979 6
imp 5980 6
imp 250 5981
imp 5982 6
= 20 471
imp 5984 6
all 5985
imp 5986 6
s 1188
* 5988 41
s 5989
= 12 5990
imp 5991 6
all 5992
imp 5993 6
* 2 5990
+ 5995 10
= 18 5996
imp 5997 6
all 5998
imp 5999 6
imp 6000 6
imp 5994 6001
imp 6002 6
= 43 417
imp 6004 6
all 6005
imp 6006 6
* 44 932
+ 6008 119
s 6009
* 6010 4849
s 6011
= 3 6012
imp 6013 6
all 6014
imp 6015 6
* 2 6012
+ 6017 0
= 5004 6018
imp 6019 6
all 6020
imp 6021 6
imp 6022 6
imp 6016 6023
imp 6024 6
* 6010 916
s 6026
= 12 6027
imp 6028 6
all 6029
imp 6030 6
* 2 6027
+ 6032 10
= 4672 6033
imp 6034 6
all 6035
imp 6036 6
imp 6037 6
imp 6031 6038
imp 6039 6
imp 6040 500
imp 6041 6
imp 6042 6
imp 6025 6043
imp 6044 6
imp 6045 6
all 6046
imp 6047 6
imp 6048 6
all 6049
imp 6050 6
imp 6051 6
all 6052
imp 6053 6
imp 6054 6
all 6055
imp 6056 6
imp 6057 536
imp 6058 6
imp 6059 6
imp 416 6060
imp 6061 6
imp 6062 6
all 6063
imp 6064 6
imp 6065 6
all 6066
imp 6067 6
imp 6007 6068
all 6069
imp 6070 6
imp 6003 6071
imp 6072 6
imp 6073 6
imp 380 6074
imp 6075 6
imp 6076 6
all 6077
imp 6078 6
imp 6079 6
all 6080
imp 6081 6
imp 368 6082
imp 5987 6083
all 6084
all 6085
= 567 888
imp 6087 6
all 6088
imp 6089 6
+ 893 13
= 18 6091
imp 6092 6
all 6093
imp 6094 6
imp 6095 6
imp 6090 6096
imp 6097 6
= 3 417
imp 6099 6
all 6100
imp 6101 6
* 1188 349
* 6103 321
s 6104
= 12 6105
imp 6106 6
all 6107
imp 6108 6
* 471 321
* 6110 327
s 6111
* 6112 41
+ 6113 18
= 2 6114
imp 6115 6
imp 6109 6116
imp 6117 6
imp 630 6118
imp 615 6119
imp 600 6120
imp 6102 6121
all 6122
all 6123
all 6124
all 6125
imp 6126 6
imp 6098 6127
imp 6128 6
imp 6129 6
imp 380 6130
imp 6131 6
imp 6132 6
imp 6086 6133
imp 6134 6
imp 6135 6
imp 5983 6136
imp 6137 6
imp 6138 6
all 6139
imp 6140 6
imp 6141 6
all 6142
imp 6143 6
imp 6144 6
all 6145
imp 6146 6
imp 6147 6
all 6148
imp 6149 6
imp 6150 6
all 6151
imp 6152 6
imp 6153 6
all 6154
imp 6155 6
imp 6156 6
all 6157
imp 6158 6
imp 6159 6
all 6160
imp 6161 6
imp 6162 6
imp 234 6163
imp 6164 6
imp 118 6165
imp 229 6166
all 6167
all 6168
imp 6169 790
imp 803 6170
all 6171
all 6172
all 6173
all 6174
all 6175
= 20 1188
imp 6177 6
all 6178
imp 6179 6
= 12 4844
imp 6181 6
all 6182
imp 6183 6
+ 4850 10
= 4849 6185
imp 6186 6
all 6187
imp 6188 6
imp 6189 6
imp 6184 6190
imp 6191 6
imp 6192 500
imp 6193 6
imp 6194 6
imp 5141 6195
imp 6196 6
imp 6197 6
all 6198
imp 6199 6
imp 6200 6
all 6201
imp 6202 6
imp 6203 6
all 6204
imp 6205 6
imp 6206 6
all 6207
imp 6208 6
imp 6209 536
imp 6210 6
imp 6211 6
imp 416 6212
imp 6213 6
imp 6214 6
all 6215
imp 6216 6
imp 6217 6
all 6218
imp 6219 6
imp 401 6220
all 6221
imp 6222 6
imp 396 6223
imp 6224 6
imp 6225 6
imp 380 6226
imp 6227 6
imp 6228 6
all 6229
imp 6230 6
imp 6231 6
all 6232
imp 6233 6
imp 368 6234
imp 6180 6235
all 6236
all 6237
= 567 4645
imp 6239 6
all 6240
imp 6241 6
+ 4650 13
= 18 6243
imp 6244 6
all 6245
imp 6246 6
imp 6247 6
imp 6242 6248
imp 6249 6
= 3 942
imp 6251 6
all 6252
imp 6253 6
imp 6254 649
all 6255
all 6256
all 6257
all 6258
imp 6259 6
imp 6250 6260
imp 6261 6
imp 6262 6
imp 380 6263
imp 6264 6
imp 6265 6
imp 6238 6266
imp 6267 6
imp 6268 6
imp 348 6269
imp 6270 6
imp 6271 6
all 6272
imp 6273 6
imp 6274 6
all 6275
imp 6276 6
imp 6277 6
all 6278
imp 6279 6
imp 6280 6
all 6281
imp 6282 6
imp 6283 6
all 6284
imp 6285 6
imp 6286 6
all 6287
imp 6288 6
imp 6289 6
all 6290
imp 6291 6
imp 6292 6
all 6293
imp 6294 6
imp 6295 6
imp 234 6296
imp 6297 6
imp 118 6298
imp 229 6299
all 6300
all 6301
imp 6302 790
imp 803 6303
all 6304
all 6305
all 6306
all 6307
all 6308
all 6309
= 12 4999
imp 6311 6
all 6312
imp 6313 6
+ 5005 10
= 5004 6315
imp 6316 6
all 6317
imp 6318 6
imp 6319 6
imp 6314 6320
imp 6321 6
imp 6322 500
imp 6323 6
imp 6324 6
imp 5262 6325
imp 6326 6
imp 6327 6
all 6328
imp 6329 6
imp 6330 6
all 6331
imp 6332 6
imp 6333 6
all 6334
imp 6335 6
imp 6336 6
all 6337
imp 6338 6
imp 6339 536
imp 6340 6
imp 6341 6
imp 416 6342
imp 6343 6
imp 6344 6
all 6345
imp 6346 6
imp 6347 6
all 6348
imp 6349 6
imp 401 6350
all 6351
imp 6352 6
imp 396 6353
imp 6354 6
imp 6355 6
imp 380 6356
imp 6357 6
imp 6358 6
all 6359
imp 6360 6
imp 6361 6
all 6362
imp 6363 6
imp 368 6364
imp 353 6365
all 6366
all 6367
imp 6368 661
imp 6369 6
imp 6370 6
imp 348 6371
imp 6372 6
imp 6373 6
all 6374
imp 6375 6
imp 6376 6
all 6377
imp 6378 6
imp 6379 6
all 6380
imp 6381 6
imp 6382 6
all 6383
imp 6384 6
imp 6385 6
all 6386
imp 6387 6
imp 6388 6
all 6389
imp 6390 6
imp 6391 6
all 6392
imp 6393 6
imp 6394 6
all 6395
imp 6396 6
imp 6397 6
imp 234 6398
imp 6399 6
imp 118 6400
imp 229 6401
all 6402
all 6403
imp 6404 790
imp 803 6405
all 6406
all 6407
all 6408
all 6409
all 6410
all 6411
all 6412
* 420 5253
s 6414
= 3 6415
imp 6416 6
all 6417
imp 6418 6
* 2 6415
+ 6420 0
= 5359 6421
imp 6422 6
all 6423
imp 6424 6
imp 6425 6
imp 6419 6426
imp 6427 6
= 5132 447
imp 6429 6
all 6430
imp 6431 6
imp 6432 6
imp 444 6433
imp 6434 6
imp 6435 500
imp 6436 6
imp 6437 6
imp 6428 6438
imp 6439 6
imp 6440 6
all 6441
imp 6442 6
imp 6443 6
all 6444
imp 6445 6
imp 6446 6
all 6447
imp 6448 6
imp 6449 6
all 6450
imp 6451 6
imp 6452 536
imp 6453 6
imp 6454 6
imp 416 6455
imp 6456 6
imp 6457 6
all 6458
imp 6459 6
imp 6460 6
all 6461
imp 6462 6
imp 401 6463
all 6464
imp 6465 6
imp 396 6466
imp 6467 6
imp 6468 6
imp 380 6469
imp 6470 6
imp 6471 6
all 6472
imp 6473 6
imp 6474 6
all 6475
imp 6476 6
imp 368 6477
imp 353 6478
all 6479
all 6480
imp 6481 661
imp 6482 6
imp 6483 6
imp 348 6484
imp 6485 6
imp 6486 6
all 6487
imp 6488 6
imp 6489 6
all 6490
imp 6491 6
imp 6492 6
all 6493
imp 6494 6
imp 6495 6
all 6496
imp 6497 6
imp 6498 6
all 6499
imp 6500 6
imp 6501 6
all 6502
imp 6503 6
imp 6504 6
all 6505
imp 6506 6
imp 6507 6
all 6508
imp 6509 6
imp 6510 6
imp 234 6511
imp 6512 6
imp 118 6513
imp 229 6514
all 6515
all 6516
imp 6517 790
imp 803 6518
all 6519
all 6520
all 6521
all 6522
all 6523
all 6524
all 6525
all 6526
* 420 5359
s 6528
= 3 6529
imp 6530 6
all 6531
imp 6532 6
v n43
* 2 6529
+ 6535 0
= 6534 6536
imp 6537 6
all 6538
imp 6539 6
imp 6540 6
imp 6533 6541
imp 6542 6
imp 6543 503
imp 6544 6
imp 6545 6
all 6546
imp 6547 6
imp 6548 6
all 6549
imp 6550 6
imp 6551 6
all 6552
imp 6553 6
imp 6554 6
all 6555
imp 6556 6
imp 6557 536
imp 6558 6
imp 6559 6
imp 416 6560
imp 6561 6
imp 6562 6
all 6563
imp 6564 6
imp 6565 6
all 6566
imp 6567 6
imp 401 6568
all 6569
imp 6570 6
imp 396 6571
imp 6572 6
imp 6573 6
imp 380 6574
imp 6575 6
imp 6576 6
all 6577
imp 6578 6
imp 6579 6
all 6580
imp 6581 6
imp 368 6582
imp 353 6583
all 6584
all 6585
imp 6586 661
imp 6587 6
imp 6588 6
imp 348 6589
imp 6590 6
imp 6591 6
all 6592
imp 6593 6
imp 6594 6
all 6595
imp 6596 6
imp 6597 6
all 6598
imp 6599 6
imp 6600 6
all 6601
imp 6602 6
imp 6603 6
all 6604
imp 6605 6
imp 6606 6
all 6607
imp 6608 6
imp 6609 6
all 6610
imp 6611 6
imp 6612 6
all 6613
imp 6614 6
imp 6615 6
imp 234 6616
imp 6617 6
imp 118 6618
imp 229 6619
all 6620
all 6621
imp 6622 790
imp 803 6623
all 6624
all 6625
all 6626
all 6627
all 6628
all 6629
all 6630
all 6631
all 6632
v n44
= 6634 430
imp 6635 6
all 6636
imp 6637 6
imp 6638 6
imp 427 6639
imp 6640 6
imp 6641 503
imp 6642 6
imp 6643 6
all 6644
imp 6645 6
imp 6646 6
all 6647
imp 6648 6
imp 6649 6
all 6650
imp 6651 6
imp 6652 6
all 6653
imp 6654 6
imp 6655 536
imp 6656 6
imp 6657 6
imp 416 6658
imp 6659 6
imp 6660 6
all 6661
imp 6662 6
imp 6663 6
all 6664
imp 6665 6
imp 401 6666
all 6667
imp 6668 6
imp 396 6669
imp 6670 6
imp 6671 6
imp 380 6672
imp 6673 6
imp 6674 6
all 6675
imp 6676 6
imp 6677 6
all 6678
imp 6679 6
imp 368 6680
imp 353 6681
all 6682
all 6683
imp 6684 661
imp 6685 6
imp 6686 6
imp 348 6687
imp 6688 6
imp 6689 6
all 6690
imp 6691 6
imp 6692 6
all 6693
imp 6694 6
imp 6695 6
all 6696
imp 6697 6
imp 6698 6
all 6699
imp 6700 6
imp 6701 6
all 6702
imp 6703 6
imp 6704 6
all 6705
imp 6706 6
imp 6707 6
all 6708
imp 6709 6
imp 6710 6
all 6711
imp 6712 6
imp 6713 6
imp 234 6714
imp 6715 6
imp 118 6716
imp 229 6717
all 6718
all 6719
imp 6720 790
imp 803 6721
all 6722
all 6723
all 6724
all 6725
all 6726
all 6727
all 6728
all 6729
all 6730
all 6731
spec 815 44 3948
spec 6732 4 6733
spec 6633 13 6734
spec 6527 63 6735
spec 6413 119 6736
spec 6310 225 6737
spec 6176 230 6738
spec 5957 0 6739
spec 5760 10 6740
spec 5601 18 6741
spec 5576 41 6742
spec 5544 2 6743
mp 803 6744 3948
mp 697 6745 3948
mp 731 6746 3948
= 43 2837
imp 6748 6
all 6749
imp 6750 6
imp 368 6751
imp 2546 6752
all 6753
all 6754
imp 118 6751
imp 2546 6756
all 6757
all 6758
= 470 270
imp 6760 6
all 6761
imp 6762 6
= 476 349
imp 6763 6764
+ 270 2
= 6766 18
imp 6767 6
all 6768
imp 6769 6
imp 6770 485
imp 6771 6
imp 6765 6772
imp 6773 6
imp 6774 494
imp 6775 6
imp 6776 6
imp 1219 6777
imp 6778 6
imp 6779 6
imp 2620 6780
imp 6781 6
imp 6782 6
imp 2605 6783
imp 6784 6
imp 6785 6
all 6786
imp 6787 6
imp 6788 6
all 6789
imp 6790 6
imp 6791 6
all 6792
imp 6793 6
imp 6794 6
all 6795
imp 6796 6
imp 6797 536
imp 6798 6
imp 6799 6
imp 416 6800
imp 6801 6
imp 6802 6
all 6803
imp 6804 6
imp 6805 6
all 6806
imp 6807 6
imp 2587 6808
all 6809
imp 6810 6
imp 2583 6811
imp 6812 6
imp 6813 6
imp 380 6814
imp 6815 6
imp 6816 6
all 6817
imp 6818 6
imp 6819 6
all 6820
imp 6821 6
imp 1297 6777
imp 6823 6
imp 6824 6
imp 2620 6825
imp 6826 6
imp 6827 6
imp 2605 6828
imp 6829 6
imp 6830 6
all 6831
imp 6832 6
imp 6833 6
all 6834
imp 6835 6
imp 6836 6
all 6837
imp 6838 6
imp 6839 6
all 6840
imp 6841 6
imp 6842 536
imp 6843 6
imp 6844 6
imp 416 6845
imp 6846 6
imp 6847 6
all 6848
imp 6849 6
imp 6850 6
all 6851
imp 6852 6
imp 2587 6853
all 6854
imp 6855 6
imp 2583 6856
imp 6857 6
imp 6858 6
imp 380 6859
imp 6860 6
imp 6861 6
all 6862
imp 6863 6
imp 6864 6
all 6865
imp 6866 6
imp 6867 6
imp 6822 6868
imp 6869 6
imp 6870 6
all 6871
imp 6872 6
imp 1467 6873
all 6874
imp 6875 6
imp 2567 6876
imp 6877 6
imp 6878 6
imp 6759 6879
imp 6880 6
imp 6881 6
imp 6755 6882
imp 6883 6
imp 6884 6
all 6885
imp 6886 6
imp 6887 6
all 6888
imp 6889 6
imp 6890 6
all 6891
imp 6892 6
imp 6893 6
all 6894
imp 6895 6
= 43 1448
imp 6897 6
all 6898
imp 6899 6
imp 368 6900
imp 2868 6901
all 6902
all 6903
imp 118 6900
imp 2868 6905
all 6906
all 6907
= 470 397
imp 6909 6
all 6910
imp 6911 6
= 476 270
imp 6912 6913
+ 397 2
= 6915 18
imp 6916 6
all 6917
imp 6918 6
imp 6919 485
imp 6920 6
imp 6914 6921
imp 6922 6
imp 6923 494
imp 6924 6
imp 6925 6
imp 1219 6926
imp 6927 6
imp 6928 6
imp 2941 6929
imp 6930 6
imp 6931 6
imp 2926 6932
imp 6933 6
imp 6934 6
all 6935
imp 6936 6
imp 6937 6
all 6938
imp 6939 6
imp 6940 6
all 6941
imp 6942 6
imp 6943 6
all 6944
imp 6945 6
imp 6946 536
imp 6947 6
imp 6948 6
imp 416 6949
imp 6950 6
imp 6951 6
all 6952
imp 6953 6
imp 6954 6
all 6955
imp 6956 6
imp 2908 6957
all 6958
imp 6959 6
imp 2904 6960
imp 6961 6
imp 6962 6
imp 380 6963
imp 6964 6
imp 6965 6
all 6966
imp 6967 6
imp 6968 6
all 6969
imp 6970 6
imp 1297 6926
imp 6972 6
imp 6973 6
imp 2941 6974
imp 6975 6
imp 6976 6
imp 2926 6977
imp 6978 6
imp 6979 6
all 6980
imp 6981 6
imp 6982 6
all 6983
imp 6984 6
imp 6985 6
all 6986
imp 6987 6
imp 6988 6
all 6989
imp 6990 6
imp 6991 536
imp 6992 6
imp 6993 6
imp 416 6994
imp 6995 6
imp 6996 6
all 6997
imp 6998 6
imp 6999 6
all 7000
imp 7001 6
imp 2908 7002
all 7003
imp 7004 6
imp 2904 7005
imp 7006 6
imp 7007 6
imp 380 7008
imp 7009 6
imp 7010 6
all 7011
imp 7012 6
imp 7013 6
all 7014
imp 7015 6
imp 7016 6
imp 6971 7017
imp 7018 6
imp 7019 6
all 7020
imp 7021 6
imp 1861 7022
all 7023
imp 7024 6
imp 2889 7025
imp 7026 6
imp 7027 6
imp 6908 7028
imp 7029 6
imp 7030 6
imp 6904 7031
imp 7032 6
imp 7033 6
all 7034
imp 7035 6
imp 7036 6
all 7037
imp 7038 6
imp 7039 6
all 7040
imp 7041 6
imp 7042 6
all 7043
imp 7044 6
* 19 119
s 7046
= 43 7047
imp 7048 6
all 7049
imp 7050 6
* 2 7047
+ 7052 41
= 63 7053
imp 7054 6
all 7055
imp 7056 6
imp 7057 6
imp 7051 7058
imp 7059 6
= 43 13
imp 7061 6
all 7062
imp 7063 6
imp 7064 5749
imp 7065 6
imp 7060 7066
imp 174 7067
all 7068
all 7069
= 3 63
imp 7071 6
all 7072
imp 7073 6
= 10 18
imp 7075 6
= 43 602
imp 7077 6
all 7078
imp 7079 6
+ 607 41
= 225 7081
imp 7082 6
all 7083
imp 7084 6
imp 7085 6
imp 7080 7086
imp 7087 6
* 11 230
s 7089
= 43 7090
imp 7091 6
all 7092
imp 7093 6
* 2 7090
+ 7095 41
= 225 7096
imp 7097 6
all 7098
imp 7099 6
imp 7100 6
imp 7094 7101
imp 7102 6
= 20 253
imp 7104 6
all 7105
imp 7106 6
= 43 2222
imp 7108 6
all 7109
imp 7110 6
imp 368 7111
imp 7107 7112
all 7113
all 7114
imp 118 7111
imp 7107 7116
all 7117
all 7118
= 12 327
imp 7120 6
all 7121
imp 7122 6
imp 7123 1138
imp 7124 6
imp 7125 6
all 7126
imp 7127 6
imp 7128 6
all 7129
imp 7130 6
imp 7131 6
all 7132
imp 7133 6
= 12 4138
imp 7135 6
all 7136
imp 7137 6
+ 4143 10
= 18 7139
imp 7140 6
all 7141
imp 7142 6
imp 7143 6
imp 7138 7144
imp 7145 6
= 43 349
imp 7147 6
all 7148
imp 7149 6
* 44 471
+ 7151 119
s 7152
* 7153 438
s 7154
= 3 7155
imp 7156 6
all 7157
imp 7158 6
* 2 7155
+ 7160 0
= 445 7161
imp 7162 6
all 7163
imp 7164 6
imp 7165 6
imp 7159 7166
imp 7167 6
* 7153 417
s 7169
= 12 7170
imp 7171 6
all 7172
imp 7173 6
* 2 7170
+ 7175 10
= 942 7176
imp 7177 6
all 7178
imp 7179 6
imp 7180 6
imp 7174 7181
imp 7182 6
= 470 852
imp 7184 6
all 7185
imp 7186 6
= 476 881
imp 7187 7188
+ 852 2
= 7190 18
imp 7191 6
all 7192
imp 7193 6
imp 7194 485
imp 7195 6
imp 7189 7196
imp 7197 6
imp 7198 494
imp 7199 6
imp 7200 6
imp 1219 7201
imp 7202 6
imp 7203 6
imp 7183 7204
imp 7205 6
imp 7206 6
imp 7168 7207
imp 7208 6
imp 7209 6
all 7210
imp 7211 6
imp 7212 6
all 7213
imp 7214 6
imp 7215 6
all 7216
imp 7217 6
imp 7218 6
all 7219
imp 7220 6
imp 7221 536
imp 7222 6
imp 7223 6
imp 416 7224
imp 7225 6
imp 7226 6
all 7227
imp 7228 6
imp 7229 6
all 7230
imp 7231 6
imp 7150 7232
all 7233
imp 7234 6
imp 7146 7235
imp 7236 6
imp 7237 6
imp 380 7238
imp 7239 6
imp 7240 6
all 7241
imp 7242 6
imp 7243 6
all 7244
imp 7245 6
imp 1297 7201
imp 7247 6
imp 7248 6
imp 7183 7249
imp 7250 6
imp 7251 6
imp 7168 7252
imp 7253 6
imp 7254 6
all 7255
imp 7256 6
imp 7257 6
all 7258
imp 7259 6
imp 7260 6
all 7261
imp 7262 6
imp 7263 6
all 7264
imp 7265 6
imp 7266 536
imp 7267 6
imp 7268 6
imp 416 7269
imp 7270 6
imp 7271 6
all 7272
imp 7273 6
imp 7274 6
all 7275
imp 7276 6
imp 7150 7277
all 7278
imp 7279 6
imp 7146 7280
imp 7281 6
imp 7282 6
imp 380 7283
imp 7284 6
imp 7285 6
all 7286
imp 7287 6
imp 7288 6
all 7289
imp 7290 6
imp 7291 6
imp 7246 7292
imp 7293 6
imp 7294 6
all 7295
imp 7296 6
imp 2587 7297
all 7298
imp 7299 6
imp 7134 7300
imp 7301 6
imp 7302 6
imp 7119 7303
imp 7304 6
imp 7305 6
imp 7115 7306
imp 7307 6
imp 7308 6
all 7309
imp 7310 6
imp 7311 6
all 7312
imp 7313 6
imp 7314 6
all 7315
imp 7316 6
imp 7317 6
all 7318
imp 7319 6
imp 7103 7320
imp 7088 7321
imp 7076 7322
imp 5502 7323
imp 7074 7324
imp 7070 7325
imp 1392 7326
* 19 63
s 7328
= 43 7329
imp 7330 6
all 7331
imp 7332 6
* 2 7329
+ 7334 41
= 13 7335
imp 7336 6
all 7337
imp 7338 6
imp 7339 6
imp 7333 7340
imp 7341 6
= 43 4
imp 7343 6
all 7344
imp 7345 6
= 12 886
imp 7347 6
all 7348
imp 7349 6
+ 4274 18
= 2 7351
imp 7352 6
imp 7350 7353
imp 7354 6
imp 320 7355
imp 304 7356
imp 289 7357
imp 4758 7358
all 7359
all 7360
all 7361
all 7362
imp 7363 6
imp 5775 7364
imp 7365 6
imp 7366 6
imp 250 7367
imp 7368 6
= 470 445
imp 7370 6
all 7371
imp 7372 6
= 476 438
imp 7373 7374
+ 445 2
= 7376 18
imp 7377 6
all 7378
imp 7379 6
imp 7380 485
imp 7381 6
imp 7375 7382
imp 7383 6
imp 7384 494
imp 7385 6
imp 7386 6
imp 469 7387
imp 7388 6
imp 7389 6
imp 5839 7390
imp 7391 6
imp 7392 6
imp 5824 7393
imp 7394 6
imp 7395 6
all 7396
imp 7397 6
imp 7398 6
all 7399
imp 7400 6
imp 7401 6
all 7402
imp 7403 6
imp 7404 6
all 7405
imp 7406 6
imp 7407 536
imp 7408 6
imp 7409 6
imp 416 7410
imp 7411 6
imp 7412 6
all 7413
imp 7414 6
imp 7415 6
all 7416
imp 7417 6
imp 5806 7418
all 7419
imp 7420 6
imp 5802 7421
imp 7422 6
imp 7423 6
imp 380 7424
imp 7425 6
imp 7426 6
all 7427
imp 7428 6
imp 7429 6
all 7430
imp 7431 6
imp 368 7432
imp 4842 7433
all 7434
all 7435
* 5886 852
s 7437
= 12 7438
imp 7439 6
all 7440
imp 7441 6
* 5694 41
+ 7443 18
= 2 7444
imp 7445 6
imp 7442 7446
imp 7447 6
imp 630 7448
imp 615 7449
imp 600 7450
imp 4935 7451
all 7452
all 7453
all 7454
all 7455
imp 7456 6
imp 4931 7457
imp 7458 6
imp 7459 6
imp 380 7460
imp 7461 6
imp 7462 6
imp 7436 7463
imp 7464 6
imp 7465 6
imp 7369 7466
imp 7467 6
imp 7468 6
all 7469
imp 7470 6
imp 7471 6
all 7472
imp 7473 6
imp 7474 6
all 7475
imp 7476 6
imp 7477 6
all 7478
imp 7479 6
imp 7480 6
all 7481
imp 7482 6
imp 7483 6
all 7484
imp 7485 6
imp 7486 6
all 7487
imp 7488 6
imp 7489 6
all 7490
imp 7491 6
imp 7492 6
imp 7346 7493
imp 7494 6
imp 7342 7495
imp 1416 7496
all 7497
all 7498
= 1730 13
imp 7500 6
all 7501
imp 7502 6
= 0 41
imp 7504 6
* 1729 225
s 7506
= 43 7507
imp 7508 6
all 7509
imp 7510 6
* 2 7507
+ 7512 41
= 119 7513
imp 7514 6
all 7515
imp 7516 6
imp 7517 6
imp 7511 7518
imp 7519 6
= 20 327
imp 7521 6
all 7522
imp 7523 6
= 43 2568
imp 7525 6
all 7526
imp 7527 6
imp 368 7528
imp 7524 7529
all 7530
all 7531
imp 118 7528
imp 7524 7533
all 7534
all 7535
= 12 321
imp 7537 6
all 7538
imp 7539 6
imp 7540 1138
imp 7541 6
imp 7542 6
all 7543
imp 7544 6
imp 7545 6
all 7546
imp 7547 6
imp 7548 6
all 7549
imp 7550 6
= 12 4393
imp 7552 6
all 7553
imp 7554 6
+ 4398 10
= 18 7556
imp 7557 6
all 7558
imp 7559 6
imp 7560 6
imp 7555 7561
imp 7562 6
= 43 270
imp 7564 6
all 7565
imp 7566 6
* 44 1188
+ 7568 119
s 7569
* 7570 445
s 7571
= 3 7572
imp 7573 6
all 7574
imp 7575 6
* 2 7572
+ 7577 0
= 421 7578
imp 7579 6
all 7580
imp 7581 6
imp 7582 6
imp 7576 7583
imp 7584 6
* 7570 942
s 7586
= 12 7587
imp 7588 6
all 7589
imp 7590 6
* 2 7587
+ 7592 10
= 438 7593
imp 7594 6
all 7595
imp 7596 6
imp 7597 6
imp 7591 7598
imp 7599 6
= 470 477
imp 7601 6
all 7602
imp 7603 6
= 476 852
imp 7604 7605
+ 477 2
= 7607 18
imp 7608 6
all 7609
imp 7610 6
imp 7611 485
imp 7612 6
imp 7606 7613
imp 7614 6
imp 7615 494
imp 7616 6
imp 7617 6
imp 1219 7618
imp 7619 6
imp 7620 6
imp 7600 7621
imp 7622 6
imp 7623 6
imp 7585 7624
imp 7625 6
imp 7626 6
all 7627
imp 7628 6
imp 7629 6
all 7630
imp 7631 6
imp 7632 6
all 7633
imp 7634 6
imp 7635 6
all 7636
imp 7637 6
imp 7638 536
imp 7639 6
imp 7640 6
imp 416 7641
imp 7642 6
imp 7643 6
all 7644
imp 7645 6
imp 7646 6
all 7647
imp 7648 6
imp 7567 7649
all 7650
imp 7651 6
imp 7563 7652
imp 7653 6
imp 7654 6
imp 380 7655
imp 7656 6
imp 7657 6
all 7658
imp 7659 6
imp 7660 6
all 7661
imp 7662 6
imp 1297 7618
imp 7664 6
imp 7665 6
imp 7600 7666
imp 7667 6
imp 7668 6
imp 7585 7669
imp 7670 6
imp 7671 6
all 7672
imp 7673 6
imp 7674 6
all 7675
imp 7676 6
imp 7677 6
all 7678
imp 7679 6
imp 7680 6
all 7681
imp 7682 6
imp 7683 536
imp 7684 6
imp 7685 6
imp 416 7686
imp 7687 6
imp 7688 6
all 7689
imp 7690 6
imp 7691 6
all 7692
imp 7693 6
imp 7567 7694
all 7695
imp 7696 6
imp 7563 7697
imp 7698 6
imp 7699 6
imp 380 7700
imp 7701 6
imp 7702 6
all 7703
imp 7704 6
imp 7705 6
all 7706
imp 7707 6
imp 7708 6
imp 7663 7709
imp 7710 6
imp 7711 6
all 7712
imp 7713 6
imp 2908 7714
all 7715
imp 7716 6
imp 7551 7717
imp 7718 6
imp 7719 6
imp 7536 7720
imp 7721 6
imp 7722 6
imp 7532 7723
imp 7724 6
imp 7725 6
all 7726
imp 7727 6
imp 7728 6
all 7729
imp 7730 6
imp 7731 6
all 7732
imp 7733 6
imp 7734 6
all 7735
imp 7736 6
imp 831 7737
imp 7520 7738
imp 7505 7739
imp 103 7740
imp 7503 7741
imp 7499 7742
imp 1392 7743
all 7744
* 19 13
s 7746
= 43 7747
imp 7748 6
all 7749
imp 7750 6
* 2 7747
+ 7752 41
= 4 7753
imp 7754 6
all 7755
imp 7756 6
imp 7757 6
imp 7751 7758
imp 7759 6
= 12 4643
imp 7761 6
all 7762
imp 7763 6
+ 887 18
= 2 7765
imp 7766 6
imp 7764 7767
imp 7768 6
imp 320 7769
imp 304 7770
imp 289 7771
imp 4935 7772
all 7773
all 7774
all 7775
all 7776
imp 7777 6
imp 5972 7778
imp 7779 6
imp 7780 6
imp 250 7781
imp 7782 6
= 470 421
imp 7784 6
all 7785
imp 7786 6
= 476 445
imp 7787 7788
+ 421 2
= 7790 18
imp 7791 6
all 7792
imp 7793 6
imp 7794 485
imp 7795 6
imp 7789 7796
imp 7797 6
imp 7798 494
imp 7799 6
imp 7800 6
imp 469 7801
imp 7802 6
imp 7803 6
imp 6040 7804
imp 7805 6
imp 7806 6
imp 6025 7807
imp 7808 6
imp 7809 6
all 7810
imp 7811 6
imp 7812 6
all 7813
imp 7814 6
imp 7815 6
all 7816
imp 7817 6
imp 7818 6
all 7819
imp 7820 6
imp 7821 536
imp 7822 6
imp 7823 6
imp 416 7824
imp 7825 6
imp 7826 6
all 7827
imp 7828 6
imp 7829 6
all 7830
imp 7831 6
imp 6007 7832
all 7833
imp 7834 6
imp 6003 7835
imp 7836 6
imp 7837 6
imp 380 7838
imp 7839 6
imp 7840 6
all 7841
imp 7842 6
imp 7843 6
all 7844
imp 7845 6
imp 368 7846
imp 5987 7847
all 7848
all 7849
* 1188 471
* 7851 477
s 7852
= 12 7853
imp 7854 6
all 7855
imp 7856 6
* 7438 41
+ 7858 18
= 2 7859
imp 7860 6
imp 7857 7861
imp 7862 6
imp 630 7863
imp 615 7864
imp 600 7865
imp 6102 7866
all 7867
all 7868
all 7869
all 7870
imp 7871 6
imp 6098 7872
imp 7873 6
imp 7874 6
imp 380 7875
imp 7876 6
imp 7877 6
imp 7850 7878
imp 7879 6
imp 7880 6
imp 7783 7881
imp 7882 6
imp 7883 6
all 7884
imp 7885 6
imp 7886 6
all 7887
imp 7888 6
imp 7889 6
all 7890
imp 7891 6
imp 7892 6
all 7893
imp 7894 6
imp 7895 6
all 7896
imp 7897 6
imp 7898 6
all 7899
imp 7900 6
imp 7901 6
all 7902
imp 7903 6
imp 7904 6
all 7905
imp 7906 6
imp 7907 6
imp 1447 7908
imp 7909 6
imp 7760 7910
imp 1811 7911
all 7912
all 7913
* 11 119
s 7915
= 43 7916
imp 7917 6
all 7918
imp 7919 6
* 2 7916
+ 7921 41
= 63 7922
imp 7923 6
all 7924
imp 7925 6
imp 7926 6
imp 7920 7927
imp 7928 6
= 20 321
imp 7930 6
all 7931
imp 7932 6
= 43 254
imp 7934 6
all 7935
imp 7936 6
imp 368 7937
imp 7933 7938
all 7939
all 7940
imp 118 7937
imp 7933 7942
all 7943
all 7944
= 12 349
imp 7946 6
all 7947
imp 7948 6
imp 7949 1138
imp 7950 6
imp 7951 6
all 7952
imp 7953 6
imp 7954 6
all 7955
imp 7956 6
imp 7957 6
all 7958
imp 7959 6
imp 1219 497
imp 7961 6
imp 7962 6
imp 454 7963
imp 7964 6
imp 7965 6
imp 437 7966
imp 7967 6
imp 7968 6
all 7969
imp 7970 6
imp 7971 6
all 7972
imp 7973 6
imp 7974 6
all 7975
imp 7976 6
imp 7977 6
all 7978
imp 7979 6
imp 7980 536
imp 7981 6
imp 7982 6
imp 416 7983
imp 7984 6
imp 7985 6
all 7986
imp 7987 6
imp 7988 6
all 7989
imp 7990 6
imp 401 7991
all 7992
imp 7993 6
imp 396 7994
imp 7995 6
imp 7996 6
imp 380 7997
imp 7998 6
imp 7999 6
all 8000
imp 8001 6
imp 8002 6
all 8003
imp 8004 6
imp 1297 497
imp 8006 6
imp 8007 6
imp 454 8008
imp 8009 6
imp 8010 6
imp 437 8011
imp 8012 6
imp 8013 6
all 8014
imp 8015 6
imp 8016 6
all 8017
imp 8018 6
imp 8019 6
all 8020
imp 8021 6
imp 8022 6
all 8023
imp 8024 6
imp 8025 536
imp 8026 6
imp 8027 6
imp 416 8028
imp 8029 6
imp 8030 6
all 8031
imp 8032 6
imp 8033 6
all 8034
imp 8035 6
imp 401 8036
all 8037
imp 8038 6
imp 396 8039
imp 8040 6
imp 8041 6
imp 380 8042
imp 8043 6
imp 8044 6
all 8045
imp 8046 6
imp 8047 6
all 8048
imp 8049 6
imp 8050 6
imp 8005 8051
imp 8052 6
imp 8053 6
all 8054
imp 8055 6
imp 1169 8056
all 8057
imp 8058 6
imp 7960 8059
imp 8060 6
imp 8061 6
imp 7945 8062
imp 8063 6
imp 8064 6
imp 7941 8065
imp 8066 6
imp 8067 6
all 8068
imp 8069 6
imp 8070 6
all 8071
imp 8072 6
imp 8073 6
all 8074
imp 8075 6
imp 8076 6
all 8077
imp 8078 6
imp 7060 8079
imp 7929 8080
imp 741 8081
imp 174 8082
imp 1662 8083
imp 7914 8084
imp 1392 8085
all 8086
all 8087
= 44 824
imp 8089 6
all 8090
imp 8091 6
imp 8092 6
imp 822 8093
imp 8094 6
* 886 230
s 8096
= 252 8097
imp 8098 6
all 8099
imp 8100 6
* 2 8097
+ 8102 4
= 225 8103
imp 8104 6
all 8105
imp 8106 6
imp 8107 6
imp 8101 8108
imp 8109 6
= 12 5787
imp 8111 6
all 8112
imp 8113 6
+ 4644 18
= 2 8115
imp 8116 6
imp 8114 8117
imp 8118 6
imp 320 8119
imp 304 8120
imp 289 8121
imp 6102 8122
all 8123
all 8124
all 8125
all 8126
imp 8127 6
imp 8110 8128
imp 8129 6
imp 8130 6
imp 250 8131
imp 8132 6
s 417
* 8134 41
s 8135
= 12 8136
imp 8137 6
all 8138
imp 8139 6
* 2 8136
+ 8141 10
= 18 8142
imp 8143 6
all 8144
imp 8145 6
imp 8146 6
imp 8140 8147
imp 8148 6
= 43 942
imp 8150 6
all 8151
imp 8152 6
* 44 909
+ 8154 119
s 8155
* 8156 5004
s 8157
= 3 8158
imp 8159 6
all 8160
imp 8161 6
* 2 8158
+ 8163 0
= 5132 8164
imp 8165 6
all 8166
imp 8167 6
imp 8168 6
imp 8162 8169
imp 8170 6
* 8156 4672
s 8172
= 12 8173
imp 8174 6
all 8175
imp 8176 6
* 2 8173
+ 8178 10
= 4849 8179
imp 8180 6
all 8181
imp 8182 6
imp 8183 6
imp 8177 8184
imp 8185 6
= 470 428
imp 8187 6
all 8188
imp 8189 6
= 476 421
imp 8190 8191
+ 428 2
= 8193 18
imp 8194 6
all 8195
imp 8196 6
imp 8197 485
imp 8198 6
imp 8192 8199
imp 8200 6
imp 8201 494
imp 8202 6
imp 8203 6
imp 469 8204
imp 8205 6
imp 8206 6
imp 8186 8207
imp 8208 6
imp 8209 6
imp 8171 8210
imp 8211 6
imp 8212 6
all 8213
imp 8214 6
imp 8215 6
all 8216
imp 8217 6
imp 8218 6
all 8219
imp 8220 6
imp 8221 6
all 8222
imp 8223 6
imp 8224 536
imp 8225 6
imp 8226 6
imp 416 8227
imp 8228 6
imp 8229 6
all 8230
imp 8231 6
imp 8232 6
all 8233
imp 8234 6
imp 8153 8235
all 8236
imp 8237 6
imp 8149 8238
imp 8239 6
imp 8240 6
imp 380 8241
imp 8242 6
imp 8243 6
all 8244
imp 8245 6
imp 8246 6
all 8247
imp 8248 6
imp 368 8249
imp 6180 8250
all 8251
all 8252
* 417 1188
* 8254 471
s 8255
= 12 8256
imp 8257 6
all 8258
imp 8259 6
* 7853 41
+ 8261 18
= 2 8262
imp 8263 6
imp 8260 8264
imp 8265 6
imp 630 8266
imp 615 8267
imp 600 8268
imp 6254 8269
all 8270
all 8271
all 8272
all 8273
imp 8274 6
imp 6250 8275
imp 8276 6
imp 8277 6
imp 380 8278
imp 8279 6
imp 8280 6
imp 8253 8281
imp 8282 6
imp 8283 6
imp 8133 8284
imp 8285 6
imp 8286 6
all 8287
imp 8288 6
imp 8289 6
all 8290
imp 8291 6
imp 8292 6
all 8293
imp 8294 6
imp 8295 6
all 8296
imp 8297 6
imp 8298 6
all 8299
imp 8300 6
imp 8301 6
all 8302
imp 8303 6
imp 8304 6
all 8305
imp 8306 6
imp 8307 6
all 8308
imp 8309 6
imp 8310 6
imp 1842 8311
imp 8312 6
imp 8095 8313
imp 2189 8314
all 8315
all 8316
= 13 746
imp 8318 6
all 8319
imp 8320 6
imp 8321 6
imp 745 8322
imp 8323 6
= 13 761
imp 8325 6
all 8326
imp 8327 6
imp 8328 6
imp 759 8329
imp 8330 6
= 43 328
imp 8332 6
all 8333
imp 8334 6
imp 368 8335
imp 353 8336
all 8337
all 8338
imp 118 8335
imp 353 8340
all 8341
all 8342
= 12 270
imp 8344 6
all 8345
imp 8346 6
imp 8347 1138
imp 8348 6
imp 8349 6
all 8350
imp 8351 6
imp 8352 6
all 8353
imp 8354 6
imp 8355 6
all 8356
imp 8357 6
imp 1219 4088
imp 8359 6
imp 8360 6
imp 4070 8361
imp 8362 6
imp 8363 6
imp 4055 8364
imp 8365 6
imp 8366 6
all 8367
imp 8368 6
imp 8369 6
all 8370
imp 8371 6
imp 8372 6
all 8373
imp 8374 6
imp 8375 6
all 8376
imp 8377 6
imp 8378 536
imp 8379 6
imp 8380 6
imp 416 8381
imp 8382 6
imp 8383 6
all 8384
imp 8385 6
imp 8386 6
all 8387
imp 8388 6
imp 4037 8389
all 8390
imp 8391 6
imp 4033 8392
imp 8393 6
imp 8394 6
imp 380 8395
imp 8396 6
imp 8397 6
all 8398
imp 8399 6
imp 8400 6
all 8401
imp 8402 6
imp 1297 4088
imp 8404 6
imp 8405 6
imp 4070 8406
imp 8407 6
imp 8408 6
imp 4055 8409
imp 8410 6
imp 8411 6
all 8412
imp 8413 6
imp 8414 6
all 8415
imp 8416 6
imp 8417 6
all 8418
imp 8419 6
imp 8420 6
all 8421
imp 8422 6
imp 8423 536
imp 8424 6
imp 8425 6
imp 416 8426
imp 8427 6
imp 8428 6
all 8429
imp 8430 6
imp 8431 6
all 8432
imp 8433 6
imp 4037 8434
all 8435
imp 8436 6
imp 4033 8437
imp 8438 6
imp 8439 6
imp 380 8440
imp 8441 6
imp 8442 6
all 8443
imp 8444 6
imp 8445 6
all 8446
imp 8447 6
imp 8448 6
imp 8403 8449
imp 8450 6
imp 8451 6
all 8452
imp 8453 6
imp 7150 8454
all 8455
imp 8456 6
imp 8358 8457
imp 8458 6
imp 8459 6
imp 8343 8460
imp 8461 6
imp 8462 6
imp 8339 8463
imp 8464 6
imp 8465 6
all 8466
imp 8467 6
imp 8468 6
all 8469
imp 8470 6
imp 8471 6
all 8472
imp 8473 6
imp 8474 6
all 8475
imp 8476 6
imp 8331 8477
imp 8324 8478
imp 741 8479
imp 1416 8480
imp 2046 8481
imp 8317 8482
imp 1392 8483
all 8484
all 8485
all 8486
* 4643 230
s 8488
= 252 8489
imp 8490 6
all 8491
imp 8492 6
* 2 8489
+ 8494 4
= 225 8495
imp 8496 6
all 8497
imp 8498 6
imp 8499 6
imp 8493 8500
imp 8501 6
= 12 5988
imp 8503 6
all 8504
imp 8505 6
+ 5788 18
= 2 8507
imp 8508 6
imp 8506 8509
imp 8510 6
imp 320 8511
imp 304 8512
imp 289 8513
imp 6254 8514
all 8515
all 8516
all 8517
all 8518
imp 8519 6
imp 8502 8520
imp 8521 6
imp 8522 6
imp 250 8523
imp 8524 6
= 20 417
imp 8526 6
all 8527
imp 8528 6
s 942
* 8530 41
s 8531
= 12 8532
imp 8533 6
all 8534
imp 8535 6
* 2 8532
+ 8537 10
= 18 8538
imp 8539 6
all 8540
imp 8541 6
imp 8542 6
imp 8536 8543
imp 8544 6
= 43 438
imp 8546 6
all 8547
imp 8548 6
* 44 916
+ 8550 119
s 8551
* 8552 5132
s 8553
= 3 8554
imp 8555 6
all 8556
imp 8557 6
* 2 8554
+ 8559 0
= 5253 8560
imp 8561 6
all 8562
imp 8563 6
imp 8564 6
imp 8558 8565
imp 8566 6
* 8552 4849
s 8568
= 12 8569
imp 8570 6
all 8571
imp 8572 6
* 2 8569
+ 8574 10
= 5004 8575
imp 8576 6
all 8577
imp 8578 6
imp 8579 6
imp 8573 8580
imp 8581 6
= 470 932
imp 8583 6
all 8584
imp 8585 6
= 476 428
imp 8586 8587
+ 932 2
= 8589 18
imp 8590 6
all 8591
imp 8592 6
imp 8593 485
imp 8594 6
imp 8588 8595
imp 8596 6
imp 8597 494
imp 8598 6
imp 8599 6
imp 469 8600
imp 8601 6
imp 8602 6
imp 8582 8603
imp 8604 6
imp 8605 6
imp 8567 8606
imp 8607 6
imp 8608 6
all 8609
imp 8610 6
imp 8611 6
all 8612
imp 8613 6
imp 8614 6
all 8615
imp 8616 6
imp 8617 6
all 8618
imp 8619 6
imp 8620 536
imp 8621 6
imp 8622 6
imp 416 8623
imp 8624 6
imp 8625 6
all 8626
imp 8627 6
imp 8628 6
all 8629
imp 8630 6
imp 8549 8631
all 8632
imp 8633 6
imp 8545 8634
imp 8635 6
imp 8636 6
imp 380 8637
imp 8638 6
imp 8639 6
all 8640
imp 8641 6
imp 8642 6
all 8643
imp 8644 6
imp 368 8645
imp 8529 8646
all 8647
all 8648
= 567 5789
imp 8650 6
all 8651
imp 8652 6
+ 5794 13
= 18 8654
imp 8655 6
all 8656
imp 8657 6
imp 8658 6
imp 8653 8659
imp 8660 6
= 3 438
imp 8662 6
all 8663
imp 8664 6
* 942 417
* 8666 1188
s 8667
= 12 8668
imp 8669 6
all 8670
imp 8671 6
* 8256 41
+ 8673 18
= 2 8674
imp 8675 6
imp 8672 8676
imp 8677 6
imp 630 8678
imp 615 8679
imp 600 8680
imp 8665 8681
all 8682
all 8683
all 8684
all 8685
imp 8686 6
imp 8661 8687
imp 8688 6
imp 8689 6
imp 380 8690
imp 8691 6
imp 8692 6
imp 8649 8693
imp 8694 6
imp 8695 6
imp 8525 8696
imp 8697 6
imp 8698 6
all 8699
imp 8700 6
imp 8701 6
all 8702
imp 8703 6
imp 8704 6
all 8705
imp 8706 6
imp 8707 6
all 8708
imp 8709 6
imp 8710 6
all 8711
imp 8712 6
imp 8713 6
all 8714
imp 8715 6
imp 8716 6
all 8717
imp 8718 6
imp 8719 6
all 8720
imp 8721 6
imp 8722 6
imp 2221 8723
imp 8724 6
imp 831 8725
imp 2546 8726
all 8727
all 8728
= 43 322
imp 8730 6
all 8731
imp 8732 6
imp 368 8733
imp 4018 8734
all 8735
all 8736
imp 118 8733
imp 4018 8738
all 8739
all 8740
= 12 397
imp 8742 6
all 8743
imp 8744 6
imp 8745 1138
imp 8746 6
imp 8747 6
all 8748
imp 8749 6
imp 8750 6
all 8751
imp 8752 6
imp 8753 6
all 8754
imp 8755 6
imp 1219 4343
imp 8757 6
imp 8758 6
imp 4325 8759
imp 8760 6
imp 8761 6
imp 4310 8762
imp 8763 6
imp 8764 6
all 8765
imp 8766 6
imp 8767 6
all 8768
imp 8769 6
imp 8770 6
all 8771
imp 8772 6
imp 8773 6
all 8774
imp 8775 6
imp 8776 536
imp 8777 6
imp 8778 6
imp 416 8779
imp 8780 6
imp 8781 6
all 8782
imp 8783 6
imp 8784 6
all 8785
imp 8786 6
imp 4292 8787
all 8788
imp 8789 6
imp 4288 8790
imp 8791 6
imp 8792 6
imp 380 8793
imp 8794 6
imp 8795 6
all 8796
imp 8797 6
imp 8798 6
all 8799
imp 8800 6
imp 1297 4343
imp 8802 6
imp 8803 6
imp 4325 8804
imp 8805 6
imp 8806 6
imp 4310 8807
imp 8808 6
imp 8809 6
all 8810
imp 8811 6
imp 8812 6
all 8813
imp 8814 6
imp 8815 6
all 8816
imp 8817 6
imp 8818 6
all 8819
imp 8820 6
imp 8821 536
imp 8822 6
imp 8823 6
imp 416 8824
imp 8825 6
imp 8826 6
all 8827
imp 8828 6
imp 8829 6
all 8830
imp 8831 6
imp 4292 8832
all 8833
imp 8834 6
imp 4288 8835
imp 8836 6
imp 8837 6
imp 380 8838
imp 8839 6
imp 8840 6
all 8841
imp 8842 6
imp 8843 6
all 8844
imp 8845 6
imp 8846 6
imp 8801 8847
imp 8848 6
imp 8849 6
all 8850
imp 8851 6
imp 7567 8852
all 8853
imp 8854 6
imp 8756 8855
imp 8856 6
imp 8857 6
imp 8741 8858
imp 8859 6
imp 8860 6
imp 8737 8861
imp 8862 6
imp 8863 6
all 8864
imp 8865 6
imp 8866 6
all 8867
imp 8868 6
imp 8869 6
all 8870
imp 8871 6
imp 8872 6
all 8873
imp 8874 6
imp 768 8875
imp 753 8876
imp 741 8877
imp 1811 8878
imp 1432 8879
imp 8729 8880
imp 1392 8881
all 8882
all 8883
all 8884
all 8885
* 5787 230
s 8887
= 252 8888
imp 8889 6
all 8890
imp 8891 6
* 2 8888
+ 8893 4
= 225 8894
imp 8895 6
all 8896
imp 8897 6
imp 8898 6
imp 8892 8899
imp 8900 6
= 12 8134
imp 8902 6
all 8903
imp 8904 6
+ 5989 18
= 2 8906
imp 8907 6
imp 8905 8908
imp 8909 6
imp 320 8910
imp 304 8911
imp 289 8912
imp 8665 8913
all 8914
all 8915
all 8916
all 8917
imp 8918 6
imp 8901 8919
imp 8920 6
imp 8921 6
imp 250 8922
imp 8923 6
= 20 942
imp 8925 6
all 8926
imp 8927 6
s 438
* 8929 41
s 8930
= 12 8931
imp 8932 6
all 8933
imp 8934 6
* 2 8931
+ 8936 10
= 18 8937
imp 8938 6
all 8939
imp 8940 6
imp 8941 6
imp 8935 8942
imp 8943 6
= 43 445
imp 8945 6
all 8946
imp 8947 6
* 44 4672
+ 8949 119
s 8950
* 8951 5253
s 8952
= 3 8953
imp 8954 6
all 8955
imp 8956 6
* 2 8953
+ 8958 0
= 5359 8959
imp 8960 6
all 8961
imp 8962 6
imp 8963 6
imp 8957 8964
imp 8965 6
* 8951 5004
s 8967
= 12 8968
imp 8969 6
all 8970
imp 8971 6
* 2 8968
+ 8973 10
= 5132 8974
imp 8975 6
all 8976
imp 8977 6
imp 8978 6
imp 8972 8979
imp 8980 6
= 470 909
imp 8982 6
all 8983
imp 8984 6
= 476 932
imp 8985 8986
+ 909 2
= 8988 18
imp 8989 6
all 8990
imp 8991 6
imp 8992 485
imp 8993 6
imp 8987 8994
imp 8995 6
imp 8996 494
imp 8997 6
imp 8998 6
imp 469 8999
imp 9000 6
imp 9001 6
imp 8981 9002
imp 9003 6
imp 9004 6
imp 8966 9005
imp 9006 6
imp 9007 6
all 9008
imp 9009 6
imp 9010 6
all 9011
imp 9012 6
imp 9013 6
all 9014
imp 9015 6
imp 9016 6
all 9017
imp 9018 6
imp 9019 536
imp 9020 6
imp 9021 6
imp 416 9022
imp 9023 6
imp 9024 6
all 9025
imp 9026 6
imp 9027 6
all 9028
imp 9029 6
imp 8948 9030
all 9031
imp 9032 6
imp 8944 9033
imp 9034 6
imp 9035 6
imp 380 9036
imp 9037 6
imp 9038 6
all 9039
imp 9040 6
imp 9041 6
all 9042
imp 9043 6
imp 368 9044
imp 8928 9045
all 9046
all 9047
= 567 5990
imp 9049 6
all 9050
imp 9051 6
+ 5995 13
= 18 9053
imp 9054 6
all 9055
imp 9056 6
imp 9057 6
imp 9052 9058
imp 9059 6
= 3 445
imp 9061 6
all 9062
imp 9063 6
* 438 942
* 9065 417
s 9066
= 12 9067
imp 9068 6
all 9069
imp 9070 6
* 8668 41
+ 9072 18
= 2 9073
imp 9074 6
imp 9071 9075
imp 9076 6
imp 630 9077
imp 615 9078
imp 600 9079
imp 9064 9080
all 9081
all 9082
all 9083
all 9084
imp 9085 6
imp 9060 9086
imp 9087 6
imp 9088 6
imp 380 9089
imp 9090 6
imp 9091 6
imp 9048 9092
imp 9093 6
imp 9094 6
imp 8924 9095
imp 9096 6
imp 9097 6
all 9098
imp 9099 6
imp 9100 6
all 9101
imp 9102 6
imp 9103 6
all 9104
imp 9105 6
imp 9106 6
all 9107
imp 9108 6
imp 9109 6
all 9110
imp 9111 6
imp 9112 6
all 9113
imp 9114 6
imp 9115 6
all 9116
imp 9117 6
imp 9118 6
all 9119
imp 9120 6
imp 9121 6
imp 835 9122
imp 9123 6
imp 831 9124
imp 2868 9125
all 9126
all 9127
= 43 836
imp 9129 6
all 9130
imp 9131 6
imp 368 9132
imp 4272 9133
all 9134
all 9135
imp 118 9132
imp 4272 9137
all 9138
all 9139
= 12 881
imp 9141 6
all 9142
imp 9143 6
imp 9144 1138
imp 9145 6
imp 9146 6
all 9147
imp 9148 6
imp 9149 6
all 9150
imp 9151 6
imp 9152 6
all 9153
imp 9154 6
imp 1219 960
imp 9156 6
imp 9157 6
imp 941 9158
imp 9159 6
imp 9160 6
imp 925 9161
imp 9162 6
imp 9163 6
all 9164
imp 9165 6
imp 9166 6
all 9167
imp 9168 6
imp 9169 6
all 9170
imp 9171 6
imp 9172 6
all 9173
imp 9174 6
imp 9175 536
imp 9176 6
imp 9177 6
imp 416 9178
imp 9179 6
imp 9180 6
all 9181
imp 9182 6
imp 9183 6
all 9184
imp 9185 6
imp 905 9186
all 9187
imp 9188 6
imp 901 9189
imp 9190 6
imp 9191 6
imp 380 9192
imp 9193 6
imp 9194 6
all 9195
imp 9196 6
imp 9197 6
all 9198
imp 9199 6
imp 1297 960
imp 9201 6
imp 9202 6
imp 941 9203
imp 9204 6
imp 9205 6
imp 925 9206
imp 9207 6
imp 9208 6
all 9209
imp 9210 6
imp 9211 6
all 9212
imp 9213 6
imp 9214 6
all 9215
imp 9216 6
imp 9217 6
all 9218
imp 9219 6
imp 9220 536
imp 9221 6
imp 9222 6
imp 416 9223
imp 9224 6
imp 9225 6
all 9226
imp 9227 6
imp 9228 6
all 9229
imp 9230 6
imp 905 9231
all 9232
imp 9233 6
imp 901 9234
imp 9235 6
imp 9236 6
imp 380 9237
imp 9238 6
imp 9239 6
all 9240
imp 9241 6
imp 9242 6
all 9243
imp 9244 6
imp 9245 6
imp 9200 9246
imp 9247 6
imp 9248 6
all 9249
imp 9250 6
imp 401 9251
all 9252
imp 9253 6
imp 9155 9254
imp 9255 6
imp 9256 6
imp 9140 9257
imp 9258 6
imp 9259 6
imp 9136 9260
imp 9261 6
imp 9262 6
all 9263
imp 9264 6
imp 9265 6
all 9266
imp 9267 6
imp 9268 6
all 9269
imp 9270 6
imp 9271 6
all 9272
imp 9273 6
imp 768 9274
imp 753 9275
imp 741 9276
imp 2189 9277
imp 1827 9278
imp 9128 9279
imp 1392 9280
all 9281
all 9282
all 9283
all 9284
all 9285
* 5988 230
s 9287
= 252 9288
imp 9289 6
all 9290
imp 9291 6
* 2 9288
+ 9293 4
= 225 9294
imp 9295 6
all 9296
imp 9297 6
imp 9298 6
imp 9292 9299
imp 9300 6
= 12 8530
imp 9302 6
all 9303
imp 9304 6
+ 8135 18
= 2 9306
imp 9307 6
imp 9305 9308
imp 9309 6
imp 320 9310
imp 304 9311
imp 289 9312
imp 9064 9313
all 9314
all 9315
all 9316
all 9317
imp 9318 6
imp 9301 9319
imp 9320 6
imp 9321 6
imp 250 9322
imp 9323 6
= 20 438
imp 9325 6
all 9326
imp 9327 6
s 445
* 9329 41
s 9330
= 12 9331
imp 9332 6
all 9333
imp 9334 6
* 2 9331
+ 9336 10
= 18 9337
imp 9338 6
all 9339
imp 9340 6
imp 9341 6
imp 9335 9342
imp 9343 6
= 43 421
imp 9345 6
all 9346
imp 9347 6
* 44 4849
+ 9349 119
s 9350
* 9351 5359
s 9352
= 3 9353
imp 9354 6
all 9355
imp 9356 6
* 2 9353
+ 9358 0
= 6534 9359
imp 9360 6
all 9361
imp 9362 6
imp 9363 6
imp 9357 9364
imp 9365 6
* 9351 5132
s 9367
= 12 9368
imp 9369 6
all 9370
imp 9371 6
* 2 9368
+ 9373 10
= 5253 9374
imp 9375 6
all 9376
imp 9377 6
imp 9378 6
imp 9372 9379
imp 9380 6
= 470 916
imp 9382 6
all 9383
imp 9384 6
= 476 909
imp 9385 9386
+ 916 2
= 9388 18
imp 9389 6
all 9390
imp 9391 6
imp 9392 485
imp 9393 6
imp 9387 9394
imp 9395 6
imp 9396 494
imp 9397 6
imp 9398 6
imp 469 9399
imp 9400 6
imp 9401 6
imp 9381 9402
imp 9403 6
imp 9404 6
imp 9366 9405
imp 9406 6
imp 9407 6
all 9408
imp 9409 6
imp 9410 6
all 9411
imp 9412 6
imp 9413 6
all 9414
imp 9415 6
imp 9416 6
all 9417
imp 9418 6
imp 9419 536
imp 9420 6
imp 9421 6
imp 416 9422
imp 9423 6
imp 9424 6
all 9425
imp 9426 6
imp 9427 6
all 9428
imp 9429 6
imp 9348 9430
all 9431
imp 9432 6
imp 9344 9433
imp 9434 6
imp 9435 6
imp 380 9436
imp 9437 6
imp 9438 6
all 9439
imp 9440 6
imp 9441 6
all 9442
imp 9443 6
imp 368 9444
imp 9328 9445
all 9446
all 9447
= 567 8136
imp 9449 6
all 9450
imp 9451 6
+ 8141 13
= 18 9453
imp 9454 6
all 9455
imp 9456 6
imp 9457 6
imp 9452 9458
imp 9459 6
= 3 421
imp 9461 6
all 9462
imp 9463 6
* 445 438
* 9465 942
s 9466
= 12 9467
imp 9468 6
all 9469
imp 9470 6
* 9067 41
+ 9472 18
= 2 9473
imp 9474 6
imp 9471 9475
imp 9476 6
imp 630 9477
imp 615 9478
imp 600 9479
imp 9464 9480
all 9481
all 9482
all 9483
all 9484
imp 9485 6
imp 9460 9486
imp 9487 6
imp 9488 6
imp 380 9489
imp 9490 6
imp 9491 6
imp 9448 9492
imp 9493 6
imp 9494 6
imp 9324 9495
imp 9496 6
imp 9497 6
all 9498
imp 9499 6
imp 9500 6
all 9501
imp 9502 6
imp 9503 6
all 9504
imp 9505 6
imp 9506 6
all 9507
imp 9508 6
imp 9509 6
all 9510
imp 9511 6
imp 9512 6
all 9513
imp 9514 6
imp 9515 6
all 9516
imp 9517 6
imp 9518 6
all 9519
imp 9520 6
imp 9521 6
imp 835 9522
imp 9523 6
imp 831 9524
imp 103 9525
all 9526
all 9527
= 43 381
imp 9529 6
all 9530
imp 9531 6
imp 368 9532
imp 885 9533
all 9534
all 9535
imp 118 9532
imp 885 9537
all 9538
all 9539
= 12 852
imp 9541 6
all 9542
imp 9543 6
imp 9544 1138
imp 9545 6
imp 9546 6
all 9547
imp 9548 6
imp 9549 6
all 9550
imp 9551 6
imp 9552 6
all 9553
imp 9554 6
imp 1219 5642
imp 9556 6
imp 9557 6
imp 4696 9558
imp 9559 6
imp 9560 6
imp 4681 9561
imp 9562 6
imp 9563 6
all 9564
imp 9565 6
imp 9566 6
all 9567
imp 9568 6
imp 9569 6
all 9570
imp 9571 6
imp 9572 6
all 9573
imp 9574 6
imp 9575 536
imp 9576 6
imp 9577 6
imp 416 9578
imp 9579 6
imp 9580 6
all 9581
imp 9582 6
imp 9583 6
all 9584
imp 9585 6
imp 4662 9586
all 9587
imp 9588 6
imp 4658 9589
imp 9590 6
imp 9591 6
imp 380 9592
imp 9593 6
imp 9594 6
all 9595
imp 9596 6
imp 9597 6
all 9598
imp 9599 6
imp 1297 5642
imp 9601 6
imp 9602 6
imp 4696 9603
imp 9604 6
imp 9605 6
imp 4681 9606
imp 9607 6
imp 9608 6
all 9609
imp 9610 6
imp 9611 6
all 9612
imp 9613 6
imp 9614 6
all 9615
imp 9616 6
imp 9617 6
all 9618
imp 9619 6
imp 9620 536
imp 9621 6
imp 9622 6
imp 416 9623
imp 9624 6
imp 9625 6
all 9626
imp 9627 6
imp 9628 6
all 9629
imp 9630 6
imp 4662 9631
all 9632
imp 9633 6
imp 4658 9634
imp 9635 6
imp 9636 6
imp 380 9637
imp 9638 6
imp 9639 6
all 9640
imp 9641 6
imp 9642 6
all 9643
imp 9644 6
imp 9645 6
imp 9600 9646
imp 9647 6
imp 9648 6
all 9649
imp 9650 6
imp 4037 9651
all 9652
imp 9653 6
imp 9555 9654
imp 9655 6
imp 9656 6
imp 9540 9657
imp 9658 6
imp 9659 6
imp 9536 9660
imp 9661 6
imp 9662 6
all 9663
imp 9664 6
imp 9665 6
all 9666
imp 9667 6
imp 9668 6
all 9669
imp 9670 6
imp 9671 6
all 9672
imp 9673 6
imp 768 9674
imp 753 9675
imp 741 9676
imp 739 9677
imp 735 9678
imp 9528 9679
imp 1392 9680
all 9681
all 9682
all 9683
all 9684
all 9685
all 9686
* 8134 230
s 9688
= 252 9689
imp 9690 6
all 9691
imp 9692 6
* 2 9689
+ 9694 4
= 225 9695
imp 9696 6
all 9697
imp 9698 6
imp 9699 6
imp 9693 9700
imp 9701 6
imp 9464 869
all 9703
all 9704
all 9705
all 9706
imp 9707 6
imp 9702 9708
imp 9709 6
imp 9710 6
imp 250 9711
imp 9712 6
= 20 445
imp 9714 6
all 9715
imp 9716 6
s 421
* 9718 41
s 9719
= 12 9720
imp 9721 6
all 9722
imp 9723 6
* 2 9720
+ 9725 10
= 18 9726
imp 9727 6
all 9728
imp 9729 6
imp 9730 6
imp 9724 9731
imp 9732 6
= 43 428
imp 9734 6
all 9735
imp 9736 6
* 44 5004
+ 9738 119
s 9739
* 9740 6534
s 9741
= 3 9742
imp 9743 6
all 9744
imp 9745 6
* 2 9742
+ 9747 0
= 6634 9748
imp 9749 6
all 9750
imp 9751 6
imp 9752 6
imp 9746 9753
imp 9754 6
* 9740 5253
s 9756
= 12 9757
imp 9758 6
all 9759
imp 9760 6
* 2 9757
+ 9762 10
= 5359 9763
imp 9764 6
all 9765
imp 9766 6
imp 9767 6
imp 9761 9768
imp 9769 6
imp 9770 963
imp 9771 6
imp 9772 6
imp 9755 9773
imp 9774 6
imp 9775 6
all 9776
imp 9777 6
imp 9778 6
all 9779
imp 9780 6
imp 9781 6
all 9782
imp 9783 6
imp 9784 6
all 9785
imp 9786 6
imp 9787 536
imp 9788 6
imp 9789 6
imp 416 9790
imp 9791 6
imp 9792 6
all 9793
imp 9794 6
imp 9795 6
all 9796
imp 9797 6
imp 9737 9798
all 9799
imp 9800 6
imp 9733 9801
imp 9802 6
imp 9803 6
imp 380 9804
imp 9805 6
imp 9806 6
all 9807
imp 9808 6
imp 9809 6
all 9810
imp 9811 6
imp 368 9812
imp 9717 9813
all 9814
all 9815
= 567 8532
imp 9817 6
all 9818
imp 9819 6
+ 8537 13
= 18 9821
imp 9822 6
all 9823
imp 9824 6
imp 9825 6
imp 9820 9826
imp 9827 6
= 3 428
imp 9829 6
all 9830
imp 9831 6
* 421 445
* 9833 397
s 9834
= 12 9835
imp 9836 6
all 9837
imp 9838 6
* 9465 270
s 9840
* 9841 41
+ 9842 18
= 2 9843
imp 9844 6
imp 9839 9845
imp 9846 6
imp 630 9847
imp 615 9848
imp 600 9849
imp 9832 9850
all 9851
all 9852
all 9853
all 9854
imp 9855 6
imp 9828 9856
imp 9857 6
imp 9858 6
imp 380 9859
imp 9860 6
imp 9861 6
imp 9816 9862
imp 9863 6
imp 9864 6
imp 9713 9865
imp 9866 6
imp 9867 6
all 9868
imp 9869 6
imp 9870 6
all 9871
imp 9872 6
imp 9873 6
all 9874
imp 9875 6
imp 9876 6
all 9877
imp 9878 6
imp 9879 6
all 9880
imp 9881 6
imp 9882 6
all 9883
imp 9884 6
imp 9885 6
all 9886
imp 9887 6
imp 9888 6
all 9889
imp 9890 6
imp 9891 6
imp 835 9892
imp 9893 6
imp 831 9894
imp 103 9895
all 9896
all 9897
imp 4642 1103
all 9899
all 9900
imp 4642 1107
all 9902
all 9903
= 12 477
imp 9905 6
all 9906
imp 9907 6
imp 9908 1138
imp 9909 6
imp 9910 6
all 9911
imp 9912 6
imp 9913 6
all 9914
imp 9915 6
imp 9916 6
all 9917
imp 9918 6
imp 5839 1240
imp 9920 6
imp 9921 6
imp 5824 9922
imp 9923 6
imp 9924 6
all 9925
imp 9926 6
imp 9927 6
all 9928
imp 9929 6
imp 9930 6
all 9931
imp 9932 6
imp 9933 6
all 9934
imp 9935 6
imp 9936 536
imp 9937 6
imp 9938 6
imp 416 9939
imp 9940 6
imp 9941 6
all 9942
imp 9943 6
imp 9944 6
all 9945
imp 9946 6
imp 5806 9947
all 9948
imp 9949 6
imp 5802 9950
imp 9951 6
imp 9952 6
imp 380 9953
imp 9954 6
imp 9955 6
all 9956
imp 9957 6
imp 9958 6
all 9959
imp 9960 6
imp 5839 1300
imp 9962 6
imp 9963 6
imp 5824 9964
imp 9965 6
imp 9966 6
all 9967
imp 9968 6
imp 9969 6
all 9970
imp 9971 6
imp 9972 6
all 9973
imp 9974 6
imp 9975 6
all 9976
imp 9977 6
imp 9978 536
imp 9979 6
imp 9980 6
imp 416 9981
imp 9982 6
imp 9983 6
all 9984
imp 9985 6
imp 9986 6
all 9987
imp 9988 6
imp 5806 9989
all 9990
imp 9991 6
imp 5802 9992
imp 9993 6
imp 9994 6
imp 380 9995
imp 9996 6
imp 9997 6
all 9998
imp 9999 6
imp 10000 6
all 10001
imp 10002 6
imp 10003 6
imp 9961 10004
imp 10005 6
imp 10006 6
all 10007
imp 10008 6
imp 4292 10009
all 10010
imp 10011 6
imp 9919 10012
imp 10013 6
imp 10014 6
imp 9904 10015
imp 10016 6
imp 10017 6
imp 9901 10018
imp 10019 6
imp 10020 6
all 10021
imp 10022 6
imp 10023 6
all 10024
imp 10025 6
imp 10026 6
all 10027
imp 10028 6
imp 10029 6
all 10030
imp 10031 6
imp 768 10032
imp 753 10033
imp 741 10034
imp 739 10035
imp 735 10036
imp 9898 10037
imp 1392 10038
all 10039
all 10040
all 10041
all 10042
all 10043
all 10044
all 10045
* 8530 230
s 10047
= 252 10048
imp 10049 6
all 10050
imp 10051 6
* 2 10048
+ 10053 4
= 225 10054
imp 10055 6
all 10056
imp 10057 6
imp 10058 6
imp 10052 10059
imp 10060 6
imp 9832 869
all 10062
all 10063
all 10064
all 10065
imp 10066 6
imp 10061 10067
imp 10068 6
imp 10069 6
imp 250 10070
imp 10071 6
= 20 421
imp 10073 6
all 10074
imp 10075 6
s 428
* 10077 41
s 10078
= 12 10079
imp 10080 6
all 10081
imp 10082 6
* 2 10079
+ 10084 10
= 18 10085
imp 10086 6
all 10087
imp 10088 6
imp 10089 6
imp 10083 10090
imp 10091 6
= 43 932
imp 10093 6
all 10094
imp 10095 6
* 44 5132
+ 10097 119
s 10098
* 10099 6634
s 10100
= 3 10101
imp 10102 6
all 10103
imp 10104 6
v n45
* 2 10101
+ 10107 0
= 10106 10108
imp 10109 6
all 10110
imp 10111 6
imp 10112 6
imp 10105 10113
imp 10114 6
* 10099 5359
s 10116
= 12 10117
imp 10118 6
all 10119
imp 10120 6
* 2 10117
+ 10122 10
= 6534 10123
imp 10124 6
all 10125
imp 10126 6
imp 10127 6
imp 10121 10128
imp 10129 6
imp 10130 963
imp 10131 6
imp 10132 6
imp 10115 10133
imp 10134 6
imp 10135 6
all 10136
imp 10137 6
imp 10138 6
all 10139
imp 10140 6
imp 10141 6
all 10142
imp 10143 6
imp 10144 6
all 10145
imp 10146 6
imp 10147 536
imp 10148 6
imp 10149 6
imp 416 10150
imp 10151 6
imp 10152 6
all 10153
imp 10154 6
imp 10155 6
all 10156
imp 10157 6
imp 10096 10158
all 10159
imp 10160 6
imp 10092 10161
imp 10162 6
imp 10163 6
imp 380 10164
imp 10165 6
imp 10166 6
all 10167
imp 10168 6
imp 10169 6
all 10170
imp 10171 6
imp 368 10172
imp 10076 10173
all 10174
all 10175
= 567 8931
imp 10177 6
all 10178
imp 10179 6
+ 8936 13
= 18 10181
imp 10182 6
all 10183
imp 10184 6
imp 10185 6
imp 10180 10186
imp 10187 6
= 3 932
imp 10189 6
all 10190
imp 10191 6
* 428 881
* 10193 397
s 10194
= 12 10195
imp 10196 6
all 10197
imp 10198 6
* 421 397
* 10200 270
s 10201
* 10202 41
+ 10203 18
= 2 10204
imp 10205 6
imp 10199 10206
imp 10207 6
imp 630 10208
imp 615 10209
imp 600 10210
imp 10192 10211
all 10212
all 10213
all 10214
all 10215
imp 10216 6
imp 10188 10217
imp 10218 6
imp 10219 6
imp 380 10220
imp 10221 6
imp 10222 6
imp 10176 10223
imp 10224 6
imp 10225 6
imp 10072 10226
imp 10227 6
imp 10228 6
all 10229
imp 10230 6
imp 10231 6
all 10232
imp 10233 6
imp 10234 6
all 10235
imp 10236 6
imp 10237 6
all 10238
imp 10239 6
imp 10240 6
all 10241
imp 10242 6
imp 10243 6
all 10244
imp 10245 6
imp 10246 6
all 10247
imp 10248 6
imp 10249 6
all 10250
imp 10251 6
imp 10252 6
imp 835 10253
imp 10254 6
imp 831 10255
imp 103 10256
all 10257
all 10258
imp 4842 1103
all 10260
all 10261
imp 4842 1107
all 10263
all 10264
= 12 471
imp 10266 6
all 10267
imp 10268 6
imp 10269 1138
imp 10270 6
imp 10271 6
all 10272
imp 10273 6
imp 10274 6
all 10275
imp 10276 6
imp 10277 6
all 10278
imp 10279 6
imp 6040 1240
imp 10281 6
imp 10282 6
imp 6025 10283
imp 10284 6
imp 10285 6
all 10286
imp 10287 6
imp 10288 6
all 10289
imp 10290 6
imp 10291 6
all 10292
imp 10293 6
imp 10294 6
all 10295
imp 10296 6
imp 10297 536
imp 10298 6
imp 10299 6
imp 416 10300
imp 10301 6
imp 10302 6
all 10303
imp 10304 6
imp 10305 6
all 10306
imp 10307 6
imp 6007 10308
all 10309
imp 10310 6
imp 6003 10311
imp 10312 6
imp 10313 6
imp 380 10314
imp 10315 6
imp 10316 6
all 10317
imp 10318 6
imp 10319 6
all 10320
imp 10321 6
imp 6040 1300
imp 10323 6
imp 10324 6
imp 6025 10325
imp 10326 6
imp 10327 6
all 10328
imp 10329 6
imp 10330 6
all 10331
imp 10332 6
imp 10333 6
all 10334
imp 10335 6
imp 10336 6
all 10337
imp 10338 6
imp 10339 536
imp 10340 6
imp 10341 6
imp 416 10342
imp 10343 6
imp 10344 6
all 10345
imp 10346 6
imp 10347 6
all 10348
imp 10349 6
imp 6007 10350
all 10351
imp 10352 6
imp 6003 10353
imp 10354 6
imp 10355 6
imp 380 10356
imp 10357 6
imp 10358 6
all 10359
imp 10360 6
imp 10361 6
all 10362
imp 10363 6
imp 10364 6
imp 10322 10365
imp 10366 6
imp 10367 6
all 10368
imp 10369 6
imp 905 10370
all 10371
imp 10372 6
imp 10280 10373
imp 10374 6
imp 10375 6
imp 10265 10376
imp 10377 6
imp 10378 6
imp 10262 10379
imp 10380 6
imp 10381 6
all 10382
imp 10383 6
imp 10384 6
all 10385
imp 10386 6
imp 10387 6
all 10388
imp 10389 6
imp 10390 6
all 10391
imp 10392 6
imp 768 10393
imp 753 10394
imp 741 10395
imp 739 10396
imp 735 10397
imp 10259 10398
imp 1392 10399
all 10400
all 10401
all 10402
all 10403
all 10404
all 10405
all 10406
all 10407
= 20 428
imp 10409 6
all 10410
imp 10411 6
* 908 10106
s 10413
= 3 10414
imp 10415 6
all 10416
imp 10417 6
v n46
* 2 10414
+ 10420 0
= 10419 10421
imp 10422 6
all 10423
imp 10424 6
imp 10425 6
imp 10418 10426
imp 10427 6
* 908 6534
s 10429
= 12 10430
imp 10431 6
all 10432
imp 10433 6
* 2 10430
+ 10435 10
= 6634 10436
imp 10437 6
all 10438
imp 10439 6
imp 10440 6
imp 10434 10441
imp 10442 6
imp 10443 963
imp 10444 6
imp 10445 6
imp 10428 10446
imp 10447 6
imp 10448 6
all 10449
imp 10450 6
imp 10451 6
all 10452
imp 10453 6
imp 10454 6
all 10455
imp 10456 6
imp 10457 6
all 10458
imp 10459 6
imp 10460 536
imp 10461 6
imp 10462 6
imp 416 10463
imp 10464 6
imp 10465 6
all 10466
imp 10467 6
imp 10468 6
all 10469
imp 10470 6
imp 905 10471
all 10472
imp 10473 6
imp 901 10474
imp 10475 6
imp 10476 6
imp 380 10477
imp 10478 6
imp 10479 6
all 10480
imp 10481 6
imp 10482 6
all 10483
imp 10484 6
imp 368 10485
imp 10412 10486
all 10487
all 10488
= 567 9331
imp 10490 6
all 10491
imp 10492 6
+ 9336 13
= 18 10494
imp 10495 6
all 10496
imp 10497 6
imp 10498 6
imp 10493 10499
imp 10500 6
= 3 909
imp 10502 6
all 10503
imp 10504 6
imp 10505 1044
all 10506
all 10507
all 10508
all 10509
imp 10510 6
imp 10501 10511
imp 10512 6
imp 10513 6
imp 380 10514
imp 10515 6
imp 10516 6
imp 10489 10517
imp 10518 6
imp 10519 6
imp 880 10520
imp 10521 6
imp 10522 6
all 10523
imp 10524 6
imp 10525 6
all 10526
imp 10527 6
imp 10528 6
all 10529
imp 10530 6
imp 10531 6
all 10532
imp 10533 6
imp 10534 6
all 10535
imp 10536 6
imp 10537 6
all 10538
imp 10539 6
imp 10540 6
all 10541
imp 10542 6
imp 10543 6
all 10544
imp 10545 6
imp 10546 6
imp 835 10547
imp 10548 6
imp 831 10549
imp 103 10550
all 10551
all 10552
* 1172 5004
s 10554
= 3 10555
imp 10556 6
all 10557
imp 10558 6
* 2 10555
+ 10560 0
= 5132 10561
imp 10562 6
all 10563
imp 10564 6
imp 10565 6
imp 10559 10566
imp 10567 6
* 1172 4672
s 10569
= 12 10570
imp 10571 6
all 10572
imp 10573 6
* 2 10570
+ 10575 10
= 4849 10576
imp 10577 6
all 10578
imp 10579 6
imp 10580 6
imp 10574 10581
imp 10582 6
imp 10583 1240
imp 10584 6
imp 10585 6
imp 10568 10586
imp 10587 6
imp 10588 6
all 10589
imp 10590 6
imp 10591 6
all 10592
imp 10593 6
imp 10594 6
all 10595
imp 10596 6
imp 10597 6
all 10598
imp 10599 6
imp 10600 536
imp 10601 6
imp 10602 6
imp 416 10603
imp 10604 6
imp 10605 6
all 10606
imp 10607 6
imp 10608 6
all 10609
imp 10610 6
imp 1169 10611
all 10612
imp 10613 6
imp 1165 10614
imp 10615 6
imp 10616 6
imp 380 10617
imp 10618 6
imp 10619 6
all 10620
imp 10621 6
imp 10622 6
all 10623
imp 10624 6
imp 10583 1300
imp 10626 6
imp 10627 6
imp 10568 10628
imp 10629 6
imp 10630 6
all 10631
imp 10632 6
imp 10633 6
all 10634
imp 10635 6
imp 10636 6
all 10637
imp 10638 6
imp 10639 6
all 10640
imp 10641 6
imp 10642 536
imp 10643 6
imp 10644 6
imp 416 10645
imp 10646 6
imp 10647 6
all 10648
imp 10649 6
imp 10650 6
all 10651
imp 10652 6
imp 1169 10653
all 10654
imp 10655 6
imp 1165 10656
imp 10657 6
imp 10658 6
imp 380 10659
imp 10660 6
imp 10661 6
all 10662
imp 10663 6
imp 10664 6
all 10665
imp 10666 6
imp 10667 6
imp 10625 10668
imp 10669 6
imp 10670 6
all 10671
imp 10672 6
imp 4662 10673
all 10674
imp 10675 6
imp 1149 10676
imp 10677 6
imp 10678 6
imp 1110 10679
imp 10680 6
imp 10681 6
imp 1106 10682
imp 10683 6
imp 10684 6
all 10685
imp 10686 6
imp 10687 6
all 10688
imp 10689 6
imp 10690 6
all 10691
imp 10692 6
imp 10693 6
all 10694
imp 10695 6
imp 768 10696
imp 753 10697
imp 741 10698
imp 739 10699
imp 735 10700
imp 10553 10701
imp 1392 10702
all 10703
all 10704
all 10705
all 10706
all 10707
all 10708
all 10709
all 10710
all 10711
* 908 10419
s 10713
= 3 10714
imp 10715 6
all 10716
imp 10717 6
v n47
* 2 10714
+ 10720 0
= 10719 10721
imp 10722 6
all 10723
imp 10724 6
imp 10725 6
imp 10718 10726
imp 10727 6
* 908 6634
s 10729
= 12 10730
imp 10731 6
all 10732
imp 10733 6
* 2 10730
+ 10735 10
= 10106 10736
imp 10737 6
all 10738
imp 10739 6
imp 10740 6
imp 10734 10741
imp 10742 6
imp 10743 963
imp 10744 6
imp 10745 6
imp 10728 10746
imp 10747 6
imp 10748 6
all 10749
imp 10750 6
imp 10751 6
all 10752
imp 10753 6
imp 10754 6
all 10755
imp 10756 6
imp 10757 6
all 10758
imp 10759 6
imp 10760 536
imp 10761 6
imp 10762 6
imp 416 10763
imp 10764 6
imp 10765 6
all 10766
imp 10767 6
imp 10768 6
all 10769
imp 10770 6
imp 905 10771
all 10772
imp 10773 6
imp 901 10774
imp 10775 6
imp 10776 6
imp 380 10777
imp 10778 6
imp 10779 6
all 10780
imp 10781 6
imp 10782 6
all 10783
imp 10784 6
imp 368 10785
imp 885 10786
all 10787
all 10788
imp 10789 1056
imp 10790 6
imp 10791 6
imp 880 10792
imp 10793 6
imp 10794 6
all 10795
imp 10796 6
imp 10797 6
all 10798
imp 10799 6
imp 10800 6
all 10801
imp 10802 6
imp 10803 6
all 10804
imp 10805 6
imp 10806 6
all 10807
imp 10808 6
imp 10809 6
all 10810
imp 10811 6
imp 10812 6
all 10813
imp 10814 6
imp 10815 6
all 10816
imp 10817 6
imp 10818 6
imp 835 10819
imp 10820 6
imp 831 10821
imp 103 10822
all 10823
all 10824
* 1172 5132
s 10826
= 3 10827
imp 10828 6
all 10829
imp 10830 6
* 2 10827
+ 10832 0
= 5253 10833
imp 10834 6
all 10835
imp 10836 6
imp 10837 6
imp 10831 10838
imp 10839 6
* 1172 4849
s 10841
= 12 10842
imp 10843 6
all 10844
imp 10845 6
* 2 10842
+ 10847 10
= 5004 10848
imp 10849 6
all 10850
imp 10851 6
imp 10852 6
imp 10846 10853
imp 10854 6
imp 10855 1240
imp 10856 6
imp 10857 6
imp 10840 10858
imp 10859 6
imp 10860 6
all 10861
imp 10862 6
imp 10863 6
all 10864
imp 10865 6
imp 10866 6
all 10867
imp 10868 6
imp 10869 6
all 10870
imp 10871 6
imp 10872 536
imp 10873 6
imp 10874 6
imp 416 10875
imp 10876 6
imp 10877 6
all 10878
imp 10879 6
imp 10880 6
all 10881
imp 10882 6
imp 1169 10883
all 10884
imp 10885 6
imp 1165 10886
imp 10887 6
imp 10888 6
imp 380 10889
imp 10890 6
imp 10891 6
all 10892
imp 10893 6
imp 10894 6
all 10895
imp 10896 6
imp 10855 1300
imp 10898 6
imp 10899 6
imp 10840 10900
imp 10901 6
imp 10902 6
all 10903
imp 10904 6
imp 10905 6
all 10906
imp 10907 6
imp 10908 6
all 10909
imp 10910 6
imp 10911 6
all 10912
imp 10913 6
imp 10914 536
imp 10915 6
imp 10916 6
imp 416 10917
imp 10918 6
imp 10919 6
all 10920
imp 10921 6
imp 10922 6
all 10923
imp 10924 6
imp 1169 10925
all 10926
imp 10927 6
imp 1165 10928
imp 10929 6
imp 10930 6
imp 380 10931
imp 10932 6
imp 10933 6
all 10934
imp 10935 6
imp 10936 6
all 10937
imp 10938 6
imp 10939 6
imp 10897 10940
imp 10941 6
imp 10942 6
all 10943
imp 10944 6
imp 1153 10945
all 10946
imp 10947 6
imp 1149 10948
imp 10949 6
imp 10950 6
imp 1110 10951
imp 10952 6
imp 10953 6
imp 1106 10954
imp 10955 6
imp 10956 6
all 10957
imp 10958 6
imp 10959 6
all 10960
imp 10961 6
imp 10962 6
all 10963
imp 10964 6
imp 10965 6
all 10966
imp 10967 6
imp 768 10968
imp 753 10969
imp 741 10970
imp 739 10971
imp 735 10972
imp 10825 10973
imp 1392 10974
all 10975
all 10976
all 10977
all 10978
all 10979
all 10980
all 10981
all 10982
all 10983
all 10984
* 908 10719
s 10986
= 3 10987
imp 10988 6
all 10989
imp 10990 6
v n48
* 2 10987
+ 10993 0
= 10992 10994
imp 10995 6
all 10996
imp 10997 6
imp 10998 6
imp 10991 10999
imp 11000 6
= 10419 934
imp 11002 6
all 11003
imp 11004 6
imp 11005 6
imp 931 11006
imp 11007 6
imp 11008 963
imp 11009 6
imp 11010 6
imp 11001 11011
imp 11012 6
imp 11013 6
all 11014
imp 11015 6
imp 11016 6
all 11017
imp 11018 6
imp 11019 6
all 11020
imp 11021 6
imp 11022 6
all 11023
imp 11024 6
imp 11025 536
imp 11026 6
imp 11027 6
imp 416 11028
imp 11029 6
imp 11030 6
all 11031
imp 11032 6
imp 11033 6
all 11034
imp 11035 6
imp 905 11036
all 11037
imp 11038 6
imp 901 11039
imp 11040 6
imp 11041 6
imp 380 11042
imp 11043 6
imp 11044 6
all 11045
imp 11046 6
imp 11047 6
all 11048
imp 11049 6
imp 368 11050
imp 885 11051
all 11052
all 11053
imp 11054 1056
imp 11055 6
imp 11056 6
imp 880 11057
imp 11058 6
imp 11059 6
all 11060
imp 11061 6
imp 11062 6
all 11063
imp 11064 6
imp 11065 6
all 11066
imp 11067 6
imp 11068 6
all 11069
imp 11070 6
imp 11071 6
all 11072
imp 11073 6
imp 11074 6
all 11075
imp 11076 6
imp 11077 6
all 11078
imp 11079 6
imp 11080 6
all 11081
imp 11082 6
imp 11083 6
imp 835 11084
imp 11085 6
imp 831 11086
imp 103 11087
all 11088
all 11089
* 1172 5253
s 11091
= 3 11092
imp 11093 6
all 11094
imp 11095 6
* 2 11092
+ 11097 0
= 5359 11098
imp 11099 6
all 11100
imp 11101 6
imp 11102 6
imp 11096 11103
imp 11104 6
= 5132 1196
imp 11106 6
all 11107
imp 11108 6
imp 11109 6
imp 1194 11110
imp 11111 6
imp 11112 1240
imp 11113 6
imp 11114 6
imp 11105 11115
imp 11116 6
imp 11117 6
all 11118
imp 11119 6
imp 11120 6
all 11121
imp 11122 6
imp 11123 6
all 11124
imp 11125 6
imp 11126 6
all 11127
imp 11128 6
imp 11129 536
imp 11130 6
imp 11131 6
imp 416 11132
imp 11133 6
imp 11134 6
all 11135
imp 11136 6
imp 11137 6
all 11138
imp 11139 6
imp 1169 11140
all 11141
imp 11142 6
imp 1165 11143
imp 11144 6
imp 11145 6
imp 380 11146
imp 11147 6
imp 11148 6
all 11149
imp 11150 6
imp 11151 6
all 11152
imp 11153 6
imp 11112 1300
imp 11155 6
imp 11156 6
imp 11105 11157
imp 11158 6
imp 11159 6
all 11160
imp 11161 6
imp 11162 6
all 11163
imp 11164 6
imp 11165 6
all 11166
imp 11167 6
imp 11168 6
all 11169
imp 11170 6
imp 11171 536
imp 11172 6
imp 11173 6
imp 416 11174
imp 11175 6
imp 11176 6
all 11177
imp 11178 6
imp 11179 6
all 11180
imp 11181 6
imp 1169 11182
all 11183
imp 11184 6
imp 1165 11185
imp 11186 6
imp 11187 6
imp 380 11188
imp 11189 6
imp 11190 6
all 11191
imp 11192 6
imp 11193 6
all 11194
imp 11195 6
imp 11196 6
imp 11154 11197
imp 11198 6
imp 11199 6
all 11200
imp 11201 6
imp 1153 11202
all 11203
imp 11204 6
imp 1149 11205
imp 11206 6
imp 11207 6
imp 1110 11208
imp 11209 6
imp 11210 6
imp 1106 11211
imp 11212 6
imp 11213 6
all 11214
imp 11215 6
imp 11216 6
all 11217
imp 11218 6
imp 11219 6
all 11220
imp 11221 6
imp 11222 6
all 11223
imp 11224 6
imp 768 11225
imp 753 11226
imp 741 11227
imp 739 11228
imp 735 11229
imp 11090 11230
imp 1392 11231
all 11232
all 11233
all 11234
all 11235
all 11236
all 11237
all 11238
all 11239
all 11240
all 11241
all 11242
* 908 10992
s 11244
= 3 11245
imp 11246 6
all 11247
imp 11248 6
v n49
* 2 11245
+ 11251 0
= 11250 11252
imp 11253 6
all 11254
imp 11255 6
imp 11256 6
imp 11249 11257
imp 11258 6
imp 11259 966
imp 11260 6
imp 11261 6
all 11262
imp 11263 6
imp 11264 6
all 11265
imp 11266 6
imp 11267 6
all 11268
imp 11269 6
imp 11270 6
all 11271
imp 11272 6
imp 11273 536
imp 11274 6
imp 11275 6
imp 416 11276
imp 11277 6
imp 11278 6
all 11279
imp 11280 6
imp 11281 6
all 11282
imp 11283 6
imp 905 11284
all 11285
imp 11286 6
imp 901 11287
imp 11288 6
imp 11289 6
imp 380 11290
imp 11291 6
imp 11292 6
all 11293
imp 11294 6
imp 11295 6
all 11296
imp 11297 6
imp 368 11298
imp 885 11299
all 11300
all 11301
imp 11302 1056
imp 11303 6
imp 11304 6
imp 880 11305
imp 11306 6
imp 11307 6
all 11308
imp 11309 6
imp 11310 6
all 11311
imp 11312 6
imp 11313 6
all 11314
imp 11315 6
imp 11316 6
all 11317
imp 11318 6
imp 11319 6
all 11320
imp 11321 6
imp 11322 6
all 11323
imp 11324 6
imp 11325 6
all 11326
imp 11327 6
imp 11328 6
all 11329
imp 11330 6
imp 11331 6
imp 835 11332
imp 11333 6
imp 831 11334
imp 103 11335
all 11336
all 11337
* 1172 5359
s 11339
= 3 11340
imp 11341 6
all 11342
imp 11343 6
* 2 11340
+ 11345 0
= 6534 11346
imp 11347 6
all 11348
imp 11349 6
imp 11350 6
imp 11344 11351
imp 11352 6
imp 11353 1243
imp 11354 6
imp 11355 6
all 11356
imp 11357 6
imp 11358 6
all 11359
imp 11360 6
imp 11361 6
all 11362
imp 11363 6
imp 11364 6
all 11365
imp 11366 6
imp 11367 536
imp 11368 6
imp 11369 6
imp 416 11370
imp 11371 6
imp 11372 6
all 11373
imp 11374 6
imp 11375 6
all 11376
imp 11377 6
imp 1169 11378
all 11379
imp 11380 6
imp 1165 11381
imp 11382 6
imp 11383 6
imp 380 11384
imp 11385 6
imp 11386 6
all 11387
imp 11388 6
imp 11389 6
all 11390
imp 11391 6
imp 11353 1303
imp 11393 6
imp 11394 6
all 11395
imp 11396 6
imp 11397 6
all 11398
imp 11399 6
imp 11400 6
all 11401
imp 11402 6
imp 11403 6
all 11404
imp 11405 6
imp 11406 536
imp 11407 6
imp 11408 6
imp 416 11409
imp 11410 6
imp 11411 6
all 11412
imp 11413 6
imp 11414 6
all 11415
imp 11416 6
imp 1169 11417
all 11418
imp 11419 6
imp 1165 11420
imp 11421 6
imp 11422 6
imp 380 11423
imp 11424 6
imp 11425 6
all 11426
imp 11427 6
imp 11428 6
all 11429
imp 11430 6
imp 11431 6
imp 11392 11432
imp 11433 6
imp 11434 6
all 11435
imp 11436 6
imp 1153 11437
all 11438
imp 11439 6
imp 1149 11440
imp 11441 6
imp 11442 6
imp 1110 11443
imp 11444 6
imp 11445 6
imp 1106 11446
imp 11447 6
imp 11448 6
all 11449
imp 11450 6
imp 11451 6
all 11452
imp 11453 6
imp 11454 6
all 11455
imp 11456 6
imp 11457 6
all 11458
imp 11459 6
imp 768 11460
imp 753 11461
imp 741 11462
imp 739 11463
imp 735 11464
imp 11338 11465
imp 1392 11466
all 11467
all 11468
all 11469
all 11470
all 11471
all 11472
all 11473
all 11474
all 11475
all 11476
all 11477
all 11478
v n50
= 11480 918
imp 11481 6
all 11482
imp 11483 6
imp 11484 6
imp 915 11485
imp 11486 6
imp 11487 966
imp 11488 6
imp 11489 6
all 11490
imp 11491 6
imp 11492 6
all 11493
imp 11494 6
imp 11495 6
all 11496
imp 11497 6
imp 11498 6
all 11499
imp 11500 6
imp 11501 536
imp 11502 6
imp 11503 6
imp 416 11504
imp 11505 6
imp 11506 6
all 11507
imp 11508 6
imp 11509 6
all 11510
imp 11511 6
imp 905 11512
all 11513
imp 11514 6
imp 901 11515
imp 11516 6
imp 11517 6
imp 380 11518
imp 11519 6
imp 11520 6
all 11521
imp 11522 6
imp 11523 6
all 11524
imp 11525 6
imp 368 11526
imp 885 11527
all 11528
all 11529
imp 11530 1056
imp 11531 6
imp 11532 6
imp 880 11533
imp 11534 6
imp 11535 6
all 11536
imp 11537 6
imp 11538 6
all 11539
imp 11540 6
imp 11541 6
all 11542
imp 11543 6
imp 11544 6
all 11545
imp 11546 6
imp 11547 6
all 11548
imp 11549 6
imp 11550 6
all 11551
imp 11552 6
imp 11553 6
all 11554
imp 11555 6
imp 11556 6
all 11557
imp 11558 6
imp 11559 6
imp 835 11560
imp 11561 6
imp 831 11562
imp 103 11563
all 11564
all 11565
= 6634 1180
imp 11567 6
all 11568
imp 11569 6
imp 11570 6
imp 1178 11571
imp 11572 6
imp 11573 1243
imp 11574 6
imp 11575 6
all 11576
imp 11577 6
imp 11578 6
all 11579
imp 11580 6
imp 11581 6
all 11582
imp 11583 6
imp 11584 6
all 11585
imp 11586 6
imp 11587 536
imp 11588 6
imp 11589 6
imp 416 11590
imp 11591 6
imp 11592 6
all 11593
imp 11594 6
imp 11595 6
all 11596
imp 11597 6
imp 1169 11598
all 11599
imp 11600 6
imp 1165 11601
imp 11602 6
imp 11603 6
imp 380 11604
imp 11605 6
imp 11606 6
all 11607
imp 11608 6
imp 11609 6
all 11610
imp 11611 6
imp 11573 1303
imp 11613 6
imp 11614 6
all 11615
imp 11616 6
imp 11617 6
all 11618
imp 11619 6
imp 11620 6
all 11621
imp 11622 6
imp 11623 6
all 11624
imp 11625 6
imp 11626 536
imp 11627 6
imp 11628 6
imp 416 11629
imp 11630 6
imp 11631 6
all 11632
imp 11633 6
imp 11634 6
all 11635
imp 11636 6
imp 1169 11637
all 11638
imp 11639 6
imp 1165 11640
imp 11641 6
imp 11642 6
imp 380 11643
imp 11644 6
imp 11645 6
all 11646
imp 11647 6
imp 11648 6
all 11649
imp 11650 6
imp 11651 6
imp 11612 11652
imp 11653 6
imp 11654 6
all 11655
imp 11656 6
imp 1153 11657
all 11658
imp 11659 6
imp 1149 11660
imp 11661 6
imp 11662 6
imp 1110 11663
imp 11664 6
imp 11665 6
imp 1106 11666
imp 11667 6
imp 11668 6
all 11669
imp 11670 6
imp 11671 6
all 11672
imp 11673 6
imp 11674 6
all 11675
imp 11676 6
imp 11677 6
all 11678
imp 11679 6
imp 768 11680
imp 753 11681
imp 741 11682
imp 739 11683
imp 735 11684
imp 11566 11685
imp 1392 11686
all 11687
all 11688
all 11689
all 11690
all 11691
all 11692
all 11693
all 11694
all 11695
all 11696
all 11697
all 11698
all 11699
spec 1407 31 3948
spec 11700 24 11701
spec 11479 51 11702
spec 11243 44 11703
spec 10985 4 11704
spec 10712 13 11705
spec 10408 63 11706
spec 10046 119 11707
spec 9687 225 11708
spec 9286 230 11709
spec 8886 0 11710
spec 8487 10 11711
spec 8088 18 11712
spec 7745 41 11713
spec 7327 2 11714
mp 1392 11715 3948
mp 1092 11716 3948
mp 735 11717 3948
mp 739 11718 3948
mp 741 11719 3948
mp 753 11720 3948
mp 768 11721 3948
intro 11722
mp 768 3948 3948
intro 11724
intro 11725
mp 770 3948 11726
intro 11727
dne 11728
mp 768 11723 11729
intro 11730
mp 753 3948 3948
intro 11732
intro 11733
mp 770 3948 11734
intro 11735
dne 11736
mp 753 11731 11737
intro 11738
mp 771 3948 3948
intro 11740
intro 11741
mp 773 3948 11742
intro 11743
dne 11744
mp 771 11739 11745
intro 11746
mp 741 3948 3948
intro 11748
intro 11749
mp 773 3948 11750
intro 11751
dne 11752
mp 741 11747 11753
intro 11754
mp 774 3948 3948
intro 11756
intro 11757
mp 776 3948 11758
intro 11759
dne 11760
mp 774 11755 11761
intro 11762
mp 739 3948 3948
intro 11764
intro 11765
mp 776 3948 11766
intro 11767
dne 11768
mp 739 11763 11769
intro 11770
mp 777 3948 3948
intro 11772
intro 11773
mp 779 3948 11774
intro 11775
dne 11776
mp 777 11771 11777
intro 11778
mp 735 3948 3948
intro 11780
intro 11781
mp 779 3948 11782
intro 11783
dne 11784
mp 735 11779 11785
intro 11786
mp 780 11787 3948
mp 1371 3948 11788
intro 11789
gen 11790
mp 782 3948 11791
intro 11792
dne 11793
mp 7045 3948 11794
intro 11795
gen 11796
mp 785 3948 11797
intro 11798
dne 11799
mp 6896 3948 11800
intro 11801
gen 11802
mp 788 6747 11803
intro 11804
dne 11805
mp 2407 3948 11806
intro 11807
gen 11808
mp 699 3948 11809
intro 11810
dne 11811
mp 2031 3948 11812
intro 11813
gen 11814
mp 702 5477 11815
intro 11816
dne 11817
intro 11818
intro 11819
intro 11820
intro 11821
intro 11822
intro 11823
intro 11824
gen 11825
gen 11826
gen 11827
gen 11828
gen 11829
gen 11830
gen 11831
gen 11832
gen 11833
gen 11834
mp 1654 3975 11835
intro 11836
all 7743
all 8085
all 11839
all 8483
all 11841
all 11842
all 8881
all 11844
all 11845
all 11846
all 9280
all 11848
all 11849
all 11850
all 11851
all 9680
all 11853
all 11854
all 11855
all 11856
all 11857
all 10038
all 11859
all 11860
all 11861
all 11862
all 11863
all 11864
all 10399
all 11866
all 11867
all 11868
all 11869
all 11870
all 11871
all 11872
all 10702
all 11874
all 11875
all 11876
all 11877
all 11878
all 11879
all 11880
all 11881
all 10974
all 11883
all 11884
all 11885
all 11886
all 11887
all 11888
all 11889
all 11890
all 11891
all 11231
all 11893
all 11894
all 11895
all 11896
all 11897
all 11898
all 11899
all 11900
all 11901
all 11902
all 11466
all 11904
all 11905
all 11906
all 11907
all 11908
all 11909
all 11910
all 11911
all 11912
all 11913
all 11914
all 11686
all 11916
all 11917
all 11918
all 11919
all 11920
all 11921
all 11922
all 11923
all 11924
all 11925
all 11926
all 11927
spec 1391 31 3948
spec 11928 24 11929
spec 11915 51 11930
spec 11903 44 11931
spec 11892 4 11932
spec 11882 13 11933
spec 11873 63 11934
spec 11865 119 11935
spec 11858 225 11936
spec 11852 230 11937
spec 11847 0 11938
spec 11843 10 11939
spec 11840 18 11940
spec 11838 41 11941
spec 7326 2 11942
intro 11943
gen 11944
gen 11945
gen 11946
gen 11947
gen 11948
gen 11949
gen 11950
gen 11951
gen 11952
gen 11953
gen 11954
gen 11955
gen 11956
gen 11957
gen 11958
mp 1408 11837 11959
intro 11960
all 5574
all 5598
all 11963
all 5756
all 11965
all 11966
all 5952
all 11968
all 11969
all 11970
all 6170
all 11972
all 11973
all 11974
all 11975
all 6303
all 11977
all 11978
all 11979
all 11980
all 11981
all 6405
all 11983
all 11984
all 11985
all 11986
all 11987
all 11988
all 6518
all 11990
all 11991
all 11992
all 11993
all 11994
all 11995
all 11996
all 6623
all 11998
all 11999
all 12000
all 12001
all 12002
all 12003
all 12004
all 12005
all 6721
all 12007
all 12008
all 12009
all 12010
all 12011
all 12012
all 12013
all 12014
all 12015
spec 802 44 3948
spec 12016 4 12017
spec 12006 13 12018
spec 11997 63 12019
spec 11989 119 12020
spec 11982 225 12021
spec 11976 230 12022
spec 11971 0 12023
spec 11967 10 12024
spec 11964 18 12025
spec 11962 41 12026
spec 5543 2 12027
intro 12028
gen 12029
gen 12030
gen 12031
gen 12032
gen 12033
gen 12034
gen 12035
gen 12036
gen 12037
gen 12038
gen 12039
gen 12040
mp 816 11961 12041
intro 12042
all 4476
all 4609
all 12045
all 4834
all 12047
all 12048
all 4992
all 12050
all 12051
all 12052
all 5119
all 12054
all 12055
all 12056
all 12057
all 5239
all 12059
all 12060
all 12061
all 12062
all 12063
all 5350
all 12065
all 12066
all 12067
all 12068
all 12069
all 12070
all 5454
all 12072
all 12073
all 12074
all 12075
all 12076
all 12077
all 12078
spec 715 13 3948
spec 12079 63 12080
spec 12071 119 12081
spec 12064 225 12082
spec 12058 230 12083
spec 12053 0 12084
spec 12049 10 12085
spec 12046 18 12086
spec 12044 41 12087
spec 4228 2 12088
intro 12089
gen 12090
gen 12091
gen 12092
gen 12093
gen 12094
gen 12095
gen 12096
gen 12097
gen 12098
gen 12099
mp 727 12043 12100"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n4) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((n12 + n13) + n14) = n6) → False)) → False) → (((n12 * n13) = 0) → False)) → False))))))))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n7))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n7)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ ((n5 * n6) * n7)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ ((n5 * n6) * n7))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15))) → False)) → False) → (((∀ n26 : Nat, ((n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ n7)) → False)) → False) → ((n25 = (((Nat.succ n7) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n5) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) → False)) → False) → (((∀ n33 : Nat, ((n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) → False)) → False) → (((∀ n33 : Nat, ((n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15))) → False)) → False) → (((∀ n33 : Nat, ((n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)) → False)) → False) → False)) → False) → ((((((((∀ n33 : Nat, (((n31 + n33) = n7) → False)) → False) → ((n31 + n32) = n7)) → ((((∀ n33 : Nat, (((n7 + n33) = n31) → False)) → False) → (n32 = 0)) → False)) → False) → ((n28 = ((n29 * n31) + (n30 * n32))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n26 : Nat, ((n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15))) → False)) → False) → (((∀ n26 : Nat, ((n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ n7)) → False)) → False) → ((n25 = (((Nat.succ n7) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n5) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) → False)) → False) → (((∀ n33 : Nat, ((n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) → False)) → False) → (((∀ n33 : Nat, ((n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15))) → False)) → False) → (((∀ n33 : Nat, ((n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)) → False)) → False) → False)) → False) → ((((((((∀ n33 : Nat, (((n31 + n33) = n7) → False)) → False) → ((n31 + n32) = n7)) → ((((∀ n33 : Nat, (((n7 + n33) = n31) → False)) → False) → (n32 = 0)) → False)) → False) → ((n28 = ((n29 * n31) + (n30 * n32))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n26 : Nat, ((n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((n12 = n13) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n15) * n11))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((((((∀ n25 : Nat, ((((Nat.succ 0) + n25) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n25 : Nat, ((n19 = ((n25 * (Nat.succ ((Nat.succ 0) * n20))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n15) + n25) = (Nat.succ ((Nat.succ n5) * n20))) → False)) → False) → (((∀ n25 : Nat, ((n19 = ((n25 * (Nat.succ ((Nat.succ n5) * n20))) + n15)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n25) + n29) = n5) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n25) * n18))) → False)) → False) → (((∀ n29 : Nat, ((n17 = ((n29 * (Nat.succ ((Nat.succ n25) * n18))) + n26)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n25) * n20))) → False)) → False) → (((∀ n29 : Nat, ((n19 = ((n29 * (Nat.succ ((Nat.succ n25) * n20))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n20))) → False)) → False) → (((∀ n29 : Nat, ((n19 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n20))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ n7)) → False)) → False) → ((n28 = (((Nat.succ n7) * n27) + n26)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n4) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n22))) → False)) → False) → (((∀ n27 : Nat, ((n21 = ((n27 * (Nat.succ ((Nat.succ n25) * n22))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ 0) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n5) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n5) * n28))) + n26)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n29) + n30) = n5) → False)) → False) → ((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ n30) + n32) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n32 : Nat, ((n27 = ((n32 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → (((((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((((((∀ n36 : Nat, ((((Nat.succ n32) + n36) = (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n1))) → False)) → False) → (((∀ n36 : Nat, ((n0 = ((n36 * (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n1))) + n32)) → False)) → False) → False)) → False) → (((((((∀ n36 : Nat, ((((Nat.succ n33) + n36) = (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n3))) → False)) → False) → (((∀ n36 : Nat, ((n2 = ((n36 * (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n3))) + n33)) → False)) → False) → False)) → False) → (((((((∀ n36 : Nat, ((((Nat.succ n34) + n36) = (Nat.succ ((Nat.succ n29) * n18))) → False)) → False) → (((∀ n36 : Nat, ((n17 = ((n36 * (Nat.succ ((Nat.succ n29) * n18))) + n34)) → False)) → False) → False)) → False) → ((((((((∀ n36 : Nat, (((n34 + n36) = n7) → False)) → False) → ((n34 + n35) = n7)) → ((((∀ n36 : Nat, (((n7 + n36) = n34) → False)) → False) → (n35 = 0)) → False)) → False) → ((n31 = ((n32 * n34) + (n33 * n35))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ (n30 + n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n32 : Nat, ((n27 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + (n30 + n31))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n25 : Nat, ((((Nat.succ 0) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n16) + n25) = (Nat.succ ((Nat.succ n4) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n16)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n25) + n29) = n4) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n25) * n22))) → False)) → False) → (((∀ n29 : Nat, ((n21 = ((n29 * (Nat.succ ((Nat.succ n25) * n22))) + n26)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n29 : Nat, ((n23 = ((n29 * (Nat.succ ((Nat.succ n25) * n24))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n29 : Nat, ((n23 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n28 = (((Nat.succ ((n5 * n6) * n7)) * n27) + n26)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n8) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((n12 = n13) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n5) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n21 : Nat, ((n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ n7)) → False)) → False))))) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n5) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ n7)) → False)) → False))))) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = n5) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n22 : Nat, ((n15 = ((n22 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n21)) → False)) → False) → False)) → False) → (((n20 = n21) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n4) → False)) → False) → ((∀ n20 : Nat, (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n5) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) → False)) → False) → (((∀ n30 : Nat, ((n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) → False)) → False) → (((∀ n30 : Nat, ((n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n16))) → False)) → False) → (((∀ n30 : Nat, ((n15 = ((n30 * (Nat.succ ((Nat.succ n23) * n16))) + n28)) → False)) → False) → False)) → False) → ((((((((∀ n30 : Nat, (((n28 + n30) = n7) → False)) → False) → ((n28 + n29) = n7)) → ((((∀ n30 : Nat, (((n7 + n30) = n28) → False)) → False) → (n29 = 0)) → False)) → False) → ((n25 = ((n26 * n28) + (n27 * n29))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n5) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) → False)) → False) → (((∀ n30 : Nat, ((n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) → False)) → False) → (((∀ n30 : Nat, ((n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n18))) → False)) → False) → (((∀ n30 : Nat, ((n17 = ((n30 * (Nat.succ ((Nat.succ n23) * n18))) + n28)) → False)) → False) → False)) → False) → ((((((((∀ n30 : Nat, (((n28 + n30) = n7) → False)) → False) → ((n28 + n29) = n7)) → ((((∀ n30 : Nat, (((n7 + n30) = n28) → False)) → False) → (n29 = 0)) → False)) → False) → ((n25 = ((n26 * n28) + (n27 * n29))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n4) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((n12 + n13) + n14) = n6) → False)) → False) → (((n12 * n13) = 0) → False)) → False))))))))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n7))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n7)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ ((n5 * n6) * n7)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ ((n5 * n6) * n7))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n5) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n16 : Nat, ((n10 = ((n16 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n7)) → False)) → False))))) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n5) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n7)) → False)) → False))))) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n5) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → (((n15 = n16) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n5) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) → False)) → False) → (((∀ n25 : Nat, ((n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) → False)) → False) → (((∀ n25 : Nat, ((n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n11))) → False)) → False) → (((∀ n25 : Nat, ((n10 = ((n25 * (Nat.succ ((Nat.succ n18) * n11))) + n23)) → False)) → False) → False)) → False) → ((((((((∀ n25 : Nat, (((n23 + n25) = n7) → False)) → False) → ((n23 + n24) = n7)) → ((((∀ n25 : Nat, (((n7 + n25) = n23) → False)) → False) → (n24 = 0)) → False)) → False) → ((n20 = ((n21 * n23) + (n22 * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n5) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) → False)) → False) → (((∀ n25 : Nat, ((n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) → False)) → False) → (((∀ n25 : Nat, ((n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n13))) → False)) → False) → (((∀ n25 : Nat, ((n12 = ((n25 * (Nat.succ ((Nat.succ n18) * n13))) + n23)) → False)) → False) → False)) → False) → ((((((((∀ n25 : Nat, (((n23 + n25) = n7) → False)) → False) → ((n23 + n24) = n7)) → ((((∀ n25 : Nat, (((n7 + n25) = n23) → False)) → False) → (n24 = 0)) → False)) → False) → ((n20 = ((n21 * n23) + (n22 * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n4)) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) + n13)))) → ((∃ n14 : Nat, (((n12 + n13) + n14) = n6)) ∧ ((n12 * n13) = 0)))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n7))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n7)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ ((n5 * n6) * n7)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ ((n5 * n6) * n7))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15)))) ∧ (∃ n26 : Nat, (n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ n7))) ∧ (n25 = (((Nat.succ n7) * n24) + n23))))))))))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)))) ∧ (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n5)) → (∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1)))) ∧ (∃ n33 : Nat, (n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)))) ∧ (((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3)))) ∧ (∃ n33 : Nat, (n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)))) ∧ (((∃ n33 : Nat, (((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15)))) ∧ (∃ n33 : Nat, (n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)))) ∧ ((((∃ n33 : Nat, ((n31 + n33) = n7)) → ((n31 + n32) = n7)) ∧ ((∃ n33 : Nat, ((n7 + n33) = n31)) → (n32 = 0))) ∧ (n28 = ((n29 * n31) + (n30 * n32))))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))))))))))))))))))) ∧ (((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n26 : Nat, (n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23))))))))))))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15)))) ∧ (∃ n26 : Nat, (n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ n7))) ∧ (n25 = (((Nat.succ n7) * n24) + n23))))))))))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)))) ∧ (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n5)) → (∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1)))) ∧ (∃ n33 : Nat, (n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)))) ∧ (((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3)))) ∧ (∃ n33 : Nat, (n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)))) ∧ (((∃ n33 : Nat, (((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15)))) ∧ (∃ n33 : Nat, (n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)))) ∧ ((((∃ n33 : Nat, ((n31 + n33) = n7)) → ((n31 + n32) = n7)) ∧ ((∃ n33 : Nat, ((n7 + n33) = n31)) → (n32 = 0))) ∧ (n28 = ((n29 * n31) + (n30 * n32))))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))))))))))))))))))) ∧ (((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n26 : Nat, (n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)))))))))))))))))))))))))))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n8)) ∧ ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) ∧ (((n12 = n13) → False) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) ∧ ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n15) * n11))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((((∃ n25 : Nat, (((Nat.succ 0) + n25) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n25 : Nat, (n19 = ((n25 * (Nat.succ ((Nat.succ 0) * n20))) + 0)))) ∧ (((∃ n25 : Nat, (((Nat.succ n15) + n25) = (Nat.succ ((Nat.succ n5) * n20)))) ∧ (∃ n25 : Nat, (n19 = ((n25 * (Nat.succ ((Nat.succ n5) * n20))) + n15)))) ∧ (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n25) + n29) = n5)) → (((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n25) * n18)))) ∧ (∃ n29 : Nat, (n17 = ((n29 * (Nat.succ ((Nat.succ n25) * n18))) + n26)))) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n25) * n20)))) ∧ (∃ n29 : Nat, (n19 = ((n29 * (Nat.succ ((Nat.succ n25) * n20))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n20)))) ∧ (∃ n29 : Nat, (n19 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n20))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ n7))) ∧ (n28 = (((Nat.succ n7) * n27) + n26))))))))))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n4)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n22)))) ∧ (∃ n27 : Nat, (n21 = ((n27 * (Nat.succ ((Nat.succ n25) * n22))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ 0) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + 0)))) ∧ (((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n5) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n5) * n28))) + n26)))) ∧ (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n29) + n30) = n5)) → (∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ n30) + n32) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n32 : Nat, (n27 = ((n32 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) ∧ ((∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (((∃ n36 : Nat, (((Nat.succ n32) + n36) = (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n1)))) ∧ (∃ n36 : Nat, (n0 = ((n36 * (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n1))) + n32)))) ∧ (((∃ n36 : Nat, (((Nat.succ n33) + n36) = (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n3)))) ∧ (∃ n36 : Nat, (n2 = ((n36 * (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n3))) + n33)))) ∧ (((∃ n36 : Nat, (((Nat.succ n34) + n36) = (Nat.succ ((Nat.succ n29) * n18)))) ∧ (∃ n36 : Nat, (n17 = ((n36 * (Nat.succ ((Nat.succ n29) * n18))) + n34)))) ∧ ((((∃ n36 : Nat, ((n34 + n36) = n7)) → ((n34 + n35) = n7)) ∧ ((∃ n36 : Nat, ((n7 + n36) = n34)) → (n35 = 0))) ∧ (n31 = ((n32 * n34) + (n33 * n35))))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ (n30 + n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n32 : Nat, (n27 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + (n30 + n31))))))))))))))))))) ∧ (((∃ n25 : Nat, (((Nat.succ 0) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + 0)))) ∧ (((∃ n25 : Nat, (((Nat.succ n16) + n25) = (Nat.succ ((Nat.succ n4) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n16)))) ∧ (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n25) + n29) = n4)) → (((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n25) * n22)))) ∧ (∃ n29 : Nat, (n21 = ((n29 * (Nat.succ ((Nat.succ n25) * n22))) + n26)))) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n29 : Nat, (n23 = ((n29 * (Nat.succ ((Nat.succ n25) * n24))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n29 : Nat, (n23 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n28 = (((Nat.succ ((n5 * n6) * n7)) * n27) + n26)))))))))))))))))))))))))))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n8)) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((n12 = n13) → False) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n5)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n21 : Nat, (n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ n7))))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n5)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → (∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ n7))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n19) + n22) = n5)) ∧ (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n22 : Nat, (n15 = ((n22 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) ∧ (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n21)))) ∧ ((n20 = n21) → False))))))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n4)) → (∃ n20 : Nat, ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)))) ∧ (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)))) ∧ (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n5)) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1)))) ∧ (∃ n30 : Nat, (n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3)))) ∧ (∃ n30 : Nat, (n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)))) ∧ (((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n16)))) ∧ (∃ n30 : Nat, (n15 = ((n30 * (Nat.succ ((Nat.succ n23) * n16))) + n28)))) ∧ ((((∃ n30 : Nat, ((n28 + n30) = n7)) → ((n28 + n29) = n7)) ∧ ((∃ n30 : Nat, ((n7 + n30) = n28)) → (n29 = 0))) ∧ (n25 = ((n26 * n28) + (n27 * n29))))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))))))))))))))) ∧ (∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)))) ∧ (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)))) ∧ (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n5)) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1)))) ∧ (∃ n30 : Nat, (n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3)))) ∧ (∃ n30 : Nat, (n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)))) ∧ (((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n18)))) ∧ (∃ n30 : Nat, (n17 = ((n30 * (Nat.succ ((Nat.succ n23) * n18))) + n28)))) ∧ ((((∃ n30 : Nat, ((n28 + n30) = n7)) → ((n28 + n29) = n7)) ∧ ((∃ n30 : Nat, ((n7 + n30) = n28)) → (n29 = 0))) ∧ (n25 = ((n26 * n28) + (n27 * n29))))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))))))))))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n4)) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) + n13)))) → ((∃ n14 : Nat, (((n12 + n13) + n14) = n6)) ∧ ((n12 * n13) = 0)))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n7))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n7)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ ((n5 * n6) * n7)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ ((n5 * n6) * n7))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)))))))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n5)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n16 : Nat, (n10 = ((n16 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n7))))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n5)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n7))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n5)) ∧ (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) ∧ ((n15 = n16) → False))))))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n5)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1)))) ∧ (∃ n25 : Nat, (n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)))) ∧ (((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3)))) ∧ (∃ n25 : Nat, (n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)))) ∧ (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n11)))) ∧ (∃ n25 : Nat, (n10 = ((n25 * (Nat.succ ((Nat.succ n18) * n11))) + n23)))) ∧ ((((∃ n25 : Nat, ((n23 + n25) = n7)) → ((n23 + n24) = n7)) ∧ ((∃ n25 : Nat, ((n7 + n25) = n23)) → (n24 = 0))) ∧ (n20 = ((n21 * n23) + (n22 * n24))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n5)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1)))) ∧ (∃ n25 : Nat, (n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)))) ∧ (((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3)))) ∧ (∃ n25 : Nat, (n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)))) ∧ (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n13)))) ∧ (∃ n25 : Nat, (n12 = ((n25 * (Nat.succ ((Nat.succ n18) * n13))) + n23)))) ∧ ((((∃ n25 : Nat, ((n23 + n25) = n7)) → ((n23 + n24) = n7)) ∧ ((∃ n25 : Nat, ((n7 + n25) = n23)) → (n24 = 0))) ∧ (n20 = ((n21 * n23) + (n22 * n24))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))))))))))))))))))))))))))))))) :=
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
