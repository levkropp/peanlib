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
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
* 10 0
v n2
+ 11 12
= 13 4
imp 14 6
imp 9 15
imp 16 6
v n1
s 18
+ 19 2
= 20 4
imp 21 6
all 22
imp 23 6
* 10 18
+ 25 2
= 26 4
imp 27 6
imp 24 28
imp 29 6
= 0 18
= 12 2
imp 32 6
imp 31 33
imp 34 6
imp 30 35
imp 17 36
all 37
all 38
all 39
all 40
all 41
all 42"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
hyp
intro 274
= 218 179
imp 276 89
all 277
= 202 218
imp 279 89
all 280
imp 281 89
spec 207 122 274
= 202 239
imp 284 89
all 285
imp 286 89
= 202 216
imp 288 89
all 289
imp 290 89
= 217 5
imp 292 89
all 293
imp 294 89
imp 295 206
imp 291 296
= 202 17
imp 298 89
all 299
imp 300 89
imp 103 206
imp 301 302
all 303
spec 120 51 274
spec 304 154 305
spec 297 122 306
= 2 107
imp 308 89
all 309
imp 310 89
= 202 6
imp 312 89
all 313
imp 314 89
imp 97 315
spec 161 0 274
spec 316 17 317
spec 97 17 274
mp 311 318 319
mp 287 307 320
mp 244 274 274
intro 322
intro 323
mp 249 274 324
intro 325
dne 326
mp 244 321 327
mp 282 283 328
= 122 17
imp 261 89
imp 330 331
imp 332 89
= 217 6
imp 334 89
all 335
imp 336 89
* 179 122
+ 338 107
v n6
= 339 340
imp 341 89
imp 337 342
imp 343 89
* 179 17
+ 345 5
= 346 340
imp 347 89
imp 159 348
imp 349 89
= 108 218
imp 351 89
all 352
imp 353 89
+ 218 1
= 355 107
imp 356 89
all 357
imp 358 89
+ 340 1
= 360 5
imp 361 89
all 362
imp 363 89
= 8 340
imp 365 89
all 366
imp 367 89
= 218 1
imp 368 369
imp 364 370
spec 200 122 274
spec 371 17 372
= 240 154
imp 374 89
all 375
imp 376 89
* 6 107
+ 378 17
v n7
= 379 380
+ 58 122
= 382 380
= 8 122
imp 384 89
all 385
imp 386 89
imp 383 387
imp 381 388
imp 377 389
= 217 239
imp 391 89
all 392
imp 393 89
* 154 5
+ 395 107
v n8
= 396 397
* 154 1
+ 399 218
= 400 397
imp 401 190
imp 398 402
imp 394 403
all 404
+ 219 1
= 406 216
imp 407 89
all 408
imp 409 89
* 239 5
+ 411 122
v n9
= 412 413
* 239 1
+ 415 17
= 416 413
imp 417 190
imp 414 418
imp 410 419
all 420
all 421
v n10
= 225 423
= 228 423
imp 425 190
imp 424 426
imp 223 427
all 428
all 429
all 430
v n11
= 225 432
= 228 432
imp 434 190
imp 433 435
imp 223 436
all 437
all 438
all 439
all 440
spec 237 340 274
spec 441 1 442
spec 431 5 443
spec 422 107 444
spec 405 17 445
spec 390 122 446
mp 159 447 274
mp 347 448 274
mp 341 449 274
mp 359 373 450
= 406 154
imp 452 89
all 453
imp 454 89
* 6 218
+ 456 122
= 457 380
+ 58 17
= 459 380
imp 460 368
imp 458 461
imp 455 462
s 340
+ 464 1
= 465 239
imp 466 89
all 467
imp 468 89
+ 395 218
= 470 397
+ 399 107
= 472 397
imp 473 190
imp 471 474
imp 469 475
all 476
s 380
+ 478 1
= 479 216
imp 480 89
all 481
imp 482 89
+ 411 340
= 484 413
imp 485 418
imp 483 486
all 487
all 488
spec 431 107 443
spec 489 5 490
spec 477 122 491
spec 463 17 492
mp 337 493 274
mp 341 494 274
mp 347 495 274
mp 354 451 496
mp 330 274 497
+ 338 5
= 339 499
+ 1 122
= 501 42
imp 502 330
+ 1 218
= 504 13
= 218 5
imp 505 506
all 507
spec 46 107 274
spec 508 5 509
spec 503 338 510
= 457 1
= 380 1
= 379 459
= 1 218
refl 122
law 516
subst 515 122 17 497 517
refl 346
law 519
subst 514 17 122 518 520
= 1 379
subst 522 346 340 274 520
subst 513 346 499 521 523
subst 512 340 499 524 274
mp 500 511 525
mp 261 498 526
intro 527
intro 528
mp 347 274 274
intro 530
intro 531
mp 349 274 532
intro 533
dne 534
mp 347 529 535
intro 536
mp 159 274 274
intro 538
intro 539
mp 349 274 540
intro 541
dne 542
mp 159 537 543
intro 544
= 240 5
imp 546 89
all 547
imp 548 89
* 1 107
+ 550 17
= 551 380
imp 552 89
imp 549 553
imp 554 89
subst 555 218 179 274 274
mp 350 545 556
intro 557
mp 341 274 274
intro 559
intro 560
mp 343 274 561
intro 562
dne 563
mp 341 558 564
intro 565
mp 337 274 274
intro 567
intro 568
mp 343 274 569
intro 570
dne 571
mp 337 566 572
intro 573
= 406 5
imp 575 89
all 576
imp 577 89
* 1 218
+ 579 122
= 580 380
imp 581 89
imp 578 582
imp 583 89
subst 584 218 179 274 274
mp 344 574 585
mp 333 274 586
intro 587
gen 588
mp 278 329 589
intro 590
dne 591
intro 592
intro 593
gen 594
gen 595
gen 596
gen 597
gen 598
gen 599
mp 273 275 600
intro 601
* 219 17
+ 603 122
s 604
+ 605 1
= 606 604
imp 607 89
all 608
imp 609 89
spec 167 225 274
* 219 5
+ 612 107
+ 613 1
= 614 604
imp 615 89
all 616
imp 617 89
= 606 613
imp 619 89
all 620
imp 621 89
* 464 107
+ 623 218
s 624
+ 625 1
* 464 17
+ 627 122
= 626 628
imp 629 89
all 630
imp 631 89
+ 628 1
= 633 5
imp 634 89
all 635
imp 636 89
= 626 5
imp 638 89
all 639
imp 640 89
imp 637 641
imp 632 642
* 478 122
+ 644 340
s 645
+ 646 1
= 647 17
imp 648 89
all 649
imp 650 89
= 647 5
imp 652 89
all 653
imp 654 89
imp 103 655
imp 651 656
all 657
s 225
spec 120 659 274
spec 658 228 660
spec 643 225 661
+ 603 219
+ 663 1
= 664 613
imp 665 89
all 666
imp 667 89
= 606 663
imp 669 89
all 670
imp 671 89
+ 623 464
= 626 673
imp 674 89
all 675
imp 676 89
+ 673 1
= 678 5
imp 679 89
all 680
imp 681 89
imp 682 641
imp 677 683
+ 224 216
spec 658 685 660
spec 684 228 686
+ 603 216
+ 688 1
= 689 663
imp 690 89
all 691
imp 692 89
= 606 688
imp 694 89
all 695
imp 696 89
+ 623 219
= 626 698
imp 699 89
all 700
imp 701 89
+ 698 1
= 703 5
imp 704 89
all 705
imp 706 89
imp 707 641
imp 702 708
+ 224 239
spec 658 710 660
spec 709 685 711
= 659 710
= 605 1
imp 714 641
spec 105 659 274
spec 715 710 716
= 1 688
addS 224 107
law 719
refl 710
law 721
subst 718 710 659 720 722
mp 713 717 723
mp 697 712 724
+ 603 1
= 726 603
imp 727 89
all 728
imp 729 89
+ 623 1
= 731 623
imp 732 89
all 733
imp 734 89
+ 623 5
= 703 736
imp 737 89
all 738
imp 739 89
imp 578 740
imp 735 741
+ 644 1
= 743 644
imp 744 89
all 745
imp 746 89
+ 644 17
+ 748 1
+ 644 5
= 749 750
imp 751 89
all 752
imp 753 89
imp 103 754
imp 747 755
all 756
s 397
* 758 218
+ 759 1
= 760 107
imp 761 89
all 762
imp 763 89
+ 759 17
+ 765 1
= 766 130
imp 767 89
all 768
imp 769 89
imp 103 770
imp 764 771
all 772
all 773
spec 139 224 274
spec 774 224 775
spec 757 239 776
spec 742 216 777
spec 92 224 274
mp 730 778 779
mp 223 780 274
mp 693 725 781
mp 672 687 782
+ 612 1
= 784 613
imp 785 89
all 786
imp 787 89
= 664 612
imp 789 89
all 790
imp 791 89
= 678 627
imp 793 89
all 794
imp 795 89
+ 627 1
= 797 5
imp 798 89
all 799
imp 800 89
imp 801 682
imp 796 802
+ 644 478
+ 804 1
= 805 17
imp 806 89
all 807
imp 808 89
= 805 5
imp 810 89
all 811
imp 812 89
imp 103 813
imp 809 814
all 815
spec 120 685 274
spec 816 227 817
spec 803 228 818
* 219 154
+ 820 1
= 821 612
imp 822 89
all 823
imp 824 89
= 664 820
imp 826 89
all 827
imp 828 89
* 464 239
= 678 830
imp 831 89
all 832
imp 833 89
+ 830 1
= 835 5
imp 836 89
all 837
imp 838 89
imp 839 682
imp 834 840
* 216 6
spec 816 842 817
spec 841 227 843
= 685 842
= 663 1
imp 846 682
spec 105 685 274
spec 847 842 848
= 1 820
mulS 216 5
law 851
refl 842
law 853
subst 850 842 685 852 854
mp 845 849 855
mp 829 844 856
= 406 219
imp 858 89
all 859
imp 860 89
= 465 464
imp 862 89
all 863
imp 864 89
* 464 5
= 835 866
imp 867 89
all 868
imp 869 89
imp 549 870
imp 865 871
= 479 478
imp 873 89
all 874
imp 875 89
* 478 17
+ 877 1
* 478 5
= 878 879
imp 880 89
all 881
imp 882 89
imp 103 883
imp 876 884
all 885
+ 758 1
= 887 107
imp 888 89
all 889
imp 890 89
* 758 17
+ 892 1
= 893 143
imp 894 89
all 895
imp 896 89
imp 103 897
imp 891 898
all 899
all 900
spec 152 216 274
spec 901 216 902
spec 886 6 903
spec 872 1 904
spec 92 216 274
mp 861 905 906
mp 172 907 274
mp 825 857 908
mp 792 819 909
= 228 228
spec 786 17 274
refl 228
law 913
mp 911 912 914
intro 915
mp 788 910 916
mp 668 783 917
mp 622 662 918
= 228 225
= 613 1
imp 921 637
spec 105 228 274
spec 922 225 923
= 1 604
refl 225
law 926
subst 925 225 218 274 927
subst 921 218 225 928 274
mp 920 924 929
mp 618 919 930
mp 610 611 931
intro 932
imp 190 89
spec 214 1 274
spec 213 5 935
mp 934 936 274
mp 172 933 937
intro 938
dne 939
intro 940
intro 941
intro 942
gen 943
gen 944
gen 945
gen 946
gen 947
gen 948
mp 238 602 949
intro 950
= 1 5
imp 952 89
spec 196 1 274
spec 195 5 954
imp 116 89
= 8 107
imp 957 89
all 958
imp 959 89
imp 956 960
spec 192 5 274
spec 961 1 962
mp 186 963 274
mp 190 955 964
imp 262 116
spec 105 5 274
spec 966 1 967
refl 1
law 969
subst 952 1 5 274 970
mp 99 968 971
mp 103 274 972
intro 973
mp 953 965 974
intro 975
gen 976
gen 977
mp 215 951 978
intro 979
spec 184 1 274
= 0 1
imp 982 89
imp 206 983
spec 175 0 274
spec 984 1 985
mp 206 986 274
subst 952 1 0 274 970
mp 982 987 988
intro 989
mp 178 981 990
intro 991
gen 992
mp 208 980 993
intro 994
= 155 17
imp 996 89
all 997
imp 998 89
spec 167 5 274
= 240 17
imp 1001 89
all 1002
imp 1003 89
imp 103 549
imp 1004 1005
= 217 17
imp 1007 89
all 1008
imp 1009 89
imp 103 295
imp 1010 1011
all 1012
spec 120 6 274
spec 1013 1 1014
spec 1006 5 1015
imp 263 549
imp 116 1017
spec 196 5 274
spec 1018 1 1019
mp 103 1020 274
mp 173 1021 274
mp 172 1016 1022
mp 190 1023 274
mp 999 1000 1024
intro 1025
dne 1026
intro 1027
intro 1028
gen 1029
gen 1030
mp 201 995 1031
intro 1032
mp 178 981 274
= 217 107
imp 1035 89
all 1036
imp 1037 89
spec 1036 1 274
+ 216 5
= 1040 1
= 1 107
= 1 128
refl 130
law 1044
subst 1043 130 17 274 1045
refl 17
law 1047
subst 1042 17 130 1046 1048
= 1040 123
= 1 17
refl 5
law 1052
subst 1051 5 179 274 1053
+ 1 107
+ 51 1055
+ 107 179
+ 122 6
= 1 1058
= 1058 1
+ 107 202
+ 51 5
+ 122 1062
= 1063 1
+ 51 108
+ 122 5
+ 51 1066
= 1067 202
= 123 501
spec 15 107 274
spec 1069 1 1070
refl 1065
law 1072
subst 1068 108 1055 1071 1073
+ 122 202
+ 51 123
= 1075 1076
+ 218 8
+ 5 355
= 1078 1079
all 1080
spec 34 107 274
spec 1081 51 1082
spec 1077 1 1083
subst 1064 1065 1056 1074 1084
= 1058 123
= 6 1
+ 1 51
spec 15 1 274
spec 14 51 1089
+ 5 51
= 1 1091
= 1091 1
+ 1 0
s 1094
+ 5 0
s 1096
= 1097 179
add0 1
law 1099
refl 1095
law 1101
subst 1098 1094 1 1100 1102
addS 1 0
law 1104
subst 1093 1095 179 1103 1105
refl 1088
law 1107
subst 1092 1088 179 1106 1108
subst 1087 1088 202 1090 1109
refl 1057
law 1111
subst 1086 179 202 1110 1112
subst 1060 1061 1056 1085 1113
subst 1059 1057 1056 1114 1112
+ 51 107
+ 1116 1
+ 51 122
+ 1118 5
= 1119 1
+ 1118 1
= 1121 1076
+ 1062 1
+ 51 8
= 1123 1124
all 1125
spec 23 51 274
spec 1126 107 1127
spec 1122 1 1128
subst 1120 1065 1056 1074 1129
= 1040 13
= 216 1
+ 107 51
spec 1069 51 1070
+ 122 51
= 1 1135
= 1135 1
+ 107 0
s 1138
+ 122 0
s 1140
= 1141 179
add0 107
law 1143
refl 1139
law 1145
subst 1142 1138 107 1144 1146
addS 107 0
law 1148
subst 1137 1139 239 1147 1149
refl 1133
law 1151
subst 1136 1133 239 1150 1152
subst 1132 1133 1116 1134 1153
refl 240
law 1155
subst 1131 239 1116 1154 1156
subst 1041 1117 1056 1130 1157
subst 1041 1056 1057 1115 1158
subst 1050 179 5 1054 1159
subst 1041 130 17 1049 1160
mp 1001 1039 1161
intro 1162
mp 1038 274 1163
intro 1164
gen 1165
mp 182 1034 1166
intro 1167
dne 1168
mp 1004 274 1169
intro 1170
= 107 1
= 107 108
= 1 1138
+ 17 0
add0 17
law 1176
refl 1175
law 1178
subst 1174 1175 17 1177 1179
subst 1173 0 1 988 1180
subst 1172 25 5 274 1181
mp 37 274 1182
intro 1183
dne 1184
mp 1004 274 1185
intro 1186
mp 178 1171 1187
intro 1188
dne 1189
mp 1004 274 1190
intro 1191
gen 1192
mp 102 274 1193
intro 1194
dne 1195
intro 1196
intro 1197
gen 1198
gen 1199
mp 197 1033 1200
intro 1201
imp 172 89
= 8 154
imp 1204 89
all 1205
imp 1206 89
imp 1203 1207
all 1208
imp 192 1209
all 1210
imp 97 89
= 8 0
imp 1213 89
all 1214
imp 1215 89
imp 1212 1216
all 1217
ind 192
spec 97 1 274
mp 97 274 1220
intro 1221
dne 1222
intro 1223
gen 1224
mp 1218 1219 1225
= 25 239
imp 1227 89
all 1228
imp 1229 89
= 8 216
imp 1231 89
all 1232
imp 1233 89
spec 161 1 274
spec 160 17 1235
= 123 5
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1241 387
spec 1242 1 274
imp 1240 337
spec 161 17 274
spec 1244 1 1245
mp 116 1246 274
subst 295 179 5 1054 1247
mp 1004 274 1248
intro 1249
mp 956 1243 1250
mp 960 1236 1251
subst 1234 179 5 1054 1252
mp 1230 274 1253
intro 1254
gen 1255
mp 182 1034 1256
intro 1257
dne 1258
mp 1207 274 1259
intro 1260
= 8 239
imp 1262 89
all 1263
imp 1264 89
spec 97 6 274
subst 1265 0 1 988 1266
mp 1207 274 1267
intro 1268
mp 178 1261 1269
intro 1270
dne 1271
intro 1272
gen 1273
intro 1274
gen 1275
mp 1211 1226 1276
mp 193 1202 1277
intro 1278
= 179 0
imp 1280 89
= 6 179
imp 1282 89
all 1283
imp 1284 89
imp 1281 1285
imp 184 1286
all 1287
= 0 0
imp 1289 89
= 0 179
imp 1291 89
all 1292
imp 1293 89
imp 1290 1294
ind 184
refl 0
law 1297
mp 1289 274 1298
intro 1299
dne 1300
intro 1301
mp 1295 1296 1302
= 179 179
spec 1283 1 274
refl 179
law 1306
mp 1304 1305 1307
intro 1308
intro 1309
intro 1310
gen 1311
mp 1288 1303 1312
mp 185 1279 1313
intro 1314
mp 172 1016 274
spec 105 1 274
spec 104 5 1317
subst 1051 5 1 274 1053
mp 952 1318 1319
mp 190 1316 1320
mp 999 1000 1321
intro 1322
intro 1323
gen 1324
gen 1325
mp 176 1315 1326
intro 1327
nz 1
law 1329
+ 5 179
= 1331 1096
+ 1 6
= 1333 1094
= 6 0
imp 1334 1335
+ 1 154
= 1337 13
= 154 5
imp 1338 1339
all 1340
spec 46 179 274
spec 1341 0 1342
spec 1336 5 1343
+ 17 6
= 1345 1
+ 154 5
= 1347 1
= 1 1175
add0 5
law 1350
refl 1096
law 1352
subst 1349 1096 5 1351 1353
subst 1348 5 1096 1354 274
+ 51 13
= 1 1347
+ 51 17
+ 1358 5
= 1359 1
+ 51 18
= 1361 202
= 25 42
spec 15 5 274
spec 1363 1 1364
refl 1124
law 1366
subst 1362 8 13 1365 1367
+ 1358 1
+ 51 25
= 1369 1370
spec 1126 5 1127
spec 1371 1 1372
subst 1360 1124 1356 1368 1373
= 1347 13
= 154 1
spec 1363 51 1364
+ 17 51
= 1 1378
= 1378 1
s 1175
= 1381 179
refl 1097
law 1383
subst 1382 1096 5 1351 1384
addS 5 0
law 1386
subst 1380 1097 6 1385 1387
refl 1091
law 1389
subst 1379 1091 6 1388 1390
subst 1376 1091 1062 1377 1391
refl 7
law 1393
subst 1375 6 1062 1392 1394
subst 1348 1123 1356 1374 1395
subst 1357 7 1356 1396 1394
+ 5 202
+ 17 1062
= 1399 1
+ 17 202
= 1401 1370
+ 107 8
+ 5 108
= 1403 1404
all 1405
spec 34 5 274
spec 1406 51 1407
spec 1402 1 1408
subst 1400 1124 1356 1368 1409
= 1345 25
refl 1331
law 1412
subst 1411 179 202 1110 1413
subst 1346 1398 1356 1410 1414
subst 1346 1356 7 1397 1415
subst 1346 7 1096 1355 1416
mp 1332 1344 1417
mp 1280 1330 1418
mp 89 274 1419
intro 1420
gen 1421
mp 165 274 1422
intro 1423
dne 1424
intro 1425
gen 1426
mp 168 1328 1427
intro 1428
spec 375 1 274
+ 239 5
= 1431 179
= 1 130
refl 25
law 1434
subst 1433 25 5 274 1435
subst 1051 5 25 1436 1053
= 1431 1
+ 51 42
s 25
s 130
= 1 1441
= 1441 1
+ 42 51
+ 5 107
+ 1445 51
= 1446 1
+ 1 1358
= 1398 1124
spec 34 1 274
spec 33 51 1450
spec 1449 17 1451
+ 1 1378
+ 5 1133
= 1454 8
= 108 1055
spec 15 17 274
spec 1456 51 1457
refl 1453
law 1459
subst 1455 1378 1358 1458 1460
+ 1445 1
= 1462 1404
spec 23 1 274
spec 22 17 1464
spec 1463 51 1465
subst 1447 1453 1448 1461 1466
subst 1447 1448 1439 1452 1467
s 42
= 1 1446
+ 42 0
s 1471
+ 1445 0
s 1473
= 1474 179
add0 42
law 1476
refl 1472
law 1478
subst 1475 1471 42 1477 1479
addS 42 0
law 1481
subst 1447 1472 1469 1480 1482
refl 1444
law 1484
subst 1470 1444 1469 1483 1485
= 1441 179
spec 1456 1 1457
refl 1440
law 1489
subst 1487 25 42 1488 1490
subst 1443 1469 1444 1486 1491
subst 1443 1444 1439 1468 1492
subst 1442 1440 1439 1493 1490
+ 1116 5
= 1495 1
+ 51 130
= 1497 202
refl 1370
law 1499
subst 1498 25 42 1488 1500
= 1117 1065
spec 1126 17 1127
spec 1502 1 1503
subst 1496 1370 1439 1501 1504
= 1431 13
= 239 1
= 1 1133
= 1133 1
= 1139 179
refl 1381
law 1511
subst 1510 1175 17 1177 1512
addS 17 0
law 1514
subst 1509 1381 154 1513 1515
refl 1378
law 1517
subst 1508 1378 154 1516 1518
subst 1507 1378 1358 1458 1519
refl 155
law 1521
subst 1506 154 1358 1520 1522
subst 1438 1369 1439 1505 1523
subst 1438 1439 1440 1494 1524
subst 1432 25 5 1437 1525
mp 156 1430 1526
intro 1527
mp 377 274 1528
intro 1529
gen 1530
mp 102 274 1531
intro 1532
dne 1533
intro 1534
gen 1535
gen 1536
mp 162 1429 1537
intro 1538
* 218 107
+ 1540 1
= 1541 141
imp 1542 89
all 1543
imp 1544 89
* 340 122
+ 1546 1
= 1547 1540
imp 1548 89
all 1549
imp 1550 89
* 5 107
* 122 1
+ 1552 1553
+ 1540 1554
= 1555 141
spec 1549 1554 274
* 17 122
+ 1558 64
+ 1546 1559
= 1560 550
+ 218 5
+ 340 17
= 1 1563
refl 1562
law 1565
subst 1564 1562 122 274 1566
subst 515 122 1562 1567 517
* 1563 5
+ 1558 1569
+ 1546 1570
* 1563 1
= 1571 1572
= 1 1066
refl 108
law 1575
subst 1574 108 17 274 1576
subst 1042 17 108 1577 1048
= 1571 1
* 107 218
+ 1552 1580
+ 579 1581
+ 64 1582
* 1562 108
* 1563 1066
= 1 1585
= 1585 1
+ 5 218
* 1588 1055
+ 17 340
+ 5 122
* 1590 1591
= 1592 1
+ 64 1552
+ 579 1580
+ 1594 1595
* 5 17
+ 1597 1558
* 5 340
* 122 340
+ 1599 1600
+ 1598 1601
= 1602 1
+ 1552 1595
+ 64 1604
+ 1558 1601
+ 1597 1606
+ 1597 1
= 1607 1608
+ 1599 1
+ 1558 1610
+ 1558 1
+ 1599 1612
= 1611 1613
+ 1580 8
+ 1580 1
+ 5 1616
= 1615 1617
all 1618
spec 34 1552 274
spec 1619 579 1620
spec 1614 1580 1621
refl 1605
law 1623
subst 1609 1604 1582 1622 1624
+ 1598 1
+ 1597 1612
= 1626 1627
* 17 107
+ 1629 5
+ 1630 1
+ 1629 8
= 1631 1632
all 1633
spec 23 64 274
spec 1634 1552 1635
spec 1628 1595 1636
subst 1603 1605 1583 1625 1637
* 5 1055
* 218 1055
+ 1639 1640
* 17 1591
* 340 1591
+ 1642 1643
= 1644 1
+ 1594 1640
+ 1598 1643
= 1647 1626
= 1643 1
* 218 1
+ 1650 1540
* 340 5
+ 1652 1546
= 1653 1
+ 579 1540
+ 1599 1546
= 1656 1610
* 340 1
* 1 340
= 1658 1659
spec 66 218 274
spec 1660 107 1661
refl 1655
law 1663
subst 1657 1540 1580 1662 1664
+ 1 1546
= 1653 1666
spec 1660 1 1661
refl 1651
law 1669
subst 1667 1650 579 1668 1670
subst 1654 1655 1595 1665 1671
* 340 8
+ 1652 1658
= 1673 1674
* 380 8
* 380 5
* 380 1
+ 1677 1678
= 1676 1679
all 1680
spec 74 218 274
spec 1681 1 1682
spec 1675 107 1683
subst 1649 1651 1595 1672 1684
refl 1646
law 1686
subst 1648 1640 1595 1685 1687
+ 1 1643
= 1644 1689
= 1642 1
+ 59 1552
+ 69 1558
+ 1 1558
= 1693 1694
* 1 17
= 70 1696
spec 66 5 274
spec 1697 1 1698
refl 1692
law 1700
subst 1695 59 64 1699 1701
* 107 8
* 107 1
+ 143 1704
= 1703 1705
all 1706
spec 74 5 274
spec 1707 1 1708
spec 72 107 1709
subst 1691 1692 1594 1702 1710
refl 1641
law 1712
subst 1690 1639 1594 1711 1713
subst 1645 1646 1596 1688 1714
* 1590 1
+ 70 1658
= 1716 1717
* 130 1
+ 1704 59
= 1719 1720
all 1721
spec 80 5 274
spec 1722 218 1723
spec 1718 1055 1724
subst 1593 1641 1596 1715 1725
subst 1593 1596 1583 1638 1726
* 1588 108
* 1590 1066
= 1729 1716
refl 1728
law 1731
subst 1730 108 1055 1071 1732
* 1 1066
= 1585 1734
+ 1 340
= 360 1736
spec 15 218 274
spec 1737 5 1738
refl 1584
law 1740
subst 1735 1562 1588 1739 1741
subst 1587 1728 1589 1733 1742
subst 1587 1589 1583 1727 1743
subst 1586 1584 1583 1744 1741
+ 579 1552
+ 64 1746
+ 1580 1747
+ 1599 1558
+ 1597 1749
+ 1600 1750
= 1751 1
+ 1580 1746
+ 64 1753
+ 1600 1749
+ 1597 1755
= 1756 1608
= 1755 1
+ 1580 1552
+ 579 1759
+ 1600 1558
+ 1599 1761
= 1762 1610
+ 1600 1
+ 1 1600
= 1764 1765
spec 15 1580 274
spec 1766 1552 1767
refl 1760
law 1769
subst 1763 1759 1581 1768 1770
+ 1600 1610
+ 1599 1764
= 1772 1773
* 218 380
+ 1775 8
+ 1775 1
+ 5 1777
= 1776 1778
all 1779
spec 34 1580 274
spec 1780 579 1781
spec 1774 1552 1782
subst 1758 1760 1582 1771 1783
refl 1754
law 1785
subst 1757 1753 1582 1784 1786
+ 1600 1608
+ 1597 1764
= 1788 1789
spec 1780 64 1781
spec 1790 1746 1791
subst 1752 1754 1583 1787 1792
* 1562 1
+ 1552 1794
+ 1580 1795
+ 1600 1570
= 1797 1764
= 1570 1
+ 64 579
+ 1552 1800
+ 1597 1599
+ 1558 1802
= 1803 1
+ 1552 579
+ 64 1805
+ 1558 1599
+ 1597 1807
= 1808 1608
= 1612 1694
spec 15 1552 274
spec 1810 579 1811
refl 1806
law 1813
subst 1809 1805 1746 1812 1814
+ 1558 1608
= 1816 1627
spec 1619 64 1620
spec 1817 579 1818
subst 1804 1806 1747 1815 1819
= 1570 1612
= 1569 1
* 1588 1
* 1590 5
= 1824 1
+ 59 1650
+ 69 1652
= 1827 1
+ 64 1650
+ 1597 1652
= 1830 1608
refl 1829
law 1832
subst 1831 1650 579 1668 1833
+ 1 1652
= 1827 1835
refl 1826
law 1837
subst 1836 59 64 1699 1838
subst 1828 1829 1800 1834 1839
spec 1718 1 1724
subst 1825 1826 1800 1840 1841
= 1569 64
refl 1794
law 1844
subst 1843 1562 1588 1739 1845
subst 1822 1823 1800 1842 1846
refl 1795
law 1848
subst 1821 1794 1800 1847 1849
subst 1799 1801 1747 1820 1850
refl 1796
law 1852
subst 1798 1795 1747 1851 1853
+ 1 1570
= 1571 1855
+ 1540 1795
refl 1857
law 1858
subst 1856 1540 1580 1662 1859
subst 1579 1796 1748 1854 1860
subst 1579 1748 1583 1793 1861
subst 1579 1583 1584 1745 1862
subst 1573 108 17 1578 1863
subst 1561 1562 122 1568 1864
mp 1556 1557 1865
intro 1866
mp 1551 274 1867
intro 1868
gen 1869
mp 111 274 1870
intro 1871
dne 1872
mp 1545 274 1873
intro 1874
gen 1875
mp 126 274 1876
intro 1877
dne 1878
intro 1879
intro 1880
gen 1881
gen 1882
gen 1883
gen 1884
mp 153 1539 1885
intro 1886
+ 218 107
+ 1888 1
= 1889 128
imp 1890 89
all 1891
imp 1892 89
+ 340 122
+ 1894 1
= 1895 1888
imp 1896 89
all 1897
imp 1898 89
+ 1888 8
= 1900 128
spec 1897 8 274
+ 1894 18
= 1903 1055
+ 1563 1
= 1903 1905
= 1903 1
+ 107 218
+ 5 1908
+ 1 1909
+ 1562 108
+ 1563 1066
= 1 1912
= 1912 1
+ 1588 1055
+ 1590 1591
= 1916 1
+ 1 1908
+ 5 1918
spec 1406 1 1407
spec 32 1908 1920
+ 218 1055
+ 5 1922
+ 340 1591
+ 17 1924
= 1925 25
= 1924 1
+ 1 1888
+ 5 1894
= 1929 8
spec 1737 107 1738
refl 1928
law 1932
subst 1930 1888 1908 1931 1933
+ 340 8
+ 5 360
= 1935 1936
+ 380 8
+ 380 1
+ 5 1939
= 1938 1940
all 1941
spec 34 218 274
spec 1942 1 1943
spec 1937 107 1944
subst 1927 1928 1918 1934 1945
refl 1923
law 1947
subst 1926 1922 1918 1946 1948
+ 1590 1
+ 17 360
= 1950 1951
+ 130 1
= 1953 1403
all 1954
spec 23 5 274
spec 1955 218 1956
spec 1952 1055 1957
subst 1917 1923 1919 1949 1958
subst 1917 1919 1910 1921 1959
+ 1588 108
+ 1590 1066
= 1962 1950
refl 1961
law 1964
subst 1963 108 1055 1071 1965
+ 1 1066
= 1912 1967
refl 1911
law 1969
subst 1968 1562 1588 1739 1970
subst 1914 1961 1915 1966 1971
subst 1914 1915 1910 1960 1972
subst 1913 1911 1910 1973 1970
+ 1908 13
+ 122 340
+ 5 17
+ 1976 1977
= 1978 1
+ 1 1588
+ 107 1980
+ 5 1590
+ 122 1982
= 1983 1
+ 107 1588
+ 1 1985
+ 122 1590
+ 5 1987
= 1988 8
+ 122 25
+ 17 123
= 1990 1991
spec 1081 5 1082
spec 1992 218 1993
refl 1986
law 1995
subst 1989 1985 1909 1994 1996
+ 122 8
+ 5 123
= 1998 1999
spec 1081 1 1082
spec 2000 1588 2001
subst 1984 1986 1910 1997 2002
+ 218 13
+ 107 2004
+ 340 1977
+ 122 2006
= 2007 123
= 2006 1
+ 1 1562
+ 5 1563
= 2011 8
refl 2010
law 2013
subst 2012 1562 1588 1739 2014
spec 1937 5 1944
subst 2009 2010 1980 2015 2016
refl 2005
law 2018
subst 2008 2004 1980 2017 2019
+ 1976 1
+ 122 360
= 2021 2022
+ 1562 1
= 2024 1078
all 2025
spec 23 107 274
spec 2026 218 2027
spec 2023 13 2028
subst 1979 2005 1981 2020 2029
subst 1979 1981 1910 2003 2030
+ 1908 8
+ 1976 18
= 2033 2021
refl 2032
law 2035
subst 2034 8 13 1365 2036
+ 1 18
= 1903 2038
refl 1900
law 2040
subst 2039 1888 1908 1931 2041
subst 1907 2032 1975 2037 2042
subst 1907 1975 1910 2031 2043
subst 1907 1910 1911 1974 2044
subst 1906 108 17 1578 2045
subst 1904 1562 122 1568 2046
mp 1901 1902 2047
intro 2048
mp 1899 274 2049
intro 2050
gen 2051
mp 111 274 2052
intro 2053
dne 2054
mp 1893 274 2055
intro 2056
gen 2057
mp 126 274 2058
intro 2059
dne 2060
intro 2061
intro 2062
gen 2063
gen 2064
gen 2065
gen 2066
mp 140 1887 2067
intro 2068
= 123 17
imp 2070 89
all 2071
imp 2072 89
= 1998 17
spec 357 8 274
+ 218 18
= 2076 1
= 2076 13
= 1 122
+ 218 17
= 1 2080
refl 1066
law 2082
subst 2081 1066 107 274 2083
refl 107
law 2085
subst 2079 107 1066 2084 2086
+ 1 1591
+ 1066 1
+ 2080 5
= 1 2090
= 2090 1
+ 1591 1
+ 17 218
+ 2094 5
= 2095 1
+ 5 501
spec 32 122 1920
+ 17 1562
= 2099 25
= 355 504
spec 15 122 274
spec 2101 1 2102
refl 1999
law 2104
subst 2100 123 501 2103 2105
+ 2094 1
+ 17 355
= 2107 2108
spec 1955 122 1956
spec 2109 1 2110
subst 2096 1999 2097 2106 2111
subst 2096 2097 2088 2098 2112
= 2090 13
spec 2101 5 2102
refl 2089
law 2116
subst 2114 1066 1591 2115 2117
subst 2092 2093 2088 2113 2118
subst 2091 2089 2088 2119 2117
+ 122 13
+ 218 1977
= 2122 1
+ 5 2080
= 2124 8
refl 1967
law 2126
subst 2125 1066 1591 2115 2127
all 1937
spec 34 122 274
spec 2129 1 2130
spec 1080 5 2131
subst 2123 1967 2088 2128 2132
= 2076 355
refl 1998
law 2135
subst 2134 8 13 1365 2136
subst 2077 2121 2088 2133 2137
subst 2077 2088 2089 2120 2138
subst 2078 1066 107 2087 2139
subst 2077 108 17 1578 2140
mp 2074 2075 2141
intro 2142
mp 359 274 2143
intro 2144
gen 2145
mp 111 274 2146
intro 2147
dne 2148
mp 2073 274 2149
intro 2150
gen 2151
mp 111 274 2152
intro 2153
dne 2154
intro 2155
intro 2156
gen 2157
gen 2158
gen 2159
mp 121 2069 2160
intro 2161
= 1096 1
spec 101 0 274
= 1175 1
subst 2165 5 1 274 1351
mp 2163 2164 2166
intro 2167
intro 2168
gen 2169
gen 2170
mp 106 2162 2171
intro 2172
spec 95 1 274
spec 3 1 274
mp 3 2174 2175
intro 2176
gen 2177
mp 98 2173 2178
intro 2179
= 1094 1
spec 90 0 274
mp 2181 2182 1100
intro 2183
gen 2184
mp 93 2180 2185
intro 2186
* 69 179
* 5 179
* 17 2189
= 2188 2190
imp 84 2191
all 2192
* 59 0
* 1 0
* 5 2195
= 2194 2196
ind 84
* 69 0
= 2199 1
* 5 0
* 17 0
= 2202 70
= 1 2201
mul0 1
law 2205
refl 2195
law 2207
subst 2204 2195 0 2206 2208
refl 2201
law 2210
subst 2203 0 2195 2209 2211
= 1 2202
mul0 5
law 2214
subst 2213 2201 0 2215 2211
subst 982 2201 2196 2212 2216
mul0 59
law 2218
subst 2200 0 2196 2217 2219
mp 2197 2198 2220
* 107 17
* 2222 6
= 2223 1
+ 82 69
* 2222 5
+ 2226 2222
= 2227 1
+ 83 69
* 107 69
+ 2230 2222
= 2231 1
+ 59 5
* 17 2233
+ 69 17
* 107 2235
= 2236 1704
* 17 6
= 1 2238
mulS 5 1
law 2240
refl 2189
law 2242
subst 2239 2189 2233 2241 2243
refl 2234
law 2245
subst 2237 2233 2189 2244 2246
= 1 2236
+ 69 1
* 107 2249
+ 2230 1704
= 2250 2251
* 122 8
+ 255 1553
= 2253 2254
all 2255
spec 74 17 274
spec 2256 59 2257
spec 2252 5 2258
subst 2248 2234 2229 2259 2246
subst 2232 2234 2190 2247 2260
+ 1 2222
= 2227 2262
refl 2225
law 2264
subst 2263 82 83 274 2265
subst 2228 2229 2190 2261 2266
mulS 69 1
law 2268
subst 2224 2225 2190 2267 2269
intro 2270
gen 2271
mp 2193 2221 2272
gen 2273
gen 2274
mp 87 2187 2275
intro 2276
+ 107 17
* 2278 5
= 2279 1
* 1 18
* 5 2278
= 2282 1
+ 1696 64
+ 1552 1597
= 2285 1
+ 70 64
+ 143 1597
+ 143 1
= 2288 2289
spec 66 1 274
spec 65 5 2291
refl 2287
law 2293
subst 2290 64 59 2292 2294
+ 1 1597
= 2285 2296
spec 65 17 2291
refl 2284
law 2299
subst 2297 1696 70 2298 2300
subst 2286 2287 77 2295 2301
* 5 108
+ 1552 59
= 2303 2304
spec 74 1 274
spec 73 17 2306
spec 2305 5 2307
subst 2283 2284 77 2302 2308
* 2278 1
* 1 2278
= 2310 2311
spec 66 18 274
spec 2312 1 2313
subst 2280 2281 77 2309 2314
gen 2315
gen 2316
gen 2317
mp 81 2277 2318
intro 2319
* 17 1331
* 17 179
+ 69 2322
= 2321 2323
imp 72 2324
all 2325
* 5 1094
+ 59 2201
= 2327 2328
ind 72
* 17 1096
= 2331 1
= 69 1
+ 59 0
+ 69 0
= 2335 2249
refl 2334
law 2337
subst 2336 0 2201 2216 2338
= 1 2335
add0 59
law 2341
subst 2340 2334 59 2342 2338
subst 2333 2334 2328 2339 2343
= 2331 70
refl 2327
law 2346
subst 2345 1094 1 1100 2347
subst 2332 59 2328 2344 2348
mp 2329 2330 2349
* 107 1345
= 2351 1
* 17 9
s 18
* 107 2354
= 2355 1
+ 68 17
* 107 18
+ 2358 107
= 2359 1
+ 71 17
+ 2222 143
+ 2362 107
= 2363 1
+ 70 17
+ 69 2365
+ 143 107
+ 2222 2367
+ 2222 1
= 2368 2369
* 107 6
= 1 2371
mulS 17 1
law 2373
refl 2322
law 2375
subst 2372 2322 2365 2374 2376
refl 2366
law 2378
subst 2370 2365 2322 2377 2379
+ 2362 1
+ 2222 2289
= 2381 2382
+ 245 5
+ 2384 1
+ 245 8
= 2385 2386
all 2387
spec 23 69 274
spec 2388 70 2389
spec 2383 17 2390
subst 2364 2366 2323 2380 2391
= 2359 1055
refl 2357
law 2394
subst 2393 68 71 274 2395
subst 2360 2361 2323 2392 2396
mulS 17 8
law 2398
subst 2356 2357 2323 2397 2399
= 2351 1704
addS 5 1
law 2402
refl 2321
law 2404
subst 2401 1331 9 2403 2405
subst 2352 2353 2323 2400 2406
intro 2407
gen 2408
mp 2326 2350 2409
gen 2410
gen 2411
mp 75 2320 2412
intro 2413
* 179 5
= 2189 2415
imp 65 2416
all 2417
= 2195 48
ind 65
= 2201 1
* 0 5
= 1 2422
spec 49 1 274
refl 48
law 2425
subst 2423 48 0 2424 2426
subst 2421 0 48 2427 2206
mp 2419 2420 2428
= 2238 1
= 2235 1
+ 64 5
* 6 17
= 1 2433
spec 62 1 274
spec 61 5 2435
refl 2415
law 2437
subst 2434 2415 2432 2436 2438
= 2235 42
refl 2233
law 2441
subst 2440 59 64 274 2442
subst 2431 2432 2415 2439 2443
subst 2430 2233 2415 2444 2241
intro 2445
gen 2446
mp 2418 2429 2447
gen 2448
mp 67 2414 2449
intro 2450
* 6 179
+ 2189 179
= 2452 2453
imp 61 2454
all 2455
* 179 0
+ 2195 0
= 2457 2458
ind 61
* 6 0
= 2461 1
+ 2201 0
= 1 2463
add0 2195
law 2465
refl 2458
law 2467
subst 2464 2458 2195 2466 2468
subst 982 2195 2458 2469 2209
mul0 179
law 2471
subst 2462 0 2458 2470 2472
mp 2459 2460 2473
* 154 6
= 2475 1
+ 58 6
+ 395 154
= 2478 1
+ 60 6
+ 69 5
+ 2481 154
= 2482 1
+ 60 5
s 2484
+ 2481 17
s 2486
= 2487 1
+ 2233 1
s 2489
+ 2235 5
s 2491
= 2492 1
+ 2233 179
+ 2235 6
= 2495 1333
refl 2494
law 2497
subst 2496 2233 2189 2244 2498
= 1 2495
addS 2233 1
law 2501
subst 2500 2494 2490 2502 2498
subst 2493 2494 2453 2499 2503
= 2487 179
+ 2481 1
+ 2249 5
= 2506 2507
+ 2222 5
+ 2509 1
+ 2369 5
= 2510 2511
all 2512
spec 29 59 274
spec 2513 1 2514
spec 2508 5 2515
refl 2485
law 2517
subst 2505 2484 2489 2516 2518
subst 2488 2490 2453 2504 2519
addS 60 5
law 2521
subst 2483 2485 2453 2520 2522
= 2478 1337
refl 2477
law 2525
subst 2524 58 60 274 2526
subst 2479 2480 2453 2523 2527
mulS 6 1
law 2529
subst 2476 2477 2453 2528 2530
intro 2531
gen 2532
mp 2456 2474 2533
gen 2534
mp 63 2451 2535
intro 2536
* 51 179
= 2538 179
imp 56 2539
all 2540
* 51 0
= 2542 0
ind 56
mul0 51
law 2545
mp 2543 2544 2546
* 51 6
= 2548 1
+ 55 51
* 51 5
+ 2551 51
= 2552 1
+ 55 0
s 2554
+ 2551 0
s 2556
= 2557 1
s 55
s 2551
= 2560 179
refl 2559
law 2562
subst 2561 55 1 274 2563
= 2557 179
add0 55
law 2566
refl 2555
law 2568
subst 2565 2554 55 2567 2569
subst 2558 2559 179 2564 2570
addS 55 0
law 2572
subst 2553 2555 179 2571 2573
mulS 51 1
law 2575
subst 2549 2550 179 2574 2576
intro 2577
gen 2578
mp 2541 2547 2579
mp 57 2537 2580
intro 2581
* 5 51
= 2583 1
+ 2195 1
+ 2201 5
= 2586 1
= 2586 13
refl 2585
law 2589
subst 2588 2195 0 2206 2590
subst 2587 2 1 2175 2591
mulS 1 0
law 2593
subst 2584 2585 1 2592 2594
gen 2595
mp 54 2582 2596
intro 2597
* 0 179
= 2599 0
imp 49 2600
all 2601
* 0 0
= 2603 0
ind 49
mul0 0
law 2606
mp 2604 2605 2607
* 0 6
= 2609 1
+ 48 0
+ 2422 0
= 2612 1
add0 48
law 2614
subst 2613 48 0 274 2615
mulS 0 1
law 2617
subst 2610 2611 0 2616 2618
intro 2619
gen 2620
mp 2602 2608 2621
mp 50 2598 2622
intro 2623
= 108 25
= 107 17
imp 2625 2626
= 123 8
= 122 5
imp 2628 2629
all 2630
spec 40 17 274
spec 2631 5 2632
spec 2627 1 2633
= 130 1
= 1445 1
spec 14 5 1089
subst 2636 13 8 2637 274
subst 2635 42 8 2638 1488
mp 36 2634 2639
intro 2640
gen 2641
gen 2642
gen 2643
mp 47 2624 2644
intro 2645
+ 17 179
= 2647 1331
imp 2648 37
imp 38 2649
all 2650
= 1096 1094
imp 2652 99
ind 38
subst 2165 1094 1 1100 274
subst 262 1096 1 2655 1354
intro 2656
mp 2653 2654 2657
= 1440 9
inj 25 8
law 2660
+ 107 6
= 2662 1
subst 2663 1331 9 2403 274
= 1 2662
addS 17 1
law 2666
refl 2647
law 2668
subst 2665 2647 1440 2667 2669
subst 1443 2647 9 2664 2670
mp 2659 2661 2671
mp 36 274 2672
intro 2673
intro 2674
gen 2675
mp 2651 2658 2676
gen 2677
gen 2678
mp 41 2646 2679
intro 2680
+ 107 18
= 2682 1
+ 2278 5
= 2684 1
+ 1977 1
+ 17 107
+ 2687 1
+ 17 108
= 2688 2689
spec 1955 17 1956
spec 2690 1 2691
= 2684 13
spec 1456 5 1457
refl 19
law 2695
subst 2693 18 1977 2694 2696
subst 2685 2686 31 2692 2697
= 1 2684
+ 2278 1
+ 107 25
= 2700 2701
= 2089 1998
all 2703
spec 23 17 274
spec 2704 5 2705
spec 2702 1 2706
subst 2699 19 20 2707 2696
subst 2683 19 31 2698 2708
gen 2709
gen 2710
gen 2711
mp 35 2681 2712
intro 2713
+ 17 13
+ 130 17
= 1 2716
spec 2704 1 2705
spec 1954 5 2718
refl 26
law 2720
subst 2717 26 2715 2719 2721
= 2682 108
refl 20
law 2724
subst 2723 8 13 1365 2725
subst 2683 2715 26 2722 2726
subst 2685 20 26 2727 2707
gen 2728
gen 2729
gen 2730
mp 30 2714 2731
intro 2732
+ 18 179
+ 17 1331
= 2734 2735
imp 21 2736
all 2737
+ 8 0
+ 5 1094
= 2739 2740
ind 21
+ 18 0
= 2743 1
= 18 25
= 1 1096
refl 1094
law 2747
subst 2746 1094 1 1100 2748
refl 8
law 2750
subst 2745 1 1094 2749 2751
add0 8
law 2753
subst 2744 8 2740 2752 2754
mp 2741 2742 2755
+ 2278 6
= 2757 1
s 19
s 2684
= 2760 1
s 20
s 2682
= 2763 1
+ 17 9
+ 107 2354
= 2766 108
= 1 1345
subst 2768 1331 9 2403 1413
refl 2765
law 2770
subst 2767 9 1331 2769 2771
= 1 2766
addS 17 8
law 2774
subst 2773 2765 2762 2775 2771
subst 2764 2765 2735 2772 2776
= 2760 179
refl 2759
law 2779
subst 2778 19 20 274 2780
subst 2761 2762 2735 2777 2781
addS 18 1
law 2783
subst 2758 2759 2735 2782 2784
intro 2785
gen 2786
mp 2738 2756 2787
gen 2788
gen 2789
mp 24 2733 2790
intro 2791
+ 179 5
= 1331 2793
imp 14 2794
all 2795
= 1094 2
ind 14
+ 0 5
= 1 2799
refl 2
law 2801
subst 2800 2 1 2175 2802
subst 2163 1 2 2803 1100
mp 2797 2798 2804
= 2354 1
s 13
+ 6 17
= 1 2808
spec 11 1 274
spec 10 5 2810
refl 2793
law 2812
subst 2809 2793 2807 2811 2813
= 2354 179
refl 9
law 2816
subst 2815 8 13 274 2817
subst 2806 2807 2793 2814 2818
subst 1346 9 2793 2819 2403
intro 2820
gen 2821
mp 2796 2805 2822
gen 2823
mp 16 2792 2824
intro 2825
+ 6 179
s 1331
= 2827 2828
imp 10 2829
all 2830
+ 179 0
= 2832 1095
ind 10
+ 6 0
= 2835 1
subst 1282 1 1094 2749 1307
add0 179
law 2838
subst 2836 179 1095 2837 2839
mp 2833 2834 2840
+ 154 6
= 2842 1
s 7
s 1347
= 2845 1
s 9
s 2354
= 2848 179
refl 2847
law 2850
subst 2849 9 1331 2769 2851
= 2845 179
refl 2844
law 2854
subst 2853 7 9 274 2855
subst 2846 2847 2828 2852 2856
addS 6 1
law 2858
subst 2843 2844 2828 2857 2859
intro 2860
gen 2861
mp 2831 2841 2862
gen 2863
mp 12 2826 2864
intro 2865
+ 0 179
= 2867 179
imp 3 2868
all 2869
+ 0 0
= 2871 0
ind 3
add0 0
law 2874
mp 2872 2873 2875
+ 0 6
= 2877 1
s 2
s 2799
= 2880 179
refl 2879
law 2882
subst 2881 2 1 274 2883
addS 0 1
law 2885
subst 2878 2879 179 2884 2886
intro 2887
gen 2888
mp 2870 2876 2889
mp 4 2866 2890"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n0) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n0)) → ((n2 = n4) ∧ (n3 = n5)))))))))) :=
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
