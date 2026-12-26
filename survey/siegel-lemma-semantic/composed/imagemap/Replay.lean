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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
= 3 10
imp 11 6
all 12
imp 13 6
z
s 15
+ 16 2
v n5
* 16 18
s 19
= 17 20
imp 21 6
all 22
imp 23 6
v n6
* 2 20
+ 26 15
= 25 27
imp 28 6
all 29
imp 30 6
imp 31 6
imp 24 32
imp 33 6
v n10
s 35
+ 36 2
v n15
s 38
* 39 18
s 40
= 37 41
imp 42 6
all 43
imp 44 6
* 2 41
+ 46 35
= 25 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 45 52
imp 53 6
s 10
+ 55 2
v n19
= 56 57
imp 58 6
all 59
imp 60 6
v n3
s 62
+ 63 2
v n11
* 55 65
s 66
= 64 67
imp 68 6
all 69
imp 70 6
v n12
* 2 67
+ 73 62
= 72 74
imp 75 6
all 76
imp 77 6
imp 78 6
imp 71 79
imp 80 6
s 4
+ 82 2
v n9
* 55 84
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 4
= 35 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
s 55
* 100 84
s 101
= 3 102
imp 103 6
all 104
imp 105 6
* 2 102
+ 107 0
= 35 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 106 113
imp 114 6
v n17
s 116
= 64 117
imp 118 6
all 119
imp 120 6
v n16
s 122
* 123 0
+ 124 4
= 2 125
imp 126 6
imp 121 127
imp 128 6
imp 115 129
imp 99 130
imp 81 131
imp 61 132
all 133
all 134
all 135
all 136
imp 137 6
imp 54 138
imp 139 6
imp 140 6
imp 34 141
imp 142 6
v n18
= 83 144
imp 145 6
all 146
imp 147 6
* 82 18
s 149
= 3 150
imp 151 6
all 152
imp 153 6
* 2 150
+ 155 0
= 25 156
imp 157 6
all 158
imp 159 6
imp 160 6
imp 154 161
imp 162 6
* 16 0
s 164
= 17 165
imp 166 6
all 167
imp 168 6
* 2 165
+ 170 15
= 4 171
imp 172 6
all 173
imp 174 6
imp 175 6
imp 169 176
imp 177 6
s 57
* 179 0
s 180
= 64 181
imp 182 6
all 183
imp 184 6
* 2 181
+ 186 62
= 4 187
imp 188 6
all 189
imp 190 6
imp 191 6
imp 185 192
imp 193 6
v n20
= 3 195
imp 196 6
all 197
imp 198 6
* 63 10
s 200
= 83 201
imp 202 6
all 203
imp 204 6
* 2 201
+ 206 4
= 18 207
imp 208 6
all 209
imp 210 6
imp 211 6
imp 205 212
imp 213 6
v n26
* 65 215
v n7
+ 216 217
s 218
v n30
* 219 220
s 221
= 56 222
imp 223 6
all 224
imp 225 6
v n31
* 2 222
+ 228 10
= 227 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 226 234
imp 235 6
v n28
* 219 237
s 238
= 64 239
imp 240 6
all 241
imp 242 6
v n29
* 2 239
+ 245 62
= 244 246
imp 247 6
all 248
imp 249 6
imp 250 6
imp 243 251
imp 252 6
s 217
* 254 144
s 255
= 83 256
imp 257 6
all 258
imp 259 6
* 2 256
+ 261 4
= 57 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 260 267
imp 268 6
+ 4 2
v n24
= 270 271
imp 272 6
all 273
imp 274 6
+ 0 2
v n23
= 276 277
imp 275 278
+ 271 2
= 280 4
imp 281 6
all 282
imp 283 6
= 2 15
imp 284 285
imp 286 6
imp 279 287
imp 288 6
* 62 0
* 4 2
+ 290 291
= 10 292
imp 293 6
imp 289 294
imp 295 6
imp 296 6
imp 269 297
imp 298 6
imp 299 6
imp 253 300
imp 301 6
imp 302 6
imp 236 303
imp 304 6
imp 305 6
all 306
imp 307 6
imp 308 6
all 309
imp 310 6
imp 311 6
all 312
imp 313 6
imp 314 6
all 315
imp 316 6
+ 4 0
s 318
+ 319 2
s 63
* 321 10
s 322
= 320 323
imp 324 6
all 325
imp 326 6
* 2 323
+ 328 318
= 18 329
imp 330 6
all 331
imp 332 6
imp 333 6
imp 327 334
imp 335 6
imp 336 6
imp 317 337
imp 338 6
imp 339 6
imp 214 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 345 6
all 346
imp 347 6
imp 199 348
all 349
imp 350 6
imp 194 351
imp 352 6
imp 353 6
imp 178 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
imp 163 362
imp 148 363
all 364
all 365
s 84
+ 367 2
s 124
= 368 369
imp 370 6
all 371
imp 372 6
* 2 369
+ 374 84
= 4 375
imp 376 6
all 377
imp 378 6
imp 379 6
imp 373 380
imp 381 6
= 56 195
imp 383 6
all 384
imp 385 6
* 55 217
s 387
= 64 388
imp 389 6
all 390
imp 391 6
v n8
* 2 388
+ 394 62
= 393 395
imp 396 6
all 397
imp 398 6
imp 399 6
imp 392 400
imp 401 6
* 55 18
s 403
= 83 404
imp 405 6
all 406
imp 407 6
* 2 404
+ 409 4
= 25 410
imp 411 6
all 412
imp 413 6
imp 414 6
imp 408 415
imp 416 6
* 100 18
s 418
= 3 419
imp 420 6
all 421
imp 422 6
* 2 419
+ 424 0
= 25 425
imp 426 6
all 427
imp 428 6
imp 429 6
imp 423 430
imp 431 6
* 57 144
* 433 116
s 434
= 64 435
imp 436 6
all 437
imp 438 6
* 144 116
* 440 122
s 441
* 442 0
+ 443 4
= 2 444
imp 445 6
imp 439 446
imp 447 6
imp 432 448
imp 417 449
imp 402 450
imp 386 451
all 452
all 453
all 454
all 455
imp 456 6
imp 382 457
imp 458 6
imp 459 6
imp 178 460
imp 461 6
imp 462 6
imp 366 463
imp 464 6
imp 465 6
imp 143 466
imp 467 6
imp 468 6
all 469
imp 470 6
imp 471 6
all 472
imp 473 6
imp 474 6
all 475
imp 476 6
imp 477 6
all 478
imp 479 6
imp 480 6
all 481
imp 482 6
imp 483 6
all 484
imp 485 6
imp 486 6
all 487
imp 488 6
imp 489 6
all 490
imp 491 6
imp 492 6
imp 14 493
imp 494 6
imp 495 6
all 496
imp 497 6
imp 9 498
all 499
= 83 18
imp 501 6
all 502
imp 503 6
* 82 62
s 505
= 3 506
imp 507 6
all 508
imp 509 6
* 2 506
+ 511 0
= 10 512
imp 513 6
all 514
imp 515 6
imp 516 6
imp 510 517
imp 518 6
= 3 25
imp 520 6
all 521
imp 522 6
* 117 18
s 524
= 37 525
imp 526 6
all 527
imp 528 6
* 2 525
+ 530 35
= 25 531
imp 532 6
all 533
imp 534 6
imp 535 6
imp 529 536
imp 537 6
v n21
= 56 539
imp 540 6
all 541
imp 542 6
= 64 179
imp 544 6
all 545
imp 546 6
s 144
* 548 0
+ 549 4
= 2 550
imp 551 6
imp 547 552
imp 553 6
imp 115 554
imp 99 555
imp 81 556
imp 543 557
all 558
all 559
all 560
all 561
imp 562 6
imp 538 563
imp 564 6
imp 565 6
imp 34 566
imp 567 6
= 83 195
imp 569 6
all 570
imp 571 6
s 539
* 573 0
s 574
= 64 575
imp 576 6
all 577
imp 578 6
* 2 575
+ 580 62
= 4 581
imp 582 6
all 583
imp 584 6
imp 585 6
imp 579 586
imp 587 6
v n22
= 3 589
imp 590 6
all 591
imp 592 6
* 65 237
+ 594 217
s 595
v n32
* 596 597
s 598
= 56 599
imp 600 6
all 601
imp 602 6
v n33
* 2 599
+ 605 10
= 604 606
imp 607 6
all 608
imp 609 6
imp 610 6
imp 603 611
imp 612 6
* 596 220
s 614
= 64 615
imp 616 6
all 617
imp 618 6
* 2 615
+ 620 62
= 227 621
imp 622 6
all 623
imp 624 6
imp 625 6
imp 619 626
imp 627 6
= 270 215
imp 629 6
all 630
imp 631 6
v n25
= 276 633
imp 632 634
+ 215 2
= 636 4
imp 637 6
all 638
imp 639 6
imp 640 285
imp 641 6
imp 635 642
imp 643 6
imp 644 294
imp 645 6
imp 646 6
imp 269 647
imp 648 6
imp 649 6
imp 628 650
imp 651 6
imp 652 6
imp 613 653
imp 654 6
imp 655 6
all 656
imp 657 6
imp 658 6
all 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
imp 667 337
imp 668 6
imp 669 6
imp 214 670
imp 671 6
imp 672 6
all 673
imp 674 6
imp 675 6
all 676
imp 677 6
imp 593 678
all 679
imp 680 6
imp 588 681
imp 682 6
imp 683 6
imp 178 684
imp 685 6
imp 686 6
all 687
imp 688 6
imp 689 6
all 690
imp 691 6
imp 163 692
imp 572 693
all 694
all 695
s 549
= 368 697
imp 698 6
all 699
imp 700 6
* 2 697
+ 702 84
= 4 703
imp 704 6
all 705
imp 706 6
imp 707 6
imp 701 708
imp 709 6
= 56 589
imp 711 6
all 712
imp 713 6
* 539 195
* 715 57
s 716
= 64 717
imp 718 6
all 719
imp 720 6
* 195 57
* 722 144
s 723
* 724 0
+ 725 4
= 2 726
imp 727 6
imp 721 728
imp 729 6
imp 432 730
imp 417 731
imp 402 732
imp 714 733
all 734
all 735
all 736
all 737
imp 738 6
imp 710 739
imp 740 6
imp 741 6
imp 178 742
imp 743 6
imp 744 6
imp 696 745
imp 746 6
imp 747 6
imp 568 748
imp 749 6
imp 750 6
all 751
imp 752 6
imp 753 6
all 754
imp 755 6
imp 756 6
all 757
imp 758 6
imp 759 6
all 760
imp 761 6
imp 762 6
all 763
imp 764 6
imp 765 6
all 766
imp 767 6
imp 768 6
all 769
imp 770 6
imp 771 6
all 772
imp 773 6
imp 774 6
imp 523 775
imp 776 6
imp 519 777
imp 504 778
all 779
all 780
imp 781 6
all 782
imp 783 6
imp 784 6
all 785
imp 786 6
imp 500 787
all 788
all 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
= 56 65
imp 799 6
all 800
imp 801 6
= 64 35
imp 803 6
all 804
imp 805 6
* 10 35
+ 807 62
s 808
v n14
* 809 810
s 811
= 83 812
imp 813 6
all 814
imp 815 6
* 2 812
+ 817 4
= 38 818
imp 819 6
all 820
imp 821 6
imp 822 6
imp 816 823
imp 824 6
* 809 72
s 826
= 3 827
imp 828 6
all 829
imp 830 6
v n13
* 2 827
+ 833 0
= 832 834
imp 835 6
all 836
imp 837 6
imp 838 6
imp 831 839
imp 840 6
+ 318 2
= 842 84
imp 843 6
all 844
imp 845 6
* 0 2
= 847 15
imp 848 6
imp 846 849
imp 850 6
imp 841 851
imp 825 852
imp 806 853
imp 802 854
all 855
all 856
all 857
all 858
s 16
+ 860 2
= 861 165
imp 862 6
all 863
imp 864 6
+ 170 16
= 4 866
imp 867 6
all 868
imp 869 6
imp 870 6
imp 865 871
imp 872 6
= 83 35
imp 874 6
all 875
imp 876 6
s 393
* 0 878
s 879
+ 880 2
s 82
* 882 62
s 883
= 881 884
imp 885 6
all 886
imp 887 6
* 2 884
+ 889 879
= 10 890
imp 891 6
all 892
imp 893 6
imp 894 6
imp 888 895
imp 896 6
imp 519 897
imp 877 898
all 899
all 900
s 18
+ 902 2
* 878 0
s 904
= 903 905
imp 906 6
all 907
imp 908 6
* 2 905
+ 910 18
= 4 911
imp 912 6
all 913
imp 914 6
imp 915 6
imp 909 916
imp 917 6
imp 918 6
imp 901 919
imp 920 6
imp 921 6
imp 873 922
imp 923 6
imp 924 6
all 925
imp 926 6
imp 927 6
all 928
imp 929 6
= 83 65
imp 931 6
all 932
imp 933 6
* 35 84
* 935 393
s 936
* 0 937
s 938
+ 939 2
= 940 884
imp 941 6
all 942
imp 943 6
+ 889 938
= 10 945
imp 946 6
all 947
imp 948 6
imp 949 6
imp 944 950
imp 951 6
imp 519 952
imp 934 953
all 954
all 955
* 367 0
s 957
= 56 958
imp 959 6
all 960
imp 961 6
* 2 958
+ 963 10
= 4 964
imp 965 6
all 966
imp 967 6
imp 968 6
imp 962 969
imp 970 6
imp 971 6
imp 956 972
imp 973 6
imp 974 6
imp 873 975
imp 976 6
imp 977 6
all 978
imp 979 6
imp 980 6
all 981
imp 982 6
= 3 62
imp 984 6
all 985
imp 986 6
imp 987 493
imp 988 6
imp 989 6
all 990
imp 991 6
imp 987 992
imp 983 993
imp 930 994
imp 859 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
= 56 35
imp 1008 6
all 1009
imp 1010 6
= 64 84
imp 1012 6
all 1013
imp 1014 6
* 10 84
+ 1016 62
s 1017
* 1018 832
s 1019
= 83 1020
imp 1021 6
all 1022
imp 1023 6
* 2 1020
+ 1025 4
= 810 1026
imp 1027 6
all 1028
imp 1029 6
imp 1030 6
imp 1024 1031
imp 1032 6
* 1018 65
s 1034
= 3 1035
imp 1036 6
all 1037
imp 1038 6
* 2 1035
+ 1040 0
= 72 1041
imp 1042 6
all 1043
imp 1044 6
imp 1045 6
imp 1039 1046
imp 1047 6
= 842 393
imp 1049 6
all 1050
imp 1051 6
imp 1052 849
imp 1053 6
imp 1048 1054
imp 1033 1055
imp 1015 1056
imp 1011 1057
all 1058
all 1059
all 1060
all 1061
= 83 84
imp 1063 6
all 1064
imp 1065 6
* 0 254
s 1067
+ 1068 2
= 1069 884
imp 1070 6
all 1071
imp 1072 6
+ 889 1067
= 10 1074
imp 1075 6
all 1076
imp 1077 6
imp 1078 6
imp 1073 1079
imp 1080 6
imp 519 1081
imp 1066 1082
all 1083
all 1084
* 254 0
s 1086
= 56 1087
imp 1088 6
all 1089
imp 1090 6
* 2 1087
+ 1092 10
= 4 1093
imp 1094 6
all 1095
imp 1096 6
imp 1097 6
imp 1091 1098
imp 1099 6
imp 1100 6
imp 1085 1101
imp 1102 6
imp 1103 6
imp 873 1104
imp 1105 6
imp 1106 6
all 1107
imp 1108 6
imp 1109 6
all 1110
imp 1111 6
* 84 393
* 1113 217
s 1114
* 0 1115
s 1116
+ 1117 2
= 1118 884
imp 1119 6
all 1120
imp 1121 6
+ 889 1116
= 10 1123
imp 1124 6
all 1125
imp 1126 6
imp 1127 6
imp 1122 1128
imp 1129 6
imp 519 1130
imp 877 1131
all 1132
all 1133
= 64 905
imp 1135 6
all 1136
imp 1137 6
+ 910 62
= 4 1139
imp 1140 6
all 1141
imp 1142 6
imp 1143 6
imp 1138 1144
imp 1145 6
imp 1146 6
imp 1134 1147
imp 1148 6
imp 1149 6
imp 873 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
= 83 25
imp 1159 6
all 1160
imp 1161 6
= 3 18
imp 1163 6
all 1164
imp 1165 6
imp 1166 775
imp 1167 6
imp 519 1168
imp 1162 1169
all 1170
all 1171
imp 1172 6
all 1173
imp 1174 6
imp 1175 6
all 1176
imp 1177 6
imp 1158 1178
imp 1112 1179
imp 1062 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
all 1187
all 1188
all 1189
all 1190
imp 1007 1191
imp 798 1192"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
= 3 10
imp 11 6
all 12
imp 13 6
z
s 15
+ 16 2
v n5
* 16 18
s 19
= 17 20
imp 21 6
all 22
imp 23 6
v n6
* 2 20
+ 26 15
= 25 27
imp 28 6
all 29
imp 30 6
imp 31 6
imp 24 32
imp 33 6
v n10
s 35
+ 36 2
v n15
s 38
* 39 18
s 40
= 37 41
imp 42 6
all 43
imp 44 6
* 2 41
+ 46 35
= 25 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 45 52
imp 53 6
s 10
+ 55 2
v n19
= 56 57
imp 58 6
all 59
imp 60 6
v n3
s 62
+ 63 2
v n11
* 55 65
s 66
= 64 67
imp 68 6
all 69
imp 70 6
v n12
* 2 67
+ 73 62
= 72 74
imp 75 6
all 76
imp 77 6
imp 78 6
imp 71 79
imp 80 6
s 4
+ 82 2
v n9
* 55 84
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 4
= 35 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
s 55
* 100 84
s 101
= 3 102
imp 103 6
all 104
imp 105 6
* 2 102
+ 107 0
= 35 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 106 113
imp 114 6
v n17
s 116
= 64 117
imp 118 6
all 119
imp 120 6
v n16
s 122
* 123 0
+ 124 4
= 2 125
imp 126 6
imp 121 127
imp 128 6
imp 115 129
imp 99 130
imp 81 131
imp 61 132
all 133
all 134
all 135
all 136
imp 137 6
imp 54 138
imp 139 6
imp 140 6
imp 34 141
imp 142 6
v n18
= 83 144
imp 145 6
all 146
imp 147 6
* 82 18
s 149
= 3 150
imp 151 6
all 152
imp 153 6
* 2 150
+ 155 0
= 25 156
imp 157 6
all 158
imp 159 6
imp 160 6
imp 154 161
imp 162 6
* 16 0
s 164
= 17 165
imp 166 6
all 167
imp 168 6
* 2 165
+ 170 15
= 4 171
imp 172 6
all 173
imp 174 6
imp 175 6
imp 169 176
imp 177 6
s 57
* 179 0
s 180
= 64 181
imp 182 6
all 183
imp 184 6
* 2 181
+ 186 62
= 4 187
imp 188 6
all 189
imp 190 6
imp 191 6
imp 185 192
imp 193 6
v n20
= 3 195
imp 196 6
all 197
imp 198 6
* 63 10
s 200
= 83 201
imp 202 6
all 203
imp 204 6
* 2 201
+ 206 4
= 18 207
imp 208 6
all 209
imp 210 6
imp 211 6
imp 205 212
imp 213 6
v n26
* 65 215
v n7
+ 216 217
s 218
v n30
* 219 220
s 221
= 56 222
imp 223 6
all 224
imp 225 6
v n31
* 2 222
+ 228 10
= 227 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 226 234
imp 235 6
v n28
* 219 237
s 238
= 64 239
imp 240 6
all 241
imp 242 6
v n29
* 2 239
+ 245 62
= 244 246
imp 247 6
all 248
imp 249 6
imp 250 6
imp 243 251
imp 252 6
s 217
* 254 144
s 255
= 83 256
imp 257 6
all 258
imp 259 6
* 2 256
+ 261 4
= 57 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 260 267
imp 268 6
+ 4 2
v n24
= 270 271
imp 272 6
all 273
imp 274 6
+ 0 2
v n23
= 276 277
imp 275 278
+ 271 2
= 280 4
imp 281 6
all 282
imp 283 6
= 2 15
imp 284 285
imp 286 6
imp 279 287
imp 288 6
* 62 0
* 4 2
+ 290 291
= 10 292
imp 293 6
imp 289 294
imp 295 6
imp 296 6
imp 269 297
imp 298 6
imp 299 6
imp 253 300
imp 301 6
imp 302 6
imp 236 303
imp 304 6
imp 305 6
all 306
imp 307 6
imp 308 6
all 309
imp 310 6
imp 311 6
all 312
imp 313 6
imp 314 6
all 315
imp 316 6
+ 4 0
s 318
+ 319 2
s 63
* 321 10
s 322
= 320 323
imp 324 6
all 325
imp 326 6
* 2 323
+ 328 318
= 18 329
imp 330 6
all 331
imp 332 6
imp 333 6
imp 327 334
imp 335 6
imp 336 6
imp 317 337
imp 338 6
imp 339 6
imp 214 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 345 6
all 346
imp 347 6
imp 199 348
all 349
imp 350 6
imp 194 351
imp 352 6
imp 353 6
imp 178 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
imp 163 362
imp 148 363
all 364
all 365
s 84
+ 367 2
s 124
= 368 369
imp 370 6
all 371
imp 372 6
* 2 369
+ 374 84
= 4 375
imp 376 6
all 377
imp 378 6
imp 379 6
imp 373 380
imp 381 6
= 56 195
imp 383 6
all 384
imp 385 6
* 55 217
s 387
= 64 388
imp 389 6
all 390
imp 391 6
v n8
* 2 388
+ 394 62
= 393 395
imp 396 6
all 397
imp 398 6
imp 399 6
imp 392 400
imp 401 6
* 55 18
s 403
= 83 404
imp 405 6
all 406
imp 407 6
* 2 404
+ 409 4
= 25 410
imp 411 6
all 412
imp 413 6
imp 414 6
imp 408 415
imp 416 6
* 100 18
s 418
= 3 419
imp 420 6
all 421
imp 422 6
* 2 419
+ 424 0
= 25 425
imp 426 6
all 427
imp 428 6
imp 429 6
imp 423 430
imp 431 6
* 57 144
* 433 116
s 434
= 64 435
imp 436 6
all 437
imp 438 6
* 144 116
* 440 122
s 441
* 442 0
+ 443 4
= 2 444
imp 445 6
imp 439 446
imp 447 6
imp 432 448
imp 417 449
imp 402 450
imp 386 451
all 452
all 453
all 454
all 455
imp 456 6
imp 382 457
imp 458 6
imp 459 6
imp 178 460
imp 461 6
imp 462 6
imp 366 463
imp 464 6
imp 465 6
imp 143 466
imp 467 6
imp 468 6
all 469
imp 470 6
imp 471 6
all 472
imp 473 6
imp 474 6
all 475
imp 476 6
imp 477 6
all 478
imp 479 6
imp 480 6
all 481
imp 482 6
imp 483 6
all 484
imp 485 6
imp 486 6
all 487
imp 488 6
imp 489 6
all 490
imp 491 6
imp 492 6
imp 14 493
imp 494 6
imp 495 6
all 496
imp 497 6
imp 9 498
all 499
= 83 18
imp 501 6
all 502
imp 503 6
* 82 62
s 505
= 3 506
imp 507 6
all 508
imp 509 6
* 2 506
+ 511 0
= 10 512
imp 513 6
all 514
imp 515 6
imp 516 6
imp 510 517
imp 518 6
= 3 25
imp 520 6
all 521
imp 522 6
* 117 18
s 524
= 37 525
imp 526 6
all 527
imp 528 6
* 2 525
+ 530 35
= 25 531
imp 532 6
all 533
imp 534 6
imp 535 6
imp 529 536
imp 537 6
v n21
= 56 539
imp 540 6
all 541
imp 542 6
= 64 179
imp 544 6
all 545
imp 546 6
s 144
* 548 0
+ 549 4
= 2 550
imp 551 6
imp 547 552
imp 553 6
imp 115 554
imp 99 555
imp 81 556
imp 543 557
all 558
all 559
all 560
all 561
imp 562 6
imp 538 563
imp 564 6
imp 565 6
imp 34 566
imp 567 6
= 83 195
imp 569 6
all 570
imp 571 6
s 539
* 573 0
s 574
= 64 575
imp 576 6
all 577
imp 578 6
* 2 575
+ 580 62
= 4 581
imp 582 6
all 583
imp 584 6
imp 585 6
imp 579 586
imp 587 6
v n22
= 3 589
imp 590 6
all 591
imp 592 6
* 65 237
+ 594 217
s 595
v n32
* 596 597
s 598
= 56 599
imp 600 6
all 601
imp 602 6
v n33
* 2 599
+ 605 10
= 604 606
imp 607 6
all 608
imp 609 6
imp 610 6
imp 603 611
imp 612 6
* 596 220
s 614
= 64 615
imp 616 6
all 617
imp 618 6
* 2 615
+ 620 62
= 227 621
imp 622 6
all 623
imp 624 6
imp 625 6
imp 619 626
imp 627 6
= 270 215
imp 629 6
all 630
imp 631 6
v n25
= 276 633
imp 632 634
+ 215 2
= 636 4
imp 637 6
all 638
imp 639 6
imp 640 285
imp 641 6
imp 635 642
imp 643 6
imp 644 294
imp 645 6
imp 646 6
imp 269 647
imp 648 6
imp 649 6
imp 628 650
imp 651 6
imp 652 6
imp 613 653
imp 654 6
imp 655 6
all 656
imp 657 6
imp 658 6
all 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
imp 667 337
imp 668 6
imp 669 6
imp 214 670
imp 671 6
imp 672 6
all 673
imp 674 6
imp 675 6
all 676
imp 677 6
imp 593 678
all 679
imp 680 6
imp 588 681
imp 682 6
imp 683 6
imp 178 684
imp 685 6
imp 686 6
all 687
imp 688 6
imp 689 6
all 690
imp 691 6
imp 163 692
imp 572 693
all 694
all 695
s 549
= 368 697
imp 698 6
all 699
imp 700 6
* 2 697
+ 702 84
= 4 703
imp 704 6
all 705
imp 706 6
imp 707 6
imp 701 708
imp 709 6
= 56 589
imp 711 6
all 712
imp 713 6
* 539 195
* 715 57
s 716
= 64 717
imp 718 6
all 719
imp 720 6
* 195 57
* 722 144
s 723
* 724 0
+ 725 4
= 2 726
imp 727 6
imp 721 728
imp 729 6
imp 432 730
imp 417 731
imp 402 732
imp 714 733
all 734
all 735
all 736
all 737
imp 738 6
imp 710 739
imp 740 6
imp 741 6
imp 178 742
imp 743 6
imp 744 6
imp 696 745
imp 746 6
imp 747 6
imp 568 748
imp 749 6
imp 750 6
all 751
imp 752 6
imp 753 6
all 754
imp 755 6
imp 756 6
all 757
imp 758 6
imp 759 6
all 760
imp 761 6
imp 762 6
all 763
imp 764 6
imp 765 6
all 766
imp 767 6
imp 768 6
all 769
imp 770 6
imp 771 6
all 772
imp 773 6
imp 774 6
imp 523 775
imp 776 6
imp 519 777
imp 504 778
all 779
all 780
imp 781 6
all 782
imp 783 6
imp 784 6
all 785
imp 786 6
imp 500 787
all 788
all 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
imp 798 789
all 799
all 800
all 801
all 802
all 803
all 804
all 805
all 806
all 807
= 56 65
imp 809 6
all 810
imp 811 6
= 64 35
imp 813 6
all 814
imp 815 6
* 10 35
+ 817 62
s 818
v n14
* 819 820
s 821
= 83 822
imp 823 6
all 824
imp 825 6
* 2 822
+ 827 4
= 38 828
imp 829 6
all 830
imp 831 6
imp 832 6
imp 826 833
imp 834 6
* 819 72
s 836
= 3 837
imp 838 6
all 839
imp 840 6
v n13
* 2 837
+ 843 0
= 842 844
imp 845 6
all 846
imp 847 6
imp 848 6
imp 841 849
imp 850 6
+ 318 2
= 852 84
imp 853 6
all 854
imp 855 6
* 0 2
= 857 15
imp 858 6
imp 856 859
imp 860 6
imp 851 861
imp 835 862
imp 816 863
imp 812 864
all 865
all 866
all 867
all 868
s 16
+ 870 2
= 871 165
imp 872 6
all 873
imp 874 6
+ 170 16
= 4 876
imp 877 6
all 878
imp 879 6
imp 880 6
imp 875 881
imp 882 6
= 83 35
imp 884 6
all 885
imp 886 6
s 393
* 0 888
s 889
+ 890 2
s 82
* 892 62
s 893
= 891 894
imp 895 6
all 896
imp 897 6
* 2 894
+ 899 889
= 10 900
imp 901 6
all 902
imp 903 6
imp 904 6
imp 898 905
imp 906 6
imp 519 907
imp 887 908
all 909
all 910
s 18
+ 912 2
* 888 0
s 914
= 913 915
imp 916 6
all 917
imp 918 6
* 2 915
+ 920 18
= 4 921
imp 922 6
all 923
imp 924 6
imp 925 6
imp 919 926
imp 927 6
imp 928 6
imp 911 929
imp 930 6
imp 931 6
imp 883 932
imp 933 6
imp 934 6
all 935
imp 936 6
imp 937 6
all 938
imp 939 6
= 83 65
imp 941 6
all 942
imp 943 6
* 35 84
* 945 393
s 946
* 0 947
s 948
+ 949 2
= 950 894
imp 951 6
all 952
imp 953 6
+ 899 948
= 10 955
imp 956 6
all 957
imp 958 6
imp 959 6
imp 954 960
imp 961 6
imp 519 962
imp 944 963
all 964
all 965
* 367 0
s 967
= 56 968
imp 969 6
all 970
imp 971 6
* 2 968
+ 973 10
= 4 974
imp 975 6
all 976
imp 977 6
imp 978 6
imp 972 979
imp 980 6
imp 981 6
imp 966 982
imp 983 6
imp 984 6
imp 883 985
imp 986 6
imp 987 6
all 988
imp 989 6
imp 990 6
all 991
imp 992 6
= 3 62
imp 994 6
all 995
imp 996 6
imp 997 493
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 997 1002
imp 993 1003
imp 940 1004
imp 869 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
imp 1017 1006
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
= 56 35
imp 1030 6
all 1031
imp 1032 6
= 64 84
imp 1034 6
all 1035
imp 1036 6
* 10 84
+ 1038 62
s 1039
* 1040 842
s 1041
= 83 1042
imp 1043 6
all 1044
imp 1045 6
* 2 1042
+ 1047 4
= 820 1048
imp 1049 6
all 1050
imp 1051 6
imp 1052 6
imp 1046 1053
imp 1054 6
* 1040 65
s 1056
= 3 1057
imp 1058 6
all 1059
imp 1060 6
* 2 1057
+ 1062 0
= 72 1063
imp 1064 6
all 1065
imp 1066 6
imp 1067 6
imp 1061 1068
imp 1069 6
= 852 393
imp 1071 6
all 1072
imp 1073 6
imp 1074 859
imp 1075 6
imp 1070 1076
imp 1055 1077
imp 1037 1078
imp 1033 1079
all 1080
all 1081
all 1082
all 1083
= 83 84
imp 1085 6
all 1086
imp 1087 6
* 0 254
s 1089
+ 1090 2
= 1091 894
imp 1092 6
all 1093
imp 1094 6
+ 899 1089
= 10 1096
imp 1097 6
all 1098
imp 1099 6
imp 1100 6
imp 1095 1101
imp 1102 6
imp 519 1103
imp 1088 1104
all 1105
all 1106
* 254 0
s 1108
= 56 1109
imp 1110 6
all 1111
imp 1112 6
* 2 1109
+ 1114 10
= 4 1115
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
imp 1113 1120
imp 1121 6
imp 1122 6
imp 1107 1123
imp 1124 6
imp 1125 6
imp 883 1126
imp 1127 6
imp 1128 6
all 1129
imp 1130 6
imp 1131 6
all 1132
imp 1133 6
* 84 393
* 1135 217
s 1136
* 0 1137
s 1138
+ 1139 2
= 1140 894
imp 1141 6
all 1142
imp 1143 6
+ 899 1138
= 10 1145
imp 1146 6
all 1147
imp 1148 6
imp 1149 6
imp 1144 1150
imp 1151 6
imp 519 1152
imp 887 1153
all 1154
all 1155
= 64 915
imp 1157 6
all 1158
imp 1159 6
+ 920 62
= 4 1161
imp 1162 6
all 1163
imp 1164 6
imp 1165 6
imp 1160 1166
imp 1167 6
imp 1168 6
imp 1156 1169
imp 1170 6
imp 1171 6
imp 883 1172
imp 1173 6
imp 1174 6
all 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
= 83 25
imp 1181 6
all 1182
imp 1183 6
= 3 18
imp 1185 6
all 1186
imp 1187 6
imp 1188 775
imp 1189 6
imp 519 1190
imp 1184 1191
all 1192
all 1193
imp 1194 6
all 1195
imp 1196 6
imp 1197 6
all 1198
imp 1199 6
imp 1180 1200
imp 1134 1201
imp 1084 1202
imp 1017 1203
imp 798 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
= 64 968
imp 1216 6
all 1217
imp 1218 6
+ 973 62
= 4 1220
imp 1221 6
all 1222
imp 1223 6
imp 1224 6
imp 1219 1225
imp 1226 6
imp 1227 6
imp 966 1228
imp 1229 6
imp 1230 6
imp 883 1231
imp 1232 6
imp 1233 6
all 1234
imp 1235 6
imp 1236 6
all 1237
imp 1238 6
= 83 217
imp 1240 6
all 1241
imp 1242 6
* 548 18
s 1244
= 37 1245
imp 1246 6
all 1247
imp 1248 6
* 2 1245
+ 1250 35
= 25 1251
imp 1252 6
all 1253
imp 1254 6
imp 1255 6
imp 1249 1256
imp 1257 6
s 195
= 64 1259
imp 1260 6
all 1261
imp 1262 6
+ 180 4
= 2 1264
imp 1265 6
imp 1263 1266
imp 1267 6
imp 115 1268
imp 99 1269
imp 81 1270
imp 714 1271
all 1272
all 1273
all 1274
all 1275
imp 1276 6
imp 1258 1277
imp 1278 6
imp 1279 6
imp 34 1280
imp 1281 6
= 83 539
imp 1283 6
all 1284
imp 1285 6
s 589
* 1287 0
s 1288
= 64 1289
imp 1290 6
all 1291
imp 1292 6
* 2 1289
+ 1294 62
= 4 1295
imp 1296 6
all 1297
imp 1298 6
imp 1299 6
imp 1293 1300
imp 1301 6
= 3 277
imp 1303 6
all 1304
imp 1305 6
* 65 244
+ 1307 217
s 1308
* 1309 604
s 1310
= 56 1311
imp 1312 6
all 1313
imp 1314 6
v n34
* 2 1311
+ 1317 10
= 1316 1318
imp 1319 6
all 1320
imp 1321 6
imp 1322 6
imp 1315 1323
imp 1324 6
* 1309 227
s 1326
= 64 1327
imp 1328 6
all 1329
imp 1330 6
* 2 1327
+ 1332 62
= 597 1333
imp 1334 6
all 1335
imp 1336 6
imp 1337 6
imp 1331 1338
imp 1339 6
v n27
= 270 1341
imp 1342 6
all 1343
imp 1344 6
= 276 215
imp 1345 1346
+ 1341 2
= 1348 4
imp 1349 6
all 1350
imp 1351 6
imp 1352 285
imp 1353 6
imp 1347 1354
imp 1355 6
imp 1356 294
imp 1357 6
imp 1358 6
imp 269 1359
imp 1360 6
imp 1361 6
imp 1340 1362
imp 1363 6
imp 1364 6
imp 1325 1365
imp 1366 6
imp 1367 6
all 1368
imp 1369 6
imp 1370 6
all 1371
imp 1372 6
imp 1373 6
all 1374
imp 1375 6
imp 1376 6
all 1377
imp 1378 6
imp 1379 337
imp 1380 6
imp 1381 6
imp 214 1382
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
imp 1387 6
all 1388
imp 1389 6
imp 1306 1390
all 1391
imp 1392 6
imp 1302 1393
imp 1394 6
imp 1395 6
imp 178 1396
imp 1397 6
imp 1398 6
all 1399
imp 1400 6
imp 1401 6
all 1402
imp 1403 6
imp 163 1404
imp 1286 1405
all 1406
all 1407
= 368 181
imp 1409 6
all 1410
imp 1411 6
+ 186 84
= 4 1413
imp 1414 6
all 1415
imp 1416 6
imp 1417 6
imp 1412 1418
imp 1419 6
= 56 277
imp 1421 6
all 1422
imp 1423 6
* 589 539
* 1425 195
s 1426
= 64 1427
imp 1428 6
all 1429
imp 1430 6
* 717 0
+ 1432 4
= 2 1433
imp 1434 6
imp 1431 1435
imp 1436 6
imp 432 1437
imp 417 1438
imp 402 1439
imp 1424 1440
all 1441
all 1442
all 1443
all 1444
imp 1445 6
imp 1420 1446
imp 1447 6
imp 1448 6
imp 178 1449
imp 1450 6
imp 1451 6
imp 1408 1452
imp 1453 6
imp 1454 6
imp 1282 1455
imp 1456 6
imp 1457 6
all 1458
imp 1459 6
imp 1460 6
all 1461
imp 1462 6
imp 1463 6
all 1464
imp 1465 6
imp 1466 6
all 1467
imp 1468 6
imp 1469 6
all 1470
imp 1471 6
imp 1472 6
all 1473
imp 1474 6
imp 1475 6
all 1476
imp 1477 6
imp 1478 6
all 1479
imp 1480 6
imp 1481 6
imp 1188 1482
imp 1483 6
imp 519 1484
imp 1243 1485
all 1486
all 1487
imp 1488 6
all 1489
imp 1490 6
imp 1491 6
all 1492
imp 1493 6
imp 1239 1494
imp 940 1495
imp 869 1496
imp 1017 1497
imp 798 1498
= 56 72
imp 1500 6
all 1501
imp 1502 6
= 64 65
imp 1504 6
all 1505
imp 1506 6
* 10 65
+ 1508 62
s 1509
* 1510 38
s 1511
= 83 1512
imp 1513 6
all 1514
imp 1515 6
* 2 1512
+ 1517 4
= 122 1518
imp 1519 6
all 1520
imp 1521 6
imp 1522 6
imp 1516 1523
imp 1524 6
* 1510 842
s 1526
= 3 1527
imp 1528 6
all 1529
imp 1530 6
* 2 1527
+ 1532 0
= 820 1533
imp 1534 6
all 1535
imp 1536 6
imp 1537 6
imp 1531 1538
imp 1539 6
= 852 35
imp 1541 6
all 1542
imp 1543 6
imp 1544 859
imp 1545 6
imp 1540 1546
imp 1525 1547
imp 1507 1548
imp 1503 1549
all 1550
all 1551
all 1552
all 1553
* 0 367
s 1555
+ 1556 2
= 1557 894
imp 1558 6
all 1559
imp 1560 6
+ 899 1555
= 10 1562
imp 1563 6
all 1564
imp 1565 6
imp 1566 6
imp 1561 1567
imp 1568 6
imp 519 1569
imp 944 1570
all 1571
all 1572
imp 1573 982
imp 1574 6
imp 1575 6
imp 883 1576
imp 1577 6
imp 1578 6
all 1579
imp 1580 6
imp 1581 6
all 1582
imp 1583 6
= 83 72
imp 1585 6
all 1586
imp 1587 6
* 65 35
* 1589 84
s 1590
* 0 1591
s 1592
+ 1593 2
= 1594 894
imp 1595 6
all 1596
imp 1597 6
+ 899 1592
= 10 1599
imp 1600 6
all 1601
imp 1602 6
imp 1603 6
imp 1598 1604
imp 1605 6
imp 519 1606
imp 1588 1607
all 1608
all 1609
* 36 0
s 1611
= 64 1612
imp 1613 6
all 1614
imp 1615 6
* 2 1612
+ 1617 62
= 4 1618
imp 1619 6
all 1620
imp 1621 6
imp 1622 6
imp 1616 1623
imp 1624 6
imp 1625 6
imp 1610 1626
imp 1627 6
imp 1628 6
imp 883 1629
imp 1630 6
imp 1631 6
all 1632
imp 1633 6
imp 1634 6
all 1635
imp 1636 6
* 179 18
s 1638
= 37 1639
imp 1640 6
all 1641
imp 1642 6
* 2 1639
+ 1644 35
= 25 1645
imp 1646 6
all 1647
imp 1648 6
imp 1649 6
imp 1643 1650
imp 1651 6
= 64 573
imp 1653 6
all 1654
imp 1655 6
* 1259 0
+ 1657 4
= 2 1658
imp 1659 6
imp 1656 1660
imp 1661 6
imp 115 1662
imp 99 1663
imp 81 1664
imp 1424 1665
all 1666
all 1667
all 1668
all 1669
imp 1670 6
imp 1652 1671
imp 1672 6
imp 1673 6
imp 34 1674
imp 1675 6
= 83 589
imp 1677 6
all 1678
imp 1679 6
s 277
* 1681 0
s 1682
= 64 1683
imp 1684 6
all 1685
imp 1686 6
* 2 1683
+ 1688 62
= 4 1689
imp 1690 6
all 1691
imp 1692 6
imp 1693 6
imp 1687 1694
imp 1695 6
= 3 271
imp 1697 6
all 1698
imp 1699 6
* 65 220
+ 1701 217
s 1702
* 1703 1316
s 1704
= 56 1705
imp 1706 6
all 1707
imp 1708 6
v n35
* 2 1705
+ 1711 10
= 1710 1712
imp 1713 6
all 1714
imp 1715 6
imp 1716 6
imp 1709 1717
imp 1718 6
* 1703 597
s 1720
= 64 1721
imp 1722 6
all 1723
imp 1724 6
* 2 1721
+ 1726 62
= 604 1727
imp 1728 6
all 1729
imp 1730 6
imp 1731 6
imp 1725 1732
imp 1733 6
= 270 237
imp 1735 6
all 1736
imp 1737 6
= 276 1341
imp 1738 1739
+ 237 2
= 1741 4
imp 1742 6
all 1743
imp 1744 6
imp 1745 285
imp 1746 6
imp 1740 1747
imp 1748 6
imp 1749 294
imp 1750 6
imp 1751 6
imp 269 1752
imp 1753 6
imp 1754 6
imp 1734 1755
imp 1756 6
imp 1757 6
imp 1719 1758
imp 1759 6
imp 1760 6
all 1761
imp 1762 6
imp 1763 6
all 1764
imp 1765 6
imp 1766 6
all 1767
imp 1768 6
imp 1769 6
all 1770
imp 1771 6
imp 1772 337
imp 1773 6
imp 1774 6
imp 214 1775
imp 1776 6
imp 1777 6
all 1778
imp 1779 6
imp 1780 6
all 1781
imp 1782 6
imp 1700 1783
all 1784
imp 1785 6
imp 1696 1786
imp 1787 6
imp 1788 6
imp 178 1789
imp 1790 6
imp 1791 6
all 1792
imp 1793 6
imp 1794 6
all 1795
imp 1796 6
imp 163 1797
imp 1680 1798
all 1799
all 1800
s 1657
= 368 1802
imp 1803 6
all 1804
imp 1805 6
* 2 1802
+ 1807 84
= 4 1808
imp 1809 6
all 1810
imp 1811 6
imp 1812 6
imp 1806 1813
imp 1814 6
= 56 271
imp 1816 6
all 1817
imp 1818 6
* 277 589
* 1820 539
s 1821
= 64 1822
imp 1823 6
all 1824
imp 1825 6
* 1427 0
+ 1827 4
= 2 1828
imp 1829 6
imp 1826 1830
imp 1831 6
imp 432 1832
imp 417 1833
imp 402 1834
imp 1819 1835
all 1836
all 1837
all 1838
all 1839
imp 1840 6
imp 1815 1841
imp 1842 6
imp 1843 6
imp 178 1844
imp 1845 6
imp 1846 6
imp 1801 1847
imp 1848 6
imp 1849 6
imp 1676 1850
imp 1851 6
imp 1852 6
all 1853
imp 1854 6
imp 1855 6
all 1856
imp 1857 6
imp 1858 6
all 1859
imp 1860 6
imp 1861 6
all 1862
imp 1863 6
imp 1864 6
all 1865
imp 1866 6
imp 1867 6
all 1868
imp 1869 6
imp 1870 6
all 1871
imp 1872 6
imp 1873 6
all 1874
imp 1875 6
imp 1876 6
imp 1188 1877
imp 1878 6
imp 519 1879
imp 1184 1880
all 1881
all 1882
imp 1883 6
all 1884
imp 1885 6
imp 1886 6
all 1887
imp 1888 6
imp 1637 1889
imp 1584 1890
imp 1554 1891
imp 1017 1892
imp 798 1893
all 1894
= 56 842
imp 1896 6
all 1897
imp 1898 6
= 64 72
imp 1900 6
all 1901
imp 1902 6
* 10 72
+ 1904 62
s 1905
* 1906 122
s 1907
= 83 1908
imp 1909 6
all 1910
imp 1911 6
* 2 1908
+ 1913 4
= 116 1914
imp 1915 6
all 1916
imp 1917 6
imp 1918 6
imp 1912 1919
imp 1920 6
* 1906 820
s 1922
= 3 1923
imp 1924 6
all 1925
imp 1926 6
* 2 1923
+ 1928 0
= 38 1929
imp 1930 6
all 1931
imp 1932 6
imp 1933 6
imp 1927 1934
imp 1935 6
= 852 65
imp 1937 6
all 1938
imp 1939 6
imp 1940 859
imp 1941 6
imp 1936 1942
imp 1921 1943
imp 1903 1944
imp 1899 1945
all 1946
all 1947
all 1948
all 1949
imp 1588 1104
all 1951
all 1952
= 56 1612
imp 1954 6
all 1955
imp 1956 6
+ 1617 10
= 4 1958
imp 1959 6
all 1960
imp 1961 6
imp 1962 6
imp 1957 1963
imp 1964 6
imp 1965 6
imp 1953 1966
imp 1967 6
imp 1968 6
imp 883 1969
imp 1970 6
imp 1971 6
all 1972
imp 1973 6
imp 1974 6
all 1975
imp 1976 6
= 83 842
imp 1978 6
all 1979
imp 1980 6
* 72 65
* 1982 217
s 1983
* 0 1984
s 1985
+ 1986 2
= 1987 894
imp 1988 6
all 1989
imp 1990 6
+ 899 1985
= 10 1992
imp 1993 6
all 1994
imp 1995 6
imp 1996 6
imp 1991 1997
imp 1998 6
imp 519 1999
imp 1981 2000
all 2001
all 2002
s 65
* 2004 0
s 2005
= 64 2006
imp 2007 6
all 2008
imp 2009 6
* 2 2006
+ 2011 62
= 4 2012
imp 2013 6
all 2014
imp 2015 6
imp 2016 6
imp 2010 2017
imp 2018 6
imp 2019 6
imp 2003 2020
imp 2021 6
imp 2022 6
imp 883 2023
imp 2024 6
imp 2025 6
all 2026
imp 2027 6
imp 2028 6
all 2029
imp 2030 6
* 1259 18
s 2032
= 37 2033
imp 2034 6
all 2035
imp 2036 6
* 2 2033
+ 2038 35
= 25 2039
imp 2040 6
all 2041
imp 2042 6
imp 2043 6
imp 2037 2044
imp 2045 6
imp 1819 557
all 2047
all 2048
all 2049
all 2050
imp 2051 6
imp 2046 2052
imp 2053 6
imp 2054 6
imp 34 2055
imp 2056 6
= 83 277
imp 2058 6
all 2059
imp 2060 6
s 271
* 2062 0
s 2063
= 64 2064
imp 2065 6
all 2066
imp 2067 6
* 2 2064
+ 2069 62
= 4 2070
imp 2071 6
all 2072
imp 2073 6
imp 2074 6
imp 2068 2075
imp 2076 6
= 3 633
imp 2078 6
all 2079
imp 2080 6
* 65 227
+ 2082 217
s 2083
* 2084 1710
s 2085
= 56 2086
imp 2087 6
all 2088
imp 2089 6
v n36
* 2 2086
+ 2092 10
= 2091 2093
imp 2094 6
all 2095
imp 2096 6
imp 2097 6
imp 2090 2098
imp 2099 6
* 2084 604
s 2101
= 64 2102
imp 2103 6
all 2104
imp 2105 6
* 2 2102
+ 2107 62
= 1316 2108
imp 2109 6
all 2110
imp 2111 6
imp 2112 6
imp 2106 2113
imp 2114 6
imp 2115 650
imp 2116 6
imp 2117 6
imp 2100 2118
imp 2119 6
imp 2120 6
all 2121
imp 2122 6
imp 2123 6
all 2124
imp 2125 6
imp 2126 6
all 2127
imp 2128 6
imp 2129 6
all 2130
imp 2131 6
imp 2132 337
imp 2133 6
imp 2134 6
imp 214 2135
imp 2136 6
imp 2137 6
all 2138
imp 2139 6
imp 2140 6
all 2141
imp 2142 6
imp 2081 2143
all 2144
imp 2145 6
imp 2077 2146
imp 2147 6
imp 2148 6
imp 178 2149
imp 2150 6
imp 2151 6
all 2152
imp 2153 6
imp 2154 6
all 2155
imp 2156 6
imp 163 2157
imp 2061 2158
all 2159
all 2160
= 368 575
imp 2162 6
all 2163
imp 2164 6
+ 580 84
= 4 2166
imp 2167 6
all 2168
imp 2169 6
imp 2170 6
imp 2165 2171
imp 2172 6
= 56 633
imp 2174 6
all 2175
imp 2176 6
* 271 277
* 2178 57
s 2179
= 64 2180
imp 2181 6
all 2182
imp 2183 6
* 1820 144
s 2185
* 2186 0
+ 2187 4
= 2 2188
imp 2189 6
imp 2184 2190
imp 2191 6
imp 432 2192
imp 417 2193
imp 402 2194
imp 2177 2195
all 2196
all 2197
all 2198
all 2199
imp 2200 6
imp 2173 2201
imp 2202 6
imp 2203 6
imp 178 2204
imp 2205 6
imp 2206 6
imp 2161 2207
imp 2208 6
imp 2209 6
imp 2057 2210
imp 2211 6
imp 2212 6
all 2213
imp 2214 6
imp 2215 6
all 2216
imp 2217 6
imp 2218 6
all 2219
imp 2220 6
imp 2221 6
all 2222
imp 2223 6
imp 2224 6
all 2225
imp 2226 6
imp 2227 6
all 2228
imp 2229 6
imp 2230 6
all 2231
imp 2232 6
imp 2233 6
all 2234
imp 2235 6
imp 2236 6
imp 1188 2237
imp 2238 6
imp 519 2239
imp 1184 2240
all 2241
all 2242
imp 2243 6
all 2244
imp 2245 6
imp 2246 6
all 2247
imp 2248 6
imp 2031 2249
imp 1977 2250
imp 1950 2251
imp 1017 2252
imp 798 2253
all 2254
all 2255
= 56 820
imp 2257 6
all 2258
imp 2259 6
= 64 842
imp 2261 6
all 2262
imp 2263 6
* 10 842
+ 2265 62
s 2266
* 2267 116
s 2268
= 83 2269
imp 2270 6
all 2271
imp 2272 6
* 2 2269
+ 2274 4
= 144 2275
imp 2276 6
all 2277
imp 2278 6
imp 2279 6
imp 2273 2280
imp 2281 6
* 2267 38
s 2283
= 3 2284
imp 2285 6
all 2286
imp 2287 6
* 2 2284
+ 2289 0
= 122 2290
imp 2291 6
all 2292
imp 2293 6
imp 2294 6
imp 2288 2295
imp 2296 6
imp 2297 1076
imp 2282 2298
imp 2264 2299
imp 2260 2300
all 2301
all 2302
all 2303
all 2304
imp 1981 1104
all 2306
all 2307
= 56 2006
imp 2309 6
all 2310
imp 2311 6
+ 2011 10
= 4 2313
imp 2314 6
all 2315
imp 2316 6
imp 2317 6
imp 2312 2318
imp 2319 6
imp 2320 6
imp 2308 2321
imp 2322 6
imp 2323 6
imp 883 2324
imp 2325 6
imp 2326 6
all 2327
imp 2328 6
imp 2329 6
all 2330
imp 2331 6
= 83 820
imp 2333 6
all 2334
imp 2335 6
* 842 393
* 2337 217
s 2338
* 0 2339
s 2340
+ 2341 2
= 2342 894
imp 2343 6
all 2344
imp 2345 6
+ 899 2340
= 10 2347
imp 2348 6
all 2349
imp 2350 6
imp 2351 6
imp 2346 2352
imp 2353 6
imp 519 2354
imp 2336 2355
all 2356
all 2357
s 72
* 2359 0
s 2360
= 64 2361
imp 2362 6
all 2363
imp 2364 6
* 2 2361
+ 2366 62
= 4 2367
imp 2368 6
all 2369
imp 2370 6
imp 2371 6
imp 2365 2372
imp 2373 6
imp 2374 6
imp 2358 2375
imp 2376 6
imp 2377 6
imp 883 2378
imp 2379 6
imp 2380 6
all 2381
imp 2382 6
imp 2383 6
all 2384
imp 2385 6
* 573 18
s 2387
= 37 2388
imp 2389 6
all 2390
imp 2391 6
* 2 2388
+ 2393 35
= 25 2394
imp 2395 6
all 2396
imp 2397 6
imp 2398 6
imp 2392 2399
imp 2400 6
imp 2177 557
all 2402
all 2403
all 2404
all 2405
imp 2406 6
imp 2401 2407
imp 2408 6
imp 2409 6
imp 34 2410
imp 2411 6
= 83 271
imp 2413 6
all 2414
imp 2415 6
s 633
* 2417 0
s 2418
= 64 2419
imp 2420 6
all 2421
imp 2422 6
* 2 2419
+ 2424 62
= 4 2425
imp 2426 6
all 2427
imp 2428 6
imp 2429 6
imp 2423 2430
imp 2431 6
= 3 215
imp 2433 6
all 2434
imp 2435 6
* 65 597
+ 2437 217
s 2438
* 2439 2091
s 2440
= 56 2441
imp 2442 6
all 2443
imp 2444 6
v n37
* 2 2441
+ 2447 10
= 2446 2448
imp 2449 6
all 2450
imp 2451 6
imp 2452 6
imp 2445 2453
imp 2454 6
* 2439 1316
s 2456
= 64 2457
imp 2458 6
all 2459
imp 2460 6
* 2 2457
+ 2462 62
= 1710 2463
imp 2464 6
all 2465
imp 2466 6
imp 2467 6
imp 2461 2468
imp 2469 6
imp 2470 650
imp 2471 6
imp 2472 6
imp 2455 2473
imp 2474 6
imp 2475 6
all 2476
imp 2477 6
imp 2478 6
all 2479
imp 2480 6
imp 2481 6
all 2482
imp 2483 6
imp 2484 6
all 2485
imp 2486 6
imp 2487 337
imp 2488 6
imp 2489 6
imp 214 2490
imp 2491 6
imp 2492 6
all 2493
imp 2494 6
imp 2495 6
all 2496
imp 2497 6
imp 2436 2498
all 2499
imp 2500 6
imp 2432 2501
imp 2502 6
imp 2503 6
imp 178 2504
imp 2505 6
imp 2506 6
all 2507
imp 2508 6
imp 2509 6
all 2510
imp 2511 6
imp 163 2512
imp 2416 2513
all 2514
all 2515
= 368 1289
imp 2517 6
all 2518
imp 2519 6
+ 1294 84
= 4 2521
imp 2522 6
all 2523
imp 2524 6
imp 2525 6
imp 2520 2526
imp 2527 6
= 56 215
imp 2529 6
all 2530
imp 2531 6
* 633 195
* 2533 57
s 2534
= 64 2535
imp 2536 6
all 2537
imp 2538 6
* 271 57
* 2540 144
s 2541
* 2542 0
+ 2543 4
= 2 2544
imp 2545 6
imp 2539 2546
imp 2547 6
imp 432 2548
imp 417 2549
imp 402 2550
imp 2532 2551
all 2552
all 2553
all 2554
all 2555
imp 2556 6
imp 2528 2557
imp 2558 6
imp 2559 6
imp 178 2560
imp 2561 6
imp 2562 6
imp 2516 2563
imp 2564 6
imp 2565 6
imp 2412 2566
imp 2567 6
imp 2568 6
all 2569
imp 2570 6
imp 2571 6
all 2572
imp 2573 6
imp 2574 6
all 2575
imp 2576 6
imp 2577 6
all 2578
imp 2579 6
imp 2580 6
all 2581
imp 2582 6
imp 2583 6
all 2584
imp 2585 6
imp 2586 6
all 2587
imp 2588 6
imp 2589 6
all 2590
imp 2591 6
imp 2592 6
imp 1188 2593
imp 2594 6
imp 519 2595
imp 1184 2596
all 2597
all 2598
imp 2599 6
all 2600
imp 2601 6
imp 2602 6
all 2603
imp 2604 6
imp 2386 2605
imp 2332 2606
imp 2305 2607
imp 1017 2608
imp 798 2609
all 2610
all 2611
all 2612
= 56 38
imp 2614 6
all 2615
imp 2616 6
* 1040 144
s 2618
= 83 2619
imp 2620 6
all 2621
imp 2622 6
* 2 2619
+ 2624 4
= 57 2625
imp 2626 6
all 2627
imp 2628 6
imp 2629 6
imp 2623 2630
imp 2631 6
* 1040 122
s 2633
= 3 2634
imp 2635 6
all 2636
imp 2637 6
* 2 2634
+ 2639 0
= 116 2640
imp 2641 6
all 2642
imp 2643 6
imp 2644 6
imp 2638 2645
imp 2646 6
imp 2647 1076
imp 2632 2648
imp 1037 2649
imp 2617 2650
all 2651
all 2652
all 2653
all 2654
= 83 38
imp 2656 6
all 2657
imp 2658 6
imp 2659 1153
all 2660
all 2661
s 842
* 2663 0
s 2664
= 64 2665
imp 2666 6
all 2667
imp 2668 6
* 2 2665
+ 2670 62
= 4 2671
imp 2672 6
all 2673
imp 2674 6
imp 2675 6
imp 2669 2676
imp 2677 6
imp 2678 6
imp 2662 2679
imp 2680 6
imp 2681 6
imp 883 2682
imp 2683 6
imp 2684 6
all 2685
imp 2686 6
imp 2687 6
all 2688
imp 2689 6
= 83 633
imp 2691 6
all 2692
imp 2693 6
* 596 2446
s 2695
= 56 2696
imp 2697 6
all 2698
imp 2699 6
v n38
* 2 2696
+ 2702 10
= 2701 2703
imp 2704 6
all 2705
imp 2706 6
imp 2707 6
imp 2700 2708
imp 2709 6
* 596 1710
s 2711
= 64 2712
imp 2713 6
all 2714
imp 2715 6
* 2 2712
+ 2717 62
= 2091 2718
imp 2719 6
all 2720
imp 2721 6
imp 2722 6
imp 2716 2723
imp 2724 6
imp 2725 650
imp 2726 6
imp 2727 6
imp 2710 2728
imp 2729 6
imp 2730 6
all 2731
imp 2732 6
imp 2733 6
all 2734
imp 2735 6
imp 2736 6
all 2737
imp 2738 6
imp 2739 6
all 2740
imp 2741 6
imp 2742 337
imp 2743 6
imp 2744 6
imp 214 2745
imp 2746 6
imp 2747 6
all 2748
imp 2749 6
imp 2750 6
all 2751
imp 2752 6
imp 593 2753
all 2754
imp 2755 6
imp 588 2756
imp 2757 6
imp 2758 6
imp 178 2759
imp 2760 6
imp 2761 6
all 2762
imp 2763 6
imp 2764 6
all 2765
imp 2766 6
imp 163 2767
imp 2694 2768
all 2769
all 2770
= 368 1683
imp 2772 6
all 2773
imp 2774 6
+ 1688 84
= 4 2776
imp 2777 6
all 2778
imp 2779 6
imp 2780 6
imp 2775 2781
imp 2782 6
= 56 1341
imp 2784 6
all 2785
imp 2786 6
imp 2787 733
all 2788
all 2789
all 2790
all 2791
imp 2792 6
imp 2783 2793
imp 2794 6
imp 2795 6
imp 178 2796
imp 2797 6
imp 2798 6
imp 2771 2799
imp 2800 6
imp 2801 6
imp 568 2802
imp 2803 6
imp 2804 6
all 2805
imp 2806 6
imp 2807 6
all 2808
imp 2809 6
imp 2810 6
all 2811
imp 2812 6
imp 2813 6
all 2814
imp 2815 6
imp 2816 6
all 2817
imp 2818 6
imp 2819 6
all 2820
imp 2821 6
imp 2822 6
all 2823
imp 2824 6
imp 2825 6
all 2826
imp 2827 6
imp 2828 6
imp 1188 2829
imp 2830 6
imp 519 2831
imp 1184 2832
all 2833
all 2834
imp 2835 6
all 2836
imp 2837 6
imp 2838 6
all 2839
imp 2840 6
imp 2690 2841
imp 1134 2842
imp 2655 2843
imp 1017 2844
imp 798 2845
all 2846
all 2847
all 2848
all 2849
* 1040 57
s 2851
= 83 2852
imp 2853 6
all 2854
imp 2855 6
* 2 2852
+ 2857 4
= 195 2858
imp 2859 6
all 2860
imp 2861 6
imp 2862 6
imp 2856 2863
imp 2864 6
* 1040 116
s 2866
= 3 2867
imp 2868 6
all 2869
imp 2870 6
* 2 2867
+ 2872 0
= 144 2873
imp 2874 6
all 2875
imp 2876 6
imp 2877 6
imp 2871 2878
imp 2879 6
imp 2880 1076
imp 2865 2881
imp 1037 2882
imp 1033 2883
all 2884
all 2885
all 2886
all 2887
* 596 2701
s 2889
= 56 2890
imp 2891 6
all 2892
imp 2893 6
v n39
* 2 2890
+ 2896 10
= 2895 2897
imp 2898 6
all 2899
imp 2900 6
imp 2901 6
imp 2894 2902
imp 2903 6
* 596 2091
s 2905
= 64 2906
imp 2907 6
all 2908
imp 2909 6
* 2 2906
+ 2911 62
= 2446 2912
imp 2913 6
all 2914
imp 2915 6
imp 2916 6
imp 2910 2917
imp 2918 6
imp 2919 650
imp 2920 6
imp 2921 6
imp 2904 2922
imp 2923 6
imp 2924 6
all 2925
imp 2926 6
imp 2927 6
all 2928
imp 2929 6
imp 2930 6
all 2931
imp 2932 6
imp 2933 6
all 2934
imp 2935 6
imp 2936 337
imp 2937 6
imp 2938 6
imp 214 2939
imp 2940 6
imp 2941 6
all 2942
imp 2943 6
imp 2944 6
all 2945
imp 2946 6
imp 593 2947
all 2948
imp 2949 6
imp 588 2950
imp 2951 6
imp 2952 6
imp 178 2953
imp 2954 6
imp 2955 6
all 2956
imp 2957 6
imp 2958 6
all 2959
imp 2960 6
imp 163 2961
imp 572 2962
all 2963
all 2964
imp 2965 745
imp 2966 6
imp 2967 6
imp 568 2968
imp 2969 6
imp 2970 6
all 2971
imp 2972 6
imp 2973 6
all 2974
imp 2975 6
imp 2976 6
all 2977
imp 2978 6
imp 2979 6
all 2980
imp 2981 6
imp 2982 6
all 2983
imp 2984 6
imp 2985 6
all 2986
imp 2987 6
imp 2988 6
all 2989
imp 2990 6
imp 2991 6
all 2992
imp 2993 6
imp 2994 6
imp 1188 2995
imp 2996 6
imp 519 2997
imp 1184 2998
all 2999
all 3000
imp 3001 6
all 3002
imp 3003 6
imp 3004 6
all 3005
imp 3006 6
imp 1180 3007
imp 1134 3008
imp 2888 3009
imp 1017 3010
imp 798 3011
all 3012
all 3013
all 3014
all 3015
all 3016
* 1040 195
s 3018
= 83 3019
imp 3020 6
all 3021
imp 3022 6
* 2 3019
+ 3024 4
= 539 3025
imp 3026 6
all 3027
imp 3028 6
imp 3029 6
imp 3023 3030
imp 3031 6
= 57 1063
imp 3033 6
all 3034
imp 3035 6
imp 3036 6
imp 1061 3037
imp 3038 6
imp 3039 1076
imp 3032 3040
imp 1037 3041
imp 1033 3042
all 3043
all 3044
all 3045
all 3046
* 596 2895
s 3048
= 56 3049
imp 3050 6
all 3051
imp 3052 6
v n40
* 2 3049
+ 3055 10
= 3054 3056
imp 3057 6
all 3058
imp 3059 6
imp 3060 6
imp 3053 3061
imp 3062 6
= 2701 621
imp 3064 6
all 3065
imp 3066 6
imp 3067 6
imp 619 3068
imp 3069 6
imp 3070 650
imp 3071 6
imp 3072 6
imp 3063 3073
imp 3074 6
imp 3075 6
all 3076
imp 3077 6
imp 3078 6
all 3079
imp 3080 6
imp 3081 6
all 3082
imp 3083 6
imp 3084 6
all 3085
imp 3086 6
imp 3087 337
imp 3088 6
imp 3089 6
imp 214 3090
imp 3091 6
imp 3092 6
all 3093
imp 3094 6
imp 3095 6
all 3096
imp 3097 6
imp 593 3098
all 3099
imp 3100 6
imp 588 3101
imp 3102 6
imp 3103 6
imp 178 3104
imp 3105 6
imp 3106 6
all 3107
imp 3108 6
imp 3109 6
all 3110
imp 3111 6
imp 163 3112
imp 572 3113
all 3114
all 3115
imp 3116 745
imp 3117 6
imp 3118 6
imp 568 3119
imp 3120 6
imp 3121 6
all 3122
imp 3123 6
imp 3124 6
all 3125
imp 3126 6
imp 3127 6
all 3128
imp 3129 6
imp 3130 6
all 3131
imp 3132 6
imp 3133 6
all 3134
imp 3135 6
imp 3136 6
all 3137
imp 3138 6
imp 3139 6
all 3140
imp 3141 6
imp 3142 6
all 3143
imp 3144 6
imp 3145 6
imp 1188 3146
imp 3147 6
imp 519 3148
imp 1184 3149
all 3150
all 3151
imp 3152 6
all 3153
imp 3154 6
imp 3155 6
all 3156
imp 3157 6
imp 1180 3158
imp 1134 3159
imp 3047 3160
imp 1017 3161
imp 798 3162
all 3163
all 3164
all 3165
all 3166
all 3167
all 3168
* 1040 539
s 3170
= 83 3171
imp 3172 6
all 3173
imp 3174 6
* 2 3171
+ 3176 4
= 589 3177
imp 3178 6
all 3179
imp 3180 6
imp 3181 6
imp 3175 3182
imp 3183 6
imp 3184 1077
imp 1037 3185
imp 1033 3186
all 3187
all 3188
all 3189
all 3190
* 596 3054
s 3192
= 56 3193
imp 3194 6
all 3195
imp 3196 6
v n41
* 2 3193
+ 3199 10
= 3198 3200
imp 3201 6
all 3202
imp 3203 6
imp 3204 6
imp 3197 3205
imp 3206 6
imp 3207 653
imp 3208 6
imp 3209 6
all 3210
imp 3211 6
imp 3212 6
all 3213
imp 3214 6
imp 3215 6
all 3216
imp 3217 6
imp 3218 6
all 3219
imp 3220 6
imp 3221 337
imp 3222 6
imp 3223 6
imp 214 3224
imp 3225 6
imp 3226 6
all 3227
imp 3228 6
imp 3229 6
all 3230
imp 3231 6
imp 593 3232
all 3233
imp 3234 6
imp 588 3235
imp 3236 6
imp 3237 6
imp 178 3238
imp 3239 6
imp 3240 6
all 3241
imp 3242 6
imp 3243 6
all 3244
imp 3245 6
imp 163 3246
imp 572 3247
all 3248
all 3249
imp 3250 745
imp 3251 6
imp 3252 6
imp 568 3253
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
imp 3264 6
all 3265
imp 3266 6
imp 3267 6
all 3268
imp 3269 6
imp 3270 6
all 3271
imp 3272 6
imp 3273 6
all 3274
imp 3275 6
imp 3276 6
all 3277
imp 3278 6
imp 3279 6
imp 1188 3280
imp 3281 6
imp 519 3282
imp 1184 3283
all 3284
all 3285
imp 3286 6
all 3287
imp 3288 6
imp 3289 6
all 3290
imp 3291 6
imp 1180 3292
imp 1134 3293
imp 3191 3294
imp 1017 3295
imp 798 3296
all 3297
all 3298
all 3299
all 3300
all 3301
all 3302
all 3303
= 277 1048
imp 3305 6
all 3306
imp 3307 6
imp 3308 6
imp 1046 3309
imp 3310 6
imp 3311 1077
imp 1037 3312
imp 1033 3313
all 3314
all 3315
all 3316
all 3317
v n42
= 3319 606
imp 3320 6
all 3321
imp 3322 6
imp 3323 6
imp 603 3324
imp 3325 6
imp 3326 653
imp 3327 6
imp 3328 6
all 3329
imp 3330 6
imp 3331 6
all 3332
imp 3333 6
imp 3334 6
all 3335
imp 3336 6
imp 3337 6
all 3338
imp 3339 6
imp 3340 337
imp 3341 6
imp 3342 6
imp 214 3343
imp 3344 6
imp 3345 6
all 3346
imp 3347 6
imp 3348 6
all 3349
imp 3350 6
imp 593 3351
all 3352
imp 3353 6
imp 588 3354
imp 3355 6
imp 3356 6
imp 178 3357
imp 3358 6
imp 3359 6
all 3360
imp 3361 6
imp 3362 6
all 3363
imp 3364 6
imp 163 3365
imp 572 3366
all 3367
all 3368
imp 3369 745
imp 3370 6
imp 3371 6
imp 568 3372
imp 3373 6
imp 3374 6
all 3375
imp 3376 6
imp 3377 6
all 3378
imp 3379 6
imp 3380 6
all 3381
imp 3382 6
imp 3383 6
all 3384
imp 3385 6
imp 3386 6
all 3387
imp 3388 6
imp 3389 6
all 3390
imp 3391 6
imp 3392 6
all 3393
imp 3394 6
imp 3395 6
all 3396
imp 3397 6
imp 3398 6
imp 1188 3399
imp 3400 6
imp 519 3401
imp 1184 3402
all 3403
all 3404
imp 3405 6
all 3406
imp 3407 6
imp 3408 6
all 3409
imp 3410 6
imp 1180 3411
imp 1134 3412
imp 3318 3413
imp 1017 3414
imp 798 3415
all 3416
all 3417
all 3418
all 3419
all 3420
all 3421
all 3422
all 3423
hyp
spec 1214 84 3425
spec 3424 393 3426
spec 3304 217 3427
spec 3169 25 3428
spec 3017 18 3429
spec 2850 10 3430
spec 2613 62 3431
spec 2256 4 3432
spec 1895 0 3433
spec 1499 2 3434
mp 798 3435 3425
mp 1017 3436 3425
gen 3437
gen 3438
gen 3439
gen 3440
gen 3441
gen 3442
gen 3443
gen 3444
gen 3445
gen 3446
intro 3447
intro 3448
intro 3449
all 1003
* 123 18
s 3452
= 37 3453
imp 3454 6
all 3455
imp 3456 6
* 2 3453
+ 3458 35
= 25 3459
imp 3460 6
all 3461
imp 3462 6
imp 3463 6
imp 3457 3464
imp 3465 6
= 64 548
imp 3467 6
all 3468
imp 3469 6
* 117 0
+ 3471 4
= 2 3472
imp 3473 6
imp 3470 3474
imp 3475 6
imp 115 3476
imp 99 3477
imp 81 3478
imp 386 3479
all 3480
all 3481
all 3482
all 3483
imp 3484 6
imp 3466 3485
imp 3486 6
imp 3487 6
imp 34 3488
imp 3489 6
= 83 57
imp 3491 6
all 3492
imp 3493 6
= 64 1802
imp 3495 6
all 3496
imp 3497 6
+ 1807 62
= 4 3499
imp 3500 6
all 3501
imp 3502 6
imp 3503 6
imp 3498 3504
imp 3505 6
= 3 539
imp 3507 6
all 3508
imp 3509 6
* 65 1341
+ 3511 217
s 3512
* 3513 227
s 3514
= 56 3515
imp 3516 6
all 3517
imp 3518 6
* 2 3515
+ 3520 10
= 597 3521
imp 3522 6
all 3523
imp 3524 6
imp 3525 6
imp 3519 3526
imp 3527 6
* 3513 244
s 3529
= 64 3530
imp 3531 6
all 3532
imp 3533 6
* 2 3530
+ 3535 62
= 220 3536
imp 3537 6
all 3538
imp 3539 6
imp 3540 6
imp 3534 3541
imp 3542 6
= 270 633
imp 3544 6
all 3545
imp 3546 6
= 276 271
imp 3547 3548
+ 633 2
= 3550 4
imp 3551 6
all 3552
imp 3553 6
imp 3554 285
imp 3555 6
imp 3549 3556
imp 3557 6
imp 3558 294
imp 3559 6
imp 3560 6
imp 269 3561
imp 3562 6
imp 3563 6
imp 3543 3564
imp 3565 6
imp 3566 6
imp 3528 3567
imp 3568 6
imp 3569 6
all 3570
imp 3571 6
imp 3572 6
all 3573
imp 3574 6
imp 3575 6
all 3576
imp 3577 6
imp 3578 6
all 3579
imp 3580 6
imp 3581 337
imp 3582 6
imp 3583 6
imp 214 3584
imp 3585 6
imp 3586 6
all 3587
imp 3588 6
imp 3589 6
all 3590
imp 3591 6
imp 3510 3592
all 3593
imp 3594 6
imp 3506 3595
imp 3596 6
imp 3597 6
imp 178 3598
imp 3599 6
imp 3600 6
all 3601
imp 3602 6
imp 3603 6
all 3604
imp 3605 6
imp 163 3606
imp 3494 3607
all 3608
all 3609
s 3471
= 368 3611
imp 3612 6
all 3613
imp 3614 6
* 2 3611
+ 3616 84
= 4 3617
imp 3618 6
all 3619
imp 3620 6
imp 3621 6
imp 3615 3622
imp 3623 6
= 64 724
imp 3625 6
all 3626
imp 3627 6
* 435 0
+ 3629 4
= 2 3630
imp 3631 6
imp 3628 3632
imp 3633 6
imp 432 3634
imp 417 3635
imp 402 3636
imp 543 3637
all 3638
all 3639
all 3640
all 3641
imp 3642 6
imp 3624 3643
imp 3644 6
imp 3645 6
imp 178 3646
imp 3647 6
imp 3648 6
imp 3610 3649
imp 3650 6
imp 3651 6
imp 3490 3652
imp 3653 6
imp 3654 6
all 3655
imp 3656 6
imp 3657 6
all 3658
imp 3659 6
imp 3660 6
all 3661
imp 3662 6
imp 3663 6
all 3664
imp 3665 6
imp 3666 6
all 3667
imp 3668 6
imp 3669 6
all 3670
imp 3671 6
imp 3672 6
all 3673
imp 3674 6
imp 3675 6
all 3676
imp 3677 6
imp 3678 6
imp 14 3679
imp 3680 6
imp 3681 6
all 3682
imp 3683 6
imp 9 3684
all 3685
imp 523 1482
imp 3687 6
imp 519 3688
imp 504 3689
all 3690
all 3691
imp 3692 6
all 3693
imp 3694 6
imp 3695 6
all 3696
imp 3697 6
imp 3686 3698
imp 14 775
imp 3700 6
imp 3701 6
all 3702
imp 3703 6
imp 9 3704
all 3705
imp 523 1877
imp 3707 6
imp 519 3708
imp 504 3709
all 3710
all 3711
imp 3712 6
all 3713
imp 3714 6
imp 3715 6
all 3716
imp 3717 6
imp 3706 3718
all 3719
imp 798 3720
imp 714 132
all 3722
all 3723
all 3724
all 3725
imp 3726 6
imp 1258 3727
imp 3728 6
imp 3729 6
imp 34 3730
imp 3731 6
imp 1340 300
imp 3733 6
imp 3734 6
imp 1325 3735
imp 3736 6
imp 3737 6
all 3738
imp 3739 6
imp 3740 6
all 3741
imp 3742 6
imp 3743 6
all 3744
imp 3745 6
imp 3746 6
all 3747
imp 3748 6
imp 3749 337
imp 3750 6
imp 3751 6
imp 214 3752
imp 3753 6
imp 3754 6
all 3755
imp 3756 6
imp 3757 6
all 3758
imp 3759 6
imp 1306 3760
all 3761
imp 3762 6
imp 1302 3763
imp 3764 6
imp 3765 6
imp 178 3766
imp 3767 6
imp 3768 6
all 3769
imp 3770 6
imp 3771 6
all 3772
imp 3773 6
imp 163 3774
imp 1286 3775
all 3776
all 3777
* 1425 116
s 3779
= 64 3780
imp 3781 6
all 3782
imp 3783 6
* 715 122
s 3785
* 3786 0
+ 3787 4
= 2 3788
imp 3789 6
imp 3784 3790
imp 3791 6
imp 432 3792
imp 417 3793
imp 402 3794
imp 1424 3795
all 3796
all 3797
all 3798
all 3799
imp 3800 6
imp 1420 3801
imp 3802 6
imp 3803 6
imp 178 3804
imp 3805 6
imp 3806 6
imp 3778 3807
imp 3808 6
imp 3809 6
imp 3732 3810
imp 3811 6
imp 3812 6
all 3813
imp 3814 6
imp 3815 6
all 3816
imp 3817 6
imp 3818 6
all 3819
imp 3820 6
imp 3821 6
all 3822
imp 3823 6
imp 3824 6
all 3825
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
imp 14 3837
imp 3838 6
imp 3839 6
all 3840
imp 3841 6
imp 9 3842
all 3843
imp 523 2237
imp 3845 6
imp 519 3846
imp 504 3847
all 3848
all 3849
imp 3850 6
all 3851
imp 3852 6
imp 3853 6
all 3854
imp 3855 6
imp 3844 3856
all 3857
imp 798 3858
all 3859
imp 1424 132
all 3861
all 3862
all 3863
all 3864
imp 3865 6
imp 1652 3866
imp 3867 6
imp 3868 6
imp 34 3869
imp 3870 6
imp 1734 300
imp 3872 6
imp 3873 6
imp 1719 3874
imp 3875 6
imp 3876 6
all 3877
imp 3878 6
imp 3879 6
all 3880
imp 3881 6
imp 3882 6
all 3883
imp 3884 6
imp 3885 6
all 3886
imp 3887 6
imp 3888 337
imp 3889 6
imp 3890 6
imp 214 3891
imp 3892 6
imp 3893 6
all 3894
imp 3895 6
imp 3896 6
all 3897
imp 3898 6
imp 1700 3899
all 3900
imp 3901 6
imp 1696 3902
imp 3903 6
imp 3904 6
imp 178 3905
imp 3906 6
imp 3907 6
all 3908
imp 3909 6
imp 3910 6
all 3911
imp 3912 6
imp 163 3913
imp 1680 3914
all 3915
all 3916
* 277 144
* 3918 116
s 3919
= 64 3920
imp 3921 6
all 3922
imp 3923 6
* 589 116
* 3925 122
s 3926
* 3927 0
+ 3928 4
= 2 3929
imp 3930 6
imp 3924 3931
imp 3932 6
imp 432 3933
imp 417 3934
imp 402 3935
imp 1819 3936
all 3937
all 3938
all 3939
all 3940
imp 3941 6
imp 1815 3942
imp 3943 6
imp 3944 6
imp 178 3945
imp 3946 6
imp 3947 6
imp 3917 3948
imp 3949 6
imp 3950 6
imp 3871 3951
imp 3952 6
imp 3953 6
all 3954
imp 3955 6
imp 3956 6
all 3957
imp 3958 6
imp 3959 6
all 3960
imp 3961 6
imp 3962 6
all 3963
imp 3964 6
imp 3965 6
all 3966
imp 3967 6
imp 3968 6
all 3969
imp 3970 6
imp 3971 6
all 3972
imp 3973 6
imp 3974 6
all 3975
imp 3976 6
imp 3977 6
imp 14 3978
imp 3979 6
imp 3980 6
all 3981
imp 3982 6
imp 9 3983
all 3984
imp 523 2593
imp 3986 6
imp 519 3987
imp 504 3988
all 3989
all 3990
imp 3991 6
all 3992
imp 3993 6
imp 3994 6
all 3995
imp 3996 6
imp 3985 3997
all 3998
imp 798 3999
all 4000
all 4001
* 219 1710
s 4003
= 56 4004
imp 4005 6
all 4006
imp 4007 6
* 2 4004
+ 4009 10
= 2091 4010
imp 4011 6
all 4012
imp 4013 6
imp 4014 6
imp 4008 4015
imp 4016 6
* 219 604
s 4018
= 64 4019
imp 4020 6
all 4021
imp 4022 6
* 2 4019
+ 4024 62
= 1316 4025
imp 4026 6
all 4027
imp 4028 6
imp 4029 6
imp 4023 4030
imp 4031 6
imp 4032 300
imp 4033 6
imp 4034 6
imp 4017 4035
imp 4036 6
imp 4037 6
all 4038
imp 4039 6
imp 4040 6
all 4041
imp 4042 6
imp 4043 6
all 4044
imp 4045 6
imp 4046 6
all 4047
imp 4048 6
imp 4049 337
imp 4050 6
imp 4051 6
imp 214 4052
imp 4053 6
imp 4054 6
all 4055
imp 4056 6
imp 4057 6
all 4058
imp 4059 6
imp 199 4060
all 4061
imp 4062 6
imp 194 4063
imp 4064 6
imp 4065 6
imp 178 4066
imp 4067 6
imp 4068 6
all 4069
imp 4070 6
imp 4071 6
all 4072
imp 4073 6
imp 163 4074
imp 2061 4075
all 4076
all 4077
imp 2177 451
all 4079
all 4080
all 4081
all 4082
imp 4083 6
imp 2173 4084
imp 4085 6
imp 4086 6
imp 178 4087
imp 4088 6
imp 4089 6
imp 4078 4090
imp 4091 6
imp 4092 6
imp 143 4093
imp 4094 6
imp 4095 6
all 4096
imp 4097 6
imp 4098 6
all 4099
imp 4100 6
imp 4101 6
all 4102
imp 4103 6
imp 4104 6
all 4105
imp 4106 6
imp 4107 6
all 4108
imp 4109 6
imp 4110 6
all 4111
imp 4112 6
imp 4113 6
all 4114
imp 4115 6
imp 4116 6
all 4117
imp 4118 6
imp 4119 6
imp 14 4120
imp 4121 6
imp 4122 6
all 4123
imp 4124 6
imp 9 4125
all 4126
imp 523 2829
imp 4128 6
imp 519 4129
imp 504 4130
all 4131
all 4132
imp 4133 6
all 4134
imp 4135 6
imp 4136 6
all 4137
imp 4138 6
imp 4127 4139
all 4140
imp 798 4141
all 4142
all 4143
all 4144
* 219 2091
s 4146
= 56 4147
imp 4148 6
all 4149
imp 4150 6
* 2 4147
+ 4152 10
= 2446 4153
imp 4154 6
all 4155
imp 4156 6
imp 4157 6
imp 4151 4158
imp 4159 6
* 219 1316
s 4161
= 64 4162
imp 4163 6
all 4164
imp 4165 6
* 2 4162
+ 4167 62
= 1710 4168
imp 4169 6
all 4170
imp 4171 6
imp 4172 6
imp 4166 4173
imp 4174 6
imp 4175 300
imp 4176 6
imp 4177 6
imp 4160 4178
imp 4179 6
imp 4180 6
all 4181
imp 4182 6
imp 4183 6
all 4184
imp 4185 6
imp 4186 6
all 4187
imp 4188 6
imp 4189 6
all 4190
imp 4191 6
imp 4192 337
imp 4193 6
imp 4194 6
imp 214 4195
imp 4196 6
imp 4197 6
all 4198
imp 4199 6
imp 4200 6
all 4201
imp 4202 6
imp 199 4203
all 4204
imp 4205 6
imp 194 4206
imp 4207 6
imp 4208 6
imp 178 4209
imp 4210 6
imp 4211 6
all 4212
imp 4213 6
imp 4214 6
all 4215
imp 4216 6
imp 163 4217
imp 148 4218
all 4219
all 4220
imp 4221 463
imp 4222 6
imp 4223 6
imp 143 4224
imp 4225 6
imp 4226 6
all 4227
imp 4228 6
imp 4229 6
all 4230
imp 4231 6
imp 4232 6
all 4233
imp 4234 6
imp 4235 6
all 4236
imp 4237 6
imp 4238 6
all 4239
imp 4240 6
imp 4241 6
all 4242
imp 4243 6
imp 4244 6
all 4245
imp 4246 6
imp 4247 6
all 4248
imp 4249 6
imp 4250 6
imp 14 4251
imp 4252 6
imp 4253 6
all 4254
imp 4255 6
imp 9 4256
all 4257
imp 523 2995
imp 4259 6
imp 519 4260
imp 504 4261
all 4262
all 4263
imp 4264 6
all 4265
imp 4266 6
imp 4267 6
all 4268
imp 4269 6
imp 4258 4270
all 4271
imp 798 4272
all 4273
all 4274
all 4275
all 4276
* 219 2446
s 4278
= 56 4279
imp 4280 6
all 4281
imp 4282 6
* 2 4279
+ 4284 10
= 2701 4285
imp 4286 6
all 4287
imp 4288 6
imp 4289 6
imp 4283 4290
imp 4291 6
= 2091 246
imp 4293 6
all 4294
imp 4295 6
imp 4296 6
imp 243 4297
imp 4298 6
imp 4299 300
imp 4300 6
imp 4301 6
imp 4292 4302
imp 4303 6
imp 4304 6
all 4305
imp 4306 6
imp 4307 6
all 4308
imp 4309 6
imp 4310 6
all 4311
imp 4312 6
imp 4313 6
all 4314
imp 4315 6
imp 4316 337
imp 4317 6
imp 4318 6
imp 214 4319
imp 4320 6
imp 4321 6
all 4322
imp 4323 6
imp 4324 6
all 4325
imp 4326 6
imp 199 4327
all 4328
imp 4329 6
imp 194 4330
imp 4331 6
imp 4332 6
imp 178 4333
imp 4334 6
imp 4335 6
all 4336
imp 4337 6
imp 4338 6
all 4339
imp 4340 6
imp 163 4341
imp 148 4342
all 4343
all 4344
imp 4345 463
imp 4346 6
imp 4347 6
imp 143 4348
imp 4349 6
imp 4350 6
all 4351
imp 4352 6
imp 4353 6
all 4354
imp 4355 6
imp 4356 6
all 4357
imp 4358 6
imp 4359 6
all 4360
imp 4361 6
imp 4362 6
all 4363
imp 4364 6
imp 4365 6
all 4366
imp 4367 6
imp 4368 6
all 4369
imp 4370 6
imp 4371 6
all 4372
imp 4373 6
imp 4374 6
imp 14 4375
imp 4376 6
imp 4377 6
all 4378
imp 4379 6
imp 9 4380
all 4381
imp 523 3146
imp 4383 6
imp 519 4384
imp 504 4385
all 4386
all 4387
imp 4388 6
all 4389
imp 4390 6
imp 4391 6
all 4392
imp 4393 6
imp 4382 4394
all 4395
imp 798 4396
all 4397
all 4398
all 4399
all 4400
all 4401
* 219 2701
s 4403
= 56 4404
imp 4405 6
all 4406
imp 4407 6
* 2 4404
+ 4409 10
= 2895 4410
imp 4411 6
all 4412
imp 4413 6
imp 4414 6
imp 4408 4415
imp 4416 6
imp 4417 303
imp 4418 6
imp 4419 6
all 4420
imp 4421 6
imp 4422 6
all 4423
imp 4424 6
imp 4425 6
all 4426
imp 4427 6
imp 4428 6
all 4429
imp 4430 6
imp 4431 337
imp 4432 6
imp 4433 6
imp 214 4434
imp 4435 6
imp 4436 6
all 4437
imp 4438 6
imp 4439 6
all 4440
imp 4441 6
imp 199 4442
all 4443
imp 4444 6
imp 194 4445
imp 4446 6
imp 4447 6
imp 178 4448
imp 4449 6
imp 4450 6
all 4451
imp 4452 6
imp 4453 6
all 4454
imp 4455 6
imp 163 4456
imp 148 4457
all 4458
all 4459
imp 4460 463
imp 4461 6
imp 4462 6
imp 143 4463
imp 4464 6
imp 4465 6
all 4466
imp 4467 6
imp 4468 6
all 4469
imp 4470 6
imp 4471 6
all 4472
imp 4473 6
imp 4474 6
all 4475
imp 4476 6
imp 4477 6
all 4478
imp 4479 6
imp 4480 6
all 4481
imp 4482 6
imp 4483 6
all 4484
imp 4485 6
imp 4486 6
all 4487
imp 4488 6
imp 4489 6
imp 14 4490
imp 4491 6
imp 4492 6
all 4493
imp 4494 6
imp 9 4495
all 4496
imp 523 3280
imp 4498 6
imp 519 4499
imp 504 4500
all 4501
all 4502
imp 4503 6
all 4504
imp 4505 6
imp 4506 6
all 4507
imp 4508 6
imp 4497 4509
all 4510
imp 798 4511
all 4512
all 4513
all 4514
all 4515
all 4516
all 4517
= 3054 229
imp 4519 6
all 4520
imp 4521 6
imp 4522 6
imp 226 4523
imp 4524 6
imp 4525 303
imp 4526 6
imp 4527 6
all 4528
imp 4529 6
imp 4530 6
all 4531
imp 4532 6
imp 4533 6
all 4534
imp 4535 6
imp 4536 6
all 4537
imp 4538 6
imp 4539 337
imp 4540 6
imp 4541 6
imp 214 4542
imp 4543 6
imp 4544 6
all 4545
imp 4546 6
imp 4547 6
all 4548
imp 4549 6
imp 199 4550
all 4551
imp 4552 6
imp 194 4553
imp 4554 6
imp 4555 6
imp 178 4556
imp 4557 6
imp 4558 6
all 4559
imp 4560 6
imp 4561 6
all 4562
imp 4563 6
imp 163 4564
imp 148 4565
all 4566
all 4567
imp 4568 463
imp 4569 6
imp 4570 6
imp 143 4571
imp 4572 6
imp 4573 6
all 4574
imp 4575 6
imp 4576 6
all 4577
imp 4578 6
imp 4579 6
all 4580
imp 4581 6
imp 4582 6
all 4583
imp 4584 6
imp 4585 6
all 4586
imp 4587 6
imp 4588 6
all 4589
imp 4590 6
imp 4591 6
all 4592
imp 4593 6
imp 4594 6
all 4595
imp 4596 6
imp 4597 6
imp 14 4598
imp 4599 6
imp 4600 6
all 4601
imp 4602 6
imp 9 4603
all 4604
imp 523 3399
imp 4606 6
imp 519 4607
imp 504 4608
all 4609
all 4610
imp 4611 6
all 4612
imp 4613 6
imp 4614 6
all 4615
imp 4616 6
imp 4605 4617
all 4618
imp 798 4619
all 4620
all 4621
all 4622
all 4623
all 4624
all 4625
all 4626
spec 807 84 3425
spec 4627 393 4628
spec 4518 217 4629
spec 4402 25 4630
spec 4277 18 4631
spec 4145 10 4632
spec 4002 62 4633
spec 3860 4 4634
spec 3721 2 4635
mp 798 4636 3425
spec 3699 0 4637
s 25
+ 4639 2
= 4640 968
imp 4641 6
all 4642
imp 4643 6
+ 973 25
= 4 4645
imp 4646 6
all 4647
imp 4648 6
imp 4649 6
imp 4644 4650
imp 4651 6
imp 4652 6
imp 1573 4653
imp 4654 6
imp 4655 6
imp 883 4656
imp 4657 6
imp 4658 6
all 4659
imp 4660 6
imp 4661 6
all 4662
imp 4663 6
= 913 1612
imp 4665 6
all 4666
imp 4667 6
+ 1617 18
= 4 4669
imp 4670 6
all 4671
imp 4672 6
imp 4673 6
imp 4668 4674
imp 4675 6
imp 4676 6
imp 1610 4677
imp 4678 6
imp 4679 6
imp 883 4680
imp 4681 6
imp 4682 6
all 4683
imp 4684 6
imp 4685 6
all 4686
imp 4687 6
imp 14 3684
imp 4688 4689
imp 4664 4690
imp 1554 4691
imp 1017 4692
* 0 36
s 4694
+ 4695 2
= 4696 894
imp 4697 6
all 4698
imp 4699 6
+ 899 4694
= 10 4701
imp 4702 6
all 4703
imp 4704 6
imp 4705 6
imp 4700 4706
imp 4707 6
imp 519 4708
imp 1588 4709
all 4710
all 4711
+ 254 2
= 4713 1612
imp 4714 6
all 4715
imp 4716 6
+ 1617 217
= 4 4718
imp 4719 6
all 4720
imp 4721 6
imp 4722 6
imp 4717 4723
imp 4724 6
imp 4725 6
imp 4712 4726
imp 4727 6
imp 4728 6
imp 883 4729
imp 4730 6
imp 4731 6
all 4732
imp 4733 6
imp 4734 6
all 4735
imp 4736 6
* 1982 35
s 4738
* 0 4739
s 4740
+ 4741 2
= 4742 894
imp 4743 6
all 4744
imp 4745 6
+ 899 4740
= 10 4747
imp 4748 6
all 4749
imp 4750 6
imp 4751 6
imp 4746 4752
imp 4753 6
imp 519 4754
imp 1981 4755
all 4756
all 4757
imp 4758 2321
imp 4759 6
imp 4760 6
imp 883 4761
imp 4762 6
imp 4763 6
all 4764
imp 4765 6
imp 4766 6
all 4767
imp 4768 6
imp 997 775
imp 4770 6
imp 4771 6
all 4772
imp 4773 6
imp 1188 4774
imp 4769 4775
imp 4737 4776
imp 1950 4777
imp 1017 4778
all 4779
= 852 72
imp 4781 6
all 4782
imp 4783 6
imp 4784 859
imp 4785 6
imp 2297 4786
imp 2282 4787
imp 2264 4788
imp 2260 4789
all 4790
all 4791
all 4792
all 4793
* 0 2004
s 4795
+ 4796 2
= 4797 894
imp 4798 6
all 4799
imp 4800 6
+ 899 4795
= 10 4802
imp 4803 6
all 4804
imp 4805 6
imp 4806 6
imp 4801 4807
imp 4808 6
imp 519 4809
imp 1981 4810
all 4811
all 4812
= 913 2006
imp 4814 6
all 4815
imp 4816 6
+ 2011 18
= 4 4818
imp 4819 6
all 4820
imp 4821 6
imp 4822 6
imp 4817 4823
imp 4824 6
imp 4825 6
imp 4813 4826
imp 4827 6
imp 4828 6
imp 883 4829
imp 4830 6
imp 4831 6
all 4832
imp 4833 6
imp 4834 6
all 4835
imp 4836 6
* 842 72
* 4838 65
s 4839
* 0 4840
s 4841
+ 4842 2
= 4843 894
imp 4844 6
all 4845
imp 4846 6
+ 899 4841
= 10 4848
imp 4849 6
all 4850
imp 4851 6
imp 4852 6
imp 4847 4853
imp 4854 6
imp 519 4855
imp 2336 4856
all 4857
all 4858
= 56 2361
imp 4860 6
all 4861
imp 4862 6
+ 2366 10
= 4 4864
imp 4865 6
all 4866
imp 4867 6
imp 4868 6
imp 4863 4869
imp 4870 6
imp 4871 6
imp 4859 4872
imp 4873 6
imp 4874 6
imp 883 4875
imp 4876 6
imp 4877 6
all 4878
imp 4879 6
imp 4880 6
all 4881
imp 4882 6
imp 997 1482
imp 4884 6
imp 4885 6
all 4886
imp 4887 6
imp 997 4888
imp 4883 4889
imp 4837 4890
imp 4794 4891
imp 1017 4892
all 4893
all 4894
= 64 820
imp 4896 6
all 4897
imp 4898 6
* 10 820
+ 4900 62
s 4901
* 4902 144
s 4903
= 83 4904
imp 4905 6
all 4906
imp 4907 6
* 2 4904
+ 4909 4
= 57 4910
imp 4911 6
all 4912
imp 4913 6
imp 4914 6
imp 4908 4915
imp 4916 6
* 4902 122
s 4918
= 3 4919
imp 4920 6
all 4921
imp 4922 6
* 2 4919
+ 4924 0
= 116 4925
imp 4926 6
all 4927
imp 4928 6
imp 4929 6
imp 4923 4930
imp 4931 6
= 852 842
imp 4933 6
all 4934
imp 4935 6
imp 4936 859
imp 4937 6
imp 4932 4938
imp 4917 4939
imp 4899 4940
imp 2617 4941
all 4942
all 4943
all 4944
all 4945
imp 2336 908
all 4947
all 4948
= 913 2361
imp 4950 6
all 4951
imp 4952 6
+ 2366 18
= 4 4954
imp 4955 6
all 4956
imp 4957 6
imp 4958 6
imp 4953 4959
imp 4960 6
imp 4961 6
imp 4949 4962
imp 4963 6
imp 4964 6
imp 883 4965
imp 4966 6
imp 4967 6
all 4968
imp 4969 6
imp 4970 6
all 4971
imp 4972 6
* 820 842
* 4974 393
s 4975
* 0 4976
s 4977
+ 4978 2
= 4979 894
imp 4980 6
all 4981
imp 4982 6
+ 899 4977
= 10 4984
imp 4985 6
all 4986
imp 4987 6
imp 4988 6
imp 4983 4989
imp 4990 6
imp 519 4991
imp 2659 4992
all 4993
all 4994
= 56 2665
imp 4996 6
all 4997
imp 4998 6
+ 2670 10
= 4 5000
imp 5001 6
all 5002
imp 5003 6
imp 5004 6
imp 4999 5005
imp 5006 6
imp 5007 6
imp 4995 5008
imp 5009 6
imp 5010 6
imp 883 5011
imp 5012 6
imp 5013 6
all 5014
imp 5015 6
imp 5016 6
all 5017
imp 5018 6
* 1820 116
s 5020
= 64 5021
imp 5022 6
all 5023
imp 5024 6
* 1425 122
s 5026
* 5027 0
+ 5028 4
= 2 5029
imp 5030 6
imp 5025 5031
imp 5032 6
imp 432 5033
imp 417 5034
imp 402 5035
imp 1819 5036
all 5037
all 5038
all 5039
all 5040
imp 5041 6
imp 1815 5042
imp 5043 6
imp 5044 6
imp 178 5045
imp 5046 6
imp 5047 6
imp 3917 5048
imp 5049 6
imp 5050 6
imp 3871 5051
imp 5052 6
imp 5053 6
all 5054
imp 5055 6
imp 5056 6
all 5057
imp 5058 6
imp 5059 6
all 5060
imp 5061 6
imp 5062 6
all 5063
imp 5064 6
imp 5065 6
all 5066
imp 5067 6
imp 5068 6
all 5069
imp 5070 6
imp 5071 6
all 5072
imp 5073 6
imp 5074 6
all 5075
imp 5076 6
imp 5077 6
imp 997 5078
imp 5079 6
imp 5080 6
all 5081
imp 5082 6
imp 997 5083
imp 5019 5084
imp 4973 5085
imp 4946 5086
imp 1017 5087
all 5088
all 5089
all 5090
= 56 122
imp 5092 6
all 5093
imp 5094 6
= 64 38
imp 5096 6
all 5097
imp 5098 6
* 10 38
+ 5100 62
s 5101
* 5102 57
s 5103
= 83 5104
imp 5105 6
all 5106
imp 5107 6
* 2 5104
+ 5109 4
= 195 5110
imp 5111 6
all 5112
imp 5113 6
imp 5114 6
imp 5108 5115
imp 5116 6
* 5102 116
s 5118
= 3 5119
imp 5120 6
all 5121
imp 5122 6
* 2 5119
+ 5124 0
= 144 5125
imp 5126 6
all 5127
imp 5128 6
imp 5129 6
imp 5123 5130
imp 5131 6
imp 5132 861
imp 5117 5133
imp 5099 5134
imp 5095 5135
all 5136
all 5137
all 5138
all 5139
imp 2659 908
all 5141
all 5142
= 913 2665
imp 5144 6
all 5145
imp 5146 6
+ 2670 18
= 4 5148
imp 5149 6
all 5150
imp 5151 6
imp 5152 6
imp 5147 5153
imp 5154 6
imp 5155 6
imp 5143 5156
imp 5157 6
imp 5158 6
imp 883 5159
imp 5160 6
imp 5161 6
all 5162
imp 5163 6
imp 5164 6
all 5165
imp 5166 6
= 83 122
imp 5168 6
all 5169
imp 5170 6
* 38 84
* 5172 393
s 5173
* 0 5174
s 5175
+ 5176 2
= 5177 894
imp 5178 6
all 5179
imp 5180 6
+ 899 5175
= 10 5182
imp 5183 6
all 5184
imp 5185 6
imp 5186 6
imp 5181 5187
imp 5188 6
imp 519 5189
imp 5171 5190
all 5191
all 5192
s 820
* 5194 0
s 5195
= 56 5196
imp 5197 6
all 5198
imp 5199 6
* 2 5196
+ 5201 10
= 4 5202
imp 5203 6
all 5204
imp 5205 6
imp 5206 6
imp 5200 5207
imp 5208 6
imp 5209 6
imp 5193 5210
imp 5211 6
imp 5212 6
imp 883 5213
imp 5214 6
imp 5215 6
all 5216
imp 5217 6
imp 5218 6
all 5219
imp 5220 6
imp 1819 132
all 5222
all 5223
all 5224
all 5225
imp 5226 6
imp 2046 5227
imp 5228 6
imp 5229 6
imp 34 5230
imp 5231 6
imp 2115 300
imp 5233 6
imp 5234 6
imp 2100 5235
imp 5236 6
imp 5237 6
all 5238
imp 5239 6
imp 5240 6
all 5241
imp 5242 6
imp 5243 6
all 5244
imp 5245 6
imp 5246 6
all 5247
imp 5248 6
imp 5249 337
imp 5250 6
imp 5251 6
imp 214 5252
imp 5253 6
imp 5254 6
all 5255
imp 5256 6
imp 5257 6
all 5258
imp 5259 6
imp 2081 5260
all 5261
imp 5262 6
imp 2077 5263
imp 5264 6
imp 5265 6
imp 178 5266
imp 5267 6
imp 5268 6
all 5269
imp 5270 6
imp 5271 6
all 5272
imp 5273 6
imp 163 5274
imp 2061 5275
all 5276
all 5277
* 271 144
* 5279 116
s 5280
= 64 5281
imp 5282 6
all 5283
imp 5284 6
* 277 116
* 5286 122
s 5287
* 5288 0
+ 5289 4
= 2 5290
imp 5291 6
imp 5285 5292
imp 5293 6
imp 432 5294
imp 417 5295
imp 402 5296
imp 2177 5297
all 5298
all 5299
all 5300
all 5301
imp 5302 6
imp 2173 5303
imp 5304 6
imp 5305 6
imp 178 5306
imp 5307 6
imp 5308 6
imp 5278 5309
imp 5310 6
imp 5311 6
imp 5232 5312
imp 5313 6
imp 5314 6
all 5315
imp 5316 6
imp 5317 6
all 5318
imp 5319 6
imp 5320 6
all 5321
imp 5322 6
imp 5323 6
all 5324
imp 5325 6
imp 5326 6
all 5327
imp 5328 6
imp 5329 6
all 5330
imp 5331 6
imp 5332 6
all 5333
imp 5334 6
imp 5335 6
all 5336
imp 5337 6
imp 5338 6
imp 997 5339
imp 5340 6
imp 5341 6
all 5342
imp 5343 6
imp 997 5344
imp 5221 5345
imp 5167 5346
imp 5140 5347
imp 1017 5348
all 5349
all 5350
all 5351
all 5352
= 56 116
imp 5354 6
all 5355
imp 5356 6
* 819 195
s 5358
= 83 5359
imp 5360 6
all 5361
imp 5362 6
* 2 5359
+ 5364 4
= 539 5365
imp 5366 6
all 5367
imp 5368 6
imp 5369 6
imp 5363 5370
imp 5371 6
* 819 144
s 5373
= 3 5374
imp 5375 6
all 5376
imp 5377 6
* 2 5374
+ 5379 0
= 57 5380
imp 5381 6
all 5382
imp 5383 6
imp 5384 6
imp 5378 5385
imp 5386 6
imp 5387 861
imp 5372 5388
imp 816 5389
imp 5357 5390
all 5391
all 5392
all 5393
all 5394
= 83 116
imp 5396 6
all 5397
imp 5398 6
imp 5399 963
all 5400
all 5401
* 39 0
s 5403
= 56 5404
imp 5405 6
all 5406
imp 5407 6
* 2 5404
+ 5409 10
= 4 5410
imp 5411 6
all 5412
imp 5413 6
imp 5414 6
imp 5408 5415
imp 5416 6
imp 5417 6
imp 5402 5418
imp 5419 6
imp 5420 6
imp 883 5421
imp 5422 6
imp 5423 6
all 5424
imp 5425 6
imp 5426 6
all 5427
imp 5428 6
imp 2416 4218
all 5430
all 5431
imp 2532 451
all 5433
all 5434
all 5435
all 5436
imp 5437 6
imp 2528 5438
imp 5439 6
imp 5440 6
imp 178 5441
imp 5442 6
imp 5443 6
imp 5432 5444
imp 5445 6
imp 5446 6
imp 143 5447
imp 5448 6
imp 5449 6
all 5450
imp 5451 6
imp 5452 6
all 5453
imp 5454 6
imp 5455 6
all 5456
imp 5457 6
imp 5458 6
all 5459
imp 5460 6
imp 5461 6
all 5462
imp 5463 6
imp 5464 6
all 5465
imp 5466 6
imp 5467 6
all 5468
imp 5469 6
imp 5470 6
all 5471
imp 5472 6
imp 5473 6
imp 997 5474
imp 5475 6
imp 5476 6
all 5477
imp 5478 6
imp 997 5479
imp 5429 5480
imp 940 5481
imp 5395 5482
imp 1017 5483
all 5484
all 5485
all 5486
all 5487
all 5488
* 819 539
s 5490
= 83 5491
imp 5492 6
all 5493
imp 5494 6
* 2 5491
+ 5496 4
= 589 5497
imp 5498 6
all 5499
imp 5500 6
imp 5501 6
imp 5495 5502
imp 5503 6
* 819 57
s 5505
= 3 5506
imp 5507 6
all 5508
imp 5509 6
* 2 5506
+ 5511 0
= 195 5512
imp 5513 6
all 5514
imp 5515 6
imp 5516 6
imp 5510 5517
imp 5518 6
imp 5519 861
imp 5504 5520
imp 816 5521
imp 812 5522
all 5523
all 5524
all 5525
all 5526
= 64 4004
imp 5528 6
all 5529
imp 5530 6
+ 4009 62
= 2091 5532
imp 5533 6
all 5534
imp 5535 6
imp 5536 6
imp 5531 5537
imp 5538 6
imp 5539 300
imp 5540 6
imp 5541 6
imp 4292 5542
imp 5543 6
imp 5544 6
all 5545
imp 5546 6
imp 5547 6
all 5548
imp 5549 6
imp 5550 6
all 5551
imp 5552 6
imp 5553 6
all 5554
imp 5555 6
imp 5556 337
imp 5557 6
imp 5558 6
imp 214 5559
imp 5560 6
imp 5561 6
all 5562
imp 5563 6
imp 5564 6
all 5565
imp 5566 6
imp 199 5567
all 5568
imp 5569 6
imp 194 5570
imp 5571 6
imp 5572 6
imp 178 5573
imp 5574 6
imp 5575 6
all 5576
imp 5577 6
imp 5578 6
all 5579
imp 5580 6
imp 163 5581
imp 148 5582
all 5583
all 5584
imp 5585 463
imp 5586 6
imp 5587 6
imp 143 5588
imp 5589 6
imp 5590 6
all 5591
imp 5592 6
imp 5593 6
all 5594
imp 5595 6
imp 5596 6
all 5597
imp 5598 6
imp 5599 6
all 5600
imp 5601 6
imp 5602 6
all 5603
imp 5604 6
imp 5605 6
all 5606
imp 5607 6
imp 5608 6
all 5609
imp 5610 6
imp 5611 6
all 5612
imp 5613 6
imp 5614 6
imp 997 5615
imp 5616 6
imp 5617 6
all 5618
imp 5619 6
imp 997 5620
imp 993 5621
imp 940 5622
imp 5527 5623
imp 1017 5624
all 5625
all 5626
all 5627
all 5628
all 5629
all 5630
* 819 589
s 5632
= 83 5633
imp 5634 6
all 5635
imp 5636 6
* 2 5633
+ 5638 4
= 277 5639
imp 5640 6
all 5641
imp 5642 6
imp 5643 6
imp 5637 5644
imp 5645 6
= 539 844
imp 5647 6
all 5648
imp 5649 6
imp 5650 6
imp 841 5651
imp 5652 6
imp 5653 861
imp 5646 5654
imp 816 5655
imp 812 5656
all 5657
all 5658
all 5659
all 5660
= 2446 246
imp 5662 6
all 5663
imp 5664 6
imp 5665 6
imp 243 5666
imp 5667 6
imp 5668 300
imp 5669 6
imp 5670 6
imp 4417 5671
imp 5672 6
imp 5673 6
all 5674
imp 5675 6
imp 5676 6
all 5677
imp 5678 6
imp 5679 6
all 5680
imp 5681 6
imp 5682 6
all 5683
imp 5684 6
imp 5685 337
imp 5686 6
imp 5687 6
imp 214 5688
imp 5689 6
imp 5690 6
all 5691
imp 5692 6
imp 5693 6
all 5694
imp 5695 6
imp 199 5696
all 5697
imp 5698 6
imp 194 5699
imp 5700 6
imp 5701 6
imp 178 5702
imp 5703 6
imp 5704 6
all 5705
imp 5706 6
imp 5707 6
all 5708
imp 5709 6
imp 163 5710
imp 148 5711
all 5712
all 5713
imp 5714 463
imp 5715 6
imp 5716 6
imp 143 5717
imp 5718 6
imp 5719 6
all 5720
imp 5721 6
imp 5722 6
all 5723
imp 5724 6
imp 5725 6
all 5726
imp 5727 6
imp 5728 6
all 5729
imp 5730 6
imp 5731 6
all 5732
imp 5733 6
imp 5734 6
all 5735
imp 5736 6
imp 5737 6
all 5738
imp 5739 6
imp 5740 6
all 5741
imp 5742 6
imp 5743 6
imp 997 5744
imp 5745 6
imp 5746 6
all 5747
imp 5748 6
imp 997 5749
imp 993 5750
imp 940 5751
imp 5661 5752
imp 1017 5753
all 5754
all 5755
all 5756
all 5757
all 5758
all 5759
all 5760
* 819 277
s 5762
= 83 5763
imp 5764 6
all 5765
imp 5766 6
* 2 5763
+ 5768 4
= 271 5769
imp 5770 6
all 5771
imp 5772 6
imp 5773 6
imp 5767 5774
imp 5775 6
imp 5776 862
imp 816 5777
imp 812 5778
all 5779
all 5780
all 5781
all 5782
* 219 2895
s 5784
= 56 5785
imp 5786 6
all 5787
imp 5788 6
* 2 5785
+ 5790 10
= 3054 5791
imp 5792 6
all 5793
imp 5794 6
imp 5795 6
imp 5789 5796
imp 5797 6
imp 5798 303
imp 5799 6
imp 5800 6
all 5801
imp 5802 6
imp 5803 6
all 5804
imp 5805 6
imp 5806 6
all 5807
imp 5808 6
imp 5809 6
all 5810
imp 5811 6
imp 5812 337
imp 5813 6
imp 5814 6
imp 214 5815
imp 5816 6
imp 5817 6
all 5818
imp 5819 6
imp 5820 6
all 5821
imp 5822 6
imp 199 5823
all 5824
imp 5825 6
imp 194 5826
imp 5827 6
imp 5828 6
imp 178 5829
imp 5830 6
imp 5831 6
all 5832
imp 5833 6
imp 5834 6
all 5835
imp 5836 6
imp 163 5837
imp 148 5838
all 5839
all 5840
imp 5841 463
imp 5842 6
imp 5843 6
imp 143 5844
imp 5845 6
imp 5846 6
all 5847
imp 5848 6
imp 5849 6
all 5850
imp 5851 6
imp 5852 6
all 5853
imp 5854 6
imp 5855 6
all 5856
imp 5857 6
imp 5858 6
all 5859
imp 5860 6
imp 5861 6
all 5862
imp 5863 6
imp 5864 6
all 5865
imp 5866 6
imp 5867 6
all 5868
imp 5869 6
imp 5870 6
imp 997 5871
imp 5872 6
imp 5873 6
all 5874
imp 5875 6
imp 997 5876
imp 993 5877
imp 940 5878
imp 5783 5879
imp 1017 5880
all 5881
all 5882
all 5883
all 5884
all 5885
all 5886
all 5887
all 5888
= 633 828
imp 5890 6
all 5891
imp 5892 6
imp 5893 6
imp 826 5894
imp 5895 6
imp 5896 862
imp 816 5897
imp 812 5898
all 5899
all 5900
all 5901
all 5902
= 3198 229
imp 5904 6
all 5905
imp 5906 6
imp 5907 6
imp 226 5908
imp 5909 6
imp 5910 303
imp 5911 6
imp 5912 6
all 5913
imp 5914 6
imp 5915 6
all 5916
imp 5917 6
imp 5918 6
all 5919
imp 5920 6
imp 5921 6
all 5922
imp 5923 6
imp 5924 337
imp 5925 6
imp 5926 6
imp 214 5927
imp 5928 6
imp 5929 6
all 5930
imp 5931 6
imp 5932 6
all 5933
imp 5934 6
imp 199 5935
all 5936
imp 5937 6
imp 194 5938
imp 5939 6
imp 5940 6
imp 178 5941
imp 5942 6
imp 5943 6
all 5944
imp 5945 6
imp 5946 6
all 5947
imp 5948 6
imp 163 5949
imp 148 5950
all 5951
all 5952
imp 5953 463
imp 5954 6
imp 5955 6
imp 143 5956
imp 5957 6
imp 5958 6
all 5959
imp 5960 6
imp 5961 6
all 5962
imp 5963 6
imp 5964 6
all 5965
imp 5966 6
imp 5967 6
all 5968
imp 5969 6
imp 5970 6
all 5971
imp 5972 6
imp 5973 6
all 5974
imp 5975 6
imp 5976 6
all 5977
imp 5978 6
imp 5979 6
all 5980
imp 5981 6
imp 5982 6
imp 997 5983
imp 5984 6
imp 5985 6
all 5986
imp 5987 6
imp 997 5988
imp 993 5989
imp 940 5990
imp 5903 5991
imp 1017 5992
all 5993
all 5994
all 5995
all 5996
all 5997
all 5998
all 5999
all 6000
all 6001
spec 1028 35 3425
spec 6002 84 6003
spec 5889 393 6004
spec 5761 217 6005
spec 5631 25 6006
spec 5489 18 6007
spec 5353 10 6008
spec 5091 62 6009
spec 4895 4 6010
spec 4780 0 6011
spec 4693 2 6012
mp 1017 6013 3425
mp 869 6014 3425
mp 940 6015 3425
mp 993 6016 3425
mp 997 6017 3425
intro 6018
gen 6019
mp 3451 4638 6020
intro 6021
intro 6022
intro 6023
intro 6024
intro 6025
gen 6026
gen 6027
gen 6028
gen 6029
gen 6030
gen 6031
gen 6032
gen 6033
gen 6034
gen 6035
mp 1215 3450 6036
intro 6037
all 4778
all 4892
all 6040
all 5087
all 6042
all 6043
all 5348
all 6045
all 6046
all 6047
all 5483
all 6049
all 6050
all 6051
all 6052
all 5624
all 6054
all 6055
all 6056
all 6057
all 6058
all 5753
all 6060
all 6061
all 6062
all 6063
all 6064
all 6065
all 5880
all 6067
all 6068
all 6069
all 6070
all 6071
all 6072
all 6073
all 5992
all 6075
all 6076
all 6077
all 6078
all 6079
all 6080
all 6081
all 6082
spec 1016 35 3425
spec 6083 84 6084
spec 6074 393 6085
spec 6066 217 6086
spec 6059 25 6087
spec 6053 18 6088
spec 6048 10 6089
spec 6044 62 6090
spec 6041 4 6091
spec 6039 0 6092
spec 4692 2 6093
intro 6094
gen 6095
gen 6096
gen 6097
gen 6098
gen 6099
gen 6100
gen 6101
gen 6102
gen 6103
gen 6104
gen 6105
mp 1029 6038 6106
intro 6107
all 3699
imp 543 132
all 6110
all 6111
all 6112
all 6113
imp 6114 6
imp 538 6115
imp 6116 6
imp 6117 6
imp 34 6118
imp 6119 6
imp 628 300
imp 6121 6
imp 6122 6
imp 613 6123
imp 6124 6
imp 6125 6
all 6126
imp 6127 6
imp 6128 6
all 6129
imp 6130 6
imp 6131 6
all 6132
imp 6133 6
imp 6134 6
all 6135
imp 6136 6
imp 6137 337
imp 6138 6
imp 6139 6
imp 214 6140
imp 6141 6
imp 6142 6
all 6143
imp 6144 6
imp 6145 6
all 6146
imp 6147 6
imp 593 6148
all 6149
imp 6150 6
imp 588 6151
imp 6152 6
imp 6153 6
imp 178 6154
imp 6155 6
imp 6156 6
all 6157
imp 6158 6
imp 6159 6
all 6160
imp 6161 6
imp 163 6162
imp 572 6163
all 6164
all 6165
* 715 116
s 6167
= 64 6168
imp 6169 6
all 6170
imp 6171 6
* 722 122
s 6173
* 6174 0
+ 6175 4
= 2 6176
imp 6177 6
imp 6172 6178
imp 6179 6
imp 432 6180
imp 417 6181
imp 402 6182
imp 714 6183
all 6184
all 6185
all 6186
all 6187
imp 6188 6
imp 710 6189
imp 6190 6
imp 6191 6
imp 178 6192
imp 6193 6
imp 6194 6
imp 6166 6195
imp 6196 6
imp 6197 6
imp 6120 6198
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
imp 6209 6
all 6210
imp 6211 6
imp 6212 6
all 6213
imp 6214 6
imp 6215 6
all 6216
imp 6217 6
imp 6218 6
all 6219
imp 6220 6
imp 6221 6
all 6222
imp 6223 6
imp 6224 6
imp 14 6225
imp 6226 6
imp 6227 6
all 6228
imp 6229 6
imp 9 6230
all 6231
imp 1424 557
all 6233
all 6234
all 6235
all 6236
imp 6237 6
imp 1652 6238
imp 6239 6
imp 6240 6
imp 34 6241
imp 6242 6
imp 1734 650
imp 6244 6
imp 6245 6
imp 1719 6246
imp 6247 6
imp 6248 6
all 6249
imp 6250 6
imp 6251 6
all 6252
imp 6253 6
imp 6254 6
all 6255
imp 6256 6
imp 6257 6
all 6258
imp 6259 6
imp 6260 337
imp 6261 6
imp 6262 6
imp 214 6263
imp 6264 6
imp 6265 6
all 6266
imp 6267 6
imp 6268 6
all 6269
imp 6270 6
imp 1700 6271
all 6272
imp 6273 6
imp 1696 6274
imp 6275 6
imp 6276 6
imp 178 6277
imp 6278 6
imp 6279 6
all 6280
imp 6281 6
imp 6282 6
all 6283
imp 6284 6
imp 163 6285
imp 1680 6286
all 6287
all 6288
* 1820 57
s 6290
= 64 6291
imp 6292 6
all 6293
imp 6294 6
* 1425 144
s 6296
* 6297 0
+ 6298 4
= 2 6299
imp 6300 6
imp 6295 6301
imp 6302 6
imp 432 6303
imp 417 6304
imp 402 6305
imp 1819 6306
all 6307
all 6308
all 6309
all 6310
imp 6311 6
imp 1815 6312
imp 6313 6
imp 6314 6
imp 178 6315
imp 6316 6
imp 6317 6
imp 6289 6318
imp 6319 6
imp 6320 6
imp 6243 6321
imp 6322 6
imp 6323 6
all 6324
imp 6325 6
imp 6326 6
all 6327
imp 6328 6
imp 6329 6
all 6330
imp 6331 6
imp 6332 6
all 6333
imp 6334 6
imp 6335 6
all 6336
imp 6337 6
imp 6338 6
all 6339
imp 6340 6
imp 6341 6
all 6342
imp 6343 6
imp 6344 6
all 6345
imp 6346 6
imp 6347 6
imp 523 6348
imp 6349 6
imp 519 6350
imp 504 6351
all 6352
all 6353
imp 6354 6
all 6355
imp 6356 6
imp 6357 6
all 6358
imp 6359 6
imp 6232 6360
all 6361
all 6362
* 589 144
* 6364 116
s 6365
= 64 6366
imp 6367 6
all 6368
imp 6369 6
* 539 116
* 6371 122
s 6372
* 6373 0
+ 6374 4
= 2 6375
imp 6376 6
imp 6370 6377
imp 6378 6
imp 432 6379
imp 417 6380
imp 402 6381
imp 1424 6382
all 6383
all 6384
all 6385
all 6386
imp 6387 6
imp 1420 6388
imp 6389 6
imp 6390 6
imp 178 6391
imp 6392 6
imp 6393 6
imp 3778 6394
imp 6395 6
imp 6396 6
imp 3732 6397
imp 6398 6
imp 6399 6
all 6400
imp 6401 6
imp 6402 6
all 6403
imp 6404 6
imp 6405 6
all 6406
imp 6407 6
imp 6408 6
all 6409
imp 6410 6
imp 6411 6
all 6412
imp 6413 6
imp 6414 6
all 6415
imp 6416 6
imp 6417 6
all 6418
imp 6419 6
imp 6420 6
all 6421
imp 6422 6
imp 6423 6
imp 14 6424
imp 6425 6
imp 6426 6
all 6427
imp 6428 6
imp 9 6429
all 6430
* 271 195
* 6432 57
s 6433
= 64 6434
imp 6435 6
all 6436
imp 6437 6
* 277 57
* 6439 144
s 6440
* 6441 0
+ 6442 4
= 2 6443
imp 6444 6
imp 6438 6445
imp 6446 6
imp 432 6447
imp 417 6448
imp 402 6449
imp 2177 6450
all 6451
all 6452
all 6453
all 6454
imp 6455 6
imp 2173 6456
imp 6457 6
imp 6458 6
imp 178 6459
imp 6460 6
imp 6461 6
imp 2161 6462
imp 6463 6
imp 6464 6
imp 2057 6465
imp 6466 6
imp 6467 6
all 6468
imp 6469 6
imp 6470 6
all 6471
imp 6472 6
imp 6473 6
all 6474
imp 6475 6
imp 6476 6
all 6477
imp 6478 6
imp 6479 6
all 6480
imp 6481 6
imp 6482 6
all 6483
imp 6484 6
imp 6485 6
all 6486
imp 6487 6
imp 6488 6
all 6489
imp 6490 6
imp 6491 6
imp 523 6492
imp 6493 6
imp 519 6494
imp 504 6495
all 6496
all 6497
imp 6498 6
all 6499
imp 6500 6
imp 6501 6
all 6502
imp 6503 6
imp 6431 6504
all 6505
all 6506
all 6507
= 56 4162
imp 6509 6
all 6510
imp 6511 6
+ 4167 10
= 1710 6513
imp 6514 6
all 6515
imp 6516 6
imp 6517 6
imp 6512 6518
imp 6519 6
* 219 597
s 6521
= 64 6522
imp 6523 6
all 6524
imp 6525 6
* 2 6522
+ 6527 62
= 604 6528
imp 6529 6
all 6530
imp 6531 6
imp 6532 6
imp 6526 6533
imp 6534 6
imp 6535 300
imp 6536 6
imp 6537 6
imp 6520 6538
imp 6539 6
imp 6540 6
all 6541
imp 6542 6
imp 6543 6
all 6544
imp 6545 6
imp 6546 6
all 6547
imp 6548 6
imp 6549 6
all 6550
imp 6551 6
imp 6552 337
imp 6553 6
imp 6554 6
imp 214 6555
imp 6556 6
imp 6557 6
all 6558
imp 6559 6
imp 6560 6
all 6561
imp 6562 6
imp 199 6563
all 6564
imp 6565 6
imp 194 6566
imp 6567 6
imp 6568 6
imp 178 6569
imp 6570 6
imp 6571 6
all 6572
imp 6573 6
imp 6574 6
all 6575
imp 6576 6
imp 163 6577
imp 1680 6578
all 6579
all 6580
imp 1819 451
all 6582
all 6583
all 6584
all 6585
imp 6586 6
imp 1815 6587
imp 6588 6
imp 6589 6
imp 178 6590
imp 6591 6
imp 6592 6
imp 6581 6593
imp 6594 6
imp 6595 6
imp 143 6596
imp 6597 6
imp 6598 6
all 6599
imp 6600 6
imp 6601 6
all 6602
imp 6603 6
imp 6604 6
all 6605
imp 6606 6
imp 6607 6
all 6608
imp 6609 6
imp 6610 6
all 6611
imp 6612 6
imp 6613 6
all 6614
imp 6615 6
imp 6616 6
all 6617
imp 6618 6
imp 6619 6
all 6620
imp 6621 6
imp 6622 6
imp 14 6623
imp 6624 6
imp 6625 6
all 6626
imp 6627 6
imp 9 6628
all 6629
= 56 2906
imp 6631 6
all 6632
imp 6633 6
+ 2911 10
= 2446 6635
imp 6636 6
all 6637
imp 6638 6
imp 6639 6
imp 6634 6640
imp 6641 6
* 596 1316
s 6643
= 64 6644
imp 6645 6
all 6646
imp 6647 6
* 2 6644
+ 6649 62
= 1710 6650
imp 6651 6
all 6652
imp 6653 6
imp 6654 6
imp 6648 6655
imp 6656 6
imp 6657 650
imp 6658 6
imp 6659 6
imp 6642 6660
imp 6661 6
imp 6662 6
all 6663
imp 6664 6
imp 6665 6
all 6666
imp 6667 6
imp 6668 6
all 6669
imp 6670 6
imp 6671 6
all 6672
imp 6673 6
imp 6674 337
imp 6675 6
imp 6676 6
imp 214 6677
imp 6678 6
imp 6679 6
all 6680
imp 6681 6
imp 6682 6
all 6683
imp 6684 6
imp 593 6685
all 6686
imp 6687 6
imp 588 6688
imp 6689 6
imp 6690 6
imp 178 6691
imp 6692 6
imp 6693 6
all 6694
imp 6695 6
imp 6696 6
all 6697
imp 6698 6
imp 163 6699
imp 2416 6700
all 6701
all 6702
imp 2532 733
all 6704
all 6705
all 6706
all 6707
imp 6708 6
imp 2528 6709
imp 6710 6
imp 6711 6
imp 178 6712
imp 6713 6
imp 6714 6
imp 6703 6715
imp 6716 6
imp 6717 6
imp 568 6718
imp 6719 6
imp 6720 6
all 6721
imp 6722 6
imp 6723 6
all 6724
imp 6725 6
imp 6726 6
all 6727
imp 6728 6
imp 6729 6
all 6730
imp 6731 6
imp 6732 6
all 6733
imp 6734 6
imp 6735 6
all 6736
imp 6737 6
imp 6738 6
all 6739
imp 6740 6
imp 6741 6
all 6742
imp 6743 6
imp 6744 6
imp 523 6745
imp 6746 6
imp 519 6747
imp 504 6748
all 6749
all 6750
imp 6751 6
all 6752
imp 6753 6
imp 6754 6
all 6755
imp 6756 6
imp 6630 6757
all 6758
all 6759
all 6760
all 6761
imp 148 4075
all 6763
all 6764
imp 6765 463
imp 6766 6
imp 6767 6
imp 143 6768
imp 6769 6
imp 6770 6
all 6771
imp 6772 6
imp 6773 6
all 6774
imp 6775 6
imp 6776 6
all 6777
imp 6778 6
imp 6779 6
all 6780
imp 6781 6
imp 6782 6
all 6783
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
imp 14 6795
imp 6796 6
imp 6797 6
all 6798
imp 6799 6
imp 9 6800
all 6801
imp 572 2768
all 6803
all 6804
imp 6805 745
imp 6806 6
imp 6807 6
imp 568 6808
imp 6809 6
imp 6810 6
all 6811
imp 6812 6
imp 6813 6
all 6814
imp 6815 6
imp 6816 6
all 6817
imp 6818 6
imp 6819 6
all 6820
imp 6821 6
imp 6822 6
all 6823
imp 6824 6
imp 6825 6
all 6826
imp 6827 6
imp 6828 6
all 6829
imp 6830 6
imp 6831 6
all 6832
imp 6833 6
imp 6834 6
imp 523 6835
imp 6836 6
imp 519 6837
imp 504 6838
all 6839
all 6840
imp 6841 6
all 6842
imp 6843 6
imp 6844 6
all 6845
imp 6846 6
imp 6802 6847
all 6848
all 6849
all 6850
all 6851
all 6852
= 1710 246
imp 6854 6
all 6855
imp 6856 6
imp 6857 6
imp 243 6858
imp 6859 6
imp 6860 300
imp 6861 6
imp 6862 6
imp 4160 6863
imp 6864 6
imp 6865 6
all 6866
imp 6867 6
imp 6868 6
all 6869
imp 6870 6
imp 6871 6
all 6872
imp 6873 6
imp 6874 6
all 6875
imp 6876 6
imp 6877 337
imp 6878 6
imp 6879 6
imp 214 6880
imp 6881 6
imp 6882 6
all 6883
imp 6884 6
imp 6885 6
all 6886
imp 6887 6
imp 199 6888
all 6889
imp 6890 6
imp 194 6891
imp 6892 6
imp 6893 6
imp 178 6894
imp 6895 6
imp 6896 6
all 6897
imp 6898 6
imp 6899 6
all 6900
imp 6901 6
imp 163 6902
imp 148 6903
all 6904
all 6905
imp 6906 463
imp 6907 6
imp 6908 6
imp 143 6909
imp 6910 6
imp 6911 6
all 6912
imp 6913 6
imp 6914 6
all 6915
imp 6916 6
imp 6917 6
all 6918
imp 6919 6
imp 6920 6
all 6921
imp 6922 6
imp 6923 6
all 6924
imp 6925 6
imp 6926 6
all 6927
imp 6928 6
imp 6929 6
all 6930
imp 6931 6
imp 6932 6
all 6933
imp 6934 6
imp 6935 6
imp 14 6936
imp 6937 6
imp 6938 6
all 6939
imp 6940 6
imp 9 6941
all 6942
= 2446 621
imp 6944 6
all 6945
imp 6946 6
imp 6947 6
imp 619 6948
imp 6949 6
imp 6950 650
imp 6951 6
imp 6952 6
imp 2904 6953
imp 6954 6
imp 6955 6
all 6956
imp 6957 6
imp 6958 6
all 6959
imp 6960 6
imp 6961 6
all 6962
imp 6963 6
imp 6964 6
all 6965
imp 6966 6
imp 6967 337
imp 6968 6
imp 6969 6
imp 214 6970
imp 6971 6
imp 6972 6
all 6973
imp 6974 6
imp 6975 6
all 6976
imp 6977 6
imp 593 6978
all 6979
imp 6980 6
imp 588 6981
imp 6982 6
imp 6983 6
imp 178 6984
imp 6985 6
imp 6986 6
all 6987
imp 6988 6
imp 6989 6
all 6990
imp 6991 6
imp 163 6992
imp 572 6993
all 6994
all 6995
imp 6996 745
imp 6997 6
imp 6998 6
imp 568 6999
imp 7000 6
imp 7001 6
all 7002
imp 7003 6
imp 7004 6
all 7005
imp 7006 6
imp 7007 6
all 7008
imp 7009 6
imp 7010 6
all 7011
imp 7012 6
imp 7013 6
all 7014
imp 7015 6
imp 7016 6
all 7017
imp 7018 6
imp 7019 6
all 7020
imp 7021 6
imp 7022 6
all 7023
imp 7024 6
imp 7025 6
imp 523 7026
imp 7027 6
imp 519 7028
imp 504 7029
all 7030
all 7031
imp 7032 6
all 7033
imp 7034 6
imp 7035 6
all 7036
imp 7037 6
imp 6943 7038
all 7039
all 7040
all 7041
all 7042
all 7043
all 7044
imp 4292 303
imp 7046 6
imp 7047 6
all 7048
imp 7049 6
imp 7050 6
all 7051
imp 7052 6
imp 7053 6
all 7054
imp 7055 6
imp 7056 6
all 7057
imp 7058 6
imp 7059 337
imp 7060 6
imp 7061 6
imp 214 7062
imp 7063 6
imp 7064 6
all 7065
imp 7066 6
imp 7067 6
all 7068
imp 7069 6
imp 199 7070
all 7071
imp 7072 6
imp 194 7073
imp 7074 6
imp 7075 6
imp 178 7076
imp 7077 6
imp 7078 6
all 7079
imp 7080 6
imp 7081 6
all 7082
imp 7083 6
imp 163 7084
imp 148 7085
all 7086
all 7087
imp 7088 463
imp 7089 6
imp 7090 6
imp 143 7091
imp 7092 6
imp 7093 6
all 7094
imp 7095 6
imp 7096 6
all 7097
imp 7098 6
imp 7099 6
all 7100
imp 7101 6
imp 7102 6
all 7103
imp 7104 6
imp 7105 6
all 7106
imp 7107 6
imp 7108 6
all 7109
imp 7110 6
imp 7111 6
all 7112
imp 7113 6
imp 7114 6
all 7115
imp 7116 6
imp 7117 6
imp 14 7118
imp 7119 6
imp 7120 6
all 7121
imp 7122 6
imp 9 7123
all 7124
imp 3063 653
imp 7126 6
imp 7127 6
all 7128
imp 7129 6
imp 7130 6
all 7131
imp 7132 6
imp 7133 6
all 7134
imp 7135 6
imp 7136 6
all 7137
imp 7138 6
imp 7139 337
imp 7140 6
imp 7141 6
imp 214 7142
imp 7143 6
imp 7144 6
all 7145
imp 7146 6
imp 7147 6
all 7148
imp 7149 6
imp 593 7150
all 7151
imp 7152 6
imp 588 7153
imp 7154 6
imp 7155 6
imp 178 7156
imp 7157 6
imp 7158 6
all 7159
imp 7160 6
imp 7161 6
all 7162
imp 7163 6
imp 163 7164
imp 572 7165
all 7166
all 7167
imp 7168 745
imp 7169 6
imp 7170 6
imp 568 7171
imp 7172 6
imp 7173 6
all 7174
imp 7175 6
imp 7176 6
all 7177
imp 7178 6
imp 7179 6
all 7180
imp 7181 6
imp 7182 6
all 7183
imp 7184 6
imp 7185 6
all 7186
imp 7187 6
imp 7188 6
all 7189
imp 7190 6
imp 7191 6
all 7192
imp 7193 6
imp 7194 6
all 7195
imp 7196 6
imp 7197 6
imp 523 7198
imp 7199 6
imp 519 7200
imp 504 7201
all 7202
all 7203
imp 7204 6
all 7205
imp 7206 6
imp 7207 6
all 7208
imp 7209 6
imp 7125 7210
all 7211
all 7212
all 7213
all 7214
all 7215
all 7216
all 7217
= 2895 229
imp 7219 6
all 7220
imp 7221 6
imp 7222 6
imp 226 7223
imp 7224 6
imp 7225 303
imp 7226 6
imp 7227 6
all 7228
imp 7229 6
imp 7230 6
all 7231
imp 7232 6
imp 7233 6
all 7234
imp 7235 6
imp 7236 6
all 7237
imp 7238 6
imp 7239 337
imp 7240 6
imp 7241 6
imp 214 7242
imp 7243 6
imp 7244 6
all 7245
imp 7246 6
imp 7247 6
all 7248
imp 7249 6
imp 199 7250
all 7251
imp 7252 6
imp 194 7253
imp 7254 6
imp 7255 6
imp 178 7256
imp 7257 6
imp 7258 6
all 7259
imp 7260 6
imp 7261 6
all 7262
imp 7263 6
imp 163 7264
imp 148 7265
all 7266
all 7267
imp 7268 463
imp 7269 6
imp 7270 6
imp 143 7271
imp 7272 6
imp 7273 6
all 7274
imp 7275 6
imp 7276 6
all 7277
imp 7278 6
imp 7279 6
all 7280
imp 7281 6
imp 7282 6
all 7283
imp 7284 6
imp 7285 6
all 7286
imp 7287 6
imp 7288 6
all 7289
imp 7290 6
imp 7291 6
all 7292
imp 7293 6
imp 7294 6
all 7295
imp 7296 6
imp 7297 6
imp 14 7298
imp 7299 6
imp 7300 6
all 7301
imp 7302 6
imp 9 7303
all 7304
= 3198 606
imp 7306 6
all 7307
imp 7308 6
imp 7309 6
imp 603 7310
imp 7311 6
imp 7312 653
imp 7313 6
imp 7314 6
all 7315
imp 7316 6
imp 7317 6
all 7318
imp 7319 6
imp 7320 6
all 7321
imp 7322 6
imp 7323 6
all 7324
imp 7325 6
imp 7326 337
imp 7327 6
imp 7328 6
imp 214 7329
imp 7330 6
imp 7331 6
all 7332
imp 7333 6
imp 7334 6
all 7335
imp 7336 6
imp 593 7337
all 7338
imp 7339 6
imp 588 7340
imp 7341 6
imp 7342 6
imp 178 7343
imp 7344 6
imp 7345 6
all 7346
imp 7347 6
imp 7348 6
all 7349
imp 7350 6
imp 163 7351
imp 572 7352
all 7353
all 7354
imp 7355 745
imp 7356 6
imp 7357 6
imp 568 7358
imp 7359 6
imp 7360 6
all 7361
imp 7362 6
imp 7363 6
all 7364
imp 7365 6
imp 7366 6
all 7367
imp 7368 6
imp 7369 6
all 7370
imp 7371 6
imp 7372 6
all 7373
imp 7374 6
imp 7375 6
all 7376
imp 7377 6
imp 7378 6
all 7379
imp 7380 6
imp 7381 6
all 7382
imp 7383 6
imp 7384 6
imp 523 7385
imp 7386 6
imp 519 7387
imp 504 7388
all 7389
all 7390
imp 7391 6
all 7392
imp 7393 6
imp 7394 6
all 7395
imp 7396 6
imp 7305 7397
all 7398
all 7399
all 7400
all 7401
all 7402
all 7403
all 7404
all 7405
spec 797 393 3425
spec 7406 217 7407
spec 7218 25 7408
spec 7045 18 7409
spec 6853 10 7410
spec 6762 62 7411
spec 6508 4 7412
spec 6363 0 7413
spec 6109 2 7414
intro 7415
gen 7416
gen 7417
gen 7418
gen 7419
gen 7420
gen 7421
gen 7422
gen 7423
gen 7424
mp 808 6108 7425"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n20 : Nat, ((n14 = ((n20 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n20 : Nat, ((n14 = ((n20 * (Nat.succ ((Nat.succ n5) * n15))) + n10)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n20) + n24) = n5) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n13))) → False)) → False) → (((∀ n24 : Nat, ((n12 = ((n24 * (Nat.succ ((Nat.succ n20) * n13))) + n21)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n15))) → False)) → False) → (((∀ n24 : Nat, ((n14 = ((n24 * (Nat.succ ((Nat.succ n20) * n15))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) → False)) → False) → (((∀ n24 : Nat, ((n14 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ n7)) → False)) → False) → ((n23 = (((Nat.succ n7) * n22) + n21)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n20) * n17))) + n21)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ 0) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n5) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n21)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n24) + n25) = n5) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) → False)) → False) → (((∀ n31 : Nat, ((n0 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, ((((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) → False)) → False) → (((∀ n31 : Nat, ((n2 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) + n28)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ n24) * n13))) → False)) → False) → (((∀ n31 : Nat, ((n12 = ((n31 * (Nat.succ ((Nat.succ n24) * n13))) + n29)) → False)) → False) → False)) → False) → ((((((((∀ n31 : Nat, (((n29 + n31) = n7) → False)) → False) → ((n29 + n30) = n7)) → ((((∀ n31 : Nat, (((n7 + n31) = n29) → False)) → False) → (n30 = 0)) → False)) → False) → ((n26 = ((n27 * n29) + (n28 * n30))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ (n25 + n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 + n26))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n11) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n11)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n20) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n17))) → False)) → False) → (((∀ n24 : Nat, ((n16 = ((n24 * (Nat.succ ((Nat.succ n20) * n17))) + n21)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n20) * n19))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n23 = (((Nat.succ ((n5 * n6) * n7)) * n22) + n21)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n9) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n8) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15))) → False)) → False) → (((∀ n26 : Nat, ((n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ n7)) → False)) → False) → ((n25 = (((Nat.succ n7) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n5) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) → False)) → False) → (((∀ n33 : Nat, ((n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) → False)) → False) → (((∀ n33 : Nat, ((n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15))) → False)) → False) → (((∀ n33 : Nat, ((n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)) → False)) → False) → False)) → False) → ((((((((∀ n33 : Nat, (((n31 + n33) = n7) → False)) → False) → ((n31 + n32) = n7)) → ((((∀ n33 : Nat, (((n7 + n33) = n31) → False)) → False) → (n32 = 0)) → False)) → False) → ((n28 = ((n29 * n31) + (n30 * n32))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n26 : Nat, ((n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n4) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n3))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((n13 + n14) + n15) = n6) → False)) → False) → (((n13 * n14) = 0) → False)) → False))))))))) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ n7))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ n7)))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ ((n5 * n6) * n7)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ ((n5 * n6) * n7))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n8) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n9) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n20 : Nat, ((n14 = ((n20 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n20 : Nat, ((n14 = ((n20 * (Nat.succ ((Nat.succ n5) * n15))) + n10)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n20) + n24) = n5) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n13))) → False)) → False) → (((∀ n24 : Nat, ((n12 = ((n24 * (Nat.succ ((Nat.succ n20) * n13))) + n21)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n15))) → False)) → False) → (((∀ n24 : Nat, ((n14 = ((n24 * (Nat.succ ((Nat.succ n20) * n15))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) → False)) → False) → (((∀ n24 : Nat, ((n14 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ n7)) → False)) → False) → ((n23 = (((Nat.succ n7) * n22) + n21)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n20) * n17))) + n21)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ 0) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n5) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n21)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n24) + n25) = n5) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) → False)) → False) → (((∀ n31 : Nat, ((n0 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, ((((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) → False)) → False) → (((∀ n31 : Nat, ((n2 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) + n28)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ n24) * n13))) → False)) → False) → (((∀ n31 : Nat, ((n12 = ((n31 * (Nat.succ ((Nat.succ n24) * n13))) + n29)) → False)) → False) → False)) → False) → ((((((((∀ n31 : Nat, (((n29 + n31) = n7) → False)) → False) → ((n29 + n30) = n7)) → ((((∀ n31 : Nat, (((n7 + n31) = n29) → False)) → False) → (n30 = 0)) → False)) → False) → ((n26 = ((n27 * n29) + (n28 * n30))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ (n25 + n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 + n26))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n11) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n11)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n20) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n17))) → False)) → False) → (((∀ n24 : Nat, ((n16 = ((n24 * (Nat.succ ((Nat.succ n20) * n17))) + n21)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n20) * n19))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n23 = (((Nat.succ ((n5 * n6) * n7)) * n22) + n21)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n4) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((n12 + n13) + n14) = n6) → False)) → False) → (((n12 * n13) = 0) → False)) → False))))))))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n7))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n7)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ ((n5 * n6) * n7)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ ((n5 * n6) * n7))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15))) → False)) → False) → (((∀ n26 : Nat, ((n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ n7)) → False)) → False) → ((n25 = (((Nat.succ n7) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n5) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) → False)) → False) → (((∀ n33 : Nat, ((n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) → False)) → False) → (((∀ n33 : Nat, ((n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15))) → False)) → False) → (((∀ n33 : Nat, ((n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)) → False)) → False) → False)) → False) → ((((((((∀ n33 : Nat, (((n31 + n33) = n7) → False)) → False) → ((n31 + n32) = n7)) → ((((∀ n33 : Nat, (((n7 + n33) = n31) → False)) → False) → (n32 = 0)) → False)) → False) → ((n28 = ((n29 * n31) + (n30 * n32))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n26 : Nat, ((n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n9)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n8)) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n20 : Nat, (n14 = ((n20 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n10) + n20) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n20 : Nat, (n14 = ((n20 * (Nat.succ ((Nat.succ n5) * n15))) + n10)))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n20) + n24) = n5)) → (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n13)))) ∧ (∃ n24 : Nat, (n12 = ((n24 * (Nat.succ ((Nat.succ n20) * n13))) + n21)))) → (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n15)))) ∧ (∃ n24 : Nat, (n14 = ((n24 * (Nat.succ ((Nat.succ n20) * n15))) + n22)))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n15)))) ∧ (∃ n24 : Nat, (n14 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ n7))) ∧ (n23 = (((Nat.succ n7) * n22) + n21))))))))))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n20) * n17))) + n21)))) → (∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ 0) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + 0)))) ∧ (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n5) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n21)))) ∧ (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n24) + n25) = n5)) → (∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1)))) ∧ (∃ n31 : Nat, (n0 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) + n27)))) ∧ (((∃ n31 : Nat, (((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3)))) ∧ (∃ n31 : Nat, (n2 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) + n28)))) ∧ (((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ n24) * n13)))) ∧ (∃ n31 : Nat, (n12 = ((n31 * (Nat.succ ((Nat.succ n24) * n13))) + n29)))) ∧ ((((∃ n31 : Nat, ((n29 + n31) = n7)) → ((n29 + n30) = n7)) ∧ ((∃ n31 : Nat, ((n7 + n31) = n29)) → (n30 = 0))) ∧ (n26 = ((n27 * n29) + (n28 * n30))))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ (n25 + n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 + n26))))))))))))))))))) ∧ (((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n11) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n11)))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n20) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n17)))) ∧ (∃ n24 : Nat, (n16 = ((n24 * (Nat.succ ((Nat.succ n20) * n17))) + n21)))) → (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n20) * n19))) + n22)))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n23 = (((Nat.succ ((n5 * n6) * n7)) * n22) + n21))))))))))))))))))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n9)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n8)) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15)))) ∧ (∃ n26 : Nat, (n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ n7))) ∧ (n25 = (((Nat.succ n7) * n24) + n23))))))))))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)))) ∧ (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n5)) → (∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1)))) ∧ (∃ n33 : Nat, (n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)))) ∧ (((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3)))) ∧ (∃ n33 : Nat, (n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)))) ∧ (((∃ n33 : Nat, (((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15)))) ∧ (∃ n33 : Nat, (n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)))) ∧ ((((∃ n33 : Nat, ((n31 + n33) = n7)) → ((n31 + n32) = n7)) ∧ ((∃ n33 : Nat, ((n7 + n33) = n31)) → (n32 = 0))) ∧ (n28 = ((n29 * n31) + (n30 * n32))))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))))))))))))))))))) ∧ (((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n26 : Nat, (n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23))))))))))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n4)) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n1))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n3))) + n14)))) → ((∃ n15 : Nat, (((n13 + n14) + n15) = n6)) ∧ ((n13 * n14) = 0)))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ n7))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ n7)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ ((n5 * n6) * n7)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ ((n5 * n6) * n7))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n9)))))))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n8)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n9)) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n20 : Nat, (n14 = ((n20 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n10) + n20) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n20 : Nat, (n14 = ((n20 * (Nat.succ ((Nat.succ n5) * n15))) + n10)))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n20) + n24) = n5)) → (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n13)))) ∧ (∃ n24 : Nat, (n12 = ((n24 * (Nat.succ ((Nat.succ n20) * n13))) + n21)))) → (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n15)))) ∧ (∃ n24 : Nat, (n14 = ((n24 * (Nat.succ ((Nat.succ n20) * n15))) + n22)))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n15)))) ∧ (∃ n24 : Nat, (n14 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ n7))) ∧ (n23 = (((Nat.succ n7) * n22) + n21))))))))))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n20) * n17))) + n21)))) → (∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ 0) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + 0)))) ∧ (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n5) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n21)))) ∧ (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n24) + n25) = n5)) → (∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1)))) ∧ (∃ n31 : Nat, (n0 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) + n27)))) ∧ (((∃ n31 : Nat, (((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3)))) ∧ (∃ n31 : Nat, (n2 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) + n28)))) ∧ (((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ n24) * n13)))) ∧ (∃ n31 : Nat, (n12 = ((n31 * (Nat.succ ((Nat.succ n24) * n13))) + n29)))) ∧ ((((∃ n31 : Nat, ((n29 + n31) = n7)) → ((n29 + n30) = n7)) ∧ ((∃ n31 : Nat, ((n7 + n31) = n29)) → (n30 = 0))) ∧ (n26 = ((n27 * n29) + (n28 * n30))))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ (n25 + n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 + n26))))))))))))))))))) ∧ (((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n11) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n11)))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n20) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n17)))) ∧ (∃ n24 : Nat, (n16 = ((n24 * (Nat.succ ((Nat.succ n20) * n17))) + n21)))) → (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n20) * n19))) + n22)))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n23 = (((Nat.succ ((n5 * n6) * n7)) * n22) + n21)))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n4)) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) + n13)))) → ((∃ n14 : Nat, (((n12 + n13) + n14) = n6)) ∧ ((n12 * n13) = 0)))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n7))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n7)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ ((n5 * n6) * n7)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ ((n5 * n6) * n7))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15)))) ∧ (∃ n26 : Nat, (n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ n7))) ∧ (n25 = (((Nat.succ n7) * n24) + n23))))))))))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)))) ∧ (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n5)) → (∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1)))) ∧ (∃ n33 : Nat, (n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)))) ∧ (((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3)))) ∧ (∃ n33 : Nat, (n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)))) ∧ (((∃ n33 : Nat, (((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15)))) ∧ (∃ n33 : Nat, (n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)))) ∧ ((((∃ n33 : Nat, ((n31 + n33) = n7)) → ((n31 + n32) = n7)) ∧ ((∃ n33 : Nat, ((n7 + n33) = n31)) → (n32 = 0))) ∧ (n28 = ((n29 * n31) + (n30 * n32))))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))))))))))))))))))) ∧ (((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n26 : Nat, (n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23))))))))))))))))))))))))))))))))))))))))))))) :=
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
