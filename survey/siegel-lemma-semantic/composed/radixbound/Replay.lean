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
v n3
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n4
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n1
s 22
+ 23 2
v n7
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 12
+ 43 2
v n11
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 4
+ 51 2
v n9
* 43 53
s 54
= 52 55
imp 56 8
all 57
imp 58 8
v n10
* 2 55
+ 61 4
= 60 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 59 67
imp 68 8
v n2
s 70
+ 71 2
* 43 25
s 73
= 72 74
imp 75 8
all 76
imp 77 8
v n8
* 2 74
+ 80 70
= 79 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 78 86
imp 87 8
s 43
* 89 25
s 90
= 24 91
imp 92 8
all 93
imp 94 8
* 2 91
+ 96 22
= 79 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
v n12
= 52 105
imp 106 8
all 107
imp 108 8
* 45 22
+ 110 70
= 2 111
imp 112 8
imp 109 113
imp 114 8
imp 104 115
imp 88 116
imp 69 117
imp 50 118
all 119
all 120
all 121
all 122
imp 123 8
imp 42 124
imp 125 8
imp 126 8
imp 21 127
imp 128 8
* 26 4
s 130
= 72 131
imp 132 8
all 133
imp 134 8
* 2 131
+ 136 70
= 12 137
imp 138 8
all 139
imp 140 8
imp 141 8
imp 135 142
imp 143 8
= 44 45
imp 145 8
all 146
imp 147 8
imp 148 118
all 149
all 150
all 151
all 152
imp 153 8
imp 144 154
imp 155 8
imp 156 8
imp 21 157
imp 158 8
imp 144 159
imp 129 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
s 1
+ 170 2
* 1 22
s 172
= 171 173
imp 174 8
all 175
imp 176 8
* 2 173
+ 178 1
= 70 179
imp 180 8
all 181
imp 182 8
imp 183 8
imp 177 184
imp 185 8
= 72 45
imp 187 8
all 188
imp 189 8
* 71 4
s 191
= 24 192
imp 193 8
all 194
imp 195 8
* 2 192
+ 197 22
= 12 198
imp 199 8
all 200
imp 201 8
imp 202 8
imp 196 203
imp 204 8
* 22 105
s 206
+ 207 2
s 71
* 209 4
s 210
= 208 211
imp 212 8
all 213
imp 214 8
* 2 211
+ 216 206
= 12 217
imp 218 8
all 219
imp 220 8
imp 221 8
imp 215 222
imp 223 8
imp 205 224
imp 190 225
all 226
all 227
s 53
* 229 22
s 230
= 52 231
imp 232 8
all 233
imp 234 8
* 2 231
+ 236 4
= 70 237
imp 238 8
all 239
imp 240 8
imp 241 8
imp 235 242
imp 243 8
imp 244 8
imp 228 245
imp 246 8
imp 247 8
imp 186 248
imp 249 8
imp 250 8
all 251
imp 252 8
imp 253 8
all 254
imp 255 8
= 72 22
imp 257 8
all 258
imp 259 8
imp 256 260
imp 159 261
all 262
all 263
all 264
all 265
all 266
all 267
all 268
all 269
imp 169 270"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
imp 178 95
imp 99 191
all 192
all 193
= 7 17
imp 195 80
all 196
imp 197 80
imp 174 198
all 199
all 200
s 118
+ 202 1
v n5
s 204
= 203 205
imp 206 80
all 207
imp 208 80
* 202 5
+ 210 103
= 211 204
* 202 1
+ 213 17
= 214 204
imp 215 178
imp 212 216
imp 209 217
all 218
all 219
all 220
all 221
all 222
all 223
s 103
= 151 225
imp 226 80
all 227
imp 228 80
* 225 1
+ 230 17
= 231 118
imp 232 80
all 233
imp 234 80
imp 235 80
imp 229 236
imp 237 80
= 7 225
imp 239 80
all 240
imp 241 80
+ 230 5
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 242 248
imp 249 80
imp 250 95
imp 238 251
all 252
all 253
all 254
all 255
* 150 103
s 257
= 7 258
imp 259 80
all 260
imp 261 80
* 1 258
+ 263 5
= 118 264
imp 265 80
all 266
imp 267 80
imp 268 80
imp 262 269
imp 270 80
* 258 1
+ 272 5
= 273 118
imp 274 80
all 275
imp 276 80
imp 277 80
imp 262 278
imp 279 80
imp 271 280
all 281
all 282
all 283
all 284
* 225 118
s 286
= 151 287
imp 288 80
all 289
imp 290 80
* 1 287
+ 292 17
= 204 293
imp 294 80
all 295
imp 296 80
imp 297 80
imp 291 298
imp 299 80
= 7 287
imp 301 80
all 302
imp 303 80
+ 292 5
= 204 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 304 310
imp 311 80
imp 312 95
imp 300 313
all 314
all 315
all 316
all 317
all 318
s 51
+ 320 1
* 51 5
s 322
= 321 323
imp 324 80
all 325
imp 326 80
* 1 323
+ 328 51
= 17 329
imp 330 80
all 331
imp 332 80
imp 333 80
imp 327 334
imp 335 80
= 151 0
imp 337 80
all 338
imp 339 80
v n6
* 5 341
s 342
+ 343 1
s 150
* 345 103
s 346
= 344 347
imp 348 80
all 349
imp 350 80
* 1 347
+ 352 342
= 118 353
imp 354 80
all 355
imp 356 80
imp 357 80
imp 351 358
imp 359 80
imp 271 360
imp 340 361
all 362
all 363
+ 225 1
= 365 323
imp 366 80
all 367
imp 368 80
+ 328 103
= 17 370
imp 371 80
all 372
imp 373 80
imp 374 80
imp 369 375
imp 376 80
imp 377 80
imp 364 378
imp 379 80
imp 380 80
imp 336 381
imp 382 80
imp 383 80
all 384
imp 385 80
imp 386 80
all 387
imp 388 80
= 1 51
imp 389 390
all 391
all 392
+ 51 1
= 394 6
imp 395 80
all 396
imp 397 80
all 398
= 243 17
imp 400 80
all 401
imp 402 80
imp 403 80
imp 242 404
imp 405 80
imp 406 80
all 407
imp 408 80
all 409
all 410
imp 280 271
all 412
all 413
all 414
all 415
imp 271 80
all 417
imp 418 80
all 419
all 420
all 421
s 341
= 151 423
imp 424 80
all 425
imp 426 80
v n7
* 5 428
s 429
+ 430 1
= 431 347
imp 432 80
all 433
imp 434 80
+ 352 429
= 118 436
imp 437 80
all 438
imp 439 80
imp 440 80
imp 435 441
imp 442 80
imp 271 443
imp 427 444
all 445
all 446
s 202
* 448 5
s 449
= 365 450
imp 451 80
all 452
imp 453 80
* 1 450
+ 455 103
= 17 456
imp 457 80
all 458
imp 459 80
imp 460 80
imp 454 461
imp 462 80
imp 463 80
imp 447 464
imp 465 80
imp 466 80
imp 336 467
imp 468 80
imp 469 80
all 470
imp 471 80
imp 472 80
all 473
imp 474 80
= 151 428
imp 476 80
all 477
imp 478 80
v n8
* 5 480
s 481
+ 482 1
= 483 347
imp 484 80
all 485
imp 486 80
+ 352 481
= 118 488
imp 489 80
all 490
imp 491 80
imp 492 80
imp 487 493
imp 494 80
imp 271 495
imp 479 496
all 497
all 498
* 205 5
s 500
= 365 501
imp 502 80
all 503
imp 504 80
* 1 501
+ 506 103
= 17 507
imp 508 80
all 509
imp 510 80
imp 511 80
imp 505 512
imp 513 80
imp 514 80
imp 499 515
imp 516 80
imp 517 80
imp 336 518
imp 519 80
imp 520 80
all 521
imp 522 80
imp 523 80
all 524
imp 525 80
* 1 103
= 5 527
imp 528 80
imp 526 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 475 534
all 535
all 536
all 537
* 51 103
s 539
= 394 540
imp 541 80
all 542
imp 543 80
* 1 540
+ 545 0
= 118 546
imp 547 80
all 548
imp 549 80
imp 550 80
imp 544 551
imp 552 80
s 428
s 554
* 555 103
s 556
= 7 557
imp 558 80
all 559
imp 560 80
* 1 557
+ 562 5
= 118 563
imp 564 80
all 565
imp 566 80
imp 567 80
imp 561 568
imp 569 80
v n11
s 571
= 203 572
imp 573 80
all 574
imp 575 80
v n9
* 202 577
s 578
= 365 579
imp 580 80
all 581
imp 582 80
v n10
* 1 579
+ 585 103
= 584 586
imp 587 80
all 588
imp 589 80
imp 590 80
imp 583 591
imp 592 80
* 202 428
s 594
= 151 595
imp 596 80
all 597
imp 598 80
* 1 595
+ 600 17
= 480 601
imp 602 80
all 603
imp 604 80
imp 605 80
imp 599 606
imp 607 80
* 448 428
s 609
= 7 610
imp 611 80
all 612
imp 613 80
* 1 610
+ 615 5
= 480 616
imp 617 80
all 618
imp 619 80
imp 620 80
imp 614 621
imp 622 80
v n12
= 365 624
imp 625 80
all 626
imp 627 80
* 571 5
+ 629 17
= 1 630
imp 631 80
imp 628 632
imp 633 80
imp 623 634
imp 608 635
imp 593 636
imp 576 637
all 638
all 639
all 640
all 641
imp 642 80
imp 570 643
imp 644 80
imp 645 80
imp 553 646
imp 647 80
* 554 103
s 649
= 151 650
imp 651 80
all 652
imp 653 80
* 1 650
+ 655 17
= 118 656
imp 657 80
all 658
imp 659 80
imp 660 80
imp 654 661
imp 662 80
= 203 571
imp 664 80
all 665
imp 666 80
imp 667 637
all 668
all 669
all 670
all 671
imp 672 80
imp 663 673
imp 674 80
imp 675 80
imp 553 676
imp 677 80
imp 663 678
imp 648 679
all 680
all 681
all 682
all 683
all 684
all 685
all 686
all 687
imp 688 680
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
= 203 103
imp 698 80
all 699
imp 700 80
s 124
+ 702 1
= 703 126
imp 704 80
all 705
imp 706 80
imp 99 707
imp 701 708
all 709
all 710
all 711
all 712
= 151 103
imp 714 80
all 715
imp 716 80
= 7 118
imp 718 80
all 719
imp 720 80
+ 137 5
s 722
+ 723 1
* 103 118
= 724 725
imp 726 80
all 727
imp 728 80
imp 721 729
imp 717 730
all 731
all 732
all 733
all 734
= 151 571
imp 736 80
all 737
imp 738 80
* 5 624
s 740
+ 741 1
= 742 347
imp 743 80
all 744
imp 745 80
+ 352 740
= 118 747
imp 748 80
all 749
imp 750 80
imp 751 80
imp 746 752
imp 753 80
imp 271 754
imp 739 755
all 756
all 757
s 577
* 759 5
s 760
= 365 761
imp 762 80
all 763
imp 764 80
* 1 761
+ 766 103
= 17 767
imp 768 80
all 769
imp 770 80
imp 771 80
imp 765 772
imp 773 80
imp 774 80
imp 758 775
imp 776 80
imp 777 80
imp 336 778
imp 779 80
imp 780 80
all 781
imp 782 80
imp 783 80
all 784
imp 785 80
imp 786 186
imp 678 787
all 788
all 789
all 790
all 791
all 792
all 793
all 794
imp 688 795
all 796
hyp
spec 796 1 798
mp 688 799 798
gen 800
intro 801
intro 802
= 151 557
imp 804 80
all 805
imp 806 80
+ 562 17
= 118 808
imp 809 80
all 810
imp 811 80
imp 812 80
imp 807 813
imp 814 80
imp 815 643
imp 816 80
imp 817 80
imp 553 818
imp 819 80
= 151 572
imp 821 80
all 822
imp 823 80
imp 824 755
all 825
all 826
s 759
* 828 5
s 829
= 365 830
imp 831 80
all 832
imp 833 80
* 1 830
+ 835 103
= 17 836
imp 837 80
all 838
imp 839 80
imp 840 80
imp 834 841
imp 842 80
imp 843 80
imp 827 844
imp 845 80
imp 846 80
imp 336 847
imp 848 80
imp 849 80
all 850
imp 851 80
imp 852 80
all 853
imp 854 80
imp 855 186
imp 820 856
all 857
all 858
all 859
all 860
all 861
all 862
imp 794 863
all 864
= 151 540
imp 866 80
all 867
imp 868 80
+ 545 17
= 118 870
imp 871 80
all 872
imp 873 80
imp 874 80
imp 869 875
imp 876 80
= 203 0
imp 878 80
all 879
imp 880 80
= 365 571
imp 882 80
all 883
imp 884 80
* 584 5
+ 886 17
= 1 887
imp 888 80
imp 885 889
imp 890 80
imp 623 891
imp 608 892
imp 593 893
imp 881 894
all 895
all 896
all 897
all 898
imp 899 80
imp 877 900
imp 901 80
imp 902 80
imp 553 903
imp 904 80
* 5 571
s 906
+ 907 1
= 908 347
imp 909 80
all 910
imp 911 80
+ 352 906
= 118 913
imp 914 80
all 915
imp 916 80
imp 917 80
imp 912 918
imp 919 80
imp 271 920
imp 340 921
all 922
all 923
imp 924 378
imp 925 80
imp 926 80
imp 336 927
imp 928 80
imp 929 80
all 930
imp 931 80
imp 932 80
all 933
imp 934 80
imp 935 186
imp 905 936
all 937
all 938
all 939
all 940
all 941
all 942
ind 794
= 1 17
* 51 118
s 946
= 365 947
imp 948 80
all 949
imp 950 80
* 1 947
+ 952 103
= 204 953
imp 954 80
all 955
imp 956 80
imp 957 80
imp 951 958
imp 959 80
= 7 947
imp 961 80
all 962
imp 963 80
+ 952 5
= 204 965
imp 966 80
all 967
imp 968 80
imp 969 80
imp 964 970
imp 971 80
= 17 1
imp 972 973
imp 960 974
* 51 204
s 976
= 151 977
imp 978 80
all 979
imp 980 80
* 1 977
+ 982 17
= 341 983
imp 984 80
all 985
imp 986 80
imp 987 80
imp 981 988
imp 989 80
= 7 977
imp 991 80
all 992
imp 993 80
+ 982 5
= 341 995
imp 996 80
all 997
imp 998 80
imp 999 80
imp 994 1000
imp 1001 80
imp 1002 95
imp 990 1003
all 1004
* 225 341
s 1006
= 151 1007
imp 1008 80
all 1009
imp 1010 80
* 1 1007
+ 1012 17
= 428 1013
imp 1014 80
all 1015
imp 1016 80
imp 1017 80
imp 1011 1018
imp 1019 80
= 7 1007
imp 1021 80
all 1022
imp 1023 80
+ 1012 5
= 428 1025
imp 1026 80
all 1027
imp 1028 80
imp 1029 80
imp 1024 1030
imp 1031 80
imp 1032 95
imp 1020 1033
all 1034
all 1035
= 480 293
imp 1037 80
all 1038
imp 1039 80
imp 1040 80
imp 291 1041
imp 1042 80
= 480 305
imp 1044 80
all 1045
imp 1046 80
imp 1047 80
imp 304 1048
imp 1049 80
imp 1050 95
imp 1043 1051
all 1052
all 1053
all 1054
spec 318 103 798
spec 1055 17 1056
spec 1036 0 1057
spec 1005 5 1058
spec 975 0 1059
mp 877 1060 798
mp 553 1061 798
refl 5
law 1063
subst 945 5 0 1062 1064
= 394 5
imp 1066 80
all 1067
imp 1068 80
= 1 5
imp 340 755
all 1071
all 1072
imp 1073 378
imp 1074 80
imp 1075 80
imp 336 1076
imp 1077 80
imp 1078 80
all 1079
imp 1080 80
imp 1081 80
all 1082
imp 1083 80
imp 1084 390
spec 392 341 798
spec 1085 1 1086
mp 935 1087 798
refl 1
law 1089
subst 1070 1 51 1088 1090
spec 398 0 798
subst 1069 51 1 1091 1092
subst 198 0 5 1065 1093
intro 1094
mp 899 798 798
intro 1096
intro 1097
mp 901 798 1098
intro 1099
dne 1100
mp 899 1095 1101
intro 1102
mp 877 798 798
intro 1104
intro 1105
mp 901 798 1106
intro 1107
dne 1108
mp 877 1103 1109
intro 1110
mp 902 798 798
intro 1112
intro 1113
mp 904 798 1114
intro 1115
dne 1116
mp 902 1111 1117
intro 1118
mp 553 798 798
intro 1120
intro 1121
mp 904 798 1122
intro 1123
dne 1124
mp 553 1119 1125
intro 1126
mp 905 1127 798
intro 1128
intro 1129
gen 1130
gen 1131
gen 1132
gen 1133
gen 1134
gen 1135
mp 943 944 1136
= 151 624
imp 1138 80
all 1139
imp 1140 80
v n13
* 5 1142
s 1143
+ 1144 1
= 1145 347
imp 1146 80
all 1147
imp 1148 80
+ 352 1143
= 118 1150
imp 1151 80
all 1152
imp 1153 80
imp 1154 80
imp 1149 1155
imp 1156 80
imp 271 1157
imp 1141 1158
all 1159
all 1160
s 584
* 1162 5
s 1163
= 365 1164
imp 1165 80
all 1166
imp 1167 80
* 1 1164
+ 1169 103
= 17 1170
imp 1171 80
all 1172
imp 1173 80
imp 1174 80
imp 1168 1175
imp 1176 80
imp 1177 80
imp 1161 1178
imp 1179 80
imp 1180 80
imp 336 1181
imp 1182 80
imp 1183 80
all 1184
imp 1185 80
imp 1186 80
all 1187
imp 1188 80
* 1 480
= 5 1190
imp 1191 80
imp 1189 1192
imp 1193 80
imp 1194 80
all 1195
s 624
= 151 1197
imp 1198 80
all 1199
imp 1200 80
imp 1201 1158
all 1202
all 1203
s 1162
* 1205 5
s 1206
= 365 1207
imp 1208 80
all 1209
imp 1210 80
* 1 1207
+ 1212 103
= 17 1213
imp 1214 80
all 1215
imp 1216 80
imp 1217 80
imp 1211 1218
imp 1219 80
imp 1220 80
imp 1204 1221
imp 1222 80
imp 1223 80
imp 336 1224
imp 1225 80
imp 1226 80
all 1227
imp 1228 80
imp 1229 80
all 1230
imp 1231 80
= 151 1142
imp 1233 80
all 1234
imp 1235 80
v n14
* 5 1237
s 1238
+ 1239 1
= 1240 347
imp 1241 80
all 1242
imp 1243 80
+ 352 1238
= 118 1245
imp 1246 80
all 1247
imp 1248 80
imp 1249 80
imp 1244 1250
imp 1251 80
imp 271 1252
imp 1236 1253
all 1254
all 1255
* 572 5
s 1257
= 365 1258
imp 1259 80
all 1260
imp 1261 80
* 1 1258
+ 1263 103
= 17 1264
imp 1265 80
all 1266
imp 1267 80
imp 1268 80
imp 1262 1269
imp 1270 80
imp 1271 80
imp 1256 1272
imp 1273 80
imp 1274 80
imp 336 1275
imp 1276 80
imp 1277 80
all 1278
imp 1279 80
imp 1280 80
all 1281
imp 1282 80
* 1 577
= 5 1284
imp 1285 80
imp 1283 1286
imp 1287 80
imp 1288 80
all 1289
imp 1290 80
imp 1232 1291
imp 427 1253
all 1293
all 1294
imp 1295 464
imp 1296 80
imp 1297 80
imp 336 1298
imp 1299 80
imp 1300 80
all 1301
imp 1302 80
imp 1303 80
all 1304
imp 1305 80
v n15
* 5 1307
s 1308
+ 1309 1
= 1310 347
imp 1311 80
all 1312
imp 1313 80
+ 352 1308
= 118 1315
imp 1316 80
all 1317
imp 1318 80
imp 1319 80
imp 1314 1320
imp 1321 80
imp 271 1322
imp 479 1323
all 1324
all 1325
imp 1326 515
imp 1327 80
imp 1328 80
imp 336 1329
imp 1330 80
imp 1331 80
all 1332
imp 1333 80
imp 1334 80
all 1335
imp 1336 80
* 1 584
= 5 1338
imp 1339 80
imp 1337 1340
imp 1341 80
imp 1342 80
all 1343
imp 1344 80
imp 1306 1345
all 1346
spec 537 428 798
spec 1347 341 1348
spec 1292 1 1349
mp 855 1350 798
= 365 17
imp 1352 80
all 1353
imp 1354 80
* 759 204
s 1356
= 7 1357
imp 1358 80
all 1359
imp 1360 80
* 1 1357
+ 1362 5
= 341 1363
imp 1364 80
all 1365
imp 1366 80
imp 1367 80
imp 1361 1368
imp 1369 80
imp 1370 80
all 1371
* 150 341
s 1373
= 7 1374
imp 1375 80
all 1376
imp 1377 80
* 1 1374
+ 1379 5
= 428 1380
imp 1381 80
all 1382
imp 1383 80
imp 1384 80
imp 1378 1385
imp 1386 80
imp 1387 80
all 1388
imp 1389 80
= 480 264
imp 1391 80
all 1392
imp 1393 80
imp 1394 80
imp 262 1395
imp 1396 80
imp 1397 80
all 1398
imp 1399 80
all 1400
spec 421 118 798
spec 1401 103 1402
spec 1390 428 1403
* 1162 480
s 1405
= 7 1406
imp 1407 80
all 1408
imp 1409 80
* 1 1406
+ 1411 5
= 577 1412
imp 1413 80
all 1414
imp 1415 80
imp 1416 80
imp 1410 1417
imp 1418 80
imp 1419 80
all 1420
* 150 577
s 1422
= 7 1423
imp 1424 80
all 1425
imp 1426 80
* 1 1423
+ 1428 5
= 584 1429
imp 1430 80
all 1431
imp 1432 80
imp 1433 80
imp 1427 1434
imp 1435 80
imp 1436 80
all 1437
imp 1438 80
= 571 264
imp 1440 80
all 1441
imp 1442 80
imp 1443 80
imp 262 1444
imp 1445 80
imp 1446 80
all 1447
imp 1448 80
all 1449
spec 421 428 798
spec 1450 341 1451
spec 1439 480 1452
+ 205 1
= 1454 118
imp 1455 80
all 1456
imp 1457 80
= 7 571
imp 1459 80
all 1460
imp 1461 80
+ 886 1
= 118 1463
imp 1464 80
imp 1462 1465
imp 1466 80
= 7 204
imp 1468 80
all 1469
imp 1470 80
= 1 204
refl 118
law 1473
subst 1472 118 1463 798 1474
* 624 103
+ 1476 17
s 1477
+ 1478 1
= 1479 5
imp 1480 80
all 1481
imp 1482 80
* 17 584
= 1 118
refl 103
law 1486
subst 1485 103 1484 798 1487
= 365 118
imp 1489 80
all 1490
imp 1491 80
= 7 624
imp 1493 80
all 1494
imp 1495 80
+ 1476 5
s 1497
+ 1498 1
* 118 624
= 1499 1500
imp 1501 80
all 1502
imp 1503 80
imp 1496 1504
imp 1492 1505
= 151 204
imp 1507 80
all 1508
imp 1509 80
= 7 1142
imp 1511 80
all 1512
imp 1513 80
* 1142 17
+ 1515 5
s 1516
+ 1517 1
* 204 1142
= 1518 1519
imp 1520 80
all 1521
imp 1522 80
imp 1514 1523
imp 1510 1524
all 1525
= 7 1237
imp 1527 80
all 1528
imp 1529 80
* 1237 17
+ 1531 5
s 1532
+ 1533 1
* 103 1237
= 1534 1535
imp 1536 80
all 1537
imp 1538 80
imp 1530 1539
imp 717 1540
all 1541
all 1542
spec 734 584 798
spec 1543 17 1544
spec 1526 5 1545
spec 1506 1 1546
mp 717 1547 798
mp 1462 1548 798
subst 1483 1484 103 1488 1549
subst 1471 1463 118 1475 1550
intro 1551
mp 1464 798 798
intro 1553
intro 1554
mp 1466 798 1555
intro 1556
dne 1557
mp 1464 1552 1558
intro 1559
mp 1462 798 798
intro 1561
intro 1562
mp 1466 798 1563
intro 1564
dne 1565
mp 1462 1560 1566
intro 1567
* 1205 341
s 1569
= 1454 1570
imp 1571 80
all 1572
imp 1573 80
* 1 1570
+ 1575 204
= 428 1576
imp 1577 80
all 1578
imp 1579 80
imp 1580 80
imp 1574 1581
imp 1582 80
* 1162 341
s 1584
= 151 1585
imp 1586 80
all 1587
imp 1588 80
* 1 1585
+ 1590 17
= 428 1591
imp 1592 80
all 1593
imp 1594 80
imp 1595 80
imp 1589 1596
imp 1597 80
+ 1162 1
= 1599 1162
imp 1600 80
all 1601
imp 1602 80
+ 572 1
= 1604 572
imp 1605 80
all 1606
imp 1607 80
* 572 577
s 1609
= 151 1610
imp 1611 80
all 1612
imp 1613 80
* 1 1610
+ 1615 17
= 584 1616
imp 1617 80
all 1618
imp 1619 80
imp 1620 80
imp 1614 1621
imp 1622 80
* 572 428
s 1624
= 365 1625
imp 1626 80
all 1627
imp 1628 80
* 1 1625
+ 1630 103
= 480 1631
imp 1632 80
all 1633
imp 1634 80
imp 1635 80
imp 1629 1636
imp 1637 80
s 572
* 1639 428
s 1640
= 7 1641
imp 1642 80
all 1643
imp 1644 80
* 1 1641
+ 1646 5
= 480 1647
imp 1648 80
all 1649
imp 1650 80
imp 1651 80
imp 1645 1652
imp 1653 80
* 571 17
+ 1655 5
= 1 1656
imp 1657 80
imp 1141 1658
imp 1659 80
imp 1654 1660
imp 1638 1661
imp 1623 1662
imp 1608 1663
+ 1197 1
= 1665 1197
imp 1666 80
all 1667
imp 1668 80
* 1197 584
s 1670
= 365 1671
imp 1672 80
all 1673
imp 1674 80
* 1 1671
+ 1676 103
= 571 1677
imp 1678 80
all 1679
imp 1680 80
imp 1681 80
imp 1675 1682
imp 1683 80
* 1197 480
s 1685
= 151 1686
imp 1687 80
all 1688
imp 1689 80
* 1 1686
+ 1691 17
= 577 1692
imp 1693 80
all 1694
imp 1695 80
imp 1696 80
imp 1690 1697
imp 1698 80
s 1197
* 1700 480
s 1701
= 7 1702
imp 1703 80
all 1704
imp 1705 80
* 1 1702
+ 1707 5
= 577 1708
imp 1709 80
all 1710
imp 1711 80
imp 1712 80
imp 1706 1713
imp 1714 80
= 365 1142
imp 1716 80
all 1717
imp 1718 80
* 624 5
+ 1720 17
= 1 1721
imp 1722 80
imp 1719 1723
imp 1724 80
imp 1715 1725
imp 1699 1726
imp 1684 1727
imp 1669 1728
all 1729
s 1142
+ 1731 1
= 1732 1731
imp 1733 80
all 1734
imp 1735 80
* 1731 571
s 1737
= 365 1738
imp 1739 80
all 1740
imp 1741 80
* 1 1738
+ 1743 103
= 624 1744
imp 1745 80
all 1746
imp 1747 80
imp 1748 80
imp 1742 1749
imp 1750 80
* 1731 577
s 1752
= 151 1753
imp 1754 80
all 1755
imp 1756 80
* 1 1753
+ 1758 17
= 584 1759
imp 1760 80
all 1761
imp 1762 80
imp 1763 80
imp 1757 1764
imp 1765 80
s 1731
* 1767 577
s 1768
= 7 1769
imp 1770 80
all 1771
imp 1772 80
* 1 1769
+ 1774 5
= 584 1775
imp 1776 80
all 1777
imp 1778 80
imp 1779 80
imp 1773 1780
imp 1781 80
= 365 1237
imp 1783 80
all 1784
imp 1785 80
* 1142 5
+ 1787 17
= 1 1788
imp 1789 80
imp 1786 1790
imp 1791 80
imp 1782 1792
imp 1766 1793
imp 1751 1794
imp 1736 1795
all 1796
all 1797
s 1237
= 203 1799
imp 1800 80
all 1801
imp 1802 80
* 202 624
s 1804
= 365 1805
imp 1806 80
all 1807
imp 1808 80
* 1 1805
+ 1810 103
= 1142 1811
imp 1812 80
all 1813
imp 1814 80
imp 1815 80
imp 1809 1816
imp 1817 80
* 202 584
s 1819
= 151 1820
imp 1821 80
all 1822
imp 1823 80
* 1 1820
+ 1825 17
= 571 1826
imp 1827 80
all 1828
imp 1829 80
imp 1830 80
imp 1824 1831
imp 1832 80
* 448 584
s 1834
= 7 1835
imp 1836 80
all 1837
imp 1838 80
* 1 1835
+ 1840 5
= 571 1841
imp 1842 80
all 1843
imp 1844 80
imp 1845 80
imp 1839 1846
imp 1847 80
= 365 1307
imp 1849 80
all 1850
imp 1851 80
* 1237 5
+ 1853 17
= 1 1854
imp 1855 80
imp 1852 1856
imp 1857 80
imp 1848 1858
imp 1833 1859
imp 1818 1860
imp 1803 1861
all 1862
all 1863
all 1864
spec 1865 577 798
spec 1798 1 1866
spec 1730 5 1867
spec 1664 118 1868
spec 83 759 798
mp 1603 1869 1870
mp 1419 1871 798
mp 1598 1872 798
mp 1583 1873 798
mp 1467 1568 1874
intro 1875
= 151 1237
imp 1877 80
all 1878
imp 1879 80
imp 1880 1323
all 1881
all 1882
* 1197 5
s 1884
= 1454 1885
imp 1886 80
all 1887
imp 1888 80
* 1 1885
+ 1890 204
= 17 1891
imp 1892 80
all 1893
imp 1894 80
imp 1895 80
imp 1889 1896
imp 1897 80
imp 1898 80
imp 1883 1899
imp 1900 80
imp 1901 80
imp 336 1902
imp 1903 80
imp 1904 80
all 1905
imp 1906 80
imp 1907 80
all 1908
imp 1909 80
* 51 341
s 1911
= 394 1912
imp 1913 80
all 1914
imp 1915 80
* 1 1912
+ 1917 0
= 428 1918
imp 1919 80
all 1920
imp 1921 80
imp 1922 80
imp 1916 1923
imp 1924 80
= 203 1237
imp 1926 80
all 1927
imp 1928 80
imp 1929 1861
all 1930
all 1931
all 1932
all 1933
imp 1934 80
imp 1598 1935
imp 1936 80
imp 1937 80
imp 1925 1938
imp 1939 80
* 51 428
s 1941
= 394 1942
imp 1943 80
all 1944
imp 1945 80
* 1 1942
+ 1947 0
= 480 1948
imp 1949 80
all 1950
imp 1951 80
imp 1952 80
imp 1946 1953
imp 1954 80
= 203 1307
imp 1956 80
all 1957
imp 1958 80
* 202 1142
s 1960
= 365 1961
imp 1962 80
all 1963
imp 1964 80
* 1 1961
+ 1966 103
= 1237 1967
imp 1968 80
all 1969
imp 1970 80
imp 1971 80
imp 1965 1972
imp 1973 80
* 202 571
s 1975
= 151 1976
imp 1977 80
all 1978
imp 1979 80
* 1 1976
+ 1981 17
= 624 1982
imp 1983 80
all 1984
imp 1985 80
imp 1986 80
imp 1980 1987
imp 1988 80
* 448 571
s 1990
= 7 1991
imp 1992 80
all 1993
imp 1994 80
* 1 1991
+ 1996 5
= 624 1997
imp 1998 80
all 1999
imp 2000 80
imp 2001 80
imp 1995 2002
imp 2003 80
v n16
= 365 2005
imp 2006 80
all 2007
imp 2008 80
* 1307 5
+ 2010 17
= 1 2011
imp 2012 80
imp 2009 2013
imp 2014 80
imp 2004 2015
imp 1989 2016
imp 1974 2017
imp 1959 2018
all 2019
all 2020
all 2021
all 2022
imp 2023 80
imp 1638 2024
imp 2025 80
imp 2026 80
imp 1955 2027
imp 2028 80
= 151 1307
imp 2030 80
all 2031
imp 2032 80
* 5 2005
s 2034
+ 2035 1
= 2036 347
imp 2037 80
all 2038
imp 2039 80
+ 352 2034
= 118 2041
imp 2042 80
all 2043
imp 2044 80
imp 2045 80
imp 2040 2046
imp 2047 80
imp 271 2048
imp 2033 2049
all 2050
all 2051
* 1731 5
s 2053
= 365 2054
imp 2055 80
all 2056
imp 2057 80
* 1 2054
+ 2059 103
= 17 2060
imp 2061 80
all 2062
imp 2063 80
imp 2064 80
imp 2058 2065
imp 2066 80
imp 2067 80
imp 2052 2068
imp 2069 80
imp 2070 80
imp 336 2071
imp 2072 80
imp 2073 80
all 2074
imp 2075 80
imp 2076 80
all 2077
imp 2078 80
= 365 5
imp 2080 80
all 2081
imp 2082 80
imp 2079 2083
imp 2029 2084
* 51 480
s 2086
= 394 2087
imp 2088 80
all 2089
imp 2090 80
* 1 2087
+ 2092 0
= 577 2093
imp 2094 80
all 2095
imp 2096 80
imp 2097 80
imp 2091 2098
imp 2099 80
= 203 2005
imp 2101 80
all 2102
imp 2103 80
* 202 1237
s 2105
= 365 2106
imp 2107 80
all 2108
imp 2109 80
* 1 2106
+ 2111 103
= 1307 2112
imp 2113 80
all 2114
imp 2115 80
imp 2116 80
imp 2110 2117
imp 2118 80
= 151 1805
imp 2120 80
all 2121
imp 2122 80
+ 1810 17
= 1142 2124
imp 2125 80
all 2126
imp 2127 80
imp 2128 80
imp 2123 2129
imp 2130 80
* 448 624
s 2132
= 7 2133
imp 2134 80
all 2135
imp 2136 80
* 1 2133
+ 2138 5
= 1142 2139
imp 2140 80
all 2141
imp 2142 80
imp 2143 80
imp 2137 2144
imp 2145 80
v n17
= 365 2147
imp 2148 80
all 2149
imp 2150 80
* 2005 5
+ 2152 17
= 1 2153
imp 2154 80
imp 2151 2155
imp 2156 80
imp 2146 2157
imp 2131 2158
imp 2119 2159
imp 2104 2160
all 2161
all 2162
all 2163
all 2164
imp 2165 80
imp 1699 2166
imp 2167 80
imp 2168 80
imp 2100 2169
imp 2170 80
= 151 2005
imp 2172 80
all 2173
imp 2174 80
* 5 2147
s 2176
+ 2177 1
= 2178 347
imp 2179 80
all 2180
imp 2181 80
+ 352 2176
= 118 2183
imp 2184 80
all 2185
imp 2186 80
imp 2187 80
imp 2182 2188
imp 2189 80
imp 271 2190
imp 2175 2191
all 2192
all 2193
* 1799 5
s 2195
= 365 2196
imp 2197 80
all 2198
imp 2199 80
* 1 2196
+ 2201 103
= 17 2202
imp 2203 80
all 2204
imp 2205 80
imp 2206 80
imp 2200 2207
imp 2208 80
imp 2209 80
imp 2194 2210
imp 2211 80
imp 2212 80
imp 336 2213
imp 2214 80
imp 2215 80
all 2216
imp 2217 80
imp 2218 80
all 2219
imp 2220 80
imp 2221 186
imp 2171 2222
all 2223
= 584 546
imp 2225 80
all 2226
imp 2227 80
imp 2228 80
imp 544 2229
imp 2230 80
* 1731 103
s 2232
= 151 2233
imp 2234 80
all 2235
imp 2236 80
* 1 2233
+ 2238 17
= 584 2239
imp 2240 80
all 2241
imp 2242 80
imp 2243 80
imp 2237 2244
imp 2245 80
= 203 2147
imp 2247 80
all 2248
imp 2249 80
* 202 1307
s 2251
= 365 2252
imp 2253 80
all 2254
imp 2255 80
* 1 2252
+ 2257 103
= 2005 2258
imp 2259 80
all 2260
imp 2261 80
imp 2262 80
imp 2256 2263
imp 2264 80
= 1237 601
imp 2266 80
all 2267
imp 2268 80
imp 2269 80
imp 599 2270
imp 2271 80
= 1237 616
imp 2273 80
all 2274
imp 2275 80
imp 2276 80
imp 614 2277
imp 2278 80
v n18
= 365 2280
imp 2281 80
all 2282
imp 2283 80
* 2147 5
+ 2285 17
= 1 2286
imp 2287 80
imp 2284 2288
imp 2289 80
imp 2279 2290
imp 2272 2291
imp 2265 2292
imp 2250 2293
all 2294
all 2295
all 2296
all 2297
imp 2298 80
imp 2246 2299
imp 2300 80
imp 2301 80
imp 2231 2302
imp 2303 80
= 151 2147
imp 2305 80
all 2306
imp 2307 80
* 5 2280
s 2309
+ 2310 1
= 2311 347
imp 2312 80
all 2313
imp 2314 80
+ 352 2309
= 118 2316
imp 2317 80
all 2318
imp 2319 80
imp 2320 80
imp 2315 2321
imp 2322 80
imp 271 2323
imp 2308 2324
all 2325
all 2326
s 1307
* 2328 5
s 2329
= 365 2330
imp 2331 80
all 2332
imp 2333 80
* 1 2330
+ 2335 103
= 17 2336
imp 2337 80
all 2338
imp 2339 80
imp 2340 80
imp 2334 2341
imp 2342 80
imp 2343 80
imp 2327 2344
imp 2345 80
imp 2346 80
imp 336 2347
imp 2348 80
imp 2349 80
all 2350
imp 2351 80
imp 2352 80
all 2353
imp 2354 80
imp 2355 186
imp 2304 2356
all 2357
all 2358
* 1799 103
s 2360
= 151 2361
imp 2362 80
all 2363
imp 2364 80
* 1 2361
+ 2366 17
= 118 2367
imp 2368 80
all 2369
imp 2370 80
imp 2371 80
imp 2365 2372
imp 2373 80
= 203 2280
imp 2375 80
all 2376
imp 2377 80
* 202 2005
s 2379
= 365 2380
imp 2381 80
all 2382
imp 2383 80
* 1 2380
+ 2385 103
= 2147 2386
imp 2387 80
all 2388
imp 2389 80
imp 2390 80
imp 2384 2391
imp 2392 80
v n19
= 365 2394
imp 2395 80
all 2396
imp 2397 80
* 2280 5
+ 2399 17
= 1 2400
imp 2401 80
imp 2398 2402
imp 2403 80
imp 623 2404
imp 608 2405
imp 2393 2406
imp 2378 2407
all 2408
all 2409
all 2410
all 2411
imp 2412 80
imp 2374 2413
imp 2414 80
imp 2415 80
imp 553 2416
imp 2417 80
= 151 2280
imp 2419 80
all 2420
imp 2421 80
* 5 2394
s 2423
+ 2424 1
= 2425 347
imp 2426 80
all 2427
imp 2428 80
+ 352 2423
= 118 2430
imp 2431 80
all 2432
imp 2433 80
imp 2434 80
imp 2429 2435
imp 2436 80
imp 271 2437
imp 2422 2438
all 2439
all 2440
s 2005
* 2442 5
s 2443
= 365 2444
imp 2445 80
all 2446
imp 2447 80
* 1 2444
+ 2449 103
= 17 2450
imp 2451 80
all 2452
imp 2453 80
imp 2454 80
imp 2448 2455
imp 2456 80
imp 2457 80
imp 2441 2458
imp 2459 80
imp 2460 80
imp 336 2461
imp 2462 80
imp 2463 80
all 2464
imp 2465 80
imp 2466 80
all 2467
imp 2468 80
imp 2469 186
imp 2418 2470
all 2471
all 2472
all 2473
* 2328 103
s 2475
= 151 2476
imp 2477 80
all 2478
imp 2479 80
* 1 2476
+ 2481 17
= 118 2482
imp 2483 80
all 2484
imp 2485 80
imp 2486 80
imp 2480 2487
imp 2488 80
= 203 2394
imp 2490 80
all 2491
imp 2492 80
= 2280 586
imp 2494 80
all 2495
imp 2496 80
imp 2497 80
imp 583 2498
imp 2499 80
v n20
= 365 2501
imp 2502 80
all 2503
imp 2504 80
* 2394 5
+ 2506 17
= 1 2507
imp 2508 80
imp 2505 2509
imp 2510 80
imp 623 2511
imp 608 2512
imp 2500 2513
imp 2493 2514
all 2515
all 2516
all 2517
all 2518
imp 2519 80
imp 2489 2520
imp 2521 80
imp 2522 80
imp 553 2523
imp 2524 80
= 151 2394
imp 2526 80
all 2527
imp 2528 80
* 5 2501
s 2530
+ 2531 1
= 2532 347
imp 2533 80
all 2534
imp 2535 80
+ 352 2530
= 118 2537
imp 2538 80
all 2539
imp 2540 80
imp 2541 80
imp 2536 2542
imp 2543 80
imp 271 2544
imp 2529 2545
all 2546
all 2547
s 2147
* 2549 5
s 2550
= 365 2551
imp 2552 80
all 2553
imp 2554 80
* 1 2551
+ 2556 103
= 17 2557
imp 2558 80
all 2559
imp 2560 80
imp 2561 80
imp 2555 2562
imp 2563 80
imp 2564 80
imp 2548 2565
imp 2566 80
imp 2567 80
imp 336 2568
imp 2569 80
imp 2570 80
all 2571
imp 2572 80
imp 2573 80
all 2574
imp 2575 80
imp 2576 186
imp 2525 2577
all 2578
all 2579
all 2580
all 2581
* 2442 103
s 2583
= 151 2584
imp 2585 80
all 2586
imp 2587 80
* 1 2584
+ 2589 17
= 118 2590
imp 2591 80
all 2592
imp 2593 80
imp 2594 80
imp 2588 2595
imp 2596 80
= 203 2501
imp 2598 80
all 2599
imp 2600 80
v n21
= 365 2602
imp 2603 80
all 2604
imp 2605 80
* 2501 5
+ 2607 17
= 1 2608
imp 2609 80
imp 2606 2610
imp 2611 80
imp 623 2612
imp 608 2613
imp 593 2614
imp 2601 2615
all 2616
all 2617
all 2618
all 2619
imp 2620 80
imp 2597 2621
imp 2622 80
imp 2623 80
imp 553 2624
imp 2625 80
= 151 2501
imp 2627 80
all 2628
imp 2629 80
* 5 2602
s 2631
+ 2632 1
= 2633 347
imp 2634 80
all 2635
imp 2636 80
+ 352 2631
= 118 2638
imp 2639 80
all 2640
imp 2641 80
imp 2642 80
imp 2637 2643
imp 2644 80
imp 271 2645
imp 2630 2646
all 2647
all 2648
s 2280
* 2650 5
s 2651
= 365 2652
imp 2653 80
all 2654
imp 2655 80
* 1 2652
+ 2657 103
= 17 2658
imp 2659 80
all 2660
imp 2661 80
imp 2662 80
imp 2656 2663
imp 2664 80
imp 2665 80
imp 2649 2666
imp 2667 80
imp 2668 80
imp 336 2669
imp 2670 80
imp 2671 80
all 2672
imp 2673 80
imp 2674 80
all 2675
imp 2676 80
imp 2677 186
imp 2626 2678
all 2679
all 2680
all 2681
all 2682
all 2683
spec 2684 480 798
spec 2582 428 2685
spec 2474 341 2686
spec 2359 204 2687
spec 2224 5 2688
spec 2085 17 2689
all 1865
imp 2691 80
imp 1583 2692
imp 2693 80
imp 2694 80
imp 1925 2695
imp 2696 80
= 203 2328
imp 2698 80
all 2699
imp 2700 80
imp 2701 2018
all 2702
all 2703
all 2704
all 2705
imp 2706 80
imp 1654 2707
imp 2708 80
imp 2709 80
imp 1955 2710
imp 2711 80
imp 1638 2029
imp 2712 2713
imp 688 2714
= 203 2442
imp 2716 80
all 2717
imp 2718 80
imp 2719 2160
all 2720
all 2721
all 2722
all 2723
imp 2724 80
imp 1715 2725
imp 2726 80
imp 2727 80
imp 2100 2728
imp 2729 80
imp 1699 2171
imp 2730 2731
imp 688 2732
all 2733
* 1767 103
s 2735
= 7 2736
imp 2737 80
all 2738
imp 2739 80
* 1 2736
+ 2741 5
= 584 2742
imp 2743 80
all 2744
imp 2745 80
imp 2746 80
imp 2740 2747
imp 2748 80
= 203 2549
imp 2750 80
all 2751
imp 2752 80
imp 2753 2293
all 2754
all 2755
all 2756
all 2757
imp 2758 80
imp 2749 2759
imp 2760 80
imp 2761 80
imp 2231 2762
imp 2763 80
imp 2246 2304
imp 2764 2765
imp 688 2766
all 2767
all 2768
s 1799
* 2770 103
s 2771
= 7 2772
imp 2773 80
all 2774
imp 2775 80
* 1 2772
+ 2777 5
= 118 2778
imp 2779 80
all 2780
imp 2781 80
imp 2782 80
imp 2776 2783
imp 2784 80
= 203 2650
imp 2786 80
all 2787
imp 2788 80
imp 2789 2407
all 2790
all 2791
all 2792
all 2793
imp 2794 80
imp 2785 2795
imp 2796 80
imp 2797 80
imp 553 2798
imp 2799 80
imp 2374 2418
imp 2800 2801
imp 688 2802
all 2803
all 2804
all 2805
s 2328
* 2807 103
s 2808
= 7 2809
imp 2810 80
all 2811
imp 2812 80
* 1 2809
+ 2814 5
= 118 2815
imp 2816 80
all 2817
imp 2818 80
imp 2819 80
imp 2813 2820
imp 2821 80
s 2394
= 203 2823
imp 2824 80
all 2825
imp 2826 80
imp 2827 2514
all 2828
all 2829
all 2830
all 2831
imp 2832 80
imp 2822 2833
imp 2834 80
imp 2835 80
imp 553 2836
imp 2837 80
imp 2489 2525
imp 2838 2839
imp 688 2840
all 2841
all 2842
all 2843
all 2844
s 2442
* 2846 103
s 2847
= 7 2848
imp 2849 80
all 2850
imp 2851 80
* 1 2848
+ 2853 5
= 118 2854
imp 2855 80
all 2856
imp 2857 80
imp 2858 80
imp 2852 2859
imp 2860 80
s 2501
= 203 2862
imp 2863 80
all 2864
imp 2865 80
imp 2866 2615
all 2867
all 2868
all 2869
all 2870
imp 2871 80
imp 2861 2872
imp 2873 80
imp 2874 80
imp 553 2875
imp 2876 80
imp 2597 2626
imp 2877 2878
imp 688 2879
all 2880
all 2881
all 2882
all 2883
all 2884
v n22
= 365 2886
imp 2887 80
all 2888
imp 2889 80
* 2602 5
+ 2891 17
= 1 2892
imp 2893 80
imp 2890 2894
imp 2895 80
imp 623 2896
imp 608 2897
imp 593 2898
imp 576 2899
all 2900
all 2901
all 2902
all 2903
imp 2904 80
imp 570 2905
imp 2906 80
imp 2907 80
imp 553 2908
imp 2909 80
imp 667 2899
all 2911
all 2912
all 2913
all 2914
imp 2915 80
imp 663 2916
imp 2917 80
imp 2918 80
imp 553 2919
imp 2920 80
imp 663 2921
imp 2910 2922
imp 688 2923
all 2924
all 2925
all 2926
all 2927
all 2928
all 2929
spec 696 584 798
spec 2930 577 2931
spec 2885 480 2932
spec 2845 428 2933
spec 2806 341 2934
spec 2769 204 2935
spec 2734 5 2936
spec 2715 118 2937
mp 688 2938 798
mp 2697 2939 798
mp 1598 2940 798
mp 1940 2690 2941
mp 1910 2942 798
mp 717 1876 2943
mp 1458 798 2944
intro 2945
gen 2946
mp 1421 1453 2947
intro 2948
dne 2949
mp 701 798 2950
intro 2951
gen 2952
mp 1372 1404 2953
intro 2954
dne 2955
intro 2956
mp 1191 798 798
intro 2958
intro 2959
mp 1193 798 2960
intro 2961
dne 2962
mp 1191 2957 2963
intro 2964
mp 1189 798 798
intro 2966
intro 2967
mp 1193 798 2968
intro 2969
dne 2970
mp 1189 2965 2971
intro 2972
mp 1194 2973 798
mp 1355 798 2974
intro 2975
gen 2976
mp 1196 1351 2977
intro 2978
dne 2979
intro 2980
mp 642 798 798
intro 2982
intro 2983
mp 816 798 2984
intro 2985
dne 2986
mp 642 2981 2987
intro 2988
mp 815 798 798
intro 2990
intro 2991
mp 816 798 2992
intro 2993
dne 2994
mp 815 2989 2995
intro 2996
mp 817 798 798
intro 2998
intro 2999
mp 819 798 3000
intro 3001
dne 3002
mp 817 2997 3003
intro 3004
mp 819 798 1122
intro 3006
dne 3007
mp 553 3005 3008
intro 3009
mp 820 3010 798
intro 3011
intro 3012
gen 3013
gen 3014
gen 3015
gen 3016
gen 3017
gen 3018
intro 3019
gen 3020
mp 865 1137 3021
intro 3022
gen 3023
mp 797 803 3024
intro 3025
+ 137 118
+ 3027 1
= 3028 725
imp 3029 80
all 3030
imp 3031 80
= 724 3027
imp 3033 80
all 3034
imp 3035 80
* 204 103
+ 3037 17
s 3038
+ 3039 1
+ 3037 204
= 3040 3041
imp 3042 80
all 3043
imp 3044 80
+ 3041 1
= 3046 5
imp 3047 80
all 3048
imp 3049 80
= 3040 5
imp 3051 80
all 3052
imp 3053 80
imp 3050 3054
imp 3045 3055
* 17 103
* 341 118
+ 3058 103
s 3059
+ 3060 1
= 3061 17
imp 3062 80
all 3063
imp 3064 80
= 3061 5
imp 3066 80
all 3067
imp 3068 80
imp 99 3069
imp 3065 3070
all 3071
+ 139 103
+ 139 1
s 3074
spec 116 3075 798
spec 3072 3073 3076
spec 3056 3057 3077
+ 5 137
s 3079
+ 3080 1
= 3081 3027
imp 3082 80
all 3083
imp 3084 80
= 724 3080
imp 3086 80
all 3087
imp 3088 80
+ 17 3037
s 3090
= 3040 3091
imp 3092 80
all 3093
imp 3094 80
+ 3091 1
= 3096 5
imp 3097 80
all 3098
imp 3099 80
imp 3100 3054
imp 3095 3101
+ 1 139
s 3103
spec 3072 3104 3076
spec 3102 3073 3105
= 3075 3104
= 723 1
imp 3108 3054
spec 101 3075 798
spec 3109 3104 3110
* 5 103
+ 1 3112
+ 51 3113
= 1 3080
= 3080 1
+ 3113 51
* 17 118
+ 5 3118
+ 3119 51
= 3120 1
+ 51 3112
+ 1 3122
+ 5 394
+ 51 8
= 3124 3125
spec 34 1 798
spec 33 51 3127
spec 3126 3112 3128
+ 3112 51
+ 1 3130
+ 3118 51
+ 5 3132
= 3133 8
+ 3118 1
+ 1 3118
= 3135 3136
spec 15 3112 798
spec 3137 51 3138
refl 3131
law 3140
subst 3134 3130 3122 3139 3141
+ 3119 1
+ 5 3135
= 3143 3144
spec 23 1 798
spec 22 3112 3146
spec 3145 51 3147
subst 3121 3131 3123 3142 3148
subst 3121 3123 3114 3129 3149
s 3113
= 1 3120
+ 3113 0
s 3153
+ 3119 0
s 3155
= 3156 167
add0 3113
law 3158
refl 3154
law 3160
subst 3157 3153 3113 3159 3161
addS 3113 0
law 3163
subst 3121 3154 3151 3162 3164
refl 3117
law 3166
subst 3152 3117 3151 3165 3167
= 3080 167
= 3079 8
* 118 1
* 1 118
= 3171 3172
spec 63 103 798
spec 3173 5 3174
refl 3103
law 3176
subst 3170 139 3112 3175 3177
refl 3104
law 3179
subst 3169 3103 3113 3178 3180
subst 3116 3151 3117 3168 3181
subst 3116 3117 3114 3150 3182
subst 3115 3104 3114 3183 3180
= 723 167
= 722 1
+ 3112 1
spec 3137 1 3138
= 722 13
refl 3074
law 3190
subst 3189 139 3112 3175 3191
subst 3186 3187 3113 3188 3192
refl 3075
law 3194
subst 3185 3074 3113 3193 3195
subst 3108 3151 3117 3168 3196
subst 3108 3117 3114 3150 3197
subst 3108 3114 3104 3184 3198
mp 3107 3111 3199
mp 3089 3106 3200
+ 118 137
+ 3202 1
= 3203 3027
imp 3204 80
all 3205
imp 3206 80
= 3081 3202
imp 3208 80
all 3209
imp 3210 80
+ 204 3037
= 3096 3212
imp 3213 80
all 3214
imp 3215 80
+ 3212 1
= 3217 5
imp 3218 80
all 3219
imp 3220 80
imp 3221 3100
imp 3216 3222
+ 103 3058
s 3224
+ 3225 1
= 3226 17
imp 3227 80
all 3228
imp 3229 80
= 3226 5
imp 3231 80
all 3232
imp 3233 80
imp 99 3234
imp 3230 3235
all 3236
+ 103 139
spec 116 3104 798
spec 3237 3238 3239
spec 3223 3073 3240
= 138 137
imp 3242 80
all 3243
imp 3244 80
+ 3037 1
= 3246 5
imp 3247 80
all 3248
imp 3249 80
+ 204 5
= 3096 3251
imp 3252 80
all 3253
imp 3254 80
imp 3250 3255
imp 1510 3256
= 365 341
imp 3258 80
all 3259
imp 3260 80
+ 103 17
s 3262
+ 3263 1
+ 341 5
= 3264 3265
imp 3266 80
all 3267
imp 3268 80
imp 99 3269
imp 3261 3270
all 3271
spec 712 1 798
spec 711 103 3273
spec 3272 139 3274
spec 3257 139 3275
mp 721 3276 798
spec 83 139 798
mp 3245 3277 3278
mp 3211 3241 3279
= 3238 3073
= 3202 1
imp 3282 3221
spec 101 3238 798
spec 3283 3073 3284
+ 3112 103
= 1 3027
+ 1 118
= 3027 3288
refl 3073
law 3290
subst 3289 139 3112 3175 3291
subst 3287 3073 3286 3292 3291
+ 103 3112
= 119 3288
spec 15 103 798
spec 3295 3112 3296
= 3202 119
refl 3238
law 3299
subst 3298 139 3112 3175 3300
subst 3282 3294 3286 3297 3301
subst 3282 3286 3073 3293 3302
mp 3281 3285 3303
mp 3207 3280 3304
mp 3085 3201 3305
mp 3036 3078 3306
* 150 118
+ 3308 1
= 3309 725
imp 3310 80
all 3311
imp 3312 80
= 3028 3308
imp 3314 80
all 3315
imp 3316 80
* 225 204
= 3046 3318
imp 3319 80
all 3320
imp 3321 80
+ 3318 1
= 3323 5
imp 3324 80
all 3325
imp 3326 80
imp 3327 3050
imp 3322 3328
+ 3058 341
+ 3330 1
= 3331 17
imp 3332 80
all 3333
imp 3334 80
= 3331 5
imp 3336 80
all 3337
imp 3338 80
imp 99 3339
imp 3335 3340
all 3341
* 6 103
spec 116 3073 798
spec 3342 3343 3344
spec 3329 3057 3345
= 3073 3343
= 3027 1
imp 3348 3050
spec 101 3073 798
spec 3349 3343 3350
= 1 3308
= 3308 1
+ 51 5
* 3354 103
+ 51 17
* 3356 118
= 3357 1
+ 539 3112
+ 946 3118
= 3360 3136
spec 53 103 798
refl 3359
law 3363
subst 3361 539 103 3362 3364
* 3356 1
+ 52 67
= 3366 3367
* 3354 1
+ 52 56
= 3369 3370
all 3371
spec 77 51 798
spec 3372 5 3373
spec 3368 103 3374
subst 3358 3359 3294 3365 3375
subst 3358 3294 3286 3297 3376
= 3308 3172
= 150 1
+ 5 51
= 25 42
spec 15 5 798
spec 3381 51 3382
+ 17 51
= 1 3384
= 3384 1
+ 5 0
s 3387
+ 17 0
s 3389
= 3390 167
add0 5
law 3392
refl 3388
law 3394
subst 3391 3387 5 3393 3395
addS 5 0
law 3397
subst 3386 3388 6 3396 3398
refl 3380
law 3400
subst 3385 3380 6 3399 3401
subst 3379 3380 3354 3383 3402
refl 3343
law 3404
subst 3378 6 3354 3403 3405
subst 3353 3355 3286 3377 3406
subst 3352 3343 3286 3407 3405
subst 3348 3286 3343 3408 3292
mp 3347 3351 3409
mp 3317 3346 3410
+ 725 1
= 3412 725
imp 3413 80
all 3414
imp 3415 80
* 118 204
= 3323 3417
imp 3418 80
all 3419
imp 3420 80
+ 3417 1
= 3422 5
imp 3423 80
all 3424
imp 3425 80
imp 3426 3327
imp 3421 3427
* 202 341
+ 3429 1
= 3430 17
imp 3431 80
all 3432
imp 3433 80
= 3430 5
imp 3435 80
all 3436
imp 3437 80
imp 99 3438
imp 3434 3439
all 3440
spec 116 3343 798
spec 3441 3057 3442
spec 3428 3057 3443
= 119 118
imp 3445 80
all 3446
imp 3447 80
+ 204 1
= 3449 5
imp 3450 80
all 3451
imp 3452 80
* 118 5
= 3323 3454
imp 3455 80
all 3456
imp 3457 80
imp 3453 3458
imp 1492 3459
= 203 204
imp 3461 80
all 3462
imp 3463 80
* 202 17
+ 3465 1
* 204 5
= 3466 3467
imp 3468 80
all 3469
imp 3470 80
imp 99 3471
imp 3464 3472
all 3473
= 1454 103
imp 3475 80
all 3476
imp 3477 80
* 205 17
+ 3479 1
= 3480 139
imp 3481 80
all 3482
imp 3483 80
imp 99 3484
imp 3478 3485
all 3486
all 3487
spec 148 6 798
spec 3488 17 3489
spec 3474 103 3490
spec 3460 103 3491
mp 717 3492 798
spec 83 103 798
mp 3448 3493 3494
mp 3313 3444 3495
= 3057 3057
= 725 1
imp 3498 3426
spec 101 3057 798
spec 3499 3057 3500
refl 3057
law 3502
mp 3497 3501 3503
mp 3416 3496 3504
mp 3313 3411 3505
mp 3032 3307 3506
intro 3507
intro 3508
gen 3509
gen 3510
gen 3511
gen 3512
mp 735 3026 3513
intro 3514
+ 202 17
+ 3516 1
= 3517 126
imp 3518 80
all 3519
imp 3520 80
= 703 3516
imp 3522 80
all 3523
imp 3524 80
+ 204 103
s 3526
+ 3527 1
+ 205 103
= 3528 3529
imp 3530 80
all 3531
imp 3532 80
+ 3529 1
= 3534 5
imp 3535 80
all 3536
imp 3537 80
= 3528 5
imp 3539 80
all 3540
imp 3541 80
imp 3538 3542
imp 3533 3543
+ 341 118
s 3545
+ 3546 1
= 3547 17
imp 3548 80
all 3549
imp 3550 80
= 3547 5
imp 3552 80
all 3553
imp 3554 80
imp 99 3555
imp 3551 3556
all 3557
+ 225 5
s 126
spec 116 3560 798
spec 3558 3559 3561
spec 3544 25 3562
= 3560 3559
= 702 1
imp 3565 3542
spec 101 3560 798
spec 3566 3559 3567
= 1 3516
s 119
= 203 3570
spec 11 103 798
spec 3571 5 3572
refl 3559
law 3574
subst 3569 3559 3560 3573 3575
mp 3564 3568 3576
mp 3525 3563 3577
+ 118 5
= 3534 3579
imp 3580 80
all 3581
imp 3582 80
imp 112 3583
imp 1458 3584
+ 423 1
= 3586 204
imp 3587 80
all 3588
imp 3589 80
+ 423 17
+ 3591 1
= 3592 3251
imp 3593 80
all 3594
imp 3595 80
imp 99 3596
imp 3590 3597
all 3598
+ 554 1
= 3600 103
imp 3601 80
all 3602
imp 3603 80
+ 554 17
+ 3605 1
= 3606 126
imp 3607 80
all 3608
imp 3609 80
imp 99 3610
imp 3604 3611
all 3612
all 3613
spec 135 225 798
spec 3614 17 3615
spec 3599 5 3616
spec 3585 1 3617
mp 701 3618 798
mp 99 3619 798
mp 3521 3578 3620
intro 3621
intro 3622
gen 3623
gen 3624
gen 3625
gen 3626
mp 713 3515 3627
intro 3628
= 394 947
imp 3630 80
all 3631
imp 3632 80
+ 952 0
= 204 3634
imp 3635 80
all 3636
imp 3637 80
imp 3638 80
imp 3633 3639
imp 3640 80
s 480
s 3642
* 3643 118
s 3644
= 7 3645
imp 3646 80
all 3647
imp 3648 80
* 1 3645
+ 3650 5
= 204 3651
imp 3652 80
all 3653
imp 3654 80
imp 3655 80
imp 3649 3656
imp 3657 80
= 203 1197
imp 3659 80
all 3660
imp 3661 80
= 365 1820
imp 3663 80
all 3664
imp 3665 80
+ 1825 103
= 571 3667
imp 3668 80
all 3669
imp 3670 80
imp 3671 80
imp 3666 3672
imp 3673 80
* 202 480
s 3675
= 151 3676
imp 3677 80
all 3678
imp 3679 80
* 1 3676
+ 3681 17
= 577 3682
imp 3683 80
all 3684
imp 3685 80
imp 3686 80
imp 3680 3687
imp 3688 80
* 448 480
s 3690
= 7 3691
imp 3692 80
all 3693
imp 3694 80
* 1 3691
+ 3696 5
= 577 3697
imp 3698 80
all 3699
imp 3700 80
imp 3701 80
imp 3695 3702
imp 3703 80
imp 3704 1725
imp 3689 3705
imp 3674 3706
imp 3662 3707
all 3708
all 3709
all 3710
all 3711
imp 3712 80
imp 3658 3713
imp 3714 80
imp 3715 80
imp 3641 3716
imp 3717 80
* 3642 118
s 3719
= 365 3720
imp 3721 80
all 3722
imp 3723 80
* 1 3720
+ 3725 103
= 204 3726
imp 3727 80
all 3728
imp 3729 80
imp 3730 80
imp 3724 3731
imp 3732 80
= 203 624
imp 3734 80
all 3735
imp 3736 80
imp 3737 3707
all 3738
all 3739
all 3740
all 3741
imp 3742 80
imp 3733 3743
imp 3744 80
imp 3745 80
imp 3641 3746
imp 3747 80
imp 3733 3748
imp 3718 3749
= 394 977
imp 3751 80
all 3752
imp 3753 80
+ 982 0
= 341 3755
imp 3756 80
all 3757
imp 3758 80
imp 3759 80
imp 3754 3760
imp 3761 80
* 828 204
s 3763
= 7 3764
imp 3765 80
all 3766
imp 3767 80
* 1 3764
+ 3769 5
= 341 3770
imp 3771 80
all 3772
imp 3773 80
imp 3774 80
imp 3768 3775
imp 3776 80
= 203 1731
imp 3778 80
all 3779
imp 3780 80
= 365 1976
imp 3782 80
all 3783
imp 3784 80
+ 1981 103
= 624 3786
imp 3787 80
all 3788
imp 3789 80
imp 3790 80
imp 3785 3791
imp 3792 80
= 151 579
imp 3794 80
all 3795
imp 3796 80
+ 585 17
= 584 3798
imp 3799 80
all 3800
imp 3801 80
imp 3802 80
imp 3797 3803
imp 3804 80
* 448 577
s 3806
= 7 3807
imp 3808 80
all 3809
imp 3810 80
* 1 3807
+ 3812 5
= 584 3813
imp 3814 80
all 3815
imp 3816 80
imp 3817 80
imp 3811 3818
imp 3819 80
imp 3820 1792
imp 3805 3821
imp 3793 3822
imp 3781 3823
all 3824
all 3825
all 3826
all 3827
imp 3828 80
imp 3777 3829
imp 3830 80
imp 3831 80
imp 3762 3832
imp 3833 80
= 151 1357
imp 3835 80
all 3836
imp 3837 80
+ 1362 17
= 341 3839
imp 3840 80
all 3841
imp 3842 80
imp 3843 80
imp 3838 3844
imp 3845 80
= 203 1142
imp 3847 80
all 3848
imp 3849 80
imp 3850 3823
all 3851
all 3852
all 3853
all 3854
imp 3855 80
imp 3846 3856
imp 3857 80
imp 3858 80
imp 3762 3859
imp 3860 80
imp 3846 3861
imp 3834 3862
all 3863
= 428 546
imp 3865 80
all 3866
imp 3867 80
imp 3868 80
imp 544 3869
imp 3870 80
* 1205 103
s 3872
= 7 3873
imp 3874 80
all 3875
imp 3876 80
* 1 3873
+ 3878 5
= 428 3879
imp 3880 80
all 3881
imp 3882 80
imp 3883 80
imp 3877 3884
imp 3885 80
= 571 601
imp 3887 80
all 3888
imp 3889 80
imp 3890 80
imp 599 3891
imp 3892 80
= 571 616
imp 3894 80
all 3895
imp 3896 80
imp 3897 80
imp 614 3898
imp 3899 80
imp 3900 1858
imp 3893 3901
imp 1818 3902
imp 1803 3903
all 3904
all 3905
all 3906
all 3907
imp 3908 80
imp 3886 3909
imp 3910 80
imp 3911 80
imp 3871 3912
imp 3913 80
* 1162 103
s 3915
= 151 3916
imp 3917 80
all 3918
imp 3919 80
* 1 3916
+ 3921 17
= 428 3922
imp 3923 80
all 3924
imp 3925 80
imp 3926 80
imp 3920 3927
imp 3928 80
imp 1929 3903
all 3930
all 3931
all 3932
all 3933
imp 3934 80
imp 3929 3935
imp 3936 80
imp 3937 80
imp 3871 3938
imp 3939 80
imp 3929 3940
imp 3914 3941
all 3942
all 3943
* 1639 103
s 3945
= 7 3946
imp 3947 80
all 3948
imp 3949 80
* 1 3946
+ 3951 5
= 118 3952
imp 3953 80
all 3954
imp 3955 80
imp 3956 80
imp 3950 3957
imp 3958 80
imp 623 2015
imp 608 3960
imp 1974 3961
imp 2701 3962
all 3963
all 3964
all 3965
all 3966
imp 3967 80
imp 3959 3968
imp 3969 80
imp 3970 80
imp 553 3971
imp 3972 80
* 572 103
s 3974
= 151 3975
imp 3976 80
all 3977
imp 3978 80
* 1 3975
+ 3980 17
= 118 3981
imp 3982 80
all 3983
imp 3984 80
imp 3985 80
imp 3979 3986
imp 3987 80
imp 1959 3962
all 3989
all 3990
all 3991
all 3992
imp 3993 80
imp 3988 3994
imp 3995 80
imp 3996 80
imp 553 3997
imp 3998 80
imp 3988 3999
imp 3973 4000
all 4001
all 4002
all 4003
* 1700 103
s 4005
= 7 4006
imp 4007 80
all 4008
imp 4009 80
* 1 4006
+ 4011 5
= 118 4012
imp 4013 80
all 4014
imp 4015 80
imp 4016 80
imp 4010 4017
imp 4018 80
= 1307 586
imp 4020 80
all 4021
imp 4022 80
imp 4023 80
imp 583 4024
imp 4025 80
imp 623 2157
imp 608 4027
imp 4026 4028
imp 2719 4029
all 4030
all 4031
all 4032
all 4033
imp 4034 80
imp 4019 4035
imp 4036 80
imp 4037 80
imp 553 4038
imp 4039 80
* 1197 103
s 4041
= 151 4042
imp 4043 80
all 4044
imp 4045 80
* 1 4042
+ 4047 17
= 118 4048
imp 4049 80
all 4050
imp 4051 80
imp 4052 80
imp 4046 4053
imp 4054 80
imp 2104 4029
all 4056
all 4057
all 4058
all 4059
imp 4060 80
imp 4055 4061
imp 4062 80
imp 4063 80
imp 553 4064
imp 4065 80
imp 4055 4066
imp 4040 4067
all 4068
all 4069
all 4070
all 4071
= 118 2742
imp 4073 80
all 4074
imp 4075 80
imp 4076 80
imp 2740 4077
imp 4078 80
imp 623 2290
imp 608 4080
imp 593 4081
imp 2753 4082
all 4083
all 4084
all 4085
all 4086
imp 4087 80
imp 4079 4088
imp 4089 80
imp 4090 80
imp 553 4091
imp 4092 80
= 118 2239
imp 4094 80
all 4095
imp 4096 80
imp 4097 80
imp 2237 4098
imp 4099 80
imp 2250 4082
all 4101
all 4102
all 4103
all 4104
imp 4105 80
imp 4100 4106
imp 4107 80
imp 4108 80
imp 553 4109
imp 4110 80
imp 4100 4111
imp 4093 4112
all 4113
all 4114
all 4115
all 4116
all 4117
imp 593 2406
imp 576 4119
all 4120
all 4121
all 4122
all 4123
imp 4124 80
imp 570 4125
imp 4126 80
imp 4127 80
imp 553 4128
imp 4129 80
imp 667 4119
all 4131
all 4132
all 4133
all 4134
imp 4135 80
imp 663 4136
imp 4137 80
imp 4138 80
imp 553 4139
imp 4140 80
imp 663 4141
imp 4130 4142
all 4143
all 4144
all 4145
all 4146
all 4147
all 4148
spec 687 428 798
spec 4149 341 4150
spec 4118 204 4151
spec 4072 118 4152
spec 4004 103 4153
spec 3944 17 4154
spec 3864 5 4155
spec 3750 1 4156
intro 4157
gen 4158
gen 4159
gen 4160
gen 4161
gen 4162
gen 4163
gen 4164
gen 4165
mp 697 3629 4166
intro 4167
= 151 480
imp 4169 80
all 4170
imp 4171 80
* 5 577
s 4173
+ 4174 1
= 4175 347
imp 4176 80
all 4177
imp 4178 80
+ 352 4173
= 118 4180
imp 4181 80
all 4182
imp 4183 80
imp 4184 80
imp 4179 4185
imp 4186 80
imp 271 4187
imp 4172 4188
all 4189
all 4190
* 423 5
s 4192
= 365 4193
imp 4194 80
all 4195
imp 4196 80
* 1 4193
+ 4198 103
= 17 4199
imp 4200 80
all 4201
imp 4202 80
imp 4203 80
imp 4197 4204
imp 4205 80
imp 4206 80
imp 4191 4207
imp 4208 80
imp 4209 80
imp 336 4210
imp 4211 80
imp 4212 80
all 4213
imp 4214 80
imp 4215 80
all 4216
imp 4217 80
= 17 3172
imp 4219 80
imp 4218 4220
imp 4221 80
imp 4222 80
all 4223
imp 4224 80
= 151 577
imp 4226 80
all 4227
imp 4228 80
* 5 584
s 4230
+ 4231 1
= 4232 347
imp 4233 80
all 4234
imp 4235 80
+ 352 4230
= 118 4237
imp 4238 80
all 4239
imp 4240 80
imp 4241 80
imp 4236 4242
imp 4243 80
imp 271 4244
imp 4229 4245
all 4246
all 4247
* 554 5
s 4249
= 365 4250
imp 4251 80
all 4252
imp 4253 80
* 1 4250
+ 4255 103
= 17 4256
imp 4257 80
all 4258
imp 4259 80
imp 4260 80
imp 4254 4261
imp 4262 80
imp 4263 80
imp 4248 4264
imp 4265 80
imp 4266 80
imp 336 4267
imp 4268 80
imp 4269 80
all 4270
imp 4271 80
imp 4272 80
all 4273
imp 4274 80
* 1 204
= 103 4276
imp 4277 80
imp 4275 4278
imp 4279 80
imp 4280 80
all 4281
imp 4282 80
s 3479
= 7 4284
imp 4285 80
all 4286
imp 4287 80
* 1 4284
+ 4289 5
= 103 4290
imp 4291 80
all 4292
imp 4293 80
imp 4294 80
imp 4288 4295
imp 4296 80
imp 4297 80
all 4298
= 204 264
imp 4300 80
all 4301
imp 4302 80
imp 4303 80
imp 262 4304
imp 4305 80
imp 4306 80
all 4307
imp 4308 80
all 4309
spec 421 5 798
spec 4310 1 4311
spec 419 103 4312
= 151 584
imp 4314 80
all 4315
imp 4316 80
imp 4317 921
all 4318
all 4319
* 3642 5
s 4321
= 365 4322
imp 4323 80
all 4324
imp 4325 80
* 1 4322
+ 4327 103
= 17 4328
imp 4329 80
all 4330
imp 4331 80
imp 4332 80
imp 4326 4333
imp 4334 80
imp 4335 80
imp 4320 4336
imp 4337 80
imp 4338 80
imp 336 4339
imp 4340 80
imp 4341 80
all 4342
imp 4343 80
imp 4344 80
all 4345
imp 4346 80
* 1 341
= 118 4348
imp 4349 80
imp 4347 4350
imp 4351 80
imp 4352 80
all 4353
imp 4354 80
spec 4353 1 798
= 118 329
imp 4357 80
all 4358
imp 4359 80
imp 4360 80
imp 327 4361
imp 4362 80
= 341 264
imp 4364 80
all 4365
imp 4366 80
imp 4367 80
imp 262 4368
imp 4369 80
= 341 4180
imp 4371 80
all 4372
imp 4373 80
imp 4374 80
imp 4179 4375
imp 4376 80
imp 4370 4377
imp 4172 4378
all 4379
all 4380
= 151 4193
imp 4382 80
all 4383
imp 4384 80
+ 4198 17
= 118 4386
imp 4387 80
all 4388
imp 4389 80
imp 4390 80
imp 4385 4391
imp 4392 80
imp 4393 80
imp 4381 4394
imp 4395 80
imp 4396 80
imp 4363 4397
imp 4398 80
imp 4399 80
all 4400
imp 4401 80
spec 4273 17 798
* 51 17
s 4404
= 321 4405
imp 4406 80
all 4407
imp 4408 80
* 1 4405
+ 4410 51
= 103 4411
imp 4412 80
all 4413
imp 4414 80
imp 4415 80
imp 4409 4416
imp 4417 80
s 3308
= 7 4419
imp 4420 80
all 4421
imp 4422 80
* 1 4419
+ 4424 5
= 204 4425
imp 4426 80
all 4427
imp 4428 80
imp 4429 80
imp 4423 4430
imp 4431 80
* 345 118
s 4433
= 483 4434
imp 4435 80
all 4436
imp 4437 80
* 1 4434
+ 4439 481
= 204 4440
imp 4441 80
all 4442
imp 4443 80
imp 4444 80
imp 4438 4445
imp 4446 80
imp 4432 4447
imp 479 4448
all 4449
all 4450
imp 4451 4298
imp 4452 80
imp 4453 80
imp 4418 4454
imp 4455 80
spec 4400 5 798
mp 4418 798 798
= 151 554
imp 4459 80
all 4460
imp 4461 80
= 365 3642
imp 4463 80
all 4464
imp 4465 80
s 3318
= 7 4467
imp 4468 80
all 4469
imp 4470 80
* 1 4467
+ 4472 5
= 341 4473
imp 4474 80
all 4475
imp 4476 80
imp 4477 80
imp 4471 4478
imp 4479 80
s 225
* 4481 204
s 4482
= 4175 4483
imp 4484 80
all 4485
imp 4486 80
* 1 4483
+ 4488 4173
= 341 4489
imp 4490 80
all 4491
imp 4492 80
imp 4493 80
imp 4487 4494
imp 4495 80
imp 4480 4496
imp 4466 4497
= 151 759
imp 4499 80
all 4500
imp 4501 80
* 345 341
s 4503
= 4232 4504
imp 4505 80
all 4506
imp 4507 80
* 1 4504
+ 4509 4230
= 428 4510
imp 4511 80
all 4512
imp 4513 80
imp 4514 80
imp 4508 4515
imp 4516 80
imp 1387 4517
imp 4502 4518
all 4519
spec 4520 5 798
spec 4498 1 4521
+ 428 1
= 4523 554
imp 4524 80
all 4525
imp 4526 80
= 365 480
imp 4528 80
all 4529
imp 4530 80
+ 480 1
= 4532 5
imp 4533 80
all 4534
imp 4535 80
imp 4536 2083
imp 4531 4537
= 203 17
imp 4539 80
all 4540
imp 4541 80
= 203 5
imp 4543 80
all 4544
imp 4545 80
imp 99 4546
imp 4542 4547
all 4548
spec 116 6 798
spec 4549 341 4550
spec 4538 423 4551
mp 479 4552 798
spec 93 341 798
mp 4527 4553 4554
mp 4462 4522 4555
mp 4432 4556 798
intro 4557
intro 4558
gen 4559
gen 4560
mp 4451 798 4561
mp 4297 4562 798
intro 4563
mp 4453 4458 4564
intro 4565
mp 4456 4457 4566
intro 4567
mp 4402 4403 4568
intro 4569
mp 4275 798 4570
s 205
* 4572 17
s 4573
= 344 4574
imp 4575 80
all 4576
imp 4577 80
* 1 4574
+ 4579 342
= 103 4580
imp 4581 80
all 4582
imp 4583 80
imp 4584 80
imp 4578 4585
imp 4586 80
= 203 4574
imp 4588 80
all 4589
imp 4590 80
+ 4579 118
= 103 4592
imp 4593 80
all 4594
imp 4595 80
imp 4596 80
imp 4591 4597
imp 4598 80
s 423
* 4600 103
s 4601
= 1454 4602
imp 4603 80
all 4604
imp 4605 80
* 1 4602
+ 4607 204
= 118 4608
imp 4609 80
all 4610
imp 4611 80
imp 4612 80
imp 4606 4613
imp 4614 80
= 7 4602
imp 4616 80
all 4617
imp 4618 80
+ 4607 5
= 118 4620
imp 4621 80
all 4622
imp 4623 80
imp 4624 80
imp 4619 4625
imp 4626 80
= 118 1
imp 4627 4628
imp 4615 4629
* 555 118
s 4631
= 151 4632
imp 4633 80
all 4634
imp 4635 80
* 1 4632
+ 4637 17
= 204 4638
imp 4639 80
all 4640
imp 4641 80
imp 4642 80
imp 4636 4643
imp 4644 80
= 7 4632
imp 4646 80
all 4647
imp 4648 80
+ 4637 5
= 204 4650
imp 4651 80
all 4652
imp 4653 80
imp 4654 80
imp 4649 4655
imp 4656 80
imp 4657 95
imp 4645 4658
all 4659
= 151 4467
imp 4661 80
all 4662
imp 4663 80
+ 4472 17
= 341 4665
imp 4666 80
all 4667
imp 4668 80
imp 4669 80
imp 4664 4670
imp 4671 80
imp 4480 95
imp 4672 4673
all 4674
all 4675
= 428 293
imp 4677 80
all 4678
imp 4679 80
imp 4680 80
imp 291 4681
imp 4682 80
= 428 305
imp 4684 80
all 4685
imp 4686 80
imp 4687 80
imp 304 4688
imp 4689 80
imp 4690 95
imp 4683 4691
all 4692
all 4693
all 4694
spec 318 17 798
spec 4695 5 4696
spec 4676 202 4697
spec 4660 103 4698
spec 4630 4276 4699
mp 4599 4700 798
= 1454 205
imp 4702 80
all 4703
imp 4704 80
= 3586 423
imp 4706 80
all 4707
imp 4708 80
* 423 103
s 4710
= 7 4711
imp 4712 80
all 4713
imp 4714 80
* 1 4711
+ 4716 5
= 118 4717
imp 4718 80
all 4719
imp 4720 80
imp 4721 80
imp 4715 4722
imp 4723 80
= 431 4602
imp 4725 80
all 4726
imp 4727 80
+ 4607 429
= 118 4729
imp 4730 80
all 4731
imp 4732 80
imp 4733 80
imp 4728 4734
imp 4735 80
imp 4724 4736
imp 4709 4737
imp 4462 4448
all 4739
spec 4740 118 798
spec 4738 1 4741
spec 83 202 798
mp 4705 4742 4743
mp 4297 4744 798
mp 4587 4701 4745
mp 4277 4571 4746
intro 4747
mp 4280 4356 4748
intro 4749
mp 4355 798 4750
intro 4751
gen 4752
mp 4299 4313 4753
intro 4754
dne 4755
intro 4756
mp 463 798 798
intro 4758
intro 4759
mp 465 798 4760
intro 4761
dne 4762
mp 463 4757 4763
intro 4764
mp 447 798 798
intro 4766
intro 4767
mp 465 798 4768
intro 4769
dne 4770
mp 447 4765 4771
intro 4772
mp 466 798 798
intro 4774
intro 4775
mp 468 798 4776
intro 4777
dne 4778
mp 466 4773 4779
intro 4780
mp 336 798 798
intro 4782
intro 4783
mp 468 798 4784
intro 4785
dne 4786
mp 336 4781 4787
intro 4788
mp 469 4789 798
mp 4283 798 4790
intro 4791
gen 4792
mp 471 798 4793
intro 4794
dne 4795
mp 4225 798 4796
intro 4797
gen 4798
mp 474 798 4799
intro 4800
dne 4801
intro 4802
gen 4803
gen 4804
gen 4805
mp 538 4168 4806
intro 4807
imp 280 80
all 4809
* 287 1
+ 4811 5
= 4812 17
imp 4813 80
all 4814
imp 4815 80
imp 4816 80
imp 304 4817
imp 4818 80
imp 4819 80
all 4820
imp 4821 80
* 167 5
spec 410 4823 798
spec 4822 17 4824
imp 312 80
all 4826
imp 4827 80
spec 4826 1 798
= 4812 204
imp 4830 80
all 4831
imp 4832 80
imp 4833 80
imp 304 4834
imp 4835 80
imp 4836 312
* 150 204
s 4838
= 7 4839
imp 4840 80
all 4841
imp 4842 80
* 4839 1
+ 4844 5
= 4845 341
imp 4846 80
all 4847
imp 4848 80
imp 4849 80
imp 4843 4850
imp 4851 80
* 1 4839
+ 4853 5
= 341 4854
imp 4855 80
all 4856
imp 4857 80
imp 4858 80
imp 4843 4859
imp 4860 80
imp 4852 4861
all 4862
= 273 428
imp 4864 80
all 4865
imp 4866 80
imp 4867 80
imp 262 4868
imp 4869 80
= 428 264
imp 4871 80
all 4872
imp 4873 80
imp 4874 80
imp 262 4875
imp 4876 80
imp 4870 4877
all 4878
all 4879
spec 415 103 798
spec 4880 17 4881
spec 4863 5 4882
spec 4837 1 4883
mp 280 4884 798
mp 271 4829 4885
intro 4886
mp 4828 798 4887
intro 4888
gen 4889
mp 4810 4825 4890
intro 4891
dne 4892
gen 4893
gen 4894
gen 4895
mp 422 4808 4896
intro 4897
mp 262 798 798
intro 4899
intro 4900
mp 279 798 4901
intro 4902
dne 4903
mp 262 798 4904
mp 277 798 798
intro 4906
intro 4907
mp 279 798 4908
intro 4909
dne 4910
spec 295 1 798
= 204 1
* 287 5
+ 4914 17
= 4915 42
= 4811 292
spec 63 258 798
spec 4917 1 4918
refl 273
law 4920
subst 4916 272 263 4919 4921
= 1 4915
subst 4923 273 118 798 4921
subst 4913 273 264 4922 4924
mp 265 4912 4925
intro 4926
mp 297 798 4927
intro 4928
gen 4929
mp 276 4911 4930
intro 4931
dne 4932
mp 268 4905 4933
intro 4934
intro 4935
gen 4936
gen 4937
gen 4938
gen 4939
mp 416 4898 4940
intro 4941
= 243 150
imp 4943 80
all 4944
imp 4945 80
imp 4946 80
imp 242 4947
imp 4948 80
imp 4949 80
all 4950
imp 4951 80
imp 409 4952
all 4953
= 7 150
imp 4955 80
all 4956
imp 4957 80
* 150 1
+ 4959 5
= 4960 0
imp 4961 80
all 4962
imp 4963 80
imp 4964 80
imp 4958 4965
imp 4966 80
imp 4967 80
all 4968
imp 4969 80
ind 409
+ 55 0
= 4972 0
imp 4973 80
all 4974
imp 4975 80
imp 4976 80
imp 398 4977
imp 4978 80
spec 4968 0 798
spec 398 1 798
mp 398 798 4981
* 167 0
+ 4983 0
= 4984 0
spec 4974 0 798
* 6 0
+ 4987 0
= 4988 1
mul0 167
law 4990
add0 4983
law 4992
subst 4989 4983 0 4991 4993
mp 4985 4986 4994
intro 4995
mp 4976 4982 4996
intro 4997
mp 4979 4980 4998
intro 4999
mp 4970 4971 5000
= 7 202
imp 5002 80
all 5003
imp 5004 80
+ 213 5
= 5006 225
imp 5007 80
all 5008
imp 5009 80
imp 5010 80
imp 5005 5011
imp 5012 80
imp 5013 80
all 5014
imp 5015 80
mp 403 798 798
intro 5017
intro 5018
mp 405 798 5019
intro 5020
dne 5021
= 7 205
imp 5023 80
all 5024
imp 5025 80
* 205 1
+ 5027 5
= 5028 202
imp 5029 80
all 5030
imp 5031 80
imp 5032 80
imp 5026 5033
imp 5034 80
imp 5035 80
all 5036
imp 5037 80
= 6 225
imp 5039 80
+ 345 1
= 5041 202
imp 5042 80
all 5043
imp 5044 80
+ 213 150
= 5046 225
imp 5047 80
all 5048
imp 5049 80
imp 5050 80
imp 5045 5051
imp 5052 80
spec 5036 6 798
= 151 202
imp 5055 80
all 5056
imp 5057 80
imp 3379 80
+ 4481 1
= 5060 5
imp 5061 80
all 5062
imp 5063 80
imp 5059 5064
imp 2083 5065
spec 189 6 798
spec 5066 225 5067
mp 5058 5068 798
mp 5040 5069 798
mp 5045 798 5070
+ 230 6
= 5072 150
spec 5048 1 798
+ 210 150
= 5075 1
s 243
+ 210 17
s 5078
= 5079 167
refl 5077
law 5081
subst 5080 243 17 798 5082
addS 230 5
law 5084
subst 5076 5077 150 5083 5085
mp 5073 5074 5086
intro 5087
mp 5050 5071 5088
intro 5089
mp 5053 5054 5090
intro 5091
mp 5038 798 5092
intro 5093
= 394 202
imp 5095 80
all 5096
imp 5097 80
+ 213 0
= 5099 225
imp 5100 80
all 5101
imp 5102 80
imp 5103 80
imp 5098 5104
imp 5105 80
spec 5036 0 798
spec 398 103 798
mp 5098 798 5108
* 225 167
+ 5110 0
= 5111 150
spec 5101 167 798
* 202 6
+ 5114 0
= 5115 1
+ 230 225
+ 210 202
= 5118 1
+ 61 1
+ 61 150
= 5120 5121
= 1 202
= 1 150
refl 6
law 5125
subst 5124 6 225 798 5126
refl 225
law 5128
subst 5123 225 6 5127 5129
+ 55 6
refl 5131
law 5132
subst 5122 6 225 5130 5133
subst 5119 5072 150 5086 5134
mulS 225 1
law 5136
add0 5110
law 5138
subst 5116 5110 5117 5137 5139
subst 5116 5117 150 5135 5140
mp 5112 5113 5141
intro 5142
mp 5103 5109 5143
intro 5144
mp 5106 5107 5145
intro 5146
mp 5038 798 5147
intro 5148
mp 5040 5094 5149
intro 5150
dne 5151
mp 5038 798 5152
intro 5153
gen 5154
mp 402 5022 5155
intro 5156
dne 5157
intro 5158
mp 242 798 798
intro 5160
intro 5161
mp 405 798 5162
intro 5163
dne 5164
mp 242 5159 5165
mp 5016 798 5166
intro 5167
gen 5168
mp 408 798 5169
intro 5170
dne 5171
intro 5172
gen 5173
mp 4954 5001 5174
gen 5175
mp 411 4942 5176
intro 5177
imp 88 398
spec 157 0 798
spec 5179 1 5180
spec 88 1 798
mp 88 5181 5182
gen 5183
mp 399 5178 5184
intro 5185
= 5 51
= 17 51
= 203 4405
imp 5189 80
all 5190
imp 5191 80
+ 4410 118
= 103 5193
imp 5194 80
all 5195
imp 5196 80
imp 5197 80
imp 5192 5198
imp 5199 80
= 7 4405
imp 5201 80
all 5202
imp 5203 80
+ 4410 5
= 103 5205
imp 5206 80
all 5207
imp 5208 80
imp 5209 80
imp 5204 5210
imp 5211 80
= 103 1
imp 5212 5213
imp 5200 5214
= 7 540
imp 5216 80
all 5217
imp 5218 80
+ 545 5
= 118 5220
imp 5221 80
all 5222
imp 5223 80
imp 5224 80
imp 5219 5225
imp 5226 80
imp 5227 95
imp 877 5228
all 5229
= 341 293
imp 5231 80
all 5232
imp 5233 80
imp 5234 80
imp 291 5235
imp 5236 80
= 341 305
imp 5238 80
all 5239
imp 5240 80
imp 5241 80
imp 304 5242
imp 5243 80
imp 5244 95
imp 5237 5245
all 5246
all 5247
all 5248
spec 318 5 798
spec 5249 1 5250
spec 316 0 5251
spec 5230 17 5252
spec 5215 51 5253
mp 377 5254 798
mp 336 5255 798
intro 5256
mp 377 798 798
intro 5258
intro 5259
mp 379 798 5260
intro 5261
dne 5262
mp 377 5257 5263
intro 5264
mp 364 798 798
intro 5266
intro 5267
mp 379 798 5268
intro 5269
dne 5270
mp 364 5265 5271
intro 5272
mp 380 798 798
intro 5274
intro 5275
mp 382 798 5276
intro 5277
dne 5278
mp 380 5273 5279
intro 5280
mp 382 798 4784
intro 5282
dne 5283
mp 336 5281 5284
intro 5285
mp 383 5286 798
mp 5188 798 5287
intro 5288
gen 5289
mp 385 798 5290
intro 5291
dne 5292
mp 5187 798 5293
intro 5294
gen 5295
mp 388 798 5296
intro 5297
dne 5298
intro 5299
gen 5300
gen 5301
mp 393 5186 5302
intro 5303
+ 4811 17
= 5305 204
imp 5306 80
all 5307
imp 5308 80
imp 5309 80
imp 291 5310
imp 5311 80
* 202 204
s 5313
= 365 5314
imp 5315 80
all 5316
imp 5317 80
* 5314 1
+ 5319 103
= 5320 341
imp 5321 80
all 5322
imp 5323 80
imp 5324 80
imp 5318 5325
imp 5326 80
= 7 5314
imp 5328 80
all 5329
imp 5330 80
+ 5319 5
= 5332 341
imp 5333 80
all 5334
imp 5335 80
imp 5336 80
imp 5331 5337
imp 5338 80
imp 5339 973
imp 5327 5340
* 205 341
s 5342
= 151 5343
imp 5344 80
all 5345
imp 5346 80
* 5343 1
+ 5348 17
= 5349 428
imp 5350 80
all 5351
imp 5352 80
imp 5353 80
imp 5347 5354
imp 5355 80
= 7 5343
imp 5357 80
all 5358
imp 5359 80
+ 5348 5
= 5361 428
imp 5362 80
all 5363
imp 5364 80
imp 5365 80
imp 5360 5366
imp 5367 80
imp 5368 95
imp 5356 5369
all 5370
= 231 480
imp 5372 80
all 5373
imp 5374 80
imp 5375 80
imp 229 5376
imp 5377 80
= 243 480
imp 5379 80
all 5380
imp 5381 80
imp 5382 80
imp 242 5383
imp 5384 80
imp 5385 95
imp 5378 5386
all 5387
all 5388
spec 255 118 798
spec 5389 257 5390
spec 5371 5 5391
spec 5341 1 5392
* 1 5314
+ 5394 5
= 341 5395
imp 5396 80
all 5397
imp 5398 80
imp 5399 80
imp 5331 5400
imp 5401 80
imp 5402 5339
* 1374 1
+ 5404 5
= 5405 428
imp 5406 80
all 5407
imp 5408 80
imp 5409 80
imp 1378 5410
imp 5411 80
imp 1387 5412
all 5413
= 273 480
imp 5415 80
all 5416
imp 5417 80
imp 5418 80
imp 262 5419
imp 5420 80
imp 1397 5421
all 5422
all 5423
spec 284 118 798
spec 5424 103 5425
spec 5414 17 5426
spec 5403 5 5427
mp 300 5428 798
mp 5312 5393 5429
spec 5403 1 5427
mp 312 5431 798
mp 4836 5430 5432
intro 5433
intro 5434
gen 5435
gen 5436
gen 5437
gen 5438
gen 5439
mp 319 5304 5440
intro 5441
mp 270 798 4901
intro 5443
dne 5444
mp 262 798 5445
mp 268 798 798
intro 5447
intro 5448
mp 270 798 5449
intro 5450
dne 5451
spec 5307 1 798
= 4915 1
subst 1472 118 264 798 1474
subst 5454 264 118 5455 4922
mp 274 5453 5456
intro 5457
mp 5309 798 5458
intro 5459
gen 5460
mp 267 5452 5461
intro 5462
dne 5463
mp 277 5446 5464
intro 5465
intro 5466
gen 5467
gen 5468
gen 5469
gen 5470
mp 285 5442 5471
intro 5472
imp 215 80
all 5474
= 103 17
= 211 5078
+ 1 103
= 3288 5478
= 118 103
imp 5479 5480
+ 1 204
= 5482 13
= 204 5
imp 5483 5484
all 5485
spec 46 103 798
spec 5486 17 5487
spec 5481 210 5488
+ 3479 118
= 5490 1
= 341 1
+ 5027 103
+ 3479 103
= 5493 5494
= 8 103
imp 5496 80
all 5497
imp 5498 80
imp 5499 973
imp 112 5500
spec 193 5 798
spec 5501 1 5502
= 365 205
imp 5504 80
all 5505
imp 5506 80
= 203 423
imp 5508 80
all 5509
imp 5510 80
+ 500 103
= 5512 341
+ 5027 118
= 5514 341
imp 5515 178
imp 5513 5516
imp 5511 5517
= 1454 554
imp 5519 80
all 5520
imp 5521 80
+ 4192 118
= 5523 428
* 423 1
+ 5525 204
= 5526 428
imp 5527 178
imp 5524 5528
imp 5522 5529
all 5530
= 3586 3642
imp 5532 80
all 5533
imp 5534 80
+ 4249 204
= 5536 480
* 554 1
+ 5538 17
= 5539 480
imp 5540 178
imp 5537 5541
imp 5535 5542
all 5543
all 5544
= 203 759
imp 5546 80
all 5547
imp 5548 80
+ 4321 103
= 5550 577
* 3642 1
+ 5552 17
= 5553 577
imp 5554 178
imp 5551 5555
imp 5549 5556
all 5557
all 5558
all 5559
= 211 584
= 214 584
imp 5562 178
imp 5561 5563
imp 209 5564
all 5565
all 5566
all 5567
all 5568
spec 223 204 798
spec 5569 118 5570
spec 5560 17 5571
spec 5545 103 5572
spec 5531 1 5573
spec 5518 5 5574
mp 5507 5575 798
mp 215 5576 798
mp 212 5577 798
mp 99 5503 5578
= 1454 423
imp 5580 80
all 5581
imp 5582 80
= 5490 341
= 5493 341
imp 5585 5499
imp 5584 5586
imp 5583 5587
= 3586 554
imp 5589 80
all 5590
imp 5591 80
+ 4192 204
= 5593 428
+ 5525 118
= 5595 428
imp 5596 178
imp 5594 5597
imp 5592 5598
all 5599
= 3600 3642
imp 5601 80
all 5602
imp 5603 80
+ 4249 341
= 5605 480
imp 5606 5541
imp 5604 5607
all 5608
all 5609
spec 5560 103 5571
spec 5610 17 5611
spec 5600 5 5612
spec 5588 1 5613
mp 209 5614 798
mp 212 5615 798
mp 215 5616 798
mp 178 5579 5617
subst 945 5 1 5618 1064
subst 1070 1 5 5619 1090
refl 5078
law 5621
subst 5495 5 1 5620 5622
= 1 5512
refl 214
law 5625
subst 5624 214 204 798 5626
subst 5492 214 5078 5623 5627
subst 5491 204 5078 5628 798
mp 5477 5489 5629
mp 5476 798 5630
intro 5631
gen 5632
mp 5475 798 5633
intro 5634
dne 5635
mp 37 798 5636
intro 5637
gen 5638
mp 234 798 5639
intro 5640
dne 5641
intro 5642
mp 247 798 798
intro 5644
intro 5645
mp 249 798 5646
intro 5647
dne 5648
mp 247 5643 5649
intro 5650
mp 249 798 5162
intro 5652
dne 5653
mp 242 5651 5654
intro 5655
mp 250 5656 798
intro 5657
mp 235 798 798
intro 5659
intro 5660
mp 237 798 5661
intro 5662
dne 5663
mp 235 5658 5664
intro 5665
mp 229 798 798
intro 5667
intro 5668
mp 237 798 5669
intro 5670
dne 5671
mp 229 5666 5672
intro 5673
mp 238 5674 798
intro 5675
intro 5676
gen 5677
gen 5678
gen 5679
gen 5680
mp 256 5473 5681
intro 5682
s 5490
+ 5684 1
= 5685 5490
imp 5686 80
all 5687
imp 5688 80
spec 163 211 798
+ 5512 1
= 5691 5490
imp 5692 80
all 5693
imp 5694 80
= 5685 5512
imp 5696 80
all 5697
imp 5698 80
+ 4710 204
s 5700
+ 5701 1
* 423 17
+ 5703 118
= 5702 5704
imp 5705 80
all 5706
imp 5707 80
+ 5704 1
= 5709 5
imp 5710 80
all 5711
imp 5712 80
= 5702 5
imp 5714 80
all 5715
imp 5716 80
imp 5713 5717
imp 5708 5718
* 554 118
+ 5720 341
s 5721
+ 5722 1
= 5723 17
imp 5724 80
all 5725
imp 5726 80
= 5723 5
imp 5728 80
all 5729
imp 5730 80
imp 99 5731
imp 5727 5732
all 5733
s 211
spec 116 5735 798
spec 5734 214 5736
spec 5719 211 5737
+ 3479 205
+ 5739 1
= 5740 5512
imp 5741 80
all 5742
imp 5743 80
= 5685 5739
imp 5745 80
all 5746
imp 5747 80
+ 4710 423
= 5702 5749
imp 5750 80
all 5751
imp 5752 80
+ 5749 1
= 5754 5
imp 5755 80
all 5756
imp 5757 80
imp 5758 5717
imp 5753 5759
spec 5734 5118 5736
spec 5760 214 5761
+ 3479 202
+ 5763 1
= 5764 5739
imp 5765 80
all 5766
imp 5767 80
= 5685 5763
imp 5769 80
all 5770
imp 5771 80
+ 4710 205
= 5702 5773
imp 5774 80
all 5775
imp 5776 80
+ 5773 1
= 5778 5
imp 5779 80
all 5780
imp 5781 80
imp 5782 5717
imp 5777 5783
+ 210 225
spec 5734 5785 5736
spec 5784 5118 5786
= 5735 5785
= 5684 1
imp 5789 5717
spec 101 5735 798
spec 5790 5785 5791
= 1 5763
addS 210 103
law 5794
refl 5785
law 5796
subst 5793 5785 5735 5795 5797
mp 5788 5792 5798
mp 5772 5787 5799
= 3480 3479
imp 5801 80
all 5802
imp 5803 80
+ 4710 1
= 5805 4710
imp 5806 80
all 5807
imp 5808 80
= 1454 5
imp 5810 80
all 5811
imp 5812 80
+ 4710 5
= 5778 5814
imp 5815 80
all 5816
imp 5817 80
imp 5813 5818
imp 5809 5819
+ 5720 1
= 5821 5720
imp 5822 80
all 5823
imp 5824 80
+ 5720 17
+ 5826 1
+ 5720 5
= 5827 5828
imp 5829 80
all 5830
imp 5831 80
imp 99 5832
imp 5825 5833
all 5834
* 3642 204
+ 5836 1
= 5837 103
imp 5838 80
all 5839
imp 5840 80
+ 5836 17
+ 5842 1
= 5843 126
imp 5844 80
all 5845
imp 5846 80
imp 99 5847
imp 5841 5848
all 5849
all 5850
spec 135 210 798
spec 5851 210 5852
spec 5835 225 5853
spec 5820 202 5854
spec 83 210 798
mp 5804 5855 5856
mp 209 5857 798
mp 5768 5800 5858
mp 5748 5762 5859
+ 500 1
= 5861 5512
imp 5862 80
all 5863
imp 5864 80
= 5740 500
imp 5866 80
all 5867
imp 5868 80
= 5754 5703
imp 5870 80
all 5871
imp 5872 80
+ 5703 1
= 5874 5
imp 5875 80
all 5876
imp 5877 80
imp 5878 5758
imp 5873 5879
+ 5720 554
+ 5881 1
= 5882 17
imp 5883 80
all 5884
imp 5885 80
= 5882 5
imp 5887 80
all 5888
imp 5889 80
imp 99 5890
imp 5886 5891
all 5892
spec 116 5118 798
spec 5893 213 5894
spec 5880 214 5895
* 205 150
+ 5897 1
= 5898 500
imp 5899 80
all 5900
imp 5901 80
= 5740 5897
imp 5903 80
all 5904
imp 5905 80
* 423 225
= 5754 5907
imp 5908 80
all 5909
imp 5910 80
+ 5907 1
= 5912 5
imp 5913 80
all 5914
imp 5915 80
imp 5916 5758
imp 5911 5917
spec 5893 5114 5894
spec 5918 213 5919
= 5118 5114
= 5739 1
imp 5922 5758
spec 101 5118 798
spec 5923 5114 5924
= 1 5897
mulS 202 5
law 5927
refl 5114
law 5929
subst 5926 5114 5118 5928 5930
mp 5921 5925 5931
mp 5906 5920 5932
= 5912 4192
imp 5934 80
all 5935
imp 5936 80
imp 2083 5937
imp 4709 5938
= 3600 554
imp 5940 80
all 5941
imp 5942 80
* 554 17
+ 5944 1
= 5945 4249
imp 5946 80
all 5947
imp 5948 80
imp 99 5949
imp 5943 5950
all 5951
+ 3642 1
= 5953 103
imp 5954 80
all 5955
imp 5956 80
* 3642 17
+ 5958 1
= 5959 139
imp 5960 80
all 5961
imp 5962 80
imp 99 5963
imp 5957 5964
all 5965
all 5966
spec 148 202 798
spec 5967 202 5968
spec 5952 6 5969
spec 5939 1 5970
mp 4705 5971 4743
mp 186 5972 798
mp 5902 5933 5973
mp 5869 5896 5974
= 214 214
spec 5863 17 798
mp 5976 5977 5626
intro 5978
mp 5865 5975 5979
mp 5744 5860 5980
mp 5699 5738 5981
= 214 211
= 5512 1
imp 5984 5713
spec 101 214 798
spec 5985 211 5986
= 1 5490
refl 211
law 5989
subst 5988 211 204 798 5990
subst 5984 204 211 5991 798
mp 5983 5987 5992
mp 5695 5982 5993
mp 5689 5690 5994
intro 5995
imp 178 80
spec 200 1 798
spec 199 5 5998
mp 5997 5999 798
mp 186 5996 6000
intro 6001
dne 6002
intro 6003
intro 6004
intro 6005
gen 6006
gen 6007
gen 6008
gen 6009
gen 6010
gen 6011
mp 224 5683 6012
intro 6013
imp 1070 80
spec 189 1 798
spec 188 5 6016
imp 112 80
imp 6018 5499
spec 180 5 798
spec 6019 1 6020
mp 174 6021 798
mp 178 6017 6022
imp 973 112
spec 101 5 798
spec 6024 1 6025
subst 1070 1 5 798 1090
mp 95 6026 6027
mp 99 798 6028
intro 6029
mp 6015 6023 6030
intro 6031
gen 6032
gen 6033
mp 201 6014 6034
intro 6035
= 151 17
imp 6037 80
all 6038
imp 6039 80
spec 163 5 798
imp 99 2083
imp 1355 6042
spec 4549 1 4550
spec 6043 5 6044
imp 973 80
imp 6046 2083
imp 112 6047
spec 189 5 798
spec 6048 1 6049
mp 99 6050 798
mp 182 6051 798
mp 186 6045 6052
mp 178 6053 798
mp 6040 6041 6054
intro 6055
dne 6056
intro 6057
intro 6058
gen 6059
gen 6060
mp 194 6036 6061
intro 6062
spec 172 1 798
mp 166 6064 798
spec 699 1 798
+ 202 5
= 6067 1
= 1 103
= 1 124
refl 126
law 6071
subst 6070 126 17 798 6072
refl 17
law 6074
subst 6069 17 126 6073 6075
= 6067 119
subst 945 5 167 798 1064
+ 51 5478
+ 103 167
+ 118 6
= 1 6081
= 6081 1
+ 103 394
+ 118 3354
= 6085 1
+ 51 104
+ 51 3579
= 6088 394
spec 3295 1 3296
refl 6087
law 6091
subst 6089 104 5478 6090 6092
+ 118 394
+ 51 119
= 6094 6095
+ 204 8
+ 5 3449
= 6097 6098
all 6099
spec 34 103 798
spec 6100 51 6101
spec 6096 1 6102
subst 6086 6087 6079 6093 6103
= 6081 119
= 6 1
+ 1 51
spec 15 1 798
spec 14 51 6108
= 1 3380
= 3380 1
+ 1 0
s 6112
= 3388 167
add0 1
law 6115
refl 6113
law 6117
subst 6114 6112 1 6116 6118
addS 1 0
law 6120
subst 6111 6113 167 6119 6121
refl 6107
law 6123
subst 6110 6107 167 6122 6124
subst 6106 6107 394 6109 6125
refl 6080
law 6127
subst 6105 167 394 6126 6128
subst 6083 6084 6079 6104 6129
subst 6082 6080 6079 6130 6128
+ 51 103
+ 6132 1
+ 51 118
+ 6134 5
= 6135 1
+ 6134 1
= 6137 6095
+ 3354 1
= 6139 3125
all 6140
spec 23 51 798
spec 6141 103 6142
spec 6138 1 6143
subst 6136 6087 6079 6093 6144
= 6067 13
= 202 1
+ 103 51
spec 3295 51 3296
+ 118 51
= 1 6150
= 6150 1
+ 103 0
s 6153
+ 118 0
s 6155
= 6156 167
add0 103
law 6158
refl 6154
law 6160
subst 6157 6153 103 6159 6161
addS 103 0
law 6163
subst 6152 6154 225 6162 6164
refl 6148
law 6166
subst 6151 6148 225 6165 6167
subst 6147 6148 6132 6149 6168
refl 365
law 6170
subst 6146 225 6132 6169 6171
subst 6068 6133 6079 6145 6172
subst 6068 6079 6080 6131 6173
subst 6077 167 5 6078 6174
subst 6068 126 17 6076 6175
mp 1352 6066 6176
intro 6177
mp 701 798 6178
intro 6179
gen 6180
mp 170 6065 6181
intro 6182
dne 6183
mp 1355 798 6184
intro 6185
= 103 104
subst 1070 1 0 798 1090
= 1 6153
add0 17
law 6190
refl 3389
law 6192
subst 6189 3389 17 6191 6193
subst 6187 0 1 6188 6194
subst 5213 25 5 798 6195
mp 37 798 6196
intro 6197
dne 6198
mp 1355 798 6199
intro 6200
mp 166 6186 6201
intro 6202
dne 6203
mp 1355 798 6204
intro 6205
gen 6206
mp 98 798 6207
intro 6208
dne 6209
intro 6210
intro 6211
gen 6212
gen 6213
mp 190 6063 6214
intro 6215
imp 186 80
= 8 150
imp 6218 80
all 6219
imp 6220 80
imp 6217 6221
all 6222
imp 180 6223
all 6224
imp 88 80
= 8 0
imp 6227 80
all 6228
imp 6229 80
imp 6226 6230
all 6231
ind 180
mp 88 798 5182
intro 6234
dne 6235
intro 6236
gen 6237
mp 6232 6233 6238
= 25 225
imp 6240 80
all 6241
imp 6242 80
= 8 202
imp 6244 80
all 6245
imp 6246 80
spec 157 1 798
spec 156 17 6248
= 119 5
imp 6250 80
all 6251
imp 6252 80
imp 6253 80
= 8 118
imp 6255 80
all 6256
imp 6257 80
imp 6254 6258
spec 6259 1 798
= 203 6
imp 6261 80
all 6262
imp 6263 80
imp 6253 6264
spec 157 17 798
spec 6265 1 6266
mp 112 6267 798
subst 4546 167 5 6078 6268
mp 1355 798 6269
intro 6270
mp 6018 6260 6271
mp 5499 6249 6272
subst 6247 167 5 6078 6273
mp 6243 798 6274
intro 6275
gen 6276
mp 170 6065 6277
intro 6278
dne 6279
mp 6221 798 6280
intro 6281
= 8 225
imp 6283 80
all 6284
imp 6285 80
spec 88 6 798
subst 6286 0 1 6188 6287
mp 6221 798 6288
intro 6289
mp 166 6282 6290
intro 6291
dne 6292
intro 6293
gen 6294
intro 6295
gen 6296
mp 6225 6239 6297
mp 181 6216 6298
intro 6299
= 167 0
imp 6301 80
= 6 167
imp 6303 80
all 6304
imp 6305 80
imp 6302 6306
imp 172 6307
all 6308
= 0 0
imp 6310 80
= 0 167
imp 6312 80
all 6313
imp 6314 80
imp 6311 6315
ind 172
refl 0
law 6318
mp 6310 798 6319
intro 6320
dne 6321
intro 6322
mp 6316 6317 6323
= 167 167
spec 6304 1 798
refl 167
law 6327
mp 6325 6326 6328
intro 6329
intro 6330
intro 6331
gen 6332
mp 6309 6324 6333
mp 173 6300 6334
intro 6335
nz 1
law 6337
+ 5 167
= 6339 3387
+ 1 6
= 6341 6112
= 6 0
imp 6342 6343
+ 1 150
= 6345 13
= 150 5
imp 6346 6347
all 6348
spec 46 167 798
spec 6349 0 6350
spec 6344 5 6351
+ 17 6
= 6353 1
+ 150 5
= 6355 1
= 1 3389
refl 3387
law 6358
subst 6357 3387 5 3393 6359
subst 6356 5 3387 6360 798
+ 51 13
= 1 6355
+ 3356 5
= 6364 1
+ 51 18
= 6366 394
spec 3381 1 3382
refl 3125
law 6369
subst 6367 8 13 6368 6370
+ 3356 1
+ 51 25
= 6372 6373
spec 6141 5 6142
spec 6374 1 6375
subst 6365 3125 6362 6371 6376
= 6355 13
refl 7
law 6379
subst 6378 6 3354 3403 6380
subst 6356 6139 6362 6377 6381
subst 6363 7 6362 6382 6380
+ 17 3354
= 6384 1
+ 17 394
= 6386 6373
+ 103 8
+ 5 104
= 6388 6389
all 6390
spec 34 5 798
spec 6391 51 6392
spec 6387 1 6393
subst 6385 3125 6362 6371 6394
= 6353 25
refl 6339
law 6397
subst 6396 167 394 6126 6398
subst 6354 3124 6362 6395 6399
subst 6354 6362 7 6383 6400
subst 6354 7 3387 6361 6401
mp 6340 6352 6402
mp 6301 6338 6403
mp 80 798 6404
intro 6405
gen 6406
mp 161 798 6407
intro 6408
dne 6409
intro 6410
gen 6411
mp 164 6336 6412
intro 6413
= 365 150
imp 6415 80
all 6416
imp 6417 80
spec 6416 1 798
= 3559 167
= 1 126
refl 25
law 6422
subst 6421 25 5 798 6423
subst 945 5 25 6424 1064
= 3559 1
+ 51 42
s 25
= 1 3560
= 3560 1
+ 42 51
+ 5 103
+ 6432 51
= 6433 1
+ 1 3356
spec 3126 17 3128
+ 1 3384
+ 5 6148
= 6438 8
= 104 5478
spec 15 17 798
spec 6440 51 6441
refl 6437
law 6443
subst 6439 3384 3356 6442 6444
+ 6432 1
= 6446 6389
spec 22 17 3146
spec 6447 51 6448
subst 6434 6437 6435 6445 6449
subst 6434 6435 6427 6436 6450
s 42
= 1 6433
+ 42 0
s 6454
+ 6432 0
s 6456
= 6457 167
add0 42
law 6459
refl 6455
law 6461
subst 6458 6454 42 6460 6462
addS 42 0
law 6464
subst 6434 6455 6452 6463 6465
refl 6431
law 6467
subst 6453 6431 6452 6466 6468
= 3560 167
spec 6440 1 6441
refl 6428
law 6472
subst 6470 25 42 6471 6473
subst 6430 6452 6431 6469 6474
subst 6430 6431 6427 6451 6475
subst 6429 6428 6427 6476 6473
+ 6132 5
= 6478 1
+ 51 126
= 6480 394
refl 6373
law 6482
subst 6481 25 42 6471 6483
= 6133 6087
spec 6141 17 6142
spec 6485 1 6486
subst 6479 6373 6427 6484 6487
= 3559 13
= 225 1
= 1 6148
= 6148 1
= 6154 167
refl 3390
law 6494
subst 6493 3389 17 6191 6495
addS 17 0
law 6497
subst 6492 3390 150 6496 6498
refl 3384
law 6500
subst 6491 3384 150 6499 6501
subst 6490 3384 3356 6442 6502
refl 151
law 6504
subst 6489 150 3356 6503 6505
subst 6426 6372 6427 6488 6506
subst 6426 6427 6428 6477 6507
subst 6420 25 5 6425 6508
mp 152 6419 6509
intro 6510
mp 6418 798 6511
intro 6512
gen 6513
mp 98 798 6514
intro 6515
dne 6516
intro 6517
gen 6518
gen 6519
mp 158 6414 6520
intro 6521
= 3246 137
imp 6523 80
all 6524
imp 6525 80
+ 3058 1
= 6527 3037
imp 6528 80
all 6529
imp 6530 80
+ 3112 3171
+ 3037 6532
= 6533 137
spec 6529 6532 798
+ 3118 61
+ 3058 6536
= 6537 527
+ 341 17
= 1 6539
refl 3251
law 6541
subst 6540 3251 118 798 6542
subst 1472 118 3251 6543 1474
* 6539 5
+ 3118 6545
+ 3058 6546
* 6539 1
= 6547 6548
= 1 3579
refl 104
law 6551
subst 6550 104 17 798 6552
subst 6069 17 104 6553 6075
= 6547 1
* 103 204
+ 3112 6556
+ 4276 6557
+ 61 6558
* 3251 104
* 6539 3579
= 1 6561
= 6561 1
+ 5 204
* 6564 5478
+ 17 341
+ 5 118
* 6566 6567
= 6568 1
+ 61 3112
+ 4276 6556
+ 6570 6571
* 5 17
+ 6573 3118
* 118 341
+ 342 6575
+ 6574 6576
= 6577 1
+ 3112 6571
+ 61 6579
+ 3118 6576
+ 6573 6581
+ 6573 1
= 6582 6583
+ 342 1
+ 3118 6585
+ 342 3135
= 6586 6587
+ 6556 8
+ 6556 1
+ 5 6590
= 6589 6591
all 6592
spec 34 3112 798
spec 6593 4276 6594
spec 6588 6556 6595
refl 6580
law 6597
subst 6584 6579 6558 6596 6598
+ 6574 1
+ 6573 3135
= 6600 6601
+ 3057 5
+ 6603 1
+ 3057 8
= 6604 6605
all 6606
spec 23 61 798
spec 6607 3112 6608
spec 6602 6571 6609
subst 6578 6580 6559 6599 6610
* 5 5478
* 204 5478
+ 6612 6613
* 17 6567
* 341 6567
+ 6615 6616
= 6617 1
+ 6570 6613
+ 6574 6616
= 6620 6600
= 6616 1
* 204 1
+ 6623 3037
* 341 5
+ 6625 3058
= 6626 1
+ 4276 3037
+ 342 3058
= 6629 6585
* 341 1
= 6631 4348
spec 63 204 798
spec 6632 103 6633
refl 6628
law 6635
subst 6630 3037 6556 6634 6636
+ 1 3058
= 6626 6638
spec 6632 1 6633
refl 6624
law 6641
subst 6639 6623 4276 6640 6642
subst 6627 6628 6571 6637 6643
* 341 8
+ 6625 6631
= 6645 6646
* 428 8
* 428 5
* 428 1
+ 6649 6650
= 6648 6651
all 6652
spec 71 204 798
spec 6653 1 6654
spec 6647 103 6655
subst 6622 6624 6571 6644 6656
refl 6619
law 6658
subst 6621 6613 6571 6657 6659
+ 1 6616
= 6617 6661
= 6615 1
+ 56 3112
+ 66 3118
= 6665 3136
* 1 17
= 67 6667
spec 63 5 798
spec 6668 1 6669
refl 6664
law 6671
subst 6666 56 61 6670 6672
* 103 8
* 103 1
+ 139 6675
= 6674 6676
all 6677
spec 71 5 798
spec 6678 1 6679
spec 69 103 6680
subst 6663 6664 6570 6673 6681
refl 6614
law 6683
subst 6662 6612 6570 6682 6684
subst 6618 6619 6572 6660 6685
* 6566 1
+ 67 6631
= 6687 6688
* 126 1
+ 6675 56
= 6690 6691
all 6692
spec 77 5 798
spec 6693 204 6694
spec 6689 5478 6695
subst 6569 6614 6572 6686 6696
subst 6569 6572 6559 6611 6697
* 6564 104
* 6566 3579
= 6700 6687
refl 6699
law 6702
subst 6701 104 5478 6090 6703
* 1 3579
= 6561 6705
+ 341 1
+ 1 341
= 6707 6708
spec 15 204 798
spec 6709 5 6710
refl 6560
law 6712
subst 6706 3251 6564 6711 6713
subst 6563 6699 6565 6704 6714
subst 6563 6565 6559 6698 6715
subst 6562 6560 6559 6716 6713
+ 4276 3112
+ 61 6718
+ 6556 6719
+ 342 3118
+ 6573 6721
+ 6575 6722
= 6723 1
+ 6556 6718
+ 61 6725
+ 6575 6721
+ 6573 6727
= 6728 6583
= 6727 1
+ 6556 3112
+ 4276 6731
+ 6575 3118
+ 342 6733
= 6734 6585
+ 6575 1
+ 1 6575
= 6736 6737
spec 15 6556 798
spec 6738 3112 6739
refl 6732
law 6741
subst 6735 6731 6557 6740 6742
+ 6575 6585
+ 342 6736
= 6744 6745
* 204 428
+ 6747 8
+ 6747 1
+ 5 6749
= 6748 6750
all 6751
spec 34 6556 798
spec 6752 4276 6753
spec 6746 3112 6754
subst 6730 6732 6558 6743 6755
refl 6726
law 6757
subst 6729 6725 6558 6756 6758
+ 6575 6583
+ 6573 6736
= 6760 6761
spec 6752 61 6753
spec 6762 6718 6763
subst 6724 6726 6559 6759 6764
* 3251 1
+ 3112 6766
+ 6556 6767
+ 6575 6546
= 6769 6736
= 6546 1
+ 61 4276
+ 3112 6772
+ 6573 342
+ 3118 6774
= 6775 1
+ 3112 4276
+ 61 6777
+ 3118 342
+ 6573 6779
= 6780 6583
spec 3137 4276 3138
refl 6778
law 6783
subst 6781 6777 6718 6782 6784
+ 3118 6583
= 6786 6601
spec 6593 61 6594
spec 6787 4276 6788
subst 6776 6778 6719 6785 6789
= 6546 3135
= 6545 1
* 6564 1
* 6566 5
= 6794 1
+ 56 6623
+ 66 6625
= 6797 1
+ 61 6623
+ 6573 6625
= 6800 6583
refl 6799
law 6802
subst 6801 6623 4276 6640 6803
+ 1 6625
= 6797 6805
refl 6796
law 6807
subst 6806 56 61 6670 6808
subst 6798 6799 6772 6804 6809
spec 6689 1 6695
subst 6795 6796 6772 6810 6811
= 6545 61
refl 6766
law 6814
subst 6813 3251 6564 6711 6815
subst 6792 6793 6772 6812 6816
refl 6767
law 6818
subst 6791 6766 6772 6817 6819
subst 6771 6773 6719 6790 6820
refl 6768
law 6822
subst 6770 6767 6719 6821 6823
+ 1 6546
= 6547 6825
+ 3037 6767
refl 6827
law 6828
subst 6826 3037 6556 6634 6829
subst 6555 6768 6720 6824 6830
subst 6555 6720 6559 6765 6831
subst 6555 6559 6560 6717 6832
subst 6549 104 17 6554 6833
subst 6538 3251 118 6544 6834
mp 6534 6535 6835
intro 6836
mp 6531 798 6837
intro 6838
gen 6839
mp 107 798 6840
intro 6841
dne 6842
mp 6526 798 6843
intro 6844
gen 6845
mp 122 798 6846
intro 6847
dne 6848
intro 6849
intro 6850
gen 6851
gen 6852
gen 6853
gen 6854
mp 149 6522 6855
intro 6856
+ 3526 1
= 6858 124
imp 6859 80
all 6860
imp 6861 80
+ 3545 1
= 6863 3526
imp 6864 80
all 6865
imp 6866 80
+ 3526 8
= 6868 124
spec 6865 8 798
+ 3545 18
= 6871 5478
+ 6539 1
= 6871 6873
= 6871 1
+ 103 204
+ 5 6876
+ 1 6877
+ 3251 104
+ 6539 3579
= 1 6880
= 6880 1
+ 6564 5478
+ 6566 6567
= 6884 1
+ 1 6876
+ 5 6886
spec 6391 1 6392
spec 32 6876 6888
+ 204 5478
+ 5 6890
+ 341 6567
+ 17 6892
= 6893 25
= 6892 1
+ 1 3526
+ 5 3545
= 6897 8
spec 6709 103 6710
refl 6896
law 6900
subst 6898 3526 6876 6899 6901
+ 341 8
+ 5 6707
= 6903 6904
+ 428 8
+ 5 4523
= 6906 6907
all 6908
spec 34 204 798
spec 6909 1 6910
spec 6905 103 6911
subst 6895 6896 6886 6902 6912
refl 6891
law 6914
subst 6894 6890 6886 6913 6915
+ 6566 1
+ 17 6707
= 6917 6918
+ 126 1
= 6920 6388
all 6921
spec 23 5 798
spec 6922 204 6923
spec 6919 5478 6924
subst 6885 6891 6887 6916 6925
subst 6885 6887 6878 6889 6926
+ 6564 104
+ 6566 3579
= 6929 6917
refl 6928
law 6931
subst 6930 104 5478 6090 6932
+ 1 3579
= 6880 6934
refl 6879
law 6936
subst 6935 3251 6564 6711 6937
subst 6882 6928 6883 6933 6938
subst 6882 6883 6878 6927 6939
subst 6881 6879 6878 6940 6937
+ 6876 13
+ 118 341
+ 5 17
+ 6943 6944
= 6945 1
+ 1 6564
+ 103 6947
+ 5 6566
+ 118 6949
= 6950 1
+ 103 6564
+ 1 6952
+ 118 6566
+ 5 6954
= 6955 8
+ 118 25
+ 17 119
= 6957 6958
spec 6100 5 6101
spec 6959 204 6960
refl 6953
law 6962
subst 6956 6952 6877 6961 6963
+ 118 8
+ 5 119
= 6965 6966
spec 6100 1 6101
spec 6967 6564 6968
subst 6951 6953 6878 6964 6969
+ 204 13
+ 103 6971
+ 341 6944
+ 118 6973
= 6974 119
= 6973 1
+ 1 3251
+ 5 6539
= 6978 8
refl 6977
law 6980
subst 6979 3251 6564 6711 6981
spec 6905 5 6911
subst 6976 6977 6947 6982 6983
refl 6972
law 6985
subst 6975 6971 6947 6984 6986
+ 6943 1
+ 118 6707
= 6988 6989
+ 3251 1
= 6991 6097
all 6992
spec 23 103 798
spec 6993 204 6994
spec 6990 13 6995
subst 6946 6972 6948 6987 6996
subst 6946 6948 6878 6970 6997
+ 6876 8
+ 6943 18
= 7000 6988
refl 6999
law 7002
subst 7001 8 13 6368 7003
+ 1 18
= 6871 7005
refl 6868
law 7007
subst 7006 3526 6876 6899 7008
subst 6875 6999 6942 7004 7009
subst 6875 6942 6878 6998 7010
subst 6875 6878 6879 6941 7011
subst 6874 104 17 6554 7012
subst 6872 3251 118 6544 7013
mp 6869 6870 7014
intro 7015
mp 6867 798 7016
intro 7017
gen 7018
mp 107 798 7019
intro 7020
dne 7021
mp 6862 798 7022
intro 7023
gen 7024
mp 122 798 7025
intro 7026
dne 7027
intro 7028
intro 7029
gen 7030
gen 7031
gen 7032
gen 7033
mp 136 6857 7034
intro 7035
= 119 17
imp 7037 80
all 7038
imp 7039 80
= 3449 103
imp 7041 80
all 7042
imp 7043 80
= 6965 17
spec 7042 8 798
+ 204 18
= 7047 1
= 7047 13
+ 204 17
= 1 7050
refl 3579
law 7052
subst 7051 3579 103 798 7053
subst 1485 103 3579 7054 1487
+ 1 6567
+ 3579 1
+ 7050 5
= 1 7058
= 7058 1
+ 6567 1
+ 17 204
+ 7062 5
= 7063 1
+ 5 3288
spec 32 118 6888
+ 17 3251
= 7067 25
= 3449 5482
spec 15 118 798
spec 7069 1 7070
refl 6966
law 7072
subst 7068 119 3288 7071 7073
+ 7062 1
+ 17 3449
= 7075 7076
spec 6922 118 6923
spec 7077 1 7078
subst 7064 6966 7065 7074 7079
subst 7064 7065 7056 7066 7080
= 7058 13
spec 7069 5 7070
refl 7057
law 7084
subst 7082 3579 6567 7083 7085
subst 7060 7061 7056 7081 7086
subst 7059 7057 7056 7087 7085
+ 118 13
+ 204 6944
= 7090 1
+ 5 7050
= 7092 8
refl 6934
law 7094
subst 7093 3579 6567 7083 7095
all 6905
spec 34 118 798
spec 7097 1 7098
spec 6099 5 7099
subst 7091 6934 7056 7096 7100
= 7047 3449
refl 6965
law 7103
subst 7102 8 13 6368 7104
subst 7048 7089 7056 7101 7105
subst 7048 7056 7057 7088 7106
subst 7049 3579 103 7055 7107
subst 7048 104 17 6554 7108
mp 7045 7046 7109
intro 7110
mp 7044 798 7111
intro 7112
gen 7113
mp 107 798 7114
intro 7115
dne 7116
mp 7040 798 7117
intro 7118
gen 7119
mp 107 798 7120
intro 7121
dne 7122
intro 7123
intro 7124
gen 7125
gen 7126
gen 7127
mp 117 7036 7128
intro 7129
= 3387 1
spec 97 0 798
= 3389 1
subst 7133 5 1 798 3393
mp 7131 7132 7134
intro 7135
intro 7136
gen 7137
gen 7138
mp 102 7130 7139
intro 7140
= 6107 167
spec 91 51 798
= 1 6
subst 7144 167 394 6126 6328
subst 6111 394 167 7145 6109
mp 7142 7143 7146
intro 7147
gen 7148
mp 94 7141 7149
intro 7150
spec 86 1 798
spec 3 1 798
mp 3 7152 7153
intro 7154
gen 7155
mp 89 7151 7156
intro 7157
= 6112 1
spec 81 0 798
mp 7159 7160 6116
intro 7161
gen 7162
mp 84 7158 7163
intro 7164
* 3262 5
= 7166 1
* 1 18
* 5 3262
= 7169 1
+ 6667 61
+ 3112 6573
= 7172 1
+ 67 61
+ 139 6573
= 7175 3074
spec 63 1 798
spec 62 5 7177
refl 7174
law 7179
subst 7176 61 56 7178 7180
+ 1 6573
= 7172 7182
spec 62 17 7177
refl 7171
law 7185
subst 7183 6667 67 7184 7186
subst 7173 7174 74 7181 7187
* 5 104
+ 3112 56
= 7189 7190
spec 71 1 798
spec 70 17 7192
spec 7191 5 7193
subst 7170 7171 74 7188 7194
* 3262 1
* 1 3262
= 7196 7197
spec 63 18 798
spec 7198 1 7199
subst 7167 7168 74 7195 7200
gen 7201
gen 7202
gen 7203
mp 78 7165 7204
intro 7205
* 17 6339
* 17 167
+ 66 7208
= 7207 7209
imp 69 7210
all 7211
* 5 6112
* 5 0
+ 56 7214
= 7213 7215
ind 69
* 17 3387
= 7218 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 7222 7223
* 17 0
= 1 7225
mul0 5
law 7227
refl 7214
law 7229
subst 7226 7214 0 7228 7230
refl 7221
law 7232
subst 7224 0 7214 7231 7233
= 1 7222
add0 56
law 7236
subst 7235 7221 56 7237 7233
subst 7220 7221 7215 7234 7238
= 7218 67
refl 7213
law 7241
subst 7240 6112 1 6116 7242
subst 7219 56 7215 7239 7243
mp 7216 7217 7244
* 103 6353
= 7246 1
* 17 9
s 18
* 103 7249
= 7250 1
+ 65 17
* 103 18
+ 7253 103
= 7254 1
+ 68 17
* 103 17
+ 7257 139
+ 7258 103
= 7259 1
+ 67 17
+ 66 7261
+ 7257 3073
+ 7257 1
= 7263 7264
* 103 6
= 1 7266
mulS 17 1
law 7268
refl 7208
law 7270
subst 7267 7208 7261 7269 7271
refl 7262
law 7273
subst 7265 7261 7208 7272 7274
+ 7258 1
+ 7257 3074
= 7276 7277
* 118 103
+ 7279 5
+ 7280 1
+ 7279 8
= 7281 7282
all 7283
spec 23 66 798
spec 7284 67 7285
spec 7278 17 7286
subst 7260 7262 7209 7275 7287
= 7254 5478
refl 7252
law 7290
subst 7289 65 68 798 7291
subst 7255 7256 7209 7288 7292
mulS 17 8
law 7294
subst 7251 7252 7209 7293 7295
= 7246 6675
addS 5 1
law 7298
refl 7207
law 7300
subst 7297 6339 9 7299 7301
subst 7247 7248 7209 7296 7302
intro 7303
gen 7304
mp 7212 7245 7305
gen 7306
gen 7307
mp 72 7206 7308
intro 7309
* 5 167
= 7311 4823
imp 62 7312
all 7313
* 1 0
= 7315 48
ind 62
= 7214 1
* 0 5
= 1 7319
spec 49 1 798
refl 48
law 7322
subst 7320 48 0 7321 7323
mul0 1
law 7325
subst 7318 0 48 7324 7326
mp 7316 7317 7327
* 17 6
= 7329 1
+ 56 5
+ 66 17
= 7332 1
+ 61 5
* 6 17
= 1 7335
spec 59 1 798
spec 58 5 7337
refl 4823
law 7339
subst 7336 4823 7334 7338 7340
= 7332 42
refl 7331
law 7343
subst 7342 56 61 798 7344
subst 7333 7334 4823 7341 7345
mulS 5 1
law 7347
subst 7330 7331 4823 7346 7348
intro 7349
gen 7350
mp 7314 7328 7351
gen 7352
mp 64 7310 7353
intro 7354
* 6 167
+ 7311 167
= 7356 7357
imp 58 7358
all 7359
+ 7315 0
= 4983 7361
ind 58
= 4987 1
= 0 1
+ 7214 0
= 1 7366
add0 7315
law 7368
refl 7361
law 7370
subst 7367 7361 7315 7369 7371
= 1 7214
refl 7315
law 7374
subst 7373 7315 0 7326 7375
subst 7365 7315 7361 7372 7376
subst 7364 0 7361 7377 4991
mp 7362 7363 7378
* 150 6
= 7380 1
* 150 5
+ 7382 150
= 7383 1
+ 57 6
+ 66 5
+ 7386 150
= 7387 1
+ 57 5
s 7389
+ 7386 17
s 7391
= 7392 1
+ 7331 1
s 7394
+ 7332 5
s 7396
= 7397 1
+ 7331 167
+ 7332 6
= 7400 6341
= 1 7329
refl 7311
law 7403
subst 7402 7311 7331 7348 7404
refl 7399
law 7406
subst 7401 7331 7311 7405 7407
= 1 7400
addS 7331 1
law 7410
subst 7409 7399 7395 7411 7407
subst 7398 7399 7357 7408 7412
= 7392 167
+ 7386 1
+ 7223 5
= 7415 7416
+ 7257 5
+ 7418 1
+ 7264 5
= 7419 7420
all 7421
spec 29 56 798
spec 7422 1 7423
spec 7417 5 7424
refl 7390
law 7426
subst 7414 7389 7394 7425 7427
subst 7393 7395 7357 7413 7428
addS 57 5
law 7430
subst 7388 7390 7357 7429 7431
= 7383 6345
subst 7433 55 57 798 5133
subst 7384 7385 7357 7432 7434
mulS 6 1
law 7436
subst 7381 5131 7357 7435 7437
intro 7438
gen 7439
mp 7360 7379 7440
gen 7441
mp 60 7355 7442
intro 7443
* 51 167
= 7445 167
imp 53 7446
all 7447
* 51 0
= 7449 0
ind 53
mul0 51
law 7452
mp 7450 7451 7453
* 51 6
= 7455 1
+ 52 51
+ 322 51
= 7458 1
+ 52 0
s 7460
+ 322 0
s 7462
= 7463 1
s 52
= 323 167
refl 7465
law 7467
subst 7466 52 1 798 7468
= 7463 167
add0 52
law 7471
refl 7461
law 7473
subst 7470 7460 52 7472 7474
subst 7464 7465 167 7469 7475
addS 52 0
law 7477
subst 7459 7461 167 7476 7478
mulS 51 1
law 7480
subst 7456 7457 167 7479 7481
intro 7482
gen 7483
mp 7448 7454 7484
mp 54 7444 7485
intro 7486
* 0 167
= 7488 0
imp 49 7489
all 7490
* 0 0
= 7492 0
ind 49
mul0 0
law 7495
mp 7493 7494 7496
* 0 6
= 7498 1
+ 48 0
+ 7319 0
= 7501 1
add0 48
law 7503
subst 7502 48 0 798 7504
mulS 0 1
law 7506
subst 7499 7500 0 7505 7507
intro 7508
gen 7509
mp 7491 7497 7510
mp 50 7487 7511
intro 7512
= 104 25
imp 7514 5476
= 119 8
= 118 5
imp 7516 7517
all 7518
spec 40 17 798
spec 7519 5 7520
spec 7515 1 7521
= 126 1
= 6432 1
spec 14 5 6108
subst 7524 13 8 7525 798
subst 7523 42 8 7526 6471
mp 36 7522 7527
intro 7528
gen 7529
gen 7530
gen 7531
mp 47 7513 7532
intro 7533
+ 17 167
= 7535 6339
imp 7536 37
imp 38 7537
all 7538
= 3387 6112
imp 7540 95
ind 38
subst 7133 6112 1 6116 798
subst 973 3387 1 7543 6360
intro 7544
mp 7541 7542 7545
= 6428 9
inj 25 8
law 7548
+ 103 6
= 7550 1
subst 7551 6339 9 7299 798
= 1 7550
addS 17 1
law 7554
refl 7535
law 7556
subst 7553 7535 6428 7555 7557
subst 6430 7535 9 7552 7558
mp 7547 7549 7559
mp 36 798 7560
intro 7561
intro 7562
gen 7563
mp 7539 7546 7564
gen 7565
gen 7566
mp 41 7534 7567
intro 7568
+ 103 18
= 7570 1
+ 3262 5
= 7572 1
+ 6944 1
+ 17 103
+ 7575 1
+ 17 104
= 7576 7577
spec 6922 17 6923
spec 7578 1 7579
= 7572 13
spec 6440 5 6441
refl 19
law 7583
subst 7581 18 6944 7582 7584
subst 7573 7574 31 7580 7585
= 1 7572
+ 3262 1
+ 103 25
= 7588 7589
= 7057 6965
all 7591
spec 23 17 798
spec 7592 5 7593
spec 7590 1 7594
subst 7587 19 20 7595 7584
subst 7571 19 31 7586 7596
gen 7597
gen 7598
gen 7599
mp 35 7569 7600
intro 7601
+ 17 13
+ 126 17
= 1 7604
spec 7592 1 7593
spec 6921 5 7606
refl 26
law 7608
subst 7605 26 7603 7607 7609
= 7570 104
refl 20
law 7612
subst 7611 8 13 6368 7613
subst 7571 7603 26 7610 7614
subst 7573 20 26 7615 7595
gen 7616
gen 7617
gen 7618
mp 30 7602 7619
intro 7620
+ 18 167
+ 17 6339
= 7622 7623
imp 21 7624
all 7625
+ 8 0
+ 5 6112
= 7627 7628
ind 21
+ 18 0
= 7631 1
= 18 25
= 1 3387
refl 6112
law 7635
subst 7634 6112 1 6116 7636
refl 8
law 7638
subst 7633 1 6112 7637 7639
add0 8
law 7641
subst 7632 8 7628 7640 7642
mp 7629 7630 7643
+ 3262 6
= 7645 1
s 19
s 7572
= 7648 1
s 20
s 7570
= 7651 1
+ 17 9
+ 103 7249
= 7654 104
= 1 6353
subst 7656 6339 9 7299 6398
refl 7653
law 7658
subst 7655 9 6339 7657 7659
= 1 7654
addS 17 8
law 7662
subst 7661 7653 7650 7663 7659
subst 7652 7653 7623 7660 7664
= 7648 167
refl 7647
law 7667
subst 7666 19 20 798 7668
subst 7649 7650 7623 7665 7669
addS 18 1
law 7671
subst 7646 7647 7623 7670 7672
intro 7673
gen 7674
mp 7626 7644 7675
gen 7676
gen 7677
mp 24 7621 7678
intro 7679
+ 167 5
= 6339 7681
imp 14 7682
all 7683
= 6112 2
ind 14
+ 0 5
= 1 7687
refl 2
law 7689
subst 7688 2 1 7153 7690
subst 7131 1 2 7691 6116
mp 7685 7686 7692
= 7249 1
s 13
+ 6 17
= 1 7696
spec 11 1 798
spec 10 5 7698
refl 7681
law 7700
subst 7697 7681 7695 7699 7701
= 7249 167
refl 9
law 7704
subst 7703 8 13 798 7705
subst 7694 7695 7681 7702 7706
subst 6354 9 7681 7707 7299
intro 7708
gen 7709
mp 7684 7693 7710
gen 7711
mp 16 7680 7712
intro 7713
+ 6 167
s 6339
= 7715 7716
imp 10 7717
all 7718
+ 167 0
= 7720 6113
ind 10
+ 6 0
= 7723 1
subst 6303 1 6112 7637 6328
add0 167
law 7726
subst 7724 167 6113 7725 7727
mp 7721 7722 7728
+ 150 6
= 7730 1
s 7
s 6355
= 7733 1
s 9
s 7249
= 7736 167
refl 7735
law 7738
subst 7737 9 6339 7657 7739
= 7733 167
refl 7732
law 7742
subst 7741 7 9 798 7743
subst 7734 7735 7716 7740 7744
addS 6 1
law 7746
subst 7731 7732 7716 7745 7747
intro 7748
gen 7749
mp 7719 7729 7750
gen 7751
mp 12 7714 7752
intro 7753
+ 0 167
= 7755 167
imp 3 7756
all 7757
+ 0 0
= 7759 0
ind 3
add0 0
law 7762
mp 7760 7761 7763
+ 0 6
= 7765 1
s 2
s 7687
= 7768 167
refl 7767
law 7770
subst 7769 2 1 798 7771
addS 0 1
law 7773
subst 7766 7767 167 7772 7774
intro 7775
gen 7776
mp 7758 7764 7777
mp 4 7754 7778"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n7)))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7))))))))))))) :=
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
