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
all 42
z
s 44
+ 45 2
* 45 0
s 47
= 46 48
imp 49 6
all 50
imp 51 6
* 2 48
+ 53 44
= 10 54
imp 55 6
all 56
imp 57 6
imp 58 6
imp 52 59
imp 60 6
v n7
s 62
s 63
* 64 0
s 65
= 20 66
imp 67 6
all 68
imp 69 6
* 2 66
+ 71 18
= 10 72
imp 73 6
all 74
imp 75 6
imp 76 6
imp 70 77
imp 78 6
s 10
+ 80 2
v n11
s 82
= 81 83
imp 84 6
all 85
imp 86 6
v n9
* 80 88
s 89
= 3 90
imp 91 6
all 92
imp 93 6
v n10
* 2 90
+ 96 0
= 95 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 94 102
imp 103 6
s 12
+ 105 2
* 80 62
s 107
= 106 108
imp 109 6
all 110
imp 111 6
v n8
* 2 108
+ 114 12
= 113 115
imp 116 6
all 117
imp 118 6
imp 119 6
imp 112 120
imp 121 6
s 80
* 123 62
s 124
= 20 125
imp 126 6
all 127
imp 128 6
* 2 125
+ 130 18
= 113 131
imp 132 6
all 133
imp 134 6
imp 135 6
imp 129 136
imp 137 6
v n12
= 3 139
imp 140 6
all 141
imp 142 6
* 82 18
+ 144 12
= 2 145
imp 146 6
imp 143 147
imp 148 6
imp 138 149
imp 122 150
imp 104 151
imp 87 152
all 153
all 154
all 155
all 156
imp 157 6
imp 79 158
imp 159 6
imp 160 6
imp 61 161
imp 162 6
* 63 0
s 164
= 106 165
imp 166 6
all 167
imp 168 6
* 2 165
+ 170 12
= 10 171
imp 172 6
all 173
imp 174 6
imp 175 6
imp 169 176
imp 177 6
= 81 82
imp 179 6
all 180
imp 181 6
imp 182 152
all 183
all 184
all 185
all 186
imp 187 6
imp 178 188
imp 189 6
imp 190 6
imp 61 191
imp 192 6
imp 178 193
imp 163 194
all 195
all 196
all 197
all 198
all 199
all 200
all 201
all 202
* 45 4
s 204
= 46 205
imp 206 6
all 207
imp 208 6
v n6
* 2 205
+ 211 44
= 210 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 209 217
imp 218 6
* 83 4
s 220
= 106 221
imp 222 6
all 223
imp 224 6
* 2 221
+ 226 12
= 210 227
imp 228 6
all 229
imp 230 6
imp 231 6
imp 225 232
imp 233 6
v n15
= 81 235
imp 236 6
all 237
imp 238 6
v n13
* 80 240
s 241
= 3 242
imp 243 6
all 244
imp 245 6
v n14
* 2 242
+ 248 0
= 247 249
imp 250 6
all 251
imp 252 6
imp 253 6
imp 246 254
imp 255 6
= 106 90
imp 257 6
all 258
imp 259 6
+ 96 12
= 95 261
imp 262 6
all 263
imp 264 6
imp 265 6
imp 260 266
imp 267 6
* 123 88
s 269
= 20 270
imp 271 6
all 272
imp 273 6
* 2 270
+ 275 18
= 95 276
imp 277 6
all 278
imp 279 6
imp 280 6
imp 274 281
imp 282 6
v n16
= 3 284
imp 285 6
all 286
imp 287 6
* 235 18
+ 289 12
= 2 290
imp 291 6
imp 288 292
imp 293 6
imp 283 294
imp 268 295
imp 256 296
imp 239 297
all 298
all 299
all 300
all 301
imp 302 6
imp 234 303
imp 304 6
imp 305 6
imp 219 306
imp 307 6
* 83 0
s 309
= 20 310
imp 311 6
all 312
imp 313 6
* 2 310
+ 315 18
= 10 316
imp 317 6
all 318
imp 319 6
imp 320 6
imp 314 321
imp 322 6
* 80 82
s 324
= 3 325
imp 326 6
all 327
imp 328 6
* 2 325
+ 330 0
= 139 331
imp 332 6
all 333
imp 334 6
imp 335 6
imp 329 336
imp 337 6
imp 138 294
imp 122 339
imp 338 340
imp 239 341
all 342
all 343
all 344
all 345
imp 346 6
imp 323 347
imp 348 6
imp 349 6
imp 61 350
imp 351 6
= 18 2
= 3 247
imp 354 6
all 355
imp 356 6
* 1 139
s 358
= 106 359
imp 360 6
all 361
imp 362 6
* 2 359
+ 364 12
= 240 365
imp 366 6
all 367
imp 368 6
imp 369 6
imp 363 370
imp 371 6
* 1 95
s 373
= 20 374
imp 375 6
all 376
imp 377 6
* 2 374
+ 379 18
= 82 380
imp 381 6
all 382
imp 383 6
imp 384 6
imp 378 385
imp 386 6
imp 387 353
imp 372 388
imp 357 389
all 390
all 391
all 392
imp 353 393
imp 352 394
imp 308 395
all 396
all 397
all 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407
imp 203 408
imp 43 409"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
+ 117 1
= 141 18
imp 142 76
all 143
imp 144 76
imp 145 99
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 76
all 153
imp 154 76
imp 90 155
all 156
all 157
= 7 5
imp 159 76
all 160
imp 161 76
imp 162 76
all 163
= 1 0
imp 165 76
s 1
= 5 167
imp 168 76
all 169
imp 170 76
imp 166 171
all 172
imp 90 76
= 8 17
imp 175 76
all 176
imp 177 76
imp 174 178
all 179
all 180
imp 86 76
= 151 5
imp 183 76
all 184
imp 185 76
imp 182 186
imp 90 187
all 188
all 189
imp 178 86
imp 90 191
all 192
all 193
s 0
+ 195 1
= 196 6
imp 197 76
all 198
imp 199 76
all 200
s 94
= 7 202
imp 203 76
all 204
imp 205 76
* 202 1
+ 207 5
= 208 17
imp 209 76
all 210
imp 211 76
imp 212 76
imp 206 213
imp 214 76
imp 215 76
all 216
imp 217 76
all 218
all 219
* 150 94
s 221
= 7 222
imp 223 76
all 224
imp 225 76
* 222 1
+ 227 5
= 228 109
imp 229 76
all 230
imp 231 76
imp 232 76
imp 226 233
imp 234 76
* 1 222
+ 236 5
= 109 237
imp 238 76
all 239
imp 240 76
imp 241 76
imp 226 242
imp 243 76
imp 235 244
all 245
all 246
all 247
all 248
imp 244 76
all 250
imp 251 76
all 252
all 253
all 254
+ 202 1
v n5
= 256 257
imp 258 76
all 259
imp 260 76
* 109 94
+ 262 17
= 263 257
imp 264 76
imp 261 265
imp 266 76
= 7 257
imp 268 76
all 269
imp 270 76
* 109 5
+ 272 1
= 273 257
imp 274 76
imp 271 275
imp 276 76
= 94 5
= 17 1
imp 279 76
imp 278 280
imp 281 76
imp 277 282
imp 267 283
all 284
all 285
all 286
all 287
all 288
all 289
imp 290 284
all 291
all 292
all 293
all 294
all 295
all 296
* 195 94
s 298
= 196 299
imp 300 76
all 301
imp 302 76
* 1 299
+ 304 0
= 109 305
imp 306 76
all 307
imp 308 76
imp 309 76
imp 303 310
imp 311 76
v n7
s 313
s 314
* 315 94
s 316
= 7 317
imp 318 76
all 319
imp 320 76
* 1 317
+ 322 5
= 109 323
imp 324 76
all 325
imp 326 76
imp 327 76
imp 321 328
imp 329 76
s 109
+ 331 1
v n11
s 333
= 332 334
imp 335 76
all 336
imp 337 76
v n9
* 331 339
s 340
= 256 341
imp 342 76
all 343
imp 344 76
v n10
* 1 341
+ 347 94
= 346 348
imp 349 76
all 350
imp 351 76
imp 352 76
imp 345 353
imp 354 76
* 331 313
s 356
= 151 357
imp 358 76
all 359
imp 360 76
v n8
* 1 357
+ 363 17
= 362 364
imp 365 76
all 366
imp 367 76
imp 368 76
imp 361 369
imp 370 76
s 331
* 372 313
s 373
= 7 374
imp 375 76
all 376
imp 377 76
* 1 374
+ 379 5
= 362 380
imp 381 76
all 382
imp 383 76
imp 384 76
imp 378 385
imp 386 76
v n12
= 256 388
imp 389 76
all 390
imp 391 76
* 333 5
+ 393 17
= 1 394
imp 395 76
imp 392 396
imp 397 76
imp 387 398
imp 371 399
imp 355 400
imp 338 401
all 402
all 403
all 404
all 405
imp 406 76
imp 330 407
imp 408 76
imp 409 76
imp 312 410
imp 411 76
* 314 94
s 413
= 151 414
imp 415 76
all 416
imp 417 76
* 1 414
+ 419 17
= 109 420
imp 421 76
all 422
imp 423 76
imp 424 76
imp 418 425
imp 426 76
= 332 333
imp 428 76
all 429
imp 430 76
imp 431 401
all 432
all 433
all 434
all 435
imp 436 76
imp 427 437
imp 438 76
imp 439 76
imp 312 440
imp 441 76
imp 427 442
imp 412 443
all 444
all 445
all 446
all 447
all 448
all 449
all 450
all 451
imp 452 444
all 453
all 454
all 455
all 456
all 457
all 458
all 459
all 460
imp 155 90
all 462
all 463
= 7 17
imp 465 76
all 466
imp 467 76
imp 174 468
all 469
all 470
s 257
= 332 472
imp 473 76
all 474
imp 475 76
* 331 5
+ 477 94
= 478 257
* 331 1
+ 480 17
= 481 257
imp 482 178
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
= 151 202
imp 492 76
all 493
imp 494 76
+ 207 17
= 496 109
imp 497 76
all 498
imp 499 76
imp 500 76
imp 495 501
imp 502 76
= 208 109
imp 504 76
all 505
imp 506 76
imp 507 76
imp 206 508
imp 509 76
imp 510 86
imp 503 511
all 512
all 513
all 514
all 515
imp 244 235
all 517
all 518
all 519
all 520
* 202 109
s 522
= 151 523
imp 524 76
all 525
imp 526 76
* 1 523
+ 528 17
= 257 529
imp 530 76
all 531
imp 532 76
imp 533 76
imp 527 534
imp 535 76
= 7 523
imp 537 76
all 538
imp 539 76
+ 528 5
= 257 541
imp 542 76
all 543
imp 544 76
imp 545 76
imp 540 546
imp 547 76
imp 548 86
imp 536 549
all 550
all 551
all 552
all 553
all 554
* 195 257
s 556
= 196 557
imp 558 76
all 559
imp 560 76
v n6
* 1 557
+ 563 0
= 562 564
imp 565 76
all 566
imp 567 76
imp 568 76
imp 561 569
imp 570 76
* 334 257
s 572
= 151 573
imp 574 76
all 575
imp 576 76
* 1 573
+ 578 17
= 562 579
imp 580 76
all 581
imp 582 76
imp 583 76
imp 577 584
imp 585 76
v n15
= 332 587
imp 588 76
all 589
imp 590 76
v n13
* 331 592
s 593
= 256 594
imp 595 76
all 596
imp 597 76
v n14
* 1 594
+ 600 94
= 599 601
imp 602 76
all 603
imp 604 76
imp 605 76
imp 598 606
imp 607 76
= 151 341
imp 609 76
all 610
imp 611 76
+ 347 17
= 346 613
imp 614 76
all 615
imp 616 76
imp 617 76
imp 612 618
imp 619 76
* 372 339
s 621
= 7 622
imp 623 76
all 624
imp 625 76
* 1 622
+ 627 5
= 346 628
imp 629 76
all 630
imp 631 76
imp 632 76
imp 626 633
imp 634 76
v n16
= 256 636
imp 637 76
all 638
imp 639 76
* 587 5
+ 641 17
= 1 642
imp 643 76
imp 640 644
imp 645 76
imp 635 646
imp 620 647
imp 608 648
imp 591 649
all 650
all 651
all 652
all 653
imp 654 76
imp 586 655
imp 656 76
imp 657 76
imp 571 658
imp 659 76
* 334 94
s 661
= 7 662
imp 663 76
all 664
imp 665 76
* 1 662
+ 667 5
= 109 668
imp 669 76
all 670
imp 671 76
imp 672 76
imp 666 673
imp 674 76
* 331 333
s 676
= 256 677
imp 678 76
all 679
imp 680 76
* 1 677
+ 682 94
= 388 683
imp 684 76
all 685
imp 686 76
imp 687 76
imp 681 688
imp 689 76
imp 387 646
imp 371 691
imp 690 692
imp 591 693
all 694
all 695
all 696
all 697
imp 698 76
imp 675 699
imp 700 76
imp 701 76
imp 312 702
imp 703 76
= 256 599
imp 705 76
all 706
imp 707 76
* 202 388
s 709
= 151 710
imp 711 76
all 712
imp 713 76
* 1 710
+ 715 17
= 592 716
imp 717 76
all 718
imp 719 76
imp 720 76
imp 714 721
imp 722 76
* 202 346
s 724
= 7 725
imp 726 76
all 727
imp 728 76
* 1 725
+ 730 5
= 333 731
imp 732 76
all 733
imp 734 76
imp 735 76
imp 729 736
imp 737 76
imp 738 86
imp 723 739
imp 708 740
all 741
all 742
all 743
imp 86 744
imp 704 745
imp 660 746
all 747
all 748
all 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
all 757
imp 452 758
imp 290 759
all 760
hyp
spec 760 1 762
mp 290 763 762
mp 452 764 762
gen 765
intro 766
intro 767
intro 768
s 334
* 770 257
s 771
= 151 772
imp 773 76
all 774
imp 775 76
* 1 772
+ 777 17
= 562 778
imp 779 76
all 780
imp 781 76
imp 782 76
imp 776 783
imp 784 76
s 587
= 332 786
imp 787 76
all 788
imp 789 76
imp 790 649
all 791
all 792
all 793
all 794
imp 795 76
imp 785 796
imp 797 76
imp 798 76
imp 571 799
imp 800 76
* 770 94
s 802
= 7 803
imp 804 76
all 805
imp 806 76
* 1 803
+ 808 5
= 109 809
imp 810 76
all 811
imp 812 76
imp 813 76
imp 807 814
imp 815 76
imp 790 693
all 817
all 818
all 819
all 820
imp 821 76
imp 816 822
imp 823 76
imp 824 76
imp 312 825
imp 826 76
s 599
= 256 828
imp 829 76
all 830
imp 831 76
imp 832 740
all 833
all 834
all 835
imp 86 836
imp 827 837
imp 801 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
imp 757 849
all 850
= 151 557
imp 852 76
all 853
imp 854 76
+ 563 17
= 562 856
imp 857 76
all 858
imp 859 76
imp 860 76
imp 855 861
imp 862 76
= 332 0
imp 864 76
all 865
imp 866 76
= 256 587
imp 868 76
all 869
imp 870 76
* 599 5
+ 872 17
= 1 873
imp 874 76
imp 871 875
imp 876 76
imp 635 877
imp 620 878
imp 608 879
imp 867 880
all 881
all 882
all 883
all 884
imp 885 76
imp 863 886
imp 887 76
imp 888 76
imp 571 889
imp 890 76
= 7 299
imp 892 76
all 893
imp 894 76
+ 304 5
= 109 896
imp 897 76
all 898
imp 899 76
imp 900 76
imp 895 901
imp 902 76
imp 387 877
imp 371 904
imp 690 905
imp 867 906
all 907
all 908
all 909
all 910
imp 911 76
imp 903 912
imp 913 76
imp 914 76
imp 312 915
imp 916 76
= 256 0
imp 918 76
all 919
imp 920 76
imp 921 740
all 922
all 923
all 924
imp 86 925
imp 917 926
imp 891 927
all 928
all 929
all 930
all 931
all 932
all 933
all 934
all 935
all 936
all 937
ind 757
= 256 94
imp 940 76
all 941
imp 942 76
spec 163 17 762
= 2 94
imp 945 76
all 946
imp 947 76
= 332 5
imp 949 76
all 950
imp 951 76
imp 84 952
imp 867 953
+ 472 1
= 955 17
imp 956 76
all 957
imp 958 76
= 955 5
imp 960 76
all 961
imp 962 76
imp 90 963
imp 959 964
all 965
spec 107 150 762
spec 966 0 967
spec 954 17 968
mp 921 969 762
spec 84 17 762
mp 948 970 971
mp 943 944 972
intro 973
dne 974
intro 975
intro 976
intro 977
gen 978
gen 979
gen 980
intro 981
intro 982
intro 983
gen 984
gen 985
gen 986
gen 987
gen 988
gen 989
gen 990
gen 991
gen 992
gen 993
mp 938 939 994
s 388
* 996 562
s 997
= 7 998
imp 999 76
all 1000
imp 1001 76
* 1 998
+ 1003 5
= 313 1004
imp 1005 76
all 1006
imp 1007 76
imp 1008 76
imp 1002 1009
imp 1010 76
imp 1011 76
all 1012
* 150 313
s 1014
= 7 1015
imp 1016 76
all 1017
imp 1018 76
* 1 1015
+ 1020 5
= 362 1021
imp 1022 76
all 1023
imp 1024 76
imp 1025 76
imp 1019 1026
imp 1027 76
imp 1028 76
all 1029
imp 1030 76
= 339 237
imp 1032 76
all 1033
imp 1034 76
imp 1035 76
imp 226 1036
imp 1037 76
imp 1038 76
all 1039
imp 1040 76
all 1041
spec 254 257 762
spec 1042 109 1043
spec 1031 346 1044
= 256 786
imp 1046 76
all 1047
imp 1048 76
* 202 592
s 1050
= 151 1051
imp 1052 76
all 1053
imp 1054 76
* 1 1051
+ 1056 17
= 599 1057
imp 1058 76
all 1059
imp 1060 76
imp 1061 76
imp 1055 1062
imp 1063 76
* 202 333
s 1065
= 7 1066
imp 1067 76
all 1068
imp 1069 76
* 1 1066
+ 1071 5
= 388 1072
imp 1073 76
all 1074
imp 1075 76
imp 1076 76
imp 1070 1077
imp 1078 76
imp 1079 86
imp 1064 1080
imp 1049 1081
all 1082
all 1083
all 1084
s 592
* 1086 257
s 1087
= 7 1088
imp 1089 76
all 1090
imp 1091 76
* 1 1088
+ 1093 5
= 562 1094
imp 1095 76
all 1096
imp 1097 76
imp 1098 76
imp 1092 1099
imp 1100 76
imp 1101 76
all 1102
* 150 562
s 1104
= 7 1105
imp 1106 76
all 1107
imp 1108 76
* 1 1105
+ 1110 5
= 313 1111
imp 1112 76
all 1113
imp 1114 76
imp 1115 76
imp 1109 1116
imp 1117 76
imp 1118 76
all 1119
imp 1120 76
= 362 237
imp 1122 76
all 1123
imp 1124 76
imp 1125 76
imp 226 1126
imp 1127 76
imp 1128 76
all 1129
imp 1130 76
all 1131
spec 254 109 762
spec 1132 94 1133
spec 1121 333 1134
s 636
= 256 1136
imp 1137 76
all 1138
imp 1139 76
* 202 599
s 1141
= 151 1142
imp 1143 76
all 1144
imp 1145 76
* 1 1142
+ 1147 17
= 587 1148
imp 1149 76
all 1150
imp 1151 76
imp 1152 76
imp 1146 1153
imp 1154 76
= 7 710
imp 1156 76
all 1157
imp 1158 76
+ 715 5
= 592 1160
imp 1161 76
all 1162
imp 1163 76
imp 1164 76
imp 1159 1165
imp 1166 76
imp 1167 86
imp 1155 1168
imp 1140 1169
all 1170
all 1171
all 1172
* 828 388
s 1174
= 7 1175
imp 1176 76
all 1177
imp 1178 76
* 1 1175
+ 1180 5
= 592 1181
imp 1182 76
all 1183
imp 1184 76
imp 1185 76
imp 1179 1186
imp 1187 76
imp 1188 76
all 1189
* 150 592
s 1191
= 7 1192
imp 1193 76
all 1194
imp 1195 76
* 1 1192
+ 1197 5
= 599 1198
imp 1199 76
all 1200
imp 1201 76
imp 1202 76
imp 1196 1203
imp 1204 76
imp 1205 76
all 1206
imp 1207 76
= 587 237
imp 1209 76
all 1210
imp 1211 76
imp 1212 76
imp 226 1213
imp 1214 76
imp 1215 76
all 1216
imp 1217 76
all 1218
spec 254 333 762
spec 1219 346 1220
spec 1208 388 1221
v n17
s 1223
= 256 1224
imp 1225 76
all 1226
imp 1227 76
* 202 587
s 1229
= 151 1230
imp 1231 76
all 1232
imp 1233 76
* 1 1230
+ 1235 17
= 636 1236
imp 1237 76
all 1238
imp 1239 76
imp 1240 76
imp 1234 1241
imp 1242 76
= 7 1051
imp 1244 76
all 1245
imp 1246 76
+ 1056 5
= 599 1248
imp 1249 76
all 1250
imp 1251 76
imp 1252 76
imp 1247 1253
imp 1254 76
imp 1255 86
imp 1243 1256
imp 1228 1257
all 1258
all 1259
all 1260
* 786 333
s 1262
= 7 1263
imp 1264 76
all 1265
imp 1266 76
* 1 1263
+ 1268 5
= 388 1269
imp 1270 76
all 1271
imp 1272 76
imp 1273 76
imp 1267 1274
imp 1275 76
imp 1276 76
all 1277
* 150 388
s 1279
= 7 1280
imp 1281 76
all 1282
imp 1283 76
* 1 1280
+ 1285 5
= 592 1286
imp 1287 76
all 1288
imp 1289 76
imp 1290 76
imp 1284 1291
imp 1292 76
imp 1293 76
all 1294
imp 1295 76
= 599 237
imp 1297 76
all 1298
imp 1299 76
imp 1300 76
imp 226 1301
imp 1302 76
imp 1303 76
all 1304
imp 1305 76
all 1306
spec 254 346 762
spec 1307 339 1308
spec 1296 592 1309
v n18
s 1311
= 256 1312
imp 1313 76
all 1314
imp 1315 76
* 202 636
s 1317
= 151 1318
imp 1319 76
all 1320
imp 1321 76
* 1 1318
+ 1323 17
= 1223 1324
imp 1325 76
all 1326
imp 1327 76
imp 1328 76
imp 1322 1329
imp 1330 76
= 7 1142
imp 1332 76
all 1333
imp 1334 76
+ 1147 5
= 587 1336
imp 1337 76
all 1338
imp 1339 76
imp 1340 76
imp 1335 1341
imp 1342 76
imp 1343 86
imp 1331 1344
imp 1316 1345
all 1346
all 1347
all 1348
= 151 636
imp 1350 76
all 1351
imp 1352 76
* 587 94
+ 1354 5
= 257 1355
imp 1356 76
imp 1353 1357
imp 1358 76
= 7 636
imp 1360 76
all 1361
imp 1362 76
* 587 17
+ 1364 1
= 109 1365
imp 1366 76
imp 1363 1367
imp 1368 76
= 94 17
imp 1370 182
imp 1371 76
= 17 1223
imp 1373 76
= 256 1311
imp 1375 76
all 1376
imp 1377 76
v n19
= 332 1379
imp 1380 76
all 1381
imp 1382 76
* 331 1223
s 1384
= 256 1385
imp 1386 76
all 1387
imp 1388 76
* 1 1385
+ 1390 94
= 1311 1391
imp 1392 76
all 1393
imp 1394 76
imp 1395 76
imp 1389 1396
imp 1397 76
* 331 587
s 1399
= 7 1400
imp 1401 76
all 1402
imp 1403 76
* 1 1400
+ 1405 5
= 636 1406
imp 1407 76
all 1408
imp 1409 76
imp 1410 76
imp 1404 1411
imp 1412 76
imp 1413 279
imp 1398 1414
imp 1383 1415
v n20
= 955 1417
imp 1418 76
all 1419
imp 1420 76
* 472 1311
s 1422
= 151 1423
imp 1424 76
all 1425
imp 1426 76
* 1 1423
+ 1428 17
= 1379 1429
imp 1430 76
all 1431
imp 1432 76
imp 1433 76
imp 1427 1434
imp 1435 76
* 472 636
s 1437
= 7 1438
imp 1439 76
all 1440
imp 1441 76
* 1 1438
+ 1443 5
= 1223 1444
imp 1445 76
all 1446
imp 1447 76
imp 1448 76
imp 1442 1449
imp 1450 76
imp 1451 86
imp 1436 1452
imp 1421 1453
all 1454
v n21
= 256 1456
imp 1457 76
all 1458
imp 1459 76
* 202 1379
s 1461
= 151 1462
imp 1463 76
all 1464
imp 1465 76
* 1 1462
+ 1467 17
= 1417 1468
imp 1469 76
all 1470
imp 1471 76
imp 1472 76
imp 1466 1473
imp 1474 76
* 202 1223
s 1476
= 7 1477
imp 1478 76
all 1479
imp 1480 76
* 1 1477
+ 1482 5
= 1311 1483
imp 1484 76
all 1485
imp 1486 76
imp 1487 76
imp 1481 1488
imp 1489 76
imp 1490 86
imp 1475 1491
imp 1460 1492
all 1493
all 1494
= 562 257
* 195 346
s 1497
= 196 1498
imp 1499 76
all 1500
imp 1501 76
* 1 1498
+ 1503 0
= 333 1504
imp 1505 76
all 1506
imp 1507 76
imp 1508 76
imp 1502 1509
imp 1510 76
s 562
+ 1512 1
* 1312 346
s 1514
= 1513 1515
imp 1516 76
all 1517
imp 1518 76
* 1 1515
+ 1520 562
= 333 1521
imp 1522 76
all 1523
imp 1524 76
imp 1525 76
imp 1519 1526
imp 1527 76
v n22
= 332 1529
imp 1530 76
all 1531
imp 1532 76
* 331 1311
s 1534
= 256 1535
imp 1536 76
all 1537
imp 1538 76
* 1 1535
+ 1540 94
= 1379 1541
imp 1542 76
all 1543
imp 1544 76
imp 1545 76
imp 1539 1546
imp 1547 76
* 331 599
s 1549
= 151 1550
imp 1551 76
all 1552
imp 1553 76
* 1 1550
+ 1555 17
= 587 1556
imp 1557 76
all 1558
imp 1559 76
imp 1560 76
imp 1554 1561
imp 1562 76
* 372 599
s 1564
= 7 1565
imp 1566 76
all 1567
imp 1568 76
* 1 1565
+ 1570 5
= 587 1571
imp 1572 76
all 1573
imp 1574 76
imp 1575 76
imp 1569 1576
imp 1577 76
v n23
= 256 1579
imp 1580 76
all 1581
imp 1582 76
* 1529 5
+ 1584 17
= 1 1585
imp 1586 76
imp 1583 1587
imp 1588 76
imp 1578 1589
imp 1563 1590
imp 1548 1591
imp 1533 1592
all 1593
all 1594
all 1595
all 1596
imp 1597 76
imp 1528 1598
imp 1599 76
imp 1600 76
imp 1511 1601
imp 1602 76
* 195 388
s 1604
= 196 1605
imp 1606 76
all 1607
imp 1608 76
* 1 1605
+ 1610 0
= 592 1611
imp 1612 76
all 1613
imp 1614 76
imp 1615 76
imp 1609 1616
imp 1617 76
+ 314 1
* 1312 388
s 1620
= 1619 1621
imp 1622 76
all 1623
imp 1624 76
* 1 1621
+ 1626 313
= 592 1627
imp 1628 76
all 1629
imp 1630 76
imp 1631 76
imp 1625 1632
imp 1633 76
* 331 1417
s 1635
= 256 1636
imp 1637 76
all 1638
imp 1639 76
* 1 1636
+ 1641 94
= 1456 1642
imp 1643 76
all 1644
imp 1645 76
imp 1646 76
imp 1640 1647
imp 1648 76
* 331 636
s 1650
= 151 1651
imp 1652 76
all 1653
imp 1654 76
* 1 1651
+ 1656 17
= 1223 1657
imp 1658 76
all 1659
imp 1660 76
imp 1661 76
imp 1655 1662
imp 1663 76
* 372 636
s 1665
= 7 1666
imp 1667 76
all 1668
imp 1669 76
* 1 1666
+ 1671 5
= 1223 1672
imp 1673 76
all 1674
imp 1675 76
imp 1676 76
imp 1670 1677
imp 1678 76
imp 1679 1589
imp 1664 1680
imp 1649 1681
imp 1533 1682
all 1683
all 1684
all 1685
all 1686
imp 1687 76
imp 1634 1688
imp 1689 76
imp 1690 76
imp 1618 1691
imp 1692 76
* 195 592
s 1694
= 196 1695
imp 1696 76
all 1697
imp 1698 76
* 1 1695
+ 1700 0
= 599 1701
imp 1702 76
all 1703
imp 1704 76
imp 1705 76
imp 1699 1706
imp 1707 76
s 362
+ 1709 1
s 1379
* 1711 592
s 1712
= 1710 1713
imp 1714 76
all 1715
imp 1716 76
* 1 1713
+ 1718 362
= 599 1719
imp 1720 76
all 1721
imp 1722 76
imp 1723 76
imp 1717 1724
imp 1725 76
= 332 1579
imp 1727 76
all 1728
imp 1729 76
* 331 1456
s 1731
= 256 1732
imp 1733 76
all 1734
imp 1735 76
* 1 1732
+ 1737 94
= 1529 1738
imp 1739 76
all 1740
imp 1741 76
imp 1742 76
imp 1736 1743
imp 1744 76
= 151 1385
imp 1746 76
all 1747
imp 1748 76
+ 1390 17
= 1311 1750
imp 1751 76
all 1752
imp 1753 76
imp 1754 76
imp 1749 1755
imp 1756 76
* 372 1223
s 1758
= 7 1759
imp 1760 76
all 1761
imp 1762 76
* 1 1759
+ 1764 5
= 1311 1765
imp 1766 76
all 1767
imp 1768 76
imp 1769 76
imp 1763 1770
imp 1771 76
v n24
= 256 1773
imp 1774 76
all 1775
imp 1776 76
* 1579 5
+ 1778 17
= 1 1779
imp 1780 76
imp 1777 1781
imp 1782 76
imp 1772 1783
imp 1757 1784
imp 1745 1785
imp 1730 1786
all 1787
all 1788
all 1789
all 1790
imp 1791 76
imp 1726 1792
imp 1793 76
imp 1794 76
imp 1708 1795
imp 1796 76
* 195 333
s 1798
= 196 1799
imp 1800 76
all 1801
imp 1802 76
* 1 1799
+ 1804 0
= 388 1805
imp 1806 76
all 1807
imp 1808 76
imp 1809 76
imp 1803 1810
imp 1811 76
* 1711 333
s 1813
= 7 1814
imp 1815 76
all 1816
imp 1817 76
* 1 1814
+ 1819 5
= 388 1820
imp 1821 76
all 1822
imp 1823 76
imp 1824 76
imp 1818 1825
imp 1826 76
* 331 1379
s 1828
= 256 1829
imp 1830 76
all 1831
imp 1832 76
* 1 1829
+ 1834 94
= 1417 1835
imp 1836 76
all 1837
imp 1838 76
imp 1839 76
imp 1833 1840
imp 1841 76
= 151 1400
imp 1843 76
all 1844
imp 1845 76
+ 1405 17
= 636 1847
imp 1848 76
all 1849
imp 1850 76
imp 1851 76
imp 1846 1852
imp 1853 76
* 372 587
s 1855
= 7 1856
imp 1857 76
all 1858
imp 1859 76
* 1 1856
+ 1861 5
= 636 1862
imp 1863 76
all 1864
imp 1865 76
imp 1866 76
imp 1860 1867
imp 1868 76
imp 1869 1783
imp 1854 1870
imp 1842 1871
imp 1730 1872
all 1873
all 1874
all 1875
all 1876
imp 1877 76
imp 1827 1878
imp 1879 76
imp 1880 76
imp 1812 1881
imp 1882 76
= 313 1
= 256 1529
imp 1885 76
all 1886
imp 1887 76
* 202 1417
s 1889
= 151 1890
imp 1891 76
all 1892
imp 1893 76
* 1 1890
+ 1895 17
= 1456 1896
imp 1897 76
all 1898
imp 1899 76
imp 1900 76
imp 1894 1901
imp 1902 76
* 202 1311
s 1904
= 7 1905
imp 1906 76
all 1907
imp 1908 76
* 1 1905
+ 1910 5
= 1379 1911
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
imp 1909 1916
imp 1917 76
imp 1918 86
imp 1903 1919
imp 1888 1920
all 1921
all 1922
all 1923
imp 1884 1924
imp 1883 1925
imp 1797 1926
* 195 599
s 1928
= 196 1929
imp 1930 76
all 1931
imp 1932 76
* 1 1929
+ 1934 0
= 587 1935
imp 1936 76
all 1937
imp 1938 76
imp 1939 76
imp 1933 1940
imp 1941 76
s 1417
* 1943 599
s 1944
= 151 1945
imp 1946 76
all 1947
imp 1948 76
* 1 1945
+ 1950 17
= 587 1951
imp 1952 76
all 1953
imp 1954 76
imp 1955 76
imp 1949 1956
imp 1957 76
= 332 1773
imp 1959 76
all 1960
imp 1961 76
* 331 1529
s 1963
= 256 1964
imp 1965 76
all 1966
imp 1967 76
* 1 1964
+ 1969 94
= 1579 1970
imp 1971 76
all 1972
imp 1973 76
imp 1974 76
imp 1968 1975
imp 1976 76
= 151 1535
imp 1978 76
all 1979
imp 1980 76
+ 1540 17
= 1379 1982
imp 1983 76
all 1984
imp 1985 76
imp 1986 76
imp 1981 1987
imp 1988 76
* 372 1311
s 1990
= 7 1991
imp 1992 76
all 1993
imp 1994 76
* 1 1991
+ 1996 5
= 1379 1997
imp 1998 76
all 1999
imp 2000 76
imp 2001 76
imp 1995 2002
imp 2003 76
v n25
= 256 2005
imp 2006 76
all 2007
imp 2008 76
* 1773 5
+ 2010 17
= 1 2011
imp 2012 76
imp 2009 2013
imp 2014 76
imp 2004 2015
imp 1989 2016
imp 1977 2017
imp 1962 2018
all 2019
all 2020
all 2021
all 2022
imp 2023 76
imp 1958 2024
imp 2025 76
imp 2026 76
imp 1942 2027
imp 2028 76
* 1943 388
s 2030
= 7 2031
imp 2032 76
all 2033
imp 2034 76
* 1 2031
+ 2036 5
= 592 2037
imp 2038 76
all 2039
imp 2040 76
imp 2041 76
imp 2035 2042
imp 2043 76
imp 1679 2015
imp 1664 2045
imp 1649 2046
imp 1962 2047
all 2048
all 2049
all 2050
all 2051
imp 2052 76
imp 2044 2053
imp 2054 76
imp 2055 76
imp 1618 2056
imp 2057 76
* 202 1456
s 2059
= 151 2060
imp 2061 76
all 2062
imp 2063 76
* 1 2060
+ 2065 17
= 1529 2066
imp 2067 76
all 2068
imp 2069 76
imp 2070 76
imp 2064 2071
imp 2072 76
= 7 1462
imp 2074 76
all 2075
imp 2076 76
+ 1467 5
= 1417 2078
imp 2079 76
all 2080
imp 2081 76
imp 2082 76
imp 2077 2083
imp 2084 76
imp 2085 86
imp 2073 2086
imp 1583 2087
all 2088
all 2089
all 2090
imp 86 2091
imp 2058 2092
imp 2029 2093
all 2094
* 195 587
s 2096
= 196 2097
imp 2098 76
all 2099
imp 2100 76
* 1 2097
+ 2102 0
= 636 2103
imp 2104 76
all 2105
imp 2106 76
imp 2107 76
imp 2101 2108
imp 2109 76
s 1456
* 2111 587
s 2112
= 151 2113
imp 2114 76
all 2115
imp 2116 76
* 1 2113
+ 2118 17
= 636 2119
imp 2120 76
all 2121
imp 2122 76
imp 2123 76
imp 2117 2124
imp 2125 76
= 332 2005
imp 2127 76
all 2128
imp 2129 76
* 331 1579
s 2131
= 256 2132
imp 2133 76
all 2134
imp 2135 76
* 1 2132
+ 2137 94
= 1773 2138
imp 2139 76
all 2140
imp 2141 76
imp 2142 76
imp 2136 2143
imp 2144 76
= 151 1829
imp 2146 76
all 2147
imp 2148 76
+ 1834 17
= 1417 2150
imp 2151 76
all 2152
imp 2153 76
imp 2154 76
imp 2149 2155
imp 2156 76
* 372 1379
s 2158
= 7 2159
imp 2160 76
all 2161
imp 2162 76
* 1 2159
+ 2164 5
= 1417 2165
imp 2166 76
all 2167
imp 2168 76
imp 2169 76
imp 2163 2170
imp 2171 76
v n26
= 256 2173
imp 2174 76
all 2175
imp 2176 76
* 2005 5
+ 2178 17
= 1 2179
imp 2180 76
imp 2177 2181
imp 2182 76
imp 2172 2183
imp 2157 2184
imp 2145 2185
imp 2130 2186
all 2187
all 2188
all 2189
all 2190
imp 2191 76
imp 2126 2192
imp 2193 76
imp 2194 76
imp 2110 2195
imp 2196 76
= 599 305
imp 2198 76
all 2199
imp 2200 76
imp 2201 76
imp 303 2202
imp 2203 76
* 2111 94
s 2205
= 7 2206
imp 2207 76
all 2208
imp 2209 76
* 1 2206
+ 2211 5
= 599 2212
imp 2213 76
all 2214
imp 2215 76
imp 2216 76
imp 2210 2217
imp 2218 76
= 1311 364
imp 2220 76
all 2221
imp 2222 76
imp 2223 76
imp 361 2224
imp 2225 76
= 1311 380
imp 2227 76
all 2228
imp 2229 76
imp 2230 76
imp 378 2231
imp 2232 76
imp 2233 2183
imp 2226 2234
imp 1745 2235
imp 2130 2236
all 2237
all 2238
all 2239
all 2240
imp 2241 76
imp 2219 2242
imp 2243 76
imp 2244 76
imp 2204 2245
imp 2246 76
* 202 1529
s 2248
= 151 2249
imp 2250 76
all 2251
imp 2252 76
* 1 2249
+ 2254 17
= 1579 2255
imp 2256 76
all 2257
imp 2258 76
imp 2259 76
imp 2253 2260
imp 2261 76
= 7 1890
imp 2263 76
all 2264
imp 2265 76
+ 1895 5
= 1456 2267
imp 2268 76
all 2269
imp 2270 76
imp 2271 76
imp 2266 2272
imp 2273 76
imp 2274 86
imp 2262 2275
imp 1777 2276
all 2277
all 2278
all 2279
imp 86 2280
imp 2247 2281
imp 2197 2282
all 2283
all 2284
* 195 636
s 2286
= 196 2287
imp 2288 76
all 2289
imp 2290 76
* 1 2287
+ 2292 0
= 1223 2293
imp 2294 76
all 2295
imp 2296 76
imp 2297 76
imp 2291 2298
imp 2299 76
s 1529
* 2301 636
s 2302
= 151 2303
imp 2304 76
all 2305
imp 2306 76
* 1 2303
+ 2308 17
= 1223 2309
imp 2310 76
all 2311
imp 2312 76
imp 2313 76
imp 2307 2314
imp 2315 76
= 332 2173
imp 2317 76
all 2318
imp 2319 76
* 331 1773
s 2321
= 256 2322
imp 2323 76
all 2324
imp 2325 76
* 1 2322
+ 2327 94
= 2005 2328
imp 2329 76
all 2330
imp 2331 76
imp 2332 76
imp 2326 2333
imp 2334 76
= 151 1636
imp 2336 76
all 2337
imp 2338 76
+ 1641 17
= 1456 2340
imp 2341 76
all 2342
imp 2343 76
imp 2344 76
imp 2339 2345
imp 2346 76
* 372 1417
s 2348
= 7 2349
imp 2350 76
all 2351
imp 2352 76
* 1 2349
+ 2354 5
= 1456 2355
imp 2356 76
all 2357
imp 2358 76
imp 2359 76
imp 2353 2360
imp 2361 76
v n27
= 256 2363
imp 2364 76
all 2365
imp 2366 76
* 2173 5
+ 2368 17
= 1 2369
imp 2370 76
imp 2367 2371
imp 2372 76
imp 2362 2373
imp 2347 2374
imp 2335 2375
imp 2320 2376
all 2377
all 2378
all 2379
all 2380
imp 2381 76
imp 2316 2382
imp 2383 76
imp 2384 76
imp 2300 2385
imp 2386 76
* 2301 94
s 2388
= 7 2389
imp 2390 76
all 2391
imp 2392 76
* 1 2389
+ 2394 5
= 109 2395
imp 2396 76
all 2397
imp 2398 76
imp 2399 76
imp 2393 2400
imp 2401 76
imp 387 2373
imp 371 2403
imp 1977 2404
imp 2320 2405
all 2406
all 2407
all 2408
all 2409
imp 2410 76
imp 2402 2411
imp 2412 76
imp 2413 76
imp 312 2414
imp 2415 76
* 202 1579
s 2417
= 151 2418
imp 2419 76
all 2420
imp 2421 76
* 1 2418
+ 2423 17
= 1773 2424
imp 2425 76
all 2426
imp 2427 76
imp 2428 76
imp 2422 2429
imp 2430 76
= 7 2060
imp 2432 76
all 2433
imp 2434 76
+ 2065 5
= 1529 2436
imp 2437 76
all 2438
imp 2439 76
imp 2440 76
imp 2435 2441
imp 2442 76
imp 2443 86
imp 2431 2444
imp 2009 2445
all 2446
all 2447
all 2448
imp 86 2449
imp 2416 2450
imp 2387 2451
all 2452
all 2453
all 2454
= 1311 564
imp 2456 76
all 2457
imp 2458 76
imp 2459 76
imp 561 2460
imp 2461 76
s 1579
* 2463 257
s 2464
= 151 2465
imp 2466 76
all 2467
imp 2468 76
* 1 2465
+ 2470 17
= 1311 2471
imp 2472 76
all 2473
imp 2474 76
imp 2475 76
imp 2469 2476
imp 2477 76
= 332 2363
imp 2479 76
all 2480
imp 2481 76
* 331 2005
s 2483
= 256 2484
imp 2485 76
all 2486
imp 2487 76
* 1 2484
+ 2489 94
= 2173 2490
imp 2491 76
all 2492
imp 2493 76
imp 2494 76
imp 2488 2495
imp 2496 76
= 1529 613
imp 2498 76
all 2499
imp 2500 76
imp 2501 76
imp 612 2502
imp 2503 76
= 1529 628
imp 2505 76
all 2506
imp 2507 76
imp 2508 76
imp 626 2509
imp 2510 76
v n28
= 256 2512
imp 2513 76
all 2514
imp 2515 76
* 2363 5
+ 2517 17
= 1 2518
imp 2519 76
imp 2516 2520
imp 2521 76
imp 2511 2522
imp 2504 2523
imp 2497 2524
imp 2482 2525
all 2526
all 2527
all 2528
all 2529
imp 2530 76
imp 2478 2531
imp 2532 76
imp 2533 76
imp 2462 2534
imp 2535 76
* 2463 94
s 2537
= 7 2538
imp 2539 76
all 2540
imp 2541 76
* 1 2538
+ 2543 5
= 109 2544
imp 2545 76
all 2546
imp 2547 76
imp 2548 76
imp 2542 2549
imp 2550 76
imp 387 2522
imp 371 2552
imp 2145 2553
imp 2482 2554
all 2555
all 2556
all 2557
all 2558
imp 2559 76
imp 2551 2560
imp 2561 76
imp 2562 76
imp 312 2563
imp 2564 76
* 202 1773
s 2566
= 151 2567
imp 2568 76
all 2569
imp 2570 76
* 1 2567
+ 2572 17
= 2005 2573
imp 2574 76
all 2575
imp 2576 76
imp 2577 76
imp 2571 2578
imp 2579 76
= 7 2249
imp 2581 76
all 2582
imp 2583 76
+ 2254 5
= 1579 2585
imp 2586 76
all 2587
imp 2588 76
imp 2589 76
imp 2584 2590
imp 2591 76
imp 2592 86
imp 2580 2593
imp 2177 2594
all 2595
all 2596
all 2597
imp 86 2598
imp 2565 2599
imp 2536 2600
all 2601
all 2602
all 2603
all 2604
s 1773
* 2606 257
s 2607
= 151 2608
imp 2609 76
all 2610
imp 2611 76
* 1 2608
+ 2613 17
= 562 2614
imp 2615 76
all 2616
imp 2617 76
imp 2618 76
imp 2612 2619
imp 2620 76
= 332 2512
imp 2622 76
all 2623
imp 2624 76
* 331 2173
s 2626
= 256 2627
imp 2628 76
all 2629
imp 2630 76
* 1 2627
+ 2632 94
= 2363 2633
imp 2634 76
all 2635
imp 2636 76
imp 2637 76
imp 2631 2638
imp 2639 76
v n29
= 256 2641
imp 2642 76
all 2643
imp 2644 76
* 2512 5
+ 2646 17
= 1 2647
imp 2648 76
imp 2645 2649
imp 2650 76
imp 635 2651
imp 620 2652
imp 2640 2653
imp 2625 2654
all 2655
all 2656
all 2657
all 2658
imp 2659 76
imp 2621 2660
imp 2661 76
imp 2662 76
imp 571 2663
imp 2664 76
* 2606 94
s 2666
= 7 2667
imp 2668 76
all 2669
imp 2670 76
* 1 2667
+ 2672 5
= 109 2673
imp 2674 76
all 2675
imp 2676 76
imp 2677 76
imp 2671 2678
imp 2679 76
imp 387 2651
imp 371 2681
imp 2335 2682
imp 2625 2683
all 2684
all 2685
all 2686
all 2687
imp 2688 76
imp 2680 2689
imp 2690 76
imp 2691 76
imp 312 2692
imp 2693 76
* 202 2005
s 2695
= 151 2696
imp 2697 76
all 2698
imp 2699 76
* 1 2696
+ 2701 17
= 2173 2702
imp 2703 76
all 2704
imp 2705 76
imp 2706 76
imp 2700 2707
imp 2708 76
= 7 2418
imp 2710 76
all 2711
imp 2712 76
+ 2423 5
= 1773 2714
imp 2715 76
all 2716
imp 2717 76
imp 2718 76
imp 2713 2719
imp 2720 76
imp 2721 86
imp 2709 2722
imp 2367 2723
all 2724
all 2725
all 2726
imp 86 2727
imp 2694 2728
imp 2665 2729
all 2730
all 2731
all 2732
all 2733
all 2734
s 2005
* 2736 257
s 2737
= 151 2738
imp 2739 76
all 2740
imp 2741 76
* 1 2738
+ 2743 17
= 562 2744
imp 2745 76
all 2746
imp 2747 76
imp 2748 76
imp 2742 2749
imp 2750 76
= 332 2641
imp 2752 76
all 2753
imp 2754 76
* 331 2363
s 2756
= 256 2757
imp 2758 76
all 2759
imp 2760 76
* 1 2757
+ 2762 94
= 2512 2763
imp 2764 76
all 2765
imp 2766 76
imp 2767 76
imp 2761 2768
imp 2769 76
v n30
= 256 2771
imp 2772 76
all 2773
imp 2774 76
* 2641 5
+ 2776 17
= 1 2777
imp 2778 76
imp 2775 2779
imp 2780 76
imp 635 2781
imp 620 2782
imp 2770 2783
imp 2755 2784
all 2785
all 2786
all 2787
all 2788
imp 2789 76
imp 2751 2790
imp 2791 76
imp 2792 76
imp 571 2793
imp 2794 76
* 2736 94
s 2796
= 7 2797
imp 2798 76
all 2799
imp 2800 76
* 1 2797
+ 2802 5
= 109 2803
imp 2804 76
all 2805
imp 2806 76
imp 2807 76
imp 2801 2808
imp 2809 76
= 2173 683
imp 2811 76
all 2812
imp 2813 76
imp 2814 76
imp 681 2815
imp 2816 76
imp 387 2781
imp 371 2818
imp 2817 2819
imp 2755 2820
all 2821
all 2822
all 2823
all 2824
imp 2825 76
imp 2810 2826
imp 2827 76
imp 2828 76
imp 312 2829
imp 2830 76
* 202 2173
s 2832
= 151 2833
imp 2834 76
all 2835
imp 2836 76
* 1 2833
+ 2838 17
= 2363 2839
imp 2840 76
all 2841
imp 2842 76
imp 2843 76
imp 2837 2844
imp 2845 76
= 2005 731
imp 2847 76
all 2848
imp 2849 76
imp 2850 76
imp 729 2851
imp 2852 76
imp 2853 86
imp 2846 2854
imp 2516 2855
all 2856
all 2857
all 2858
imp 86 2859
imp 2831 2860
imp 2795 2861
all 2862
all 2863
all 2864
all 2865
all 2866
all 2867
s 2173
* 2869 257
s 2870
= 151 2871
imp 2872 76
all 2873
imp 2874 76
* 1 2871
+ 2876 17
= 562 2877
imp 2878 76
all 2879
imp 2880 76
imp 2881 76
imp 2875 2882
imp 2883 76
= 332 2771
imp 2885 76
all 2886
imp 2887 76
* 331 2512
s 2889
= 256 2890
imp 2891 76
all 2892
imp 2893 76
* 1 2890
+ 2895 94
= 2641 2896
imp 2897 76
all 2898
imp 2899 76
imp 2900 76
imp 2894 2901
imp 2902 76
v n31
= 256 2904
imp 2905 76
all 2906
imp 2907 76
* 2771 5
+ 2909 17
= 1 2910
imp 2911 76
imp 2908 2912
imp 2913 76
imp 635 2914
imp 620 2915
imp 2903 2916
imp 2888 2917
all 2918
all 2919
all 2920
all 2921
imp 2922 76
imp 2884 2923
imp 2924 76
imp 2925 76
imp 571 2926
imp 2927 76
* 2869 94
s 2929
= 7 2930
imp 2931 76
all 2932
imp 2933 76
* 1 2930
+ 2935 5
= 109 2936
imp 2937 76
all 2938
imp 2939 76
imp 2940 76
imp 2934 2941
imp 2942 76
imp 387 2914
imp 371 2944
imp 690 2945
imp 2888 2946
all 2947
all 2948
all 2949
all 2950
imp 2951 76
imp 2943 2952
imp 2953 76
imp 2954 76
imp 312 2955
imp 2956 76
* 202 2363
s 2958
= 151 2959
imp 2960 76
all 2961
imp 2962 76
* 1 2959
+ 2964 17
= 2512 2965
imp 2966 76
all 2967
imp 2968 76
imp 2969 76
imp 2963 2970
imp 2971 76
imp 2972 739
imp 2645 2973
all 2974
all 2975
all 2976
imp 86 2977
imp 2957 2978
imp 2928 2979
all 2980
all 2981
all 2982
all 2983
all 2984
all 2985
all 2986
s 2363
* 2988 257
s 2989
= 151 2990
imp 2991 76
all 2992
imp 2993 76
* 1 2990
+ 2995 17
= 562 2996
imp 2997 76
all 2998
imp 2999 76
imp 3000 76
imp 2994 3001
imp 3002 76
= 332 2904
imp 3004 76
all 3005
imp 3006 76
= 2771 601
imp 3008 76
all 3009
imp 3010 76
imp 3011 76
imp 598 3012
imp 3013 76
v n32
= 256 3015
imp 3016 76
all 3017
imp 3018 76
* 2904 5
+ 3020 17
= 1 3021
imp 3022 76
imp 3019 3023
imp 3024 76
imp 635 3025
imp 620 3026
imp 3014 3027
imp 3007 3028
all 3029
all 3030
all 3031
all 3032
imp 3033 76
imp 3003 3034
imp 3035 76
imp 3036 76
imp 571 3037
imp 3038 76
* 2988 94
s 3040
= 7 3041
imp 3042 76
all 3043
imp 3044 76
* 1 3041
+ 3046 5
= 109 3047
imp 3048 76
all 3049
imp 3050 76
imp 3051 76
imp 3045 3052
imp 3053 76
imp 387 3025
imp 371 3055
imp 690 3056
imp 3007 3057
all 3058
all 3059
all 3060
all 3061
imp 3062 76
imp 3054 3063
imp 3064 76
imp 3065 76
imp 312 3066
imp 3067 76
= 2641 716
imp 3069 76
all 3070
imp 3071 76
imp 3072 76
imp 714 3073
imp 3074 76
imp 3075 739
imp 2775 3076
all 3077
all 3078
all 3079
imp 86 3080
imp 3068 3081
imp 3039 3082
all 3083
all 3084
all 3085
all 3086
all 3087
all 3088
all 3089
all 3090
s 2512
* 3092 257
s 3093
= 151 3094
imp 3095 76
all 3096
imp 3097 76
* 1 3094
+ 3099 17
= 562 3100
imp 3101 76
all 3102
imp 3103 76
imp 3104 76
imp 3098 3105
imp 3106 76
= 332 3015
imp 3108 76
all 3109
imp 3110 76
v n33
= 256 3112
imp 3113 76
all 3114
imp 3115 76
* 3015 5
+ 3117 17
= 1 3118
imp 3119 76
imp 3116 3120
imp 3121 76
imp 635 3122
imp 620 3123
imp 608 3124
imp 3111 3125
all 3126
all 3127
all 3128
all 3129
imp 3130 76
imp 3107 3131
imp 3132 76
imp 3133 76
imp 571 3134
imp 3135 76
* 3092 94
s 3137
= 7 3138
imp 3139 76
all 3140
imp 3141 76
* 1 3138
+ 3143 5
= 109 3144
imp 3145 76
all 3146
imp 3147 76
imp 3148 76
imp 3142 3149
imp 3150 76
imp 387 3122
imp 371 3152
imp 690 3153
imp 3111 3154
all 3155
all 3156
all 3157
all 3158
imp 3159 76
imp 3151 3160
imp 3161 76
imp 3162 76
imp 312 3163
imp 3164 76
imp 2908 740
all 3166
all 3167
all 3168
imp 86 3169
imp 3165 3170
imp 3136 3171
all 3172
all 3173
all 3174
all 3175
all 3176
all 3177
all 3178
all 3179
all 3180
spec 3181 636 762
spec 3091 587 3182
spec 2987 599 3183
spec 2868 592 3184
spec 2735 388 3185
spec 2605 333 3186
spec 2455 346 3187
spec 2285 339 3188
spec 2095 562 3189
spec 1927 257 3190
s 339
+ 3192 1
s 1312
* 3194 388
s 3195
= 3193 3196
imp 3197 76
all 3198
imp 3199 76
* 1 3196
+ 3201 339
= 592 3202
imp 3203 76
all 3204
imp 3205 76
imp 3206 76
imp 3200 3207
imp 3208 76
= 332 2301
imp 3210 76
all 3211
imp 3212 76
imp 3213 1682
all 3214
all 3215
all 3216
all 3217
imp 3218 76
imp 3209 3219
imp 3220 76
imp 3221 76
imp 1618 3222
imp 3223 76
s 1711
* 3225 592
s 3226
= 7 3227
imp 3228 76
all 3229
imp 3230 76
* 1 3227
+ 3232 5
= 599 3233
imp 3234 76
all 3235
imp 3236 76
imp 3237 76
imp 3231 3238
imp 3239 76
= 332 2463
imp 3241 76
all 3242
imp 3243 76
imp 3244 1786
all 3245
all 3246
all 3247
all 3248
imp 3249 76
imp 3240 3250
imp 3251 76
imp 3252 76
imp 1708 3253
imp 3254 76
imp 1726 1797
imp 3255 3256
imp 452 3257
s 1943
* 3259 599
s 3260
= 7 3261
imp 3262 76
all 3263
imp 3264 76
* 1 3261
+ 3266 5
= 587 3267
imp 3268 76
all 3269
imp 3270 76
imp 3271 76
imp 3265 3272
imp 3273 76
= 332 2606
imp 3275 76
all 3276
imp 3277 76
imp 3278 2018
all 3279
all 3280
all 3281
all 3282
imp 3283 76
imp 3274 3284
imp 3285 76
imp 3286 76
imp 1942 3287
imp 3288 76
imp 1958 2029
imp 3289 3290
imp 452 3291
all 3292
= 636 305
imp 3294 76
all 3295
imp 3296 76
imp 3297 76
imp 303 3298
imp 3299 76
s 2111
* 3301 94
s 3302
= 7 3303
imp 3304 76
all 3305
imp 3306 76
* 1 3303
+ 3308 5
= 636 3309
imp 3310 76
all 3311
imp 3312 76
imp 3313 76
imp 3307 3314
imp 3315 76
= 332 2736
imp 3317 76
all 3318
imp 3319 76
= 1417 364
imp 3321 76
all 3322
imp 3323 76
imp 3324 76
imp 361 3325
imp 3326 76
= 1417 380
imp 3328 76
all 3329
imp 3330 76
imp 3331 76
imp 378 3332
imp 3333 76
imp 3334 2183
imp 3327 3335
imp 2145 3336
imp 3320 3337
all 3338
all 3339
all 3340
all 3341
imp 3342 76
imp 3316 3343
imp 3344 76
imp 3345 76
imp 3300 3346
imp 3347 76
= 151 2206
imp 3349 76
all 3350
imp 3351 76
+ 2211 17
= 636 3353
imp 3354 76
all 3355
imp 3356 76
imp 3357 76
imp 3352 3358
imp 3359 76
imp 2130 3337
all 3361
all 3362
all 3363
all 3364
imp 3365 76
imp 3360 3366
imp 3367 76
imp 3368 76
imp 3300 3369
imp 3370 76
imp 3360 3371
imp 3348 3372
imp 452 3373
all 3374
all 3375
s 2301
* 3377 94
s 3378
= 7 3379
imp 3380 76
all 3381
imp 3382 76
* 1 3379
+ 3384 5
= 109 3385
imp 3386 76
all 3387
imp 3388 76
imp 3389 76
imp 3383 3390
imp 3391 76
= 332 2869
imp 3393 76
all 3394
imp 3395 76
imp 2335 2404
imp 3396 3397
all 3398
all 3399
all 3400
all 3401
imp 3402 76
imp 3392 3403
imp 3404 76
imp 3405 76
imp 312 3406
imp 3407 76
= 151 2389
imp 3409 76
all 3410
imp 3411 76
+ 2394 17
= 109 3413
imp 3414 76
all 3415
imp 3416 76
imp 3417 76
imp 3412 3418
imp 3419 76
imp 2320 3397
all 3421
all 3422
all 3423
all 3424
imp 3425 76
imp 3420 3426
imp 3427 76
imp 3428 76
imp 312 3429
imp 3430 76
imp 3420 3431
imp 3408 3432
imp 452 3433
all 3434
all 3435
all 3436
s 2463
* 3438 94
s 3439
= 7 3440
imp 3441 76
all 3442
imp 3443 76
* 1 3440
+ 3445 5
= 109 3446
imp 3447 76
all 3448
imp 3449 76
imp 3450 76
imp 3444 3451
imp 3452 76
= 332 2988
imp 3454 76
all 3455
imp 3456 76
= 2173 348
imp 3458 76
all 3459
imp 3460 76
imp 3461 76
imp 345 3462
imp 3463 76
imp 3464 2553
imp 3457 3465
all 3466
all 3467
all 3468
all 3469
imp 3470 76
imp 3453 3471
imp 3472 76
imp 3473 76
imp 312 3474
imp 3475 76
= 151 2538
imp 3477 76
all 3478
imp 3479 76
+ 2543 17
= 109 3481
imp 3482 76
all 3483
imp 3484 76
imp 3485 76
imp 3480 3486
imp 3487 76
imp 2482 3465
all 3489
all 3490
all 3491
all 3492
imp 3493 76
imp 3488 3494
imp 3495 76
imp 3496 76
imp 312 3497
imp 3498 76
imp 3488 3499
imp 3476 3500
imp 452 3501
all 3502
all 3503
all 3504
all 3505
s 2606
* 3507 94
s 3508
= 7 3509
imp 3510 76
all 3511
imp 3512 76
* 1 3509
+ 3514 5
= 109 3515
imp 3516 76
all 3517
imp 3518 76
imp 3519 76
imp 3513 3520
imp 3521 76
= 332 3092
imp 3523 76
all 3524
imp 3525 76
imp 355 2682
imp 3526 3527
all 3528
all 3529
all 3530
all 3531
imp 3532 76
imp 3522 3533
imp 3534 76
imp 3535 76
imp 312 3536
imp 3537 76
= 151 2667
imp 3539 76
all 3540
imp 3541 76
+ 2672 17
= 109 3543
imp 3544 76
all 3545
imp 3546 76
imp 3547 76
imp 3542 3548
imp 3549 76
imp 2625 3527
all 3551
all 3552
all 3553
all 3554
imp 3555 76
imp 3550 3556
imp 3557 76
imp 3558 76
imp 312 3559
imp 3560 76
imp 3550 3561
imp 3538 3562
imp 452 3563
all 3564
all 3565
all 3566
all 3567
all 3568
imp 355 2819
imp 338 3570
all 3571
all 3572
all 3573
all 3574
imp 3575 76
imp 330 3576
imp 3577 76
imp 3578 76
imp 312 3579
imp 3580 76
imp 431 3570
all 3582
all 3583
all 3584
all 3585
imp 3586 76
imp 427 3587
imp 3588 76
imp 3589 76
imp 312 3590
imp 3591 76
imp 427 3592
imp 3581 3593
imp 452 3594
all 3595
all 3596
all 3597
all 3598
all 3599
all 3600
spec 460 1311 762
spec 3601 1223 3602
spec 3569 636 3603
spec 3506 587 3604
spec 3437 388 3605
spec 3376 333 3606
spec 3293 562 3607
spec 3258 362 3608
mp 452 3609 762
mp 3224 3610 762
mp 1634 3611 762
mp 1693 3191 3612
* 3194 346
s 3614
= 1710 3615
imp 3616 76
all 3617
imp 3618 76
* 1 3615
+ 3620 362
= 333 3621
imp 3622 76
all 3623
imp 3624 76
imp 3625 76
imp 3619 3626
imp 3627 76
imp 3213 1592
all 3629
all 3630
all 3631
all 3632
imp 3633 76
imp 3628 3634
imp 3635 76
imp 3636 76
imp 1511 3637
imp 3638 76
* 3225 333
s 3640
= 7 3641
imp 3642 76
all 3643
imp 3644 76
* 1 3641
+ 3646 5
= 388 3647
imp 3648 76
all 3649
imp 3650 76
imp 3651 76
imp 3645 3652
imp 3653 76
imp 3244 1872
all 3655
all 3656
all 3657
all 3658
imp 3659 76
imp 3654 3660
imp 3661 76
imp 3662 76
imp 1812 3663
imp 3664 76
= 1619 1814
imp 3666 76
all 3667
imp 3668 76
+ 1819 313
= 388 3670
imp 3671 76
all 3672
imp 3673 76
imp 3674 76
imp 3669 3675
imp 3676 76
imp 3677 1878
imp 3678 76
imp 3679 76
imp 1812 3680
imp 3681 76
imp 3677 3682
imp 3665 3683
imp 452 3684
* 3259 388
s 3686
= 7 3687
imp 3688 76
all 3689
imp 3690 76
* 1 3687
+ 3692 5
= 592 3693
imp 3694 76
all 3695
imp 3696 76
imp 3697 76
imp 3691 3698
imp 3699 76
imp 3278 2047
all 3701
all 3702
all 3703
all 3704
imp 3705 76
imp 3700 3706
imp 3707 76
imp 3708 76
imp 1618 3709
imp 3710 76
= 151 2031
imp 3712 76
all 3713
imp 3714 76
+ 2036 17
= 592 3716
imp 3717 76
all 3718
imp 3719 76
imp 3720 76
imp 3715 3721
imp 3722 76
imp 3723 2053
imp 3724 76
imp 3725 76
imp 1618 3726
imp 3727 76
imp 3723 3728
imp 3711 3729
imp 452 3730
all 3731
= 599 3309
imp 3733 76
all 3734
imp 3735 76
imp 3736 76
imp 3307 3737
imp 3738 76
imp 3320 2236
all 3740
all 3741
all 3742
all 3743
imp 3744 76
imp 3739 3745
imp 3746 76
imp 3747 76
imp 2204 3748
imp 3749 76
= 599 3353
imp 3751 76
all 3752
imp 3753 76
imp 3754 76
imp 3352 3755
imp 3756 76
imp 3757 2242
imp 3758 76
imp 3759 76
imp 2204 3760
imp 3761 76
imp 3757 3762
imp 3750 3763
imp 452 3764
all 3765
all 3766
imp 3396 2405
all 3768
all 3769
all 3770
all 3771
imp 3772 76
imp 3392 3773
imp 3774 76
imp 3775 76
imp 312 3776
imp 3777 76
imp 3420 2411
imp 3779 76
imp 3780 76
imp 312 3781
imp 3782 76
imp 3420 3783
imp 3778 3784
imp 452 3785
all 3786
all 3787
all 3788
= 1773 348
imp 3790 76
all 3791
imp 3792 76
imp 3793 76
imp 345 3794
imp 3795 76
imp 3796 2553
imp 3457 3797
all 3798
all 3799
all 3800
all 3801
imp 3802 76
imp 3453 3803
imp 3804 76
imp 3805 76
imp 312 3806
imp 3807 76
imp 2482 3797
all 3809
all 3810
all 3811
all 3812
imp 3813 76
imp 3488 3814
imp 3815 76
imp 3816 76
imp 312 3817
imp 3818 76
imp 3488 3819
imp 3808 3820
imp 452 3821
all 3822
all 3823
all 3824
all 3825
spec 3569 599 3603
spec 3826 592 3827
spec 3789 346 3828
spec 3767 339 3829
spec 3732 257 3830
spec 3685 313 3831
mp 452 3832 762
mp 3639 3833 762
mp 1528 3834 762
mp 1603 3613 3835
mp 1496 3836 762
spec 1495 17 3837
spec 1455 5 3838
spec 1416 1 3839
= 95 1311
imp 3841 76
all 3842
imp 3843 76
= 110 5
imp 3845 76
all 3846
imp 3847 76
= 94 1
imp 3849 76
imp 3850 952
imp 3848 3851
spec 189 17 762
spec 3852 1223 3853
= 332 6
imp 3855 76
all 3856
imp 3857 76
imp 3858 3848
spec 463 17 762
spec 3859 1223 3860
mp 1316 3861 762
mp 3844 3854 3862
mp 1374 3863 762
mp 1378 3840 3864
mp 1331 3865 762
mp 1343 3866 762
mp 86 762 3867
intro 3868
= 257 1
= 1 5
* 1312 599
s 3872
= 332 3873
imp 3874 76
all 3875
imp 3876 76
* 1 3873
+ 3878 109
= 587 3879
imp 3880 76
all 3881
imp 3882 76
imp 3883 76
imp 3877 3884
imp 3885 76
= 7 3873
imp 3887 76
all 3888
imp 3889 76
+ 3878 5
= 587 3891
imp 3892 76
all 3893
imp 3894 76
imp 3895 76
imp 3890 3896
imp 3897 76
* 1711 587
s 3899
= 151 3900
imp 3901 76
all 3902
imp 3903 76
* 1 3900
+ 3905 17
= 636 3906
imp 3907 76
all 3908
imp 3909 76
imp 3910 76
imp 3904 3911
imp 3912 76
= 7 3900
imp 3914 76
all 3915
imp 3916 76
+ 3905 5
= 636 3918
imp 3919 76
all 3920
imp 3921 76
imp 3922 76
imp 3917 3923
imp 3924 76
imp 3925 86
imp 3913 3926
* 1943 636
s 3928
= 151 3929
imp 3930 76
all 3931
imp 3932 76
* 1 3929
+ 3934 17
= 1223 3935
imp 3936 76
all 3937
imp 3938 76
imp 3939 76
imp 3933 3940
imp 3941 76
= 7 3929
imp 3943 76
all 3944
imp 3945 76
+ 3934 5
= 1223 3947
imp 3948 76
all 3949
imp 3950 76
imp 3951 76
imp 3946 3952
imp 3953 76
imp 3954 86
imp 3942 3955
all 3956
= 151 1477
imp 3958 76
all 3959
imp 3960 76
+ 1482 17
= 1311 3962
imp 3963 76
all 3964
imp 3965 76
imp 3966 76
imp 3961 3967
imp 3968 76
imp 3969 1491
all 3970
all 3971
= 1379 529
imp 3973 76
all 3974
imp 3975 76
imp 3976 76
imp 527 3977
imp 3978 76
= 1379 541
imp 3980 76
all 3981
imp 3982 76
imp 3983 76
imp 540 3984
imp 3985 76
imp 3986 86
imp 3979 3987
all 3988
all 3989
all 3990
spec 554 599 762
spec 3991 592 3992
spec 3972 1223 3993
spec 3957 1 3994
spec 3927 94 3995
* 6 587
s 3997
= 151 3998
imp 3999 76
all 4000
imp 4001 76
* 1 3998
+ 4003 17
= 636 4004
imp 4005 76
all 4006
imp 4007 76
imp 4008 76
imp 4002 4009
imp 4010 76
subst 4011 17 1223 762 762
mp 3898 3996 4012
mp 3886 4013 762
refl 1
law 4015
subst 3871 1 94 4014 4016
subst 3870 94 1 4017 762
* 1312 636
s 4019
= 955 4020
imp 4021 76
all 4022
imp 4023 76
* 1 4020
+ 4025 257
= 1223 4026
imp 4027 76
all 4028
imp 4029 76
imp 4030 76
imp 4024 4031
imp 4032 76
= 151 4020
imp 4034 76
all 4035
imp 4036 76
+ 4025 17
= 1223 4038
imp 4039 76
all 4040
imp 4041 76
imp 4042 76
imp 4037 4043
imp 4044 76
* 1711 1223
s 4046
= 256 4047
imp 4048 76
all 4049
imp 4050 76
* 1 4047
+ 4052 94
= 1311 4053
imp 4054 76
all 4055
imp 4056 76
imp 4057 76
imp 4051 4058
imp 4059 76
= 7 4047
imp 4061 76
all 4062
imp 4063 76
+ 4052 5
= 1311 4065
imp 4066 76
all 4067
imp 4068 76
imp 4069 76
imp 4064 4070
imp 4071 76
imp 4072 279
imp 4060 4073
* 1943 1311
s 4075
= 151 4076
imp 4077 76
all 4078
imp 4079 76
* 1 4076
+ 4081 17
= 1379 4082
imp 4083 76
all 4084
imp 4085 76
imp 4086 76
imp 4080 4087
imp 4088 76
= 7 4076
imp 4090 76
all 4091
imp 4092 76
+ 4081 5
= 1379 4094
imp 4095 76
all 4096
imp 4097 76
imp 4098 76
imp 4093 4099
imp 4100 76
imp 4101 86
imp 4089 4102
all 4103
imp 1475 2086
all 4105
all 4106
= 1456 529
imp 4108 76
all 4109
imp 4110 76
imp 4111 76
imp 527 4112
imp 4113 76
= 1456 541
imp 4115 76
all 4116
imp 4117 76
imp 4118 76
imp 540 4119
imp 4120 76
imp 4121 86
imp 4114 4122
all 4123
all 4124
all 4125
spec 554 636 762
spec 4126 587 4127
spec 4107 1223 4128
spec 4104 5 4129
spec 4074 109 4130
* 6 1223
s 4132
= 256 4133
imp 4134 76
all 4135
imp 4136 76
* 1 4133
+ 4138 94
= 1311 4139
imp 4140 76
all 4141
imp 4142 76
imp 4143 76
imp 4137 4144
imp 4145 76
subst 4146 17 1223 762 762
mp 4045 4131 4147
mp 4033 4148 762
subst 279 109 1 4018 4149
mp 86 762 4150
intro 4151
mp 1374 3869 4152
intro 4153
dne 4154
intro 4155
intro 4156
intro 4157
gen 4158
gen 4159
gen 4160
intro 4161
mp 86 762 762
intro 4163
intro 4164
mp 1371 762 4165
intro 4166
dne 4167
mp 86 4162 4168
intro 4169
mp 1370 762 762
intro 4171
intro 4172
mp 1371 762 4173
intro 4174
dne 4175
mp 1370 4170 4176
intro 4177
= 1365 257
imp 4179 76
imp 1363 4180
imp 4181 76
= 1355 257
imp 4183 76
imp 1353 4184
imp 4185 76
= 256 1223
imp 4187 76
all 4188
imp 4189 76
* 636 109
+ 4191 17
= 4192 562
imp 4193 76
imp 4190 4194
imp 4195 76
= 7 1223
imp 4197 76
all 4198
imp 4199 76
* 636 94
+ 4201 1
= 4202 562
imp 4203 76
imp 4200 4204
imp 4205 76
= 109 94
imp 4207 280
imp 4208 76
imp 4206 4209
imp 4196 4210
imp 290 4211
= 332 1311
imp 4213 76
all 4214
imp 4215 76
* 1223 257
+ 4217 94
= 4218 313
imp 4219 76
imp 4216 4220
imp 4221 76
= 7 1311
imp 4223 76
all 4224
imp 4225 76
* 1223 5
+ 4227 1
= 4228 313
imp 4229 76
imp 4226 4230
imp 4231 76
= 257 5
imp 4233 3850
imp 4234 76
imp 4232 4235
imp 4222 4236
imp 290 4237
all 4238
= 256 1379
imp 4240 76
all 4241
imp 4242 76
* 1311 562
+ 4244 17
= 4245 362
imp 4246 76
imp 4243 4247
imp 4248 76
= 7 1379
imp 4250 76
all 4251
imp 4252 76
* 1311 5
+ 4254 1
= 4255 362
imp 4256 76
imp 4253 4257
imp 4258 76
= 562 5
imp 4260 280
imp 4261 76
imp 4259 4262
imp 4249 4263
imp 290 4264
all 4265
all 4266
= 256 1417
imp 4268 76
all 4269
imp 4270 76
* 1379 94
+ 4272 17
= 4273 339
imp 4274 76
imp 4271 4275
imp 4276 76
= 7 1417
imp 4278 76
all 4279
imp 4280 76
* 1379 5
+ 4282 1
= 4283 339
imp 4284 76
imp 4281 4285
imp 4286 76
imp 4287 282
imp 4277 4288
imp 290 4289
all 4290
all 4291
all 4292
= 263 346
imp 4294 76
imp 261 4295
imp 4296 76
= 273 346
imp 4298 76
imp 271 4299
imp 4300 76
imp 4301 282
imp 4297 4302
imp 290 4303
all 4304
all 4305
all 4306
all 4307
spec 296 257 762
spec 4308 587 4309
spec 4293 94 4310
spec 4267 5 4311
spec 4239 17 4312
spec 4212 1 4313
mp 290 4314 762
mp 1353 762 762
= 1 562
refl 257
law 4318
subst 4317 257 1355 762 4319
mp 4183 4316 4320
intro 4321
mp 4186 4315 4322
mp 1363 762 762
+ 4201 5
= 4325 1
subst 4317 257 109 762 4319
= 1 257
refl 109
law 4329
subst 4328 109 1365 762 4330
subst 4326 109 257 4327 4331
mp 4179 4324 4332
intro 4333
mp 4182 4323 4334
mp 1372 4178 4335
intro 4336
mp 1366 762 762
intro 4338
intro 4339
mp 1368 762 4340
intro 4341
dne 4342
mp 1366 4337 4343
intro 4344
intro 4324
intro 4346
mp 1368 762 4347
intro 4348
dne 4349
mp 1363 4345 4350
intro 4351
s 786
* 4353 313
s 4354
= 955 4355
imp 4356 76
all 4357
imp 4358 76
* 1 4355
+ 4360 257
= 362 4361
imp 4362 76
all 4363
imp 4364 76
imp 4365 76
imp 4359 4366
imp 4367 76
* 786 313
s 4369
= 256 4370
imp 4371 76
all 4372
imp 4373 76
* 1 4370
+ 4375 94
= 362 4376
imp 4377 76
all 4378
imp 4379 76
imp 4380 76
imp 4374 4381
imp 4382 76
+ 786 1
= 4384 786
imp 4385 76
all 4386
imp 4387 76
+ 1136 1
= 4389 1136
imp 4390 76
all 4391
imp 4392 76
* 1136 388
s 4394
= 151 4395
imp 4396 76
all 4397
imp 4398 76
* 1 4395
+ 4400 17
= 592 4401
imp 4402 76
all 4403
imp 4404 76
imp 4405 76
imp 4399 4406
imp 4407 76
* 1136 362
s 4409
= 332 4410
imp 4411 76
all 4412
imp 4413 76
* 1 4410
+ 4415 109
= 339 4416
imp 4417 76
all 4418
imp 4419 76
imp 4420 76
imp 4414 4421
imp 4422 76
s 1136
* 4424 362
s 4425
= 7 4426
imp 4427 76
all 4428
imp 4429 76
* 1 4426
+ 4431 5
= 339 4432
imp 4433 76
all 4434
imp 4435 76
imp 4436 76
imp 4430 4437
imp 4438 76
= 151 1223
imp 4440 76
all 4441
imp 4442 76
= 1 4325
imp 4444 76
imp 4443 4445
imp 4446 76
imp 4439 4447
imp 4423 4448
imp 4408 4449
imp 4393 4450
+ 1224 1
= 4452 1224
imp 4453 76
all 4454
imp 4455 76
* 1224 592
s 4457
= 256 4458
imp 4459 76
all 4460
imp 4461 76
* 1 4458
+ 4463 94
= 599 4464
imp 4465 76
all 4466
imp 4467 76
imp 4468 76
imp 4462 4469
imp 4470 76
* 1224 339
s 4472
= 151 4473
imp 4474 76
all 4475
imp 4476 76
* 1 4473
+ 4478 17
= 346 4479
imp 4480 76
all 4481
imp 4482 76
imp 4483 76
imp 4477 4484
imp 4485 76
s 1224
* 4487 339
s 4488
= 7 4489
imp 4490 76
all 4491
imp 4492 76
* 1 4489
+ 4494 5
= 346 4495
imp 4496 76
all 4497
imp 4498 76
imp 4499 76
imp 4493 4500
imp 4501 76
+ 4227 17
= 1 4503
imp 4504 76
imp 1378 4505
imp 4506 76
imp 4502 4507
imp 4486 4508
imp 4471 4509
imp 4456 4510
all 4511
+ 1312 1
= 4513 1312
imp 4514 76
all 4515
imp 4516 76
= 256 3873
imp 4518 76
all 4519
imp 4520 76
+ 3878 94
= 587 4522
imp 4523 76
all 4524
imp 4525 76
imp 4526 76
imp 4521 4527
imp 4528 76
= 151 1515
imp 4530 76
all 4531
imp 4532 76
+ 1520 17
= 333 4534
imp 4535 76
all 4536
imp 4537 76
imp 4538 76
imp 4533 4539
imp 4540 76
= 7 3615
imp 4542 76
all 4543
imp 4544 76
+ 3620 5
= 333 4546
imp 4547 76
all 4548
imp 4549 76
imp 4550 76
imp 4545 4551
imp 4552 76
+ 4254 17
= 1 4554
imp 4555 76
imp 4243 4556
imp 4557 76
imp 4553 4558
imp 4541 4559
imp 4529 4560
imp 4517 4561
all 4562
all 4563
= 332 1711
imp 4565 76
all 4566
imp 4567 76
= 256 1400
imp 4569 76
all 4570
imp 4571 76
+ 1405 94
= 636 4573
imp 4574 76
all 4575
imp 4576 76
imp 4577 76
imp 4572 4578
imp 4579 76
= 151 677
imp 4581 76
all 4582
imp 4583 76
+ 682 17
= 388 4585
imp 4586 76
all 4587
imp 4588 76
imp 4589 76
imp 4584 4590
imp 4591 76
* 372 333
s 4593
= 7 4594
imp 4595 76
all 4596
imp 4597 76
* 1 4594
+ 4599 5
= 388 4600
imp 4601 76
all 4602
imp 4603 76
imp 4604 76
imp 4598 4605
imp 4606 76
+ 4282 17
= 1 4608
imp 4609 76
imp 4271 4610
imp 4611 76
imp 4607 4612
imp 4592 4613
imp 4580 4614
imp 4568 4615
all 4616
all 4617
all 4618
spec 4619 599 762
spec 4564 1 4620
spec 4512 17 4621
spec 4451 109 4622
spec 79 828 762
mp 4388 4623 4624
mp 1276 4625 762
mp 4383 4626 762
mp 4368 4627 762
mp 1369 4352 4628
intro 4629
mp 1356 762 762
intro 4631
intro 4632
mp 1358 762 4633
intro 4634
dne 4635
mp 1356 4630 4636
intro 4637
intro 4316
intro 4639
mp 1358 762 4640
intro 4641
dne 4642
mp 1353 4638 4643
intro 4644
* 4353 339
s 4646
= 1513 4647
imp 4648 76
all 4649
imp 4650 76
* 1 4647
+ 4652 562
= 346 4653
imp 4654 76
all 4655
imp 4656 76
imp 4657 76
imp 4651 4658
imp 4659 76
* 786 339
s 4661
= 332 4662
imp 4663 76
all 4664
imp 4665 76
* 1 4662
+ 4667 109
= 346 4668
imp 4669 76
all 4670
imp 4671 76
imp 4672 76
imp 4666 4673
imp 4674 76
* 786 592
s 4676
= 151 4677
imp 4678 76
all 4679
imp 4680 76
* 1 4677
+ 4682 17
= 599 4683
imp 4684 76
all 4685
imp 4686 76
imp 4687 76
imp 4681 4688
imp 4689 76
* 1136 599
s 4691
= 256 4692
imp 4693 76
all 4694
imp 4695 76
* 1 4692
+ 4697 94
= 587 4698
imp 4699 76
all 4700
imp 4701 76
imp 4702 76
imp 4696 4703
imp 4704 76
* 1136 346
s 4706
= 955 4707
imp 4708 76
all 4709
imp 4710 76
* 1 4707
+ 4712 257
= 333 4713
imp 4714 76
all 4715
imp 4716 76
imp 4717 76
imp 4711 4718
imp 4719 76
* 4424 346
s 4721
= 7 4722
imp 4723 76
all 4724
imp 4725 76
* 1 4722
+ 4727 5
= 333 4728
imp 4729 76
all 4730
imp 4731 76
imp 4732 76
imp 4726 4733
imp 4734 76
= 1 4192
imp 4736 76
imp 4190 4737
imp 4738 76
imp 4735 4739
imp 4720 4740
imp 4705 4741
imp 4393 4742
* 1224 587
s 4744
= 332 4745
imp 4746 76
all 4747
imp 4748 76
* 1 4745
+ 4750 109
= 636 4751
imp 4752 76
all 4753
imp 4754 76
imp 4755 76
imp 4749 4756
imp 4757 76
* 1224 333
s 4759
= 151 4760
imp 4761 76
all 4762
imp 4763 76
* 1 4760
+ 4765 17
= 388 4766
imp 4767 76
all 4768
imp 4769 76
imp 4770 76
imp 4764 4771
imp 4772 76
* 4487 333
s 4774
= 7 4775
imp 4776 76
all 4777
imp 4778 76
* 1 4775
+ 4780 5
= 388 4781
imp 4782 76
all 4783
imp 4784 76
imp 4785 76
imp 4779 4786
imp 4787 76
+ 4227 94
= 1 4789
imp 4790 76
imp 4216 4791
imp 4792 76
imp 4788 4793
imp 4773 4794
imp 4758 4795
imp 4456 4796
all 4797
= 256 4020
imp 4799 76
all 4800
imp 4801 76
+ 4025 94
= 1223 4803
imp 4804 76
all 4805
imp 4806 76
imp 4807 76
imp 4802 4808
imp 4809 76
= 151 1621
imp 4811 76
all 4812
imp 4813 76
+ 1626 17
= 592 4815
imp 4816 76
all 4817
imp 4818 76
imp 4819 76
imp 4814 4820
imp 4821 76
= 7 3196
imp 4823 76
all 4824
imp 4825 76
+ 3201 5
= 592 4827
imp 4828 76
all 4829
imp 4830 76
imp 4831 76
imp 4826 4832
imp 4833 76
imp 4834 4558
imp 4822 4835
imp 4810 4836
imp 4517 4837
all 4838
all 4839
= 151 594
imp 4841 76
all 4842
imp 4843 76
+ 600 17
= 599 4845
imp 4846 76
all 4847
imp 4848 76
imp 4849 76
imp 4844 4850
imp 4851 76
* 372 592
s 4853
= 7 4854
imp 4855 76
all 4856
imp 4857 76
* 1 4854
+ 4859 5
= 599 4860
imp 4861 76
all 4862
imp 4863 76
imp 4864 76
imp 4858 4865
imp 4866 76
imp 4867 4612
imp 4852 4868
imp 1398 4869
imp 4568 4870
all 4871
all 4872
all 4873
spec 4874 599 762
spec 4840 5 4875
spec 4798 94 4876
spec 4743 257 4877
mp 4388 4878 4624
mp 4690 4879 762
mp 4675 4880 762
mp 4660 4881 762
mp 1359 4645 4882
mp 1349 762 4883
intro 4884
gen 4885
mp 1278 1310 4886
intro 4887
dne 4888
mp 1261 762 4889
intro 4890
gen 4891
mp 1190 1222 4892
intro 4893
dne 4894
mp 1173 762 4895
intro 4896
gen 4897
mp 1103 1135 4898
intro 4899
dne 4900
mp 1085 762 4901
intro 4902
gen 4903
mp 1013 1045 4904
intro 4905
dne 4906
intro 4907
mp 821 762 762
intro 4909
intro 4910
mp 823 762 4911
intro 4912
dne 4913
mp 821 4908 4914
intro 4915
mp 816 762 762
intro 4917
intro 4918
mp 823 762 4919
intro 4920
dne 4921
mp 816 4916 4922
intro 4923
mp 824 762 762
intro 4925
intro 4926
mp 826 762 4927
intro 4928
dne 4929
mp 824 4924 4930
intro 4931
mp 312 762 762
intro 4933
intro 4934
mp 826 762 4935
intro 4936
dne 4937
mp 312 4932 4938
intro 4939
mp 827 4940 762
intro 4941
mp 795 762 762
intro 4943
intro 4944
mp 797 762 4945
intro 4946
dne 4947
mp 795 4942 4948
intro 4949
mp 785 762 762
intro 4951
intro 4952
mp 797 762 4953
intro 4954
dne 4955
mp 785 4950 4956
intro 4957
mp 798 762 762
intro 4959
intro 4960
mp 800 762 4961
intro 4962
dne 4963
mp 798 4958 4964
intro 4965
mp 571 762 762
intro 4967
intro 4968
mp 800 762 4969
intro 4970
dne 4971
mp 571 4966 4972
intro 4973
mp 801 4974 762
intro 4975
intro 4976
intro 4977
gen 4978
gen 4979
gen 4980
gen 4981
gen 4982
gen 4983
gen 4984
gen 4985
gen 4986
gen 4987
intro 4988
gen 4989
mp 851 995 4990
intro 4991
intro 4992
gen 4993
mp 761 769 4994
intro 4995
* 523 1
+ 4997 5
= 4998 257
imp 4999 76
all 5000
imp 5001 76
imp 5002 76
imp 540 5003
imp 5004 76
+ 4997 17
= 5006 257
imp 5007 76
all 5008
imp 5009 76
imp 5010 76
imp 527 5011
imp 5012 76
* 331 257
s 5014
= 256 5015
imp 5016 76
all 5017
imp 5018 76
* 5015 1
+ 5020 94
= 5021 562
imp 5022 76
all 5023
imp 5024 76
imp 5025 76
imp 5019 5026
imp 5027 76
= 7 5015
imp 5029 76
all 5030
imp 5031 76
+ 5020 5
= 5033 562
imp 5034 76
all 5035
imp 5036 76
imp 5037 76
imp 5032 5038
imp 5039 76
imp 5040 279
imp 5028 5041
* 472 562
s 5043
= 151 5044
imp 5045 76
all 5046
imp 5047 76
* 5044 1
+ 5049 17
= 5050 313
imp 5051 76
all 5052
imp 5053 76
imp 5054 76
imp 5048 5055
imp 5056 76
= 7 5044
imp 5058 76
all 5059
imp 5060 76
+ 5049 5
= 5062 313
imp 5063 76
all 5064
imp 5065 76
imp 5066 76
imp 5061 5067
imp 5068 76
imp 5069 86
imp 5057 5070
all 5071
= 496 362
imp 5073 76
all 5074
imp 5075 76
imp 5076 76
imp 495 5077
imp 5078 76
= 208 362
imp 5080 76
all 5081
imp 5082 76
imp 5083 76
imp 206 5084
imp 5085 76
imp 5086 86
imp 5079 5087
all 5088
all 5089
spec 515 109 762
spec 5090 221 5091
spec 5072 5 5092
spec 5042 1 5093
* 1 5015
+ 5095 5
= 562 5096
imp 5097 76
all 5098
imp 5099 76
imp 5100 76
imp 5032 5101
imp 5102 76
imp 5103 5040
* 1105 1
+ 5105 5
= 5106 313
imp 5107 76
all 5108
imp 5109 76
imp 5110 76
imp 1109 5111
imp 5112 76
imp 1118 5113
all 5114
= 228 362
imp 5116 76
all 5117
imp 5118 76
imp 5119 76
imp 226 5120
imp 5121 76
imp 1128 5122
all 5123
all 5124
spec 520 109 762
spec 5125 94 5126
spec 5115 17 5127
spec 5104 5 5128
mp 536 5129 762
mp 5013 5094 5130
spec 5104 1 5128
mp 548 5132 762
mp 5005 5131 5133
intro 5134
intro 5135
gen 5136
gen 5137
gen 5138
gen 5139
gen 5140
mp 555 4996 5141
intro 5142
mp 226 762 762
intro 5144
intro 5145
mp 243 762 5146
intro 5147
dne 5148
mp 226 762 5149
mp 241 762 762
intro 5151
intro 5152
mp 243 762 5153
intro 5154
dne 5155
spec 5008 1 762
* 523 5
+ 5158 17
= 5159 1
subst 4328 109 237 762 4330
= 5159 42
= 4997 528
spec 59 222 762
spec 5163 1 5164
refl 228
law 5166
subst 5162 227 236 5165 5167
subst 5160 237 109 5161 5168
mp 229 5157 5169
intro 5170
mp 5010 762 5171
intro 5172
gen 5173
mp 240 5156 5174
intro 5175
dne 5176
mp 232 5150 5177
intro 5178
intro 5179
gen 5180
gen 5181
gen 5182
gen 5183
mp 521 5143 5184
intro 5185
imp 482 76
all 5187
+ 477 17
= 478 5189
+ 1 109
+ 1 94
= 5191 5192
imp 5193 4207
+ 1 257
= 5195 13
imp 5196 4233
all 5197
spec 46 94 762
spec 5198 17 5199
spec 5194 477 5200
* 472 17
+ 5202 109
= 5203 1
= 562 1
* 472 1
+ 5206 94
+ 5202 94
= 5207 5208
= 1 17
= 8 94
imp 5211 76
all 5212
imp 5213 76
imp 5214 279
imp 103 5215
spec 193 5 762
spec 5216 1 5217
= 256 472
imp 5219 76
all 5220
imp 5221 76
= 332 1512
imp 5223 76
all 5224
imp 5225 76
* 472 5
+ 5227 94
= 5228 562
+ 5206 109
= 5230 562
imp 5231 178
imp 5229 5232
imp 5226 5233
= 955 314
imp 5235 76
all 5236
imp 5237 76
* 1512 5
+ 5239 109
= 5240 313
* 1512 1
+ 5242 257
= 5243 313
imp 5244 178
imp 5241 5245
imp 5238 5246
all 5247
= 1513 1709
imp 5249 76
all 5250
imp 5251 76
* 314 5
+ 5253 257
= 5254 362
* 314 1
+ 5256 17
= 5257 362
imp 5258 178
imp 5255 5259
imp 5252 5260
all 5261
all 5262
= 332 3192
imp 5264 76
all 5265
imp 5266 76
* 1709 5
+ 5268 94
= 5269 339
* 1709 1
+ 5271 17
= 5272 339
imp 5273 178
imp 5270 5274
imp 5267 5275
all 5276
all 5277
all 5278
= 478 346
= 481 346
imp 5281 178
imp 5280 5282
imp 476 5283
all 5284
all 5285
all 5286
all 5287
spec 490 257 762
spec 5288 109 5289
spec 5279 17 5290
spec 5263 94 5291
spec 5248 1 5292
spec 5234 5 5293
mp 5222 5294 762
mp 482 5295 762
mp 479 5296 762
mp 90 5218 5297
= 955 1512
imp 5299 76
all 5300
imp 5301 76
= 5203 562
= 5207 562
imp 5304 5214
imp 5303 5305
imp 5302 5306
= 1513 314
imp 5308 76
all 5309
imp 5310 76
+ 5239 257
= 5312 313
+ 5242 109
= 5314 313
imp 5315 178
imp 5313 5316
imp 5311 5317
all 5318
= 1619 1709
imp 5320 76
all 5321
imp 5322 76
+ 5253 562
= 5324 362
imp 5325 5259
imp 5323 5326
all 5327
all 5328
spec 5279 94 5290
spec 5329 17 5330
spec 5319 5 5331
spec 5307 1 5332
mp 476 5333 762
mp 479 5334 762
mp 482 5335 762
mp 178 5298 5336
refl 5
law 5338
subst 5210 5 1 5337 5339
subst 3871 1 5 5340 4016
refl 5189
law 5342
subst 5209 5 1 5341 5343
= 1 5228
refl 481
law 5346
subst 5345 481 257 762 5347
subst 5205 481 5189 5344 5348
subst 5204 257 5189 5349 762
mp 5190 5201 5350
mp 1370 762 5351
intro 5352
gen 5353
mp 5188 762 5354
intro 5355
dne 5356
mp 37 762 5357
intro 5358
gen 5359
mp 499 762 5360
intro 5361
dne 5362
intro 5363
mp 507 762 762
intro 5365
intro 5366
mp 509 762 5367
intro 5368
dne 5369
mp 507 5364 5370
intro 5371
mp 206 762 762
intro 5373
intro 5374
mp 509 762 5375
intro 5376
dne 5377
mp 206 5372 5378
intro 5379
mp 510 5380 762
intro 5381
mp 500 762 762
intro 5383
intro 5384
mp 502 762 5385
intro 5386
dne 5387
mp 500 5382 5388
intro 5389
mp 495 762 762
intro 5391
intro 5392
mp 502 762 5393
intro 5394
dne 5395
mp 495 5390 5396
intro 5397
mp 503 5398 762
intro 5399
intro 5400
gen 5401
gen 5402
gen 5403
gen 5404
mp 516 5186 5405
intro 5406
s 5203
+ 5408 1
= 5409 5203
imp 5410 76
all 5411
imp 5412 76
spec 163 478 762
+ 5228 1
= 5415 5203
imp 5416 76
all 5417
imp 5418 76
= 5409 5228
imp 5420 76
all 5421
imp 5422 76
* 1512 94
+ 5424 257
s 5425
+ 5426 1
* 1512 17
+ 5428 109
= 5427 5429
imp 5430 76
all 5431
imp 5432 76
+ 5429 1
= 5434 5
imp 5435 76
all 5436
imp 5437 76
= 5427 5
imp 5439 76
all 5440
imp 5441 76
imp 5438 5442
imp 5433 5443
* 314 109
+ 5445 562
s 5446
+ 5447 1
= 5448 17
imp 5449 76
all 5450
imp 5451 76
= 5448 5
imp 5453 76
all 5454
imp 5455 76
imp 90 5456
imp 5452 5457
all 5458
s 478
spec 107 5460 762
spec 5459 481 5461
spec 5444 478 5462
+ 5202 472
+ 5464 1
= 5465 5228
imp 5466 76
all 5467
imp 5468 76
= 5409 5464
imp 5470 76
all 5471
imp 5472 76
+ 5424 1512
= 5427 5474
imp 5475 76
all 5476
imp 5477 76
+ 5474 1
= 5479 5
imp 5480 76
all 5481
imp 5482 76
imp 5483 5442
imp 5478 5484
+ 477 331
spec 5459 5486 5461
spec 5485 481 5487
+ 5202 331
+ 5489 1
= 5490 5464
imp 5491 76
all 5492
imp 5493 76
= 5409 5489
imp 5495 76
all 5496
imp 5497 76
+ 5424 472
= 5427 5499
imp 5500 76
all 5501
imp 5502 76
+ 5499 1
= 5504 5
imp 5505 76
all 5506
imp 5507 76
imp 5508 5442
imp 5503 5509
+ 477 202
spec 5459 5511 5461
spec 5510 5486 5512
= 5460 5511
= 5408 1
imp 5515 5442
spec 92 5460 762
spec 5516 5511 5517
= 1 5489
addS 477 94
law 5520
refl 5511
law 5522
subst 5519 5511 5460 5521 5523
mp 5514 5518 5524
mp 5498 5513 5525
+ 5202 1
= 5527 5202
imp 5528 76
all 5529
imp 5530 76
+ 5424 1
= 5532 5424
imp 5533 76
all 5534
imp 5535 76
+ 5424 5
= 5504 5537
imp 5538 76
all 5539
imp 5540 76
imp 963 5541
imp 5536 5542
+ 5445 1
= 5544 5445
imp 5545 76
all 5546
imp 5547 76
+ 5445 17
+ 5549 1
+ 5445 5
= 5550 5551
imp 5552 76
all 5553
imp 5554 76
imp 90 5555
imp 5548 5556
all 5557
* 1709 257
+ 5559 1
= 5560 94
imp 5561 76
all 5562
imp 5563 76
+ 5559 17
+ 5565 1
= 5566 117
imp 5567 76
all 5568
imp 5569 76
imp 90 5570
imp 5564 5571
all 5572
all 5573
spec 126 477 762
spec 5574 477 5575
spec 5558 202 5576
spec 5543 331 5577
spec 79 477 762
mp 5531 5578 5579
mp 476 5580 762
mp 5494 5526 5581
mp 5473 5488 5582
+ 5227 1
= 5584 5228
imp 5585 76
all 5586
imp 5587 76
= 5465 5227
imp 5589 76
all 5590
imp 5591 76
= 5479 5428
imp 5593 76
all 5594
imp 5595 76
+ 5428 1
= 5597 5
imp 5598 76
all 5599
imp 5600 76
imp 5601 5483
imp 5596 5602
+ 5445 314
+ 5604 1
= 5605 17
imp 5606 76
all 5607
imp 5608 76
= 5605 5
imp 5610 76
all 5611
imp 5612 76
imp 90 5613
imp 5609 5614
all 5615
spec 107 5486 762
spec 5616 480 5617
spec 5603 481 5618
* 472 150
+ 5620 1
= 5621 5227
imp 5622 76
all 5623
imp 5624 76
= 5465 5620
imp 5626 76
all 5627
imp 5628 76
* 1512 202
= 5479 5630
imp 5631 76
all 5632
imp 5633 76
+ 5630 1
= 5635 5
imp 5636 76
all 5637
imp 5638 76
imp 5639 5483
imp 5634 5640
* 331 6
spec 5616 5642 5617
spec 5641 480 5643
= 5486 5642
= 5464 1
imp 5646 5483
spec 92 5486 762
spec 5647 5642 5648
= 1 5620
mulS 331 5
law 5651
refl 5642
law 5653
subst 5650 5642 5486 5652 5654
mp 5645 5649 5655
mp 5629 5644 5656
= 955 472
imp 5658 76
all 5659
imp 5660 76
= 1513 1512
imp 5662 76
all 5663
imp 5664 76
= 256 5
imp 5666 76
all 5667
imp 5668 76
= 5635 5239
imp 5670 76
all 5671
imp 5672 76
imp 5669 5673
imp 5665 5674
= 1619 314
imp 5676 76
all 5677
imp 5678 76
* 314 17
+ 5680 1
= 5681 5253
imp 5682 76
all 5683
imp 5684 76
imp 90 5685
imp 5679 5686
all 5687
= 1710 94
imp 5689 76
all 5690
imp 5691 76
* 1709 17
+ 5693 1
= 5694 130
imp 5695 76
all 5696
imp 5697 76
imp 90 5698
imp 5692 5699
all 5700
all 5701
spec 139 331 762
spec 5702 331 5703
spec 5688 6 5704
spec 5675 1 5705
spec 79 331 762
mp 5661 5706 5707
mp 186 5708 762
mp 5625 5657 5709
mp 5592 5619 5710
= 481 481
spec 5586 17 762
mp 5712 5713 5347
intro 5714
mp 5588 5711 5715
mp 5469 5583 5716
mp 5423 5463 5717
= 481 478
= 5228 1
imp 5720 5438
spec 92 481 762
spec 5721 478 5722
= 1 5203
refl 478
law 5725
subst 5724 478 257 762 5726
subst 5720 257 478 5727 762
mp 5719 5723 5728
mp 5419 5718 5729
mp 5413 5414 5730
intro 5731
imp 178 76
spec 470 1 762
spec 469 5 5734
mp 5733 5735 762
mp 186 5732 5736
intro 5737
dne 5738
intro 5739
intro 5740
intro 5741
gen 5742
gen 5743
gen 5744
gen 5745
gen 5746
gen 5747
mp 491 5407 5748
intro 5749
imp 3871 76
spec 189 1 762
spec 188 5 5752
imp 103 76
imp 5754 5214
spec 180 5 762
spec 5755 1 5756
mp 174 5757 762
mp 178 5753 5758
imp 279 103
spec 92 5 762
spec 5760 1 5761
subst 3871 1 5 762 4016
mp 86 5762 5763
mp 90 762 5764
intro 5765
mp 5751 5759 5766
intro 5767
gen 5768
gen 5769
mp 471 5750 5770
intro 5771
+ 17 195
+ 5773 1
+ 5 195
= 5774 5775
imp 5776 76
all 5777
imp 5778 76
+ 109 5
+ 5780 1
= 5781 18
imp 5782 76
all 5783
imp 5784 76
= 110 17
imp 5786 76
all 5787
imp 5788 76
imp 5785 5789
all 5790
spec 148 5 762
spec 5791 1 5792
spec 146 195 5793
= 151 5775
imp 5795 76
all 5796
imp 5797 76
= 5774 150
imp 5799 76
all 5800
imp 5801 76
+ 94 195
+ 5803 1
= 5804 202
imp 5805 76
all 5806
imp 5807 76
= 5804 5
imp 5809 76
all 5810
imp 5811 76
imp 5669 5812
imp 5808 5813
+ 1 195
+ 109 195
+ 5816 1
= 5817 17
imp 5818 76
all 5819
imp 5820 76
= 5817 5
imp 5822 76
all 5823
imp 5824 76
imp 90 5825
imp 5821 5826
all 5827
spec 107 5775 762
spec 5828 6 5829
spec 5814 5815 5830
= 5775 6
= 5773 1
imp 5833 5812
spec 92 5775 762
spec 5834 6 5835
+ 195 5
= 1 150
= 150 1
= 25 42
spec 15 5 762
spec 5840 195 5841
= 1 5773
+ 5 0
s 5844
+ 17 0
s 5846
= 5847 167
add0 5
law 5849
refl 5845
law 5851
subst 5848 5844 5 5850 5852
addS 5 0
law 5854
subst 5833 5845 6 5853 5855
refl 5775
law 5857
subst 5843 5775 6 5856 5858
subst 5839 5775 5837 5842 5859
refl 6
law 5861
subst 5838 6 5837 5860 5862
subst 5833 5837 6 5863 5842
mp 5832 5836 5864
mp 5802 5831 5865
= 7 5775
imp 5867 76
all 5868
imp 5869 76
= 256 150
imp 5871 76
all 5872
imp 5873 76
imp 186 5669
imp 5874 5875
= 332 17
imp 5877 76
all 5878
imp 5879 76
imp 90 952
imp 5880 5881
all 5882
spec 107 6 762
spec 5883 167 5884
spec 5876 5815 5885
mp 155 5886 762
= 167 5815
= 6 1
imp 5889 186
spec 92 167 762
spec 5890 5815 5891
= 1 5775
spec 15 1 762
spec 14 195 5894
refl 5815
law 5896
subst 5893 5815 196 5895 5897
= 5775 1
+ 1 0
s 5900
= 5845 167
add0 1
law 5903
refl 5901
law 5905
subst 5902 5900 1 5904 5906
addS 1 0
law 5908
subst 5899 5901 167 5907 5909
subst 5893 5815 167 5910 5897
subst 5889 5815 196 5895 5911
subst 5889 196 5815 5898 5912
mp 5888 5892 5913
mp 5870 5887 5914
mp 5798 5866 5915
mp 5779 5794 5916
intro 5917
gen 5918
gen 5919
mp 464 5772 5920
intro 5921
* 195 109
s 5923
= 196 5924
imp 5925 76
all 5926
imp 5927 76
* 1 5924
+ 5929 0
= 257 5930
imp 5931 76
all 5932
imp 5933 76
imp 5934 76
imp 5928 5935
imp 5936 76
s 1709
* 5938 109
s 5939
= 7 5940
imp 5941 76
all 5942
imp 5943 76
* 1 5940
+ 5945 5
= 257 5946
imp 5947 76
all 5948
imp 5949 76
imp 5950 76
imp 5944 5951
imp 5952 76
= 332 996
imp 5954 76
all 5955
imp 5956 76
* 331 346
s 5958
= 256 5959
imp 5960 76
all 5961
imp 5962 76
* 1 5959
+ 5964 94
= 333 5965
imp 5966 76
all 5967
imp 5968 76
imp 5969 76
imp 5963 5970
imp 5971 76
* 331 362
s 5973
= 151 5974
imp 5975 76
all 5976
imp 5977 76
* 1 5974
+ 5979 17
= 339 5980
imp 5981 76
all 5982
imp 5983 76
imp 5984 76
imp 5978 5985
imp 5986 76
* 372 362
s 5988
= 7 5989
imp 5990 76
all 5991
imp 5992 76
* 1 5989
+ 5994 5
= 339 5995
imp 5996 76
all 5997
imp 5998 76
imp 5999 76
imp 5993 6000
imp 6001 76
= 256 592
imp 6003 76
all 6004
imp 6005 76
* 388 5
+ 6007 17
= 1 6008
imp 6009 76
imp 6006 6010
imp 6011 76
imp 6002 6012
imp 5987 6013
imp 5972 6014
imp 5957 6015
all 6016
all 6017
all 6018
all 6019
imp 6020 76
imp 5953 6021
imp 6022 76
imp 6023 76
imp 5937 6024
imp 6025 76
* 1709 109
s 6027
= 256 6028
imp 6029 76
all 6030
imp 6031 76
* 1 6028
+ 6033 94
= 257 6034
imp 6035 76
all 6036
imp 6037 76
imp 6038 76
imp 6032 6039
imp 6040 76
= 332 388
imp 6042 76
all 6043
imp 6044 76
imp 6045 6015
all 6046
all 6047
all 6048
all 6049
imp 6050 76
imp 6041 6051
imp 6052 76
imp 6053 76
imp 5937 6054
imp 6055 76
imp 6041 6056
imp 6026 6057
s 3192
* 6059 257
s 6060
= 7 6061
imp 6062 76
all 6063
imp 6064 76
* 1 6061
+ 6066 5
= 562 6067
imp 6068 76
all 6069
imp 6070 76
imp 6071 76
imp 6065 6072
imp 6073 76
= 332 1086
imp 6075 76
all 6076
imp 6077 76
* 592 5
+ 6079 17
= 1 6080
imp 6081 76
imp 708 6082
imp 6083 76
imp 635 6084
imp 620 6085
imp 690 6086
imp 6078 6087
all 6088
all 6089
all 6090
all 6091
imp 6092 76
imp 6074 6093
imp 6094 76
imp 6095 76
imp 571 6096
imp 6097 76
* 3192 257
s 6099
= 151 6100
imp 6101 76
all 6102
imp 6103 76
* 1 6100
+ 6105 17
= 562 6106
imp 6107 76
all 6108
imp 6109 76
imp 6110 76
imp 6104 6111
imp 6112 76
= 332 592
imp 6114 76
all 6115
imp 6116 76
imp 6117 6087
all 6118
all 6119
all 6120
all 6121
imp 6122 76
imp 6113 6123
imp 6124 76
imp 6125 76
imp 571 6126
imp 6127 76
imp 6113 6128
imp 6098 6129
all 6130
= 313 305
imp 6132 76
all 6133
imp 6134 76
imp 6135 76
imp 303 6136
imp 6137 76
s 346
s 6139
* 6140 94
s 6141
= 7 6142
imp 6143 76
all 6144
imp 6145 76
* 1 6142
+ 6147 5
= 313 6148
imp 6149 76
all 6150
imp 6151 76
imp 6152 76
imp 6146 6153
imp 6154 76
= 332 828
imp 6156 76
all 6157
imp 6158 76
* 331 388
s 6160
= 256 6161
imp 6162 76
all 6163
imp 6164 76
* 1 6161
+ 6166 94
= 592 6167
imp 6168 76
all 6169
imp 6170 76
imp 6171 76
imp 6165 6172
imp 6173 76
= 333 364
imp 6175 76
all 6176
imp 6177 76
imp 6178 76
imp 361 6179
imp 6180 76
= 333 380
imp 6182 76
all 6183
imp 6184 76
imp 6185 76
imp 378 6186
imp 6187 76
imp 6188 877
imp 6181 6189
imp 6174 6190
imp 6159 6191
all 6192
all 6193
all 6194
all 6195
imp 6196 76
imp 6155 6197
imp 6198 76
imp 6199 76
imp 6138 6200
imp 6201 76
* 6139 94
s 6203
= 151 6204
imp 6205 76
all 6206
imp 6207 76
* 1 6204
+ 6209 17
= 313 6210
imp 6211 76
all 6212
imp 6213 76
imp 6214 76
imp 6208 6215
imp 6216 76
= 332 599
imp 6218 76
all 6219
imp 6220 76
imp 6221 6191
all 6222
all 6223
all 6224
all 6225
imp 6226 76
imp 6217 6227
imp 6228 76
imp 6229 76
imp 6138 6230
imp 6231 76
imp 6217 6232
imp 6202 6233
all 6234
all 6235
imp 608 692
imp 790 6237
all 6238
all 6239
all 6240
all 6241
imp 6242 76
imp 816 6243
imp 6244 76
imp 6245 76
imp 312 6246
imp 6247 76
= 151 662
imp 6249 76
all 6250
imp 6251 76
+ 667 17
= 109 6253
imp 6254 76
all 6255
imp 6256 76
imp 6257 76
imp 6252 6258
imp 6259 76
imp 591 6237
all 6261
all 6262
all 6263
all 6264
imp 6265 76
imp 6260 6266
imp 6267 76
imp 6268 76
imp 312 6269
imp 6270 76
imp 6260 6271
imp 6248 6272
all 6273
all 6274
all 6275
s 996
* 6277 94
s 6278
= 7 6279
imp 6280 76
all 6281
imp 6282 76
* 1 6279
+ 6284 5
= 109 6285
imp 6286 76
all 6287
imp 6288 76
imp 6289 76
imp 6283 6290
imp 6291 76
= 332 1136
imp 6293 76
all 6294
imp 6295 76
= 587 348
imp 6297 76
all 6298
imp 6299 76
imp 6300 76
imp 345 6301
imp 6302 76
* 636 5
+ 6304 17
= 1 6305
imp 6306 76
imp 4190 6307
imp 6308 76
imp 387 6309
imp 371 6310
imp 6303 6311
imp 6296 6312
all 6313
all 6314
all 6315
all 6316
imp 6317 76
imp 6292 6318
imp 6319 76
imp 6320 76
imp 312 6321
imp 6322 76
* 996 94
s 6324
= 151 6325
imp 6326 76
all 6327
imp 6328 76
* 1 6325
+ 6330 17
= 109 6331
imp 6332 76
all 6333
imp 6334 76
imp 6335 76
imp 6329 6336
imp 6337 76
= 332 636
imp 6339 76
all 6340
imp 6341 76
imp 6342 6312
all 6343
all 6344
all 6345
all 6346
imp 6347 76
imp 6338 6348
imp 6349 76
imp 6350 76
imp 312 6351
imp 6352 76
imp 6338 6353
imp 6323 6354
all 6355
all 6356
all 6357
all 6358
s 1086
* 6360 94
s 6361
= 7 6362
imp 6363 76
all 6364
imp 6365 76
* 1 6362
+ 6367 5
= 109 6368
imp 6369 76
all 6370
imp 6371 76
imp 6372 76
imp 6366 6373
imp 6374 76
= 332 1224
imp 6376 76
all 6377
imp 6378 76
imp 387 4507
imp 371 6380
imp 355 6381
imp 6379 6382
all 6383
all 6384
all 6385
all 6386
imp 6387 76
imp 6375 6388
imp 6389 76
imp 6390 76
imp 312 6391
imp 6392 76
* 1086 94
s 6394
= 151 6395
imp 6396 76
all 6397
imp 6398 76
* 1 6395
+ 6400 17
= 109 6401
imp 6402 76
all 6403
imp 6404 76
imp 6405 76
imp 6399 6406
imp 6407 76
= 332 1223
imp 6409 76
all 6410
imp 6411 76
imp 6412 6382
all 6413
all 6414
all 6415
all 6416
imp 6417 76
imp 6408 6418
imp 6419 76
imp 6420 76
imp 312 6421
imp 6422 76
imp 6408 6423
imp 6393 6424
all 6425
all 6426
all 6427
all 6428
all 6429
imp 387 4558
imp 371 6431
imp 355 6432
imp 338 6433
all 6434
all 6435
all 6436
all 6437
imp 6438 76
imp 330 6439
imp 6440 76
imp 6441 76
imp 312 6442
imp 6443 76
imp 431 6433
all 6445
all 6446
all 6447
all 6448
imp 6449 76
imp 427 6450
imp 6451 76
imp 6452 76
imp 312 6453
imp 6454 76
imp 427 6455
imp 6444 6456
all 6457
all 6458
all 6459
all 6460
all 6461
all 6462
spec 451 313 762
spec 6463 562 6464
spec 6430 257 6465
spec 6359 109 6466
spec 6276 94 6467
spec 6236 17 6468
spec 6131 5 6469
spec 6058 1 6470
intro 6471
gen 6472
gen 6473
gen 6474
gen 6475
gen 6476
gen 6477
gen 6478
gen 6479
mp 461 5922 6480
intro 6481
= 332 562
imp 6483 76
all 6484
imp 6485 76
* 257 109
+ 6487 94
= 6488 562
imp 6489 76
imp 6486 6490
imp 6491 76
= 7 562
imp 6493 76
all 6494
imp 6495 76
* 257 17
+ 6497 1
= 6498 562
imp 6499 76
imp 6496 6500
imp 6501 76
= 109 17
imp 6503 3850
imp 6504 76
imp 6502 6505
imp 6492 6506
= 955 313
imp 6508 76
all 6509
imp 6510 76
* 562 257
+ 6512 109
= 6513 313
imp 6514 76
imp 6511 6515
imp 6516 76
= 7 313
imp 6518 76
all 6519
imp 6520 76
* 562 5
+ 6522 1
= 6523 313
imp 6524 76
imp 6521 6525
imp 6526 76
= 109 1
imp 6528 76
imp 4233 6529
imp 6530 76
imp 6527 6531
imp 6517 6532
all 6533
= 256 362
imp 6535 76
all 6536
imp 6537 76
* 313 562
+ 6539 17
= 6540 362
imp 6541 76
imp 6538 6542
imp 6543 76
= 7 362
imp 6545 76
all 6546
imp 6547 76
* 313 5
+ 6549 1
= 6550 362
imp 6551 76
imp 6548 6552
imp 6553 76
imp 6554 4262
imp 6544 6555
all 6556
all 6557
= 256 339
imp 6559 76
all 6560
imp 6561 76
* 362 94
+ 6563 17
= 6564 339
imp 6565 76
imp 6562 6566
imp 6567 76
= 7 339
imp 6569 76
all 6570
imp 6571 76
* 362 5
+ 6573 1
= 6574 339
imp 6575 76
imp 6572 6576
imp 6577 76
imp 6578 282
imp 6568 6579
all 6580
all 6581
all 6582
all 4303
all 6584
all 6585
all 6586
spec 289 257 762
spec 6587 109 6588
spec 6583 94 6589
spec 6558 17 6590
spec 6534 5 6591
spec 6507 1 6592
intro 6593
gen 6594
gen 6595
gen 6596
gen 6597
gen 6598
gen 6599
mp 297 6482 6600
intro 6601
imp 235 76
all 6603
= 4998 17
imp 6605 76
all 6606
imp 6607 76
imp 6608 76
imp 540 6609
imp 6610 76
imp 6611 76
all 6612
imp 6613 76
* 167 5
spec 219 6615 762
spec 6614 17 6616
imp 548 76
all 6618
imp 6619 76
spec 6618 1 762
imp 5005 548
* 150 257
s 6623
= 7 6624
imp 6625 76
all 6626
imp 6627 76
* 6624 1
+ 6629 5
= 6630 562
imp 6631 76
all 6632
imp 6633 76
imp 6634 76
imp 6628 6635
imp 6636 76
* 1 6624
+ 6638 5
= 562 6639
imp 6640 76
all 6641
imp 6642 76
imp 6643 76
imp 6628 6644
imp 6645 76
imp 6637 6646
all 6647
= 228 313
imp 6649 76
all 6650
imp 6651 76
imp 6652 76
imp 226 6653
imp 6654 76
= 313 237
imp 6656 76
all 6657
imp 6658 76
imp 6659 76
imp 226 6660
imp 6661 76
imp 6655 6662
all 6663
all 6664
spec 248 94 762
spec 6665 17 6666
spec 6648 5 6667
spec 6622 1 6668
mp 235 6669 762
mp 244 6621 6670
intro 6671
mp 6620 762 6672
intro 6673
gen 6674
mp 6604 6617 6675
intro 6676
dne 6677
gen 6678
gen 6679
gen 6680
mp 255 6602 6681
intro 6682
mp 234 762 5146
intro 6684
dne 6685
mp 226 762 6686
mp 232 762 762
intro 6688
intro 6689
mp 234 762 6690
intro 6691
dne 6692
spec 531 1 762
= 1 5159
subst 6695 228 109 762 5167
subst 3870 228 237 5168 6696
mp 238 6694 6697
intro 6698
mp 533 762 6699
intro 6700
gen 6701
mp 231 6693 6702
intro 6703
dne 6704
mp 241 6687 6705
intro 6706
intro 6707
gen 6708
gen 6709
gen 6710
gen 6711
mp 249 6683 6712
intro 6713
= 208 150
imp 6715 76
all 6716
imp 6717 76
imp 6718 76
imp 206 6719
imp 6720 76
imp 6721 76
all 6722
imp 6723 76
imp 218 6724
all 6725
= 7 150
imp 6727 76
all 6728
imp 6729 76
* 150 1
+ 6731 5
= 6732 0
imp 6733 76
all 6734
imp 6735 76
imp 6736 76
imp 6730 6737
imp 6738 76
imp 6739 76
all 6740
imp 6741 76
ind 218
+ 51 0
= 6744 0
imp 6745 76
all 6746
imp 6747 76
imp 6748 76
imp 200 6749
imp 6750 76
spec 6740 0 762
spec 200 1 762
mp 200 762 6753
* 167 0
+ 6755 0
= 6756 0
spec 6746 0 762
* 6 0
+ 6759 0
= 6760 1
mul0 167
law 6762
add0 6755
law 6764
subst 6761 6755 0 6763 6765
mp 6757 6758 6766
intro 6767
mp 6748 6754 6768
intro 6769
mp 6751 6752 6770
intro 6771
mp 6742 6743 6772
= 7 331
imp 6774 76
all 6775
imp 6776 76
+ 480 5
= 6778 202
imp 6779 76
all 6780
imp 6781 76
imp 6782 76
imp 6777 6783
imp 6784 76
imp 6785 76
all 6786
imp 6787 76
mp 212 762 762
intro 6789
intro 6790
mp 214 762 6791
intro 6792
dne 6793
= 7 472
imp 6795 76
all 6796
imp 6797 76
+ 5206 5
= 6799 331
imp 6800 76
all 6801
imp 6802 76
imp 6803 76
imp 6798 6804
imp 6805 76
imp 6806 76
all 6807
imp 6808 76
= 6 202
imp 6810 76
s 150
+ 6812 1
= 6813 331
imp 6814 76
all 6815
imp 6816 76
+ 480 150
= 6818 202
imp 6819 76
all 6820
imp 6821 76
imp 6822 76
imp 6817 6823
imp 6824 76
spec 6807 6 762
= 151 331
imp 6827 76
all 6828
imp 6829 76
imp 5839 76
s 202
+ 6832 1
= 6833 5
imp 6834 76
all 6835
imp 6836 76
imp 6831 6837
imp 5669 6838
spec 189 6 762
spec 6839 202 6840
mp 6830 6841 762
mp 6811 6842 762
mp 6817 762 6843
+ 207 6
= 6845 150
spec 6820 1 762
+ 477 150
= 6848 1
s 208
s 5189
= 6851 167
refl 6850
law 6853
subst 6852 208 17 762 6854
addS 207 5
law 6856
subst 6849 6850 150 6855 6857
mp 6846 6847 6858
intro 6859
mp 6822 6844 6860
intro 6861
mp 6825 6826 6862
intro 6863
mp 6809 762 6864
intro 6865
= 196 331
imp 6867 76
all 6868
imp 6869 76
+ 480 0
= 6871 202
imp 6872 76
all 6873
imp 6874 76
imp 6875 76
imp 6870 6876
imp 6877 76
spec 6807 0 762
spec 200 94 762
mp 6870 762 6880
* 202 167
+ 6882 0
= 6883 150
spec 6873 167 762
+ 5642 0
= 6886 1
+ 207 202
= 5486 1
+ 57 1
+ 57 150
= 6890 6891
= 1 331
subst 5838 6 202 762 5862
refl 202
law 6895
subst 6893 202 6 6894 6896
+ 51 6
refl 6898
law 6899
subst 6892 6 202 6897 6900
subst 6889 6845 150 6858 6901
mulS 202 1
law 6903
add0 6882
law 6905
subst 6887 6882 6888 6904 6906
subst 6887 6888 150 6902 6907
mp 6884 6885 6908
intro 6909
mp 6875 6881 6910
intro 6911
mp 6878 6879 6912
intro 6913
mp 6809 762 6914
intro 6915
mp 6811 6866 6916
intro 6917
dne 6918
mp 6809 762 6919
intro 6920
gen 6921
mp 211 6794 6922
intro 6923
dne 6924
intro 6925
mp 214 762 5375
intro 6927
dne 6928
mp 206 6926 6929
mp 6788 762 6930
intro 6931
gen 6932
mp 217 762 6933
intro 6934
dne 6935
intro 6936
gen 6937
mp 6726 6773 6938
gen 6939
mp 220 6714 6940
intro 6941
imp 84 200
spec 157 0 762
spec 6943 1 6944
spec 84 1 762
mp 84 6945 6946
gen 6947
mp 201 6942 6948
intro 6949
= 151 17
imp 6951 76
all 6952
imp 6953 76
spec 163 5 762
= 256 17
imp 6956 76
all 6957
imp 6958 76
imp 90 5669
imp 6959 6960
spec 5883 1 5884
spec 6961 5 6962
imp 280 5669
imp 103 6964
spec 189 5 762
spec 6965 1 6966
mp 90 6967 762
mp 182 6968 762
mp 186 6963 6969
mp 178 6970 762
mp 6954 6955 6971
intro 6972
dne 6973
intro 6974
intro 6975
gen 6976
gen 6977
mp 194 6950 6978
intro 6979
spec 172 1 762
mp 166 6981 762
= 332 94
imp 6983 76
all 6984
imp 6985 76
spec 6984 1 762
+ 331 5
= 6988 1
= 1 94
= 1 115
refl 117
law 6992
subst 6991 117 17 762 6993
refl 17
law 6995
subst 6990 17 117 6994 6996
= 6988 110
subst 5210 5 167 762 5339
+ 195 5192
+ 94 167
+ 109 6
= 1 7002
= 7002 1
+ 94 196
+ 109 5837
= 7006 1
+ 195 95
+ 195 5780
= 7009 196
= 110 5191
spec 15 94 762
spec 7011 1 7012
refl 7008
law 7014
subst 7010 95 5192 7013 7015
+ 109 196
+ 195 110
= 7017 7018
+ 257 8
+ 257 1
+ 5 7021
= 7020 7022
all 7023
spec 34 94 762
spec 7024 195 7025
spec 7019 1 7026
subst 7007 7008 7000 7016 7027
= 7002 110
refl 7001
law 7030
subst 7029 167 196 5912 7031
subst 7004 7005 7000 7028 7032
subst 7003 7001 7000 7033 7031
+ 195 94
+ 7035 1
+ 195 109
+ 7037 5
= 7038 1
+ 7037 1
= 7040 7018
+ 5837 1
+ 195 8
= 7042 7043
all 7044
spec 23 195 762
spec 7045 94 7046
spec 7041 1 7047
subst 7039 7008 7000 7016 7048
= 6988 13
= 331 1
spec 7011 195 7012
= 1 5816
= 5816 1
+ 94 0
s 7055
+ 109 0
s 7057
= 7058 167
add0 94
law 7060
refl 7056
law 7062
subst 7059 7055 94 7061 7063
addS 94 0
law 7065
subst 7054 7056 202 7064 7066
refl 5803
law 7068
subst 7053 5803 202 7067 7069
subst 7051 5803 7035 7052 7070
refl 256
law 7072
subst 7050 202 7035 7071 7073
subst 6989 7036 7000 7049 7074
subst 6989 7000 7001 7034 7075
subst 6998 167 5 6999 7076
subst 6989 117 17 6997 7077
mp 6956 6987 7078
intro 7079
mp 6986 762 7080
intro 7081
gen 7082
mp 170 6982 7083
intro 7084
dne 7085
mp 6959 762 7086
intro 7087
= 94 95
subst 3871 1 0 762 4016
= 1 7055
add0 17
law 7092
refl 5846
law 7094
subst 7091 5846 17 7093 7095
subst 7089 0 1 7090 7096
subst 3849 25 5 762 7097
mp 37 762 7098
intro 7099
dne 7100
mp 6959 762 7101
intro 7102
mp 166 7088 7103
intro 7104
dne 7105
mp 6959 762 7106
intro 7107
gen 7108
mp 89 762 7109
intro 7110
dne 7111
intro 7112
intro 7113
gen 7114
gen 7115
mp 190 6980 7116
intro 7117
imp 186 76
= 8 150
imp 7120 76
all 7121
imp 7122 76
imp 7119 7123
all 7124
imp 180 7125
all 7126
imp 84 76
= 8 0
imp 7129 76
all 7130
imp 7131 76
imp 7128 7132
all 7133
ind 180
mp 84 762 6946
intro 7136
dne 7137
intro 7138
gen 7139
mp 7134 7135 7140
= 25 202
imp 7142 76
all 7143
imp 7144 76
= 8 331
imp 7146 76
all 7147
imp 7148 76
spec 157 1 762
spec 156 17 7150
imp 3848 76
= 8 109
imp 7153 76
all 7154
imp 7155 76
imp 7152 7156
spec 7157 1 762
imp 3848 3858
spec 157 17 762
spec 7159 1 7160
mp 103 7161 762
subst 952 167 5 6999 7162
mp 6959 762 7163
intro 7164
mp 5754 7158 7165
mp 5214 7151 7166
subst 7149 167 5 6999 7167
mp 7145 762 7168
intro 7169
gen 7170
mp 170 6982 7171
intro 7172
dne 7173
mp 7123 762 7174
intro 7175
= 8 202
imp 7177 76
all 7178
imp 7179 76
spec 84 6 762
subst 7180 0 1 7090 7181
mp 7123 762 7182
intro 7183
mp 166 7176 7184
intro 7185
dne 7186
intro 7187
gen 7188
intro 7189
gen 7190
mp 7127 7141 7191
mp 181 7118 7192
intro 7193
= 167 0
imp 7195 76
= 6 167
imp 7197 76
all 7198
imp 7199 76
imp 7196 7200
imp 172 7201
all 7202
= 0 0
imp 7204 76
= 0 167
imp 7206 76
all 7207
imp 7208 76
imp 7205 7209
ind 172
refl 0
law 7212
mp 7204 762 7213
intro 7214
dne 7215
intro 7216
mp 7210 7211 7217
= 167 167
spec 7198 1 762
refl 167
law 7221
mp 7219 7220 7222
intro 7223
intro 7224
intro 7225
gen 7226
mp 7203 7218 7227
mp 173 7194 7228
intro 7229
nz 1
law 7231
+ 5 167
= 7233 5844
+ 1 6
= 7235 5900
= 6 0
imp 7236 7237
+ 1 150
= 7239 13
= 150 5
imp 7240 7241
all 7242
spec 46 167 762
spec 7243 0 7244
spec 7238 5 7245
+ 17 6
= 7247 1
+ 150 5
= 7249 1
= 1 5846
refl 5844
law 7252
subst 7251 5844 5 5850 7253
subst 7250 5 5844 7254 762
+ 195 13
= 1 7249
+ 195 17
+ 7258 5
= 7259 1
+ 195 18
= 7261 196
spec 5840 1 5841
refl 7043
law 7264
subst 7262 8 13 7263 7265
+ 7258 1
+ 195 25
= 7267 7268
spec 7045 5 7046
spec 7269 1 7270
subst 7260 7043 7256 7266 7271
= 7249 13
refl 7
law 7274
subst 7273 6 5837 5860 7275
subst 7250 7042 7256 7272 7276
subst 7257 7 7256 7277 7275
+ 5 196
+ 17 5837
= 7280 1
+ 17 196
= 7282 7268
+ 94 8
+ 5 95
= 7284 7285
all 7286
spec 34 5 762
spec 7287 195 7288
spec 7283 1 7289
subst 7281 7043 7256 7266 7290
= 7247 25
refl 7233
law 7293
subst 7292 167 196 5912 7294
subst 7248 7279 7256 7291 7295
subst 7248 7256 7 7278 7296
subst 7248 7 5844 7255 7297
mp 7234 7246 7298
mp 7195 7232 7299
mp 76 762 7300
intro 7301
gen 7302
mp 161 762 7303
intro 7304
dne 7305
intro 7306
gen 7307
mp 164 7230 7308
intro 7309
spec 5872 1 762
+ 202 5
= 7312 167
= 1 117
refl 25
law 7315
subst 7314 25 5 762 7316
subst 5210 5 25 7317 5339
= 7312 1
+ 195 42
s 25
s 117
= 1 7322
= 7322 1
+ 42 195
+ 5 94
+ 7326 195
= 7327 1
+ 1 7258
= 7279 7043
spec 34 1 762
spec 33 195 7331
spec 7330 17 7332
+ 1 5773
+ 5 5803
= 7335 8
= 95 5192
spec 15 17 762
spec 7337 195 7338
refl 7334
law 7340
subst 7336 5773 7258 7339 7341
+ 7326 1
= 7343 7285
spec 23 1 762
spec 22 17 7345
spec 7344 195 7346
subst 7328 7334 7329 7342 7347
subst 7328 7329 7320 7333 7348
s 42
= 1 7327
+ 42 0
s 7352
+ 7326 0
s 7354
= 7355 167
add0 42
law 7357
refl 7353
law 7359
subst 7356 7352 42 7358 7360
addS 42 0
law 7362
subst 7328 7353 7350 7361 7363
refl 7325
law 7365
subst 7351 7325 7350 7364 7366
= 7322 167
spec 7337 1 7338
refl 7321
law 7370
subst 7368 25 42 7369 7371
subst 7324 7350 7325 7367 7372
subst 7324 7325 7320 7349 7373
subst 7323 7321 7320 7374 7371
+ 7035 5
= 7376 1
+ 195 117
= 7378 196
refl 7268
law 7380
subst 7379 25 42 7369 7381
= 7036 7008
spec 7045 17 7046
spec 7383 1 7384
subst 7377 7268 7320 7382 7385
= 7312 13
= 202 1
= 1 5803
= 5803 1
= 7056 167
refl 5847
law 7392
subst 7391 5846 17 7093 7393
addS 17 0
law 7395
subst 7390 5847 150 7394 7396
refl 5773
law 7398
subst 7389 5773 150 7397 7399
subst 7388 5773 7258 7339 7400
refl 151
law 7402
subst 7387 150 7258 7401 7403
subst 7319 7267 7320 7386 7404
subst 7319 7320 7321 7375 7405
subst 7313 25 5 7318 7406
mp 152 7311 7407
intro 7408
mp 5874 762 7409
intro 7410
gen 7411
mp 89 762 7412
intro 7413
dne 7414
intro 7415
gen 7416
gen 7417
mp 158 7310 7418
intro 7419
spec 112 1 762
+ 95 5
= 7422 18
= 5781 95
= 5780 94
imp 7424 7425
+ 257 17
+ 7427 1
= 7428 8
= 7427 5
imp 7429 7430
all 7431
spec 40 95 762
spec 7432 17 7433
spec 7426 5 7434
+ 5780 17
= 7436 1
+ 1 7326
+ 115 5
= 1 7439
= 7439 1
+ 17 109
+ 7442 5
= 7443 1
+ 5 5192
spec 7287 1 7288
spec 32 94 7446
+ 17 5780
= 7448 25
refl 7285
law 7450
subst 7449 95 5192 7013 7451
+ 7442 1
+ 17 110
= 7453 7454
= 141 7284
all 7456
spec 23 5 762
spec 7457 94 7458
spec 7455 1 7459
subst 7444 7285 7445 7452 7460
subst 7444 7445 7438 7447 7461
= 7439 13
spec 7011 5 7012
refl 141
law 7465
subst 7463 117 7326 7464 7466
subst 7441 7343 7438 7462 7467
subst 7440 141 7438 7468 7466
+ 5192 5
+ 5 109
+ 7471 17
= 7472 1
+ 1 117
+ 5 115
= 7475 8
refl 7474
law 7477
subst 7476 117 7326 7464 7478
+ 7471 1
+ 5 110
= 7480 7481
spec 22 94 7345
spec 7482 5 7483
subst 7473 7474 7438 7479 7484
= 7436 42
refl 7422
law 7487
subst 7486 95 5192 7013 7488
subst 7437 7470 7438 7485 7489
subst 7437 7438 141 7469 7490
subst 7437 141 18 762 7491
mp 7423 7435 7492
mp 96 7421 7493
intro 7494
mp 114 762 7495
intro 7496
gen 7497
mp 144 762 7498
intro 7499
dne 7500
intro 7501
gen 7502
gen 7503
gen 7504
mp 149 7420 7505
intro 7506
* 257 94
+ 7508 1
= 7509 128
imp 7510 76
all 7511
imp 7512 76
* 562 109
+ 7514 1
= 7515 7508
imp 7516 76
all 7517
imp 7518 76
* 5 94
* 109 1
+ 7520 7521
+ 7508 7522
= 7523 128
spec 7517 7522 762
* 17 109
+ 7526 57
+ 7514 7527
* 1 94
= 7528 7529
+ 257 5
+ 562 17
= 1 7532
refl 7531
law 7534
subst 7533 7531 109 762 7535
subst 4328 109 7531 7536 4330
* 7532 5
+ 7526 7538
+ 7514 7539
* 7532 1
= 7540 7541
= 1 5780
refl 95
law 7544
subst 7543 95 17 762 7545
subst 6990 17 95 7546 6996
= 7540 1
* 1 257
* 94 257
+ 7520 7550
+ 7549 7551
+ 57 7552
* 7531 95
* 7532 5780
= 1 7555
= 7555 1
+ 5 257
* 7558 5192
+ 17 562
* 7560 7471
= 7561 1
+ 57 7520
+ 7549 7550
+ 7563 7564
* 5 17
+ 7566 7526
* 5 562
* 109 562
+ 7568 7569
+ 7567 7570
= 7571 1
+ 7520 7564
+ 57 7573
+ 7526 7570
+ 7566 7575
+ 7566 1
= 7576 7577
+ 7568 1
+ 7526 7579
+ 7526 1
+ 7568 7581
= 7580 7582
+ 7550 8
+ 7550 1
+ 5 7585
= 7584 7586
all 7587
spec 34 7520 762
spec 7588 7549 7589
spec 7583 7550 7590
refl 7574
law 7592
subst 7578 7573 7552 7591 7593
+ 7567 1
+ 7566 7581
= 7595 7596
* 17 94
+ 7598 5
+ 7599 1
+ 7598 8
= 7600 7601
all 7602
spec 23 57 762
spec 7603 7520 7604
spec 7597 7564 7605
subst 7572 7574 7553 7594 7606
* 5 5192
* 257 5192
+ 7608 7609
* 17 7471
* 562 7471
+ 7611 7612
= 7613 1
+ 7563 7609
+ 7567 7612
= 7616 7595
= 7612 1
* 257 1
+ 7619 7508
+ 6522 7514
= 7621 1
+ 7549 7508
+ 7568 7514
= 7624 7579
* 562 1
* 1 562
= 7626 7627
spec 59 257 762
spec 7628 94 7629
refl 7623
law 7631
subst 7625 7508 7550 7630 7632
+ 1 7514
= 7621 7634
spec 7628 1 7629
refl 7620
law 7637
subst 7635 7619 7549 7636 7638
subst 7622 7623 7564 7633 7639
* 562 8
+ 6522 7626
= 7641 7642
* 313 8
* 313 1
+ 6549 7645
= 7644 7646
all 7647
spec 67 257 762
spec 7648 1 7649
spec 7643 94 7650
subst 7618 7620 7564 7640 7651
refl 7615
law 7653
subst 7617 7609 7564 7652 7654
+ 1 7612
= 7613 7656
= 7611 1
+ 52 7520
+ 62 7526
+ 1 7526
= 7660 7661
* 1 17
= 63 7663
spec 59 5 762
spec 7664 1 7665
refl 7659
law 7667
subst 7662 52 57 7666 7668
* 94 8
* 94 1
+ 130 7671
= 7670 7672
all 7673
spec 67 5 762
spec 7674 1 7675
spec 65 94 7676
subst 7658 7659 7563 7669 7677
refl 7610
law 7679
subst 7657 7608 7563 7678 7680
subst 7614 7615 7565 7655 7681
* 7560 1
+ 63 7626
= 7683 7684
* 117 1
+ 7671 52
= 7686 7687
all 7688
spec 73 5 762
spec 7689 257 7690
spec 7685 5192 7691
subst 7562 7610 7565 7682 7692
subst 7562 7565 7553 7607 7693
* 7558 95
* 7560 5780
= 7696 7683
refl 7695
law 7698
subst 7697 95 5192 7013 7699
* 1 5780
= 7555 7701
+ 562 1
+ 1 562
= 7703 7704
spec 15 257 762
spec 7705 5 7706
refl 7554
law 7708
subst 7702 7531 7558 7707 7709
subst 7557 7695 7559 7700 7710
subst 7557 7559 7553 7694 7711
subst 7556 7554 7553 7712 7709
+ 7549 7520
+ 57 7714
+ 7550 7715
+ 7568 7526
+ 7566 7717
+ 7569 7718
= 7719 1
+ 7550 7714
+ 57 7721
+ 7569 7717
+ 7566 7723
= 7724 7577
= 7723 1
+ 7550 7520
+ 7549 7727
+ 7569 7526
+ 7568 7729
= 7730 7579
+ 7569 1
+ 1 7569
= 7732 7733
spec 15 7550 762
spec 7734 7520 7735
refl 7728
law 7737
subst 7731 7727 7551 7736 7738
+ 7569 7579
+ 7568 7732
= 7740 7741
* 257 313
+ 7743 8
+ 7743 1
+ 5 7745
= 7744 7746
all 7747
spec 34 7550 762
spec 7748 7549 7749
spec 7742 7520 7750
subst 7726 7728 7552 7739 7751
refl 7722
law 7753
subst 7725 7721 7552 7752 7754
+ 7569 7577
+ 7566 7732
= 7756 7757
spec 7748 57 7749
spec 7758 7714 7759
subst 7720 7722 7553 7755 7760
* 7531 1
+ 7520 7762
+ 7550 7763
+ 7569 7539
= 7765 7732
= 7539 1
+ 57 7549
+ 7520 7768
+ 7566 7568
+ 7526 7770
= 7771 1
+ 7520 7549
+ 57 7773
+ 7526 7568
+ 7566 7775
= 7776 7577
= 7581 7661
spec 15 7520 762
spec 7778 7549 7779
refl 7774
law 7781
subst 7777 7773 7714 7780 7782
+ 7526 7577
= 7784 7596
spec 7588 57 7589
spec 7785 7549 7786
subst 7772 7774 7715 7783 7787
= 7539 7581
= 7538 1
* 7558 1
* 7560 5
= 7792 1
+ 52 7619
+ 62 6522
= 7795 1
+ 57 7619
+ 7566 6522
= 7798 7577
refl 7797
law 7800
subst 7799 7619 7549 7636 7801
+ 1 6522
= 7795 7803
refl 7794
law 7805
subst 7804 52 57 7666 7806
subst 7796 7797 7768 7802 7807
spec 7685 1 7691
subst 7793 7794 7768 7808 7809
= 7538 57
refl 7762
law 7812
subst 7811 7531 7558 7707 7813
subst 7790 7791 7768 7810 7814
refl 7763
law 7816
subst 7789 7762 7768 7815 7817
subst 7767 7769 7715 7788 7818
refl 7764
law 7820
subst 7766 7763 7715 7819 7821
+ 1 7539
= 7540 7823
+ 7508 7763
refl 7825
law 7826
subst 7824 7508 7550 7630 7827
subst 7548 7764 7716 7822 7828
subst 7548 7716 7553 7761 7829
subst 7548 7553 7554 7713 7830
subst 7542 95 17 7547 7831
subst 7530 7531 109 7537 7832
mp 7524 7525 7833
intro 7834
mp 7519 762 7835
intro 7836
gen 7837
mp 98 762 7838
intro 7839
dne 7840
mp 7513 762 7841
intro 7842
gen 7843
mp 113 762 7844
intro 7845
dne 7846
intro 7847
intro 7848
gen 7849
gen 7850
gen 7851
gen 7852
mp 140 7507 7853
intro 7854
+ 257 94
+ 7856 1
= 7857 115
imp 7858 76
all 7859
imp 7860 76
+ 562 109
+ 7862 1
= 7863 7856
imp 7864 76
all 7865
imp 7866 76
+ 7856 8
= 7868 115
spec 7865 8 762
+ 7862 18
= 7871 5192
+ 7532 1
= 7871 7873
= 7871 1
+ 94 257
+ 5 7876
+ 1 7877
+ 7531 95
+ 7532 5780
= 1 7880
= 7880 1
+ 7558 5192
+ 7560 7471
= 7884 1
+ 1 7876
+ 5 7886
spec 32 7876 7446
+ 257 5192
+ 5 7889
+ 562 7471
+ 17 7891
= 7892 25
= 7891 1
+ 1 7856
+ 5 7862
= 7896 8
spec 7705 94 7706
refl 7895
law 7899
subst 7897 7856 7876 7898 7900
+ 562 8
+ 5 7703
= 7902 7903
+ 313 8
+ 313 1
+ 5 7906
= 7905 7907
all 7908
spec 34 257 762
spec 7909 1 7910
spec 7904 94 7911
subst 7894 7895 7886 7901 7912
refl 7890
law 7914
subst 7893 7889 7886 7913 7915
+ 7560 1
+ 17 7703
= 7917 7918
spec 7457 257 7458
spec 7919 5192 7920
subst 7885 7890 7887 7916 7921
subst 7885 7887 7878 7888 7922
+ 7558 95
+ 7560 5780
= 7925 7917
refl 7924
law 7927
subst 7926 95 5192 7013 7928
+ 1 5780
= 7880 7930
refl 7879
law 7932
subst 7931 7531 7558 7707 7933
subst 7882 7924 7883 7929 7934
subst 7882 7883 7878 7923 7935
subst 7881 7879 7878 7936 7933
+ 7876 13
+ 109 562
+ 5 17
+ 7939 7940
= 7941 1
+ 1 7558
+ 94 7943
+ 5 7560
+ 109 7945
= 7946 1
+ 94 7558
+ 1 7948
+ 109 7560
+ 5 7950
= 7951 8
+ 109 25
= 7953 7454
spec 7024 5 7025
spec 7954 257 7955
refl 7949
law 7957
subst 7952 7948 7877 7956 7958
+ 109 8
= 7960 7481
spec 7024 1 7025
spec 7961 7558 7962
subst 7947 7949 7878 7959 7963
+ 257 13
+ 94 7965
+ 562 7940
+ 109 7967
= 7968 110
= 7967 1
+ 1 7531
+ 5 7532
= 7972 8
refl 7971
law 7974
subst 7973 7531 7558 7707 7975
spec 7904 5 7911
subst 7970 7971 7943 7976 7977
refl 7966
law 7979
subst 7969 7965 7943 7978 7980
+ 7939 1
+ 109 7703
= 7982 7983
+ 7531 1
= 7985 7020
all 7986
spec 23 94 762
spec 7987 257 7988
spec 7984 13 7989
subst 7942 7966 7944 7981 7990
subst 7942 7944 7878 7964 7991
+ 7876 8
+ 7939 18
= 7994 7982
refl 7993
law 7996
subst 7995 8 13 7263 7997
+ 1 18
= 7871 7999
refl 7868
law 8001
subst 8000 7856 7876 7898 8002
subst 7875 7993 7938 7998 8003
subst 7875 7938 7878 7992 8004
subst 7875 7878 7879 7937 8005
subst 7874 95 17 7547 8006
subst 7872 7531 109 7537 8007
mp 7869 7870 8008
intro 8009
mp 7867 762 8010
intro 8011
gen 8012
mp 98 762 8013
intro 8014
dne 8015
mp 7861 762 8016
intro 8017
gen 8018
mp 113 762 8019
intro 8020
dne 8021
intro 8022
intro 8023
gen 8024
gen 8025
gen 8026
gen 8027
mp 127 7855 8028
intro 8029
= 7021 94
imp 8031 76
all 8032
imp 8033 76
= 7960 17
spec 8032 8 762
+ 257 18
= 8037 1
= 8037 13
= 1 109
= 1 7427
refl 5780
law 8042
subst 8041 5780 94 762 8043
refl 94
law 8045
subst 8040 94 5780 8044 8046
+ 1 7471
+ 7427 5
= 1 8049
= 8049 1
+ 17 257
+ 8052 5
= 8053 1
+ 5 5191
spec 32 109 7446
+ 17 7531
= 8057 25
= 7021 5195
spec 15 109 762
spec 8059 1 8060
refl 7481
law 8062
subst 8058 110 5191 8061 8063
+ 8052 1
+ 17 7021
= 8065 8066
spec 7457 109 7458
spec 8067 1 8068
subst 8054 7481 8055 8064 8069
subst 8054 8055 8048 8056 8070
= 8049 13
spec 8059 5 8060
refl 5781
law 8074
subst 8072 5780 7471 8073 8075
subst 8051 7480 8048 8071 8076
subst 8050 5781 8048 8077 8075
+ 109 13
+ 257 7940
= 8080 1
+ 5 7427
= 8082 8
refl 7930
law 8084
subst 8083 5780 7471 8073 8085
all 7904
spec 34 109 762
spec 8087 1 8088
spec 7023 5 8089
subst 8081 7930 8048 8086 8090
= 8037 7021
refl 7960
law 8093
subst 8092 8 13 7263 8094
subst 8038 8079 8048 8091 8095
subst 8038 8048 5781 8078 8096
subst 8039 5780 94 8047 8097
subst 8038 95 17 7547 8098
mp 8035 8036 8099
intro 8100
mp 8034 762 8101
intro 8102
gen 8103
mp 98 762 8104
intro 8105
dne 8106
mp 5789 762 8107
intro 8108
gen 8109
mp 98 762 8110
intro 8111
dne 8112
intro 8113
intro 8114
gen 8115
gen 8116
gen 8117
mp 108 8030 8118
intro 8119
= 5844 1
spec 88 0 762
= 5846 1
subst 8123 5 1 762 5850
mp 8121 8122 8124
intro 8125
intro 8126
gen 8127
gen 8128
mp 93 8120 8129
intro 8130
spec 82 1 762
spec 3 1 762
mp 3 8132 8133
intro 8134
gen 8135
mp 85 8131 8136
intro 8137
= 5900 1
spec 77 0 762
mp 8139 8140 5904
intro 8141
gen 8142
mp 80 8138 8143
intro 8144
+ 94 17
* 8146 5
= 8147 1
* 1 18
* 5 8146
= 8150 1
+ 7663 57
+ 7520 7566
= 8153 1
+ 63 57
+ 130 7566
+ 130 1
= 8156 8157
spec 59 1 762
spec 58 5 8159
refl 8155
law 8161
subst 8158 57 52 8160 8162
+ 1 7566
= 8153 8164
spec 58 17 8159
refl 8152
law 8167
subst 8165 7663 63 8166 8168
subst 8154 8155 70 8163 8169
* 5 95
+ 7520 52
= 8171 8172
spec 67 1 762
spec 66 17 8174
spec 8173 5 8175
subst 8151 8152 70 8170 8176
* 8146 1
* 1 8146
= 8178 8179
spec 59 18 762
spec 8180 1 8181
subst 8148 8149 70 8177 8182
gen 8183
gen 8184
gen 8185
mp 74 8145 8186
intro 8187
* 17 7233
* 17 167
+ 62 8190
= 8189 8191
imp 65 8192
all 8193
* 5 5900
* 5 0
+ 52 8196
= 8195 8197
ind 65
* 17 5844
= 8200 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 8204 8205
* 17 0
= 1 8207
mul0 5
law 8209
refl 8196
law 8211
subst 8208 8196 0 8210 8212
refl 8203
law 8214
subst 8206 0 8196 8213 8215
= 1 8204
add0 52
law 8218
subst 8217 8203 52 8219 8215
subst 8202 8203 8197 8216 8220
= 8200 63
refl 8195
law 8223
subst 8222 5900 1 5904 8224
subst 8201 52 8197 8221 8225
mp 8198 8199 8226
* 94 7247
= 8228 1
* 17 9
s 18
* 94 8231
= 8232 1
+ 61 17
* 94 18
+ 8235 94
= 8236 1
+ 64 17
* 94 17
+ 8239 130
+ 8240 94
= 8241 1
+ 63 17
+ 62 8243
+ 130 94
+ 8239 8245
+ 8239 1
= 8246 8247
* 94 6
= 1 8249
mulS 17 1
law 8251
refl 8190
law 8253
subst 8250 8190 8243 8252 8254
refl 8244
law 8256
subst 8248 8243 8190 8255 8257
+ 8240 1
+ 8239 8157
= 8259 8260
+ 262 5
+ 8262 1
+ 262 8
= 8263 8264
all 8265
spec 23 62 762
spec 8266 63 8267
spec 8261 17 8268
subst 8242 8244 8191 8258 8269
= 8236 5192
refl 8234
law 8272
subst 8271 61 64 762 8273
subst 8237 8238 8191 8270 8274
mulS 17 8
law 8276
subst 8233 8234 8191 8275 8277
= 8228 7671
addS 5 1
law 8280
refl 8189
law 8282
subst 8279 7233 9 8281 8283
subst 8229 8230 8191 8278 8284
intro 8285
gen 8286
mp 8194 8227 8287
gen 8288
gen 8289
mp 68 8188 8290
intro 8291
* 5 167
= 8293 6615
imp 58 8294
all 8295
* 1 0
= 8297 48
ind 58
= 8196 1
* 0 5
= 1 8301
spec 49 1 762
refl 48
law 8304
subst 8302 48 0 8303 8305
mul0 1
law 8307
subst 8300 0 48 8306 8308
mp 8298 8299 8309
* 17 6
= 8311 1
+ 52 5
+ 62 17
= 8314 1
+ 57 5
* 6 17
= 1 8317
spec 55 1 762
spec 54 5 8319
refl 6615
law 8321
subst 8318 6615 8316 8320 8322
= 8314 42
refl 8313
law 8325
subst 8324 52 57 762 8326
subst 8315 8316 6615 8323 8327
mulS 5 1
law 8329
subst 8312 8313 6615 8328 8330
intro 8331
gen 8332
mp 8296 8310 8333
gen 8334
mp 60 8292 8335
intro 8336
* 6 167
+ 8293 167
= 8338 8339
imp 54 8340
all 8341
+ 8297 0
= 6755 8343
ind 54
= 6759 1
= 0 1
+ 8196 0
= 1 8348
add0 8297
law 8350
refl 8343
law 8352
subst 8349 8343 8297 8351 8353
= 1 8196
refl 8297
law 8356
subst 8355 8297 0 8308 8357
subst 8347 8297 8343 8354 8358
subst 8346 0 8343 8359 6763
mp 8344 8345 8360
* 150 6
= 8362 1
* 150 5
+ 8364 150
= 8365 1
+ 53 6
+ 62 5
+ 8368 150
= 8369 1
+ 53 5
s 8371
+ 8368 17
s 8373
= 8374 1
+ 8313 1
s 8376
+ 8314 5
s 8378
= 8379 1
+ 8313 167
+ 8314 6
= 8382 7235
= 1 8311
refl 8293
law 8385
subst 8384 8293 8313 8330 8386
refl 8381
law 8388
subst 8383 8313 8293 8387 8389
= 1 8382
addS 8313 1
law 8392
subst 8391 8381 8377 8393 8389
subst 8380 8381 8339 8390 8394
= 8374 167
+ 8368 1
+ 8205 5
= 8397 8398
+ 8239 5
+ 8400 1
+ 8247 5
= 8401 8402
all 8403
spec 29 52 762
spec 8404 1 8405
spec 8399 5 8406
refl 8372
law 8408
subst 8396 8371 8376 8407 8409
subst 8375 8377 8339 8395 8410
addS 53 5
law 8412
subst 8370 8372 8339 8411 8413
= 8365 7239
subst 8415 51 53 762 6900
subst 8366 8367 8339 8414 8416
mulS 6 1
law 8418
subst 8363 6898 8339 8417 8419
intro 8420
gen 8421
mp 8342 8361 8422
gen 8423
mp 56 8337 8424
intro 8425
* 0 167
= 8427 0
imp 49 8428
all 8429
* 0 0
= 8431 0
ind 49
mul0 0
law 8434
mp 8432 8433 8435
* 0 6
= 8437 1
+ 48 0
+ 8301 0
= 8440 1
add0 48
law 8442
subst 8441 48 0 762 8443
mulS 0 1
law 8445
subst 8438 8439 0 8444 8446
intro 8447
gen 8448
mp 8430 8436 8449
mp 50 8426 8450
intro 8451
= 95 25
imp 8453 1370
= 110 8
= 109 5
imp 8455 8456
all 8457
spec 40 17 762
spec 8458 5 8459
spec 8454 1 8460
= 117 1
= 7326 1
spec 14 5 5894
subst 8463 13 8 8464 762
subst 8462 42 8 8465 7369
mp 36 8461 8466
intro 8467
gen 8468
gen 8469
gen 8470
mp 47 8452 8471
intro 8472
+ 17 167
= 8474 7233
imp 8475 37
imp 38 8476
all 8477
= 5844 5900
imp 8479 86
ind 38
subst 8123 5900 1 5904 762
subst 279 5844 1 8482 7254
intro 8483
mp 8480 8481 8484
= 7321 9
inj 25 8
law 8487
+ 94 6
= 8489 1
subst 8490 7233 9 8281 762
= 1 8489
addS 17 1
law 8493
refl 8474
law 8495
subst 8492 8474 7321 8494 8496
subst 7324 8474 9 8491 8497
mp 8486 8488 8498
mp 36 762 8499
intro 8500
intro 8501
gen 8502
mp 8478 8485 8503
gen 8504
gen 8505
mp 41 8473 8506
intro 8507
+ 94 18
= 8509 1
+ 8146 5
= 8511 1
+ 7940 1
+ 17 94
+ 8514 1
+ 17 95
= 8515 8516
spec 7457 17 7458
spec 8517 1 8518
= 8511 13
spec 7337 5 7338
refl 19
law 8522
subst 8520 18 7940 8521 8523
subst 8512 8513 31 8519 8524
= 1 8511
+ 8146 1
+ 94 25
= 8527 8528
= 5781 7960
all 8530
spec 23 17 762
spec 8531 5 8532
spec 8529 1 8533
subst 8526 19 20 8534 8523
subst 8510 19 31 8525 8535
gen 8536
gen 8537
gen 8538
mp 35 8508 8539
intro 8540
+ 17 13
+ 117 17
= 1 8543
spec 8531 1 8532
spec 7456 5 8545
refl 26
law 8547
subst 8544 26 8542 8546 8548
= 8509 95
refl 20
law 8551
subst 8550 8 13 7263 8552
subst 8510 8542 26 8549 8553
subst 8512 20 26 8554 8534
gen 8555
gen 8556
gen 8557
mp 30 8541 8558
intro 8559
+ 18 167
+ 17 7233
= 8561 8562
imp 21 8563
all 8564
+ 8 0
+ 5 5900
= 8566 8567
ind 21
+ 18 0
= 8570 1
= 18 25
= 1 5844
refl 5900
law 8574
subst 8573 5900 1 5904 8575
refl 8
law 8577
subst 8572 1 5900 8576 8578
add0 8
law 8580
subst 8571 8 8567 8579 8581
mp 8568 8569 8582
+ 8146 6
= 8584 1
s 19
s 8511
= 8587 1
s 20
s 8509
= 8590 1
+ 17 9
+ 94 8231
= 8593 95
= 1 7247
subst 8595 7233 9 8281 7294
refl 8592
law 8597
subst 8594 9 7233 8596 8598
= 1 8593
addS 17 8
law 8601
subst 8600 8592 8589 8602 8598
subst 8591 8592 8562 8599 8603
= 8587 167
refl 8586
law 8606
subst 8605 19 20 762 8607
subst 8588 8589 8562 8604 8608
addS 18 1
law 8610
subst 8585 8586 8562 8609 8611
intro 8612
gen 8613
mp 8565 8583 8614
gen 8615
gen 8616
mp 24 8560 8617
intro 8618
+ 167 5
= 7233 8620
imp 14 8621
all 8622
= 5900 2
ind 14
+ 0 5
= 1 8626
refl 2
law 8628
subst 8627 2 1 8133 8629
subst 8121 1 2 8630 5904
mp 8624 8625 8631
= 8231 1
s 13
+ 6 17
= 1 8635
spec 11 1 762
spec 10 5 8637
refl 8620
law 8639
subst 8636 8620 8634 8638 8640
= 8231 167
refl 9
law 8643
subst 8642 8 13 762 8644
subst 8633 8634 8620 8641 8645
subst 7248 9 8620 8646 8281
intro 8647
gen 8648
mp 8623 8632 8649
gen 8650
mp 16 8619 8651
intro 8652
+ 6 167
s 7233
= 8654 8655
imp 10 8656
all 8657
+ 167 0
= 8659 5901
ind 10
+ 6 0
= 8662 1
subst 7197 1 5900 8576 7222
add0 167
law 8665
subst 8663 167 5901 8664 8666
mp 8660 8661 8667
+ 150 6
= 8669 1
s 7
s 7249
= 8672 1
s 9
s 8231
= 8675 167
refl 8674
law 8677
subst 8676 9 7233 8596 8678
= 8672 167
refl 8671
law 8681
subst 8680 7 9 762 8682
subst 8673 8674 8655 8679 8683
addS 6 1
law 8685
subst 8670 8671 8655 8684 8686
intro 8687
gen 8688
mp 8658 8668 8689
gen 8690
mp 12 8653 8691
intro 8692
+ 0 167
= 8694 167
imp 3 8695
all 8696
+ 0 0
= 8698 0
ind 3
add0 0
law 8701
mp 8699 8700 8702
+ 0 6
= 8704 1
s 2
s 8626
= 8707 167
refl 8706
law 8709
subst 8708 2 1 762 8710
addS 0 1
law 8712
subst 8705 8706 167 8711 8713
intro 8714
gen 8715
mp 8697 8703 8716
mp 4 8693 8717"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n0) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n1) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n16 : Nat, ((n6 = ((n16 * (Nat.succ ((Nat.succ n12) * n7))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) → False)) → False) → (((∀ n16 : Nat, ((n6 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → ((n15 = ((n0 * n14) + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n1) * n9))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ n12) * n9))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → ((n15 = ((n0 * n14) + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((n10 = n11) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)) → False)) → False) → False)) → False) → (n13 = n14)))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n0)) → ((n2 = n4) ∧ (n3 = n5)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n1) * n7))) + n10)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n16 : Nat, (n6 = ((n16 * (Nat.succ ((Nat.succ n12) * n7))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7)))) ∧ (∃ n16 : Nat, (n6 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) ∧ (n15 = ((n0 * n14) + n13))))))))))))) → ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n1) * n9))) + n11)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ n12) * n9))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) ∧ (n15 = ((n0 * n14) + n13))))))))))))) → ((n10 = n11) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)))) → (n13 = n14)))))))))))))))))))))))) :=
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
