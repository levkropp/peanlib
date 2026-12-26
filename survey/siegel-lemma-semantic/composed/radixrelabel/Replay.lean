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
v n2
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n3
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
v n8
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
v n4
s 42
+ 43 2
v n12
= 44 45
imp 46 8
all 47
imp 48 8
s 12
+ 50 2
v n10
* 43 52
s 53
= 51 54
imp 55 8
all 56
imp 57 8
v n11
* 2 54
+ 60 12
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
s 4
+ 69 2
v n6
* 43 71
s 72
= 70 73
imp 74 8
all 75
imp 76 8
v n7
* 2 73
+ 79 4
= 78 80
imp 81 8
all 82
imp 83 8
imp 84 8
imp 77 85
imp 86 8
s 43
* 88 71
s 89
= 24 90
imp 91 8
all 92
imp 93 8
* 2 90
+ 95 22
= 78 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 94 101
imp 102 8
v n13
= 51 104
imp 105 8
all 106
imp 107 8
* 45 22
+ 109 4
= 2 110
imp 111 8
imp 108 112
imp 113 8
imp 103 114
imp 87 115
imp 68 116
imp 49 117
all 118
all 119
all 120
all 121
imp 122 8
imp 41 123
imp 124 8
imp 125 8
imp 21 126
imp 127 8
= 70 52
imp 129 8
all 130
imp 131 8
* 69 25
s 133
= 24 134
imp 135 8
all 136
imp 137 8
v n9
* 2 134
+ 140 22
= 139 141
imp 142 8
all 143
imp 144 8
imp 145 8
imp 138 146
imp 147 8
* 69 71
s 149
= 24 150
imp 151 8
all 152
imp 153 8
* 2 150
+ 155 22
= 78 156
imp 157 8
all 158
imp 159 8
imp 160 8
imp 154 161
imp 162 8
imp 148 163
imp 132 164
all 165
all 166
* 43 25
s 168
= 51 169
imp 170 8
all 171
imp 172 8
* 2 169
+ 174 12
= 139 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 173 180
imp 181 8
imp 182 116
imp 49 183
all 184
all 185
all 186
all 187
imp 188 8
imp 41 189
imp 190 8
imp 191 8
imp 21 192
imp 193 8
imp 167 194
imp 128 195
all 196
all 197
all 198
all 199
all 200
all 201
all 202
all 203
all 204"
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
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
+ 51 1
= 199 6
imp 200 89
all 201
imp 202 89
all 203
s 107
= 7 205
imp 206 89
all 207
imp 208 89
* 205 1
+ 210 5
= 211 17
imp 212 89
all 213
imp 214 89
imp 215 89
imp 209 216
imp 217 89
imp 218 89
all 219
imp 220 89
all 221
all 222
* 154 107
s 224
= 7 225
imp 226 89
all 227
imp 228 89
* 225 1
+ 230 5
= 231 122
imp 232 89
all 233
imp 234 89
imp 235 89
imp 229 236
imp 237 89
* 1 225
+ 239 5
= 122 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 229 245
imp 246 89
imp 238 247
all 248
all 249
all 250
all 251
imp 247 89
all 253
imp 254 89
all 255
all 256
all 257
= 7 17
imp 259 89
all 260
imp 261 89
imp 178 262
all 263
all 264
s 122
+ 266 1
v n5
s 268
= 267 269
imp 270 89
all 271
imp 272 89
* 266 5
+ 274 107
= 275 268
* 266 1
+ 277 17
= 278 268
imp 279 182
imp 276 280
imp 273 281
all 282
all 283
all 284
all 285
all 286
all 287
= 155 205
imp 289 89
all 290
imp 291 89
+ 210 17
= 293 122
imp 294 89
all 295
imp 296 89
imp 297 89
imp 292 298
imp 299 89
= 211 122
imp 301 89
all 302
imp 303 89
imp 304 89
imp 209 305
imp 306 89
imp 307 99
imp 300 308
all 309
all 310
all 311
all 312
imp 247 238
all 314
all 315
all 316
all 317
* 205 122
s 319
= 155 320
imp 321 89
all 322
imp 323 89
* 1 320
+ 325 17
= 268 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 324 331
imp 332 89
= 7 320
imp 334 89
all 335
imp 336 89
+ 325 5
= 268 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 99
imp 333 346
all 347
all 348
all 349
all 350
all 351
= 155 268
imp 353 89
all 354
imp 355 89
v n8
* 154 357
s 358
= 7 359
imp 360 89
all 361
imp 362 89
v n9
* 1 359
+ 365 5
= 364 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 363 371
imp 372 89
v n6
* 154 374
s 375
= 7 376
imp 377 89
all 378
imp 379 89
v n7
* 1 376
+ 382 5
= 381 383
imp 384 89
all 385
imp 386 89
imp 387 89
imp 380 388
imp 389 89
imp 373 390
imp 356 391
all 392
all 393
= 155 107
imp 395 89
all 396
imp 397 89
* 154 122
s 399
= 7 400
imp 401 89
all 402
imp 403 89
* 1 400
+ 405 5
= 268 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 404 411
imp 412 89
imp 413 390
imp 398 414
imp 394 415
all 416
all 417
all 418
all 419
all 420
all 421
all 422
* 51 17
s 424
= 199 425
imp 426 89
all 427
imp 428 89
* 1 425
+ 430 0
= 107 431
imp 432 89
all 433
imp 434 89
imp 435 89
imp 429 436
imp 437 89
s 357
* 439 17
s 440
= 7 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 5
= 107 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
v n12
= 267 455
imp 456 89
all 457
imp 458 89
+ 205 1
v n10
* 266 461
s 462
= 460 463
imp 464 89
all 465
imp 466 89
v n11
* 1 463
+ 469 107
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
imp 467 475
imp 476 89
* 266 374
s 478
= 155 479
imp 480 89
all 481
imp 482 89
* 1 479
+ 484 17
= 381 485
imp 486 89
all 487
imp 488 89
imp 489 89
imp 483 490
imp 491 89
s 266
* 493 374
s 494
= 7 495
imp 496 89
all 497
imp 498 89
* 1 495
+ 500 5
= 381 501
imp 502 89
all 503
imp 504 89
imp 505 89
imp 499 506
imp 507 89
v n13
= 460 509
imp 510 89
all 511
imp 512 89
* 455 5
+ 514 17
= 1 515
imp 516 89
imp 513 517
imp 518 89
imp 508 519
imp 492 520
imp 477 521
imp 459 522
all 523
all 524
all 525
all 526
imp 527 89
imp 454 528
imp 529 89
imp 530 89
imp 438 531
imp 532 89
= 155 461
imp 534 89
all 535
imp 536 89
imp 537 391
all 538
all 539
* 266 357
s 541
= 460 542
imp 543 89
all 544
imp 545 89
* 1 542
+ 547 107
= 364 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
imp 555 521
imp 459 556
all 557
all 558
all 559
all 560
imp 561 89
imp 454 562
imp 563 89
imp 564 89
imp 438 565
imp 566 89
imp 540 567
imp 533 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
all 576
all 577
hyp
intro 579
mp 438 579 579
mp 454 579 579
+ 269 1
= 583 509
imp 584 89
all 585
imp 586 89
* 269 468
s 588
= 267 589
imp 590 89
all 591
imp 592 89
* 1 589
+ 594 122
= 455 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 593 600
imp 601 89
* 269 381
s 603
= 460 604
imp 605 89
all 606
imp 607 89
* 1 604
+ 609 107
= 357 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 608 615
imp 616 89
s 269
* 618 381
s 619
= 7 620
imp 621 89
all 622
imp 623 89
* 1 620
+ 625 5
= 357 626
imp 627 89
all 628
imp 629 89
imp 630 89
imp 624 631
imp 632 89
v n14
= 267 634
imp 635 89
all 636
imp 637 89
* 509 17
+ 639 107
= 1 640
imp 641 89
imp 638 642
imp 643 89
imp 633 644
imp 617 645
imp 602 646
imp 587 647
s 374
+ 649 1
= 650 634
imp 651 89
all 652
imp 653 89
* 649 455
s 655
= 583 656
imp 657 89
all 658
imp 659 89
* 1 656
+ 661 268
= 509 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 660 667
imp 668 89
* 649 357
s 670
= 155 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 17
= 364 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
s 649
* 685 357
s 686
= 7 687
imp 688 89
all 689
imp 690 89
* 1 687
+ 692 5
= 364 693
imp 694 89
all 695
imp 696 89
imp 697 89
imp 691 698
imp 699 89
v n15
= 583 701
imp 702 89
all 703
imp 704 89
* 634 5
+ 706 122
= 1 707
imp 708 89
imp 705 709
imp 710 89
imp 700 711
imp 684 712
imp 669 713
imp 654 714
all 715
s 381
+ 717 1
= 718 701
imp 719 89
all 720
imp 721 89
* 717 509
s 723
= 460 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 107
= 634 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
* 717 364
s 738
= 155 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 17
= 461 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
s 717
* 753 364
s 754
= 7 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 5
= 461 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
v n16
= 460 769
imp 770 89
all 771
imp 772 89
* 701 5
+ 774 17
= 1 775
imp 776 89
imp 773 777
imp 778 89
imp 768 779
imp 752 780
imp 737 781
imp 722 782
all 783
all 784
= 267 769
imp 786 89
all 787
imp 788 89
* 266 634
s 790
= 460 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 107
= 701 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
= 155 463
imp 805 89
all 806
imp 807 89
+ 469 17
= 468 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 808 814
imp 815 89
* 493 461
s 817
= 7 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 5
= 468 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
v n17
= 460 832
imp 833 89
all 834
imp 835 89
* 769 5
+ 837 17
= 1 838
imp 839 89
imp 836 840
imp 841 89
imp 831 842
imp 816 843
imp 804 844
imp 789 845
all 846
all 847
all 848
spec 849 107 579
spec 785 17 850
spec 716 5 851
spec 648 1 852
mp 459 853 579
= 155 634
imp 855 89
all 856
imp 857 89
* 154 455
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 509 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
* 154 461
s 874
= 7 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 5
= 468 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
imp 873 888
imp 858 889
all 890
all 891
= 155 701
imp 893 89
all 894
imp 895 89
* 154 509
s 897
= 7 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 5
= 634 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
* 154 468
s 912
= 7 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 5
= 455 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 911 926
imp 896 927
all 928
all 929
* 269 364
s 931
= 7 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 5
= 461 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
= 7 589
imp 946 89
all 947
imp 948 89
+ 594 5
= 455 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 945 957
imp 587 958
imp 930 959
= 155 769
imp 961 89
all 962
imp 963 89
* 154 634
s 965
= 7 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 5
= 701 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
imp 979 873
imp 964 980
all 981
all 982
imp 888 873
imp 858 984
imp 983 985
all 986
* 154 701
s 988
= 7 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 5
= 769 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 911
imp 356 1003
all 1004
all 1005
imp 926 911
imp 398 1007
imp 1006 1008
all 1009
all 1010
* 154 769
s 1012
= 7 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 5
= 832 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
= 701 383
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 380 1031
imp 1032 89
imp 1026 1033
imp 356 1034
all 1035
all 1036
= 509 406
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 404 1042
imp 1043 89
imp 1044 979
imp 398 1045
imp 1037 1046
all 1047
all 1048
all 1049
* 154 832
s 1051
= 7 1052
imp 1053 89
all 1054
imp 1055 89
v n18
* 1 1052
+ 1058 5
= 1057 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1056 1064
imp 1065 89
imp 1066 390
imp 356 1067
all 1068
all 1069
imp 413 1002
imp 398 1071
imp 1070 1072
all 1073
all 1074
all 1075
all 1076
v n19
= 1078 366
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 363 1083
imp 1084 89
imp 1085 390
imp 356 1086
all 1087
all 1088
= 832 383
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 380 1094
imp 1095 89
imp 413 1096
imp 398 1097
imp 1089 1098
all 1099
all 1100
all 1101
all 1102
all 1103
spec 422 461 579
spec 1104 364 1105
spec 1077 357 1106
spec 1050 381 1107
spec 1011 468 1108
spec 987 107 1109
spec 960 17 1110
mp 892 1111 579
mp 459 1112 579
mp 555 1113 579
mp 477 854 1114
mp 492 1115 579
mp 508 1116 579
intro 1117
intro 1118
intro 1119
intro 1120
gen 1121
gen 1122
gen 1123
gen 1124
mp 561 582 1125
intro 1126
mp 564 581 1127
intro 1128
intro 1129
mp 527 579 579
intro 1131
intro 1132
mp 529 579 1133
intro 1134
dne 1135
mp 527 1130 1136
intro 1137
intro 582
intro 1139
mp 529 579 1140
intro 1141
dne 1142
mp 454 1138 1143
intro 1144
mp 530 579 579
intro 1146
intro 1147
mp 532 579 1148
intro 1149
dne 1150
mp 530 1145 1151
intro 1152
intro 581
intro 1154
mp 532 579 1155
intro 1156
dne 1157
mp 438 1153 1158
intro 1159
mp 533 1160 579
intro 1161
intro 1162
gen 1163
gen 1164
gen 1165
gen 1166
gen 1167
gen 1168
gen 1169
gen 1170
gen 1171
mp 578 580 1172
intro 1173
* 205 381
s 1175
= 7 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 5
= 357 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
all 1190
imp 373 89
all 1192
imp 1193 89
= 461 240
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 229 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
all 1204
spec 257 374 579
spec 1205 268 1206
spec 1194 5 1207
= 155 1176
imp 1209 89
all 1210
imp 1211 89
+ 1181 17
= 357 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1212 1218
imp 1219 89
= 7 542
imp 1221 89
all 1222
imp 1223 89
+ 547 5
= 364 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
* 205 268
s 1233
= 155 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 17
= 374 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
= 7 1234
imp 1248 89
all 1249
imp 1250 89
+ 1239 5
= 374 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
= 7 479
imp 1260 89
all 1261
imp 1262 89
+ 484 5
= 381 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
imp 1271 99
imp 492 1272
= 155 604
imp 1274 89
all 1275
imp 1276 89
+ 609 17
= 357 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
= 7 604
imp 1286 89
all 1287
imp 1288 89
+ 609 5
= 357 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 1297 99
imp 1285 1298
all 1299
* 205 357
s 1301
= 155 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 17
= 364 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
= 7 1302
imp 1316 89
all 1317
imp 1318 89
+ 1307 5
= 364 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 1327 99
imp 1315 1328
all 1329
all 1330
= 461 326
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 324 1336
imp 1337 89
= 461 338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 337 1343
imp 1344 89
imp 1345 99
imp 1338 1346
all 1347
all 1348
all 1349
spec 351 268 579
spec 1350 122 1351
spec 1331 17 1352
spec 1300 1 1353
spec 1273 5 1354
= 460 122
imp 1356 89
all 1357
imp 1358 89
= 267 268
imp 1360 89
all 1361
imp 1362 89
imp 1232 1271
imp 1363 1364
= 155 374
imp 1366 89
all 1367
imp 1368 89
* 154 364
s 1370
= 7 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 5
= 461 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
* 154 381
s 1385
= 7 1386
imp 1387 89
all 1388
imp 1389 89
* 1 1386
+ 1391 5
= 357 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1390 1397
imp 1398 89
imp 1384 1399
imp 1369 1400
all 1401
spec 1402 17 579
spec 1365 1 1403
mp 1359 1404 579
mp 1189 1405 579
mp 1259 1355 1406
mp 1247 1407 579
subst 1232 1 5 1408 579
mp 1220 579 1409
intro 1410
gen 1411
mp 1191 1208 1412
intro 1413
dne 1414
intro 1415
intro 1416
intro 1417
gen 1418
gen 1419
gen 1420
gen 1421
gen 1422
gen 1423
gen 1424
mp 423 1174 1425
intro 1426
* 320 1
+ 1428 5
= 1429 268
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 337 1434
imp 1435 89
+ 1428 17
= 1437 268
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 324 1442
imp 1443 89
* 266 268
s 1445
= 460 1446
imp 1447 89
all 1448
imp 1449 89
* 1446 1
+ 1451 107
= 1452 374
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
= 7 1446
imp 1460 89
all 1461
imp 1462 89
+ 1451 5
= 1464 374
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1463 1469
imp 1470 89
= 17 1
imp 1471 1472
imp 1459 1473
* 269 374
s 1475
= 155 1476
imp 1477 89
all 1478
imp 1479 89
* 1476 1
+ 1481 17
= 1482 381
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1480 1487
imp 1488 89
= 7 1476
imp 1490 89
all 1491
imp 1492 89
+ 1481 5
= 1494 381
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1493 1499
imp 1500 89
imp 1501 99
imp 1489 1502
all 1503
= 293 357
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 292 1509
imp 1510 89
= 211 357
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 209 1516
imp 1517 89
imp 1518 99
imp 1511 1519
all 1520
all 1521
spec 312 122 579
spec 1522 224 1523
spec 1504 5 1524
spec 1474 1 1525
* 1 1446
+ 1527 5
= 374 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1463 1533
imp 1534 89
imp 1535 1471
* 376 1
+ 1537 5
= 1538 381
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 380 1543
imp 1544 89
imp 390 1545
all 1546
= 357 240
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 229 1552
imp 1553 89
= 231 357
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 229 1559
imp 1560 89
imp 1554 1561
all 1562
all 1563
spec 317 122 579
spec 1564 107 1565
spec 1547 17 1566
spec 1536 5 1567
mp 333 1568 579
mp 1444 1526 1569
spec 1536 1 1567
mp 345 1571 579
mp 1436 1570 1572
intro 1573
intro 1574
gen 1575
gen 1576
gen 1577
gen 1578
gen 1579
mp 352 1427 1580
intro 1581
mp 229 579 579
intro 1583
intro 1584
mp 246 579 1585
intro 1586
dne 1587
mp 229 579 1588
mp 244 579 579
intro 1590
intro 1591
mp 246 579 1592
intro 1593
dne 1594
spec 1439 1 579
* 320 5
+ 1597 17
= 1598 1
= 1 268
refl 122
law 1601
subst 1600 122 240 579 1602
= 1598 42
= 1428 325
spec 66 225 579
spec 1605 1 1606
refl 231
law 1608
subst 1604 230 239 1607 1609
subst 1599 240 122 1603 1610
mp 232 1596 1611
intro 1612
mp 1441 579 1613
intro 1614
gen 1615
mp 243 1595 1616
intro 1617
dne 1618
mp 235 1589 1619
intro 1620
intro 1621
gen 1622
gen 1623
gen 1624
gen 1625
mp 318 1582 1626
intro 1627
imp 279 89
all 1629
= 107 17
+ 274 17
= 275 1632
+ 1 122
+ 1 107
= 1634 1635
= 122 107
imp 1636 1637
+ 1 268
= 1639 13
= 268 5
imp 1640 1641
all 1642
spec 46 107 579
spec 1643 17 1644
spec 1638 274 1645
* 269 17
+ 1647 122
= 1648 1
= 374 1
* 269 1
+ 1651 107
+ 1647 107
= 1652 1653
= 1 5
= 1 17
= 8 107
imp 1657 89
all 1658
imp 1659 89
imp 1660 1472
imp 116 1661
spec 197 5 579
spec 1662 1 1663
= 460 269
imp 1665 89
all 1666
imp 1667 89
= 267 649
imp 1669 89
all 1670
imp 1671 89
* 269 5
+ 1673 107
= 1674 374
+ 1651 122
= 1676 374
imp 1677 182
imp 1675 1678
imp 1672 1679
= 583 717
imp 1681 89
all 1682
imp 1683 89
* 649 5
+ 1685 122
= 1686 381
* 649 1
+ 1688 268
= 1689 381
imp 1690 182
imp 1687 1691
imp 1684 1692
all 1693
= 650 439
imp 1695 89
all 1696
imp 1697 89
* 717 5
+ 1699 268
= 1700 357
* 717 1
+ 1702 17
= 1703 357
imp 1704 182
imp 1701 1705
imp 1698 1706
all 1707
all 1708
s 364
= 267 1710
imp 1711 89
all 1712
imp 1713 89
* 439 5
+ 1715 107
= 1716 364
* 439 1
+ 1718 17
= 1719 364
imp 1720 182
imp 1717 1721
imp 1714 1722
all 1723
all 1724
all 1725
= 275 461
= 278 461
imp 1728 182
imp 1727 1729
imp 273 1730
all 1731
all 1732
all 1733
all 1734
spec 287 268 579
spec 1735 122 1736
spec 1726 17 1737
spec 1709 107 1738
spec 1694 1 1739
spec 1680 5 1740
mp 1668 1741 579
mp 279 1742 579
mp 276 1743 579
mp 103 1664 1744
= 583 649
imp 1746 89
all 1747
imp 1748 89
= 1648 374
= 1652 374
imp 1751 1660
imp 1750 1752
imp 1749 1753
= 650 717
imp 1755 89
all 1756
imp 1757 89
+ 1685 268
= 1759 381
+ 1688 122
= 1761 381
imp 1762 182
imp 1760 1763
imp 1758 1764
all 1765
= 718 439
imp 1767 89
all 1768
imp 1769 89
+ 1699 374
= 1771 357
imp 1772 1705
imp 1770 1773
all 1774
all 1775
spec 1726 107 1737
spec 1776 17 1777
spec 1766 5 1778
spec 1754 1 1779
mp 273 1780 579
mp 276 1781 579
mp 279 1782 579
mp 182 1745 1783
refl 5
law 1785
subst 1656 5 1 1784 1786
refl 1
law 1788
subst 1655 1 5 1787 1789
refl 1632
law 1791
subst 1654 5 1 1790 1792
= 1 1674
refl 278
law 1795
subst 1794 278 268 579 1796
subst 1650 278 1632 1793 1797
subst 1649 268 1632 1798 579
mp 1633 1646 1799
mp 1631 579 1800
intro 1801
gen 1802
mp 1630 579 1803
intro 1804
dne 1805
mp 37 579 1806
intro 1807
gen 1808
mp 296 579 1809
intro 1810
dne 1811
intro 1812
mp 304 579 579
intro 1814
intro 1815
mp 306 579 1816
intro 1817
dne 1818
mp 304 1813 1819
intro 1820
mp 209 579 579
intro 1822
intro 1823
mp 306 579 1824
intro 1825
dne 1826
mp 209 1821 1827
intro 1828
mp 307 1829 579
intro 1830
mp 297 579 579
intro 1832
intro 1833
mp 299 579 1834
intro 1835
dne 1836
mp 297 1831 1837
intro 1838
mp 292 579 579
intro 1840
intro 1841
mp 299 579 1842
intro 1843
dne 1844
mp 292 1839 1845
intro 1846
mp 300 1847 579
intro 1848
intro 1849
gen 1850
gen 1851
gen 1852
gen 1853
mp 313 1628 1854
intro 1855
s 1648
+ 1857 1
= 1858 1648
imp 1859 89
all 1860
imp 1861 89
spec 167 275 579
+ 1674 1
= 1864 1648
imp 1865 89
all 1866
imp 1867 89
= 1858 1674
imp 1869 89
all 1870
imp 1871 89
* 649 107
+ 1873 268
s 1874
+ 1875 1
* 649 17
+ 1877 122
= 1876 1878
imp 1879 89
all 1880
imp 1881 89
+ 1878 1
= 1883 5
imp 1884 89
all 1885
imp 1886 89
= 1876 5
imp 1888 89
all 1889
imp 1890 89
imp 1887 1891
imp 1882 1892
* 717 122
+ 1894 374
s 1895
+ 1896 1
= 1897 17
imp 1898 89
all 1899
imp 1900 89
= 1897 5
imp 1902 89
all 1903
imp 1904 89
imp 103 1905
imp 1901 1906
all 1907
s 275
spec 120 1909 579
spec 1908 278 1910
spec 1893 275 1911
+ 1647 269
+ 1913 1
= 1914 1674
imp 1915 89
all 1916
imp 1917 89
= 1858 1913
imp 1919 89
all 1920
imp 1921 89
+ 1873 649
= 1876 1923
imp 1924 89
all 1925
imp 1926 89
+ 1923 1
= 1928 5
imp 1929 89
all 1930
imp 1931 89
imp 1932 1891
imp 1927 1933
+ 274 266
spec 1908 1935 1910
spec 1934 278 1936
+ 1647 266
+ 1938 1
= 1939 1913
imp 1940 89
all 1941
imp 1942 89
= 1858 1938
imp 1944 89
all 1945
imp 1946 89
+ 1873 269
= 1876 1948
imp 1949 89
all 1950
imp 1951 89
+ 1948 1
= 1953 5
imp 1954 89
all 1955
imp 1956 89
imp 1957 1891
imp 1952 1958
+ 274 205
spec 1908 1960 1910
spec 1959 1935 1961
= 1909 1960
= 1857 1
imp 1964 1891
spec 105 1909 579
spec 1965 1960 1966
= 1 1938
addS 274 107
law 1969
refl 1960
law 1971
subst 1968 1960 1909 1970 1972
mp 1963 1967 1973
mp 1947 1962 1974
+ 1647 1
= 1976 1647
imp 1977 89
all 1978
imp 1979 89
+ 1873 1
= 1981 1873
imp 1982 89
all 1983
imp 1984 89
= 583 5
imp 1986 89
all 1987
imp 1988 89
+ 1873 5
= 1953 1990
imp 1991 89
all 1992
imp 1993 89
imp 1989 1994
imp 1985 1995
+ 1894 1
= 1997 1894
imp 1998 89
all 1999
imp 2000 89
+ 1894 17
+ 2002 1
+ 1894 5
= 2003 2004
imp 2005 89
all 2006
imp 2007 89
imp 103 2008
imp 2001 2009
all 2010
* 439 268
+ 2012 1
= 2013 107
imp 2014 89
all 2015
imp 2016 89
+ 2012 17
+ 2018 1
= 2019 130
imp 2020 89
all 2021
imp 2022 89
imp 103 2023
imp 2017 2024
all 2025
all 2026
spec 139 274 579
spec 2027 274 2028
spec 2011 205 2029
spec 1996 266 2030
spec 92 274 579
mp 1980 2031 2032
mp 273 2033 579
mp 1943 1975 2034
mp 1922 1937 2035
+ 1673 1
= 2037 1674
imp 2038 89
all 2039
imp 2040 89
= 1914 1673
imp 2042 89
all 2043
imp 2044 89
= 1928 1877
imp 2046 89
all 2047
imp 2048 89
+ 1877 1
= 2050 5
imp 2051 89
all 2052
imp 2053 89
imp 2054 1932
imp 2049 2055
+ 1894 717
+ 2057 1
= 2058 17
imp 2059 89
all 2060
imp 2061 89
= 2058 5
imp 2063 89
all 2064
imp 2065 89
imp 103 2066
imp 2062 2067
all 2068
spec 120 1935 579
spec 2069 277 2070
spec 2056 278 2071
* 269 154
+ 2073 1
= 2074 1673
imp 2075 89
all 2076
imp 2077 89
= 1914 2073
imp 2079 89
all 2080
imp 2081 89
* 649 205
= 1928 2083
imp 2084 89
all 2085
imp 2086 89
+ 2083 1
= 2088 5
imp 2089 89
all 2090
imp 2091 89
imp 2092 1932
imp 2087 2093
* 266 6
spec 2069 2095 2070
spec 2094 277 2096
= 1935 2095
= 1913 1
imp 2099 1932
spec 105 1935 579
spec 2100 2095 2101
= 1 2073
mulS 266 5
law 2104
refl 2095
law 2106
subst 2103 2095 1935 2105 2107
mp 2098 2102 2108
mp 2082 2097 2109
= 583 269
imp 2111 89
all 2112
imp 2113 89
= 650 649
imp 2115 89
all 2116
imp 2117 89
= 460 5
imp 2119 89
all 2120
imp 2121 89
= 2088 1685
imp 2123 89
all 2124
imp 2125 89
imp 2122 2126
imp 2118 2127
= 718 717
imp 2129 89
all 2130
imp 2131 89
* 717 17
+ 2133 1
= 2134 1699
imp 2135 89
all 2136
imp 2137 89
imp 103 2138
imp 2132 2139
all 2140
+ 439 1
= 2142 107
imp 2143 89
all 2144
imp 2145 89
+ 440 1
= 2147 143
imp 2148 89
all 2149
imp 2150 89
imp 103 2151
imp 2146 2152
all 2153
all 2154
spec 152 266 579
spec 2155 266 2156
spec 2141 6 2157
spec 2128 1 2158
spec 92 266 579
mp 2114 2159 2160
mp 190 2161 579
mp 2078 2110 2162
mp 2045 2072 2163
= 278 278
spec 2039 17 579
mp 2165 2166 1796
intro 2167
mp 2041 2164 2168
mp 1918 2036 2169
mp 1872 1912 2170
= 278 275
= 1674 1
imp 2173 1887
spec 105 278 579
spec 2174 275 2175
= 1 1648
refl 275
law 2178
subst 2177 275 268 579 2179
subst 2173 268 275 2180 579
mp 2172 2176 2181
mp 1868 2171 2182
mp 1862 1863 2183
intro 2184
imp 182 89
spec 264 1 579
spec 263 5 2187
mp 2186 2188 579
mp 190 2185 2189
intro 2190
dne 2191
intro 2192
intro 2193
intro 2194
gen 2195
gen 2196
gen 2197
gen 2198
gen 2199
gen 2200
mp 288 1856 2201
intro 2202
imp 1655 89
spec 193 1 579
spec 192 5 2205
imp 116 89
imp 2207 1660
spec 184 5 579
spec 2208 1 2209
mp 178 2210 579
mp 182 2206 2211
imp 1472 116
spec 105 5 579
spec 2213 1 2214
subst 1655 1 5 579 1789
mp 99 2215 2216
mp 103 579 2217
intro 2218
mp 2204 2212 2219
intro 2220
gen 2221
gen 2222
mp 265 2203 2223
intro 2224
imp 238 89
all 2226
= 1429 17
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 337 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
* 171 5
spec 222 2238 579
spec 2237 17 2239
imp 345 89
all 2241
imp 2242 89
spec 2241 1 579
imp 1436 345
* 154 268
s 2246
= 7 2247
imp 2248 89
all 2249
imp 2250 89
* 2247 1
+ 2252 5
= 2253 374
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
* 1 2247
+ 2261 5
= 374 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2251 2267
imp 2268 89
imp 2260 2269
all 2270
= 231 381
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 229 2276
imp 2277 89
= 381 240
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 229 2283
imp 2284 89
imp 2278 2285
all 2286
all 2287
spec 251 107 579
spec 2288 17 2289
spec 2271 5 2290
spec 2245 1 2291
mp 238 2292 579
mp 247 2244 2293
intro 2294
mp 2243 579 2295
intro 2296
gen 2297
mp 2227 2240 2298
intro 2299
dne 2300
gen 2301
gen 2302
gen 2303
mp 258 2225 2304
intro 2305
mp 237 579 1585
intro 2307
dne 2308
mp 229 579 2309
mp 235 579 579
intro 2311
intro 2312
mp 237 579 2313
intro 2314
dne 2315
spec 328 1 579
= 268 1
= 1 1598
subst 2319 231 122 579 1609
subst 2318 231 240 1610 2320
mp 241 2317 2321
intro 2322
mp 330 579 2323
intro 2324
gen 2325
mp 234 2316 2326
intro 2327
dne 2328
mp 244 2310 2329
intro 2330
intro 2331
gen 2332
gen 2333
gen 2334
gen 2335
mp 252 2306 2336
intro 2337
= 211 154
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 209 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 221 2348
all 2349
= 7 154
imp 2351 89
all 2352
imp 2353 89
* 154 1
+ 2355 5
= 2356 0
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2354 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
ind 221
+ 58 0
= 2368 0
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 203 2373
imp 2374 89
spec 2364 0 579
spec 203 1 579
mp 203 579 2377
* 171 0
+ 2379 0
= 2380 0
spec 2370 0 579
* 6 0
+ 2383 0
= 2384 1
mul0 171
law 2386
add0 2379
law 2388
subst 2385 2379 0 2387 2389
mp 2381 2382 2390
intro 2391
mp 2372 2378 2392
intro 2393
mp 2375 2376 2394
intro 2395
mp 2366 2367 2396
= 7 266
imp 2398 89
all 2399
imp 2400 89
+ 277 5
= 2402 205
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
mp 215 579 579
intro 2413
intro 2414
mp 217 579 2415
intro 2416
dne 2417
= 7 269
imp 2419 89
all 2420
imp 2421 89
+ 1651 5
= 2423 266
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 6 205
imp 2434 89
s 154
+ 2436 1
= 2437 266
imp 2438 89
all 2439
imp 2440 89
+ 277 154
= 2442 205
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2441 2447
imp 2448 89
spec 2431 6 579
= 155 266
imp 2451 89
all 2452
imp 2453 89
= 154 1
imp 2455 89
s 205
+ 2457 1
= 2458 5
imp 2459 89
all 2460
imp 2461 89
imp 2456 2462
imp 2122 2463
spec 193 6 579
spec 2464 205 2465
mp 2454 2466 579
mp 2435 2467 579
mp 2441 579 2468
+ 210 6
= 2470 154
spec 2444 1 579
+ 274 154
= 2473 1
s 211
s 1632
= 2476 171
refl 2475
law 2478
subst 2477 211 17 579 2479
addS 210 5
law 2481
subst 2474 2475 154 2480 2482
mp 2471 2472 2483
intro 2484
mp 2446 2469 2485
intro 2486
mp 2449 2450 2487
intro 2488
mp 2433 579 2489
intro 2490
= 199 266
imp 2492 89
all 2493
imp 2494 89
+ 277 0
= 2496 205
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
spec 2431 0 579
spec 203 107 579
mp 2495 579 2505
* 205 171
+ 2507 0
= 2508 154
spec 2498 171 579
+ 2095 0
= 2511 1
+ 210 205
= 1935 1
+ 64 1
+ 64 154
= 2515 2516
= 1 266
= 1 154
refl 6
law 2520
subst 2519 6 205 579 2521
refl 205
law 2523
subst 2518 205 6 2522 2524
+ 58 6
refl 2526
law 2527
subst 2517 6 205 2525 2528
subst 2514 2470 154 2483 2529
mulS 205 1
law 2531
add0 2507
law 2533
subst 2512 2507 2513 2532 2534
subst 2512 2513 154 2530 2535
mp 2509 2510 2536
intro 2537
mp 2500 2506 2538
intro 2539
mp 2503 2504 2540
intro 2541
mp 2433 579 2542
intro 2543
mp 2435 2491 2544
intro 2545
dne 2546
mp 2433 579 2547
intro 2548
gen 2549
mp 214 2418 2550
intro 2551
dne 2552
intro 2553
mp 217 579 1824
intro 2555
dne 2556
mp 209 2554 2557
mp 2412 579 2558
intro 2559
gen 2560
mp 220 579 2561
intro 2562
dne 2563
intro 2564
gen 2565
mp 2350 2397 2566
gen 2567
mp 223 2338 2568
intro 2569
imp 97 203
spec 161 0 579
spec 2571 1 2572
spec 97 1 579
mp 97 2573 2574
gen 2575
mp 204 2570 2576
intro 2577
= 155 17
imp 2579 89
all 2580
imp 2581 89
spec 167 5 579
= 460 17
imp 2584 89
all 2585
imp 2586 89
imp 103 2122
imp 2587 2588
= 267 17
imp 2590 89
all 2591
imp 2592 89
= 267 5
imp 2594 89
all 2595
imp 2596 89
imp 103 2597
imp 2593 2598
all 2599
spec 120 6 579
spec 2600 1 2601
spec 2589 5 2602
imp 1472 89
imp 2604 2122
imp 116 2605
spec 193 5 579
spec 2606 1 2607
mp 103 2608 579
mp 186 2609 579
mp 190 2603 2610
mp 182 2611 579
mp 2582 2583 2612
intro 2613
dne 2614
intro 2615
intro 2616
gen 2617
gen 2618
mp 198 2578 2619
intro 2620
spec 176 1 579
mp 170 2622 579
= 267 107
imp 2624 89
all 2625
imp 2626 89
spec 2625 1 579
+ 266 5
= 2629 1
= 1 107
= 1 128
refl 130
law 2633
subst 2632 130 17 579 2634
refl 17
law 2636
subst 2631 17 130 2635 2637
= 2629 123
subst 1656 5 171 579 1786
+ 51 1635
+ 107 171
+ 122 6
= 1 2643
= 2643 1
+ 107 199
+ 51 5
+ 122 2647
= 2648 1
+ 51 108
+ 122 5
+ 51 2651
= 2652 199
= 123 1634
spec 15 107 579
spec 2654 1 2655
refl 2650
law 2657
subst 2653 108 1635 2656 2658
+ 122 199
+ 51 123
= 2660 2661
+ 268 8
+ 268 1
+ 5 2664
= 2663 2665
all 2666
spec 34 107 579
spec 2667 51 2668
spec 2662 1 2669
subst 2649 2650 2641 2659 2670
= 2643 123
= 6 1
+ 1 51
spec 15 1 579
spec 14 51 2675
+ 5 51
= 1 2677
= 2677 1
+ 1 0
s 2680
+ 5 0
s 2682
= 2683 171
add0 1
law 2685
refl 2681
law 2687
subst 2684 2680 1 2686 2688
addS 1 0
law 2690
subst 2679 2681 171 2689 2691
refl 2674
law 2693
subst 2678 2674 171 2692 2694
subst 2673 2674 199 2676 2695
refl 2642
law 2697
subst 2672 171 199 2696 2698
subst 2645 2646 2641 2671 2699
subst 2644 2642 2641 2700 2698
+ 51 107
+ 2702 1
+ 51 122
+ 2704 5
= 2705 1
+ 2704 1
= 2707 2661
+ 2647 1
+ 51 8
= 2709 2710
all 2711
spec 23 51 579
spec 2712 107 2713
spec 2708 1 2714
subst 2706 2650 2641 2659 2715
= 2629 13
= 266 1
+ 107 51
spec 2654 51 2655
+ 122 51
= 1 2721
= 2721 1
+ 107 0
s 2724
+ 122 0
s 2726
= 2727 171
add0 107
law 2729
refl 2725
law 2731
subst 2728 2724 107 2730 2732
addS 107 0
law 2734
subst 2723 2725 205 2733 2735
refl 2719
law 2737
subst 2722 2719 205 2736 2738
subst 2718 2719 2702 2720 2739
refl 460
law 2741
subst 2717 205 2702 2740 2742
subst 2630 2703 2641 2716 2743
subst 2630 2641 2642 2701 2744
subst 2639 171 5 2640 2745
subst 2630 130 17 2638 2746
mp 2584 2628 2747
intro 2748
mp 2627 579 2749
intro 2750
gen 2751
mp 174 2623 2752
intro 2753
dne 2754
mp 2587 579 2755
intro 2756
= 107 1
= 107 108
subst 1655 1 0 579 1789
= 1 2724
+ 17 0
add0 17
law 2763
refl 2762
law 2765
subst 2761 2762 17 2764 2766
subst 2759 0 1 2760 2767
subst 2758 25 5 579 2768
mp 37 579 2769
intro 2770
dne 2771
mp 2587 579 2772
intro 2773
mp 170 2757 2774
intro 2775
dne 2776
mp 2587 579 2777
intro 2778
gen 2779
mp 102 579 2780
intro 2781
dne 2782
intro 2783
intro 2784
gen 2785
gen 2786
mp 194 2621 2787
intro 2788
imp 190 89
= 8 154
imp 2791 89
all 2792
imp 2793 89
imp 2790 2794
all 2795
imp 184 2796
all 2797
imp 97 89
= 8 0
imp 2800 89
all 2801
imp 2802 89
imp 2799 2803
all 2804
ind 184
mp 97 579 2574
intro 2807
dne 2808
intro 2809
gen 2810
mp 2805 2806 2811
= 25 205
imp 2813 89
all 2814
imp 2815 89
= 8 266
imp 2817 89
all 2818
imp 2819 89
spec 161 1 579
spec 160 17 2821
= 123 5
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
= 8 122
imp 2828 89
all 2829
imp 2830 89
imp 2827 2831
spec 2832 1 579
= 267 6
imp 2834 89
all 2835
imp 2836 89
imp 2826 2837
spec 161 17 579
spec 2838 1 2839
mp 116 2840 579
subst 2597 171 5 2640 2841
mp 2587 579 2842
intro 2843
mp 2207 2833 2844
mp 1660 2822 2845
subst 2820 171 5 2640 2846
mp 2816 579 2847
intro 2848
gen 2849
mp 174 2623 2850
intro 2851
dne 2852
mp 2794 579 2853
intro 2854
= 8 205
imp 2856 89
all 2857
imp 2858 89
spec 97 6 579
subst 2859 0 1 2760 2860
mp 2794 579 2861
intro 2862
mp 170 2855 2863
intro 2864
dne 2865
intro 2866
gen 2867
intro 2868
gen 2869
mp 2798 2812 2870
mp 185 2789 2871
intro 2872
= 171 0
imp 2874 89
= 6 171
imp 2876 89
all 2877
imp 2878 89
imp 2875 2879
imp 176 2880
all 2881
= 0 0
imp 2883 89
= 0 171
imp 2885 89
all 2886
imp 2887 89
imp 2884 2888
ind 176
refl 0
law 2891
mp 2883 579 2892
intro 2893
dne 2894
intro 2895
mp 2889 2890 2896
= 171 171
spec 2877 1 579
refl 171
law 2900
mp 2898 2899 2901
intro 2902
intro 2903
intro 2904
gen 2905
mp 2882 2897 2906
mp 177 2873 2907
intro 2908
nz 1
law 2910
+ 5 171
= 2912 2682
+ 1 6
= 2914 2680
= 6 0
imp 2915 2916
+ 1 154
= 2918 13
= 154 5
imp 2919 2920
all 2921
spec 46 171 579
spec 2922 0 2923
spec 2917 5 2924
+ 17 6
= 2926 1
+ 154 5
= 2928 1
= 1 2762
add0 5
law 2931
refl 2682
law 2933
subst 2930 2682 5 2932 2934
subst 2929 5 2682 2935 579
+ 51 13
= 1 2928
+ 51 17
+ 2939 5
= 2940 1
+ 51 18
= 2942 199
= 25 42
spec 15 5 579
spec 2944 1 2945
refl 2710
law 2947
subst 2943 8 13 2946 2948
+ 2939 1
+ 51 25
= 2950 2951
spec 2712 5 2713
spec 2952 1 2953
subst 2941 2710 2937 2949 2954
= 2928 13
spec 2944 51 2945
+ 17 51
= 1 2958
= 2958 1
s 2762
= 2961 171
refl 2683
law 2963
subst 2962 2682 5 2932 2964
addS 5 0
law 2966
subst 2960 2683 6 2965 2967
refl 2677
law 2969
subst 2959 2677 6 2968 2970
subst 2455 2677 2647 2957 2971
refl 7
law 2973
subst 2956 6 2647 2972 2974
subst 2929 2709 2937 2955 2975
subst 2938 7 2937 2976 2974
+ 5 199
+ 17 2647
= 2979 1
+ 17 199
= 2981 2951
+ 107 8
+ 5 108
= 2983 2984
all 2985
spec 34 5 579
spec 2986 51 2987
spec 2982 1 2988
subst 2980 2710 2937 2949 2989
= 2926 25
refl 2912
law 2992
subst 2991 171 199 2696 2993
subst 2927 2978 2937 2990 2994
subst 2927 2937 7 2977 2995
subst 2927 7 2682 2936 2996
mp 2913 2925 2997
mp 2874 2911 2998
mp 89 579 2999
intro 3000
gen 3001
mp 165 579 3002
intro 3003
dne 3004
intro 3005
gen 3006
mp 168 2909 3007
intro 3008
= 460 154
imp 3010 89
all 3011
imp 3012 89
spec 3011 1 579
+ 205 5
= 3015 171
= 1 130
refl 25
law 3018
subst 3017 25 5 579 3019
subst 1656 5 25 3020 1786
= 3015 1
+ 51 42
s 25
s 130
= 1 3025
= 3025 1
+ 42 51
+ 5 107
+ 3029 51
= 3030 1
+ 1 2939
= 2978 2710
spec 34 1 579
spec 33 51 3034
spec 3033 17 3035
+ 1 2958
+ 5 2719
= 3038 8
= 108 1635
spec 15 17 579
spec 3040 51 3041
refl 3037
law 3043
subst 3039 2958 2939 3042 3044
+ 3029 1
= 3046 2984
spec 23 1 579
spec 22 17 3048
spec 3047 51 3049
subst 3031 3037 3032 3045 3050
subst 3031 3032 3023 3036 3051
s 42
= 1 3030
+ 42 0
s 3055
+ 3029 0
s 3057
= 3058 171
add0 42
law 3060
refl 3056
law 3062
subst 3059 3055 42 3061 3063
addS 42 0
law 3065
subst 3031 3056 3053 3064 3066
refl 3028
law 3068
subst 3054 3028 3053 3067 3069
= 3025 171
spec 3040 1 3041
refl 3024
law 3073
subst 3071 25 42 3072 3074
subst 3027 3053 3028 3070 3075
subst 3027 3028 3023 3052 3076
subst 3026 3024 3023 3077 3074
+ 2702 5
= 3079 1
+ 51 130
= 3081 199
refl 2951
law 3083
subst 3082 25 42 3072 3084
= 2703 2650
spec 2712 17 2713
spec 3086 1 3087
subst 3080 2951 3023 3085 3088
= 3015 13
= 205 1
= 1 2719
= 2719 1
= 2725 171
refl 2961
law 3095
subst 3094 2762 17 2764 3096
addS 17 0
law 3098
subst 3093 2961 154 3097 3099
refl 2958
law 3101
subst 3092 2958 154 3100 3102
subst 3091 2958 2939 3042 3103
refl 155
law 3105
subst 3090 154 2939 3104 3106
subst 3022 2950 3023 3089 3107
subst 3022 3023 3024 3078 3108
subst 3016 25 5 3021 3109
mp 156 3014 3110
intro 3111
mp 3013 579 3112
intro 3113
gen 3114
mp 102 579 3115
intro 3116
dne 3117
intro 3118
gen 3119
gen 3120
mp 162 3009 3121
intro 3122
* 268 107
+ 3124 1
= 3125 141
imp 3126 89
all 3127
imp 3128 89
* 374 122
+ 3130 1
= 3131 3124
imp 3132 89
all 3133
imp 3134 89
* 5 107
* 122 1
+ 3136 3137
+ 3124 3138
= 3139 141
spec 3133 3138 579
* 17 122
+ 3142 64
+ 3130 3143
* 1 107
= 3144 3145
+ 268 5
+ 374 17
= 1 3148
refl 3147
law 3150
subst 3149 3147 122 579 3151
subst 1600 122 3147 3152 1602
* 3148 5
+ 3142 3154
+ 3130 3155
* 3148 1
= 3156 3157
= 1 2651
refl 108
law 3160
subst 3159 108 17 579 3161
subst 2631 17 108 3162 2637
= 3156 1
* 1 268
* 107 268
+ 3136 3166
+ 3165 3167
+ 64 3168
* 3147 108
* 3148 2651
= 1 3171
= 3171 1
+ 5 268
* 3174 1635
+ 17 374
+ 5 122
* 3176 3177
= 3178 1
+ 64 3136
+ 3165 3166
+ 3180 3181
* 5 17
+ 3183 3142
* 5 374
* 122 374
+ 3185 3186
+ 3184 3187
= 3188 1
+ 3136 3181
+ 64 3190
+ 3142 3187
+ 3183 3192
+ 3183 1
= 3193 3194
+ 3185 1
+ 3142 3196
+ 3142 1
+ 3185 3198
= 3197 3199
+ 3166 8
+ 3166 1
+ 5 3202
= 3201 3203
all 3204
spec 34 3136 579
spec 3205 3165 3206
spec 3200 3166 3207
refl 3191
law 3209
subst 3195 3190 3168 3208 3210
+ 3184 1
+ 3183 3198
= 3212 3213
* 17 107
+ 3215 5
+ 3216 1
+ 3215 8
= 3217 3218
all 3219
spec 23 64 579
spec 3220 3136 3221
spec 3214 3181 3222
subst 3189 3191 3169 3211 3223
* 5 1635
* 268 1635
+ 3225 3226
* 17 3177
* 374 3177
+ 3228 3229
= 3230 1
+ 3180 3226
+ 3184 3229
= 3233 3212
= 3229 1
* 268 1
+ 3236 3124
* 374 5
+ 3238 3130
= 3239 1
+ 3165 3124
+ 3185 3130
= 3242 3196
* 374 1
* 1 374
= 3244 3245
spec 66 268 579
spec 3246 107 3247
refl 3241
law 3249
subst 3243 3124 3166 3248 3250
+ 1 3130
= 3239 3252
spec 3246 1 3247
refl 3237
law 3255
subst 3253 3236 3165 3254 3256
subst 3240 3241 3181 3251 3257
* 374 8
+ 3238 3244
= 3259 3260
* 381 8
* 381 5
* 381 1
+ 3263 3264
= 3262 3265
all 3266
spec 74 268 579
spec 3267 1 3268
spec 3261 107 3269
subst 3235 3237 3181 3258 3270
refl 3232
law 3272
subst 3234 3226 3181 3271 3273
+ 1 3229
= 3230 3275
= 3228 1
+ 59 3136
+ 69 3142
+ 1 3142
= 3279 3280
* 1 17
= 70 3282
spec 66 5 579
spec 3283 1 3284
refl 3278
law 3286
subst 3281 59 64 3285 3287
* 107 8
* 107 1
+ 143 3290
= 3289 3291
all 3292
spec 74 5 579
spec 3293 1 3294
spec 72 107 3295
subst 3277 3278 3180 3288 3296
refl 3227
law 3298
subst 3276 3225 3180 3297 3299
subst 3231 3232 3182 3274 3300
* 3176 1
+ 70 3244
= 3302 3303
* 130 1
+ 3290 59
= 3305 3306
all 3307
spec 80 5 579
spec 3308 268 3309
spec 3304 1635 3310
subst 3179 3227 3182 3301 3311
subst 3179 3182 3169 3224 3312
* 3174 108
* 3176 2651
= 3315 3302
refl 3314
law 3317
subst 3316 108 1635 2656 3318
* 1 2651
= 3171 3320
+ 374 1
+ 1 374
= 3322 3323
spec 15 268 579
spec 3324 5 3325
refl 3170
law 3327
subst 3321 3147 3174 3326 3328
subst 3173 3314 3175 3319 3329
subst 3173 3175 3169 3313 3330
subst 3172 3170 3169 3331 3328
+ 3165 3136
+ 64 3333
+ 3166 3334
+ 3185 3142
+ 3183 3336
+ 3186 3337
= 3338 1
+ 3166 3333
+ 64 3340
+ 3186 3336
+ 3183 3342
= 3343 3194
= 3342 1
+ 3166 3136
+ 3165 3346
+ 3186 3142
+ 3185 3348
= 3349 3196
+ 3186 1
+ 1 3186
= 3351 3352
spec 15 3166 579
spec 3353 3136 3354
refl 3347
law 3356
subst 3350 3346 3167 3355 3357
+ 3186 3196
+ 3185 3351
= 3359 3360
* 268 381
+ 3362 8
+ 3362 1
+ 5 3364
= 3363 3365
all 3366
spec 34 3166 579
spec 3367 3165 3368
spec 3361 3136 3369
subst 3345 3347 3168 3358 3370
refl 3341
law 3372
subst 3344 3340 3168 3371 3373
+ 3186 3194
+ 3183 3351
= 3375 3376
spec 3367 64 3368
spec 3377 3333 3378
subst 3339 3341 3169 3374 3379
* 3147 1
+ 3136 3381
+ 3166 3382
+ 3186 3155
= 3384 3351
= 3155 1
+ 64 3165
+ 3136 3387
+ 3183 3185
+ 3142 3389
= 3390 1
+ 3136 3165
+ 64 3392
+ 3142 3185
+ 3183 3394
= 3395 3194
= 3198 3280
spec 15 3136 579
spec 3397 3165 3398
refl 3393
law 3400
subst 3396 3392 3333 3399 3401
+ 3142 3194
= 3403 3213
spec 3205 64 3206
spec 3404 3165 3405
subst 3391 3393 3334 3402 3406
= 3155 3198
= 3154 1
* 3174 1
* 3176 5
= 3411 1
+ 59 3236
+ 69 3238
= 3414 1
+ 64 3236
+ 3183 3238
= 3417 3194
refl 3416
law 3419
subst 3418 3236 3165 3254 3420
+ 1 3238
= 3414 3422
refl 3413
law 3424
subst 3423 59 64 3285 3425
subst 3415 3416 3387 3421 3426
spec 3304 1 3310
subst 3412 3413 3387 3427 3428
= 3154 64
refl 3381
law 3431
subst 3430 3147 3174 3326 3432
subst 3409 3410 3387 3429 3433
refl 3382
law 3435
subst 3408 3381 3387 3434 3436
subst 3386 3388 3334 3407 3437
refl 3383
law 3439
subst 3385 3382 3334 3438 3440
+ 1 3155
= 3156 3442
+ 3124 3382
refl 3444
law 3445
subst 3443 3124 3166 3248 3446
subst 3164 3383 3335 3441 3447
subst 3164 3335 3169 3380 3448
subst 3164 3169 3170 3332 3449
subst 3158 108 17 3163 3450
subst 3146 3147 122 3153 3451
mp 3140 3141 3452
intro 3453
mp 3135 579 3454
intro 3455
gen 3456
mp 111 579 3457
intro 3458
dne 3459
mp 3129 579 3460
intro 3461
gen 3462
mp 126 579 3463
intro 3464
dne 3465
intro 3466
intro 3467
gen 3468
gen 3469
gen 3470
gen 3471
mp 153 3123 3472
intro 3473
+ 268 107
+ 3475 1
= 3476 128
imp 3477 89
all 3478
imp 3479 89
+ 374 122
+ 3481 1
= 3482 3475
imp 3483 89
all 3484
imp 3485 89
+ 3475 8
= 3487 128
spec 3484 8 579
+ 3481 18
= 3490 1635
+ 3148 1
= 3490 3492
= 3490 1
+ 107 268
+ 5 3495
+ 1 3496
+ 3147 108
+ 3148 2651
= 1 3499
= 3499 1
+ 3174 1635
+ 3176 3177
= 3503 1
+ 1 3495
+ 5 3505
spec 2986 1 2987
spec 32 3495 3507
+ 268 1635
+ 5 3509
+ 374 3177
+ 17 3511
= 3512 25
= 3511 1
+ 1 3475
+ 5 3481
= 3516 8
spec 3324 107 3325
refl 3515
law 3519
subst 3517 3475 3495 3518 3520
+ 374 8
+ 5 3322
= 3522 3523
+ 381 8
+ 381 1
+ 5 3526
= 3525 3527
all 3528
spec 34 268 579
spec 3529 1 3530
spec 3524 107 3531
subst 3514 3515 3505 3521 3532
refl 3510
law 3534
subst 3513 3509 3505 3533 3535
+ 3176 1
+ 17 3322
= 3537 3538
+ 130 1
= 3540 2983
all 3541
spec 23 5 579
spec 3542 268 3543
spec 3539 1635 3544
subst 3504 3510 3506 3536 3545
subst 3504 3506 3497 3508 3546
+ 3174 108
+ 3176 2651
= 3549 3537
refl 3548
law 3551
subst 3550 108 1635 2656 3552
+ 1 2651
= 3499 3554
refl 3498
law 3556
subst 3555 3147 3174 3326 3557
subst 3501 3548 3502 3553 3558
subst 3501 3502 3497 3547 3559
subst 3500 3498 3497 3560 3557
+ 3495 13
+ 122 374
+ 5 17
+ 3563 3564
= 3565 1
+ 1 3174
+ 107 3567
+ 5 3176
+ 122 3569
= 3570 1
+ 107 3174
+ 1 3572
+ 122 3176
+ 5 3574
= 3575 8
+ 122 25
+ 17 123
= 3577 3578
spec 2667 5 2668
spec 3579 268 3580
refl 3573
law 3582
subst 3576 3572 3496 3581 3583
+ 122 8
+ 5 123
= 3585 3586
spec 2667 1 2668
spec 3587 3174 3588
subst 3571 3573 3497 3584 3589
+ 268 13
+ 107 3591
+ 374 3564
+ 122 3593
= 3594 123
= 3593 1
+ 1 3147
+ 5 3148
= 3598 8
refl 3597
law 3600
subst 3599 3147 3174 3326 3601
spec 3524 5 3531
subst 3596 3597 3567 3602 3603
refl 3592
law 3605
subst 3595 3591 3567 3604 3606
+ 3563 1
+ 122 3322
= 3608 3609
+ 3147 1
= 3611 2663
all 3612
spec 23 107 579
spec 3613 268 3614
spec 3610 13 3615
subst 3566 3592 3568 3607 3616
subst 3566 3568 3497 3590 3617
+ 3495 8
+ 3563 18
= 3620 3608
refl 3619
law 3622
subst 3621 8 13 2946 3623
+ 1 18
= 3490 3625
refl 3487
law 3627
subst 3626 3475 3495 3518 3628
subst 3494 3619 3562 3624 3629
subst 3494 3562 3497 3618 3630
subst 3494 3497 3498 3561 3631
subst 3493 108 17 3163 3632
subst 3491 3147 122 3153 3633
mp 3488 3489 3634
intro 3635
mp 3486 579 3636
intro 3637
gen 3638
mp 111 579 3639
intro 3640
dne 3641
mp 3480 579 3642
intro 3643
gen 3644
mp 126 579 3645
intro 3646
dne 3647
intro 3648
intro 3649
gen 3650
gen 3651
gen 3652
gen 3653
mp 140 3474 3654
intro 3655
= 123 17
imp 3657 89
all 3658
imp 3659 89
= 2664 107
imp 3661 89
all 3662
imp 3663 89
= 3585 17
spec 3662 8 579
+ 268 18
= 3667 1
= 3667 13
= 1 122
+ 268 17
= 1 3671
refl 2651
law 3673
subst 3672 2651 107 579 3674
refl 107
law 3676
subst 3670 107 2651 3675 3677
+ 1 3177
+ 2651 1
+ 3671 5
= 1 3681
= 3681 1
+ 3177 1
+ 17 268
+ 3685 5
= 3686 1
+ 5 1634
spec 32 122 3507
+ 17 3147
= 3690 25
= 2664 1639
spec 15 122 579
spec 3692 1 3693
refl 3586
law 3695
subst 3691 123 1634 3694 3696
+ 3685 1
+ 17 2664
= 3698 3699
spec 3542 122 3543
spec 3700 1 3701
subst 3687 3586 3688 3697 3702
subst 3687 3688 3679 3689 3703
= 3681 13
spec 3692 5 3693
refl 3680
law 3707
subst 3705 2651 3177 3706 3708
subst 3683 3684 3679 3704 3709
subst 3682 3680 3679 3710 3708
+ 122 13
+ 268 3564
= 3713 1
+ 5 3671
= 3715 8
refl 3554
law 3717
subst 3716 2651 3177 3706 3718
all 3524
spec 34 122 579
spec 3720 1 3721
spec 2666 5 3722
subst 3714 3554 3679 3719 3723
= 3667 2664
refl 3585
law 3726
subst 3725 8 13 2946 3727
subst 3668 3712 3679 3724 3728
subst 3668 3679 3680 3711 3729
subst 3669 2651 107 3678 3730
subst 3668 108 17 3163 3731
mp 3665 3666 3732
intro 3733
mp 3664 579 3734
intro 3735
gen 3736
mp 111 579 3737
intro 3738
dne 3739
mp 3660 579 3740
intro 3741
gen 3742
mp 111 579 3743
intro 3744
dne 3745
intro 3746
intro 3747
gen 3748
gen 3749
gen 3750
mp 121 3656 3751
intro 3752
= 2682 1
spec 101 0 579
= 2762 1
subst 3756 5 1 579 2932
mp 3754 3755 3757
intro 3758
intro 3759
gen 3760
gen 3761
mp 106 3753 3762
intro 3763
spec 95 1 579
spec 3 1 579
mp 3 3765 3766
intro 3767
gen 3768
mp 98 3764 3769
intro 3770
= 2680 1
spec 90 0 579
mp 3772 3773 2686
intro 3774
gen 3775
mp 93 3771 3776
intro 3777
* 69 171
* 5 171
* 17 3780
= 3779 3781
imp 84 3782
all 3783
* 59 0
* 1 0
* 5 3786
= 3785 3787
ind 84
* 69 0
= 3790 1
= 0 1
* 5 0
* 17 0
= 3794 70
= 1 3793
mul0 1
law 3797
refl 3786
law 3799
subst 3796 3786 0 3798 3800
refl 3793
law 3802
subst 3795 0 3786 3801 3803
= 1 3794
mul0 5
law 3806
subst 3805 3793 0 3807 3803
subst 3792 3793 3787 3804 3808
mul0 59
law 3810
subst 3791 0 3787 3809 3811
mp 3788 3789 3812
* 107 17
* 3814 6
= 3815 1
+ 82 69
* 3814 5
+ 3818 3814
= 3819 1
+ 83 69
* 107 69
+ 3822 3814
= 3823 1
+ 59 5
* 17 3825
+ 69 17
* 107 3827
= 3828 3290
* 17 6
= 1 3830
mulS 5 1
law 3832
refl 3780
law 3834
subst 3831 3780 3825 3833 3835
refl 3826
law 3837
subst 3829 3825 3780 3836 3838
= 1 3828
+ 69 1
* 107 3841
+ 3822 3290
= 3842 3843
* 122 8
* 122 5
+ 3846 3137
= 3845 3847
all 3848
spec 74 17 579
spec 3849 59 3850
spec 3844 5 3851
subst 3840 3826 3821 3852 3838
subst 3824 3826 3781 3839 3853
+ 1 3814
= 3819 3855
refl 3817
law 3857
subst 3856 82 83 579 3858
subst 3820 3821 3781 3854 3859
mulS 69 1
law 3861
subst 3816 3817 3781 3860 3862
intro 3863
gen 3864
mp 3784 3813 3865
gen 3866
gen 3867
mp 87 3778 3868
intro 3869
+ 107 17
* 3871 5
= 3872 1
* 1 18
* 5 3871
= 3875 1
+ 3282 64
+ 3136 3183
= 3878 1
+ 70 64
+ 143 3183
+ 143 1
= 3881 3882
spec 66 1 579
spec 65 5 3884
refl 3880
law 3886
subst 3883 64 59 3885 3887
+ 1 3183
= 3878 3889
spec 65 17 3884
refl 3877
law 3892
subst 3890 3282 70 3891 3893
subst 3879 3880 77 3888 3894
* 5 108
+ 3136 59
= 3896 3897
spec 74 1 579
spec 73 17 3899
spec 3898 5 3900
subst 3876 3877 77 3895 3901
* 3871 1
* 1 3871
= 3903 3904
spec 66 18 579
spec 3905 1 3906
subst 3873 3874 77 3902 3907
gen 3908
gen 3909
gen 3910
mp 81 3870 3911
intro 3912
* 17 2912
* 17 171
+ 69 3915
= 3914 3916
imp 72 3917
all 3918
* 5 2680
+ 59 3793
= 3920 3921
ind 72
* 17 2682
= 3924 1
= 69 1
+ 59 0
+ 69 0
= 3928 3841
refl 3927
law 3930
subst 3929 0 3793 3808 3931
= 1 3928
add0 59
law 3934
subst 3933 3927 59 3935 3931
subst 3926 3927 3921 3932 3936
= 3924 70
refl 3920
law 3939
subst 3938 2680 1 2686 3940
subst 3925 59 3921 3937 3941
mp 3922 3923 3942
* 107 2926
= 3944 1
* 17 9
s 18
* 107 3947
= 3948 1
+ 68 17
* 107 18
+ 3951 107
= 3952 1
+ 71 17
+ 3814 143
+ 3955 107
= 3956 1
+ 70 17
+ 69 3958
+ 143 107
+ 3814 3960
+ 3814 1
= 3961 3962
* 107 6
= 1 3964
mulS 17 1
law 3966
refl 3915
law 3968
subst 3965 3915 3958 3967 3969
refl 3959
law 3971
subst 3963 3958 3915 3970 3972
+ 3955 1
+ 3814 3882
= 3974 3975
* 122 107
+ 3977 5
+ 3978 1
+ 3977 8
= 3979 3980
all 3981
spec 23 69 579
spec 3982 70 3983
spec 3976 17 3984
subst 3957 3959 3916 3973 3985
= 3952 1635
refl 3950
law 3988
subst 3987 68 71 579 3989
subst 3953 3954 3916 3986 3990
mulS 17 8
law 3992
subst 3949 3950 3916 3991 3993
= 3944 3290
addS 5 1
law 3996
refl 3914
law 3998
subst 3995 2912 9 3997 3999
subst 3945 3946 3916 3994 4000
intro 4001
gen 4002
mp 3919 3943 4003
gen 4004
gen 4005
mp 75 3913 4006
intro 4007
= 3780 2238
imp 65 4009
all 4010
= 3786 48
ind 65
= 3793 1
* 0 5
= 1 4015
spec 49 1 579
refl 48
law 4018
subst 4016 48 0 4017 4019
subst 4014 0 48 4020 3798
mp 4012 4013 4021
= 3830 1
= 3827 1
+ 64 5
* 6 17
= 1 4026
spec 62 1 579
spec 61 5 4028
refl 2238
law 4030
subst 4027 2238 4025 4029 4031
= 3827 42
refl 3825
law 4034
subst 4033 59 64 579 4035
subst 4024 4025 2238 4032 4036
subst 4023 3825 2238 4037 3833
intro 4038
gen 4039
mp 4011 4022 4040
gen 4041
mp 67 4008 4042
intro 4043
* 6 171
+ 3780 171
= 4045 4046
imp 61 4047
all 4048
+ 3786 0
= 2379 4050
ind 61
= 2383 1
+ 3793 0
= 1 4054
add0 3786
law 4056
refl 4050
law 4058
subst 4055 4050 3786 4057 4059
subst 3792 3786 4050 4060 3801
subst 4053 0 4050 4061 2387
mp 4051 4052 4062
* 154 6
= 4064 1
* 154 5
+ 4066 154
= 4067 1
+ 60 6
+ 69 5
+ 4070 154
= 4071 1
+ 60 5
s 4073
+ 4070 17
s 4075
= 4076 1
+ 3825 1
s 4078
+ 3827 5
s 4080
= 4081 1
+ 3825 171
+ 3827 6
= 4084 2914
refl 4083
law 4086
subst 4085 3825 3780 3836 4087
= 1 4084
addS 3825 1
law 4090
subst 4089 4083 4079 4091 4087
subst 4082 4083 4046 4088 4092
= 4076 171
+ 4070 1
+ 3841 5
= 4095 4096
+ 3814 5
+ 4098 1
+ 3962 5
= 4099 4100
all 4101
spec 29 59 579
spec 4102 1 4103
spec 4097 5 4104
refl 4074
law 4106
subst 4094 4073 4078 4105 4107
subst 4077 4079 4046 4093 4108
addS 60 5
law 4110
subst 4072 4074 4046 4109 4111
= 4067 2918
subst 4113 58 60 579 2528
subst 4068 4069 4046 4112 4114
mulS 6 1
law 4116
subst 4065 2526 4046 4115 4117
intro 4118
gen 4119
mp 4049 4063 4120
gen 4121
mp 63 4044 4122
intro 4123
* 51 171
= 4125 171
imp 56 4126
all 4127
* 51 0
= 4129 0
ind 56
mul0 51
law 4132
mp 4130 4131 4133
* 51 6
= 4135 1
+ 55 51
* 51 5
+ 4138 51
= 4139 1
+ 55 0
s 4141
+ 4138 0
s 4143
= 4144 1
s 55
s 4138
= 4147 171
refl 4146
law 4149
subst 4148 55 1 579 4150
= 4144 171
add0 55
law 4153
refl 4142
law 4155
subst 4152 4141 55 4154 4156
subst 4145 4146 171 4151 4157
addS 55 0
law 4159
subst 4140 4142 171 4158 4160
mulS 51 1
law 4162
subst 4136 4137 171 4161 4163
intro 4164
gen 4165
mp 4128 4134 4166
mp 57 4124 4167
intro 4168
* 5 51
= 4170 1
+ 3786 1
+ 3793 5
= 4173 1
= 4173 13
refl 4172
law 4176
subst 4175 3786 0 3798 4177
subst 4174 2 1 3766 4178
mulS 1 0
law 4180
subst 4171 4172 1 4179 4181
gen 4182
mp 54 4169 4183
intro 4184
* 0 171
= 4186 0
imp 49 4187
all 4188
* 0 0
= 4190 0
ind 49
mul0 0
law 4193
mp 4191 4192 4194
* 0 6
= 4196 1
+ 48 0
+ 4015 0
= 4199 1
add0 48
law 4201
subst 4200 48 0 579 4202
mulS 0 1
law 4204
subst 4197 4198 0 4203 4205
intro 4206
gen 4207
mp 4189 4195 4208
mp 50 4185 4209
intro 4210
= 108 25
imp 4212 1631
= 123 8
= 122 5
imp 4214 4215
all 4216
spec 40 17 579
spec 4217 5 4218
spec 4213 1 4219
= 130 1
= 3029 1
spec 14 5 2675
subst 4222 13 8 4223 579
subst 4221 42 8 4224 3072
mp 36 4220 4225
intro 4226
gen 4227
gen 4228
gen 4229
mp 47 4211 4230
intro 4231
+ 17 171
= 4233 2912
imp 4234 37
imp 38 4235
all 4236
= 2682 2680
imp 4238 99
ind 38
subst 3756 2680 1 2686 579
subst 1472 2682 1 4241 2935
intro 4242
mp 4239 4240 4243
= 3024 9
inj 25 8
law 4246
+ 107 6
= 4248 1
subst 4249 2912 9 3997 579
= 1 4248
addS 17 1
law 4252
refl 4233
law 4254
subst 4251 4233 3024 4253 4255
subst 3027 4233 9 4250 4256
mp 4245 4247 4257
mp 36 579 4258
intro 4259
intro 4260
gen 4261
mp 4237 4244 4262
gen 4263
gen 4264
mp 41 4232 4265
intro 4266
+ 107 18
= 4268 1
+ 3871 5
= 4270 1
+ 3564 1
+ 17 107
+ 4273 1
+ 17 108
= 4274 4275
spec 3542 17 3543
spec 4276 1 4277
= 4270 13
spec 3040 5 3041
refl 19
law 4281
subst 4279 18 3564 4280 4282
subst 4271 4272 31 4278 4283
= 1 4270
+ 3871 1
+ 107 25
= 4286 4287
= 3680 3585
all 4289
spec 23 17 579
spec 4290 5 4291
spec 4288 1 4292
subst 4285 19 20 4293 4282
subst 4269 19 31 4284 4294
gen 4295
gen 4296
gen 4297
mp 35 4267 4298
intro 4299
+ 17 13
+ 130 17
= 1 4302
spec 4290 1 4291
spec 3541 5 4304
refl 26
law 4306
subst 4303 26 4301 4305 4307
= 4268 108
refl 20
law 4310
subst 4309 8 13 2946 4311
subst 4269 4301 26 4308 4312
subst 4271 20 26 4313 4293
gen 4314
gen 4315
gen 4316
mp 30 4300 4317
intro 4318
+ 18 171
+ 17 2912
= 4320 4321
imp 21 4322
all 4323
+ 8 0
+ 5 2680
= 4325 4326
ind 21
+ 18 0
= 4329 1
= 18 25
= 1 2682
refl 2680
law 4333
subst 4332 2680 1 2686 4334
refl 8
law 4336
subst 4331 1 2680 4335 4337
add0 8
law 4339
subst 4330 8 4326 4338 4340
mp 4327 4328 4341
+ 3871 6
= 4343 1
s 19
s 4270
= 4346 1
s 20
s 4268
= 4349 1
+ 17 9
+ 107 3947
= 4352 108
= 1 2926
subst 4354 2912 9 3997 2993
refl 4351
law 4356
subst 4353 9 2912 4355 4357
= 1 4352
addS 17 8
law 4360
subst 4359 4351 4348 4361 4357
subst 4350 4351 4321 4358 4362
= 4346 171
refl 4345
law 4365
subst 4364 19 20 579 4366
subst 4347 4348 4321 4363 4367
addS 18 1
law 4369
subst 4344 4345 4321 4368 4370
intro 4371
gen 4372
mp 4324 4342 4373
gen 4374
gen 4375
mp 24 4319 4376
intro 4377
+ 171 5
= 2912 4379
imp 14 4380
all 4381
= 2680 2
ind 14
+ 0 5
= 1 4385
refl 2
law 4387
subst 4386 2 1 3766 4388
subst 3754 1 2 4389 2686
mp 4383 4384 4390
= 3947 1
s 13
+ 6 17
= 1 4394
spec 11 1 579
spec 10 5 4396
refl 4379
law 4398
subst 4395 4379 4393 4397 4399
= 3947 171
refl 9
law 4402
subst 4401 8 13 579 4403
subst 4392 4393 4379 4400 4404
subst 2927 9 4379 4405 3997
intro 4406
gen 4407
mp 4382 4391 4408
gen 4409
mp 16 4378 4410
intro 4411
+ 6 171
s 2912
= 4413 4414
imp 10 4415
all 4416
+ 171 0
= 4418 2681
ind 10
+ 6 0
= 4421 1
subst 2876 1 2680 4335 2901
add0 171
law 4424
subst 4422 171 2681 4423 4425
mp 4419 4420 4426
+ 154 6
= 4428 1
s 7
s 2928
= 4431 1
s 9
s 3947
= 4434 171
refl 4433
law 4436
subst 4435 9 2912 4355 4437
= 4431 171
refl 4430
law 4440
subst 4439 7 9 579 4441
subst 4432 4433 4414 4438 4442
addS 6 1
law 4444
subst 4429 4430 4414 4443 4445
intro 4446
gen 4447
mp 4417 4427 4448
gen 4449
mp 12 4412 4450
intro 4451
+ 0 171
= 4453 171
imp 3 4454
all 4455
+ 0 0
= 4457 0
ind 3
add0 0
law 4460
mp 4458 4459 4461
+ 0 6
= 4463 1
s 2
s 4385
= 4466 171
refl 4465
law 4468
subst 4467 2 1 579 4469
addS 0 1
law 4471
subst 4464 4465 171 4470 4472
intro 4473
gen 4474
mp 4456 4462 4475
mp 4 4452 4476"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ n1) * n7))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → ((n12 = ((n0 * n11) + n10)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False))))) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ n1) * n7))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → ((n12 = ((n0 * n11) + n10)) → False)) → False))))))))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ n1) * n7))) + n8)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (n12 = ((n0 * n11) + n10))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))))))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ n1) * n7))) + n8)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (n12 = ((n0 * n11) + n10)))))))))))))))))))))))) :=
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
