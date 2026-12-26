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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
+ 1 3
= 108 13
imp 109 9
all 110
imp 111 9
v n8
= 24 113
imp 114 9
all 115
imp 116 9
* 5 25
s 118
+ 119 3
= 120 55
imp 121 9
all 122
imp 123 9
+ 60 118
= 39 125
imp 126 9
all 127
imp 128 9
imp 129 9
imp 124 130
imp 131 9
imp 48 132
imp 117 133
all 134
all 135
s 25
* 137 5
s 138
= 74 139
imp 140 9
all 141
imp 142 9
* 3 139
+ 144 32
= 13 145
imp 146 9
all 147
imp 148 9
imp 149 9
imp 143 150
imp 151 9
imp 152 9
imp 136 153
imp 154 9
imp 155 9
imp 22 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
all 162
imp 163 9
= 74 5
imp 165 9
all 166
imp 167 9
v n11
= 24 169
imp 170 9
all 171
imp 172 9
imp 173 69
all 174
all 175
+ 75 3
v n9
s 178
* 179 5
s 180
= 177 181
imp 182 9
all 183
imp 184 9
* 3 181
+ 186 39
= 13 187
imp 188 9
all 189
imp 190 9
imp 191 9
imp 185 192
imp 193 9
imp 194 9
imp 176 195
imp 196 9
imp 197 9
imp 22 198
imp 199 9
imp 200 9
all 201
imp 202 9
imp 203 9
all 204
imp 205 9
s 49
* 5 207
s 208
+ 209 3
= 210 55
imp 211 9
all 212
imp 213 9
+ 60 208
= 39 215
imp 216 9
all 217
imp 218 9
imp 219 9
imp 214 220
imp 221 9
imp 48 222
imp 173 223
all 224
all 225
= 74 181
imp 227 9
all 228
imp 229 9
+ 186 32
= 13 231
imp 232 9
all 233
imp 234 9
imp 235 9
imp 230 236
imp 237 9
imp 238 9
imp 226 239
imp 240 9
imp 241 9
imp 22 242
imp 243 9
imp 244 9
all 245
imp 246 9
imp 247 9
all 248
imp 249 9
+ 13 3
= 251 25
imp 252 9
all 253
imp 254 9
+ 137 3
= 256 5
imp 257 9
all 258
imp 259 9
imp 260 9
imp 255 261
imp 262 9
imp 263 9
imp 250 264
imp 265 9
imp 266 9
imp 206 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 168 278
imp 164 279
all 280
all 281
imp 112 282
all 283
all 284
* 23 49
s 286
= 31 287
imp 288 9
all 289
imp 290 9
* 3 287
+ 292 5
= 113 293
imp 294 9
all 295
imp 296 9
imp 297 9
imp 291 298
imp 299 9
imp 300 48
imp 29 301
all 302
all 303
imp 304 9
imp 90 305
imp 306 9
imp 307 9
all 308
imp 309 9
imp 310 9
all 311
imp 312 9
all 313
all 314
all 315
all 316
= 24 178
imp 318 9
all 319
imp 320 9
imp 321 69
all 322
all 323
* 207 5
s 325
= 177 326
imp 327 9
all 328
imp 329 9
* 3 326
+ 331 39
= 13 332
imp 333 9
all 334
imp 335 9
imp 336 9
imp 330 337
imp 338 9
imp 339 9
imp 324 340
imp 341 9
imp 342 9
imp 22 343
imp 344 9
imp 345 9
all 346
imp 347 9
imp 348 9
all 349
imp 350 9
imp 321 223
all 352
all 353
= 74 326
imp 355 9
all 356
imp 357 9
+ 331 32
= 13 359
imp 360 9
all 361
imp 362 9
imp 363 9
imp 358 364
imp 365 9
imp 366 9
imp 354 367
imp 368 9
imp 369 9
imp 22 370
imp 371 9
imp 372 9
all 373
imp 374 9
imp 375 9
all 376
imp 377 9
= 251 39
imp 379 9
all 380
imp 381 9
= 177 5
imp 383 9
all 384
imp 385 9
imp 386 9
imp 382 387
imp 388 9
imp 389 9
imp 378 390
imp 391 9
imp 392 9
imp 351 393
imp 394 9
imp 395 9
all 396
imp 397 9
imp 398 9
all 399
imp 400 9
imp 401 9
all 402
imp 403 9
imp 112 404
all 405
all 406
imp 317 407
imp 285 408
imp 107 409"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
v n6
= 169 233
imp 234 89
all 235
imp 236 89
* 168 112
s 238
= 7 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 5
= 127 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n7
* 5 253
s 254
+ 255 1
s 168
* 257 112
s 258
= 256 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 254
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
imp 252 272
imp 237 273
all 274
all 275
s 112
+ 277 1
s 127
* 279 5
s 280
= 278 281
imp 282 89
all 283
imp 284 89
* 1 281
+ 286 112
= 17 287
imp 288 89
all 289
imp 290 89
imp 291 89
imp 285 292
imp 293 89
imp 294 89
imp 276 295
imp 296 89
imp 297 89
imp 232 298
imp 299 89
imp 300 89
all 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
all 310
imp 311 310
all 312
+ 51 1
= 314 17
imp 315 89
all 316
imp 317 89
v n8
= 169 319
imp 320 89
all 321
imp 322 89
* 5 233
s 324
+ 325 1
= 326 259
imp 327 89
all 328
imp 329 89
+ 264 324
= 127 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 252 338
imp 323 339
all 340
all 341
s 233
* 343 5
s 344
= 278 345
imp 346 89
all 347
imp 348 89
* 1 345
+ 350 112
= 17 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 349 356
imp 357 89
imp 358 89
imp 342 359
imp 360 89
imp 361 89
imp 232 362
imp 363 89
imp 364 89
all 365
imp 366 89
imp 367 89
all 368
imp 369 89
= 278 5
imp 371 89
all 372
imp 373 89
v n11
= 169 375
imp 376 89
all 377
imp 378 89
imp 379 273
all 380
all 381
+ 279 1
v n9
s 384
* 385 5
s 386
= 383 387
imp 388 89
all 389
imp 390 89
* 1 387
+ 392 127
= 17 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
imp 400 89
imp 382 401
imp 402 89
imp 403 89
imp 232 404
imp 405 89
imp 406 89
all 407
imp 408 89
imp 409 89
all 410
imp 411 89
s 253
* 5 413
s 414
+ 415 1
= 416 259
imp 417 89
all 418
imp 419 89
+ 264 414
= 127 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 252 428
imp 379 429
all 430
all 431
= 278 387
imp 433 89
all 434
imp 435 89
+ 392 112
= 17 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 436 442
imp 443 89
imp 444 89
imp 432 445
imp 446 89
imp 447 89
imp 232 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
= 25 233
imp 457 89
all 458
imp 459 89
+ 343 1
= 461 5
imp 462 89
all 463
imp 464 89
imp 465 89
imp 460 466
imp 467 89
imp 468 89
imp 456 469
imp 470 89
imp 471 89
imp 412 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 374 483
imp 370 484
all 485
all 486
imp 318 487
all 488
all 489
imp 490 488
all 491
all 492
= 314 5
imp 494 89
all 495
imp 496 89
= 25 69
imp 498 89
all 499
imp 500 89
imp 497 501
all 502
all 503
= 70 5
imp 505 89
all 506
imp 507 89
imp 192 108
imp 508 509
all 510
all 511
= 7 17
imp 513 89
all 514
imp 515 89
imp 200 516
all 517
all 518
v n5
s 520
= 383 521
imp 522 89
all 523
imp 524 89
+ 280 112
= 526 520
* 279 1
+ 528 17
= 529 520
imp 530 204
imp 527 531
imp 525 532
all 533
all 534
all 535
all 536
all 537
all 538
= 169 277
imp 540 89
all 541
imp 542 89
* 277 1
+ 544 17
= 545 127
imp 546 89
all 547
imp 548 89
imp 549 89
imp 543 550
imp 551 89
= 7 277
imp 553 89
all 554
imp 555 89
+ 544 5
= 557 127
imp 558 89
all 559
imp 560 89
imp 561 89
imp 556 562
imp 563 89
imp 564 104
imp 552 565
all 566
all 567
all 568
all 569
* 239 1
+ 571 5
= 572 127
imp 573 89
all 574
imp 575 89
imp 576 89
imp 243 577
imp 578 89
imp 252 579
all 580
all 581
all 582
all 583
* 277 127
s 585
= 169 586
imp 587 89
all 588
imp 589 89
* 1 586
+ 591 17
= 520 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 590 597
imp 598 89
= 7 586
imp 600 89
all 601
imp 602 89
+ 591 5
= 520 604
imp 605 89
all 606
imp 607 89
imp 608 89
imp 603 609
imp 610 89
imp 611 104
imp 599 612
all 613
all 614
all 615
all 616
all 617
= 169 0
imp 619 89
all 620
imp 621 89
imp 622 339
all 623
all 624
= 278 219
imp 626 89
all 627
imp 628 89
+ 224 112
= 17 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
imp 637 89
imp 625 638
imp 639 89
imp 640 89
imp 232 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
= 1 51
imp 649 650
all 651
all 652
= 314 6
imp 654 89
all 655
imp 656 89
all 657
= 557 17
imp 659 89
all 660
imp 661 89
imp 662 89
imp 556 663
imp 664 89
imp 665 89
all 666
imp 667 89
all 668
all 669
imp 579 252
all 671
all 672
all 673
all 674
imp 252 89
all 676
imp 677 89
all 678
all 679
all 680
= 169 343
imp 682 89
all 683
imp 684 89
imp 685 273
all 686
all 687
s 279
* 689 5
s 690
= 278 691
imp 692 89
all 693
imp 694 89
* 1 691
+ 696 112
= 17 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 695 702
imp 703 89
imp 704 89
imp 688 705
imp 706 89
imp 707 89
imp 232 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
= 169 253
imp 717 89
all 718
imp 719 89
* 5 319
s 721
+ 722 1
= 723 259
imp 724 89
all 725
imp 726 89
+ 264 721
= 127 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
imp 252 735
imp 720 736
all 737
all 738
* 521 5
s 740
= 278 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 754 89
imp 739 755
imp 756 89
imp 757 89
imp 232 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 763 89
all 764
imp 765 89
* 1 112
= 5 767
imp 768 89
imp 766 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 716 774
all 775
all 776
all 777
= 383 741
imp 779 89
all 780
imp 781 89
+ 746 127
= 17 783
imp 784 89
all 785
imp 786 89
imp 787 89
imp 782 788
imp 789 89
imp 790 89
imp 739 791
imp 792 89
imp 793 89
imp 232 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 766 104
imp 802 803
all 804
all 805
all 806
all 807
* 168 253
s 809
= 7 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 5
= 319 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
imp 823 252
imp 237 824
all 825
all 826
imp 827 89
imp 294 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
all 836
all 837
all 838
all 839
imp 840 836
all 841
all 842
all 843
all 844
imp 173 108
all 846
all 847
= 169 520
imp 849 89
all 850
imp 851 89
* 168 319
s 853
= 7 854
imp 855 89
all 856
imp 857 89
* 1 854
+ 859 5
= 384 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 858 865
imp 866 89
* 168 233
s 868
= 7 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 5
= 253 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 867 882
imp 852 883
all 884
all 885
= 169 112
imp 887 89
all 888
imp 889 89
* 168 127
s 891
= 7 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 5
= 520 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
imp 905 882
imp 890 906
imp 886 907
all 908
all 909
all 910
all 911
all 912
all 913
all 914
* 112 520
s 916
+ 917 1
= 918 691
imp 919 89
all 920
imp 921 89
+ 696 916
= 17 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 922 928
imp 929 89
imp 930 89
imp 688 931
imp 932 89
imp 933 89
imp 232 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 306 942
imp 840 943
all 944
all 945
all 946
* 5 384
s 948
+ 949 1
= 950 259
imp 951 89
all 952
imp 953 89
+ 264 948
= 127 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 252 962
imp 237 963
all 964
all 965
imp 966 295
imp 967 89
imp 968 89
imp 232 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
+ 319 233
= 169 978
imp 979 89
all 980
imp 981 89
imp 982 963
all 983
all 984
* 520 112
s 986
+ 987 1
+ 233 127
s 989
* 990 5
s 991
= 988 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 986
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
imp 1005 89
imp 985 1006
imp 1007 89
imp 1008 89
imp 232 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 977 1017
all 1018
all 1019
imp 306 1020
imp 840 1021
all 1022
all 1023
all 1024
imp 323 963
all 1026
all 1027
= 383 345
imp 1029 89
all 1030
imp 1031 89
+ 350 127
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 1040 89
imp 1028 1041
imp 1042 89
imp 1043 89
imp 232 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 720 963
all 1053
all 1054
imp 1055 755
imp 1056 89
imp 1057 89
imp 232 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 508
imp 1052 1067
imp 132 1068
imp 840 1069
imp 311 1070
all 1071
all 1072
all 1073
all 1074
all 1075
= 314 69
imp 1077 89
all 1078
imp 1079 89
imp 497 1080
imp 318 1081
all 1082
all 1083
imp 306 497
all 1085
all 1086
imp 497 1087
all 1088
= 314 520
imp 1090 89
all 1091
imp 1092 89
imp 1066 108
imp 1052 1094
imp 132 1095
imp 1093 1096
imp 840 1097
imp 311 1098
all 1099
all 1100
all 1101
all 1102
all 1103
* 5 520
s 1105
+ 1106 1
= 1107 259
imp 1108 89
all 1109
imp 1110 89
+ 264 1105
= 127 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1111 1117
imp 1118 89
imp 252 1119
imp 622 1120
all 1121
all 1122
imp 232 89
imp 1123 1124
imp 1125 89
imp 1126 89
imp 232 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
all 1135
= 169 51
imp 1137 89
all 1138
imp 1139 89
imp 1140 1120
all 1141
all 1142
* 216 5
s 1144
= 278 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 112
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1143 1159
imp 1160 89
imp 1161 89
imp 232 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 840 1170
all 1171
= 169 384
imp 1173 89
all 1174
imp 1175 89
imp 1176 273
all 1177
all 1178
* 413 5
s 1180
= 383 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 127
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
imp 1194 89
imp 1179 1195
imp 1196 89
imp 1197 89
imp 232 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1176 429
all 1207
all 1208
= 278 1181
imp 1210 89
all 1211
imp 1212 89
+ 1186 112
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1213 1219
imp 1220 89
imp 1221 89
imp 1209 1222
imp 1223 89
imp 1224 89
imp 232 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
= 25 127
imp 1234 89
all 1235
imp 1236 89
= 383 5
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1237 1242
imp 1243 89
imp 1244 89
imp 1233 1245
imp 1246 89
imp 1247 89
imp 1206 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 318 1259
imp 840 1260
imp 490 1261
imp 311 1262
all 1263
all 1264
= 314 112
imp 1266 89
all 1267
imp 1268 89
v n10
= 169 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 273
all 1275
all 1276
s 319
* 1278 5
s 1279
= 383 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 127
= 17 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
imp 1293 89
imp 1277 1294
imp 1295 89
imp 1296 89
imp 232 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1274 429
all 1306
all 1307
= 278 1280
imp 1309 89
all 1310
imp 1311 89
+ 1285 112
= 17 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1312 1318
imp 1319 89
imp 1320 89
imp 1308 1321
imp 1322 89
imp 1323 89
imp 232 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 1245
imp 1333 89
imp 1334 89
imp 1305 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1269 1346
imp 840 1347
imp 490 1348
imp 311 1349
hyp
spec 1264 5 1351
spec 1350 1 1352
mp 311 1353 1351
mp 490 1354 1351
mp 840 1355 1351
gen 1356
gen 1357
intro 1358
intro 1359
intro 1360
intro 1361
* 5 343
s 1363
+ 1364 1
= 1365 259
imp 1366 89
all 1367
imp 1368 89
+ 264 1363
= 127 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 252 1377
imp 720 1378
all 1379
all 1380
imp 1381 755
imp 1382 89
imp 1383 89
imp 232 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 237 429
all 1395
all 1396
imp 1397 295
imp 1398 89
imp 1399 89
imp 232 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
spec 312 193 1351
mp 311 1412 1351
spec 1411 5 1413
= 25 520
imp 1415 89
all 1416
imp 1417 89
+ 521 1
= 1419 5
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1418 1424
imp 1425 89
imp 1426 89
imp 1332 1427
imp 1428 89
imp 1429 89
imp 1305 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 323 429
all 1442
all 1443
imp 1444 359
imp 1445 89
imp 1446 89
imp 232 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 484
imp 1176 339
all 1457
all 1458
imp 1459 1222
imp 1460 89
imp 1461 89
imp 232 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
v n12
= 169 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 273
all 1476
all 1477
s 1270
* 1479 5
s 1480
= 383 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 127
= 17 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
imp 1494 89
imp 1478 1495
imp 1496 89
imp 1497 89
imp 232 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1475 429
all 1507
all 1508
= 278 1481
imp 1510 89
all 1511
imp 1512 89
+ 1486 112
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1509 1522
imp 1523 89
imp 1524 89
imp 232 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 25 253
imp 1534 89
all 1535
imp 1536 89
+ 413 1
= 1538 5
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1537 1543
imp 1544 89
imp 1545 89
imp 1533 1546
imp 1547 89
imp 1548 89
imp 1506 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1241 1560
imp 1470 1561
all 1562
= 314 127
imp 1564 89
all 1565
imp 1566 89
imp 1274 339
all 1568
all 1569
imp 1570 1321
imp 1571 89
imp 1572 89
imp 232 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
v n13
= 169 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 273
all 1587
all 1588
s 375
* 1590 5
s 1591
= 383 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 127
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
imp 1589 1606
imp 1607 89
imp 1608 89
imp 232 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1586 429
all 1618
all 1619
= 278 1592
imp 1621 89
all 1622
imp 1623 89
+ 1597 112
= 17 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1624 1630
imp 1631 89
imp 1632 89
imp 1620 1633
imp 1634 89
imp 1635 89
imp 232 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 469
imp 1645 89
imp 1646 89
imp 1617 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 374 1658
imp 1581 1659
all 1660
all 1661
imp 1567 1662
imp 490 1663
spec 492 17 1351
spec 1664 5 1665
mp 490 1666 1351
mp 1269 1667 1351
spec 1563 6 1668
spec 1456 1 1669
mp 1392 1670 1351
= 169 168
imp 1672 89
all 1673
imp 1674 89
= 278 277
imp 1676 89
all 1677
imp 1678 89
imp 374 374
imp 1679 1680
= 383 17
imp 1682 89
all 1683
imp 1684 89
imp 108 1241
imp 1685 1686
all 1687
spec 125 6 1351
spec 1688 6 1689
spec 1681 1 1690
spec 92 6 1351
mp 1675 1691 1692
imp 1140 1378
all 1694
all 1695
+ 689 1
= 1697 1145
imp 1698 89
all 1699
imp 1700 89
+ 1150 279
= 17 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 1709 89
imp 1696 1710
imp 1711 89
imp 1712 89
imp 232 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
= 314 168
imp 1722 89
all 1723
imp 1724 89
= 314 277
imp 1726 89
all 1727
imp 1728 89
imp 1140 429
all 1730
all 1731
s 521
+ 1733 1
= 1734 1145
imp 1735 89
all 1736
imp 1737 89
+ 1150 521
= 17 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1738 1744
imp 1745 89
imp 1746 89
imp 1732 1747
imp 1748 89
imp 1749 89
imp 232 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1455 374
imp 1758 1759
imp 1567 1760
imp 1729 1761
imp 840 1762
imp 311 1763
= 314 279
imp 1765 89
all 1766
imp 1767 89
* 5 1278
s 1769
+ 1770 1
= 1771 259
imp 1772 89
all 1773
imp 1774 89
+ 264 1769
= 127 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
imp 252 1783
imp 1140 1784
all 1785
all 1786
= 383 1145
imp 1788 89
all 1789
imp 1790 89
+ 1150 127
= 17 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 89
imp 1787 1800
imp 1801 89
imp 1802 89
imp 232 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1176 1784
all 1812
all 1813
imp 1814 1222
imp 1815 89
imp 1816 89
imp 232 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 108
imp 1811 1826
imp 1093 1827
imp 1768 1828
imp 840 1829
imp 311 1830
all 1831
= 314 521
imp 1833 89
all 1834
imp 1835 89
* 5 385
s 1837
+ 1838 1
= 1839 259
imp 1840 89
all 1841
imp 1842 89
+ 264 1837
= 127 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 252 1851
imp 1140 1852
all 1853
all 1854
imp 1855 1800
imp 1856 89
imp 1857 89
imp 232 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 720 1852
all 1867
all 1868
imp 1869 755
imp 1870 89
imp 1871 89
imp 232 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 108
imp 1866 1881
imp 1269 1882
imp 1836 1883
imp 840 1884
imp 311 1885
all 1886
all 1887
= 314 343
imp 1889 89
all 1890
imp 1891 89
* 5 1479
s 1893
+ 1894 1
= 1895 259
imp 1896 89
all 1897
imp 1898 89
+ 264 1893
= 127 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
imp 252 1907
imp 323 1908
all 1909
all 1910
imp 1911 1041
imp 1912 89
imp 1913 89
imp 232 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 720 1908
all 1923
all 1924
imp 1925 755
imp 1926 89
imp 1927 89
imp 232 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 108
imp 1922 1937
imp 132 1938
imp 1892 1939
imp 840 1940
imp 311 1941
all 1942
all 1943
all 1944
spec 1103 6 1351
spec 1945 51 1946
spec 1888 17 1947
spec 1832 6 1948
spec 1764 1 1949
mp 311 1950 1351
mp 840 1951 1351
spec 657 5 1351
mp 1725 1952 1953
mp 1269 1954 1351
spec 1171 6 1351
mp 840 1956 1351
mp 1721 1955 1957
mp 1392 1958 1351
mp 186 1693 1959
mp 186 1671 1960
mp 1441 1351 1961
intro 1962
gen 1963
mp 1394 1414 1964
intro 1965
dne 1966
intro 1967
intro 1968
intro 1969
intro 1970
gen 1971
gen 1972
mp 1265 1362 1973
intro 1974
imp 1140 339
all 1976
all 1977
imp 1978 1159
imp 1979 89
imp 1980 89
imp 232 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
spec 56 1 1351
* 112 127
s 1991
+ 1992 1
= 1993 1145
imp 1994 89
all 1995
imp 1996 89
+ 1150 1991
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1978 2006
imp 2007 89
imp 2008 89
imp 232 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 649 2017
imp 840 2018
spec 946 1 1351
spec 945 0 2020
spec 2019 51 2021
mp 840 2022 1351
spec 1135 1 1351
mp 1135 2023 2024
subst 1989 55 1 1990 2025
intro 2026
gen 2027
mp 1172 1975 2028
intro 2029
= 51 225
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 223 2035
imp 2036 89
= 51 245
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 243 2042
imp 2043 89
* 5 127
s 2045
+ 2046 1
= 2047 259
imp 2048 89
all 2049
imp 2050 89
+ 264 2045
= 51 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2051 2057
imp 2058 89
imp 2044 2059
imp 622 2060
all 2061
all 2062
imp 2037 89
imp 2063 2064
imp 2065 89
imp 2066 89
imp 2037 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
spec 1133 51 1351
* 51 51
s 2074
= 217 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 51
= 51 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
* 168 51
s 2089
= 7 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 5
= 51 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
* 5 112
s 2104
+ 2105 1
* 257 51
s 2107
= 2106 2108
imp 2109 89
all 2110
imp 2111 89
* 1 2108
+ 2113 2104
= 51 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2112 2119
imp 2120 89
imp 2103 2121
imp 622 2122
all 2123
all 2124
imp 2088 89
imp 2125 2126
imp 2127 89
imp 2128 89
imp 2088 2129
imp 2130 89
spec 2070 51 1351
+ 216 0
= 2133 2075
spec 2077 0 1351
= 2133 1
+ 51 51
= 1 2075
= 2075 1
= 1 2137
= 2137 1
+ 51 0
s 2142
= 2143 193
add0 51
law 2145
refl 2143
law 2147
subst 2144 2142 51 2146 2148
addS 51 0
law 2150
subst 2141 2143 216 2149 2151
refl 2137
law 2153
subst 2140 2137 216 2152 2154
= 2075 193
spec 56 51 1351
refl 2075
law 2158
subst 2156 2074 51 2157 2159
subst 2139 216 2137 2155 2160
subst 2138 2075 2137 2161 2159
+ 2137 0
add0 2137
law 2164
+ 1 0
= 2133 2166
refl 2133
law 2168
subst 2167 216 2137 2155 2169
subst 2136 2163 2137 2165 2170
subst 2136 2137 2075 2162 2171
mp 2134 2135 2172
intro 2173
mp 2079 1351 2174
* 0 2075
+ 2176 51
= 51 2177
spec 2083 0 1351
= 1 2177
= 2177 1
+ 0 51
spec 3 51 1351
+ 1 51
= 2177 2184
= 2176 1
* 0 2137
spec 49 2137 1351
= 2176 48
refl 2176
law 2190
subst 2189 2075 2137 2161 2191
subst 2186 2187 0 2188 2192
refl 2177
law 2194
subst 2185 2176 0 2193 2195
subst 2181 2182 51 2183 2196
subst 2180 2177 51 2197 2195
mp 2178 2179 2198
intro 2199
mp 2085 2175 2200
intro 2201
mp 2088 1351 2202
= 169 17
imp 2204 89
all 2205
imp 2206 89
spec 181 5 1351
= 2 17
imp 2209 89
all 2210
imp 2211 89
= 278 0
imp 2213 89
all 2214
imp 2215 89
imp 97 374
imp 2216 2217
spec 1688 0 1689
spec 2218 5 2219
mp 622 2220 1351
spec 97 5 1351
mp 2212 2221 2222
mp 2207 2208 2223
intro 2224
dne 2225
intro 2226
intro 2227
gen 2228
gen 2229
mp 2125 1351 2230
mp 2088 2231 2202
intro 2232
mp 2128 2203 2233
intro 2234
mp 2131 2132 2235
intro 2236
mp 2072 2073 2237
intro 2238
gen 2239
mp 1136 2030 2240
intro 2241
* 112 1
= 2243 5
imp 2244 89
all 2245
imp 2246 89
imp 192 121
imp 2247 2248
spec 511 5 1351
spec 2249 1 2250
+ 520 1
= 2252 127
imp 2253 89
all 2254
imp 2255 89
* 5 1270
s 2257
+ 2258 1
= 2259 259
imp 2260 89
all 2261
imp 2262 89
+ 264 2257
= 127 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 252 2271
imp 1176 2272
all 2273
all 2274
= 1419 1181
imp 2276 89
all 2277
imp 2278 89
+ 1186 520
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
imp 2287 89
imp 2275 2288
imp 2289 89
imp 2290 89
imp 232 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 323 2272
all 2300
all 2301
imp 2302 359
imp 2303 89
imp 2304 89
imp 232 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 2247
imp 2299 2314
imp 2256 2315
imp 840 2316
imp 311 2317
+ 233 1
= 2319 520
imp 2320 89
all 2321
imp 2322 89
* 5 375
s 2324
+ 2325 1
= 2326 259
imp 2327 89
all 2328
imp 2329 89
+ 264 2324
= 127 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2330 2336
imp 2337 89
imp 252 2338
imp 1274 2339
all 2340
all 2341
imp 2342 1294
imp 2343 89
imp 2344 89
imp 232 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 1176 2339
all 2354
all 2355
imp 2356 1222
imp 2357 89
imp 2358 89
imp 232 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 508
imp 2353 2368
imp 2323 2369
imp 840 2370
imp 311 2371
all 2372
+ 253 1
= 2374 112
imp 2375 89
all 2376
imp 2377 89
* 5 1471
s 2379
+ 2380 1
= 2381 259
imp 2382 89
all 2383
imp 2384 89
+ 264 2379
= 127 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2385 2391
imp 2392 89
imp 252 2393
imp 379 2394
all 2395
all 2396
imp 2397 401
imp 2398 89
imp 2399 89
imp 232 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 720 2394
all 2409
all 2410
imp 2411 755
imp 2412 89
imp 2413 89
imp 232 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 508
imp 2408 2423
imp 2378 2424
imp 840 2425
imp 311 2426
all 2427
all 2428
* 5 1582
s 2430
+ 2431 1
= 2432 259
imp 2433 89
all 2434
imp 2435 89
+ 264 2430
= 127 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2436 2442
imp 2443 89
imp 252 2444
imp 323 2445
all 2446
all 2447
imp 2448 1041
imp 2449 89
imp 2450 89
imp 232 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 720 2445
all 2460
all 2461
imp 2462 755
imp 2463 89
imp 2464 89
imp 232 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 508
imp 2459 2474
imp 132 2475
imp 840 2476
imp 311 2477
all 2478
all 2479
all 2480
spec 1075 127 1351
spec 2481 112 2482
spec 2429 17 2483
spec 2373 5 2484
spec 2318 1 2485
mp 311 2486 1351
mp 840 2487 1351
mp 132 2488 1351
mp 1052 2489 1351
mp 1066 2490 1351
mp 508 2251 2491
= 0 1
imp 2493 89
imp 497 2494
spec 189 0 1351
spec 2495 1 2496
imp 2313 497
imp 237 2339
all 2499
all 2500
imp 2501 295
imp 2502 89
imp 2503 89
imp 232 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 497
all 2513
spec 1088 127 1351
mp 1093 2515 1351
spec 2514 17 2516
spec 2498 1 2517
mp 1066 2518 1351
mp 497 2497 2519
= 1 5
refl 1
law 2522
subst 2521 1 0 1351 2523
mp 2493 2520 2524
intro 2525
mp 192 2492 2526
intro 2527
intro 2528
intro 2529
intro 2530
intro 2531
intro 2532
gen 2533
gen 2534
gen 2535
gen 2536
gen 2537
mp 1104 2242 2538
intro 2539
imp 716 497
all 2541
imp 1086 2542
all 2543
imp 649 497
all 2545
ind 1086
imp 622 273
all 2548
all 2549
imp 2550 638
imp 2551 89
imp 2552 89
imp 232 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 650
spec 652 5 1351
spec 2562 1 2563
mp 649 2564 1351
subst 2521 1 51 2565 2523
spec 92 51 1351
subst 497 51 1 2566 2567
intro 2568
gen 2569
mp 2546 2547 2570
= 169 413
imp 2572 89
all 2573
imp 2574 89
imp 2575 736
all 2576
all 2577
* 1733 5
s 2579
= 278 2580
imp 2581 89
all 2582
imp 2583 89
* 1 2580
+ 2585 112
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2593 89
imp 2578 2594
imp 2595 89
imp 2596 89
imp 232 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 1028 359
imp 2606 89
imp 2607 89
imp 232 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
* 1 127
= 5 2617
imp 2618 89
imp 2616 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2605 2624
imp 685 963
all 2626
all 2627
imp 2628 705
imp 2629 89
imp 2630 89
imp 232 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 720 2272
all 2640
all 2641
imp 2642 755
imp 2643 89
imp 2644 89
imp 232 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
* 1 520
= 5 2654
imp 2655 89
imp 2653 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2639 2661
all 2662
spec 777 17 1351
spec 2663 5 2664
spec 2625 1 2665
mp 716 2666 1351
= 1 17
mp 768 1351 1351
intro 2669
intro 2670
mp 770 1351 2671
intro 2672
dne 2673
refl 5
law 2675
subst 2668 5 767 2674 2676
spec 1083 1 1351
spec 1082 112 2678
imp 2616 497
spec 2680 1 1351
mp 766 1351 1351
intro 2682
intro 2683
mp 770 1351 2684
intro 2685
dne 2686
mp 766 2681 2687
mp 497 2679 2688
mp 1567 2689 1351
subst 497 767 5 2677 2690
mp 318 1351 2691
intro 2692
gen 2693
mp 773 2667 2694
intro 2695
dne 2696
intro 2697
gen 2698
intro 2699
gen 2700
mp 2544 2571 2701
intro 2702
gen 2703
mp 1089 2540 2704
intro 2705
+ 2074 1
= 2707 69
imp 2708 89
all 2709
imp 2710 89
= 314 2074
imp 2712 89
all 2713
imp 2714 89
= 2707 5
imp 2716 89
all 2717
imp 2718 89
imp 2719 497
imp 2715 2720
imp 108 497
imp 318 2722
all 2723
spec 125 51 1351
spec 2724 2074 2725
spec 2721 59 2726
= 51 2074
= 51 1
imp 2729 497
spec 110 51 1351
spec 2730 2074 2731
= 1 2074
refl 2074
law 2734
subst 2733 2074 51 2157 2735
mp 2728 2732 2736
mp 2715 2727 2737
= 2707 148
imp 2739 89
all 2740
imp 2741 89
imp 497 2742
imp 1269 2743
* 51 17
+ 2745 1
* 127 5
= 2746 2747
imp 2748 89
all 2749
imp 2750 89
imp 108 2751
imp 1567 2752
all 2753
= 2746 148
imp 2755 89
all 2756
imp 2757 89
imp 108 2758
imp 1269 2759
all 2760
all 2761
spec 157 51 1351
spec 2762 5 2763
spec 2754 51 2764
spec 2744 1 2765
mp 318 2766 1351
mp 497 2767 1351
mp 2711 2738 2768
intro 2769
intro 2770
gen 2771
gen 2772
mp 1084 2706 2773
intro 2774
= 2243 17
imp 2776 89
all 2777
imp 2778 89
imp 2512 89
all 2780
imp 237 2394
all 2782
all 2783
imp 2784 295
imp 2785 89
imp 2786 89
imp 232 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
spec 312 520 1351
mp 311 2799 1351
spec 2798 1 2800
* 127 1
= 2802 112
imp 2803 89
all 2804
imp 2805 89
* 520 1
= 2807 5
imp 2808 89
all 2809
imp 2810 89
imp 2356 2288
imp 2812 89
imp 2813 89
imp 232 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
* 233 112
s 2823
+ 2824 1
= 2825 1181
imp 2826 89
all 2827
imp 2828 89
+ 1186 2823
= 17 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2829 2835
imp 2836 89
imp 2837 89
imp 2356 2838
imp 2839 89
imp 2840 89
imp 232 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 1274 2394
all 2850
all 2851
* 253 127
s 2853
+ 2854 1
= 2855 1280
imp 2856 89
all 2857
imp 2858 89
+ 1285 2853
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2859 2865
imp 2866 89
imp 2867 89
imp 2852 2868
imp 2869 89
imp 2870 89
imp 232 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2852 1321
imp 2880 89
imp 2881 89
imp 232 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
= 2747 1
imp 2890 2891
imp 2879 2892
imp 379 2445
all 2894
all 2895
imp 2896 401
imp 2897 89
imp 2898 89
imp 232 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2896 445
imp 2908 89
imp 2909 89
imp 232 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 104
imp 2907 2919
all 2920
v n14
* 5 2922
s 2923
+ 2924 1
= 2925 259
imp 2926 89
all 2927
imp 2928 89
+ 264 2923
= 127 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 252 2937
imp 720 2938
all 2939
all 2940
imp 2941 791
imp 2942 89
imp 2943 89
imp 232 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2941 755
imp 2953 89
imp 2954 89
imp 232 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 104
imp 2952 2964
all 2965
all 2966
spec 807 233 1351
spec 2967 127 2968
spec 2921 2243 2969
spec 2893 17 2970
imp 852 2394
all 2972
all 2973
* 277 5
s 2975
= 2855 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 2853
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2989 89
imp 2974 2990
imp 2991 89
imp 2992 89
imp 232 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
+ 520 5
+ 375 253
= 169 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 2394
all 3008
all 3009
* 253 112
s 3011
+ 3012 1
+ 384 520
s 3014
* 3015 5
s 3016
= 3013 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 3011
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 89
imp 3010 3031
imp 3032 89
imp 3033 89
imp 232 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 2422 3042
imp 237 2445
all 3044
all 3045
imp 3046 295
imp 3047 89
imp 3048 89
imp 232 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
+ 1471 233
= 169 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 2445
all 3063
all 3064
* 319 112
s 3066
+ 3067 1
+ 1270 127
s 3069
* 3070 5
s 3071
= 3068 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 3066
= 17 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
imp 3085 89
imp 3065 3086
imp 3087 89
imp 3088 89
imp 232 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3057 3097
all 3098
= 461 1280
imp 3100 89
all 3101
imp 3102 89
+ 1285 233
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
imp 3111 89
imp 2342 3112
imp 3113 89
imp 3114 89
imp 232 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 2397 445
imp 3124 89
imp 3125 89
imp 232 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 237 2938
all 3135
all 3136
imp 3137 295
imp 3138 89
imp 3139 89
imp 232 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
+ 1582 233
= 169 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 2938
all 3154
all 3155
+ 375 127
s 3157
* 3158 5
s 3159
= 988 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 986
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
imp 3173 89
imp 3156 3174
imp 3175 89
imp 3176 89
imp 232 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3148 3185
all 3186
all 3187
imp 3134 3188
imp 840 3189
v n15
* 5 3191
s 3192
+ 3193 1
= 3194 259
imp 3195 89
all 3196
imp 3197 89
+ 264 3192
= 127 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 252 3206
imp 237 3207
all 3208
all 3209
imp 3210 295
imp 3211 89
imp 3212 89
imp 232 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 982 3207
all 3222
all 3223
imp 3224 1006
imp 3225 89
imp 3226 89
imp 232 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3221 3235
all 3236
all 3237
imp 3057 3238
imp 840 3239
all 3240
spec 1024 233 1351
spec 3241 520 3242
spec 3190 112 3243
mp 840 3244 1351
mp 3123 3245 1351
spec 3099 5 3246
spec 3043 1 3247
mp 2512 3248 1351
subst 3001 3002 127 1351 3249
mp 2849 2971 3250
mp 2822 3251 1351
= 2243 2243
= 2802 2747
imp 3254 89
spec 3255 1 1351
refl 2243
law 3257
mp 3253 3256 3258
intro 3259
subst 2811 2243 17 3252 3260
mp 2806 1351 3261
intro 3262
gen 3263
mp 2781 2801 3264
intro 3265
dne 3266
mp 2779 1351 3267
intro 3268
gen 3269
mp 131 1351 3270
intro 3271
dne 3272
intro 3273
intro 3274
intro 3275
intro 3276
intro 3277
gen 3278
gen 3279
gen 3280
gen 3281
gen 3282
mp 1076 2775 3283
intro 3284
+ 319 343
= 169 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 963
all 3291
all 3292
+ 233 279
s 3294
* 3295 5
s 3296
= 988 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 986
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3293 3311
imp 3312 89
imp 3313 89
imp 232 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 2639 3322
all 3323
imp 1019 3324
all 3325
imp 622 736
all 3327
all 3328
imp 3329 638
imp 3330 89
imp 3331 89
imp 232 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
+ 253 0
= 169 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 736
all 3346
all 3347
* 127 112
s 3349
+ 3350 1
+ 520 0
s 3352
* 3353 5
s 3354
= 3351 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 3349
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
imp 3368 89
imp 3348 3369
imp 3370 89
imp 3371 89
imp 232 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3340 3380
all 3381
ind 1019
+ 319 0
= 169 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 963
all 3389
all 3390
+ 233 0
s 3392
* 3393 5
s 3394
= 278 3395
imp 3396 89
all 3397
imp 3398 89
* 1 3395
+ 3400 112
= 17 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3399 3406
imp 3407 89
imp 3408 89
imp 3391 3409
imp 3410 89
imp 3411 89
imp 232 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
= 1 69
= 70 17
imp 622 963
all 3423
all 3424
imp 3425 638
imp 3426 89
imp 3427 89
imp 232 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 650
spec 652 112 1351
spec 3437 1 3438
mp 3340 3439 1351
subst 2521 1 51 3440 2523
spec 53 5 1351
subst 3422 51 1 3441 3442
refl 59
law 3444
subst 3421 59 5 3443 3445
imp 852 963
all 3447
all 3448
= 1419 2976
imp 3450 89
all 3451
imp 3452 89
+ 2981 520
= 17 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
imp 3461 89
imp 3449 3462
imp 3463 89
imp 3464 89
imp 232 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
+ 17 0
+ 112 0
= 1 3475
add0 17
law 3477
refl 3474
law 3479
subst 3476 3474 17 3478 3480
subst 3473 17 3474 3481 1351
subst 3420 5 59 3446 3482
intro 3483
gen 3484
mp 3382 3383 3485
imp 2575 2272
all 3487
all 3488
imp 3489 2594
imp 3490 89
imp 3491 89
imp 232 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 323 2339
all 3501
all 3502
imp 3503 359
imp 3504 89
imp 3505 89
imp 232 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
* 1 233
= 5 3515
imp 3516 89
imp 3514 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3500 3522
imp 685 2339
all 3524
all 3525
imp 3526 705
imp 3527 89
imp 3528 89
imp 232 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
* 1 253
= 5 3538
imp 3539 89
imp 2422 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3537 3545
all 3546
spec 777 127 1351
spec 3547 5 3548
spec 3523 1 3549
mp 2639 3550 1351
+ 384 413
= 169 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 2272
all 3557
all 3558
* 233 127
s 3560
+ 3561 1
+ 253 521
s 3563
* 3564 5
s 3565
= 3562 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 3560
= 17 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
imp 3579 89
imp 3559 3580
imp 3581 89
imp 3582 89
imp 232 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
+ 1270 1278
= 169 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 2339
all 3597
all 3598
s 3286
* 3600 5
s 3601
= 278 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 112
= 17 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
imp 3615 89
imp 3599 3616
imp 3617 89
imp 3618 89
imp 232 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
* 2243 520
* 2747 233
= 3629 1
* 112 2654
* 127 324
= 3632 2802
subst 2668 5 2654 1351 2676
refl 3631
law 3635
subst 3633 2654 5 3634 3636
* 1 916
= 1 3632
= 3632 1
* 767 520
* 2045 1
* 5 2802
= 3642 3643
spec 86 1 1351
spec 85 112 3645
spec 3644 520 3646
= 3629 3515
= 2802 2617
spec 66 112 1351
spec 3649 1 3650
refl 3628
law 3652
subst 3648 2243 767 3651 3653
= 1 3629
* 2747 1
* 127 59
= 3656 3657
* 520 5
* 3659 1
* 520 59
= 3660 3661
all 3662
spec 86 112 1351
spec 3663 1 3664
spec 3658 520 3665
subst 3655 3628 3631 3666 3653
subst 3640 3628 3641 3654 3667
subst 3640 3641 3638 3647 3668
subst 3639 3631 3638 3669 3636
subst 3630 3641 3638 3647 3654
subst 3630 3638 3631 3670 3671
subst 3630 3631 148 3637 3672
imp 852 2339
all 3674
all 3675
* 2853 384
s 3677
+ 3678 1
= 3679 2976
imp 3680 89
all 3681
imp 3682 89
+ 2981 3677
= 17 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3683 3689
imp 3690 89
imp 3691 89
imp 3676 3692
imp 3693 89
imp 3694 89
imp 232 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
s 133
+ 127 168
+ 520 112
s 3706
= 3707 1
+ 17 127
+ 51 3709
+ 520 277
= 1 3711
= 3711 1
+ 51 17
+ 127 3714
+ 51 112
+ 520 3716
= 3717 1
+ 51 133
+ 51 3706
= 3720 314
+ 1 520
= 2252 3722
spec 15 127 1351
spec 3723 17 3724
refl 3719
law 3726
subst 3721 133 3709 3725 3727
+ 520 314
+ 51 2252
= 3729 3730
+ 233 8
+ 5 2319
= 3732 3733
all 3734
spec 34 127 1351
spec 3735 51 3736
spec 3731 17 3737
subst 3718 3719 3710 3728 3738
= 3711 2252
= 277 1
+ 17 51
+ 1 112
= 113 3743
spec 15 17 1351
spec 3744 51 3745
+ 112 51
= 1 3747
= 3747 1
s 3474
s 3475
= 3751 193
refl 3750
law 3753
subst 3752 3474 17 3478 3754
addS 17 0
law 3756
subst 3749 3750 168 3755 3757
refl 3742
law 3759
subst 3748 3742 168 3758 3760
subst 3741 3742 3714 3746 3761
refl 3705
law 3763
subst 3740 168 3714 3762 3764
subst 3713 3715 3710 3739 3765
subst 3712 3705 3710 3766 3764
+ 3709 51
+ 112 520
+ 3769 51
= 3770 1
+ 51 127
+ 17 3772
+ 112 314
+ 51 113
= 3774 3775
+ 127 8
+ 5 128
= 3777 3778
all 3779
spec 34 17 1351
spec 3780 51 3781
spec 3776 127 3782
+ 127 51
+ 17 3784
+ 520 51
+ 112 3786
= 3787 113
spec 3723 51 3724
refl 3785
law 3790
subst 3788 3784 3772 3789 3791
+ 3769 1
+ 112 2252
= 3793 3794
+ 127 5
+ 3796 1
= 3797 3777
all 3798
spec 23 17 1351
spec 3799 127 3800
spec 3795 51 3801
subst 3771 3785 3773 3792 3802
subst 3771 3773 3710 3783 3803
s 3709
= 1 3770
+ 3709 0
s 3807
+ 3769 0
s 3809
= 3810 193
add0 3709
law 3812
refl 3808
law 3814
subst 3811 3807 3709 3813 3815
addS 3709 0
law 3817
subst 3771 3808 3805 3816 3818
refl 3768
law 3820
subst 3806 3768 3805 3819 3821
= 3707 193
refl 3704
law 3824
subst 3823 133 3709 3725 3825
subst 3708 3805 3768 3822 3826
subst 3708 3768 3710 3804 3827
subst 3708 3710 3705 3767 3828
+ 384 253
= 169 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 2272
all 3835
all 3836
+ 253 520
s 3838
* 3839 5
s 3840
= 2825 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 2823
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 3854 89
imp 3837 3855
imp 3856 89
imp 3857 89
imp 232 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
+ 1270 319
= 169 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 2339
all 3872
all 3873
s 978
* 3875 5
s 3876
= 278 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 112
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
imp 3890 89
imp 3874 3891
imp 3892 89
imp 3893 89
imp 232 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
s 3867
= 169 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 2339
all 3908
all 3909
* 112 384
s 3911
+ 3912 1
s 3875
* 3914 5
s 3915
= 3913 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 3911
= 17 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
imp 3929 89
imp 3910 3930
imp 3931 89
imp 3932 89
imp 232 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3902 3941
imp 840 3942
imp 685 2394
all 3944
all 3945
* 112 1270
s 3947
+ 3948 1
= 3949 691
imp 3950 89
all 3951
imp 3952 89
+ 696 3947
= 17 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3953 3959
imp 3960 89
imp 3961 89
imp 3946 3962
imp 3963 89
imp 3964 89
imp 232 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 2795 3973
imp 840 3974
all 3975
spec 946 520 1351
spec 3976 133 3977
spec 3943 2243 3978
mp 840 3979 1351
= 3013 3877
imp 3981 89
all 3982
imp 3983 89
+ 3882 3011
= 17 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3984 3990
imp 3991 89
imp 3992 89
imp 3874 3993
imp 3994 89
imp 3995 89
imp 232 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 3514 4004
spec 4005 1 1351
mp 2653 4006 1351
mp 3866 3980 4007
subst 3703 3704 3705 3829 4008
subst 3627 3628 148 3673 4009
intro 4010
mp 2655 1351 1351
intro 4012
intro 4013
mp 2657 1351 4014
intro 4015
dne 4016
mp 2655 4011 4017
intro 4018
mp 2653 1351 1351
intro 4020
intro 4021
mp 2657 1351 4022
intro 4023
dne 4024
mp 2653 4019 4025
intro 4026
mp 2658 4027 1351
mp 3591 1351 4028
intro 4029
gen 4030
mp 2660 3551 4031
intro 4032
dne 4033
intro 4034
gen 4035
intro 4036
gen 4037
mp 3326 3486 4038
intro 4039
intro 4040
gen 4041
gen 4042
gen 4043
mp 1025 3285 4044
intro 4045
* 127 233
s 4047
+ 4048 1
= 4049 2580
imp 4050 89
all 4051
imp 4052 89
+ 2585 4047
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 2578 4062
imp 4063 89
imp 4064 89
imp 232 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
= 169 1278
imp 4074 89
all 4075
imp 4076 89
imp 4077 963
all 4078
all 4079
* 520 253
s 4081
+ 4082 1
s 343
* 4084 5
s 4085
= 4083 4086
imp 4087 89
all 4088
imp 4089 89
* 1 4086
+ 4091 4081
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4090 4097
imp 4098 89
imp 4099 89
imp 4080 4100
imp 4101 89
imp 4102 89
imp 232 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
* 168 520
s 4112
= 7 4113
imp 4114 89
all 4115
imp 4116 89
* 1 4113
+ 4118 5
= 233 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4117 4124
imp 4125 89
imp 4126 252
imp 4077 4127
all 4128
all 4129
imp 4130 89
imp 4099 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
s 413
* 4139 5
s 4140
= 278 4141
imp 4142 89
all 4143
imp 4144 89
* 1 4141
+ 4146 112
= 17 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4145 4152
imp 4153 89
= 169 385
imp 4155 89
all 4156
imp 4157 89
imp 882 252
imp 4158 4159
all 4160
all 4161
imp 4162 89
imp 4154 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 840 4171
* 17 127
= 384 816
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 814 4178
imp 4179 89
imp 4180 252
imp 237 4181
all 4182
all 4183
imp 4184 89
imp 294 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 840 4193
all 4194
all 4195
spec 844 5 1351
spec 4196 1 4197
spec 842 277 4198
spec 4172 4173 4199
mp 840 4200 1351
imp 4158 2272
all 4202
all 4203
* 233 319
s 4205
+ 4206 1
= 4207 4141
imp 4208 89
all 4209
imp 4210 89
+ 4146 4205
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 89
imp 4204 4220
imp 4221 89
imp 4222 89
imp 232 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
= 169 1479
imp 4232 89
all 4233
imp 4234 89
imp 4235 2339
all 4236
all 4237
* 253 384
s 4239
+ 4240 1
s 1278
* 4242 5
s 4243
= 4241 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 4239
= 17 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
imp 4257 89
imp 4238 4258
imp 4259 89
imp 4260 89
imp 232 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
= 112 225
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 223 4274
imp 4275 89
= 520 245
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 243 4281
imp 4282 89
= 520 2264
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 2263 4288
imp 4289 89
imp 4283 4290
imp 4158 4291
all 4292
all 4293
= 112 4212
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4211 4299
imp 4300 89
imp 4301 89
imp 4294 4302
imp 4303 89
imp 4304 89
imp 4276 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
spec 4267 5 1351
spec 4308 1 1351
* 51 112
s 4313
= 217 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 51
= 127 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
= 314 413
imp 4328 89
all 4329
imp 4330 89
* 51 127
s 4332
= 7 4333
imp 4334 89
all 4335
imp 4336 89
* 1 4333
+ 4338 5
= 520 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4337 4344
imp 4345 89
s 2745
= 7 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 5
= 112 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
imp 4346 4360
imp 4331 4361
spec 4129 0 1351
spec 4362 51 4363
spec 657 520 1351
mp 1892 4364 4365
mp 4327 4366 1351
mp 232 1351 4367
= 5 253
imp 4369 89
* 257 520
s 4371
= 950 4372
imp 4373 89
all 4374
imp 4375 89
* 1 4372
+ 4377 948
= 233 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4376 4383
imp 4384 89
+ 257 1
= 4386 1278
imp 4387 89
all 4388
imp 4389 89
s 277
+ 4391 1
= 4392 385
imp 4393 89
all 4394
imp 4395 89
* 4391 233
s 4397
= 7 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 5
= 253 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
* 4391 127
s 4412
= 7 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 5
= 520 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
imp 4411 4426
imp 4396 4427
* 1 319
imp 823 4126
imp 4235 4430
all 4431
spec 4432 6 1351
spec 4428 4429 4433
= 4392 6
imp 4435 89
all 4436
imp 4437 89
imp 374 4438
spec 175 6 1351
spec 4439 253 4440
mp 323 4441 1351
mp 4390 4434 4442
= 278 384
imp 4444 89
all 4445
imp 4446 89
* 277 233
s 4448
= 7 4449
imp 4450 89
all 4451
imp 4452 89
* 1 4449
+ 4454 5
= 253 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4453 4460
imp 4461 89
= 2259 4398
imp 4463 89
all 4464
imp 4465 89
+ 4403 2257
= 253 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4466 4472
imp 4473 89
imp 4462 4474
imp 4447 4475
* 257 253
s 4477
= 2326 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 2324
= 319 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
imp 823 4491
imp 1274 4492
all 4493
spec 4494 5 1351
spec 4476 1 4495
mp 323 4496 1351
all 4432
= 169 1590
imp 4499 89
all 4500
imp 4501 89
imp 4502 883
all 4503
all 4504
= 278 385
imp 4506 89
all 4507
imp 4508 89
imp 611 4462
imp 4509 4510
imp 4505 4511
s 1471
= 169 4513
imp 4514 89
all 4515
imp 4516 89
* 168 384
s 4518
= 7 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 5
= 1270 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 4532 823
imp 4517 4533
all 4534
all 4535
imp 4126 823
imp 4235 4537
imp 4536 4538
all 4539
* 168 1270
s 4541
= 7 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 5
= 375 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
imp 4555 867
imp 852 4556
all 4557
all 4558
imp 882 867
imp 890 4560
imp 4559 4561
all 4562
all 4563
* 168 375
s 4565
= 7 4566
imp 4567 89
all 4568
imp 4569 89
* 1 4566
+ 4571 5
= 1471 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4570 4577
imp 4578 89
= 1270 875
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 873 4584
imp 4585 89
imp 4579 4586
imp 852 4587
all 4588
all 4589
= 319 898
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 896 4595
imp 4596 89
imp 4597 4532
imp 890 4598
imp 4590 4599
all 4600
all 4601
all 4602
* 168 1471
s 4604
= 7 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 5
= 1582 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 882
imp 852 4619
all 4620
all 4621
imp 905 4555
imp 890 4623
imp 4622 4624
all 4625
all 4626
all 4627
all 4628
= 2922 860
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 858 4634
imp 4635 89
imp 4636 882
imp 852 4637
all 4638
all 4639
= 1471 875
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 873 4645
imp 4646 89
imp 905 4647
imp 890 4648
imp 4640 4649
all 4650
all 4651
all 4652
all 4653
all 4654
spec 914 520 1351
spec 4655 127 4656
spec 4629 112 4657
spec 4603 17 4658
spec 4564 413 4659
spec 4540 5 4660
spec 4512 1 4661
mp 4498 4662 1351
mp 4077 4663 1351
mp 252 4664 1351
mp 4126 4497 4665
mp 4385 4443 4666
intro 4667
= 25 319
imp 4669 89
all 4670
imp 4671 89
= 17 1
imp 4673 89
imp 4674 374
imp 121 4675
spec 210 5 1351
spec 4676 253 4677
= 278 6
imp 4679 89
all 4680
imp 4681 89
imp 4682 121
spec 847 5 1351
spec 4683 253 4684
mp 4077 4685 1351
mp 4672 4678 4686
mp 4370 4687 1351
mp 323 4668 4688
mp 962 1351 4689
intro 4690
* 17 1270
s 4692
+ 4693 1
s 6
* 4695 127
s 4696
= 4694 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 4692
= 520 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
subst 2668 5 253 1351 2676
s 385
* 4712 127
s 4713
= 2259 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 2257
= 520 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
* 1278 112
s 4728
= 7 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 5
= 127 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
= 1538 4729
imp 4743 89
all 4744
imp 4745 89
+ 4734 253
= 127 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
+ 1278 1
* 385 127
s 4756
= 4755 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 319
= 520 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
= 7 4757
imp 4771 89
all 4772
imp 4773 89
+ 4762 5
= 520 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
= 253 1
imp 4782 4783
imp 4770 4784
* 1479 520
s 4786
= 169 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 17
= 233 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
= 7 4787
imp 4801 89
all 4802
imp 4803 89
+ 4792 5
= 233 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
imp 4812 104
imp 4800 4813
all 4814
= 169 4449
imp 4816 89
all 4817
imp 4818 89
+ 4454 17
= 253 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4819 4825
imp 4826 89
imp 4462 104
imp 4827 4828
all 4829
all 4830
= 319 592
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 590 4836
imp 4837 89
= 319 604
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 603 4843
imp 4844 89
imp 4845 104
imp 4838 4846
all 4847
all 4848
all 4849
spec 617 112 1351
spec 4850 17 4851
spec 4831 253 4852
spec 4815 233 4853
spec 4785 1 4854
* 1278 520
s 4856
= 1538 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 253
= 233 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
= 4755 1278
imp 4871 89
all 4872
imp 4873 89
+ 385 1
= 4875 385
imp 4876 89
all 4877
imp 4878 89
* 385 233
s 4880
= 7 4881
imp 4882 89
all 4883
imp 4884 89
* 1 4881
+ 4886 5
= 253 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4885 4892
imp 4893 89
imp 4894 4782
imp 4879 4895
spec 4432 253 1351
spec 4896 233 4897
spec 92 413 1351
mp 4874 4898 4899
mp 4870 4900 1351
mp 4754 4855 4901
* 6 127
s 4903
= 169 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 17
= 520 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
subst 4917 5 253 1351 1351
mp 4742 4902 4918
subst 4727 233 1 4919 1351
subst 4710 253 5 4711 4920
mp 962 1351 4921
intro 4922
mp 4370 4691 4923
intro 4924
dne 4925
intro 4926
intro 4927
gen 4928
gen 4929
mp 4080 1351 4930
mp 4099 4931 1351
intro 4932
mp 4102 4368 4933
intro 4934
mp 4105 4312 4935
intro 4936
mp 4310 4311 4937
intro 4938
intro 4939
mp 4130 1351 1351
intro 4941
intro 4942
mp 4132 1351 4943
intro 4944
dne 4945
mp 4130 4940 4946
intro 4947
mp 4099 1351 1351
intro 4949
intro 4950
mp 4132 1351 4951
intro 4952
dne 4953
mp 4099 4948 4954
intro 4955
mp 4133 4956 1351
mp 4269 1351 4957
intro 4958
gen 4959
mp 4135 1351 4960
intro 4961
dne 4962
mp 4231 1351 4963
intro 4964
gen 4965
mp 4138 4201 4966
intro 4967
dne 4968
intro 4969
mp 294 1351 1351
intro 4971
intro 4972
mp 296 1351 4973
intro 4974
dne 4975
mp 294 4970 4976
intro 4977
mp 276 1351 1351
intro 4979
intro 4980
mp 296 1351 4981
intro 4982
dne 4983
mp 276 4978 4984
intro 4985
mp 297 1351 1351
intro 4987
intro 4988
mp 299 1351 4989
intro 4990
dne 4991
mp 297 4986 4992
intro 4993
mp 232 1351 1351
intro 4995
intro 4996
mp 299 1351 4997
intro 4998
dne 4999
mp 232 4994 5000
intro 5001
mp 300 5002 1351
mp 4111 1351 5003
intro 5004
gen 5005
mp 302 1351 5006
intro 5007
dne 5008
mp 4073 1351 5009
intro 5010
gen 5011
mp 305 1351 5012
intro 5013
dne 5014
intro 5015
intro 5016
gen 5017
gen 5018
gen 5019
mp 947 4046 5020
intro 5021
* 277 253
s 5023
= 7 5024
imp 5025 89
all 5026
imp 5027 89
* 1 5024
+ 5029 5
= 319 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5028 5035
imp 5036 89
imp 5037 89
all 5038
imp 867 89
all 5040
imp 5041 89
= 1270 245
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 243 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
all 5052
spec 680 233 1351
spec 5053 520 5054
spec 5042 5 5055
= 169 5024
imp 5057 89
all 5058
imp 5059 89
+ 5029 17
= 319 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5060 5066
imp 5067 89
* 279 319
s 5069
= 7 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 5
= 384 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
* 277 520
s 5084
= 169 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 17
= 233 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
= 7 5085
imp 5099 89
all 5100
imp 5101 89
+ 5090 5
= 233 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
* 279 233
s 5111
= 169 5112
imp 5113 89
all 5114
imp 5115 89
* 1 5112
+ 5117 17
= 253 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5116 5123
imp 5124 89
= 7 5112
imp 5126 89
all 5127
imp 5128 89
+ 5117 5
= 253 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5129 5135
imp 5136 89
imp 5137 104
imp 5125 5138
* 521 253
s 5140
= 169 5141
imp 5142 89
all 5143
imp 5144 89
* 1 5141
+ 5146 17
= 319 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5145 5152
imp 5153 89
= 7 5141
imp 5155 89
all 5156
imp 5157 89
+ 5146 5
= 319 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5166 104
imp 5154 5167
all 5168
* 277 319
s 5170
= 169 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 17
= 384 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
= 7 5171
imp 5185 89
all 5186
imp 5187 89
+ 5176 5
= 384 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 104
imp 5184 5197
all 5198
all 5199
= 1270 592
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 590 5205
imp 5206 89
= 1270 604
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 603 5212
imp 5213 89
imp 5214 104
imp 5207 5215
all 5216
all 5217
all 5218
spec 617 520 1351
spec 5219 127 5220
spec 5200 17 5221
spec 5169 1 5222
spec 5139 5 5223
= 278 127
imp 5225 89
all 5226
imp 5227 89
= 383 520
imp 5229 89
all 5230
imp 5231 89
imp 5083 5137
imp 5232 5233
imp 237 4533
all 5235
spec 5236 17 1351
spec 5234 1 5237
mp 5228 5238 1351
mp 5037 5239 1351
mp 5110 5224 5240
mp 5098 5241 1351
subst 5083 1 5 5242 1351
mp 5068 1351 5243
intro 5244
gen 5245
mp 5039 5056 5246
intro 5247
dne 5248
intro 5249
intro 5250
intro 5251
gen 5252
gen 5253
gen 5254
gen 5255
gen 5256
gen 5257
gen 5258
mp 915 5022 5259
intro 5260
+ 3742 1
+ 5 51
= 5262 5263
imp 5264 89
all 5265
imp 5266 89
= 3797 18
imp 5268 89
all 5269
imp 5270 89
= 128 17
imp 5272 89
all 5273
imp 5274 89
imp 5271 5275
all 5276
spec 166 5 1351
spec 5277 1 5278
spec 164 51 5279
= 169 5263
imp 5281 89
all 5282
imp 5283 89
= 5262 168
imp 5285 89
all 5286
imp 5287 89
+ 3747 1
= 5289 277
imp 5290 89
all 5291
imp 5292 89
= 5289 5
imp 5294 89
all 5295
imp 5296 89
imp 374 5297
imp 5293 5298
+ 3784 1
= 5300 17
imp 5301 89
all 5302
imp 5303 89
= 5300 5
imp 5305 89
all 5306
imp 5307 89
imp 108 5308
imp 5304 5309
all 5310
spec 125 5263 1351
spec 5311 6 5312
spec 5299 2184 5313
= 5263 6
= 3742 1
imp 5316 5297
spec 110 5263 1351
spec 5317 6 5318
+ 51 5
= 1 168
= 168 1
= 25 42
spec 15 5 1351
spec 5323 51 5324
= 1 3742
+ 5 0
s 5327
= 3750 193
add0 5
law 5330
refl 5328
law 5332
subst 5329 5327 5 5331 5333
addS 5 0
law 5335
subst 5316 5328 6 5334 5336
refl 5263
law 5338
subst 5326 5263 6 5337 5339
subst 5322 5263 5320 5325 5340
refl 6
law 5342
subst 5321 6 5320 5341 5343
subst 5316 5320 6 5344 5325
mp 5315 5319 5345
mp 5288 5314 5346
= 7 5263
imp 5348 89
all 5349
imp 5350 89
= 278 168
imp 5352 89
all 5353
imp 5354 89
imp 186 374
imp 5355 5356
spec 1688 193 1689
spec 5357 2184 5358
mp 173 5359 1351
= 193 2184
= 6 1
imp 5362 186
spec 110 193 1351
spec 5363 2184 5364
= 1 5263
spec 15 1 1351
spec 14 51 5367
refl 2184
law 5369
subst 5366 2184 314 5368 5370
= 5263 1
s 2166
= 5328 193
add0 1
law 5375
refl 5373
law 5377
subst 5374 2166 1 5376 5378
addS 1 0
law 5380
subst 5372 5373 193 5379 5381
subst 5366 2184 193 5382 5370
subst 5362 2184 314 5368 5383
subst 5362 314 2184 5371 5384
mp 5361 5365 5385
mp 5351 5360 5386
mp 5284 5347 5387
mp 5267 5280 5388
intro 5389
gen 5390
gen 5391
mp 848 5261 5392
intro 5393
imp 867 252
imp 720 5395
all 5396
all 5397
imp 5398 89
imp 754 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 4532 252
imp 237 5408
all 5409
all 5410
imp 5411 89
imp 294 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
all 5420
= 375 816
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 814 5426
imp 5427 89
imp 5428 252
imp 237 5429
all 5430
all 5431
imp 5432 89
imp 294 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
all 5441
all 5442
spec 839 112 1351
spec 5443 17 5444
spec 5421 5 5445
spec 5407 1 5446
intro 5447
gen 5448
gen 5449
gen 5450
gen 5451
mp 845 5394 5452
intro 5453
= 383 2580
imp 5455 89
all 5456
imp 5457 89
+ 2585 127
= 17 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
imp 5466 89
imp 2578 5467
imp 5468 89
imp 5469 89
imp 232 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 2605 104
imp 5478 5479
all 5480
all 5481
imp 806 5482
all 5483
= 383 219
imp 5485 89
all 5486
imp 5487 89
+ 224 127
= 17 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
imp 5496 89
imp 2550 5497
imp 5498 89
imp 5499 89
imp 232 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 2561 104
imp 5508 5509
all 5510
all 5511
ind 806
imp 3340 650
spec 652 17 1351
spec 5514 1 5515
mp 2561 5516 1351
subst 2521 1 51 5517 2523
spec 5514 5 5515
mp 5508 5519 1351
subst 4673 51 1 5518 5520
intro 5521
intro 5522
gen 5523
gen 5524
mp 5512 5513 5525
= 17 2617
imp 5527 89
imp 2616 5528
imp 5529 89
imp 5530 89
all 5531
= 278 4086
imp 5533 89
all 5534
imp 5535 89
+ 4091 112
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 4080 5545
imp 5546 89
imp 5547 89
imp 232 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 2275 1222
imp 5557 89
imp 5558 89
imp 232 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 2656
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5556 5572
imp 685 2272
all 5574
all 5575
imp 5576 705
imp 5577 89
imp 5578 89
imp 232 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 720 2339
all 5588
all 5589
imp 5590 755
imp 5591 89
imp 5592 89
imp 232 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 3517
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5587 5606
all 5607
spec 777 112 1351
spec 5608 17 5609
spec 5573 5 5610
mp 5478 5611 1351
= 17 2654
imp 5613 89
imp 5567 5614
imp 5615 89
imp 5616 89
all 5617
= 383 4086
imp 5619 89
all 5620
imp 5621 89
+ 4091 127
= 17 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5622 5628
imp 5629 89
imp 5630 89
imp 4080 5631
imp 5632 89
imp 5633 89
imp 232 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 4154 89
imp 4204 5643
imp 5644 89
imp 5645 89
imp 232 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 2342 1321
imp 5655 89
imp 5656 89
imp 232 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 3517
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5654 5670
spec 3547 112 3548
spec 5671 5 5672
mp 5642 5673 1351
= 112 17
= 127 1
* 17 233
= 5677 1
= 1 112
mp 5613 1351 1351
intro 5680
intro 5681
mp 5615 1351 5682
intro 5683
dne 5684
refl 17
law 5686
subst 5679 17 2654 5685 5687
= 5677 3515
imp 2275 1195
imp 5690 89
imp 5691 89
imp 232 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
= 1419 1280
imp 5701 89
all 5702
imp 5703 89
+ 1285 520
= 17 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5704 5710
imp 5711 89
imp 5712 89
imp 2342 5713
imp 5714 89
imp 5715 89
imp 232 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5665 4673
imp 5724 5725
imp 3134 104
imp 2408 5727
all 5728
spec 5729 5 1351
spec 5726 1 5730
= 112 1105
imp 5732 89
imp 5700 5733
mp 5700 1351 1351
intro 5735
intro 5736
mp 5734 1351 5737
intro 5738
dne 5739
mp 5700 5731 5740
mp 5567 1351 1351
intro 5742
intro 5743
mp 5615 1351 5744
intro 5745
dne 5746
mp 5567 5741 5747
refl 1105
law 5749
subst 5689 5 1 5748 5750
subst 5678 2654 17 5688 5751
mp 5732 1351 1351
intro 5753
intro 5754
mp 5734 1351 5755
intro 5756
dne 5757
subst 5676 1105 17 5752 5758
mp 5675 1351 5759
intro 5760
gen 5761
mp 5618 5674 5762
intro 5763
dne 5764
mp 37 1351 5765
intro 5766
gen 5767
mp 5532 5612 5768
intro 5769
dne 5770
intro 5771
intro 5772
gen 5773
gen 5774
intro 5775
gen 5776
mp 5484 5526 5777
gen 5778
mp 808 5454 5779
intro 5780
imp 5532 89
= 112 2654
imp 5783 89
imp 5567 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
* 521 17
s 5790
= 7 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 5
= 112 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
imp 5804 89
all 5805
imp 4283 89
all 5807
imp 5808 89
all 5809
spec 680 5 1351
spec 5810 1 5811
spec 678 112 5812
= 127 3515
imp 5814 89
imp 5665 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
spec 5818 1 1351
= 127 225
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 223 5826
imp 5827 89
= 233 245
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 243 5833
imp 5834 89
= 233 955
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 954 5840
imp 5841 89
imp 5835 5842
imp 323 5843
all 5844
all 5845
= 169 345
imp 5847 89
all 5848
imp 5849 89
+ 350 17
= 127 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 89
imp 5846 5859
imp 5860 89
imp 5861 89
imp 5828 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
spec 5565 17 1351
= 217 4347
imp 5869 89
all 5870
imp 5871 89
+ 4352 51
= 112 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
* 257 127
s 5881
= 723 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 721
= 520 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
imp 905 5895
imp 720 5896
all 5897
all 5898
imp 5899 5805
imp 5900 89
imp 5901 89
imp 5880 5902
imp 5903 89
spec 5865 5 1351
mp 5880 1351 1351
= 278 1278
imp 5907 89
all 5908
imp 5909 89
* 4391 520
s 5911
= 950 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 948
= 233 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5110 5925
imp 5910 5926
* 257 233
s 5928
= 2259 5929
imp 5930 89
all 5931
imp 5932 89
* 1 5929
+ 5934 2257
= 253 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5933 5940
imp 5941 89
imp 882 5942
imp 4158 5943
all 5944
spec 5945 5 1351
spec 5927 1 5946
= 2374 413
imp 5948 89
all 5949
imp 5950 89
= 278 319
imp 5952 89
all 5953
imp 5954 89
+ 319 1
= 5956 5
imp 5957 89
all 5958
imp 5959 89
imp 5960 374
imp 5955 5961
spec 1688 233 1689
spec 5962 343 5963
mp 720 5964 1351
spec 102 233 1351
mp 5951 5965 5966
mp 2575 5947 5967
mp 905 5968 1351
intro 5969
intro 5970
gen 5971
gen 5972
mp 5899 1351 5973
mp 5804 5974 1351
intro 5975
mp 5901 5906 5976
intro 5977
mp 5904 5905 5978
intro 5979
mp 5867 5868 5980
intro 5981
mp 5567 1351 5982
* 1733 17
s 5984
= 326 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 324
= 112 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
= 383 5985
imp 5999 89
all 6000
imp 6001 89
+ 5990 127
= 112 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
* 4084 112
s 6011
= 1419 6012
imp 6013 89
all 6014
imp 6015 89
* 1 6012
+ 6017 520
= 127 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6016 6023
imp 6024 89
= 7 6012
imp 6026 89
all 6027
imp 6028 89
+ 6017 5
= 127 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6029 6035
imp 6036 89
imp 6037 5676
imp 6025 6038
* 4139 127
s 6040
= 169 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 17
= 520 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
= 7 6041
imp 6055 89
all 6056
imp 6057 89
+ 6046 5
= 520 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6058 6064
imp 6065 89
imp 6066 104
imp 6054 6067
all 6068
imp 5110 104
imp 5098 6070
all 6071
all 6072
= 253 592
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 590 6078
imp 6079 89
= 253 604
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 603 6085
imp 6086 89
imp 6087 104
imp 6080 6088
all 6089
all 6090
all 6091
spec 617 17 1351
spec 6092 5 6093
spec 6073 279 6094
spec 6069 112 6095
spec 6039 2654 6096
mp 6010 6097 1351
= 1419 521
imp 6099 89
all 6100
imp 6101 89
= 461 343
imp 6103 89
all 6104
imp 6105 89
* 343 112
s 6107
= 7 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 5
= 127 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
= 256 6012
imp 6122 89
all 6123
imp 6124 89
+ 6017 254
= 127 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6125 6131
imp 6132 89
imp 6121 6133
imp 6106 6134
imp 2575 5896
all 6136
spec 6137 127 1351
spec 6135 1 6138
spec 92 279 1351
mp 6102 6139 6140
mp 5804 6141 1351
mp 5998 6098 6142
mp 5783 5983 6143
intro 6144
mp 5786 5821 6145
intro 6146
mp 5820 1351 6147
intro 6148
gen 6149
mp 5806 5813 6150
intro 6151
dne 6152
intro 6153
mp 704 1351 1351
intro 6155
intro 6156
mp 706 1351 6157
intro 6158
dne 6159
mp 704 6154 6160
intro 6161
mp 688 1351 1351
intro 6163
intro 6164
mp 706 1351 6165
intro 6166
dne 6167
mp 688 6162 6168
intro 6169
mp 707 1351 1351
intro 6171
intro 6172
mp 709 1351 6173
intro 6174
dne 6175
mp 707 6170 6176
intro 6177
mp 709 1351 4997
intro 6179
dne 6180
mp 232 6178 6181
intro 6182
mp 710 6183 1351
mp 5789 1351 6184
intro 6185
gen 6186
mp 712 1351 6187
intro 6188
dne 6189
mp 5782 1351 6190
intro 6191
gen 6192
mp 715 1351 6193
intro 6194
dne 6195
intro 6196
gen 6197
gen 6198
gen 6199
mp 778 5781 6200
intro 6201
imp 579 89
all 6203
* 586 1
+ 6205 5
= 6206 17
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 603 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
* 193 5
spec 669 6217 1351
spec 6216 17 6218
imp 611 89
all 6220
imp 6221 89
spec 6220 1 1351
= 6206 520
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 603 6228
imp 6229 89
imp 6230 611
* 4113 1
+ 6232 5
= 6233 233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 4117 6238
imp 6239 89
imp 6240 4126
all 6241
= 572 253
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 243 6247
imp 6248 89
= 253 245
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 243 6254
imp 6255 89
imp 6249 6256
all 6257
all 6258
spec 674 112 1351
spec 6259 17 6260
spec 6242 5 6261
spec 6231 1 6262
mp 579 6263 1351
mp 252 6223 6264
intro 6265
mp 6222 1351 6266
intro 6267
gen 6268
mp 6204 6219 6269
intro 6270
dne 6271
gen 6272
gen 6273
gen 6274
mp 681 6202 6275
intro 6276
mp 243 1351 1351
intro 6278
intro 6279
mp 578 1351 6280
intro 6281
dne 6282
mp 243 1351 6283
mp 576 1351 1351
intro 6285
intro 6286
mp 578 1351 6287
intro 6288
dne 6289
spec 594 1 1351
= 520 1
* 586 5
+ 6293 17
= 6294 42
= 6205 591
spec 66 239 1351
spec 6296 1 6297
refl 572
law 6299
subst 6295 571 244 6298 6300
= 1 6294
subst 6302 572 127 1351 6300
subst 6292 572 245 6301 6303
mp 246 6291 6304
intro 6305
mp 596 1351 6306
intro 6307
gen 6308
mp 575 6290 6309
intro 6310
dne 6311
mp 249 6284 6312
intro 6313
intro 6314
gen 6315
gen 6316
gen 6317
gen 6318
mp 675 6277 6319
intro 6320
= 557 168
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 556 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 668 6331
all 6332
= 7 168
imp 6334 89
all 6335
imp 6336 89
* 168 1
+ 6338 5
= 6339 0
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6337 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
ind 668
+ 58 0
= 6351 0
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 657 6356
imp 6357 89
spec 6347 0 1351
spec 657 1 1351
mp 657 1351 6360
* 193 0
+ 6362 0
= 6363 0
spec 6353 0 1351
* 6 0
+ 6366 0
= 6367 1
mul0 193
law 6369
add0 6362
law 6371
subst 6368 6362 0 6370 6372
mp 6364 6365 6373
intro 6374
mp 6355 6361 6375
intro 6376
mp 6358 6359 6377
intro 6378
mp 6349 6350 6379
= 7 279
imp 6381 89
all 6382
imp 6383 89
+ 528 5
= 6385 277
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
mp 662 1351 1351
intro 6396
intro 6397
mp 664 1351 6398
intro 6399
dne 6400
= 7 521
imp 6402 89
all 6403
imp 6404 89
* 521 1
+ 6406 5
= 6407 279
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
= 6 277
imp 6418 89
= 4386 279
imp 6420 89
all 6421
imp 6422 89
+ 528 168
= 6424 277
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
spec 6415 6 1351
= 169 279
imp 6433 89
all 6434
imp 6435 89
imp 5322 89
= 4392 5
imp 6438 89
all 6439
imp 6440 89
imp 6437 6441
imp 374 6442
spec 210 6 1351
spec 6443 277 6444
mp 6436 6445 1351
mp 6419 6446 1351
mp 6423 1351 6447
+ 544 6
= 6449 168
spec 6426 1 1351
+ 280 168
= 6452 1
s 557
+ 280 17
s 6455
= 6456 193
refl 6454
law 6458
subst 6457 557 17 1351 6459
addS 544 5
law 6461
subst 6453 6454 168 6460 6462
mp 6450 6451 6463
intro 6464
mp 6428 6448 6465
intro 6466
mp 6431 6432 6467
intro 6468
mp 6417 1351 6469
intro 6470
+ 528 0
= 6472 277
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 1768 6477
imp 6478 89
spec 6415 0 1351
spec 657 112 1351
mp 1768 1351 6481
* 277 193
+ 6483 0
= 6484 168
spec 6474 193 1351
* 279 6
+ 6487 0
= 6488 1
+ 544 277
+ 280 279
= 6491 1
+ 64 1
+ 64 168
= 6493 6494
= 1 279
subst 5321 6 277 1351 5343
refl 277
law 6498
subst 6496 277 6 6497 6499
+ 58 6
refl 6501
law 6502
subst 6495 6 277 6500 6503
subst 6492 6449 168 6463 6504
mulS 277 1
law 6506
add0 6483
law 6508
subst 6489 6483 6490 6507 6509
subst 6489 6490 168 6505 6510
mp 6485 6486 6511
intro 6512
mp 6476 6482 6513
intro 6514
mp 6479 6480 6515
intro 6516
mp 6417 1351 6517
intro 6518
mp 6419 6471 6519
intro 6520
dne 6521
mp 6417 1351 6522
intro 6523
gen 6524
mp 661 6401 6525
intro 6526
dne 6527
intro 6528
mp 556 1351 1351
intro 6530
intro 6531
mp 664 1351 6532
intro 6533
dne 6534
mp 556 6529 6535
mp 6395 1351 6536
intro 6537
gen 6538
mp 667 1351 6539
intro 6540
dne 6541
intro 6542
gen 6543
mp 6333 6380 6544
gen 6545
mp 670 6321 6546
intro 6547
imp 97 657
spec 175 0 1351
spec 6549 1 6550
spec 97 1 1351
mp 97 6551 6552
gen 6553
mp 658 6548 6554
intro 6555
= 5 51
= 17 51
= 383 4347
imp 6559 89
all 6560
imp 6561 89
+ 4352 127
= 112 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6562 6568
imp 6569 89
= 112 1
imp 4360 6571
imp 6570 6572
= 169 4314
imp 6574 89
all 6575
imp 6576 89
+ 4319 17
= 127 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6577 6583
imp 6584 89
= 7 4314
imp 6586 89
all 6587
imp 6588 89
+ 4319 5
= 127 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6589 6595
imp 6596 89
imp 6597 104
imp 6585 6598
all 6599
= 233 592
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 590 6605
imp 6606 89
= 233 604
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 603 6612
imp 6613 89
imp 6614 104
imp 6607 6615
all 6616
all 6617
all 6618
spec 617 5 1351
spec 6619 1 6620
spec 615 0 6621
spec 6600 17 6622
spec 6573 51 6623
mp 637 6624 1351
mp 232 6625 1351
intro 6626
mp 637 1351 1351
intro 6628
intro 6629
mp 639 1351 6630
intro 6631
dne 6632
mp 637 6627 6633
intro 6634
mp 625 1351 1351
intro 6636
intro 6637
mp 639 1351 6638
intro 6639
dne 6640
mp 625 6635 6641
intro 6642
mp 640 1351 1351
intro 6644
intro 6645
mp 642 1351 6646
intro 6647
dne 6648
mp 640 6643 6649
intro 6650
mp 642 1351 4997
intro 6652
dne 6653
mp 232 6651 6654
intro 6655
mp 643 6656 1351
mp 6558 1351 6657
intro 6658
gen 6659
mp 645 1351 6660
intro 6661
dne 6662
mp 6557 1351 6663
intro 6664
gen 6665
mp 648 1351 6666
intro 6667
dne 6668
intro 6669
gen 6670
gen 6671
mp 653 6556 6672
intro 6673
+ 6205 17
= 6675 520
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 590 6680
imp 6681 89
* 279 520
s 6683
= 278 6684
imp 6685 89
all 6686
imp 6687 89
* 6684 1
+ 6689 112
= 6690 233
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
= 7 6684
imp 6698 89
all 6699
imp 6700 89
+ 6689 5
= 6702 233
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6701 6707
imp 6708 89
imp 6709 4673
imp 6697 6710
* 521 233
s 6712
= 169 6713
imp 6714 89
all 6715
imp 6716 89
* 6713 1
+ 6718 17
= 6719 253
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
= 7 6713
imp 6727 89
all 6728
imp 6729 89
+ 6718 5
= 6731 253
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 6738 104
imp 6726 6739
all 6740
= 545 319
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 543 6746
imp 6747 89
= 557 319
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 556 6753
imp 6754 89
imp 6755 104
imp 6748 6756
all 6757
all 6758
spec 569 127 1351
spec 6759 238 6760
spec 6741 5 6761
spec 6711 1 6762
* 1 6684
+ 6764 5
= 233 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6701 6770
imp 6771 89
imp 6772 6709
* 869 1
+ 6774 5
= 6775 253
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 873 6780
imp 6781 89
imp 882 6782
all 6783
= 319 245
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 243 6789
imp 6790 89
= 572 319
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 243 6796
imp 6797 89
imp 6791 6798
all 6799
all 6800
spec 583 127 1351
spec 6801 112 6802
spec 6784 17 6803
spec 6773 5 6804
mp 599 6805 1351
mp 6682 6763 6806
spec 6773 1 6804
mp 611 6808 1351
mp 6230 6807 6809
intro 6810
intro 6811
gen 6812
gen 6813
gen 6814
gen 6815
gen 6816
mp 618 6674 6817
intro 6818
mp 251 1351 6280
intro 6820
dne 6821
mp 243 1351 6822
mp 249 1351 1351
intro 6824
intro 6825
mp 251 1351 6826
intro 6827
dne 6828
spec 6677 1 1351
= 6294 1
= 1 520
refl 127
law 6833
subst 6832 127 245 1351 6834
subst 6831 245 127 6835 6301
mp 573 6830 6836
intro 6837
mp 6679 1351 6838
intro 6839
gen 6840
mp 248 6829 6841
intro 6842
dne 6843
mp 576 6823 6844
intro 6845
intro 6846
gen 6847
gen 6848
gen 6849
gen 6850
mp 584 6819 6851
intro 6852
imp 530 89
all 6854
= 526 6455
+ 1 127
= 6857 3743
= 127 112
imp 6858 6859
= 3722 13
= 520 5
imp 6861 6862
all 6863
spec 46 112 1351
spec 6864 17 6865
spec 6860 280 6866
+ 5790 127
= 6868 1
= 233 1
+ 6406 112
+ 5790 112
= 6871 6872
= 8 112
imp 6874 89
all 6875
imp 6876 89
imp 6877 4673
imp 121 6878
spec 214 5 1351
spec 6879 1 6880
= 278 521
imp 6882 89
all 6883
imp 6884 89
= 383 343
imp 6886 89
all 6887
imp 6888 89
+ 740 112
= 6890 233
+ 6406 127
= 6892 233
imp 6893 204
imp 6891 6894
imp 6889 6895
= 1419 413
imp 6897 89
all 6898
imp 6899 89
+ 344 127
= 6901 253
* 343 1
+ 6903 520
= 6904 253
imp 6905 204
imp 6902 6906
imp 6900 6907
all 6908
= 461 1278
imp 6910 89
all 6911
imp 6912 89
+ 1180 520
= 6914 319
* 413 1
+ 6916 17
= 6917 319
imp 6918 204
imp 6915 6919
imp 6913 6920
all 6921
all 6922
= 383 385
imp 6924 89
all 6925
imp 6926 89
+ 1279 112
= 6928 384
* 1278 1
+ 6930 17
= 6931 384
imp 6932 204
imp 6929 6933
imp 6927 6934
all 6935
all 6936
all 6937
= 526 1270
= 529 1270
imp 6940 204
imp 6939 6941
imp 525 6942
all 6943
all 6944
all 6945
all 6946
spec 538 520 1351
spec 6947 127 6948
spec 6938 17 6949
spec 6923 112 6950
spec 6909 1 6951
spec 6896 5 6952
mp 6885 6953 1351
mp 530 6954 1351
mp 527 6955 1351
mp 108 6881 6956
= 1419 343
imp 6958 89
all 6959
imp 6960 89
= 6868 233
= 6871 233
imp 6963 6877
imp 6962 6964
imp 6961 6965
= 461 413
imp 6967 89
all 6968
imp 6969 89
+ 344 520
= 6971 253
+ 6903 127
= 6973 253
imp 6974 204
imp 6972 6975
imp 6970 6976
all 6977
= 1538 1278
imp 6979 89
all 6980
imp 6981 89
+ 1180 233
= 6983 319
imp 6984 6919
imp 6982 6985
all 6986
all 6987
spec 6938 112 6949
spec 6988 17 6989
spec 6978 5 6990
spec 6966 1 6991
mp 525 6992 1351
mp 527 6993 1351
mp 530 6994 1351
mp 204 6957 6995
subst 2668 5 1 6996 2676
subst 2521 1 5 6997 2523
refl 6455
law 6999
subst 6873 5 1 6998 7000
= 1 6890
refl 529
law 7003
subst 7002 529 520 1351 7004
subst 6870 529 6455 7001 7005
subst 6869 520 6455 7006 1351
mp 6856 6867 7007
mp 5675 1351 7008
intro 7009
gen 7010
mp 6855 1351 7011
intro 7012
dne 7013
mp 37 1351 7014
intro 7015
gen 7016
mp 548 1351 7017
intro 7018
dne 7019
intro 7020
mp 561 1351 1351
intro 7022
intro 7023
mp 563 1351 7024
intro 7025
dne 7026
mp 561 7021 7027
intro 7028
mp 563 1351 6532
intro 7030
dne 7031
mp 556 7029 7032
intro 7033
mp 564 7034 1351
intro 7035
mp 549 1351 1351
intro 7037
intro 7038
mp 551 1351 7039
intro 7040
dne 7041
mp 549 7036 7042
intro 7043
mp 543 1351 1351
intro 7045
intro 7046
mp 551 1351 7047
intro 7048
dne 7049
mp 543 7044 7050
intro 7051
mp 552 7052 1351
intro 7053
intro 7054
gen 7055
gen 7056
gen 7057
gen 7058
mp 570 6853 7059
intro 7060
s 6868
+ 7062 1
= 7063 6868
imp 7064 89
all 7065
imp 7066 89
spec 181 526 1351
+ 6890 1
= 7069 6868
imp 7070 89
all 7071
imp 7072 89
= 7063 6890
imp 7074 89
all 7075
imp 7076 89
+ 6107 520
s 7078
+ 7079 1
* 343 17
+ 7081 127
= 7080 7082
imp 7083 89
all 7084
imp 7085 89
+ 7082 1
= 7087 5
imp 7088 89
all 7089
imp 7090 89
= 7080 5
imp 7092 89
all 7093
imp 7094 89
imp 7091 7095
imp 7086 7096
* 413 127
+ 7098 233
s 7099
+ 7100 1
= 7101 17
imp 7102 89
all 7103
imp 7104 89
= 7101 5
imp 7106 89
all 7107
imp 7108 89
imp 108 7109
imp 7105 7110
all 7111
s 526
spec 125 7113 1351
spec 7112 529 7114
spec 7097 526 7115
+ 5790 521
+ 7117 1
= 7118 6890
imp 7119 89
all 7120
imp 7121 89
= 7063 7117
imp 7123 89
all 7124
imp 7125 89
+ 6107 343
= 7080 7127
imp 7128 89
all 7129
imp 7130 89
+ 7127 1
= 7132 5
imp 7133 89
all 7134
imp 7135 89
imp 7136 7095
imp 7131 7137
spec 7112 6491 7114
spec 7138 529 7139
+ 5790 279
+ 7141 1
= 7142 7117
imp 7143 89
all 7144
imp 7145 89
= 7063 7141
imp 7147 89
all 7148
imp 7149 89
+ 6107 521
= 7080 7151
imp 7152 89
all 7153
imp 7154 89
+ 7151 1
= 7156 5
imp 7157 89
all 7158
imp 7159 89
imp 7160 7095
imp 7155 7161
+ 280 277
spec 7112 7163 7114
spec 7162 6491 7164
= 7113 7163
= 7062 1
imp 7167 7095
spec 110 7113 1351
spec 7168 7163 7169
= 1 7141
addS 280 112
law 7172
refl 7163
law 7174
subst 7171 7163 7113 7173 7175
mp 7166 7170 7176
mp 7150 7165 7177
+ 5790 1
= 7179 5790
imp 7180 89
all 7181
imp 7182 89
+ 6107 1
= 7184 6107
imp 7185 89
all 7186
imp 7187 89
+ 6107 5
= 7156 7189
imp 7190 89
all 7191
imp 7192 89
imp 1423 7193
imp 7188 7194
+ 7098 1
= 7196 7098
imp 7197 89
all 7198
imp 7199 89
+ 7098 17
+ 7201 1
+ 7098 5
= 7202 7203
imp 7204 89
all 7205
imp 7206 89
imp 108 7207
imp 7200 7208
all 7209
+ 4856 1
= 7211 112
imp 7212 89
all 7213
imp 7214 89
+ 4856 17
+ 7216 1
= 7217 135
imp 7218 89
all 7219
imp 7220 89
imp 108 7221
imp 7215 7222
all 7223
all 7224
spec 144 280 1351
spec 7225 280 7226
spec 7210 277 7227
spec 7195 279 7228
spec 92 280 1351
mp 7183 7229 7230
mp 525 7231 1351
mp 7146 7178 7232
mp 7126 7140 7233
+ 740 1
= 7235 6890
imp 7236 89
all 7237
imp 7238 89
= 7118 740
imp 7240 89
all 7241
imp 7242 89
= 7132 7081
imp 7244 89
all 7245
imp 7246 89
+ 7081 1
= 7248 5
imp 7249 89
all 7250
imp 7251 89
imp 7252 7136
imp 7247 7253
+ 7098 413
+ 7255 1
= 7256 17
imp 7257 89
all 7258
imp 7259 89
= 7256 5
imp 7261 89
all 7262
imp 7263 89
imp 108 7264
imp 7260 7265
all 7266
spec 125 6491 1351
spec 7267 528 7268
spec 7254 529 7269
* 521 168
+ 7271 1
= 7272 740
imp 7273 89
all 7274
imp 7275 89
= 7118 7271
imp 7277 89
all 7278
imp 7279 89
* 343 277
= 7132 7281
imp 7282 89
all 7283
imp 7284 89
+ 7281 1
= 7286 5
imp 7287 89
all 7288
imp 7289 89
imp 7290 7136
imp 7285 7291
spec 7267 6487 7268
spec 7292 528 7293
= 6491 6487
= 7117 1
imp 7296 7136
spec 110 6491 1351
spec 7297 6487 7298
= 1 7271
mulS 279 5
law 7301
refl 6487
law 7303
subst 7300 6487 6491 7302 7304
mp 7295 7299 7305
mp 7280 7294 7306
= 7286 344
imp 7308 89
all 7309
imp 7310 89
imp 374 7311
imp 6106 7312
= 1538 413
imp 7314 89
all 7315
imp 7316 89
* 413 17
+ 7318 1
= 7319 1180
imp 7320 89
all 7321
imp 7322 89
imp 108 7323
imp 7317 7324
all 7325
= 4755 112
imp 7327 89
all 7328
imp 7329 89
* 1278 17
+ 7331 1
= 7332 148
imp 7333 89
all 7334
imp 7335 89
imp 108 7336
imp 7330 7337
all 7338
all 7339
spec 157 279 1351
spec 7340 279 7341
spec 7326 6 7342
spec 7313 1 7343
mp 6102 7344 6140
mp 186 7345 1351
mp 7276 7307 7346
mp 7243 7270 7347
= 529 529
spec 7237 17 1351
mp 7349 7350 7004
intro 7351
mp 7239 7348 7352
mp 7122 7234 7353
mp 7077 7116 7354
= 529 526
= 6890 1
imp 7357 7091
spec 110 529 1351
spec 7358 526 7359
= 1 6868
refl 526
law 7362
subst 7361 526 520 1351 7363
subst 7357 520 526 7364 1351
mp 7356 7360 7365
mp 7073 7355 7366
mp 7067 7068 7367
intro 7368
imp 204 89
spec 518 1 1351
spec 517 5 7371
mp 7370 7372 1351
mp 186 7369 7373
intro 7374
dne 7375
intro 7376
intro 7377
intro 7378
gen 7379
gen 7380
gen 7381
gen 7382
gen 7383
gen 7384
mp 539 7061 7385
intro 7386
imp 2521 89
spec 210 1 1351
spec 209 5 7389
imp 121 89
imp 7391 6877
spec 206 5 1351
spec 7392 1 7393
mp 200 7394 1351
mp 204 7390 7395
imp 4673 121
spec 110 5 1351
spec 7397 1 7398
subst 2521 1 5 1351 2523
mp 104 7399 7400
mp 108 1351 7401
intro 7402
mp 7388 7396 7403
intro 7404
gen 7405
gen 7406
mp 519 7387 7407
intro 7408
+ 148 1
= 7410 17
imp 7411 89
all 7412
imp 7413 89
= 113 148
imp 7415 89
all 7416
imp 7417 89
= 128 146
imp 7419 89
all 7420
imp 7421 89
= 147 5
imp 7423 89
all 7424
imp 7425 89
= 128 5
imp 7427 89
all 7428
imp 7429 89
imp 7426 7430
imp 7422 7431
= 2252 17
imp 7433 89
all 7434
imp 7435 89
= 2252 5
imp 7437 89
all 7438
imp 7439 89
imp 108 7440
imp 7436 7441
all 7442
spec 125 17 1351
spec 7443 70 7444
spec 7432 5 7445
= 128 2747
imp 7447 89
all 7448
imp 7449 89
imp 497 7450
spec 503 17 1351
spec 7451 1 7452
imp 2494 497
imp 97 7454
spec 210 0 1351
spec 7455 1 7456
mp 97 7457 6552
refl 0
law 7459
subst 191 0 1 1351 7460
mp 191 1351 7461
intro 7462
mp 2494 7458 7463
mp 497 7453 7464
mp 7418 7446 7465
= 148 1
imp 7467 7426
spec 110 70 1351
spec 7468 5 7469
mp 505 7470 1351
mp 7414 7466 7471
intro 7472
= 5 0
* 17 0
mul0 17
law 7476
= 148 2243
refl 70
law 7479
subst 7478 1 0 1351 7480
subst 7467 7475 0 7477 7481
= 1 148
subst 7483 70 5 1351 7480
subst 4673 70 0 7482 7484
mp 7474 1351 7485
intro 7486
mp 192 7473 7487
mp 117 1351 7488
intro 7489
gen 7490
mp 507 1351 7491
intro 7492
dne 7493
intro 7494
intro 7495
gen 7496
gen 7497
mp 512 7409 7498
intro 7499
* 17 51
+ 7501 1
= 7502 69
imp 7503 89
all 7504
imp 7505 89
= 25 7501
imp 7507 89
all 7508
imp 7509 89
* 112 51
= 113 7511
imp 7512 89
all 7513
imp 7514 89
+ 7511 1
= 7516 5
imp 7517 89
all 7518
imp 7519 89
imp 7520 121
imp 7515 7521
imp 108 7430
imp 5275 7523
all 7524
* 5 51
spec 125 5 1351
spec 7525 7526 7527
spec 7522 59 7528
= 5 7526
spec 7397 7526 7398
= 1 7501
refl 7526
law 7533
subst 7532 7526 5 3442 7534
mp 7530 7531 7535
mp 7510 7529 7536
= 25 17
imp 7538 89
all 7539
imp 7540 89
= 113 112
imp 7542 89
all 7543
imp 7544 89
= 7516 148
imp 7546 89
all 7547
imp 7548 89
imp 497 7549
imp 7545 7550
= 128 127
imp 7552 89
all 7553
imp 7554 89
= 147 2747
imp 7556 89
all 7557
imp 7558 89
imp 108 7559
imp 7555 7560
all 7561
= 2252 112
imp 7563 89
all 7564
imp 7565 89
* 520 17
+ 7567 1
= 7568 148
imp 7569 89
all 7570
imp 7571 89
imp 108 7572
imp 7566 7573
all 7574
all 7575
spec 157 5 1351
spec 7576 5 7577
spec 7562 51 7578
spec 7551 1 7579
spec 92 5 1351
mp 7541 7580 7581
mp 497 7582 1351
mp 7506 7537 7583
intro 7584
gen 7585
gen 7586
mp 504 7500 7587
intro 7588
imp 1533 469
imp 7590 89
imp 7591 89
imp 1506 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 374 7603
imp 1470 7604
all 7605
all 7606
imp 1269 7607
spec 489 5 1351
spec 7608 1 7609
intro 7610
gen 7611
gen 7612
mp 493 7589 7613
intro 7614
spec 310 1 1351
intro 7616
gen 7617
mp 313 7615 7618
intro 7619
= 278 17
imp 7621 89
all 7622
imp 7623 89
imp 108 374
imp 7624 7625
spec 1688 1 1689
spec 7626 5 7627
spec 4676 1 4677
mp 108 7629 1351
mp 187 7630 1351
mp 186 7628 7631
mp 204 7632 1351
mp 2207 2208 7633
intro 7634
dne 7635
intro 7636
intro 7637
gen 7638
gen 7639
mp 215 7620 7640
intro 7641
spec 198 1 1351
mp 192 7643 1351
= 383 112
imp 7645 89
all 7646
imp 7647 89
spec 7646 1 1351
+ 279 5
= 7650 1
= 1 133
refl 135
law 7653
subst 7652 135 17 1351 7654
subst 5679 17 135 7655 5687
= 7650 128
subst 2668 5 193 1351 2676
+ 51 3743
+ 112 193
+ 127 6
= 1 7661
= 7661 1
+ 127 5320
= 7664 1
+ 51 3796
= 7666 314
= 128 6857
spec 15 112 1351
spec 7668 1 7669
refl 3775
law 7671
subst 7667 113 3743 7670 7672
+ 127 314
+ 51 128
= 7674 7675
+ 520 8
+ 5 2252
= 7677 7678
all 7679
spec 34 112 1351
spec 7680 51 7681
spec 7676 1 7682
subst 7665 3775 7659 7673 7683
= 7661 128
refl 7660
law 7686
subst 7685 193 314 5384 7687
subst 7663 3774 7659 7684 7688
subst 7662 7660 7659 7689 7687
+ 3716 1
+ 3772 5
= 7692 1
+ 3772 1
= 7694 7675
+ 5320 1
+ 51 8
= 7696 7697
all 7698
spec 23 51 1351
spec 7699 112 7700
spec 7695 1 7701
subst 7693 3775 7659 7673 7702
= 7650 13
= 279 1
spec 7668 51 7669
= 1 3784
= 3784 1
+ 127 0
s 7709
= 7710 193
add0 112
law 7712
refl 3751
law 7714
subst 7711 3475 112 7713 7715
addS 112 0
law 7717
subst 7708 3751 277 7716 7718
refl 3747
law 7720
subst 7707 3747 277 7719 7721
subst 7705 3747 3716 7706 7722
refl 278
law 7724
subst 7704 277 3716 7723 7725
subst 7651 7691 7659 7703 7726
subst 7651 7659 7660 7690 7727
subst 7657 193 5 7658 7728
subst 7651 135 17 7656 7729
mp 7621 7649 7730
intro 7731
mp 7648 1351 7732
intro 7733
gen 7734
mp 196 7644 7735
intro 7736
dne 7737
mp 7624 1351 7738
intro 7739
= 112 113
subst 7741 0 1 2524 3481
subst 6571 25 5 1351 7742
mp 37 1351 7743
intro 7744
dne 7745
mp 7624 1351 7746
intro 7747
mp 192 7740 7748
intro 7749
dne 7750
mp 7624 1351 7751
intro 7752
gen 7753
mp 107 1351 7754
intro 7755
dne 7756
intro 7757
intro 7758
gen 7759
gen 7760
mp 211 7642 7761
intro 7762
imp 186 89
= 8 168
imp 7765 89
all 7766
imp 7767 89
imp 7764 7768
all 7769
imp 206 7770
all 7771
imp 97 89
= 8 0
imp 7774 89
all 7775
imp 7776 89
imp 7773 7777
all 7778
ind 206
mp 97 1351 6552
intro 7781
dne 7782
intro 7783
gen 7784
mp 7779 7780 7785
= 25 277
imp 7787 89
all 7788
imp 7789 89
= 8 279
imp 7791 89
all 7792
imp 7793 89
spec 175 1 1351
spec 174 17 7795
imp 7430 89
= 8 127
imp 7798 89
all 7799
imp 7800 89
imp 7797 7801
spec 7802 1 1351
= 383 6
imp 7804 89
all 7805
imp 7806 89
imp 7430 7807
spec 175 17 1351
spec 7808 1 7809
mp 121 7810 1351
subst 1241 193 5 7658 7811
mp 7624 1351 7812
intro 7813
mp 7391 7803 7814
mp 6877 7796 7815
subst 7794 193 5 7658 7816
mp 7790 1351 7817
intro 7818
gen 7819
mp 196 7644 7820
intro 7821
dne 7822
mp 7768 1351 7823
intro 7824
= 8 277
imp 7826 89
all 7827
imp 7828 89
spec 97 6 1351
subst 7829 0 1 2524 7830
mp 7768 1351 7831
intro 7832
mp 192 7825 7833
intro 7834
dne 7835
intro 7836
gen 7837
intro 7838
gen 7839
mp 7772 7786 7840
mp 207 7763 7841
intro 7842
= 193 0
imp 7844 89
= 6 193
imp 7846 89
all 7847
imp 7848 89
imp 7845 7849
imp 198 7850
all 7851
= 0 0
imp 7853 89
= 0 193
imp 7855 89
all 7856
imp 7857 89
imp 7854 7858
ind 198
mp 7853 1351 7460
intro 7861
dne 7862
intro 7863
mp 7859 7860 7864
= 193 193
spec 7847 1 1351
refl 193
law 7868
mp 7866 7867 7869
intro 7870
intro 7871
intro 7872
gen 7873
mp 7852 7865 7874
mp 199 7843 7875
intro 7876
mp 186 7628 1351
spec 110 1 1351
spec 109 5 7879
subst 2668 5 1 1351 2676
mp 2521 7880 7881
mp 204 7878 7882
mp 2207 2208 7883
intro 7884
intro 7885
gen 7886
gen 7887
mp 190 7877 7888
intro 7889
nz 1
law 7891
+ 5 193
= 7893 5327
+ 1 6
= 7895 2166
= 6 0
imp 7896 7897
+ 1 168
= 7899 13
= 168 5
imp 7900 7901
all 7902
spec 46 193 1351
spec 7903 0 7904
spec 7898 5 7905
+ 17 6
= 7907 1
+ 168 5
= 7909 1
= 1 3474
refl 5327
law 7912
subst 7911 5327 5 5331 7913
subst 7910 5 5327 7914 1351
+ 51 13
= 1 7909
+ 3714 5
= 7918 1
+ 51 18
= 7920 314
spec 5323 1 5324
refl 7697
law 7923
subst 7921 8 13 7922 7924
+ 3714 1
+ 51 25
= 7926 7927
spec 7699 5 7700
spec 7928 1 7929
subst 7919 7697 7916 7925 7930
= 7909 13
refl 7
law 7933
subst 7932 6 5320 5341 7934
subst 7910 7696 7916 7931 7935
subst 7917 7 7916 7936 7934
+ 5 314
+ 17 5320
= 7939 1
+ 17 314
= 7941 7927
+ 112 8
+ 5 113
= 7943 7944
all 7945
spec 34 5 1351
spec 7946 51 7947
spec 7942 1 7948
subst 7940 7697 7916 7925 7949
= 7907 25
refl 7893
law 7952
subst 7951 193 314 5384 7953
subst 7908 7938 7916 7950 7954
subst 7908 7916 7 7937 7955
subst 7908 7 5327 7915 7956
mp 7894 7906 7957
mp 7844 7892 7958
mp 89 1351 7959
intro 7960
gen 7961
mp 179 1351 7962
intro 7963
dne 7964
intro 7965
gen 7966
mp 182 7890 7967
intro 7968
spec 5353 1 1351
+ 277 5
= 7971 193
= 1 135
refl 25
law 7974
subst 7973 25 5 1351 7975
subst 2668 5 25 7976 2676
= 7971 1
+ 51 42
s 25
s 135
= 1 7981
= 7981 1
+ 42 51
+ 5 112
+ 7985 51
= 7986 1
+ 1 3714
= 7938 7697
spec 34 1 1351
spec 33 51 7990
spec 7989 17 7991
+ 1 3742
+ 5 3747
= 7994 8
refl 7993
law 7996
subst 7995 3742 3714 3746 7997
+ 7985 1
= 7999 7944
spec 23 1 1351
spec 22 17 8001
spec 8000 51 8002
subst 7987 7993 7988 7998 8003
subst 7987 7988 7979 7992 8004
s 42
= 1 7986
+ 42 0
s 8008
+ 7985 0
s 8010
= 8011 193
add0 42
law 8013
refl 8009
law 8015
subst 8012 8008 42 8014 8016
addS 42 0
law 8018
subst 7987 8009 8006 8017 8019
refl 7984
law 8021
subst 8007 7984 8006 8020 8022
= 7981 193
spec 3744 1 3745
refl 7980
law 8026
subst 8024 25 42 8025 8027
subst 7983 8006 7984 8023 8028
subst 7983 7984 7979 8005 8029
subst 7982 7980 7979 8030 8027
+ 3716 5
= 8032 1
+ 51 135
= 8034 314
refl 7927
law 8036
subst 8035 25 42 8025 8037
= 7691 3775
spec 7699 17 7700
spec 8039 1 8040
subst 8033 7927 7979 8038 8041
= 7971 13
refl 169
law 8044
subst 8043 168 3714 3762 8045
subst 7978 7926 7979 8042 8046
subst 7978 7979 7980 8031 8047
subst 7972 25 5 7977 8048
mp 170 7970 8049
intro 8050
mp 5355 1351 8051
intro 8052
gen 8053
mp 107 1351 8054
intro 8055
dne 8056
intro 8057
gen 8058
gen 8059
mp 176 7969 8060
intro 8061
spec 130 1 1351
+ 113 5
= 8064 18
= 3797 113
= 3796 112
imp 8066 8067
+ 520 17
+ 8069 1
= 8070 8
= 8069 5
imp 8071 8072
all 8073
spec 40 113 1351
spec 8074 17 8075
spec 8068 5 8076
+ 3796 17
= 8078 1
+ 1 7985
+ 133 5
= 1 8081
= 8081 1
+ 3709 5
= 8084 1
+ 5 3743
spec 7946 1 7947
spec 32 112 8087
+ 17 3796
= 8089 25
refl 7944
law 8091
subst 8090 113 3743 7670 8092
+ 3709 1
+ 17 128
= 8094 8095
= 159 7943
all 8097
spec 23 5 1351
spec 8098 112 8099
spec 8096 1 8100
subst 8085 7944 8086 8093 8101
subst 8085 8086 8080 8088 8102
= 8081 13
spec 7668 5 7669
refl 159
law 8106
subst 8104 135 7985 8105 8107
subst 8083 7999 8080 8103 8108
subst 8082 159 8080 8109 8107
+ 3743 5
+ 5 127
+ 8112 17
= 8113 1
+ 1 135
+ 5 133
= 8116 8
refl 8115
law 8118
subst 8117 135 7985 8105 8119
+ 8112 1
= 8121 3778
spec 22 112 8001
spec 8122 5 8123
subst 8114 8115 8080 8120 8124
= 8078 42
refl 8064
law 8127
subst 8126 113 3743 7670 8128
subst 8079 8111 8080 8125 8129
subst 8079 8080 159 8110 8130
subst 8079 159 18 1351 8131
mp 8065 8077 8132
mp 114 8063 8133
intro 8134
mp 132 1351 8135
intro 8136
gen 8137
mp 162 1351 8138
intro 8139
dne 8140
intro 8141
gen 8142
gen 8143
gen 8144
mp 167 8062 8145
intro 8146
+ 986 1
= 8148 146
imp 8149 89
all 8150
imp 8151 89
+ 3560 1
= 8153 986
imp 8154 89
all 8155
imp 8156 89
+ 2104 2802
+ 986 8158
= 8159 146
spec 8155 8158 1351
+ 4173 64
+ 3560 8162
= 8163 767
+ 233 17
= 1 8165
refl 3002
law 8167
subst 8166 3002 127 1351 8168
subst 6832 127 3002 8169 6834
* 8165 5
+ 4173 8171
+ 3560 8172
* 8165 1
= 8173 8174
= 1 3796
refl 113
law 8177
subst 8176 113 17 1351 8178
subst 5679 17 113 8179 5687
= 8173 1
+ 2104 916
+ 2654 8182
+ 64 8183
* 3002 113
* 8165 3796
= 1 8186
= 8186 1
+ 5 520
* 8189 3743
+ 17 233
* 8191 8112
= 8192 1
+ 64 2104
+ 2654 916
+ 8194 8195
* 5 17
+ 8197 4173
+ 324 4047
+ 8198 8199
= 8200 1
+ 2104 8195
+ 64 8202
+ 4173 8199
+ 8197 8204
+ 8197 1
= 8205 8206
+ 324 1
+ 4173 8208
+ 4173 1
+ 324 8210
= 8209 8211
+ 916 8
+ 916 1
+ 5 8214
= 8213 8215
all 8216
spec 34 2104 1351
spec 8217 2654 8218
spec 8212 916 8219
refl 8203
law 8221
subst 8207 8202 8183 8220 8222
+ 8198 1
+ 8197 8210
= 8224 8225
* 17 112
+ 8227 5
+ 8228 1
+ 8227 8
= 8229 8230
all 8231
spec 23 64 1351
spec 8232 2104 8233
spec 8226 8195 8234
subst 8201 8203 8184 8223 8235
* 5 3743
* 520 3743
+ 8237 8238
* 17 8112
* 233 8112
+ 8240 8241
= 8242 1
+ 8194 8238
+ 8198 8241
= 8245 8224
= 8241 1
+ 2807 986
* 233 5
+ 8249 3560
= 8250 1
+ 2654 986
+ 324 3560
= 8253 8208
* 233 1
= 8255 3515
spec 66 520 1351
spec 8256 112 8257
refl 8252
law 8259
subst 8254 986 916 8258 8260
+ 1 3560
= 8250 8262
spec 8256 1 8257
refl 8248
law 8265
subst 8263 2807 2654 8264 8266
subst 8251 8252 8195 8261 8267
* 233 8
+ 8249 8255
= 8269 8270
* 253 8
* 253 5
* 253 1
+ 8273 8274
= 8272 8275
all 8276
spec 74 520 1351
spec 8277 1 8278
spec 8271 112 8279
subst 8247 8248 8195 8268 8280
refl 8244
law 8282
subst 8246 8238 8195 8281 8283
+ 1 8241
= 8242 8285
= 8240 1
+ 59 2104
+ 69 4173
+ 1 4173
= 8289 8290
* 1 17
= 70 8292
spec 66 5 1351
spec 8293 1 8294
refl 8288
law 8296
subst 8291 59 64 8295 8297
* 112 8
+ 148 2243
= 8299 8300
all 8301
spec 74 5 1351
spec 8302 1 8303
spec 72 112 8304
subst 8287 8288 8194 8298 8305
refl 8239
law 8307
subst 8286 8237 8194 8306 8308
subst 8243 8244 8196 8284 8309
* 8191 1
+ 70 8255
= 8311 8312
* 135 1
+ 2243 59
= 8314 8315
all 8316
spec 80 5 1351
spec 8317 520 8318
spec 8313 3743 8319
subst 8193 8239 8196 8310 8320
subst 8193 8196 8184 8236 8321
* 8189 113
* 8191 3796
= 8324 8311
refl 8323
law 8326
subst 8325 113 3743 7670 8327
* 1 3796
= 8186 8329
+ 1 233
= 2319 8331
spec 15 520 1351
spec 8332 5 8333
refl 8185
law 8335
subst 8330 3002 8189 8334 8336
subst 8188 8323 8190 8328 8337
subst 8188 8190 8184 8322 8338
subst 8187 8185 8184 8339 8336
+ 2654 2104
+ 64 8341
+ 916 8342
+ 324 4173
+ 8197 8344
+ 4047 8345
= 8346 1
+ 916 8341
+ 64 8348
+ 4047 8344
+ 8197 8350
= 8351 8206
= 8350 1
+ 916 2104
+ 2654 8354
+ 4047 4173
+ 324 8356
= 8357 8208
+ 4047 1
+ 1 4047
= 8359 8360
spec 15 916 1351
spec 8361 2104 8362
refl 8355
law 8364
subst 8358 8354 8182 8363 8365
+ 4047 8208
+ 324 8359
= 8367 8368
+ 4081 8
+ 4081 1
+ 5 8371
= 8370 8372
all 8373
spec 34 916 1351
spec 8374 2654 8375
spec 8369 2104 8376
subst 8353 8355 8183 8366 8377
refl 8349
law 8379
subst 8352 8348 8183 8378 8380
+ 4047 8206
+ 8197 8359
= 8382 8383
spec 8374 64 8375
spec 8384 8341 8385
subst 8347 8349 8184 8381 8386
* 3002 1
+ 2104 8388
+ 916 8389
+ 4047 8172
= 8391 8359
= 8172 1
+ 64 2654
+ 2104 8394
+ 8197 324
+ 4173 8396
= 8397 1
+ 2104 2654
+ 64 8399
+ 4173 324
+ 8197 8401
= 8402 8206
= 8210 8290
spec 15 2104 1351
spec 8404 2654 8405
refl 8400
law 8407
subst 8403 8399 8341 8406 8408
+ 4173 8206
= 8410 8225
spec 8217 64 8218
spec 8411 2654 8412
subst 8398 8400 8342 8409 8413
= 8172 8210
= 8171 1
* 8189 1
* 8191 5
= 8418 1
+ 59 2807
+ 69 8249
= 8421 1
+ 64 2807
+ 8197 8249
= 8424 8206
refl 8423
law 8426
subst 8425 2807 2654 8264 8427
+ 1 8249
= 8421 8429
refl 8420
law 8431
subst 8430 59 64 8295 8432
subst 8422 8423 8394 8428 8433
spec 8313 1 8319
subst 8419 8420 8394 8434 8435
= 8171 64
refl 8388
law 8438
subst 8437 3002 8189 8334 8439
subst 8416 8417 8394 8436 8440
refl 8389
law 8442
subst 8415 8388 8394 8441 8443
subst 8393 8395 8342 8414 8444
refl 8390
law 8446
subst 8392 8389 8342 8445 8447
+ 1 8172
= 8173 8449
+ 986 8389
refl 8451
law 8452
subst 8450 986 916 8258 8453
subst 8181 8390 8343 8448 8454
subst 8181 8343 8184 8387 8455
subst 8181 8184 8185 8340 8456
subst 8175 113 17 8180 8457
subst 8164 3002 127 8170 8458
mp 8160 8161 8459
intro 8460
mp 8157 1351 8461
intro 8462
gen 8463
mp 116 1351 8464
intro 8465
dne 8466
mp 8152 1351 8467
intro 8468
gen 8469
mp 131 1351 8470
intro 8471
dne 8472
intro 8473
intro 8474
gen 8475
gen 8476
gen 8477
gen 8478
mp 158 8147 8479
intro 8480
+ 3706 1
= 8482 133
imp 8483 89
all 8484
imp 8485 89
+ 989 1
= 8487 3706
imp 8488 89
all 8489
imp 8490 89
+ 3706 8
= 8492 133
spec 8489 8 1351
+ 989 18
= 8495 3743
+ 8165 1
= 8495 8497
= 8495 1
+ 5 3769
+ 1 8500
+ 3002 113
+ 8165 3796
= 1 8503
= 8503 1
+ 8189 3743
+ 8191 8112
= 8507 1
+ 1 3769
+ 5 8509
spec 32 3769 8087
+ 520 3743
+ 5 8512
+ 233 8112
+ 17 8514
= 8515 25
= 8514 1
+ 1 3706
+ 5 989
= 8519 8
spec 8332 112 8333
refl 8518
law 8522
subst 8520 3706 3769 8521 8523
+ 253 8
+ 5 2374
= 8525 8526
all 8527
spec 34 520 1351
spec 8528 1 8529
spec 3734 112 8530
subst 8517 8518 8509 8524 8531
refl 8513
law 8533
subst 8516 8512 8509 8532 8534
+ 8191 1
+ 17 2319
= 8536 8537
spec 8098 520 8099
spec 8538 3743 8539
subst 8508 8513 8510 8535 8540
subst 8508 8510 8501 8511 8541
+ 8189 113
+ 8191 3796
= 8544 8536
refl 8543
law 8546
subst 8545 113 3743 7670 8547
+ 1 3796
= 8503 8549
refl 8502
law 8551
subst 8550 3002 8189 8334 8552
subst 8505 8543 8506 8548 8553
subst 8505 8506 8501 8542 8554
subst 8504 8502 8501 8555 8552
+ 3769 13
+ 127 233
+ 5 17
+ 8558 8559
= 8560 1
+ 1 8189
+ 112 8562
+ 5 8191
+ 127 8564
= 8565 1
+ 112 8189
+ 1 8567
+ 127 8191
+ 5 8569
= 8570 8
+ 127 25
= 8572 8095
spec 7680 5 7681
spec 8573 520 8574
refl 8568
law 8576
subst 8571 8567 8500 8575 8577
spec 7680 1 7681
spec 3779 8189 8579
subst 8566 8568 8501 8578 8580
+ 520 13
+ 112 8582
+ 233 8559
+ 127 8584
= 8585 128
= 8584 1
+ 1 3002
+ 5 8165
= 8589 8
refl 8588
law 8591
subst 8590 3002 8189 8334 8592
spec 3734 5 8530
subst 8587 8588 8562 8593 8594
refl 8583
law 8596
subst 8586 8582 8562 8595 8597
+ 8558 1
+ 127 2319
= 8599 8600
+ 3002 1
= 8602 7677
all 8603
spec 23 112 1351
spec 8604 520 8605
spec 8601 13 8606
subst 8561 8583 8563 8598 8607
subst 8561 8563 8501 8581 8608
+ 3769 8
+ 8558 18
= 8611 8599
refl 8610
law 8613
subst 8612 8 13 7922 8614
+ 1 18
= 8495 8616
refl 8492
law 8618
subst 8617 3706 3769 8521 8619
subst 8499 8610 8557 8615 8620
subst 8499 8557 8501 8609 8621
subst 8499 8501 8502 8556 8622
subst 8498 113 17 8180 8623
subst 8496 3002 127 8170 8624
mp 8493 8494 8625
intro 8626
mp 8491 1351 8627
intro 8628
gen 8629
mp 116 1351 8630
intro 8631
dne 8632
mp 8486 1351 8633
intro 8634
gen 8635
mp 131 1351 8636
intro 8637
dne 8638
intro 8639
intro 8640
gen 8641
gen 8642
gen 8643
gen 8644
mp 145 8481 8645
intro 8646
= 3777 17
spec 7564 8 1351
+ 520 18
= 8650 1
= 8650 13
= 1 127
= 1 8069
refl 3796
law 8655
subst 8654 3796 112 1351 8656
refl 112
law 8658
subst 8653 112 3796 8657 8659
+ 1 8112
+ 8069 5
= 1 8662
= 8662 1
+ 17 520
+ 8665 5
= 8666 1
+ 5 6857
spec 32 127 8087
+ 17 3002
= 8670 25
spec 3723 1 3724
refl 3778
law 8673
subst 8671 128 6857 8672 8674
+ 8665 1
+ 17 2252
= 8676 8677
spec 8098 127 8099
spec 8678 1 8679
subst 8667 3778 8668 8675 8680
subst 8667 8668 8661 8669 8681
= 8662 13
spec 3723 5 3724
refl 3797
law 8685
subst 8683 3796 8112 8684 8686
subst 8664 8121 8661 8682 8687
subst 8663 3797 8661 8688 8686
+ 127 13
+ 520 8559
= 8691 1
+ 5 8069
= 8693 8
refl 8549
law 8695
subst 8694 3796 8112 8684 8696
spec 3735 1 3736
spec 7679 5 8698
subst 8692 8549 8661 8697 8699
= 8650 2252
refl 3777
law 8702
subst 8701 8 13 7922 8703
subst 8651 8690 8661 8700 8704
subst 8651 8661 3797 8689 8705
subst 8652 3796 112 8660 8706
subst 8651 113 17 8180 8707
mp 8648 8649 8708
intro 8709
mp 7566 1351 8710
intro 8711
gen 8712
mp 116 1351 8713
intro 8714
dne 8715
mp 5275 1351 8716
intro 8717
gen 8718
mp 116 1351 8719
intro 8720
dne 8721
intro 8722
intro 8723
gen 8724
gen 8725
gen 8726
mp 126 8647 8727
intro 8728
= 5327 1
spec 106 0 1351
= 3474 1
subst 8732 5 1 1351 5331
mp 8730 8731 8733
intro 8734
intro 8735
gen 8736
gen 8737
mp 111 8729 8738
intro 8739
= 2184 193
spec 100 51 1351
= 1 6
subst 8743 193 314 5384 7869
subst 5372 314 193 8744 5368
mp 8741 8742 8745
intro 8746
gen 8747
mp 103 8740 8748
intro 8749
spec 95 1 1351
spec 3 1 1351
mp 3 8751 8752
intro 8753
gen 8754
mp 98 8750 8755
intro 8756
= 2166 1
spec 90 0 1351
mp 8758 8759 5376
intro 8760
gen 8761
mp 93 8757 8762
intro 8763
* 69 193
* 5 193
* 17 8766
= 8765 8767
imp 84 8768
all 8769
* 59 0
* 1 0
* 5 8772
= 8771 8773
ind 84
* 69 0
= 8776 1
* 5 0
= 7475 70
= 1 8778
mul0 1
law 8781
refl 8772
law 8783
subst 8780 8772 0 8782 8784
refl 8778
law 8786
subst 8779 0 8772 8785 8787
= 1 7475
mul0 5
law 8790
subst 8789 8778 0 8791 8787
subst 2493 8778 8773 8788 8792
mul0 59
law 8794
subst 8777 0 8773 8793 8795
mp 8774 8775 8796
* 112 17
* 8798 6
= 8799 1
+ 82 69
* 8798 5
+ 8802 8798
= 8803 1
+ 83 69
* 112 69
+ 8806 8798
= 8807 1
+ 59 5
* 17 8809
+ 69 17
* 112 8811
= 8812 2243
* 17 6
= 1 8814
mulS 5 1
law 8816
refl 8766
law 8818
subst 8815 8766 8809 8817 8819
refl 8810
law 8821
subst 8813 8809 8766 8820 8822
= 1 8812
+ 69 1
* 112 8825
+ 8806 2243
= 8826 8827
* 127 8
+ 2747 2802
= 8829 8830
all 8831
spec 74 17 1351
spec 8832 59 8833
spec 8828 5 8834
subst 8824 8810 8805 8835 8822
subst 8808 8810 8767 8823 8836
+ 1 8798
= 8803 8838
refl 8801
law 8840
subst 8839 82 83 1351 8841
subst 8804 8805 8767 8837 8842
mulS 69 1
law 8844
subst 8800 8801 8767 8843 8845
intro 8846
gen 8847
mp 8770 8797 8848
gen 8849
gen 8850
mp 87 8764 8851
intro 8852
+ 112 17
* 8854 5
= 8855 1
* 1 18
* 5 8854
= 8858 1
+ 8292 64
+ 2104 8197
= 8861 1
+ 70 64
+ 148 8197
= 8864 7410
spec 66 1 1351
spec 65 5 8866
refl 8863
law 8868
subst 8865 64 59 8867 8869
+ 1 8197
= 8861 8871
spec 65 17 8866
refl 8860
law 8874
subst 8872 8292 70 8873 8875
subst 8862 8863 77 8870 8876
* 5 113
+ 2104 59
= 8878 8879
spec 74 1 1351
spec 73 17 8881
spec 8880 5 8882
subst 8859 8860 77 8877 8883
* 8854 1
* 1 8854
= 8885 8886
spec 66 18 1351
spec 8887 1 8888
subst 8856 8857 77 8884 8889
gen 8890
gen 8891
gen 8892
mp 81 8853 8893
intro 8894
* 17 7893
* 17 193
+ 69 8897
= 8896 8898
imp 72 8899
all 8900
* 5 2166
+ 59 8778
= 8902 8903
ind 72
* 17 5327
= 8906 1
= 69 1
+ 59 0
+ 69 0
= 8910 8825
refl 8909
law 8912
subst 8911 0 8778 8792 8913
= 1 8910
add0 59
law 8916
subst 8915 8909 59 8917 8913
subst 8908 8909 8903 8914 8918
= 8906 70
refl 8902
law 8921
subst 8920 2166 1 5376 8922
subst 8907 59 8903 8919 8923
mp 8904 8905 8924
* 112 7907
= 8926 1
* 17 9
s 18
* 112 8929
= 8930 1
+ 68 17
* 112 18
+ 8933 112
= 8934 1
+ 71 17
+ 8798 148
+ 8937 112
= 8938 1
+ 70 17
+ 69 8940
+ 148 112
+ 8798 8942
+ 8798 1
= 8943 8944
* 112 6
= 1 8946
mulS 17 1
law 8948
refl 8897
law 8950
subst 8947 8897 8940 8949 8951
refl 8941
law 8953
subst 8945 8940 8897 8952 8954
+ 8937 1
+ 8798 7410
= 8956 8957
+ 3349 5
+ 8959 1
+ 3349 8
= 8960 8961
all 8962
spec 23 69 1351
spec 8963 70 8964
spec 8958 17 8965
subst 8939 8941 8898 8955 8966
= 8934 3743
refl 8932
law 8969
subst 8968 68 71 1351 8970
subst 8935 8936 8898 8967 8971
mulS 17 8
law 8973
subst 8931 8932 8898 8972 8974
= 8926 2243
addS 5 1
law 8977
refl 8896
law 8979
subst 8976 7893 9 8978 8980
subst 8927 8928 8898 8975 8981
intro 8982
gen 8983
mp 8901 8925 8984
gen 8985
gen 8986
mp 75 8895 8987
intro 8988
= 8766 6217
imp 65 8990
all 8991
= 8772 48
ind 65
= 8778 1
* 0 5
= 1 8996
spec 49 1 1351
refl 48
law 8999
subst 8997 48 0 8998 9000
subst 8995 0 48 9001 8782
mp 8993 8994 9002
= 8814 1
= 8811 1
+ 64 5
* 6 17
= 1 9007
spec 62 1 1351
spec 61 5 9009
refl 6217
law 9011
subst 9008 6217 9006 9010 9012
= 8811 42
refl 8809
law 9015
subst 9014 59 64 1351 9016
subst 9005 9006 6217 9013 9017
subst 9004 8809 6217 9018 8817
intro 9019
gen 9020
mp 8992 9003 9021
gen 9022
mp 67 8989 9023
intro 9024
* 6 193
+ 8766 193
= 9026 9027
imp 61 9028
all 9029
+ 8772 0
= 6362 9031
ind 61
= 6366 1
+ 8778 0
= 1 9035
add0 8772
law 9037
refl 9031
law 9039
subst 9036 9031 8772 9038 9040
subst 2493 8772 9031 9041 8785
subst 9034 0 9031 9042 6370
mp 9032 9033 9043
* 168 6
= 9045 1
* 168 5
+ 9047 168
= 9048 1
+ 60 6
+ 69 5
+ 9051 168
= 9052 1
+ 60 5
s 9054
+ 9051 17
s 9056
= 9057 1
+ 8809 1
s 9059
+ 8811 5
s 9061
= 9062 1
+ 8809 193
+ 8811 6
= 9065 7895
refl 9064
law 9067
subst 9066 8809 8766 8820 9068
= 1 9065
addS 8809 1
law 9071
subst 9070 9064 9060 9072 9068
subst 9063 9064 9027 9069 9073
= 9057 193
+ 9051 1
+ 8825 5
= 9076 9077
+ 8798 5
+ 9079 1
+ 8944 5
= 9080 9081
all 9082
spec 29 59 1351
spec 9083 1 9084
spec 9078 5 9085
refl 9055
law 9087
subst 9075 9054 9059 9086 9088
subst 9058 9060 9027 9074 9089
addS 60 5
law 9091
subst 9053 9055 9027 9090 9092
= 9048 7899
subst 9094 58 60 1351 6503
subst 9049 9050 9027 9093 9095
mulS 6 1
law 9097
subst 9046 6501 9027 9096 9098
intro 9099
gen 9100
mp 9030 9044 9101
gen 9102
mp 63 9025 9103
intro 9104
* 51 193
= 9106 193
imp 56 9107
all 9108
* 51 0
= 9110 0
ind 56
mul0 51
law 9113
mp 9111 9112 9114
* 51 6
= 9116 1
+ 55 51
+ 218 51
= 9119 1
+ 55 0
s 9121
+ 218 0
s 9123
= 9124 1
s 55
= 219 193
refl 9126
law 9128
subst 9127 55 1 1351 9129
= 9124 193
add0 55
law 9132
refl 9122
law 9134
subst 9131 9121 55 9133 9135
subst 9125 9126 193 9130 9136
addS 55 0
law 9138
subst 9120 9122 193 9137 9139
mulS 51 1
law 9141
subst 9117 9118 193 9140 9142
intro 9143
gen 9144
mp 9109 9115 9145
mp 57 9105 9146
intro 9147
= 7526 1
+ 8772 1
+ 8778 5
= 9151 1
= 9151 13
refl 9150
law 9154
subst 9153 8772 0 8782 9155
subst 9152 2 1 8752 9156
mulS 1 0
law 9158
subst 9149 9150 1 9157 9159
gen 9160
mp 54 9148 9161
intro 9162
* 0 193
= 9164 0
imp 49 9165
all 9166
* 0 0
= 9168 0
ind 49
mul0 0
law 9171
mp 9169 9170 9172
* 0 6
= 9174 1
+ 48 0
+ 8996 0
= 9177 1
add0 48
law 9179
subst 9178 48 0 1351 9180
mulS 0 1
law 9182
subst 9175 9176 0 9181 9183
intro 9184
gen 9185
mp 9167 9173 9186
mp 50 9163 9187
intro 9188
= 113 25
imp 9190 5675
= 128 8
= 127 5
imp 9192 9193
all 9194
spec 40 17 1351
spec 9195 5 9196
spec 9191 1 9197
= 135 1
= 7985 1
spec 14 5 5367
subst 9200 13 8 9201 1351
subst 9199 42 8 9202 8025
mp 36 9198 9203
intro 9204
gen 9205
gen 9206
gen 9207
mp 47 9189 9208
intro 9209
+ 17 193
= 9211 7893
imp 9212 37
imp 38 9213
all 9214
= 5327 2166
imp 9216 104
ind 38
subst 8732 2166 1 5376 1351
subst 4673 5327 1 9219 7914
intro 9220
mp 9217 9218 9221
= 7980 9
inj 25 8
law 9224
+ 112 6
= 9226 1
subst 9227 7893 9 8978 1351
= 1 9226
addS 17 1
law 9230
refl 9211
law 9232
subst 9229 9211 7980 9231 9233
subst 7983 9211 9 9228 9234
mp 9223 9225 9235
mp 36 1351 9236
intro 9237
intro 9238
gen 9239
mp 9215 9222 9240
gen 9241
gen 9242
mp 41 9210 9243
intro 9244
+ 112 18
= 9246 1
+ 8854 5
= 9248 1
+ 8559 1
+ 17 112
+ 9251 1
+ 17 113
= 9252 9253
spec 8098 17 8099
spec 9254 1 9255
= 9248 13
spec 3744 5 3745
refl 19
law 9259
subst 9257 18 8559 9258 9260
subst 9249 9250 31 9256 9261
= 1 9248
+ 8854 1
+ 112 25
= 9264 9265
spec 3799 5 3800
spec 9266 1 9267
subst 9263 19 20 9268 9260
subst 9247 19 31 9262 9269
gen 9270
gen 9271
gen 9272
mp 35 9245 9273
intro 9274
+ 17 13
+ 135 17
= 1 9277
spec 3799 1 3800
spec 8097 5 9279
refl 26
law 9281
subst 9278 26 9276 9280 9282
= 9246 113
refl 20
law 9285
subst 9284 8 13 7922 9286
subst 9247 9276 26 9283 9287
subst 9249 20 26 9288 9268
gen 9289
gen 9290
gen 9291
mp 30 9275 9292
intro 9293
+ 18 193
+ 17 7893
= 9295 9296
imp 21 9297
all 9298
+ 8 0
+ 5 2166
= 9300 9301
ind 21
+ 18 0
= 9304 1
= 18 25
= 1 5327
refl 2166
law 9308
subst 9307 2166 1 5376 9309
refl 8
law 9311
subst 9306 1 2166 9310 9312
add0 8
law 9314
subst 9305 8 9301 9313 9315
mp 9302 9303 9316
+ 8854 6
= 9318 1
s 19
s 9248
= 9321 1
s 20
s 9246
= 9324 1
+ 17 9
+ 112 8929
= 9327 113
= 1 7907
subst 9329 7893 9 8978 7953
refl 9326
law 9331
subst 9328 9 7893 9330 9332
= 1 9327
addS 17 8
law 9335
subst 9334 9326 9323 9336 9332
subst 9325 9326 9296 9333 9337
= 9321 193
refl 9320
law 9340
subst 9339 19 20 1351 9341
subst 9322 9323 9296 9338 9342
addS 18 1
law 9344
subst 9319 9320 9296 9343 9345
intro 9346
gen 9347
mp 9299 9317 9348
gen 9349
gen 9350
mp 24 9294 9351
intro 9352
+ 193 5
= 7893 9354
imp 14 9355
all 9356
= 2166 2
ind 14
+ 0 5
= 1 9360
refl 2
law 9362
subst 9361 2 1 8752 9363
subst 8730 1 2 9364 5376
mp 9358 9359 9365
= 8929 1
s 13
+ 6 17
= 1 9369
spec 11 1 1351
spec 10 5 9371
refl 9354
law 9373
subst 9370 9354 9368 9372 9374
= 8929 193
refl 9
law 9377
subst 9376 8 13 1351 9378
subst 9367 9368 9354 9375 9379
subst 7908 9 9354 9380 8978
intro 9381
gen 9382
mp 9357 9366 9383
gen 9384
mp 16 9353 9385
intro 9386
+ 6 193
s 7893
= 9388 9389
imp 10 9390
all 9391
+ 193 0
= 9393 5373
ind 10
+ 6 0
= 9396 1
subst 7846 1 2166 9310 7869
add0 193
law 9399
subst 9397 193 5373 9398 9400
mp 9394 9395 9401
+ 168 6
= 9403 1
s 7
s 7909
= 9406 1
s 9
s 8929
= 9409 193
refl 9408
law 9411
subst 9410 9 7893 9330 9412
= 9406 193
refl 9405
law 9415
subst 9414 7 9 1351 9416
subst 9407 9408 9389 9413 9417
addS 6 1
law 9419
subst 9404 9405 9389 9418 9420
intro 9421
gen 9422
mp 9392 9402 9423
gen 9424
mp 12 9387 9425
intro 9426
+ 0 193
= 9428 193
imp 3 9429
all 9430
+ 0 0
= 9432 0
ind 3
add0 0
law 9435
mp 9433 9434 9436
+ 0 6
= 9438 1
s 2
s 9360
= 9441 193
refl 9440
law 9443
subst 9442 2 1 1351 9444
addS 0 1
law 9446
subst 9439 9440 193 9445 9447
intro 9448
gen 9449
mp 9431 9437 9450
mp 4 9427 9451"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ n4))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n4)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n5 + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ n2))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ n2)))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ n4))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ n4)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n5 + n7) = n1)) ∧ (∃ n7 : Nat, (((Nat.succ n1) + n7) = n6))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ n2))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ n2)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n3 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4)))))))))))))) :=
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
