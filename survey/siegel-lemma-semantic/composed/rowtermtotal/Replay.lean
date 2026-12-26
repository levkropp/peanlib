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
v n11
* 4 5
v n6
+ 6 7
s 8
v n14
* 9 10
s 11
= 3 12
bot
imp 13 14
all 15
imp 16 14
v n15
* 2 12
+ 19 0
= 18 20
imp 21 14
all 22
imp 23 14
imp 24 14
imp 17 25
imp 26 14
v n3
s 28
+ 29 2
v n12
* 9 31
s 32
= 30 33
imp 34 14
all 35
imp 36 14
v n13
* 2 33
+ 39 28
= 38 40
imp 41 14
all 42
imp 43 14
imp 44 14
imp 37 45
imp 46 14
v n2
s 48
+ 49 2
s 7
v n8
* 51 52
s 53
= 50 54
imp 55 14
all 56
imp 57 14
v n9
* 2 54
+ 60 48
= 59 61
imp 62 14
all 63
imp 64 14
imp 65 14
imp 58 66
imp 67 14
+ 48 2
v n7
= 69 70
imp 71 14
all 72
imp 73 14
v n1
+ 75 2
= 76 7
imp 74 77
+ 70 2
= 79 48
imp 80 14
all 81
imp 82 14
z
= 2 84
imp 83 85
imp 86 14
imp 78 87
imp 88 14
* 28 75
* 48 2
+ 90 91
= 0 92
imp 93 14
imp 89 94
imp 95 14
imp 96 14
imp 68 97
imp 98 14
imp 99 14
imp 47 100
imp 101 14
imp 102 14
imp 27 103
imp 104 14
imp 105 14
all 106
imp 107 14
imp 108 14
all 109
imp 110 14
imp 111 14
all 112
imp 113 14
imp 114 14
all 115
imp 116 14
imp 117 14
all 118
imp 119 14
all 120
all 121
all 122
all 123
all 124
all 125
all 126
all 127
all 128
all 129"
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
= 2 5
bot
imp 61 62
all 63
imp 64 62
all 65
v n3
+ 67 1
= 68 17
imp 69 62
all 70
imp 71 62
= 25 5
imp 73 62
all 74
imp 75 62
= 68 5
imp 77 62
all 78
imp 79 62
imp 76 80
imp 72 81
all 82
all 83
all 84
s 17
+ 86 1
= 87 6
imp 88 62
all 89
imp 90 62
imp 76 91
all 92
all 93
= 7 5
imp 95 62
all 96
imp 97 62
imp 98 62
all 99
= 1 0
imp 101 62
s 1
= 5 103
imp 104 62
all 105
imp 106 62
imp 102 107
all 108
imp 76 62
= 8 17
imp 111 62
all 112
imp 113 62
imp 110 114
all 115
all 116
= 5 1
imp 118 62
= 87 5
imp 120 62
all 121
imp 122 62
imp 119 123
imp 76 124
all 125
all 126
imp 114 118
imp 76 128
all 129
all 130
s 0
+ 132 1
= 133 6
imp 134 62
all 135
imp 136 62
all 137
s 67
= 7 139
imp 140 62
all 141
imp 142 62
* 139 1
+ 144 5
= 145 17
imp 146 62
all 147
imp 148 62
imp 149 62
imp 143 150
imp 151 62
imp 152 62
all 153
imp 154 62
all 155
all 156
* 86 67
s 158
= 7 159
imp 160 62
all 161
imp 162 62
* 159 1
+ 164 5
v n4
= 165 166
imp 167 62
all 168
imp 169 62
imp 170 62
imp 163 171
imp 172 62
* 1 159
+ 174 5
= 166 175
imp 176 62
all 177
imp 178 62
imp 179 62
imp 163 180
imp 181 62
imp 173 182
all 183
all 184
all 185
all 186
imp 182 62
all 188
imp 189 62
all 190
all 191
all 192
= 25 67
imp 194 62
all 195
imp 196 62
imp 197 111
imp 72 101
imp 199 62
imp 198 200
imp 201 62
imp 202 62
all 203
imp 204 62
all 205
all 206
s 166
+ 208 1
v n10
v n11
* 210 211
v n6
+ 212 213
s 214
v n14
* 215 216
s 217
= 209 218
imp 219 62
all 220
imp 221 62
v n15
* 1 218
+ 224 166
= 223 225
imp 226 62
all 227
imp 228 62
imp 229 62
imp 222 230
imp 231 62
+ 139 1
v n12
* 215 234
s 235
= 233 236
imp 237 62
all 238
imp 239 62
v n13
* 1 236
+ 242 67
= 241 243
imp 244 62
all 245
imp 246 62
imp 247 62
imp 240 248
imp 249 62
s 213
v n8
* 251 252
s 253
= 87 254
imp 255 62
all 256
imp 257 62
v n9
* 1 254
+ 260 17
= 259 261
imp 262 62
all 263
imp 264 62
imp 265 62
imp 258 266
imp 267 62
v n7
= 25 269
imp 270 62
all 271
imp 272 62
= 8 213
imp 273 274
+ 269 1
= 276 17
imp 277 62
all 278
imp 279 62
imp 280 101
imp 281 62
imp 275 282
imp 283 62
* 67 5
* 17 1
+ 285 286
= 166 287
imp 288 62
imp 284 289
imp 290 62
imp 291 62
imp 268 292
imp 293 62
imp 294 62
imp 250 295
imp 296 62
imp 297 62
imp 232 298
imp 299 62
imp 300 62
all 301
imp 302 62
imp 303 62
all 304
imp 305 62
imp 306 62
all 307
imp 308 62
imp 309 62
all 310
imp 311 62
imp 312 62
all 313
imp 314 62
all 315
all 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
hyp
intro 326
* 213 269
+ 328 17
s 329
* 330 210
s 331
= 7 332
imp 333 62
all 334
imp 335 62
* 1 332
+ 337 5
= 211 338
imp 339 62
all 340
imp 341 62
imp 342 62
imp 336 343
imp 344 62
imp 345 62
all 346
* 86 211
s 348
= 7 349
imp 350 62
all 351
imp 352 62
* 1 349
+ 354 5
= 234 355
imp 356 62
all 357
imp 358 62
imp 359 62
imp 353 360
imp 361 62
imp 362 62
all 363
imp 364 62
v n5
* 166 366
+ 367 1
= 241 175
imp 369 62
all 370
imp 371 62
imp 372 62
imp 163 373
imp 374 62
imp 375 62
all 376
imp 377 62
all 378
spec 192 259 326
spec 379 252 380
spec 365 368 381
* 211 234
+ 383 269
s 384
* 385 223
s 386
= 209 387
imp 388 62
all 389
imp 390 62
v n16
* 1 387
+ 393 166
= 392 394
imp 395 62
all 396
imp 397 62
imp 398 62
imp 391 399
imp 400 62
* 385 241
s 402
= 233 403
imp 404 62
all 405
imp 406 62
* 1 403
+ 408 67
= 216 409
imp 410 62
all 411
imp 412 62
imp 413 62
imp 407 414
imp 415 62
s 269
* 417 259
s 418
= 87 419
imp 420 62
all 421
imp 422 62
* 1 419
+ 424 17
= 210 425
imp 426 62
all 427
imp 428 62
imp 429 62
imp 423 430
imp 431 62
= 25 252
imp 433 62
all 434
imp 435 62
= 8 269
imp 436 437
+ 252 1
= 439 17
imp 440 62
all 441
imp 442 62
imp 443 101
imp 444 62
imp 438 445
imp 446 62
imp 447 289
imp 448 62
imp 449 62
imp 432 450
imp 451 62
imp 452 62
imp 416 453
imp 454 62
imp 455 62
imp 401 456
imp 457 62
imp 458 62
all 459
imp 460 62
imp 461 62
all 462
imp 463 62
imp 464 62
all 465
imp 466 62
imp 467 62
all 468
imp 469 62
imp 470 62
all 471
imp 472 62
* 269 252
+ 474 67
s 475
* 476 259
s 477
= 7 478
imp 479 62
all 480
imp 481 62
* 1 478
+ 483 5
= 210 484
imp 485 62
all 486
imp 487 62
imp 488 62
imp 482 489
imp 490 62
imp 491 62
all 492
* 86 210
s 494
= 7 495
imp 496 62
all 497
imp 498 62
* 1 495
+ 500 5
= 211 501
imp 502 62
all 503
imp 504 62
imp 505 62
imp 499 506
imp 507 62
imp 508 62
all 509
imp 510 62
* 366 213
+ 512 5
= 234 175
imp 514 62
all 515
imp 516 62
imp 517 62
imp 163 518
imp 519 62
imp 520 62
all 521
imp 522 62
all 523
spec 192 252 326
spec 524 269 525
spec 511 513 526
* 234 241
+ 528 252
s 529
* 530 392
s 531
= 209 532
imp 533 62
all 534
imp 535 62
v n17
* 1 532
+ 538 166
= 537 539
imp 540 62
all 541
imp 542 62
imp 543 62
imp 536 544
imp 545 62
* 530 216
s 547
= 233 548
imp 549 62
all 550
imp 551 62
* 1 548
+ 553 67
= 223 554
imp 555 62
all 556
imp 557 62
imp 558 62
imp 552 559
imp 560 62
s 252
* 562 210
s 563
= 87 564
imp 565 62
all 566
imp 567 62
* 1 564
+ 569 17
= 211 570
imp 571 62
all 572
imp 573 62
imp 574 62
imp 568 575
imp 576 62
= 25 259
imp 578 62
all 579
imp 580 62
= 8 252
imp 581 582
+ 259 1
= 584 17
imp 585 62
all 586
imp 587 62
imp 588 101
imp 589 62
imp 583 590
imp 591 62
imp 592 289
imp 593 62
imp 594 62
imp 577 595
imp 596 62
imp 597 62
imp 561 598
imp 599 62
imp 600 62
imp 546 601
imp 602 62
imp 603 62
all 604
imp 605 62
imp 606 62
all 607
imp 608 62
imp 609 62
all 610
imp 611 62
imp 612 62
all 613
imp 614 62
imp 615 62
all 616
imp 617 62
* 208 213
s 619
= 7 620
imp 621 62
all 622
imp 623 62
* 1 620
+ 625 5
= 269 626
imp 627 62
all 628
imp 629 62
imp 630 62
imp 624 631
imp 632 62
imp 633 62
all 634
* 86 269
s 636
= 7 637
imp 638 62
all 639
imp 640 62
* 1 637
+ 642 5
= 252 643
imp 644 62
all 645
imp 646 62
imp 647 62
imp 641 648
imp 649 62
imp 650 62
all 651
imp 652 62
= 259 175
imp 654 62
all 655
imp 656 62
imp 657 62
imp 163 658
imp 659 62
imp 660 62
all 661
imp 662 62
all 663
spec 192 366 326
spec 664 166 665
spec 653 17 666
* 241 216
+ 668 259
s 669
* 670 537
s 671
= 209 672
imp 673 62
all 674
imp 675 62
v n18
* 1 672
+ 678 166
= 677 679
imp 680 62
all 681
imp 682 62
imp 683 62
imp 676 684
imp 685 62
* 670 223
s 687
= 233 688
imp 689 62
all 690
imp 691 62
* 1 688
+ 693 67
= 392 694
imp 695 62
all 696
imp 697 62
imp 698 62
imp 692 699
imp 700 62
s 259
* 702 211
s 703
= 87 704
imp 705 62
all 706
imp 707 62
* 1 704
+ 709 17
= 234 710
imp 711 62
all 712
imp 713 62
imp 714 62
imp 708 715
imp 716 62
= 25 210
imp 718 62
all 719
imp 720 62
= 8 259
imp 721 722
+ 210 1
= 724 17
imp 725 62
all 726
imp 727 62
imp 728 101
imp 729 62
imp 723 730
imp 731 62
imp 732 289
imp 733 62
imp 734 62
imp 717 735
imp 736 62
imp 737 62
imp 701 738
imp 739 62
imp 740 62
imp 686 741
imp 742 62
imp 743 62
all 744
imp 745 62
imp 746 62
all 747
imp 748 62
imp 749 62
all 750
imp 751 62
imp 752 62
all 753
imp 754 62
imp 755 62
all 756
imp 757 62
= 25 213
imp 759 62
all 760
imp 761 62
= 8 366
imp 762 763
+ 213 1
= 765 17
imp 766 62
all 767
imp 768 62
imp 769 101
imp 770 62
imp 764 771
imp 772 62
imp 773 62
all 774
imp 284 62
all 776
imp 777 62
spec 206 166 326
spec 778 1 779
* 216 223
+ 781 210
s 782
* 783 677
s 784
= 209 785
imp 786 62
all 787
imp 788 62
v n19
* 1 785
+ 791 166
= 790 792
imp 793 62
all 794
imp 795 62
imp 796 62
imp 789 797
imp 798 62
* 783 392
s 800
= 233 801
imp 802 62
all 803
imp 804 62
* 1 801
+ 806 67
= 537 807
imp 808 62
all 809
imp 810 62
imp 811 62
imp 805 812
imp 813 62
s 210
* 815 234
s 816
= 87 817
imp 818 62
all 819
imp 820 62
* 1 817
+ 822 17
= 241 823
imp 824 62
all 825
imp 826 62
imp 827 62
imp 821 828
imp 829 62
= 25 211
imp 831 62
all 832
imp 833 62
= 8 210
imp 834 835
+ 211 1
= 837 17
imp 838 62
all 839
imp 840 62
imp 841 101
imp 842 62
imp 836 843
imp 844 62
imp 845 289
imp 846 62
imp 847 62
imp 830 848
imp 849 62
imp 850 62
imp 814 851
imp 852 62
imp 853 62
imp 799 854
imp 855 62
imp 856 62
all 857
imp 858 62
imp 859 62
all 860
imp 861 62
imp 862 62
all 863
imp 864 62
imp 865 62
all 866
imp 867 62
imp 868 62
all 869
imp 870 62
* 269 366
* 213 166
+ 872 873
= 874 287
imp 875 62
imp 732 876
imp 877 62
imp 878 62
imp 717 879
imp 880 62
imp 881 62
imp 701 882
imp 883 62
imp 884 62
imp 686 885
imp 886 62
imp 887 62
all 888
imp 889 62
imp 890 62
all 891
imp 892 62
imp 893 62
all 894
imp 895 62
imp 896 62
all 897
imp 898 62
spec 869 287 326
+ 417 1
= 901 532
imp 902 62
all 903
imp 904 62
+ 538 269
= 537 906
imp 907 62
all 908
imp 909 62
imp 910 62
imp 905 911
imp 912 62
* 366 67
+ 873 914
* 213 5
+ 916 286
= 915 917
imp 918 62
imp 592 919
imp 920 62
imp 921 62
imp 577 922
imp 923 62
imp 924 62
imp 561 925
imp 926 62
imp 927 62
imp 913 928
imp 929 62
imp 930 62
all 931
imp 932 62
imp 933 62
all 934
imp 935 62
imp 936 62
all 937
imp 938 62
spec 897 67 326
+ 251 1
= 941 387
imp 942 62
all 943
imp 944 62
+ 393 213
= 392 946
imp 947 62
all 948
imp 949 62
imp 950 62
imp 945 951
imp 952 62
s 366
+ 954 1
= 955 403
imp 956 62
all 957
imp 958 62
+ 408 366
= 216 960
imp 961 62
all 962
imp 963 62
imp 964 62
imp 959 965
imp 966 62
* 166 17
+ 914 968
* 366 5
* 166 1
+ 970 971
= 969 972
imp 973 62
imp 447 974
imp 975 62
imp 976 62
imp 432 977
imp 978 62
imp 979 62
imp 967 980
imp 981 62
imp 982 62
imp 953 983
imp 984 62
imp 985 62
all 986
imp 987 62
imp 988 62
all 989
imp 990 62
spec 937 17 326
= 955 218
imp 993 62
all 994
imp 995 62
+ 224 366
= 223 997
imp 998 62
all 999
imp 1000 62
imp 1001 62
imp 996 1002
imp 1003 62
= 209 236
imp 1005 62
all 1006
imp 1007 62
+ 242 166
= 241 1009
imp 1010 62
all 1011
imp 1012 62
imp 1013 62
imp 1008 1014
imp 1015 62
= 233 254
imp 1017 62
all 1018
imp 1019 62
+ 260 67
= 259 1021
imp 1022 62
all 1023
imp 1024 62
imp 1025 62
imp 1020 1026
imp 1027 62
= 68 269
imp 1029 62
all 1030
imp 1031 62
imp 1032 759
= 276 67
imp 1034 62
all 1035
imp 1036 62
imp 1037 101
imp 1038 62
imp 1033 1039
imp 1040 62
+ 968 285
* 67 1
+ 968 1043
= 1042 1044
imp 1045 62
imp 1041 1046
imp 1047 62
imp 1048 62
imp 1028 1049
imp 1050 62
imp 1051 62
imp 1016 1052
imp 1053 62
imp 1054 62
imp 1004 1055
imp 1056 62
imp 1057 62
all 1058
imp 1059 62
spec 989 5 326
* 259 210
+ 1062 366
s 1063
* 1064 241
s 1065
= 209 1066
imp 1067 62
all 1068
imp 1069 62
* 1 1066
+ 1071 166
= 216 1072
imp 1073 62
all 1074
imp 1075 62
imp 1076 62
imp 1070 1077
imp 1078 62
* 1064 211
s 1080
= 233 1081
imp 1082 62
all 1083
imp 1084 62
* 1 1081
+ 1086 67
= 234 1087
imp 1088 62
all 1089
imp 1090 62
imp 1091 62
imp 1085 1092
imp 1093 62
* 954 269
s 1095
= 87 1096
imp 1097 62
all 1098
imp 1099 62
* 1 1096
+ 1101 17
= 252 1102
imp 1103 62
all 1104
imp 1105 62
imp 1106 62
imp 1100 1107
imp 1108 62
= 287 287
imp 1110 62
imp 773 1111
imp 1112 62
imp 1113 62
imp 1109 1114
imp 1115 62
imp 1116 62
imp 1094 1117
imp 1118 62
imp 1119 62
imp 1079 1120
imp 1121 62
spec 1058 1 326
mp 1079 326 326
mp 1094 326 326
mp 1109 326 326
mp 773 326 326
refl 287
law 1128
mp 1110 1127 1129
intro 1130
mp 1113 1126 1131
intro 1132
mp 1116 1125 1133
intro 1134
mp 1119 1124 1135
intro 1136
mp 1122 1123 1137
intro 1138
mp 1060 1061 1139
intro 1140
mp 991 992 1141
intro 1142
mp 939 940 1143
intro 1144
mp 899 900 1145
intro 1146
mp 871 326 1147
intro 1148
gen 1149
mp 775 780 1150
intro 1151
dne 1152
mp 758 326 1153
intro 1154
gen 1155
mp 635 667 1156
intro 1157
dne 1158
mp 618 326 1159
intro 1160
gen 1161
mp 493 527 1162
intro 1163
dne 1164
mp 473 326 1165
intro 1166
gen 1167
mp 347 382 1168
intro 1169
dne 1170
gen 1171
gen 1172
gen 1173
gen 1174
gen 1175
gen 1176
gen 1177
gen 1178
gen 1179
gen 1180
mp 325 327 1181
intro 1182
imp 80 62
= 8 67
imp 1185 62
all 1186
imp 1187 62
imp 1184 1188
spec 116 5 326
spec 1189 1 1190
mp 110 1191 326
= 68 166
imp 1193 62
all 1194
imp 1195 62
imp 1196 194
+ 166 1
= 1198 67
imp 1199 62
all 1200
imp 1201 62
imp 1202 101
imp 1203 62
imp 1197 1204
imp 1205 62
imp 1206 62
all 1207
imp 1208 62
spec 1207 1 326
mp 198 326 327
mp 72 326 326
intro 1212
dne 1213
intro 1214
mp 199 1211 1215
intro 1216
mp 202 1210 1217
intro 1218
mp 1209 326 1219
intro 1220
gen 1221
mp 113 1192 1222
intro 1223
dne 1224
mp 205 326 1225
intro 1226
+ 1 0
= 1228 5
imp 114 1229
= 0 0
imp 76 1231
imp 1232 62
imp 1230 1233
imp 1234 62
spec 203 0 326
+ 5 0
= 1237 1
spec 130 1 326
spec 129 5 1239
mp 114 1240 326
mp 76 1241 326
add0 1
law 1243
subst 1238 1 5 1242 1244
intro 1245
mp 1230 326 1246
refl 0
law 1248
intro 1249
mp 1232 1247 1250
intro 1251
mp 1235 1236 1252
intro 1253
mp 205 326 1254
intro 1255
mp 110 1227 1256
intro 1257
dne 1258
gen 1259
gen 1260
mp 207 1183 1261
intro 1262
imp 173 62
all 1264
* 139 166
s 1266
= 7 1267
imp 1268 62
all 1269
imp 1270 62
* 1267 1
+ 1272 5
= 1273 17
imp 1274 62
all 1275
imp 1276 62
imp 1277 62
imp 1271 1278
imp 1279 62
imp 1280 62
all 1281
imp 1282 62
* 103 5
spec 156 1284 326
spec 1283 17 1285
* 1 1267
+ 1287 5
= 366 1288
imp 1289 62
all 1290
imp 1291 62
imp 1292 62
imp 1271 1293
imp 1294 62
imp 1295 62
all 1296
imp 1297 62
spec 1296 1 326
= 1273 366
imp 1300 62
all 1301
imp 1302 62
imp 1303 62
imp 1271 1304
imp 1305 62
imp 1306 1295
* 86 366
s 1308
= 7 1309
imp 1310 62
all 1311
imp 1312 62
* 1309 1
+ 1314 5
= 1315 213
imp 1316 62
all 1317
imp 1318 62
imp 1319 62
imp 1313 1320
imp 1321 62
* 1 1309
+ 1323 5
= 213 1324
imp 1325 62
all 1326
imp 1327 62
imp 1328 62
imp 1313 1329
imp 1330 62
imp 1322 1331
all 1332
= 165 269
imp 1334 62
all 1335
imp 1336 62
imp 1337 62
imp 163 1338
imp 1339 62
= 269 175
imp 1341 62
all 1342
imp 1343 62
imp 1344 62
imp 163 1345
imp 1346 62
imp 1340 1347
all 1348
all 1349
spec 186 67 326
spec 1350 17 1351
spec 1333 5 1352
spec 1307 1 1353
mp 173 1354 326
mp 182 1299 1355
intro 1356
mp 1298 326 1357
intro 1358
gen 1359
mp 1265 1286 1360
intro 1361
dne 1362
gen 1363
gen 1364
gen 1365
mp 193 1263 1366
intro 1367
mp 163 326 326
intro 1369
intro 1370
mp 172 326 1371
intro 1372
dne 1373
mp 163 326 1374
mp 170 326 326
intro 1376
intro 1377
mp 172 326 1378
intro 1379
dne 1380
+ 1287 17
= 366 1382
imp 1383 62
all 1384
imp 1385 62
spec 1384 1 326
= 366 1
* 1267 5
+ 1389 17
= 1390 42
= 1272 1287
spec 59 159 326
spec 1392 1 1393
refl 165
law 1395
subst 1391 164 174 1394 1396
= 1 1390
subst 1398 165 166 326 1396
subst 1388 165 175 1397 1399
mp 176 1387 1400
intro 1401
mp 1386 326 1402
intro 1403
gen 1404
mp 169 1381 1405
intro 1406
dne 1407
mp 179 1375 1408
intro 1409
intro 1410
gen 1411
gen 1412
gen 1413
gen 1414
mp 187 1368 1415
intro 1416
= 145 86
imp 1418 62
all 1419
imp 1420 62
imp 1421 62
imp 143 1422
imp 1423 62
imp 1424 62
all 1425
imp 1426 62
imp 155 1427
all 1428
= 7 86
imp 1430 62
all 1431
imp 1432 62
* 86 1
+ 1434 5
= 1435 0
imp 1436 62
all 1437
imp 1438 62
imp 1439 62
imp 1433 1440
imp 1441 62
imp 1442 62
all 1443
imp 1444 62
ind 155
+ 51 0
= 1447 0
imp 1448 62
all 1449
imp 1450 62
imp 1451 62
imp 137 1452
imp 1453 62
spec 1443 0 326
spec 137 1 326
mp 137 326 1456
* 103 0
+ 1458 0
= 1459 0
spec 1449 0 326
* 6 0
+ 1462 0
= 1463 1
mul0 103
law 1465
add0 1458
law 1467
subst 1464 1458 0 1466 1468
mp 1460 1461 1469
intro 1470
mp 1451 1457 1471
intro 1472
mp 1454 1455 1473
intro 1474
mp 1445 1446 1475
= 7 208
imp 1477 62
all 1478
imp 1479 62
* 208 1
+ 1481 5
= 1482 139
imp 1483 62
all 1484
imp 1485 62
imp 1486 62
imp 1480 1487
imp 1488 62
imp 1489 62
all 1490
imp 1491 62
mp 149 326 326
intro 1493
intro 1494
mp 151 326 1495
intro 1496
dne 1497
= 7 954
imp 1499 62
all 1500
imp 1501 62
* 954 1
+ 1503 5
= 1504 208
imp 1505 62
all 1506
imp 1507 62
imp 1508 62
imp 1502 1509
imp 1510 62
imp 1511 62
all 1512
imp 1513 62
= 6 139
imp 1515 62
s 86
+ 1517 1
= 1518 208
imp 1519 62
all 1520
imp 1521 62
+ 1481 86
= 1523 139
imp 1524 62
all 1525
imp 1526 62
imp 1527 62
imp 1522 1528
imp 1529 62
spec 1512 6 326
= 87 208
imp 1532 62
all 1533
imp 1534 62
= 233 5
imp 1536 62
all 1537
imp 1538 62
= 86 1
imp 1540 62
s 139
+ 1542 1
= 1543 5
imp 1544 62
all 1545
imp 1546 62
imp 1541 1547
imp 1539 1548
spec 126 6 326
spec 1549 139 1550
mp 1535 1551 326
mp 1516 1552 326
mp 1522 326 1553
+ 144 6
= 1555 86
spec 1525 1 326
* 208 5
+ 1558 86
= 1559 1
s 145
+ 1558 17
s 1562
= 1563 103
refl 1561
law 1565
subst 1564 145 17 326 1566
addS 144 5
law 1568
subst 1560 1561 86 1567 1569
mp 1556 1557 1570
intro 1571
mp 1527 1554 1572
intro 1573
mp 1530 1531 1574
intro 1575
mp 1514 326 1576
intro 1577
= 133 208
imp 1579 62
all 1580
imp 1581 62
+ 1481 0
= 1583 139
imp 1584 62
all 1585
imp 1586 62
imp 1587 62
imp 1582 1588
imp 1589 62
spec 1512 0 326
spec 137 67 326
mp 1582 326 1592
* 139 103
+ 1594 0
= 1595 86
spec 1585 103 326
* 208 6
+ 1598 0
= 1599 1
+ 144 139
+ 1558 208
= 1602 1
+ 57 1
+ 57 86
= 1604 1605
= 1 208
= 1 86
refl 6
law 1609
subst 1608 6 139 326 1610
refl 139
law 1612
subst 1607 139 6 1611 1613
+ 51 6
refl 1615
law 1616
subst 1606 6 139 1614 1617
subst 1603 1555 86 1570 1618
mulS 139 1
law 1620
add0 1594
law 1622
subst 1600 1594 1601 1621 1623
subst 1600 1601 86 1619 1624
mp 1596 1597 1625
intro 1626
mp 1587 1593 1627
intro 1628
mp 1590 1591 1629
intro 1630
mp 1514 326 1631
intro 1632
mp 1516 1578 1633
intro 1634
dne 1635
mp 1514 326 1636
intro 1637
gen 1638
mp 148 1498 1639
intro 1640
dne 1641
intro 1642
mp 143 326 326
intro 1644
intro 1645
mp 151 326 1646
intro 1647
dne 1648
mp 143 1643 1649
mp 1492 326 1650
intro 1651
gen 1652
mp 154 326 1653
intro 1654
dne 1655
intro 1656
gen 1657
mp 1429 1476 1658
gen 1659
mp 157 1417 1660
intro 1661
imp 65 137
spec 93 0 326
spec 1663 1 1664
spec 65 1 326
mp 65 1665 1666
gen 1667
mp 138 1662 1668
intro 1669
= 87 17
imp 1671 62
all 1672
imp 1673 62
spec 99 5 326
= 233 17
imp 1676 62
all 1677
imp 1678 62
imp 76 1539
imp 1679 1680
= 209 17
imp 1682 62
all 1683
imp 1684 62
= 209 5
imp 1686 62
all 1687
imp 1688 62
imp 76 1689
imp 1685 1690
all 1691
spec 84 6 326
spec 1692 1 1693
spec 1681 5 1694
= 17 1
imp 1696 62
imp 1697 1539
imp 80 1698
spec 126 5 326
spec 1699 1 1700
mp 76 1701 326
mp 119 1702 326
mp 123 1695 1703
mp 114 1704 326
mp 1674 1675 1705
intro 1706
dne 1707
intro 1708
intro 1709
gen 1710
gen 1711
mp 131 1670 1712
intro 1713
spec 108 1 326
mp 102 1715 326
= 209 67
imp 1717 62
all 1718
imp 1719 62
spec 1718 1 326
+ 208 5
= 1722 1
+ 67 5
= 1 67
+ 166 17
= 1 1726
refl 1724
law 1728
subst 1727 1724 17 326 1729
refl 17
law 1731
subst 1725 17 1724 1730 1732
= 1722 1198
= 1 17
refl 5
law 1736
subst 1735 5 103 326 1737
+ 1 67
+ 132 1739
+ 67 103
+ 166 6
= 1 1742
= 1742 1
+ 67 133
+ 132 5
+ 166 1746
= 1747 1
+ 132 68
+ 166 5
+ 132 1750
= 1751 133
+ 1 166
= 1198 1753
spec 15 67 326
spec 1754 1 1755
refl 1749
law 1757
subst 1752 68 1739 1756 1758
+ 166 133
+ 132 1198
= 1760 1761
+ 366 8
+ 366 1
+ 5 1764
= 1763 1765
all 1766
spec 34 67 326
spec 1767 132 1768
spec 1762 1 1769
subst 1748 1749 1740 1759 1770
= 1742 1198
= 6 1
+ 1 132
spec 15 1 326
spec 14 132 1775
+ 5 132
= 1 1777
= 1777 1
s 1228
s 1237
= 1781 103
refl 1780
law 1783
subst 1782 1228 1 1244 1784
addS 1 0
law 1786
subst 1779 1780 103 1785 1787
refl 1774
law 1789
subst 1778 1774 103 1788 1790
subst 1773 1774 133 1776 1791
refl 1741
law 1793
subst 1772 103 133 1792 1794
subst 1744 1745 1740 1771 1795
subst 1743 1741 1740 1796 1794
+ 132 67
+ 1798 1
+ 132 166
+ 1800 5
= 1801 1
+ 1800 1
= 1803 1761
+ 1746 1
+ 132 8
= 1805 1806
all 1807
spec 23 132 326
spec 1808 67 1809
spec 1804 1 1810
subst 1802 1749 1740 1759 1811
= 1722 13
= 208 1
+ 67 132
spec 1754 132 1755
+ 166 132
= 1 1817
= 1817 1
+ 67 0
s 1820
+ 166 0
s 1822
= 1823 103
add0 67
law 1825
refl 1821
law 1827
subst 1824 1820 67 1826 1828
addS 67 0
law 1830
subst 1819 1821 139 1829 1831
refl 1815
law 1833
subst 1818 1815 139 1832 1834
subst 1814 1815 1798 1816 1835
refl 233
law 1837
subst 1813 139 1798 1836 1838
subst 1723 1799 1740 1812 1839
subst 1723 1740 1741 1797 1840
subst 1734 103 5 1738 1841
subst 1723 1724 17 1733 1842
mp 1676 1721 1843
intro 1844
mp 1720 326 1845
intro 1846
gen 1847
mp 106 1716 1848
intro 1849
dne 1850
mp 1679 326 1851
intro 1852
= 67 1
= 67 68
= 1 5
refl 1
law 1857
subst 1856 1 0 326 1858
= 1 1820
+ 17 0
add0 17
law 1862
refl 1861
law 1864
subst 1860 1861 17 1863 1865
subst 1855 0 1 1859 1866
subst 1854 25 5 326 1867
mp 37 326 1868
intro 1869
dne 1870
mp 1679 326 1871
intro 1872
mp 102 1853 1873
intro 1874
dne 1875
mp 1679 326 1876
intro 1877
gen 1878
mp 75 326 1879
intro 1880
dne 1881
intro 1882
intro 1883
gen 1884
gen 1885
mp 127 1714 1886
intro 1887
imp 123 62
= 8 86
imp 1890 62
all 1891
imp 1892 62
imp 1889 1893
all 1894
imp 116 1895
all 1896
imp 65 62
= 8 0
imp 1899 62
all 1900
imp 1901 62
imp 1898 1902
all 1903
ind 116
mp 65 326 1666
intro 1906
dne 1907
intro 1908
gen 1909
mp 1904 1905 1910
= 25 139
imp 1912 62
all 1913
imp 1914 62
= 8 208
imp 1916 62
all 1917
imp 1918 62
spec 93 1 326
spec 92 17 1920
= 1198 5
imp 1922 62
all 1923
imp 1924 62
imp 1925 62
= 8 166
imp 1927 62
all 1928
imp 1929 62
imp 1926 1930
spec 1931 1 326
= 209 6
imp 1933 62
all 1934
imp 1935 62
imp 1925 1936
spec 93 17 326
spec 1937 1 1938
mp 80 1939 326
subst 1689 103 5 1738 1940
mp 1679 326 1941
intro 1942
mp 1184 1932 1943
mp 1188 1921 1944
subst 1919 103 5 1738 1945
mp 1915 326 1946
intro 1947
gen 1948
mp 106 1716 1949
intro 1950
dne 1951
mp 1893 326 1952
intro 1953
= 8 139
imp 1955 62
all 1956
imp 1957 62
spec 65 6 326
subst 1958 0 1 1859 1959
mp 1893 326 1960
intro 1961
mp 102 1954 1962
intro 1963
dne 1964
intro 1965
gen 1966
intro 1967
gen 1968
mp 1897 1911 1969
mp 117 1888 1970
intro 1971
= 103 0
imp 1973 62
= 6 103
imp 1975 62
all 1976
imp 1977 62
imp 1974 1978
imp 108 1979
all 1980
imp 1231 62
= 0 103
imp 1983 62
all 1984
imp 1985 62
imp 1982 1986
ind 108
mp 1231 326 1249
intro 1989
dne 1990
intro 1991
mp 1987 1988 1992
= 103 103
spec 1976 1 326
refl 103
law 1996
mp 1994 1995 1997
intro 1998
intro 1999
intro 2000
gen 2001
mp 1981 1993 2002
mp 109 1972 2003
intro 2004
nz 1
law 2006
+ 5 103
= 2008 1237
+ 1 6
= 2010 1228
= 6 0
imp 2011 2012
+ 1 86
= 2014 13
= 86 5
imp 2015 2016
all 2017
spec 46 103 326
spec 2018 0 2019
spec 2013 5 2020
+ 17 6
= 2022 1
+ 86 5
= 2024 1
= 1 1861
add0 5
law 2027
refl 1237
law 2029
subst 2026 1237 5 2028 2030
subst 2025 5 1237 2031 326
+ 132 13
= 1 2024
+ 132 17
+ 2035 5
= 2036 1
+ 132 18
= 2038 133
= 25 42
spec 15 5 326
spec 2040 1 2041
refl 1806
law 2043
subst 2039 8 13 2042 2044
+ 2035 1
+ 132 25
= 2046 2047
spec 1808 5 1809
spec 2048 1 2049
subst 2037 1806 2033 2045 2050
= 2024 13
spec 2040 132 2041
+ 17 132
= 1 2054
= 2054 1
s 1861
= 2057 103
refl 1781
law 2059
subst 2058 1237 5 2028 2060
addS 5 0
law 2062
subst 2056 1781 6 2061 2063
refl 1777
law 2065
subst 2055 1777 6 2064 2066
subst 1540 1777 1746 2053 2067
refl 7
law 2069
subst 2052 6 1746 2068 2070
subst 2025 1805 2033 2051 2071
subst 2034 7 2033 2072 2070
+ 5 133
+ 17 1746
= 2075 1
+ 17 133
= 2077 2047
+ 67 8
+ 5 68
= 2079 2080
all 2081
spec 34 5 326
spec 2082 132 2083
spec 2078 1 2084
subst 2076 1806 2033 2045 2085
= 2022 25
refl 2008
law 2088
subst 2087 103 133 1792 2089
subst 2023 2074 2033 2086 2090
subst 2023 2033 7 2073 2091
subst 2023 7 1237 2032 2092
mp 2009 2021 2093
mp 1973 2007 2094
mp 62 326 2095
intro 2096
gen 2097
mp 97 326 2098
intro 2099
dne 2100
intro 2101
gen 2102
mp 100 2005 2103
intro 2104
= 233 86
imp 2106 62
all 2107
imp 2108 62
spec 2107 1 326
+ 139 5
= 2111 103
= 1 1724
refl 25
law 2114
subst 2113 25 5 326 2115
subst 1735 5 25 2116 1737
= 2111 1
+ 132 42
s 25
s 1724
= 1 2121
= 2121 1
+ 42 132
+ 5 67
+ 2125 132
= 2126 1
+ 1 2035
= 2074 1806
spec 34 1 326
spec 33 132 2130
spec 2129 17 2131
+ 1 2054
+ 5 1815
= 2134 8
= 68 1739
spec 15 17 326
spec 2136 132 2137
refl 2133
law 2139
subst 2135 2054 2035 2138 2140
+ 2125 1
= 2142 2080
spec 23 1 326
spec 22 17 2144
spec 2143 132 2145
subst 2127 2133 2128 2141 2146
subst 2127 2128 2119 2132 2147
s 42
= 1 2126
+ 42 0
s 2151
+ 2125 0
s 2153
= 2154 103
add0 42
law 2156
refl 2152
law 2158
subst 2155 2151 42 2157 2159
addS 42 0
law 2161
subst 2127 2152 2149 2160 2162
refl 2124
law 2164
subst 2150 2124 2149 2163 2165
= 2121 103
spec 2136 1 2137
refl 2120
law 2169
subst 2167 25 42 2168 2170
subst 2123 2149 2124 2166 2171
subst 2123 2124 2119 2148 2172
subst 2122 2120 2119 2173 2170
+ 1798 5
= 2175 1
+ 132 1724
= 2177 133
refl 2047
law 2179
subst 2178 25 42 2168 2180
= 1799 1749
spec 1808 17 1809
spec 2182 1 2183
subst 2176 2047 2119 2181 2184
= 2111 13
= 139 1
= 1 1815
= 1815 1
= 1821 103
refl 2057
law 2191
subst 2190 1861 17 1863 2192
addS 17 0
law 2194
subst 2189 2057 86 2193 2195
refl 2054
law 2197
subst 2188 2054 86 2196 2198
subst 2187 2054 2035 2138 2199
refl 87
law 2201
subst 2186 86 2035 2200 2202
subst 2118 2046 2119 2185 2203
subst 2118 2119 2120 2174 2204
subst 2112 25 5 2117 2205
mp 88 2110 2206
intro 2207
mp 2109 326 2208
intro 2209
gen 2210
mp 75 326 2211
intro 2212
dne 2213
intro 2214
gen 2215
gen 2216
mp 94 2105 2217
intro 2218
= 1198 17
imp 2220 62
all 2221
imp 2222 62
= 1764 67
imp 2224 62
all 2225
imp 2226 62
+ 166 8
= 2228 17
spec 2225 8 326
+ 366 18
= 2231 1
= 1 1750
refl 68
law 2234
subst 2233 68 17 326 2235
subst 1725 17 68 2236 1732
= 2231 13
= 1 166
+ 366 17
= 1 2240
refl 1750
law 2242
subst 2241 1750 67 326 2243
refl 67
law 2245
subst 2239 67 1750 2244 2246
+ 5 166
+ 1 2248
+ 1750 1
+ 2240 5
= 1 2251
= 2251 1
+ 2248 1
+ 17 366
+ 2255 5
= 2256 1
+ 5 1753
spec 2082 1 2083
spec 32 166 2259
+ 5 1198
+ 366 5
+ 17 2262
= 2263 25
+ 1 366
= 1764 2265
spec 15 166 326
spec 2266 1 2267
refl 2261
law 2269
subst 2264 1198 1753 2268 2270
+ 2255 1
+ 17 1764
= 2272 2273
+ 1724 1
= 2275 2079
all 2276
spec 23 5 326
spec 2277 166 2278
spec 2274 1 2279
subst 2257 2261 2258 2271 2280
subst 2257 2258 2249 2260 2281
= 2251 13
spec 2266 5 2267
refl 2250
law 2285
subst 2283 1750 2248 2284 2286
subst 2253 2254 2249 2282 2287
subst 2252 2250 2249 2288 2286
+ 166 13
+ 5 17
+ 366 2291
= 2292 1
+ 1 1750
+ 5 2240
= 2295 8
refl 2294
law 2297
subst 2296 1750 2248 2284 2298
+ 213 8
+ 5 765
= 2300 2301
all 2302
spec 34 166 326
spec 2303 1 2304
spec 1766 5 2305
subst 2293 2294 2249 2299 2306
= 2231 1764
refl 2228
law 2309
subst 2308 8 13 2042 2310
subst 2232 2290 2249 2307 2311
subst 2232 2249 2250 2289 2312
subst 2238 1750 67 2247 2313
subst 2232 68 17 2237 2314
mp 2229 2230 2315
intro 2316
mp 2227 326 2317
intro 2318
gen 2319
mp 71 326 2320
intro 2321
dne 2322
mp 2223 326 2323
intro 2324
gen 2325
mp 71 326 2326
intro 2327
dne 2328
intro 2329
intro 2330
gen 2331
gen 2332
gen 2333
mp 85 2219 2334
intro 2335
spec 63 1 326
spec 3 1 326
mp 3 2337 2338
intro 2339
gen 2340
mp 66 2336 2341
intro 2342
* 5 103
= 2344 1284
imp 58 2345
all 2346
* 1 0
= 2348 48
ind 58
* 5 0
= 2351 1
* 0 5
= 1 2353
spec 49 1 326
refl 48
law 2356
subst 2354 48 0 2355 2357
mul0 1
law 2359
subst 2352 0 48 2358 2360
mp 2349 2350 2361
* 17 6
= 2363 1
+ 52 5
* 17 5
+ 2366 17
= 2367 1
+ 57 5
* 6 17
= 1 2370
spec 55 1 326
spec 54 5 2372
refl 1284
law 2374
subst 2371 1284 2369 2373 2375
= 2367 42
refl 2365
law 2378
subst 2377 52 57 326 2379
subst 2368 2369 1284 2376 2380
mulS 5 1
law 2382
subst 2364 2365 1284 2381 2383
intro 2384
gen 2385
mp 2347 2362 2386
gen 2387
mp 60 2343 2388
intro 2389
* 6 103
+ 2344 103
= 2391 2392
imp 54 2393
all 2394
+ 2348 0
= 1458 2396
ind 54
= 1462 1
= 0 1
+ 2351 0
= 1 2401
add0 2348
law 2403
refl 2396
law 2405
subst 2402 2396 2348 2404 2406
= 1 2351
refl 2348
law 2409
subst 2408 2348 0 2360 2410
subst 2400 2348 2396 2407 2411
subst 2399 0 2396 2412 1466
mp 2397 2398 2413
* 86 6
= 2415 1
* 86 5
+ 2417 86
= 2418 1
+ 53 6
+ 2366 5
+ 2421 86
= 2422 1
+ 53 5
s 2424
+ 2421 17
s 2426
= 2427 1
+ 2365 1
s 2429
+ 2367 5
s 2431
= 2432 1
+ 2365 103
+ 2367 6
= 2435 2010
= 1 2363
refl 2344
law 2438
subst 2437 2344 2365 2383 2439
refl 2434
law 2441
subst 2436 2365 2344 2440 2442
= 1 2435
addS 2365 1
law 2445
subst 2444 2434 2430 2446 2442
subst 2433 2434 2392 2443 2447
= 2427 103
+ 2421 1
+ 2366 1
+ 2451 5
= 2450 2452
* 67 17
+ 2454 5
+ 2455 1
+ 2454 1
+ 2457 5
= 2456 2458
all 2459
spec 29 52 326
spec 2460 1 2461
spec 2453 5 2462
refl 2425
law 2464
subst 2449 2424 2429 2463 2465
subst 2428 2430 2392 2448 2466
addS 53 5
law 2468
subst 2423 2425 2392 2467 2469
= 2418 2014
subst 2471 51 53 326 1617
subst 2419 2420 2392 2470 2472
mulS 6 1
law 2474
subst 2416 1615 2392 2473 2475
intro 2476
gen 2477
mp 2395 2414 2478
gen 2479
mp 56 2390 2480
intro 2481
* 0 103
= 2483 0
imp 49 2484
all 2485
* 0 0
= 2487 0
ind 49
mul0 0
law 2490
mp 2488 2489 2491
* 0 6
= 2493 1
+ 48 0
+ 2353 0
= 2496 1
add0 48
law 2498
subst 2497 48 0 326 2499
mulS 0 1
law 2501
subst 2494 2495 0 2500 2502
intro 2503
gen 2504
mp 2486 2492 2505
mp 50 2482 2506
intro 2507
= 68 25
= 67 17
imp 2509 2510
= 1198 8
= 166 5
imp 2512 2513
all 2514
spec 40 17 326
spec 2515 5 2516
spec 2511 1 2517
= 1724 1
= 2125 1
spec 14 5 1775
subst 2520 13 8 2521 326
subst 2519 42 8 2522 2168
mp 36 2518 2523
intro 2524
gen 2525
gen 2526
gen 2527
mp 47 2508 2528
intro 2529
+ 17 103
= 2531 2008
imp 2532 37
imp 38 2533
all 2534
= 1237 1228
imp 2536 118
ind 38
= 1861 1
subst 2539 1228 1 1244 326
subst 1696 1237 1 2540 2031
intro 2541
mp 2537 2538 2542
= 2120 9
inj 25 8
law 2545
+ 67 6
= 2547 1
addS 5 1
law 2549
subst 2548 2008 9 2550 326
= 1 2547
addS 17 1
law 2553
refl 2531
law 2555
subst 2552 2531 2120 2554 2556
subst 2123 2531 9 2551 2557
mp 2544 2546 2558
mp 36 326 2559
intro 2560
intro 2561
gen 2562
mp 2535 2543 2563
gen 2564
gen 2565
mp 41 2530 2566
intro 2567
+ 67 18
= 2569 1
+ 67 17
+ 2571 5
= 2572 1
+ 2291 1
+ 17 67
+ 2575 1
+ 17 68
= 2576 2577
spec 2277 17 2278
spec 2578 1 2579
= 2572 13
spec 2136 5 2137
refl 19
law 2583
subst 2581 18 2291 2582 2584
subst 2573 2574 31 2580 2585
= 1 2572
+ 2571 1
+ 67 25
= 2588 2589
= 2250 2228
all 2591
spec 23 17 326
spec 2592 5 2593
spec 2590 1 2594
subst 2587 19 20 2595 2584
subst 2570 19 31 2586 2596
gen 2597
gen 2598
gen 2599
mp 35 2568 2600
intro 2601
+ 17 13
+ 1724 17
= 1 2604
spec 2592 1 2593
spec 2276 5 2606
refl 26
law 2608
subst 2605 26 2603 2607 2609
= 2569 68
refl 20
law 2612
subst 2611 8 13 2042 2613
subst 2570 2603 26 2610 2614
subst 2573 20 26 2615 2595
gen 2616
gen 2617
gen 2618
mp 30 2602 2619
intro 2620
+ 18 103
+ 17 2008
= 2622 2623
imp 21 2624
all 2625
+ 8 0
+ 5 1228
= 2627 2628
ind 21
+ 18 0
= 2631 1
= 18 25
= 1 1237
refl 1228
law 2635
subst 2634 1228 1 1244 2636
refl 8
law 2638
subst 2633 1 1228 2637 2639
add0 8
law 2641
subst 2632 8 2628 2640 2642
mp 2629 2630 2643
+ 2571 6
= 2645 1
s 19
s 2572
= 2648 1
s 20
s 2569
= 2651 1
+ 17 9
s 18
+ 67 2654
= 2655 68
= 1 2022
subst 2657 2008 9 2550 2089
refl 2653
law 2659
subst 2656 9 2008 2658 2660
= 1 2655
addS 17 8
law 2663
subst 2662 2653 2650 2664 2660
subst 2652 2653 2623 2661 2665
= 2648 103
refl 2647
law 2668
subst 2667 19 20 326 2669
subst 2649 2650 2623 2666 2670
addS 18 1
law 2672
subst 2646 2647 2623 2671 2673
intro 2674
gen 2675
mp 2626 2644 2676
gen 2677
gen 2678
mp 24 2621 2679
intro 2680
+ 103 5
= 2008 2682
imp 14 2683
all 2684
= 1228 2
ind 14
+ 0 5
= 1 2688
refl 2
law 2690
subst 2689 2 1 2338 2691
subst 1238 1 2 2692 1244
mp 2686 2687 2693
= 2654 1
s 13
+ 6 17
= 1 2697
spec 11 1 326
spec 10 5 2699
refl 2682
law 2701
subst 2698 2682 2696 2700 2702
= 2654 103
refl 9
law 2705
subst 2704 8 13 326 2706
subst 2695 2696 2682 2703 2707
subst 2023 9 2682 2708 2550
intro 2709
gen 2710
mp 2685 2694 2711
gen 2712
mp 16 2681 2713
intro 2714
+ 6 103
s 2008
= 2716 2717
imp 10 2718
all 2719
+ 103 0
= 2721 1780
ind 10
+ 6 0
= 2724 1
subst 1975 1 1228 2637 1997
add0 103
law 2727
subst 2725 103 1780 2726 2728
mp 2722 2723 2729
+ 86 6
= 2731 1
s 7
s 2024
= 2734 1
s 9
s 2654
= 2737 103
refl 2736
law 2739
subst 2738 9 2008 2658 2740
= 2734 103
refl 2733
law 2743
subst 2742 7 9 326 2744
subst 2735 2736 2717 2741 2745
addS 6 1
law 2747
subst 2732 2733 2717 2746 2748
intro 2749
gen 2750
mp 2720 2730 2751
gen 2752
mp 12 2715 2753
intro 2754
+ 0 103
= 2756 103
imp 3 2757
all 2758
+ 0 0
= 2760 0
ind 3
add0 0
law 2763
mp 2761 2762 2764
+ 0 6
= 2766 1
s 2
s 2688
= 2769 103
refl 2768
law 2771
subst 2770 2 1 326 2772
addS 0 1
law 2774
subst 2767 2768 103 2773 2775
intro 2776
gen 2777
mp 2759 2765 2778
mp 4 2755 2779"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n3))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n9) * n7))) + n13)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, (((n13 + n15) = n8) → False)) → False) → ((n13 + n14) = n8)) → ((((∀ n15 : Nat, (((n8 + n15) = n13) → False)) → False) → (n14 = 0)) → False)) → False) → ((n10 = ((n11 * n13) + (n12 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n1))) + n11)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ ((n5 * n4) + n9)) * n3))) + n12)))) ∧ (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n9) * n7))) + n13)))) ∧ ((((∃ n15 : Nat, ((n13 + n15) = n8)) → ((n13 + n14) = n8)) ∧ ((∃ n15 : Nat, ((n8 + n15) = n13)) → (n14 = 0))) ∧ (n10 = ((n11 * n13) + (n12 * n14)))))))))))))))))))))) :=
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
