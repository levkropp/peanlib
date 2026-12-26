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
= 24 2
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n10
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
v n6
s 72
+ 73 3
s 2
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 72
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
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
v n9
* 5 103
s 104
+ 105 3
= 106 54
imp 107 9
all 108
imp 109 9
+ 59 104
= 38 111
imp 112 9
all 113
imp 114 9
imp 115 9
imp 110 116
imp 117 9
imp 47 118
imp 28 119
all 120
all 121
v n5
s 123
+ 124 3
= 125 77
imp 126 9
all 127
imp 128 9
+ 82 123
= 13 130
imp 131 9
all 132
imp 133 9
imp 134 9
imp 129 135
imp 136 9
imp 137 9
imp 122 138
imp 139 9
imp 140 9
imp 22 141
imp 142 9
imp 143 9
all 144
imp 145 9
imp 146 9
all 147
imp 148 9
+ 31 3
= 150 38
imp 151 9
all 152
imp 153 9
+ 13 5
= 155 31
imp 154 156
+ 38 3
= 158 31
imp 159 9
all 160
imp 161 9
= 5 0
imp 162 163
imp 164 9
imp 157 165
imp 166 9
+ 123 3
= 168 72
imp 169 9
all 170
imp 171 9
= 158 123
imp 172 173
+ 72 3
= 175 123
imp 176 9
all 177
imp 178 9
= 3 0
imp 179 180
imp 181 9
imp 174 182
imp 183 9
+ 123 38
* 185 3
= 5 186
imp 184 187
imp 167 188
imp 149 189
imp 102 190
all 191
all 192
all 193
all 194
all 195
all 196"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
= 169 341
imp 1087 89
all 1088
imp 1089 89
imp 1090 1035
all 1091
all 1092
* 112 112
s 1094
+ 1095 1
s 341
* 1097 5
s 1098
= 1096 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1094
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1093 1113
imp 1114 89
imp 1115 89
imp 357 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
all 1124
+ 225 1
= 1126 362
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
+ 225 127
* 1132 1
= 5 1133
hyp
= 17 1
= 0 1
* 1132 0
+ 362 225
* 1139 0
* 1139 1
= 1140 1141
= 1 5
+ 362 1
= 1144 225
imp 1145 89
all 1146
imp 1147 89
= 128 225
imp 1130 1149
imp 1148 191
imp 1151 89
imp 1150 1152
mp 1151 1135 1135
intro 1154
intro 1155
mp 1153 1135 1156
intro 1157
dne 1158
= 1144 5
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
= 8 362
imp 1165 89
all 1166
imp 1167 89
imp 1164 1168
spec 206 127 1135
spec 1169 225 1170
mp 1131 1171 1135
mp 1148 1159 1172
refl 1
law 1174
subst 1143 1 0 1173 1175
refl 1138
law 1177
subst 1142 0 1 1176 1178
= 1 1140
= 1140 1
+ 127 225
* 1182 0
mul0 1182
law 1184
* 1 0
= 1140 1186
+ 1 362
= 1144 1188
spec 15 225 1135
spec 1189 127 1190
subst 1187 1132 1182 1191 1178
subst 1181 1183 0 1185 1192
subst 1180 1138 0 1193 1178
subst 1137 1138 1133 1179 1194
= 113 127
imp 1196 89
all 1197
imp 1198 89
= 18 112
imp 1199 1200
= 5 0
imp 132 1202
imp 1203 89
imp 1201 1204
mp 1203 1135 1135
intro 1206
intro 1207
mp 1205 1135 1208
intro 1209
dne 1210
* 362 362
+ 1212 1
= 1213 112
imp 1214 89
all 1215
imp 1216 89
= 128 1212
imp 1218 89
all 1219
imp 1220 89
* 449 449
= 1126 1222
imp 1223 89
all 1224
imp 1225 89
+ 1222 1
= 1227 5
imp 1228 89
all 1229
imp 1230 89
= 1126 5
imp 1232 89
all 1233
imp 1234 89
imp 1231 1235
imp 1226 1236
= 1144 17
imp 1238 89
all 1239
imp 1240 89
imp 108 1163
imp 1241 1242
all 1243
* 225 225
spec 125 112 1135
spec 1244 1245 1246
spec 1237 17 1247
= 112 1245
= 127 1
imp 1250 1235
spec 110 112 1135
spec 1251 1245 1252
v n10
* 5 1254
s 1255
+ 1256 1
= 1257 368
imp 1258 89
all 1259
imp 1260 89
+ 373 1255
= 127 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1261 1267
imp 1268 89
imp 292 1269
imp 1090 1270
all 1271
all 1272
* 501 501
s 1274
+ 1275 1
= 1276 1099
imp 1277 89
all 1278
imp 1279 89
+ 1104 1274
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1273 1289
imp 1290 89
imp 1291 89
imp 357 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
+ 444 1
= 1301 1099
imp 1302 89
all 1303
imp 1304 89
+ 1104 362
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1273 1314
imp 1315 89
imp 1316 89
imp 357 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
v n11
* 5 1326
s 1327
+ 1328 1
= 1329 368
imp 1330 89
all 1331
imp 1332 89
+ 373 1327
= 127 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 292 1341
imp 1090 1342
all 1343
all 1344
s 449
+ 1346 1
= 1347 1099
imp 1348 89
all 1349
imp 1350 89
+ 1104 449
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1351 1357
imp 1358 89
imp 1359 89
imp 1345 1360
imp 1361 89
imp 1362 89
imp 357 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
= 386 1099
imp 1372 89
all 1373
imp 1374 89
+ 1104 112
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1375 1381
imp 1382 89
imp 1383 89
imp 1345 1384
imp 1385 89
imp 1386 89
imp 357 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 1250
imp 1371 1396
v n12
* 5 1398
s 1399
+ 1400 1
= 1401 368
imp 1402 89
all 1403
imp 1404 89
+ 373 1399
= 127 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 292 1413
imp 1090 1414
all 1415
all 1416
= 224 1099
imp 1418 89
all 1419
imp 1420 89
+ 1104 127
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 1417 1430
imp 1431 89
imp 1432 89
imp 357 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1417 1384
imp 1442 89
imp 1443 89
imp 357 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 104
imp 1441 1453
all 1454
v n13
* 5 1456
s 1457
+ 1458 1
= 1459 368
imp 1460 89
all 1461
imp 1462 89
+ 373 1457
= 127 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1463 1469
imp 1470 89
imp 292 1471
imp 500 1472
all 1473
all 1474
imp 1475 572
imp 1476 89
imp 1477 89
imp 357 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1475 536
imp 1487 89
imp 1488 89
imp 357 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 104
imp 1486 1498
all 1499
all 1500
spec 588 225 1135
spec 1501 341 1502
spec 1455 112 1503
spec 1397 1245 1504
mp 1325 1505 1135
spec 1124 225 1135
mp 1300 1506 1507
mp 1249 1253 1508
mp 1221 1248 1509
+ 1245 1
= 1511 112
imp 1512 89
all 1513
imp 1514 89
= 1213 1245
imp 1516 89
all 1517
imp 1518 89
= 1227 1212
imp 1520 89
all 1521
imp 1522 89
= 1213 5
imp 1524 89
all 1525
imp 1526 89
imp 1527 1231
imp 1523 1528
+ 1274 1
= 1530 17
imp 1531 89
all 1532
imp 1533 89
= 1530 5
imp 1535 89
all 1536
imp 1537 89
imp 108 1538
imp 1534 1539
all 1540
* 127 127
spec 125 1245 1135
spec 1541 1542 1543
spec 1529 17 1544
+ 449 1
= 1546 362
imp 1547 89
all 1548
imp 1549 89
= 1546 5
imp 1551 89
all 1552
imp 1553 89
* 362 5
= 1227 1555
imp 1556 89
all 1557
imp 1558 89
imp 1554 1559
imp 1550 1560
+ 501 1
= 1562 449
imp 1563 89
all 1564
imp 1565 89
* 501 17
+ 1567 1
* 449 5
= 1568 1569
imp 1570 89
all 1571
imp 1572 89
imp 108 1573
imp 1566 1574
all 1575
+ 939 1
= 1577 112
imp 1578 89
all 1579
imp 1580 89
* 939 17
+ 1582 1
= 1583 148
imp 1584 89
all 1585
imp 1586 89
imp 108 1587
imp 1581 1588
all 1589
all 1590
spec 157 225 1135
spec 1591 127 1592
spec 1576 225 1593
spec 1561 127 1594
mp 1148 1595 1172
mp 1148 1596 1172
mp 1519 1545 1597
= 1542 17
= 1245 1
imp 1600 1527
spec 110 1542 1135
spec 1601 17 1602
= 1 112
* 5 939
s 1605
+ 1606 1
= 1607 368
imp 1608 89
all 1609
imp 1610 89
+ 373 1605
= 127 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 292 1619
imp 1090 1620
all 1621
all 1622
s 1222
+ 1624 1
= 1625 1099
imp 1626 89
all 1627
imp 1628 89
+ 1104 1222
= 17 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1629 1635
imp 1636 89
imp 1637 89
imp 1623 1638
imp 1639 89
imp 1640 89
imp 357 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
+ 226 1
= 1650 1099
imp 1651 89
all 1652
imp 1653 89
+ 1104 225
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 1662 89
imp 1623 1663
imp 1664 89
imp 1665 89
imp 357 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1273 1384
imp 1675 89
imp 1676 89
imp 357 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
= 112 1
imp 1685 1686
imp 1325 1687
imp 1345 1430
imp 1689 89
imp 1690 89
imp 357 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1395 104
imp 1699 1700
all 1701
imp 500 1414
all 1703
all 1704
imp 1705 572
imp 1706 89
imp 1707 89
imp 357 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1705 536
imp 1717 89
imp 1718 89
imp 357 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 104
imp 1716 1728
all 1729
all 1730
spec 588 127 1135
spec 1731 341 1732
spec 1702 17 1733
spec 1688 1542 1734
mp 1674 1735 1135
spec 1124 127 1135
mp 1649 1736 1737
refl 17
law 1739
subst 1604 17 1542 1738 1740
mp 1599 1603 1741
mp 1515 1598 1742
mp 1217 1510 1743
mp 132 1211 1744
subst 1136 0 1133 1195 1745
mp 1134 1135 1746
intro 1747
+ 17 1133
= 18 1749
* 1139 5
+ 1 1751
= 42 1752
= 17 1751
imp 1753 1754
+ 1 112
= 1756 13
= 112 5
imp 1757 1758
all 1759
spec 46 5 1135
spec 1760 1133 1761
spec 1755 17 1762
+ 112 17
= 1764 1
+ 112 1751
= 1 1766
= 1766 1
+ 1542 1133
+ 1245 1751
= 1770 1
+ 128 127
* 1772 1
+ 1542 1773
+ 769 225
* 1775 5
+ 1245 1776
= 1777 1
* 128 128
* 769 769
= 1780 1
= 1 127
refl 112
law 1783
subst 1782 112 1245 1508 1784
* 1 1
= 1780 1786
mp 1150 1135 1135
intro 1788
intro 1789
mp 1153 1135 1790
intro 1791
dne 1792
mp 1130 1793 1135
refl 1779
law 1795
subst 1787 128 225 1794 1796
subst 1781 1245 112 1785 1797
* 1 127
+ 1799 1542
+ 1799 1800
+ 1786 1801
= 1 1780
+ 1 127
* 1804 1804
+ 5 225
* 1806 1806
= 1807 1
+ 1786 1799
+ 1809 1800
+ 653 1020
+ 1811 1
+ 1020 1
+ 653 1813
= 1812 1814
* 17 17
+ 1816 5
+ 1817 1
+ 1816 8
= 1818 1819
all 1820
spec 23 1786 1135
spec 1821 1799 1822
spec 1815 1800 1823
* 1 1804
* 127 1804
+ 1825 1826
* 5 1806
* 225 1806
+ 1828 1829
= 1830 1
+ 1809 1826
+ 1811 1829
= 1833 1812
= 1829 1
* 127 1
+ 1836 1542
* 225 5
+ 1838 1245
+ 1 1245
= 1839 1840
* 225 1
* 1 225
= 1842 1843
spec 66 127 1135
spec 1844 1 1845
refl 1837
law 1847
subst 1841 1836 1799 1846 1848
* 225 8
+ 1838 1842
= 1850 1851
* 362 8
* 362 1
+ 1555 1854
= 1853 1855
all 1856
spec 74 127 1135
spec 1857 1 1858
spec 1852 127 1859
subst 1835 1837 1800 1849 1860
refl 1832
law 1862
subst 1834 1826 1800 1861 1863
+ 1 1829
= 1830 1865
* 5 8
+ 653 59
= 1867 1868
spec 74 1 1135
spec 73 1 1870
spec 1869 127 1871
refl 1827
law 1873
subst 1866 1825 1809 1872 1874
subst 1831 1832 1810 1864 1875
* 1806 1
+ 59 1842
= 1877 1878
spec 80 1 1135
spec 79 127 1880
spec 1879 1804 1881
subst 1808 1827 1810 1876 1882
subst 1808 1810 1802 1824 1883
* 1804 128
* 1806 769
= 1886 1877
+ 1 225
= 1126 1888
spec 15 127 1135
spec 1889 1 1890
refl 1885
law 1892
subst 1887 128 1804 1891 1893
* 1 769
= 1780 1895
subst 1896 128 1804 1891 1796
subst 1781 1885 1805 1894 1897
subst 1781 1805 1802 1884 1898
subst 1803 1779 1802 1899 1796
+ 1799 1799
+ 1786 1901
+ 1542 1902
+ 1020 1020
+ 653 1904
+ 1245 1905
= 1906 1
+ 1542 1901
+ 1786 1908
+ 1245 1904
+ 653 1910
+ 653 1
= 1911 1912
= 1910 1
+ 1542 1799
+ 1799 1915
+ 1245 1020
+ 1020 1917
= 1918 1813
= 1511 1840
spec 15 1542 1135
spec 1920 1799 1921
refl 1916
law 1923
subst 1919 1915 1800 1922 1924
+ 1245 1813
+ 1020 1511
= 1926 1927
+ 1212 8
+ 5 1213
= 1929 1930
all 1931
spec 34 1542 1135
spec 1932 1799 1933
spec 1928 1799 1934
subst 1914 1916 1801 1925 1935
refl 1909
law 1937
subst 1913 1908 1801 1936 1938
+ 1245 1912
+ 653 1511
= 1940 1941
spec 1932 1786 1933
spec 1942 1901 1943
subst 1907 1909 1802 1939 1944
= 1777 1511
= 1776 1
+ 127 127
+ 1 1948
* 1949 1
+ 225 225
+ 5 1951
* 1952 5
= 1953 1
* 1948 1
+ 1786 1955
* 1951 5
+ 653 1957
= 1958 1912
= 1957 1
+ 1836 1836
+ 1838 1838
= 1962 1
+ 1799 1836
+ 1020 1838
= 1965 1813
refl 1964
law 1967
subst 1966 1836 1799 1846 1968
+ 1 1838
= 1962 1970
refl 1961
law 1972
subst 1971 1836 1799 1846 1973
subst 1963 1964 1901 1969 1974
* 1951 1
+ 1842 1842
= 1976 1977
+ 362 5
* 1979 1
+ 1854 59
= 1980 1981
all 1982
spec 80 127 1135
spec 1983 127 1984
spec 1978 1 1985
subst 1960 1961 1901 1975 1986
refl 1956
law 1988
subst 1959 1955 1901 1987 1989
* 1952 1
+ 59 1976
= 1991 1992
spec 79 1948 1880
spec 1993 1 1994
subst 1954 1956 1902 1990 1995
= 1776 64
= 1775 1
+ 1804 127
+ 1806 1
+ 5 1126
= 2000 2001
spec 23 1 1135
spec 22 127 2003
spec 2002 127 2004
= 1775 1888
refl 1772
law 2007
subst 2006 128 1804 1891 2008
subst 1998 1999 1949 2005 2009
refl 1773
law 2011
subst 1997 1772 1949 2010 2012
subst 1947 1950 1902 1996 2013
refl 1774
law 2015
subst 1946 1773 1902 2014 2016
subst 1778 1903 1802 1945 2017
subst 1778 1802 1779 1900 2018
subst 1778 1779 112 1798 2019
* 1888 5
+ 1245 2021
= 1770 2022
= 1 769
refl 128
law 2025
subst 2024 128 225 1794 2026
refl 1769
law 2028
subst 2023 225 128 2027 2029
subst 1771 1774 112 2020 2030
= 1766 1752
refl 1749
law 2033
subst 2032 17 1542 1738 2034
subst 1768 1769 112 2031 2035
subst 1767 1749 112 2036 2034
mp 1201 1135 1135
intro 2038
intro 2039
mp 1205 1135 2040
intro 2041
dne 2042
= 1749 112
spec 1197 1133 1135
mp 2044 2045 2036
intro 2046
mp 1199 2043 2047
subst 1765 112 1749 2037 2048
mp 1750 1763 2049
mp 1134 1135 2050
intro 2051
mp 1131 1748 2052
intro 2053
dne 2054
intro 2055
intro 2056
intro 2057
intro 2058
gen 2059
gen 2060
gen 2061
gen 2062
gen 2063
gen 2064
intro 2065
imp 1055 382
all 2067
all 2068
imp 2069 1074
imp 2070 89
imp 2071 89
imp 357 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 1090 382
all 2081
all 2082
* 112 127
s 2084
+ 2085 1
= 2086 1099
imp 2087 89
all 2088
imp 2089 89
+ 1104 2084
= 17 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 2098 89
imp 2083 2099
imp 2100 89
imp 2101 89
imp 357 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2080 2110
spec 1018 1 1135
spec 1017 51 2112
spec 2111 1 2113
spec 1085 1 1135
mp 1085 2114 2115
gen 2116
mp 1125 2066 2117
intro 2118
spec 56 1 1135
= 2086 1060
imp 2121 89
all 2122
imp 2123 89
+ 1065 2084
= 17 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2124 2130
imp 2131 89
imp 2132 89
imp 2069 2133
imp 2134 89
imp 2135 89
imp 357 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 410 2144
spec 1017 0 2112
spec 2145 51 2146
spec 1050 1 1135
mp 1050 2147 2148
subst 2080 55 1 2120 2149
gen 2150
mp 1086 2119 2151
intro 2152
= 51 350
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 348 2158
imp 2159 89
= 51 285
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 283 2165
imp 2166 89
* 5 127
s 2168
+ 2169 1
= 2170 368
imp 2171 89
all 2172
imp 2173 89
+ 373 2168
= 51 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2174 2180
imp 2181 89
imp 2167 2182
imp 361 2183
all 2184
all 2185
imp 2160 89
imp 2186 2187
imp 2188 89
imp 2189 89
imp 2160 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
spec 1048 51 1135
* 51 51
s 2197
= 342 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 51
= 51 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
* 168 51
s 2212
= 7 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 5
= 51 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
* 5 112
s 2227
+ 2228 1
* 366 51
s 2230
= 2229 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 2227
= 51 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
imp 2226 2244
imp 361 2245
all 2246
all 2247
imp 2211 89
imp 2248 2249
imp 2250 89
imp 2251 89
imp 2211 2252
imp 2253 89
spec 2193 51 1135
+ 341 0
= 2256 2198
spec 2200 0 1135
= 2256 1
+ 51 51
= 1 2198
= 2198 1
= 1 2260
= 2260 1
+ 51 0
s 2265
= 2266 193
add0 51
law 2268
refl 2266
law 2270
subst 2267 2265 51 2269 2271
addS 51 0
law 2273
subst 2264 2266 341 2272 2274
refl 2260
law 2276
subst 2263 2260 341 2275 2277
= 2198 193
spec 56 51 1135
refl 2198
law 2281
subst 2279 2197 51 2280 2282
subst 2262 341 2260 2278 2283
subst 2261 2198 2260 2284 2282
+ 2260 0
add0 2260
law 2287
+ 1 0
= 2256 2289
refl 2256
law 2291
subst 2290 341 2260 2278 2292
subst 2259 2286 2260 2288 2293
subst 2259 2260 2198 2285 2294
mp 2257 2258 2295
intro 2296
mp 2202 1135 2297
* 0 2198
+ 2299 51
= 51 2300
spec 2206 0 1135
= 1 2300
= 2300 1
+ 0 51
spec 3 51 1135
+ 1 51
= 2300 2307
= 2299 1
* 0 2260
spec 49 2260 1135
= 2299 48
refl 2299
law 2313
subst 2312 2198 2260 2284 2314
subst 2309 2310 0 2311 2315
refl 2300
law 2317
subst 2308 2299 0 2316 2318
subst 2304 2305 51 2306 2319
subst 2303 2300 51 2320 2318
mp 2301 2302 2321
intro 2322
mp 2208 2298 2323
intro 2324
mp 2211 1135 2325
= 169 17
imp 2327 89
all 2328
imp 2329 89
spec 181 5 1135
= 2 17
imp 2332 89
all 2333
imp 2334 89
= 386 0
imp 2336 89
all 2337
imp 2338 89
= 386 5
imp 2340 89
all 2341
imp 2342 89
imp 97 2343
imp 2339 2344
= 224 17
imp 2346 89
all 2347
imp 2348 89
= 224 5
imp 2350 89
all 2351
imp 2352 89
imp 108 2353
imp 2349 2354
all 2355
spec 125 6 1135
spec 2356 0 2357
spec 2345 5 2358
mp 361 2359 1135
spec 97 5 1135
mp 2335 2360 2361
mp 2330 2331 2362
intro 2363
dne 2364
intro 2365
intro 2366
gen 2367
gen 2368
mp 2248 1135 2369
mp 2211 2370 2325
intro 2371
mp 2251 2326 2372
intro 2373
mp 2254 2255 2374
intro 2375
mp 2195 2196 2376
intro 2377
gen 2378
mp 1051 2153 2379
intro 2380
= 169 1346
imp 2382 89
all 2383
imp 2384 89
imp 2385 517
all 2386
all 2387
* 127 362
s 2389
+ 2390 1
s 226
* 2392 5
s 2393
= 2391 2394
imp 2395 89
all 2396
imp 2397 89
* 1 2394
+ 2399 2389
= 17 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2398 2405
imp 2406 89
imp 2407 89
imp 2388 2408
imp 2409 89
imp 2410 89
imp 357 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
s 501
= 169 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 1620
all 2425
all 2426
* 225 449
s 2428
+ 2429 1
s 444
* 2431 5
s 2432
= 2430 2433
imp 2434 89
all 2435
imp 2436 89
* 1 2433
+ 2438 2428
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2437 2444
imp 2445 89
imp 2446 89
imp 2427 2447
imp 2448 89
imp 2449 89
imp 357 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
= 7 690
imp 2459 89
all 2460
imp 2461 89
* 1 690
+ 2463 5
= 362 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 292
imp 2424 2472
all 2473
all 2474
imp 2475 89
imp 2446 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
s 1346
* 2484 5
s 2485
= 386 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 112
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
s 939
= 169 2500
imp 2501 89
all 2502
imp 2503 89
imp 820 292
imp 2504 2505
all 2506
all 2507
imp 2508 89
imp 2499 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
* 17 127
= 939 908
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 906 2523
imp 2524 89
imp 2525 292
imp 900 2526
all 2527
all 2528
imp 2529 89
imp 896 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
all 2538
all 2539
spec 931 5 1135
spec 2540 1 2541
spec 929 246 2542
spec 2517 2518 2543
imp 2504 1270
all 2545
all 2546
* 362 501
s 2548
+ 2549 1
= 2550 2486
imp 2551 89
all 2552
imp 2553 89
+ 2491 2548
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 2547 2563
imp 2564 89
imp 2565 89
imp 357 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
s 1254
= 169 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 1342
all 2580
all 2581
* 449 939
s 2583
+ 2584 1
s 2420
* 2586 5
s 2587
= 2585 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 2583
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
imp 2582 2602
imp 2603 89
imp 2604 89
imp 357 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 112 350
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 348 2618
imp 2619 89
= 225 285
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 283 2625
imp 2626 89
= 225 1262
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 1261 2632
imp 2633 89
imp 2627 2634
imp 2504 2635
all 2636
all 2637
= 112 2555
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2554 2643
imp 2644 89
imp 2645 89
imp 2638 2646
imp 2647 89
imp 2648 89
imp 2620 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
spec 2611 5 1135
spec 2652 1 1135
* 51 112
s 2657
= 342 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 51
= 127 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
= 415 444
imp 2672 89
all 2673
imp 2674 89
= 415 1346
imp 2676 89
all 2677
imp 2678 89
* 51 127
s 2680
= 7 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 5
= 225 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
* 51 17
s 2695
= 7 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 5
= 112 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
imp 2694 2709
imp 2679 2710
spec 2474 0 1135
spec 2711 51 2712
spec 419 225 1135
mp 2675 2713 2714
mp 2671 2715 1135
mp 357 1135 2716
= 5 449
imp 2718 89
= 169 501
imp 2720 89
all 2721
imp 2722 89
* 366 225
s 2724
= 1607 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 1605
= 362 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
+ 366 1
= 2739 2420
imp 2740 89
all 2741
imp 2742 89
s 246
+ 2744 1
= 2745 2500
imp 2746 89
all 2747
imp 2748 89
* 2744 362
s 2750
= 7 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 5
= 449 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
* 2744 127
s 2765
= 7 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 5
= 225 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
imp 2764 2779
imp 2749 2780
* 1 501
imp 915 2471
imp 2579 2783
all 2784
spec 2785 6 1135
spec 2781 2782 2786
= 2745 6
imp 2788 89
all 2789
imp 2790 89
imp 2343 2791
spec 175 6 1135
spec 2792 449 2793
mp 2723 2794 1135
mp 2743 2787 2795
= 386 939
imp 2797 89
all 2798
imp 2799 89
* 246 362
s 2801
= 7 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 5
= 449 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
= 1257 2751
imp 2816 89
all 2817
imp 2818 89
+ 2756 1255
= 449 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
imp 2815 2827
imp 2800 2828
= 169 1254
imp 2830 89
all 2831
imp 2832 89
* 366 449
s 2834
= 1329 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 1327
= 501 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 915 2848
imp 2833 2849
all 2850
spec 2851 5 1135
spec 2829 1 2852
mp 2723 2853 1135
all 2785
s 1326
= 169 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 949
all 2861
all 2862
= 386 2500
imp 2864 89
all 2865
imp 2866 89
imp 333 2815
imp 2867 2868
imp 2863 2869
s 1398
= 169 2871
imp 2872 89
all 2873
imp 2874 89
* 168 939
s 2876
= 7 2877
imp 2878 89
all 2879
imp 2880 89
* 1 2877
+ 2882 5
= 1254 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
imp 2890 915
imp 2875 2891
all 2892
all 2893
imp 2471 915
imp 2579 2895
imp 2894 2896
all 2897
* 168 1254
s 2899
= 7 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 5
= 1326 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
imp 2913 948
imp 805 2914
all 2915
all 2916
imp 820 948
imp 956 2918
imp 2917 2919
all 2920
all 2921
* 168 1326
s 2923
= 7 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 5
= 1398 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
= 1254 813
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 811 2942
imp 2943 89
imp 2937 2944
imp 805 2945
all 2946
all 2947
= 501 861
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 859 2953
imp 2954 89
imp 2955 2890
imp 956 2956
imp 2948 2957
all 2958
all 2959
all 2960
* 168 1398
s 2962
= 7 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 5
= 1456 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
imp 2976 820
imp 805 2977
all 2978
all 2979
imp 963 2913
imp 956 2981
imp 2980 2982
all 2983
all 2984
all 2985
all 2986
v n14
= 2988 941
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 938 2993
imp 2994 89
imp 2995 820
imp 805 2996
all 2997
all 2998
= 1398 813
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 811 3004
imp 3005 89
imp 963 3006
imp 956 3007
imp 2999 3008
all 3009
all 3010
all 3011
all 3012
all 3013
spec 972 225 1135
spec 3014 127 3015
spec 2987 112 3016
spec 2961 17 3017
spec 2922 1346 3018
spec 2898 5 3019
spec 2870 1 3020
mp 2855 3021 1135
mp 2424 3022 1135
mp 292 3023 1135
mp 2471 2854 3024
mp 2738 2796 3025
intro 3026
= 25 501
imp 3028 89
all 3029
imp 3030 89
imp 1136 89
imp 3032 2343
imp 121 3033
spec 210 5 1135
spec 3034 449 3035
= 386 6
imp 3037 89
all 3038
imp 3039 89
imp 3040 121
spec 620 5 1135
spec 3041 449 3042
mp 2424 3043 1135
mp 3031 3036 3044
mp 2719 3045 1135
mp 2723 3027 3046
mp 1619 1135 3047
intro 3048
* 17 1254
s 3050
+ 3051 1
s 6
* 3053 127
s 3054
= 3052 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 3050
= 225 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
= 1 17
refl 5
law 3070
subst 3069 5 449 1135 3071
s 2500
* 3073 127
s 3074
= 1257 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 1255
= 225 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
* 2420 112
s 3089
= 7 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 5
= 127 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
= 1347 3090
imp 3104 89
all 3105
imp 3106 89
+ 3095 449
= 127 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
+ 2420 1
* 2500 127
s 3117
= 3116 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 501
= 225 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
= 7 3118
imp 3132 89
all 3133
imp 3134 89
+ 3123 5
= 225 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3135 3141
imp 3142 89
= 449 1
imp 3143 3144
imp 3131 3145
* 2575 225
s 3147
= 169 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 17
= 362 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
= 7 3148
imp 3162 89
all 3163
imp 3164 89
+ 3153 5
= 362 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
imp 3173 104
imp 3161 3174
all 3175
= 169 2802
imp 3177 89
all 3178
imp 3179 89
+ 2807 17
= 449 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3180 3186
imp 3187 89
imp 2815 104
imp 3188 3189
all 3190
all 3191
= 501 314
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 312 3197
imp 3198 89
= 501 326
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 325 3204
imp 3205 89
imp 3206 104
imp 3199 3207
all 3208
all 3209
all 3210
spec 339 112 1135
spec 3211 17 3212
spec 3192 449 3213
spec 3176 362 3214
spec 3146 1 3215
* 2420 225
s 3217
= 1347 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 449
= 362 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
= 3116 2420
imp 3232 89
all 3233
imp 3234 89
+ 2500 1
= 3236 2500
imp 3237 89
all 3238
imp 3239 89
* 2500 362
s 3241
= 7 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 5
= 449 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 3143
imp 3240 3256
spec 2785 449 1135
spec 3257 362 3258
spec 92 1346 1135
mp 3235 3259 3260
mp 3231 3261 1135
mp 3115 3216 3262
= 169 734
imp 3264 89
all 3265
imp 3266 89
* 1 734
+ 3268 17
= 225 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
subst 3276 5 449 1135 1135
mp 3103 3263 3277
subst 3088 362 1 3278 1135
subst 3068 449 5 3072 3279
mp 1619 1135 3280
intro 3281
mp 2719 3049 3282
intro 3283
dne 3284
intro 3285
intro 3286
gen 3287
gen 3288
mp 2427 1135 3289
mp 2446 3290 1135
intro 3291
mp 2449 2717 3292
intro 3293
mp 2452 2656 3294
intro 3295
mp 2654 2655 3296
intro 3297
intro 3298
mp 2475 1135 1135
intro 3300
intro 3301
mp 2477 1135 3302
intro 3303
dne 3304
mp 2475 3299 3305
intro 3306
mp 2446 1135 1135
intro 3308
intro 3309
mp 2477 1135 3310
intro 3311
dne 3312
mp 2446 3307 3313
intro 3314
mp 2478 3315 1135
mp 2613 1135 3316
intro 3317
gen 3318
mp 2480 1135 3319
intro 3320
dne 3321
mp 2574 1135 3322
intro 3323
gen 3324
mp 2483 2544 3325
intro 3326
dne 3327
intro 3328
mp 896 1135 1135
intro 3330
intro 3331
mp 978 1135 3332
intro 3333
dne 3334
mp 896 3329 3335
intro 3336
mp 976 1135 1135
intro 3338
intro 3339
mp 978 1135 3340
intro 3341
dne 3342
mp 976 3337 3343
intro 3344
mp 979 1135 1135
intro 3346
intro 3347
mp 981 1135 3348
intro 3349
dne 3350
mp 979 3345 3351
intro 3352
mp 357 1135 1135
intro 3354
intro 3355
mp 981 1135 3356
intro 3357
dne 3358
mp 357 3353 3359
intro 3360
mp 982 3361 1135
mp 2458 1135 3362
intro 3363
gen 3364
mp 984 1135 3365
intro 3366
dne 3367
mp 2419 1135 3368
intro 3369
gen 3370
mp 987 1135 3371
intro 3372
dne 3373
intro 3374
gen 3375
gen 3376
gen 3377
mp 1019 2381 3378
intro 3379
* 246 449
s 3381
= 7 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 5
= 501 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
imp 3395 89
all 3396
imp 948 89
all 3398
imp 3399 89
= 1254 285
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 283 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
all 3410
spec 442 362 1135
spec 3411 225 3412
spec 3400 5 3413
= 169 3382
imp 3415 89
all 3416
imp 3417 89
+ 3387 17
= 501 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
* 223 501
s 3427
= 7 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 5
= 939 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
= 169 693
imp 3442 89
all 3443
imp 3444 89
* 1 693
+ 3446 17
= 362 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3445 3452
imp 3453 89
= 7 693
imp 3455 89
all 3456
imp 3457 89
+ 3446 5
= 362 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
* 223 362
s 3467
= 169 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 17
= 449 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
= 7 3468
imp 3482 89
all 3483
imp 3484 89
+ 3473 5
= 449 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3485 3491
imp 3492 89
imp 3493 104
imp 3481 3494
* 226 449
s 3496
= 169 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 17
= 501 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
= 7 3497
imp 3511 89
all 3512
imp 3513 89
+ 3502 5
= 501 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3514 3520
imp 3521 89
imp 3522 104
imp 3510 3523
all 3524
* 246 501
s 3526
= 169 3527
imp 3528 89
all 3529
imp 3530 89
* 1 3527
+ 3532 17
= 939 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
= 7 3527
imp 3541 89
all 3542
imp 3543 89
+ 3532 5
= 939 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 104
imp 3540 3553
all 3554
all 3555
= 1254 314
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 312 3561
imp 3562 89
= 1254 326
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 325 3568
imp 3569 89
imp 3570 104
imp 3563 3571
all 3572
all 3573
all 3574
spec 339 225 1135
spec 3575 127 3576
spec 3556 17 3577
spec 3525 1 3578
spec 3495 5 3579
= 386 127
imp 3581 89
all 3582
imp 3583 89
= 224 225
imp 3585 89
all 3586
imp 3587 89
imp 3441 3493
imp 3588 3589
imp 900 2891
all 3591
spec 3592 17 1135
spec 3590 1 3593
mp 3584 3594 1135
mp 3395 3595 1135
mp 3466 3580 3596
mp 3454 3597 1135
subst 3441 1 5 3598 1135
mp 3426 1135 3599
intro 3600
gen 3601
mp 3397 3414 3602
intro 3603
dne 3604
intro 3605
intro 3606
intro 3607
gen 3608
gen 3609
gen 3610
gen 3611
gen 3612
gen 3613
gen 3614
mp 973 3380 3615
intro 3616
imp 677 636
imp 597 3618
all 3619
+ 225 17
+ 3621 1
= 3622 5
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 89
imp 597 3630
imp 3631 89
imp 3632 89
all 3633
+ 362 112
+ 3635 1
= 3636 5
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 639 3641
imp 3642 89
imp 3643 89
imp 597 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
spec 649 113 1135
spec 3649 5 3650
imp 948 292
imp 500 3652
all 3653
all 3654
imp 3655 89
imp 571 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 915 868
imp 900 3665
all 3666
all 3667
imp 3668 89
all 3669
= 8 225
imp 3671 89
all 3672
imp 3673 89
imp 3674 636
imp 597 3675
all 3676
imp 948 868
imp 500 3678
all 3679
all 3680
imp 3681 89
all 3682
imp 3683 89
imp 1163 3684
imp 3677 3685
imp 597 3686
imp 2890 868
imp 805 3688
all 3689
all 3690
imp 3691 89
all 3692
imp 3693 89
imp 1554 3694
imp 639 3695
imp 597 3696
all 3697
= 1562 5
imp 3699 89
all 3700
imp 3701 89
= 1326 813
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 811 3707
imp 3708 89
imp 3709 868
imp 805 3710
all 3711
all 3712
imp 3713 89
all 3714
imp 3715 89
imp 3702 3716
imp 639 3717
imp 597 3718
all 3719
all 3720
spec 881 127 1135
spec 3721 112 3722
spec 3698 17 3723
spec 3687 1 3724
mp 597 3725 1135
mp 3620 3726 1135
= 1126 3621
imp 3728 89
all 3729
imp 3730 89
= 1144 3635
imp 3732 89
all 3733
imp 3734 89
imp 3640 1163
imp 3735 3736
= 1546 17
imp 3738 89
all 3739
imp 3740 89
imp 108 1554
imp 3741 3742
all 3743
+ 127 5
spec 125 127 1135
spec 3744 3745 3746
spec 3737 1 3747
= 3745 3745
spec 3729 5 1135
refl 3745
law 3751
mp 3749 3750 3752
intro 3753
mp 3731 3748 3754
mp 3626 3755 1135
mp 1235 3727 3756
* 444 5
s 3758
= 1650 3759
imp 3760 89
all 3761
imp 3762 89
* 1 3759
+ 3764 225
= 17 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3763 3770
imp 3771 89
imp 2890 292
imp 2723 3773
all 3774
all 3775
imp 3776 89
imp 3772 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
* 226 112
s 3786
= 224 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 127
= 5 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
= 127 2464
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 2462 3805
imp 3806 89
= 112 2464
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 2462 3812
imp 3813 89
imp 3807 3814
imp 500 3815
all 3816
all 3817
imp 3818 89
imp 3800 3819
imp 3820 89
imp 3821 89
all 3822
imp 3674 725
imp 597 3824
all 3825
imp 1168 791
imp 597 3827
all 3828
* 444 127
s 3830
= 169 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 17
= 5 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
= 225 813
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 811 3849
imp 3850 89
imp 3851 827
imp 2723 3852
all 3853
all 3854
imp 3855 89
imp 3844 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 632 3861
imp 3829 3862
imp 787 3863
imp 632 681
imp 597 3865
all 3866
= 5 3447
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3445 3872
imp 3873 89
= 362 908
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 906 3879
imp 3880 89
= 112 908
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 906 3886
imp 3887 89
imp 3881 3888
imp 805 3889
all 3890
all 3891
imp 3892 89
imp 3874 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 677 3898
imp 3867 3899
imp 673 3900
all 3901
spec 843 1 1135
spec 842 5 3903
spec 3902 112 3904
spec 3864 17 3905
mp 593 3906 1135
mp 3826 3907 1135
= 3636 17
imp 3909 89
all 3910
imp 3911 89
= 113 3635
imp 3913 89
all 3914
imp 3915 89
+ 449 127
= 128 3917
imp 3918 89
all 3919
imp 3920 89
+ 3917 1
= 3922 5
imp 3923 89
all 3924
imp 3925 89
imp 3926 853
imp 3921 3927
= 1126 17
imp 3929 89
all 3930
imp 3931 89
imp 108 1235
imp 3932 3933
all 3934
spec 125 17 1135
spec 3935 3621 3936
spec 3928 5 3937
+ 17 225
= 3939 3621
spec 3914 225 1135
= 113 1756
spec 15 17 1135
spec 3942 225 3943
mp 3940 3941 3944
intro 3945
mp 3916 3938 3946
mp 3912 3947 1135
mp 117 3908 3948
* 1346 5
s 3950
= 1301 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 362
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
= 169 939
imp 3965 89
all 3966
imp 3967 89
imp 2913 292
imp 3968 3969
all 3970
all 3971
imp 3972 89
imp 3964 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
spec 3979 1 1135
imp 948 3814
imp 500 3983
all 3984
all 3985
imp 3986 89
imp 3800 3987
imp 3988 89
spec 3780 17 1135
mp 3800 1135 1135
= 386 501
imp 3992 89
all 3993
imp 3994 89
= 225 2808
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 2806 4000
imp 4001 89
= 127 2808
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 2806 4007
imp 4008 89
imp 4002 4009
imp 3995 4010
= 225 908
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 906 4016
imp 4017 89
imp 3881 4018
imp 3968 4019
all 4020
spec 4021 5 1135
spec 4011 1 4022
mp 500 4023 1135
* 246 939
s 4025
= 7 4026
imp 4027 89
all 4028
imp 4029 89
* 1 4026
+ 4031 5
= 1254 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 4030 4037
imp 4038 89
imp 4039 4002
imp 3995 4040
imp 2913 3881
imp 3968 4042
all 4043
spec 4044 5 1135
spec 4041 1 4045
mp 500 4046 1135
mp 948 4047 1135
mp 3807 4024 4048
intro 4049
intro 4050
gen 4051
gen 4052
mp 3986 3991 4053
intro 4054
mp 3989 3990 4055
intro 4056
mp 3782 3982 4057
intro 4058
intro 4059
mp 3818 1135 1135
intro 4061
intro 4062
mp 3820 1135 4063
intro 4064
dne 4065
mp 3818 4060 4066
intro 4067
intro 3991
intro 4069
mp 3820 1135 4070
intro 4071
dne 4072
mp 3800 4068 4073
intro 4074
mp 3821 4075 1135
mp 3981 1135 4076
intro 4077
gen 4078
mp 3823 3949 4079
intro 4080
dne 4081
mp 3785 1135 4082
intro 4083
gen 4084
mp 3670 3757 4085
intro 4086
dne 4087
intro 4088
mp 3626 1135 1135
intro 4090
intro 4091
mp 3628 1135 4092
intro 4093
dne 4094
mp 3626 4089 4095
intro 4096
mp 3620 1135 1135
intro 4098
intro 4099
mp 3628 1135 4100
intro 4101
dne 4102
mp 3620 4097 4103
intro 4104
mp 3629 1135 1135
intro 4106
intro 4107
mp 3631 1135 4108
intro 4109
dne 4110
mp 3629 4105 4111
intro 4112
mp 597 1135 1135
intro 4114
intro 4115
mp 3631 1135 4116
intro 4117
dne 4118
mp 597 4113 4119
intro 4120
mp 3632 4121 1135
mp 3664 1135 4122
intro 4123
gen 4124
mp 3634 3651 4125
intro 4126
dne 4127
gen 4128
gen 4129
gen 4130
gen 4131
mp 932 3617 4132
intro 4133
= 169 127
imp 4135 89
all 4136
imp 4137 89
imp 915 3814
imp 4138 4139
all 4140
all 4141
imp 4142 89
all 4143
imp 4144 89
imp 632 4145
all 4146
= 25 17
imp 4148 89
all 4149
imp 4150 89
spec 4146 5 1135
spec 92 5 1135
mp 4151 4152 4153
intro 4154
= 169 223
imp 4156 89
all 4157
imp 4158 89
imp 4159 4139
all 4160
all 4161
imp 4162 89
all 4163
imp 4164 89
imp 732 4165
imp 4146 4166
all 4167
imp 361 869
all 4169
all 4170
imp 4171 89
all 4172
imp 4173 89
imp 2335 4174
ind 4146
= 0 285
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 283 4181
imp 4182 89
imp 2471 4183
imp 361 4184
all 4185
all 4186
spec 4172 0 1135
mp 4187 4188 2369
intro 4189
intro 4190
mp 4175 4176 4191
mp 632 1135 1135
= 169 226
imp 4194 89
all 4195
imp 4196 89
imp 948 827
imp 4197 4198
all 4199
all 4200
imp 4201 89
all 4202
imp 4203 89
imp 2815 89
all 4205
imp 915 89
all 4207
imp 4208 89
= 939 285
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 283 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
all 4219
spec 442 225 1135
spec 4220 127 4221
spec 4209 5 4222
imp 2890 3888
imp 448 4224
all 4225
all 4226
imp 4227 89
all 4228
imp 4229 89
* 223 225
s 4231
= 169 4232
imp 4233 89
all 4234
imp 4235 89
* 1 4232
+ 4237 17
= 5 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4236 4243
imp 4244 89
imp 4018 3888
imp 900 4246
all 4247
all 4248
imp 4249 89
imp 4245 4250
imp 4251 89
imp 4252 89
all 4253
= 415 225
imp 4255 89
all 4256
imp 4257 89
= 59 362
imp 4259 89
all 4260
imp 4261 89
imp 3674 4262
imp 597 4263
all 4264
* 226 362
s 4266
= 169 4267
imp 4268 89
all 4269
imp 4270 89
* 1 4267
+ 4272 17
= 5 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4271 4278
imp 4279 89
= 362 941
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 938 4285
imp 4286 89
= 112 941
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 938 4292
imp 4293 89
imp 4287 4294
imp 500 4295
all 4296
all 4297
imp 4298 89
imp 4280 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 3674 4304
imp 4265 4305
imp 4258 4306
= 415 362
imp 4308 89
all 4309
imp 4310 89
= 59 449
imp 4312 89
all 4313
imp 4314 89
imp 632 4315
imp 597 4316
all 4317
= 5 3419
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 3418 4323
imp 4324 89
= 449 2883
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 2881 4330
imp 4331 89
= 112 2883
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 2881 4337
imp 4338 89
imp 4332 4339
imp 805 4340
all 4341
all 4342
imp 4343 89
imp 4325 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 1168 4349
imp 4318 4350
imp 4311 4351
all 4352
= 501 813
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 811 4358
imp 4359 89
imp 4360 827
imp 805 4361
all 4362
all 4363
imp 4364 89
imp 801 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 632 4370
imp 794 4371
imp 787 4372
all 4373
all 4374
spec 843 5 1135
spec 4375 112 4376
spec 4353 17 4377
spec 4307 1 4378
mp 673 4379 1135
= 8 449
imp 4381 89
all 4382
imp 4383 89
imp 4384 4262
imp 597 4385
spec 4386 1 1135
mp 597 4387 1135
= 128 362
imp 4389 89
all 4390
imp 4391 89
= 25 225
imp 4393 89
all 4394
imp 4395 89
imp 1235 108
imp 4396 4397
spec 125 1 1135
spec 124 112 4399
spec 4398 225 4400
mp 677 4401 1135
mp 4392 4402 1135
mp 1168 4388 4403
intro 4404
intro 4405
gen 4406
mp 684 4380 4407
= 1546 127
imp 4409 89
all 4410
imp 4411 89
imp 3702 108
imp 3031 4413
spec 124 362 4399
spec 4414 112 4415
* 223 449
s 4417
= 7 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 5
= 501 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
= 8 501
imp 4432 89
all 4433
imp 4434 89
imp 4431 4435
= 8 939
imp 4437 89
all 4438
imp 4439 89
imp 948 4440
all 4441
= 8 1254
imp 4443 89
all 4444
imp 4445 89
imp 3407 4446
all 4447
all 4448
spec 848 362 1135
spec 4449 225 4450
spec 4442 17 4451
spec 4436 1 4452
mp 2815 4453 1135
mp 4384 4416 4454
mp 4412 4455 1135
mp 677 4408 4456
imp 2913 4294
imp 2385 4458
all 4459
all 4460
imp 4461 89
all 4462
imp 4463 89
spec 4462 1 1135
= 5 225
imp 4466 89
= 386 449
imp 4468 89
all 4469
imp 4470 89
= 362 3545
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 3544 4476
imp 4477 89
= 127 3545
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 3544 4483
imp 4484 89
imp 4478 4485
imp 4471 4486
= 225 2883
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 2881 4492
imp 4493 89
imp 4332 4494
imp 2723 4495
all 4496
spec 4497 5 1135
spec 4487 1 4498
mp 900 4499 1135
* 246 1254
s 4501
= 7 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 5
= 1326 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
imp 4515 4478
imp 4471 4516
imp 2937 4332
imp 2723 4518
all 4519
spec 4520 5 1135
spec 4517 1 4521
mp 900 4522 1135
mp 2890 4523 1135
mp 4018 4500 4524
intro 4525
= 25 362
imp 4527 89
all 4528
imp 4529 89
spec 3034 225 3035
spec 3041 225 3042
mp 448 4532 1135
mp 4530 4531 4533
mp 4467 4534 1135
mp 900 4526 4535
mp 3888 1135 4536
intro 4537
* 6 501
s 4539
= 169 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 17
= 127 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
subst 3069 5 225 1135 3071
* 444 939
s 4555
= 7 4556
imp 4557 89
all 4558
imp 4559 89
* 1 4556
+ 4561 5
= 1254 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4560 4567
imp 4568 89
* 1346 501
s 4570
= 7 4571
imp 4572 89
all 4573
imp 4574 89
* 1 4571
+ 4576 5
= 127 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4575 4582
imp 4583 89
= 224 4556
imp 4585 89
all 4586
imp 4587 89
+ 4561 127
= 1254 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4588 4594
imp 4595 89
* 1346 1254
s 4597
= 1650 4598
imp 4599 89
all 4600
imp 4601 89
* 1 4598
+ 4603 225
= 1326 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
= 7 4598
imp 4612 89
all 4613
imp 4614 89
+ 4603 5
= 1326 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4615 4621
imp 4622 89
imp 4623 1250
imp 4611 4624
* 2420 1326
s 4626
= 169 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 17
= 1398 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
= 7 4627
imp 4641 89
all 4642
imp 4643 89
+ 4632 5
= 1398 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4644 4650
imp 4651 89
imp 4652 104
imp 4640 4653
all 4654
* 246 1398
s 4656
= 169 4657
imp 4658 89
all 4659
imp 4660 89
* 1 4657
+ 4662 17
= 1456 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4661 4668
imp 4669 89
= 7 4657
imp 4671 89
all 4672
imp 4673 89
+ 4662 5
= 1456 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
imp 4682 104
imp 4670 4683
all 4684
all 4685
= 2988 314
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 312 4691
imp 4692 89
= 2988 326
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 325 4698
imp 4699 89
imp 4700 104
imp 4693 4701
all 4702
all 4703
all 4704
spec 339 939 1135
spec 4705 501 4706
spec 4686 225 4707
spec 4655 112 4708
spec 4625 1 4709
mp 4596 4710 1135
mp 4569 4711 1135
subst 4584 112 1 4712 1135
intro 4713
* 6 1254
s 4715
= 169 4716
imp 4717 89
all 4718
imp 4719 89
* 1 4716
+ 4721 17
= 1326 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4720 4727
imp 4728 89
= 1 362
refl 225
law 4731
subst 4730 225 5 4554 4732
subst 4729 5 225 4733 1135
mp 4569 4714 4734
subst 4553 225 5 4554 4735
mp 3888 1135 4736
intro 4737
mp 4467 4538 4738
intro 4739
dne 4740
intro 4741
intro 4742
gen 4743
gen 4744
mp 4227 4465 4745
intro 4746
intro 4747
mp 4249 1135 1135
intro 4749
intro 4750
mp 4251 1135 4751
intro 4752
dne 4753
mp 4249 4748 4754
intro 4755
mp 4245 1135 1135
intro 4757
intro 4758
mp 4251 1135 4759
intro 4760
dne 4761
mp 4245 4756 4762
intro 4763
mp 4252 4764 1135
mp 4464 1135 4765
intro 4766
gen 4767
mp 4254 4457 4768
intro 4769
dne 4770
mp 4230 1135 4771
intro 4772
gen 4773
mp 4206 4223 4774
intro 4775
dne 4776
mp 4204 1135 4777
intro 4778
gen 4779
mp 4144 4193 4780
intro 4781
dne 4782
intro 4783
= 25 168
imp 4785 89
all 4786
imp 4787 89
imp 186 108
imp 4788 4789
spec 124 193 4399
spec 4790 17 4791
spec 102 1 1135
mp 102 4792 4793
mp 732 4794 1135
mp 632 4784 4795
intro 4796
intro 4797
gen 4798
mp 4168 4192 4799
mp 4147 4155 4800
intro 4801
intro 4802
intro 4803
gen 4804
gen 4805
gen 4806
gen 4807
mp 882 4134 4808
intro 4809
mp 289 1135 1135
intro 4811
intro 4812
mp 291 1135 4813
intro 4814
dne 4815
+ 5 284
= 4817 127
spec 4394 284 1135
* 5 308
+ 17 4820
= 4821 1
= 1 225
refl 127
law 4824
subst 4823 127 285 1135 4825
= 25 42
spec 15 5 1135
spec 4827 284 4828
subst 4822 285 127 4826 4829
mp 4818 4819 4830
intro 4831
mp 4396 1135 4832
intro 4833
gen 4834
mp 288 4816 4835
intro 4836
dne 4837
intro 4838
gen 4839
gen 4840
gen 4841
gen 4842
mp 849 4810 4843
intro 4844
= 7 127
imp 4846 89
all 4847
imp 4848 89
* 6 225
s 4850
* 4851 1
* 4232 17
s 4853
= 4852 4854
imp 4855 89
all 4856
imp 4857 89
imp 4849 4858
all 4859
imp 4860 89
all 4861
imp 204 681
imp 597 4863
all 4864
* 6 362
s 4866
* 4867 1
* 2802 17
s 4869
= 4868 4870
imp 4871 89
all 4872
imp 4873 89
imp 732 4874
all 4875
imp 4876 89
all 4877
imp 4878 89
imp 4865 4879
imp 673 4880
spec 749 17 1135
spec 4881 5 4882
mp 787 4883 1135
mp 794 4884 1135
= 386 4232
imp 4886 89
all 4887
imp 4888 89
+ 4237 112
= 5 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 915 3888
imp 900 4898
all 4899
all 4900
imp 4901 89
imp 4897 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
* 308 5
s 4908
* 307 225
+ 4910 17
* 4909 4911
+ 225 4912
= 4913 314
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 312 4918
imp 4919 89
* 4267 112
s 4921
* 4266 449
+ 4923 127
* 4922 4924
+ 449 4925
= 4926 813
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 811 4931
imp 4932 89
imp 820 4933
imp 805 4934
all 4935
all 4936
imp 4937 89
imp 4920 4938
imp 4939 89
s 293
* 278 127
+ 4942 5
* 4941 4943
+ 127 4944
spec 4905 4945 1135
= 25 307
imp 4947 89
all 4948
imp 4949 89
imp 121 3040
spec 175 5 1135
spec 4951 278 4952
= 128 307
imp 4954 89
all 4955
imp 4956 89
= 25 127
imp 4958 89
all 4959
imp 4960 89
= 113 225
imp 4962 89
all 4963
imp 4964 89
imp 1235 121
imp 4965 4966
= 128 17
imp 4968 89
all 4969
imp 4970 89
imp 108 853
imp 4971 4972
all 4973
spec 125 5 1135
spec 4974 112 4975
spec 4967 278 4976
mp 4961 4977 1135
+ 2680 1
= 4979 307
imp 4980 89
all 4981
imp 4982 89
= 128 2680
imp 4984 89
all 4985
imp 4986 89
* 51 225
= 1126 4988
imp 4989 89
all 4990
imp 4991 89
+ 4988 1
= 4993 5
imp 4994 89
all 4995
imp 4996 89
imp 4997 1235
imp 4992 4998
spec 1244 2657 1246
spec 4999 278 5000
= 112 2657
spec 1251 2657 1252
= 1 2680
spec 56 112 1135
refl 2657
law 5006
subst 5004 2657 112 5005 5007
mp 5002 5003 5008
mp 4987 5001 5009
= 128 127
imp 5011 89
all 5012
imp 5013 89
= 415 246
imp 5015 89
all 5016
imp 5017 89
= 415 223
imp 5019 89
all 5020
imp 5021 89
= 4993 231
imp 5023 89
all 5024
imp 5025 89
imp 1235 5026
imp 5022 5027
= 415 226
imp 5029 89
all 5030
imp 5031 89
+ 2695 1
= 5033 521
imp 5034 89
all 5035
imp 5036 89
imp 108 5037
imp 5032 5038
all 5039
= 5033 148
imp 5041 89
all 5042
imp 5043 89
imp 108 5044
imp 787 5045
all 5046
all 5047
spec 157 51 1135
spec 5048 168 5049
spec 5040 112 5050
spec 5028 112 5051
spec 419 17 1135
mp 5018 5052 5053
spec 92 112 1135
mp 5014 5054 5055
mp 4983 5010 5056
mp 4957 4978 5057
mp 4950 4953 5058
mp 312 1135 5059
* 1 4943
+ 5061 127
* 5062 279
+ 5063 5
= 4945 5064
spec 4915 5062 1135
s 764
* 5067 4911
+ 225 5068
* 1 4911
+ 5070 225
* 5071 308
+ 5072 17
= 5069 5073
* 4232 1
s 5075
* 4231 362
+ 5077 5
* 5076 5078
+ 362 5079
* 1 5078
+ 5081 362
* 5082 4232
+ 5083 5
= 5080 5084
all 5085
* 4267 1
s 5087
* 4266 17
+ 5089 5
* 5088 5090
+ 17 5091
* 1 5090
+ 5093 17
* 5094 4267
+ 5095 5
= 5092 5096
all 5097
all 5098
spec 762 278 1135
spec 5099 127 5100
spec 5086 5 5101
spec 5074 1 5102
mp 5065 5066 5103
intro 5104
mp 4917 5060 5105
intro 5106
mp 4920 1135 5107
* 807 1
= 5109 4925
imp 5110 89
all 5111
imp 5112 89
* 3382 1
= 5114 5
imp 5115 89
all 5116
imp 5117 89
+ 501 5
= 5119 3419
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 3418 5124
imp 5125 89
imp 5118 5126
imp 3426 5127
+ 5077 112
* 4854 5129
= 169 3428
imp 5131 89
all 5132
imp 5133 89
+ 3433 17
= 939 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5134 5140
imp 5141 89
* 3428 1
= 5143 5
imp 5144 89
all 5145
imp 5146 89
+ 939 5
= 5148 5135
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5134 5153
imp 5154 89
imp 5147 5155
imp 5142 5156
all 5157
= 169 4026
imp 5159 89
all 5160
imp 5161 89
+ 4031 17
= 1254 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
* 4026 1
= 5171 5
imp 5172 89
all 5173
imp 5174 89
+ 1254 5
= 5176 5163
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5162 5181
imp 5182 89
imp 5175 5183
imp 5170 5184
all 5185
all 5186
= 1326 314
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 312 5192
imp 5193 89
+ 1326 5
= 5195 314
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 312 5200
imp 5201 89
imp 768 5202
imp 5194 5203
all 5204
all 5205
all 5206
spec 782 362 1135
spec 5207 225 5208
spec 5187 5 5209
spec 5158 1 5210
spec 5128 5130 5211
mp 820 5212 1135
= 5109 4922
imp 5214 89
all 5215
imp 5216 89
* 444 449
s 5218
* 5219 127
s 5220
= 5114 5221
imp 5222 89
all 5223
imp 5224 89
* 5221 5
= 5114 5226
imp 5227 89
all 5228
imp 5229 89
imp 5225 5230
= 5143 17
imp 5232 89
all 5233
imp 5234 89
= 5143 69
imp 5236 89
all 5237
imp 5238 89
imp 5235 5239
all 5240
spec 617 4851 1135
spec 5241 4854 5242
spec 5231 5129 5243
= 7 362
imp 5245 89
all 5246
imp 5247 89
* 6 449
s 5249
* 5250 1
= 5251 5221
imp 5252 89
all 5253
imp 5254 89
imp 5248 5255
spec 5256 5 1135
mp 805 5257 1135
mp 5217 5244 5258
mp 5113 5213 5259
intro 5260
intro 5261
gen 5262
gen 5263
mp 4937 5108 5264
intro 5265
mp 4940 4946 5266
intro 5267
mp 4907 1135 5268
intro 5269
gen 5270
mp 4862 4885 5271
intro 5272
dne 5273
intro 5274
intro 5275
intro 5276
gen 5277
gen 5278
gen 5279
gen 5280
mp 844 4845 5281
intro 5282
mp 312 1135 1135
intro 5284
intro 5285
mp 320 1135 5286
intro 5287
dne 5288
mp 312 1135 5289
mp 318 1135 1135
intro 5291
intro 5292
mp 320 1135 5293
intro 5294
dne 5295
+ 362 17
= 5297 4890
imp 5298 89
all 5299
imp 5300 89
= 5075 17
imp 5302 89
all 5303
+ 449 112
+ 4272 127
= 5305 5306
imp 5307 89
all 5308
imp 5309 89
* 8 4232
+ 5311 112
= 5297 5312
spec 5308 8 1135
* 18 4267
+ 5315 127
= 1756 5316
* 5 4232
+ 5318 112
= 1 449
refl 362
law 5321
subst 5320 362 5319 1135 5322
* 17 4267
+ 5324 127
+ 5325 1
= 5326 5316
* 4267 5
= 1 5328
refl 5075
law 5330
subst 5329 5075 17 1135 5331
subst 1604 17 5075 5332 1740
+ 5325 5328
= 5334 1
* 127 225
* 1 5336
* 5 5336
+ 1020 112
+ 5338 5339
+ 5 5340
+ 1843 5341
+ 5337 5342
+ 1 5343
= 1 5316
= 5316 1
+ 5338 1020
+ 5 5347
+ 1843 5348
+ 5337 5349
+ 1 5350
+ 5351 112
* 225 362
* 5 5353
* 17 5353
* 17 362
+ 5355 5356
+ 17 5357
+ 363 5358
+ 5354 5359
+ 5 5360
+ 5361 127
= 5362 1
+ 5350 112
+ 1 5364
+ 5360 127
+ 5 5366
= 5367 8
= 5366 1
+ 5349 112
+ 5337 5370
+ 5359 127
+ 5354 5372
+ 5354 1
= 5373 5374
= 5372 1
+ 5348 112
+ 1843 5377
+ 5358 127
+ 363 5379
+ 363 1
= 5380 5381
= 5379 1
+ 5347 112
+ 5 5384
+ 5357 127
+ 17 5386
= 5387 25
+ 5357 1
+ 5356 1
+ 5355 5390
= 5389 5391
* 362 449
* 112 5393
+ 5394 5
+ 5395 1
+ 5394 8
= 5396 5397
all 5398
spec 23 5338 1135
spec 5399 1020 5400
spec 5392 112 5401
refl 5385
law 5403
subst 5388 5384 5340 5402 5404
+ 5358 1
+ 17 5389
= 5406 5407
+ 112 8
= 159 5409
all 5410
spec 23 5 1135
spec 5411 5347 5412
spec 5408 112 5413
subst 5383 5385 5341 5405 5414
refl 5378
law 5416
subst 5382 5377 5341 5415 5417
+ 5359 1
+ 363 5406
= 5419 5420
* 17 449
+ 5422 5
+ 5423 1
+ 5422 8
= 5424 5425
all 5426
spec 23 1843 1135
spec 5427 5348 5428
spec 5421 112 5429
subst 5376 5378 5342 5418 5430
refl 5371
law 5432
subst 5375 5370 5342 5431 5433
+ 5360 1
+ 5354 5419
= 5435 5436
* 17 5393
+ 5438 5
+ 5439 1
+ 5438 8
= 5440 5441
all 5442
spec 23 5337 1135
spec 5443 5349 5444
spec 5437 112 5445
subst 5369 5371 5343 5434 5446
refl 5365
law 5448
subst 5368 5364 5343 5447 5449
+ 5361 1
+ 5 5435
= 5451 5452
spec 22 5350 2003
spec 5453 112 5454
subst 5363 5365 5344 5450 5455
= 5316 1804
= 5315 1
+ 5336 225
+ 51 5459
* 13 5460
+ 5 17
+ 5353 362
+ 51 5463
* 5462 5464
= 5465 1
+ 5337 1843
+ 1 5467
+ 5468 5348
+ 5354 363
+ 5 5470
+ 5471 5358
= 5472 1
+ 5467 5348
+ 1 5474
+ 5470 5358
+ 5 5476
= 5477 8
+ 5470 1
+ 5354 5381
= 5479 5480
spec 5443 1843 5444
spec 5481 5348 5482
refl 5475
law 5484
subst 5478 5474 5350 5483 5485
+ 5471 1
+ 5 5479
= 5487 5488
spec 22 5467 2003
spec 5489 5348 5490
subst 5473 5475 5351 5486 5491
* 1 5460
* 5 5460
+ 5493 5494
* 5 5464
* 17 5464
+ 5496 5497
= 5498 1
+ 5468 5494
+ 5471 5497
= 5501 5487
= 5497 1
* 5 51
* 5 5459
+ 5504 5505
* 17 51
* 17 5463
+ 5507 5508
= 5509 1
+ 5 5505
+ 17 5508
= 5512 25
+ 5353 1
* 17 5514
+ 5355 70
= 5515 5516
* 112 8
+ 148 606
= 5518 5519
all 5520
spec 74 5 1135
spec 5521 5336 5522
spec 5517 225 5523
refl 5511
law 5525
subst 5513 5505 5347 5524 5526
+ 1 5508
= 5509 5528
spec 53 5 1135
refl 5506
law 5531
subst 5529 5504 5 5530 5532
subst 5510 5511 5348 5527 5533
* 17 415
+ 5507 70
= 5535 5536
spec 5521 51 5522
spec 5537 5459 5538
subst 5503 5506 5348 5534 5539
refl 5500
law 5541
subst 5502 5494 5348 5540 5542
+ 1 5497
= 5498 5544
= 5496 1
* 1 5459
+ 52 5547
* 5 5463
+ 5504 5549
= 5550 1
+ 1 5547
+ 5 5549
= 5553 8
* 5 5514
+ 5354 59
= 5555 5556
spec 73 5336 1870
spec 5557 225 5558
refl 5552
law 5560
subst 5554 5547 5467 5559 5561
+ 1 5549
= 5550 5563
spec 53 1 1135
refl 5548
law 5566
subst 5564 52 1 5565 5567
subst 5551 5552 5468 5562 5568
* 5 415
+ 5504 59
= 5570 5571
spec 73 51 1870
spec 5572 5459 5573
subst 5546 5548 5468 5569 5574
refl 5495
law 5576
subst 5545 5493 5468 5575 5577
subst 5499 5500 5469 5543 5578
* 5462 1
+ 59 70
= 5580 5581
spec 79 5 1880
spec 5582 5460 5583
subst 5466 5495 5469 5579 5584
subst 5466 5469 5351 5492 5585
* 13 4232
* 5462 4267
= 5588 5580
= 4267 1
+ 5459 51
+ 5463 51
= 5592 1
+ 51 225
+ 5336 5594
+ 5353 415
+ 51 5514
= 5596 5597
+ 5393 8
+ 5393 1
+ 5 5600
= 5599 5601
all 5602
spec 34 5336 1135
spec 5603 51 5604
spec 5598 225 5605
+ 225 51
+ 5336 5607
+ 362 51
+ 5353 5609
= 5610 5514
spec 1189 51 1190
refl 5608
law 5613
subst 5611 5607 5594 5612 5614
+ 5463 1
+ 5353 1144
= 5616 5617
+ 5393 5
+ 5619 1
= 5620 5599
all 5621
spec 23 5336 1135
spec 5622 225 5623
spec 5618 51 5624
subst 5593 5608 5595 5615 5625
subst 5593 5595 5460 5606 5626
s 5459
= 1 5592
+ 5459 0
s 5630
+ 5463 0
s 5632
= 5633 193
add0 5459
law 5635
refl 5631
law 5637
subst 5634 5630 5459 5636 5638
addS 5459 0
law 5640
subst 5593 5631 5628 5639 5641
refl 5591
law 5643
subst 5629 5591 5628 5642 5644
= 4267 193
= 4266 1
+ 51 127
* 5648 225
* 5594 362
= 5650 1
+ 225 5336
spec 1189 5336 1190
+ 4988 5336
* 51 362
+ 5655 5353
+ 1 5353
= 5656 5657
spec 56 225 1135
refl 5654
law 5660
subst 5658 4988 225 5659 5661
* 5594 1
+ 55 1842
= 5663 5664
+ 51 5
* 5666 1
+ 55 59
= 5667 5668
all 5669
spec 80 51 1135
spec 5670 127 5671
spec 5665 225 5672
subst 5651 5654 5652 5662 5673
subst 5651 5652 5459 5653 5674
* 1 362
= 4266 5676
= 226 1
+ 127 51
spec 1889 51 1890
= 1 5607
= 5607 1
+ 127 0
s 5683
+ 225 0
s 5685
= 5686 193
add0 127
law 5688
refl 5684
law 5690
subst 5687 5683 127 5689 5691
addS 127 0
law 5693
subst 5682 5684 223 5692 5694
refl 5679
law 5696
subst 5681 5679 223 5695 5697
subst 5678 5679 5648 5680 5698
refl 4231
law 5700
subst 5677 223 5648 5699 5701
subst 5647 5649 5459 5675 5702
refl 4232
law 5704
subst 5646 4231 5459 5703 5705
subst 5590 5628 5591 5645 5706
subst 5590 5591 5460 5627 5707
refl 5587
law 5709
subst 5589 4232 5460 5708 5710
= 5315 4272
spec 4827 1 4828
refl 5311
law 5714
subst 5712 8 13 5713 5715
subst 5458 5587 5461 5711 5716
subst 5458 5461 5351 5586 5717
refl 5312
law 5719
subst 5457 5311 5351 5718 5720
subst 5346 5352 5344 5456 5721
subst 5345 5312 5344 5722 5720
+ 5341 5468
+ 5356 127
+ 5355 5725
+ 17 5726
+ 5727 5471
= 5728 1
+ 1843 5340
+ 5337 5730
+ 1 5731
+ 5 5732
+ 363 5726
+ 5354 5734
+ 5 5735
+ 17 5736
= 5737 1
+ 5 5731
+ 1 5739
+ 17 5735
+ 5 5741
= 5742 8
= 5741 1
+ 5 5730
+ 5337 5745
+ 17 5734
+ 5354 5747
= 5748 5374
+ 17 5381
+ 363 25
= 5750 5751
+ 5 113
= 5409 5753
all 5754
spec 34 5 1135
spec 5755 1843 5756
spec 5752 5340 5757
refl 5746
law 5759
subst 5749 5745 5342 5758 5760
+ 17 5374
+ 5354 25
= 5762 5763
spec 5755 5337 5756
spec 5764 5730 5765
subst 5744 5746 5343 5761 5766
refl 5740
law 5768
subst 5743 5739 5343 5767 5769
spec 5755 1 5756
spec 32 5731 5771
subst 5738 5740 5344 5770 5772
+ 5340 5468
+ 5 5774
+ 5726 5471
+ 17 5776
= 5777 25
= 5776 1
+ 1843 5339
+ 5337 5780
+ 1 5781
+ 5338 5782
+ 363 5725
+ 5354 5784
+ 5 5785
+ 5355 5786
= 5787 1
+ 5338 5781
+ 1 5789
+ 5355 5785
+ 5 5791
= 5792 8
= 5791 1
+ 5338 5780
+ 5337 5795
+ 5355 5784
+ 5354 5797
= 5798 5374
+ 5355 5381
+ 5355 1
+ 363 5801
= 5800 5802
+ 5394 1
+ 5 5804
= 5397 5805
all 5806
spec 34 5338 1135
spec 5807 1843 5808
spec 5803 5339 5809
refl 5796
law 5811
subst 5799 5795 5730 5810 5812
+ 5355 5374
+ 5354 5801
= 5814 5815
spec 5807 5337 5808
spec 5816 5780 5817
subst 5794 5796 5731 5813 5818
refl 5790
law 5820
subst 5793 5789 5731 5819 5821
+ 5355 8
+ 5 5801
= 5823 5824
spec 5807 1 5808
spec 5825 5781 5826
subst 5788 5790 5732 5822 5827
+ 5339 5468
+ 5338 5829
+ 5725 5471
+ 5355 5831
= 5832 5801
= 5831 1
+ 1843 112
+ 5337 5835
+ 1 5836
+ 1020 5837
+ 363 127
+ 5354 5839
+ 5 5840
+ 5356 5841
= 5842 1
+ 1020 5836
+ 1 5844
+ 5356 5840
+ 5 5846
= 5847 8
= 5846 1
+ 1020 5835
+ 5337 5850
+ 5356 5839
+ 5354 5852
= 5853 5374
+ 5356 5381
+ 363 5390
= 5855 5856
* 112 449
+ 5858 8
+ 5858 1
+ 5 5860
= 5859 5861
all 5862
spec 34 1020 1135
spec 5863 1843 5864
spec 5857 112 5865
refl 5851
law 5867
subst 5854 5850 5780 5866 5868
+ 5356 5374
+ 5354 5390
= 5870 5871
spec 5863 5337 5864
spec 5872 5835 5873
subst 5849 5851 5781 5869 5874
refl 5845
law 5876
subst 5848 5844 5781 5875 5877
+ 5356 8
+ 5 5390
= 5879 5880
spec 5863 1 5864
spec 5881 5836 5882
subst 5843 5845 5782 5878 5883
+ 112 5468
+ 1020 5885
+ 127 5471
+ 5356 5887
= 5888 5390
= 5887 1
+ 112 5467
+ 1 5891
+ 127 5470
+ 5 5893
= 5894 8
= 5893 1
+ 112 1843
+ 5337 5897
+ 127 363
+ 5354 5899
= 5900 5374
= 128 1804
spec 15 112 1135
spec 5902 1843 5903
refl 5898
law 5905
subst 5901 5897 5835 5904 5906
+ 127 5374
+ 5354 128
= 5908 5909
+ 225 8
= 5911 2001
all 5912
spec 34 112 1135
spec 5913 5337 5914
spec 5910 1843 5915
subst 5896 5898 5836 5907 5916
refl 5892
law 5918
subst 5895 5891 5836 5917 5919
+ 127 8
+ 5 128
= 5921 5922
spec 5913 1 5914
spec 5923 5467 5924
subst 5890 5892 5837 5920 5925
refl 5886
law 5927
subst 5889 5885 5837 5926 5928
+ 5725 1
+ 5356 128
= 5930 5931
+ 5858 5
+ 5933 1
= 5934 5859
all 5935
spec 23 1020 1135
spec 5936 112 5937
spec 5932 5468 5938
subst 5834 5886 5838 5929 5939
subst 5834 5838 5782 5884 5940
refl 5830
law 5942
subst 5833 5829 5782 5941 5943
+ 5726 1
+ 5355 5930
= 5945 5946
spec 5399 5339 5400
spec 5947 5468 5948
subst 5779 5830 5783 5944 5949
subst 5779 5783 5732 5828 5950
refl 5775
law 5952
subst 5778 5774 5732 5951 5953
+ 5727 1
+ 17 5945
= 5955 5956
spec 5411 5340 5412
spec 5957 5468 5958
subst 5729 5775 5733 5954 5959
subst 5729 5733 5344 5773 5960
+ 5341 5075
+ 5727 5328
= 5963 5955
= 5328 1
* 5460 1
* 5464 5
= 5967 1
* 5459 1
+ 55 5969
* 5463 5
+ 343 5971
= 5972 1
+ 1 5969
+ 5 5971
= 5975 8
= 5971 1
* 5336 1
+ 5978 1842
* 5353 5
+ 5980 1555
= 5981 1
+ 5337 1842
+ 5354 1555
= 5984 5374
= 1854 5676
spec 66 225 1135
spec 5986 1 5987
refl 5983
law 5989
subst 5985 1842 1843 5988 5990
+ 1 1555
= 5981 5992
= 5980 1
* 127 1843
* 225 363
= 5996 1
* 1799 225
* 1020 1
* 5 1842
= 5999 6000
spec 86 1 1135
spec 85 127 6002
spec 6001 225 6003
* 1836 225
* 1838 362
= 6006 5676
refl 6005
law 6008
subst 6007 1836 1799 1846 6009
= 1 6006
* 1838 1
* 225 59
= 6012 6013
* 1555 1
* 362 59
= 6015 6016
all 6017
spec 86 127 1135
spec 6018 1 6019
spec 6014 225 6020
subst 6011 6005 5995 6021 6009
subst 5997 6005 5998 6010 6022
subst 5997 5998 5337 6004 6023
* 127 1842
* 225 1555
= 6026 1842
refl 6025
law 6028
subst 6027 1842 1843 5988 6029
* 5353 1
* 225 1854
= 6031 6032
spec 6018 225 6019
spec 6033 1 6034
subst 5994 6025 5995 6030 6035
subst 5994 5995 5337 6024 6036
refl 5979
law 6038
subst 5993 5978 5337 6037 6039
subst 5982 5983 5467 5991 6040
* 5463 1
+ 6031 1854
= 6042 6043
* 5619 1
* 5393 1
+ 6046 59
= 6045 6047
all 6048
spec 80 5336 1135
spec 6049 225 6050
spec 6044 1 6051
subst 5977 5979 5467 6041 6052
refl 5974
law 6054
subst 5976 5969 5467 6053 6055
+ 1 5971
= 5972 6057
refl 5970
law 6059
subst 6058 55 1 2120 6060
subst 5973 5974 5468 6056 6061
* 5464 1
+ 55 6042
= 6063 6064
spec 5670 5459 5671
spec 6065 1 6066
subst 5968 5970 5468 6062 6067
= 5328 64
subst 6069 4232 5460 5708 5331
subst 5965 5966 5468 6068 6070
refl 5962
law 6072
subst 5964 5075 5468 6071 6073
+ 1 5328
= 5334 6075
= 5325 1
= 5325 1804
= 5324 1
= 5324 70
refl 5318
law 6081
subst 6080 4232 5460 5708 6082
subst 6079 5494 5348 5540 6083
refl 5319
law 6085
subst 6078 5318 5348 6084 6086
subst 6077 5377 5341 5415 6087
+ 5319 5075
refl 6089
law 6090
subst 6076 5319 5341 6088 6091
subst 5335 5962 5724 6074 6092
subst 5335 5724 5344 5961 6093
subst 5335 5344 5312 5723 6094
subst 5327 5075 17 5333 6095
subst 5317 5319 362 5323 6096
mp 5313 5314 6097
intro 6098
mp 5310 1135 6099
intro 6100
gen 6101
mp 5304 1135 6102
intro 6103
dne 6104
mp 5301 1135 6105
intro 6106
gen 6107
mp 317 5296 6108
intro 6109
dne 6110
mp 773 5290 6111
intro 6112
intro 6113
intro 6114
gen 6115
gen 6116
gen 6117
gen 6118
gen 6119
mp 783 5283 6120
intro 6121
* 127 112
+ 6123 17
* 883 6124
+ 112 6125
= 6126 1
* 1 2227
* 17 112
* 1 6129
* 17 1094
* 1 6131
+ 17 6129
+ 5 6133
+ 6132 6134
+ 6130 6135
+ 6128 6136
+ 64 6137
* 5 6124
+ 6139 112
* 6140 223
+ 6141 17
= 1 6142
= 6142 1
+ 6132 6133
+ 6130 6145
+ 6128 6146
+ 64 6147
+ 6148 5
* 5 17
* 5 2518
* 5 2084
* 112 1542
* 5 6153
+ 112 2084
+ 6154 6155
+ 6152 6156
+ 6151 6157
+ 6150 6158
+ 6159 17
= 6160 1
+ 6147 5
+ 64 6162
+ 6158 17
+ 6150 6164
+ 6150 1
= 6165 6166
= 6164 1
+ 6146 5
+ 6128 6169
+ 6157 17
+ 6151 6171
+ 6151 1
= 6172 6173
= 6171 1
+ 6145 5
+ 6130 6176
+ 6156 17
+ 6152 6178
+ 6152 1
= 6179 6180
= 6178 1
+ 6133 5
+ 6132 6183
+ 6155 17
+ 6154 6185
+ 6154 1
= 6186 6187
= 6185 1
+ 5 6129
+ 17 6190
+ 112 25
+ 17 113
= 6192 6193
all 5923
spec 34 17 1135
spec 6195 5 6196
spec 6194 6129 6197
+ 6129 5
+ 17 6199
+ 2084 17
+ 112 6201
= 6202 113
+ 2084 1
+ 1 2084
= 6204 6205
spec 15 6129 1135
spec 6206 5 6207
refl 6200
law 6209
subst 6203 6199 6190 6208 6210
+ 6155 1
+ 112 6204
= 6212 6213
+ 3745 1
= 6215 5921
all 6216
spec 23 17 1135
spec 6217 6129 6218
spec 6214 5 6219
subst 6189 6200 6191 6211 6220
subst 6189 6191 6134 6198 6221
refl 6184
law 6223
subst 6188 6183 6134 6222 6224
+ 6156 1
+ 6154 6212
= 6226 6227
* 127 1245
* 17 6229
+ 6230 5
+ 6231 1
+ 6230 8
= 6232 6233
all 6234
spec 23 6132 1135
spec 6235 6133 6236
spec 6228 5 6237
subst 6182 6184 6135 6225 6238
refl 6177
law 6240
subst 6181 6176 6135 6239 6241
+ 6157 1
+ 6152 6226
= 6243 6244
* 17 5336
+ 6246 5
+ 6247 1
+ 6246 8
= 6248 6249
all 6250
spec 23 6130 1135
spec 6251 6145 6252
spec 6245 5 6253
subst 6175 6177 6136 6242 6254
refl 6170
law 6256
subst 6174 6169 6136 6255 6257
+ 6158 1
+ 6151 6243
= 6259 6260
* 17 989
+ 6262 5
+ 6263 1
+ 6262 8
= 6264 6265
all 6266
spec 23 6128 1135
spec 6267 6146 6268
spec 6261 5 6269
subst 6168 6170 6137 6258 6270
refl 6163
law 6272
subst 6167 6162 6137 6271 6273
+ 6159 1
+ 6150 6259
= 6275 6276
+ 6199 1
+ 6129 8
= 6278 6279
all 6280
spec 23 64 1135
spec 6281 6147 6282
spec 6277 5 6283
subst 6161 6163 6138 6274 6284
= 6142 42
= 6141 1
+ 6130 17
+ 64 6288
+ 51 112
* 6289 6290
+ 6152 112
+ 6150 6292
* 6293 5648
= 6294 1
+ 64 6128
+ 6296 6146
+ 6150 6151
+ 6298 1
+ 6150 6173
= 6299 6300
spec 6281 6128 6282
spec 6301 6146 6302
* 64 6290
* 6288 6290
+ 6304 6305
* 6150 5648
* 6292 5648
+ 6307 6308
= 6309 1
+ 6296 6305
+ 6298 6308
= 6312 6299
= 6308 1
+ 6130 6132
+ 6315 6133
+ 6152 6154
+ 6317 1
+ 6152 6187
= 6318 6319
spec 6251 6132 6252
spec 6320 6133 6321
* 6130 6290
* 17 6290
+ 6323 6324
* 6152 5648
* 112 5648
+ 6326 6327
= 6328 1
+ 6315 6324
+ 6317 6327
= 6331 6318
= 6327 1
+ 5507 6129
* 112 51
+ 6335 2084
= 6336 6205
spec 53 17 1135
refl 6334
law 6339
subst 6337 5507 17 6338 6340
* 112 415
+ 6335 606
= 6342 6343
* 127 8
* 127 5
+ 6346 1836
= 6345 6347
all 6348
spec 74 17 1135
spec 6349 51 6350
spec 6344 112 6351
subst 6333 6334 6133 6341 6352
refl 6330
law 6354
subst 6332 6324 6133 6353 6355
+ 1 6327
= 6328 6357
= 6326 1
* 6130 51
* 6130 112
+ 6360 6361
* 6152 51
* 6152 127
+ 6363 6364
= 6365 1
+ 6130 6361
+ 6152 6364
= 6368 6180
= 6364 1
* 6129 112
* 1 6371
* 2084 127
* 5 6373
= 6374 59
* 2084 1
* 112 1836
= 6376 6377
* 6346 1
* 127 59
= 6379 6380
all 6381
spec 86 17 1135
spec 6382 112 6383
spec 6378 112 6384
refl 6372
law 6386
subst 6375 6371 6131 6385 6387
* 6152 1
* 5 6376
= 6389 6390
spec 85 6129 6002
spec 6391 112 6392
subst 6370 6372 6132 6388 6393
refl 6367
law 6395
subst 6369 6361 6132 6394 6396
+ 1 6364
= 6365 6398
spec 53 6130 1135
refl 6362
law 6401
subst 6399 6360 6130 6400 6402
subst 6366 6367 6315 6397 6403
* 6152 415
+ 6363 6389
= 6405 6406
* 6246 8
* 6246 5
* 6246 1
+ 6409 6410
= 6408 6411
all 6412
spec 74 6130 1135
spec 6413 51 6414
spec 6407 112 6415
subst 6359 6362 6315 6404 6416
refl 6325
law 6418
subst 6358 6323 6315 6417 6419
subst 6329 6330 6316 6356 6420
* 6292 1
+ 6389 606
= 6422 6423
* 6247 1
+ 6410 59
= 6425 6426
all 6427
spec 80 6130 1135
spec 6428 17 6429
spec 6424 6290 6430
subst 6314 6325 6316 6421 6431
subst 6314 6316 6146 6322 6432
refl 6311
law 6434
subst 6313 6305 6146 6433 6435
+ 1 6308
= 6309 6437
= 6307 1
* 64 51
* 64 112
+ 6440 6441
* 6150 51
* 6150 127
+ 6443 6444
= 6445 1
+ 64 6441
+ 6150 6444
= 6448 6166
* 6150 1
* 5 70
= 6450 6451
spec 85 5 6002
spec 6452 112 6453
refl 6447
law 6455
subst 6449 6441 6128 6454 6456
+ 1 6444
= 6445 6458
spec 53 64 1135
refl 6442
law 6461
subst 6459 6440 64 6460 6462
subst 6446 6447 6296 6457 6463
* 6150 415
+ 6443 6450
= 6465 6466
* 6129 8
* 6129 5
* 6129 1
+ 6469 6470
= 6468 6471
all 6472
spec 74 64 1135
spec 6473 51 6474
spec 6467 112 6475
subst 6439 6442 6296 6464 6476
refl 6306
law 6478
subst 6438 6304 6296 6477 6479
subst 6310 6311 6297 6436 6480
* 6293 1
+ 6450 6422
= 6482 6483
* 6199 1
+ 6470 59
= 6485 6486
all 6487
spec 80 64 1135
spec 6488 6288 6489
spec 6484 6290 6490
subst 6295 6306 6297 6481 6491
subst 6295 6297 6148 6303 6492
* 6289 246
* 6293 223
= 6495 6482
= 223 1
+ 112 51
spec 5902 51 5903
= 1 5679
= 5679 1
+ 112 0
s 6502
= 5684 193
add0 112
law 6505
refl 6503
law 6507
subst 6504 6502 112 6506 6508
addS 112 0
law 6510
subst 6501 6503 246 6509 6511
refl 6498
law 6513
subst 6500 6498 246 6512 6514
subst 6497 6498 6290 6499 6515
refl 6494
law 6517
subst 6496 246 6290 6516 6518
* 1 223
= 6141 6520
= 6140 1
+ 64 6130
+ 6523 17
+ 6150 6152
+ 6525 1
+ 6150 6180
= 6526 6527
spec 6281 6130 6282
spec 6528 17 6529
= 6140 1756
= 6139 1
* 1 6190
* 5 25
+ 6150 59
= 6534 6535
spec 73 5 1870
spec 6536 6129 6537
= 6139 59
= 6124 1
= 6124 42
= 1836 1799
spec 66 112 1135
spec 6542 17 6543
refl 752
law 6545
subst 6541 662 6129 6544 6546
subst 6540 6199 6190 6208 6547
refl 755
law 6549
subst 6539 752 6190 6548 6550
subst 6532 6533 6523 6538 6551
refl 756
law 6553
subst 6531 755 6523 6552 6554
subst 6522 6524 6289 6530 6555
refl 757
law 6557
subst 6521 756 6289 6556 6558
subst 6287 6494 6291 6519 6559
subst 6287 6291 6148 6493 6560
refl 758
law 6562
subst 6286 757 6148 6561 6563
subst 6144 6149 6138 6285 6564
subst 6143 758 6138 6565 6563
+ 6132 6190
+ 6130 6567
+ 6128 6568
+ 64 6569
+ 17 6570
+ 17 2084
+ 6154 6572
+ 6152 6573
+ 6151 6574
+ 6150 6575
+ 112 6576
= 6577 1
+ 17 6569
+ 64 6579
+ 112 6575
+ 6150 6581
= 6582 6166
= 6581 1
+ 17 6568
+ 6128 6585
+ 112 6574
+ 6151 6587
= 6588 6173
= 6587 1
+ 17 6567
+ 6130 6591
+ 112 6573
+ 6152 6593
= 6594 6180
= 6593 1
+ 6132 6191
+ 112 6572
+ 6154 6598
= 6599 6187
refl 6597
law 6601
subst 6600 6191 6134 6198 6602
+ 112 6187
+ 6154 113
= 6604 6605
spec 6195 6132 6196
spec 6606 6190 6607
subst 6596 6597 6135 6603 6608
refl 6592
law 6610
subst 6595 6591 6135 6609 6611
+ 112 6180
+ 6152 113
= 6613 6614
spec 6195 6130 6196
spec 6615 6567 6616
subst 6590 6592 6136 6612 6617
refl 6586
law 6619
subst 6589 6585 6136 6618 6620
+ 112 6173
+ 6151 113
= 6622 6623
spec 6195 6128 6196
spec 6624 6568 6625
subst 6584 6586 6137 6621 6626
refl 6580
law 6628
subst 6583 6579 6137 6627 6629
+ 112 6166
+ 6150 113
= 6631 6632
spec 6195 64 6196
spec 6633 6569 6634
subst 6578 6580 6138 6630 6635
= 6126 113
= 6125 1
+ 1 548
+ 51 6639
* 6640 6190
+ 5 2168
+ 51 6642
* 6643 6572
= 6644 1
+ 6128 6315
+ 64 6646
+ 6190 6647
+ 6151 6317
+ 6150 6649
+ 6572 6650
= 6651 1
+ 6132 6129
+ 6130 6653
+ 6128 6654
+ 64 6655
+ 5 6656
+ 6154 2084
+ 6152 6658
+ 6151 6659
+ 6150 6660
+ 17 6661
= 6662 1
+ 5 6655
+ 64 6664
+ 17 6660
+ 6150 6666
= 6667 6166
= 6666 1
+ 5 6654
+ 6128 6670
+ 17 6659
+ 6151 6672
= 6673 6173
= 6672 1
+ 5 6653
+ 6130 6676
+ 17 6658
+ 6152 6678
= 6679 6180
+ 17 6187
+ 6154 25
= 6681 6682
spec 5755 6132 5756
spec 6683 6129 6684
refl 6677
law 6686
subst 6680 6676 6567 6685 6687
+ 17 6180
+ 6152 25
= 6689 6690
spec 5755 6130 5756
spec 6691 6653 6692
subst 6675 6677 6568 6688 6693
refl 6671
law 6695
subst 6674 6670 6568 6694 6696
+ 17 6173
+ 6151 25
= 6698 6699
spec 5755 6128 5756
spec 6700 6654 6701
subst 6669 6671 6569 6697 6702
refl 6665
law 6704
subst 6668 6664 6569 6703 6705
+ 17 6166
+ 6150 25
= 6707 6708
spec 5755 64 5756
spec 6709 6655 6710
subst 6663 6665 6570 6706 6711
+ 6129 6647
+ 5 6713
+ 2084 6650
+ 17 6715
= 6716 25
= 6715 1
+ 6129 6646
+ 64 6719
+ 2084 6649
+ 6150 6721
= 6722 6166
= 6721 1
+ 6129 6315
+ 6128 6725
+ 2084 6317
+ 6151 6727
= 6728 6173
= 6727 1
+ 6129 6132
+ 6130 6731
+ 2084 6154
+ 6152 6733
= 6734 6180
spec 6206 6132 6207
refl 6732
law 6737
subst 6735 6731 6653 6736 6738
+ 2084 6180
+ 6152 6204
= 6740 6741
+ 5336 8
+ 5336 1
+ 5 6744
= 6743 6745
all 6746
spec 34 6129 1135
spec 6747 6130 6748
spec 6742 6132 6749
subst 6730 6732 6654 6739 6750
refl 6726
law 6752
subst 6729 6725 6654 6751 6753
+ 2084 6173
+ 6151 6204
= 6755 6756
spec 6747 6128 6748
spec 6757 6315 6758
subst 6724 6726 6655 6754 6759
refl 6720
law 6761
subst 6723 6719 6655 6760 6762
+ 2084 6166
+ 6150 6204
= 6764 6765
spec 6747 64 6748
spec 6766 6646 6767
subst 6718 6720 6656 6763 6768
refl 6714
law 6770
subst 6717 6713 6656 6769 6771
+ 6572 1
+ 17 6204
= 6773 6774
spec 5411 6129 5412
spec 6775 6647 6776
subst 6652 6714 6657 6772 6777
subst 6652 6657 6570 6712 6778
* 51 6190
* 6639 6190
+ 6780 6781
* 51 6572
* 6642 6572
+ 6783 6784
= 6785 1
+ 6190 6781
+ 6572 6784
= 6788 6773
= 6784 1
+ 6128 6132
+ 6523 6791
+ 6151 6154
+ 6525 6793
= 6794 1
+ 6130 6791
+ 64 6796
+ 6152 6793
+ 6150 6798
= 6799 6166
+ 6152 6173
+ 6151 6180
= 6801 6802
+ 6246 1
+ 5 6804
= 6249 6805
all 6806
spec 34 6130 1135
spec 6807 6128 6808
spec 6803 6132 6809
refl 6797
law 6811
subst 6800 6796 6646 6810 6812
spec 6528 6791 6529
subst 6795 6797 6647 6813 6814
* 548 6190
+ 6533 6816
* 5 6572
* 2168 6572
+ 6818 6819
= 6820 1
+ 6523 6816
+ 6525 6819
= 6823 6526
= 6819 1
* 548 5
* 548 6129
+ 6826 6827
* 2168 17
* 2168 2084
+ 6829 6830
= 6831 1
+ 6128 6827
+ 6151 6830
= 6834 6173
= 6830 1
* 112 6129
* 1 6837
* 127 2084
* 5 6839
= 6840 59
= 6839 1
* 662 112
* 6123 127
= 6844 1799
refl 6843
law 6846
subst 6845 662 6129 6544 6847
= 1 6844
* 6123 1
* 127 606
= 6850 6851
all 6014
spec 86 112 1135
spec 6853 17 6854
spec 6852 112 6855
subst 6849 6843 6837 6856 6847
subst 6842 6843 6371 6848 6857
subst 6842 6371 6131 6385 6858
refl 6838
law 6860
subst 6841 6837 6131 6859 6861
* 2168 1
* 5 1836
= 6863 6864
spec 85 112 6002
spec 6865 6129 6866
subst 6836 6838 6132 6862 6867
refl 6833
law 6869
subst 6835 6827 6132 6868 6870
+ 1 6830
= 6831 6872
= 6829 1
* 1 148
* 5 146
= 6876 59
spec 6542 5 6543
refl 6875
law 6879
subst 6877 148 2227 6878 6880
spec 6865 5 6866
subst 6874 6875 6128 6881 6882
refl 6828
law 6884
subst 6873 6826 6128 6883 6885
subst 6832 6833 6791 6871 6886
* 2168 25
+ 6829 6863
= 6888 6889
* 17 225
* 6891 8
* 6891 5
* 6891 1
+ 6893 6894
= 6892 6895
all 6896
spec 74 548 1135
spec 6897 5 6898
spec 6890 6129 6899
subst 6825 6828 6791 6887 6900
refl 6822
law 6902
subst 6824 6816 6791 6901 6903
+ 1 6819
= 6820 6905
refl 6817
law 6907
subst 6906 6533 6523 6538 6908
subst 6821 6822 6792 6904 6909
* 6642 1
+ 59 6863
= 6911 6912
spec 79 548 1880
spec 6913 6190 6914
subst 6790 6817 6792 6910 6915
subst 6790 6792 6647 6815 6916
refl 6787
law 6918
subst 6789 6781 6647 6917 6919
+ 1 6784
= 6785 6921
= 6783 1
* 51 6129
+ 343 6924
* 51 2084
+ 2695 6926
= 6927 1
+ 5 6924
+ 17 6926
= 6930 25
spec 56 6129 1135
refl 6929
law 6933
subst 6931 6924 6129 6932 6934
+ 1 6926
= 6927 6936
spec 56 5 1135
refl 6925
law 6939
subst 6937 343 5 6938 6940
subst 6928 6929 6190 6935 6941
* 51 25
+ 2695 55
= 6943 6944
* 51 8
+ 343 55
= 6946 6947
all 6948
spec 74 51 1135
spec 6949 5 6950
spec 6945 6129 6951
subst 6923 6925 6190 6942 6952
refl 6782
law 6954
subst 6922 6780 6190 6953 6955
subst 6786 6787 6648 6920 6956
* 6643 1
+ 55 6911
= 6958 6959
spec 5670 6639 5671
spec 6960 6190 6961
subst 6645 6782 6648 6957 6962
subst 6645 6648 6570 6779 6963
* 6640 752
* 6643 6124
= 6966 6958
refl 6965
law 6968
subst 6967 752 6190 6548 6969
* 1 6124
= 6125 6971
= 883 1
+ 6639 51
+ 6642 51
= 6975 1
+ 51 548
+ 1 6977
+ 5 415
+ 51 8
= 6979 6980
spec 34 1 1135
spec 33 51 6982
spec 6981 548 6983
+ 548 51
+ 1 6985
+ 2168 51
+ 5 6987
= 6988 8
+ 2168 1
+ 1 2168
= 6990 6991
spec 15 548 1135
spec 6992 51 6993
refl 6986
law 6995
subst 6989 6985 6977 6994 6996
+ 6642 1
+ 5 6990
= 6998 6999
spec 22 548 2003
spec 7000 51 7001
subst 6976 6986 6978 6997 7002
subst 6976 6978 6640 6984 7003
s 6639
= 1 6975
+ 6639 0
s 7007
+ 6642 0
s 7009
= 7010 193
add0 6639
law 7012
refl 7008
law 7014
subst 7011 7007 6639 7013 7015
addS 6639 0
law 7017
subst 6976 7008 7005 7016 7018
refl 6974
law 7020
subst 7006 6974 7005 7019 7021
= 883 193
= 231 1
* 6290 1
* 5648 5
= 7026 1
+ 55 606
+ 343 6346
= 7029 1
+ 1 606
+ 5 6346
= 7032 8
spec 6542 1 6543
refl 7031
law 7035
subst 7033 606 548 7034 7036
+ 1 6346
= 7029 7038
refl 7028
law 7040
subst 7039 55 1 2120 7041
subst 7030 7031 6639 7037 7042
* 5648 1
+ 55 1836
= 7044 7045
spec 5670 112 5671
spec 7046 1 7047
subst 7027 7028 6639 7043 7048
= 231 64
refl 251
law 7051
subst 7050 246 6290 6516 7052
subst 7024 7025 6639 7049 7053
refl 751
law 7055
subst 7023 251 6639 7054 7056
subst 6973 7005 6974 7022 7057
subst 6973 6974 6640 7004 7058
refl 753
law 7060
subst 6972 751 6640 7059 7061
subst 6638 6965 6641 6970 7062
subst 6638 6641 6570 6964 7063
refl 754
law 7065
subst 6637 753 6570 7064 7066
subst 6127 6571 6138 6636 7067
subst 6127 6138 758 6566 7068
gen 7069
gen 7070
gen 7071
gen 7072
mp 763 6122 7073
intro 7074
imp 732 4858
all 7076
imp 7077 89
all 7078
imp 7079 89
imp 204 7080
all 7081
spec 7081 1 1135
spec 92 1 1135
mp 92 7083 7084
intro 7085
imp 263 4858
all 7087
imp 7088 89
all 7089
imp 7090 89
imp 219 7091
imp 7081 7092
all 7093
= 7 0
imp 7095 89
all 7096
imp 7097 89
imp 7098 741
all 7099
imp 7100 89
all 7101
imp 7102 89
imp 97 7103
ind 7081
* 6 112
s 7106
* 7107 1
* 279 0
s 7109
= 7108 7110
imp 7111 89
all 7112
imp 7113 89
imp 7098 7114
all 7115
spec 7101 0 1135
spec 181 1 1135
imp 97 186
imp 361 7119
= 386 17
imp 7121 89
all 7122
imp 7123 89
imp 108 2343
imp 7124 7125
all 7126
spec 125 193 1135
spec 7127 0 7128
spec 7120 1 7129
mp 7098 7130 1135
spec 97 1 1135
mp 97 7131 7132
mp 180 7118 7133
intro 7134
dne 7135
intro 7136
gen 7137
mp 7116 7117 7138
intro 7139
intro 7140
mp 7104 7105 7141
spec 4790 5 4791
mp 102 7143 4793
mp 219 7144 1135
mp 204 1135 7145
= 7 223
imp 7147 89
all 7148
imp 7149 89
* 4267 17
s 7151
= 4868 7152
imp 7153 89
all 7154
imp 7155 89
imp 7150 7156
all 7157
imp 7158 89
all 7159
imp 7160 89
* 693 5
= 7162 5076
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
= 113 112
imp 7169 89
all 7170
imp 7171 89
* 807 5
= 7173 5088
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 4849 7180
imp 5014 7181
imp 4265 7182
imp 4258 7183
imp 1168 4315
imp 597 7185
all 7186
* 902 5
s 5114
= 7188 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 219 7196
imp 4396 7197
imp 7187 7198
imp 4311 7199
all 7200
= 415 449
imp 7202 89
all 7203
imp 7204 89
= 59 501
imp 7206 89
all 7207
imp 7208 89
imp 677 7209
imp 597 7210
all 7211
* 934 5
* 3527 1
s 7214
= 7213 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 219 7222
imp 688 7223
imp 7212 7224
imp 7205 7225
all 7226
all 7227
spec 709 112 1135
spec 7228 17 7229
spec 7201 17 7230
spec 7184 5 7231
mp 673 7232 1135
mp 684 7233 1135
spec 92 17 1135
mp 7172 7234 7235
mp 956 7236 1135
= 7 226
imp 7238 89
all 7239
imp 7240 89
* 5219 17
s 7242
= 5251 7243
imp 7244 89
all 7245
imp 7246 89
imp 7241 7247
all 7248
imp 7249 89
all 7250
imp 7251 89
= 7 444
imp 7253 89
all 7254
imp 7255 89
* 4540 1
* 4571 17
s 7258
= 7257 7259
imp 7260 89
all 7261
imp 7262 89
imp 7256 7263
all 7264
imp 7265 89
all 7266
imp 7267 89
* 127 7243
+ 7269 17
* 5219 7270
s 7271
= 5251 7272
imp 7273 89
all 7274
imp 7275 89
imp 7241 7276
all 7277
* 17 5076
+ 7279 1
spec 7266 7280 1135
* 934 1
= 7282 5
imp 7283 89
all 7284
imp 7285 89
s 5328
* 4922 7287
* 112 7287
+ 7289 5
* 4267 7290
s 7291
= 1 7272
* 5219 1
s 7294
* 127 7295
+ 7296 1
* 5219 7297
s 7298
* 5221 7295
= 7299 7300
* 4571 1
s 7302
* 5 7303
+ 7304 1
* 4571 7305
s 7306
* 4571 5
s 7308
* 7309 7303
= 7307 7310
all 7311
spec 720 4267 1135
spec 7312 112 7313
spec 7301 5 7314
refl 7292
law 7316
subst 7293 7292 7288 7315 7317
imp 1782 89
* 5221 7243
= 5251 7320
imp 7321 89
all 7322
imp 7323 89
* 4571 225
s 7325
= 7282 7326
imp 7327 89
all 7328
imp 7329 89
* 7326 5
= 7282 7331
imp 7332 89
all 7333
imp 7334 89
imp 7330 7335
= 5171 17
imp 7337 89
all 7338
imp 7339 89
= 5171 69
imp 7341 89
all 7342
imp 7343 89
imp 7340 7344
all 7345
* 193 362
s 7347
spec 617 7348 1135
spec 7346 4922 7349
spec 7336 7287 7350
= 7 225
imp 7352 89
all 7353
imp 7354 89
= 7257 7326
imp 7356 89
all 7357
imp 7358 89
imp 5248 7359
spec 7360 1 1135
spec 210 1 1135
spec 209 127 7362
spec 620 1 1135
spec 619 127 7364
mp 7241 7365 1135
mp 3674 7363 7366
mp 7319 7367 1135
mp 7355 7361 7368
mp 5255 7351 7369
mp 7324 1135 7370
intro 7371
* 4571 112
s 7373
* 7326 7374
= 7257 7375
imp 7376 89
all 7377
imp 7378 89
subst 1143 1 127 1135 1175
* 444 501
s 7381
* 7382 1
= 7383 5
imp 7384 89
all 7385
imp 7386 89
* 7287 4922
= 1 7320
* 5221 1
* 1 5221
= 7390 7391
spec 66 4922 1135
spec 7392 7287 7393
refl 7288
law 7395
subst 7389 7288 7388 7394 7396
* 3497 1
= 7398 7243
imp 7399 89
all 7400
imp 7401 89
= 7383 7374
imp 7403 89
all 7404
imp 7405 89
* 7374 5
= 7383 7407
imp 7408 89
all 7409
imp 7410 89
imp 7406 7411
* 1346 939
s 7413
* 7414 1
= 7415 17
imp 7416 89
all 7417
imp 7418 89
= 7415 69
imp 7420 89
all 7421
imp 7422 89
imp 7419 7423
all 7424
spec 617 3468 1135
spec 7425 7287 7426
spec 7412 4922 7427
* 3468 17
= 7429 7287
spec 7400 17 1135
mp 7430 7431 1135
intro 7432
mp 7402 7428 7433
subst 7387 7388 7288 7397 7434
subst 7379 127 1 7380 7435
mp 7324 1135 7436
intro 7437
mp 7319 7372 7438
intro 7439
dne 7440
subst 7286 7288 7292 7318 7441
intro 7442
gen 7443
mp 7278 7281 7444
intro 7445
mp 7268 1135 7446
intro 7447
gen 7448
mp 7165 1135 7449
intro 7450
dne 7451
mp 7252 1135 7452
intro 7453
gen 7454
mp 7168 7237 7455
intro 7456
dne 7457
mp 7161 1135 7458
intro 7459
gen 7460
mp 7079 7146 7461
intro 7462
dne 7463
intro 7464
intro 7465
gen 7466
mp 7094 7142 7467
mp 7082 7086 7468
intro 7469
intro 7470
gen 7471
gen 7472
mp 750 7075 7473
intro 7474
s 148
* 17 7476
+ 7477 5
* 112 7478
s 7479
= 7480 1
* 5 1816
* 1 7482
* 1 17
+ 7484 6150
+ 7483 7485
+ 51 7486
s 662
* 7488 7476
= 1 7489
= 7489 1
+ 51 6150
+ 51 7484
* 7492 7493
+ 51 6129
+ 51 2227
* 7495 7496
= 7497 1
+ 7483 6150
+ 7493 7499
* 5 6131
+ 7501 6129
+ 7496 7502
= 7503 1
+ 7484 7499
+ 51 7505
+ 2227 7502
+ 51 7507
= 7508 415
+ 7501 1
+ 2227 7510
+ 2227 1
+ 7501 7512
= 7511 7513
+ 2518 8
+ 2518 1
+ 5 7516
= 7515 7517
all 7518
spec 34 7484 1135
spec 7519 7483 7520
spec 7514 6150 7521
refl 7506
law 7523
subst 7509 7505 7486 7522 7524
+ 7496 1
+ 51 7512
= 7526 7527
+ 5666 1
= 7529 6980
all 7530
spec 23 51 1135
spec 7531 7484 7532
spec 7528 7499 7533
subst 7504 7506 7487 7525 7534
* 51 7493
* 6150 7493
+ 7536 7537
* 51 7496
* 6129 7496
+ 7539 7540
= 7541 1
+ 7493 7537
+ 7496 7540
= 7544 7526
= 7540 1
+ 6150 7483
+ 6129 1
+ 1 6129
= 7548 7549
spec 15 6150 1135
spec 7550 7483 7551
* 6150 7484
+ 6443 7553
* 6129 51
* 6129 2227
+ 7555 7556
= 7557 1
+ 6150 7553
+ 6129 7556
= 7560 7548
= 7556 1
* 1 1816
* 5 7563
* 5 1094
* 17 7565
= 7566 1
* 64 1816
spec 6452 1816 6453
* 59 1816
* 69 1094
* 1 1094
= 7571 7572
= 70 7484
spec 66 5 1135
spec 7574 1 7575
refl 7570
law 7577
subst 7573 59 64 7576 7578
= 1 7571
* 148 1
* 112 59
= 7581 7582
all 7583
spec 86 5 1135
spec 7584 1 7585
spec 84 1816 7586
subst 7580 7570 7564 7587 7578
subst 7567 7570 7568 7579 7588
subst 7567 7568 7483 7569 7589
* 17 7484
* 5 7591
* 112 2227
* 17 7593
= 7594 70
= 7593 1
* 7484 17
* 2227 1
* 5 606
= 7598 7599
spec 85 17 6002
spec 7600 17 7601
* 70 17
* 148 112
= 7604 548
= 606 548
spec 66 17 1135
spec 7606 1 7607
refl 7603
law 7609
subst 7605 70 7484 7608 7610
= 1 7604
spec 6382 1 6383
spec 7583 17 7613
subst 7612 7603 7591 7614 7610
subst 7596 7603 7597 7611 7615
subst 7596 7597 7563 7602 7616
refl 7592
law 7618
subst 7595 7591 7563 7617 7619
* 17 606
= 6470 7621
spec 7584 17 7585
spec 7622 7484 7623
subst 7562 7592 7564 7620 7624
subst 7562 7564 7483 7590 7625
refl 7559
law 7627
subst 7561 7553 7483 7626 7628
+ 1 7556
= 7557 7630
spec 53 6150 1135
refl 7554
law 7633
subst 7631 6443 6150 7632 7634
subst 7558 7559 7547 7629 7635
* 6129 415
+ 7555 6470
= 7637 7638
* 2084 8
* 2084 5
+ 7641 6376
= 7640 7642
all 7643
spec 74 6150 1135
spec 7644 51 7645
spec 7639 7484 7646
subst 7546 7554 7547 7636 7647
subst 7546 7547 7499 7552 7648
refl 7543
law 7650
subst 7545 7537 7499 7649 7651
+ 1 7540
= 7541 7653
= 7539 1
* 51 7484
+ 2197 7656
* 51 2227
+ 2197 7658
= 7659 1
+ 51 7656
+ 51 7658
= 7662 415
spec 56 7484 1135
refl 7661
law 7665
subst 7663 7656 7484 7664 7666
+ 1 7658
= 7659 7668
refl 7657
law 7670
subst 7669 2197 51 2280 7671
subst 7660 7661 7493 7667 7672
* 51 415
+ 2197 55
= 7674 7675
spec 6949 51 6950
spec 7676 7484 7677
subst 7655 7657 7493 7673 7678
refl 7538
law 7680
subst 7654 7536 7493 7679 7681
subst 7542 7543 7500 7652 7682
* 7495 1
+ 55 6470
= 7684 7685
spec 5670 6150 5671
spec 7686 7493 7687
subst 7498 7538 7500 7683 7688
subst 7498 7500 7487 7535 7689
* 7492 711
* 7495 7476
= 7692 7684
= 7476 1
+ 7484 51
+ 1 2227
= 7512 7696
spec 15 7484 1135
spec 7697 51 7698
s 7484
+ 2227 51
= 1 7701
= 7701 1
+ 7484 0
s 7704
+ 2227 0
s 7706
= 7707 193
add0 7484
law 7709
refl 7705
law 7711
subst 7708 7704 7484 7710 7712
addS 7484 0
law 7714
subst 7703 7705 7700 7713 7715
refl 7695
law 7717
subst 7702 7695 7700 7716 7718
= 7476 193
refl 711
law 7721
subst 7720 70 7484 7608 7722
subst 7694 7700 7695 7719 7723
subst 7694 7695 7493 7699 7724
refl 7691
law 7726
subst 7693 711 7493 7725 7727
* 1 7476
= 7489 7729
= 7488 1
+ 6150 51
spec 7550 51 7551
s 6150
+ 6129 51
= 1 7735
= 7735 1
+ 6150 0
s 7738
+ 6129 0
s 7740
= 7741 193
add0 6150
law 7743
refl 7739
law 7745
subst 7742 7738 6150 7744 7746
addS 6150 0
law 7748
subst 7737 7739 7734 7747 7749
refl 7732
law 7751
subst 7736 7732 7734 7750 7752
= 7488 193
spec 7606 5 7607
refl 716
law 7756
subst 7754 69 6150 7755 7757
subst 7731 7734 7732 7753 7758
subst 7731 7732 7492 7733 7759
refl 717
law 7761
subst 7730 716 7492 7760 7762
subst 7491 7691 7494 7728 7763
subst 7491 7494 7487 7690 7764
subst 7490 717 7487 7765 7762
+ 7486 51
+ 2227 6129
+ 7501 7768
+ 7769 51
= 7770 1
+ 51 7485
+ 7483 7772
+ 7501 415
+ 51 7510
= 7774 7775
* 17 6153
+ 7777 8
+ 7777 1
+ 5 7779
= 7778 7780
all 7781
spec 34 7483 1135
spec 7782 51 7783
spec 7776 7485 7784
+ 7485 51
+ 7483 7786
+ 7768 51
+ 7501 7788
= 7789 7510
= 7788 1
+ 7484 7492
+ 2227 415
= 7793 7527
spec 7519 51 7520
spec 7794 6150 7795
+ 7484 7732
+ 2227 7735
= 7798 7512
refl 7797
law 7800
subst 7799 7732 7492 7733 7801
+ 7768 1
+ 2227 7548
= 7803 7804
+ 2518 5
+ 7806 1
= 7807 7515
all 7808
spec 23 7484 1135
spec 7809 6150 7810
spec 7805 51 7811
subst 7791 7797 7792 7802 7812
subst 7791 7792 7772 7796 7813
refl 7787
law 7815
subst 7790 7786 7772 7814 7816
+ 7769 1
+ 7501 7803
= 7818 7819
+ 7777 5
+ 7821 1
= 7822 7778
all 7823
spec 23 7483 1135
spec 7824 7485 7825
spec 7820 51 7826
subst 7771 7787 7773 7817 7827
subst 7771 7773 7487 7785 7828
s 7486
= 1 7770
+ 7486 0
s 7832
+ 7769 0
s 7834
= 7835 193
add0 7486
law 7837
refl 7833
law 7839
subst 7836 7832 7486 7838 7840
addS 7486 0
law 7842
subst 7771 7833 7830 7841 7843
refl 7767
law 7845
subst 7831 7767 7830 7844 7846
= 7480 193
= 7479 1
* 1 6150
+ 7850 5
+ 1 7851
* 17 7852
* 5 6129
+ 7854 17
+ 5 7855
* 112 7856
= 7857 1
* 17 7851
+ 70 7859
* 112 7855
+ 148 7861
= 7862 1
+ 7484 7859
+ 2227 7861
= 7865 7512
= 7861 1
* 17 7850
+ 7868 69
* 112 7854
+ 7870 662
= 7871 1
+ 7483 69
+ 7501 662
= 7874 7510
refl 7873
law 7876
subst 7875 69 6150 7755 7877
+ 1 662
= 7871 7879
= 7870 1
* 17 6150
* 1 7882
* 5 6837
= 7884 59
= 6837 1
* 6150 17
spec 7622 17 7623
* 69 17
= 6843 548
refl 7889
law 7891
subst 7890 69 6150 7755 7892
= 1 6843
* 662 1
* 112 70
= 7895 7896
spec 6382 5 6383
spec 7897 17 7898
subst 7894 7889 7882 7899 7892
subst 7886 7889 7887 7893 7900
subst 7886 7887 7482 7888 7901
refl 7883
law 7903
subst 7885 7882 7482 7902 7904
* 7484 6150
spec 7600 6150 7601
* 70 6150
* 148 6129
= 7909 6130
refl 7908
law 7911
subst 7910 70 7484 7608 7912
= 1 7909
spec 7583 6150 7613
subst 7914 7908 7868 7915 7912
subst 7881 7908 7906 7913 7916
subst 7881 7906 7883 7907 7917
subst 7881 7883 7483 7905 7918
refl 7869
law 7920
subst 7880 7868 7483 7919 7921
subst 7872 7873 7499 7878 7922
+ 7854 1
* 112 7924
+ 7870 606
= 7925 7926
spec 6349 7850 6350
spec 7927 5 7928
subst 7867 7869 7499 7923 7929
refl 7864
law 7931
subst 7866 7859 7499 7930 7932
+ 1 7861
= 7862 7934
refl 7860
law 7936
subst 7935 70 7484 7608 7937
subst 7863 7864 7505 7933 7938
spec 6349 1 6350
spec 5520 7851 7940
subst 7858 7860 7505 7939 7941
subst 7858 7505 7486 7522 7942
= 7479 606
= 7478 1
+ 7851 1
+ 7855 5
= 7947 1
+ 7850 13
+ 7854 8
+ 5 7924
= 7950 7951
* 17 2084
+ 7953 8
+ 7953 1
+ 5 7955
= 7954 7956
all 7957
spec 34 7850 1135
spec 7958 1 7959
spec 7952 5 7960
+ 7850 8
+ 7854 18
= 7963 7924
refl 7962
law 7965
subst 7964 8 13 5713 7966
+ 7855 1
+ 7854 25
= 7968 7969
+ 7953 5
+ 7971 1
= 7972 7954
all 7973
spec 23 7850 1135
spec 7974 5 7975
spec 7970 1 7976
subst 7948 7962 7949 7967 7977
subst 7948 7949 7852 7961 7978
= 7478 13
= 7477 1
* 5 7493
* 17 7496
= 7983 1
+ 5 7850
spec 4827 7850 4828
* 5 7484
+ 5504 7987
* 17 2227
+ 5507 7989
= 7990 1
+ 5 7987
+ 17 7989
= 7993 25
= 7989 1
* 64 17
spec 6452 17 6453
* 59 17
* 69 112
= 7999 548
refl 7998
law 8001
subst 8000 59 64 7576 8002
= 1 7999
spec 84 17 7586
subst 8004 7998 7987 8005 8002
subst 7995 7998 7996 8003 8006
subst 7995 7996 7850 7997 8007
refl 7992
law 8009
subst 7994 7987 7850 8008 8010
+ 1 7989
= 7990 8012
refl 7988
law 8014
subst 8013 5504 5 5530 8015
subst 7991 7992 7985 8011 8016
spec 5537 7484 5538
subst 7984 7988 7985 8017 8018
subst 7984 7985 7851 7986 8019
= 7477 70
refl 712
law 8022
subst 8021 711 7493 7725 8023
subst 7981 7982 7851 8020 8024
refl 713
law 8026
subst 7980 712 7851 8025 8027
subst 7945 7946 7852 7979 8028
refl 714
law 8030
subst 7944 713 7852 8029 8031
subst 7849 7853 7486 7943 8032
refl 715
law 8034
subst 7848 714 7486 8033 8035
subst 7481 7830 7767 7847 8036
subst 7481 7767 7487 7829 8037
subst 7481 7487 717 7766 8038
gen 8039
gen 8040
gen 8041
mp 721 7475 8042
intro 8043
* 2802 5
* 3468 1
s 8046
= 8045 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
= 58 225
imp 8055 89
all 8056
spec 4264 193 1135
spec 419 1 1135
mp 419 8058 8059
imp 853 186
imp 4138 8061
spec 7127 17 7128
spec 8062 112 8063
+ 193 5
= 8065 17
spec 730 5 1135
+ 6 17
= 8068 1
+ 51 13
+ 168 5
= 1 8071
= 8071 1
+ 51 17
+ 8074 5
= 8075 1
+ 51 18
= 8077 415
refl 6980
law 8079
subst 8078 8 13 5713 8080
+ 8074 1
+ 51 25
= 8082 8083
spec 7531 5 7532
spec 8084 1 8085
subst 8076 6980 8070 8081 8086
= 8071 13
= 168 1
+ 5 51
spec 4827 51 4828
+ 17 51
= 1 8092
= 8092 1
+ 5 0
s 8095
+ 17 0
s 8097
= 8098 193
add0 5
law 8100
refl 8096
law 8102
subst 8099 8095 5 8101 8103
addS 5 0
law 8105
subst 8094 8096 6 8104 8106
refl 8090
law 8108
subst 8093 8090 6 8107 8109
subst 8089 8090 5666 8091 8110
refl 7
law 8112
subst 8088 6 5666 8111 8113
subst 8073 7529 8070 8087 8114
subst 8072 7 8070 8115 8113
+ 415 5
spec 7531 1 7532
spec 7530 5 8118
= 8068 42
= 6 1
spec 15 1 1135
spec 14 51 8122
= 1 8090
= 8090 1
s 2289
= 8096 193
add0 1
law 8128
refl 8126
law 8130
subst 8127 2289 1 8129 8131
addS 1 0
law 8133
subst 8125 8126 193 8132 8134
refl 2307
law 8136
subst 8124 2307 193 8135 8137
subst 8121 2307 415 8123 8138
refl 8065
law 8140
subst 8120 193 415 8139 8141
subst 8069 8117 8070 8119 8142
subst 8069 8070 7 8116 8143
subst 8069 7 17 1135 8144
mp 8066 8067 8145
intro 8146
mp 732 8064 8147
mp 1199 8148 1135
mp 4849 8060 8149
* 4418 5
s 7398
= 8151 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
* 2802 1
* 2801 2801
* 2801 8161
s 8162
= 8160 8163
imp 8164 89
all 8165
= 415 2801
imp 8167 89
all 8168
imp 8169 89
spec 660 689 1135
= 415 231
imp 8172 89
all 8173
imp 8174 89
imp 597 8175
imp 5022 8176
spec 604 168 1135
spec 8177 225 8178
mp 5018 8179 5053
mp 4311 8180 1135
mp 8170 8171 8181
* 226 501
s 8183
* 8184 5
s 7383
= 8185 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
* 223 17
* 223 4417
* 8194 8195
+ 8196 5
* 4418 8197
= 8198 8152
imp 8199 89
all 8200
imp 8201 89
* 246 5
* 246 2801
* 8203 8204
+ 8205 1
spec 8191 8206 1135
* 2802 8206
* 3468 8205
s 8209
= 8208 8210
spec 8200 8205 1135
= 8198 1
* 2802 8205
+ 8214 8160
* 4418 8196
+ 8216 8151
= 8217 1
+ 8214 8163
* 4417 4417
* 4417 8220
s 8221
+ 8216 8222
= 8223 1
* 806 8205
s 8225
+ 8214 8226
* 3381 8196
s 8228
+ 8216 8229
= 8230 1
+ 2802 806
* 8232 8205
s 8233
+ 4418 3381
* 8235 8196
s 8236
* 1 8196
s 8238
= 8237 8239
= 1 3497
= 3497 1
+ 246 168
* 8243 362
s 8244
+ 223 246
* 8246 449
s 8247
= 8248 1
+ 2801 806
s 8250
= 1 8235
+ 4418 1
+ 4417 1
s 8254
= 8253 8255
spec 11 2801 1135
spec 8256 806 8257
refl 8232
law 8259
subst 8252 8232 8251 8258 8260
= 8248 193
* 8246 1
+ 234 251
= 8263 8264
+ 226 5
* 8266 1
* 226 1
+ 8268 59
= 8267 8269
all 8270
spec 80 246 1135
spec 8271 168 8272
spec 8265 362 8273
refl 8245
law 8275
subst 8262 8244 8250 8274 8276
subst 8249 8251 8232 8261 8277
* 1 449
s 8279
= 3497 8280
+ 246 17
s 8282
= 1 8246
addS 246 17
law 8285
refl 8243
law 8287
subst 8284 8243 8283 8286 8288
= 226 193
+ 223 112
= 1 8291
refl 8282
law 8293
subst 8292 8282 127 1135 8294
refl 223
law 8296
subst 8290 127 8282 8295 8297
subst 5678 8283 8243 8289 8298
refl 3468
law 8300
subst 8281 223 8243 8299 8301
subst 8242 8245 8232 8278 8302
subst 8241 3468 8232 8303 8301
refl 8234
law 8305
subst 8240 8232 3468 8304 8306
+ 8214 8225
s 8308
+ 8216 8228
s 8310
= 8311 193
= 1 8236
* 8235 1
* 4418 1
* 3381 1
+ 8315 8316
= 8314 8317
+ 8184 5
* 8319 1
* 8184 1
+ 8321 59
= 8320 8322
all 8323
spec 80 2802 1135
spec 8324 806 8325
spec 8318 8205 8326
refl 8233
law 8328
subst 8313 8233 8308 8327 8329
refl 8309
law 8331
subst 8312 8308 8233 8330 8332
addS 8214 8225
law 8334
subst 8231 8309 8234 8333 8335
subst 8231 8234 8210 8307 8336
+ 8216 193
= 8223 8338
= 1 8228
= 8228 1
* 168 8203
* 362 8204
* 8342 8343
* 449 8195
* 1 8345
= 8346 8221
* 246 8194
= 1 8348
= 8348 1
* 168 5
* 246 8351
* 246 17
* 223 8353
= 8354 234
refl 8352
law 8356
subst 8355 8351 362 1135 8357
+ 7854 2227
+ 6150 8359
+ 5 8360
= 1 8354
= 8354 1
+ 5 6150
* 6290 8364
* 5648 6133
= 8366 1
+ 8364 8359
+ 6133 1
+ 17 7548
= 8369 8370
spec 5411 6150 5412
spec 8371 8359 8372
* 51 8364
* 112 8364
+ 8374 8375
* 51 6133
* 127 6133
+ 8377 8378
= 8379 1
+ 8364 8375
+ 6133 8378
= 8382 8369
= 8378 1
+ 2227 7854
+ 1 2518
= 7516 8386
spec 15 2227 1135
spec 8387 7854 8388
* 112 6150
+ 148 8390
* 127 6129
+ 146 8392
= 8393 1
+ 2227 8390
+ 2518 8392
= 8396 7516
= 8392 1
* 5 662
* 17 6123
= 8400 70
refl 8399
law 8402
subst 8401 662 6129 6544 8403
* 2227 17
* 2518 1
* 17 1836
= 8406 8407
spec 7584 112 7585
spec 8408 17 8409
* 148 17
* 146 112
= 8412 548
refl 8411
law 8414
subst 8413 148 2227 6878 8415
= 1 8412
* 146 1
* 127 70
= 8418 8419
spec 6853 5 6854
spec 8420 17 8421
subst 8417 8411 8390 8422 8415
subst 8398 8411 8405 8416 8423
subst 8398 8405 8399 8410 8424
subst 8398 8399 7854 8404 8425
refl 8395
law 8427
subst 8397 8390 7854 8426 8428
+ 1 8392
= 8393 8430
refl 8391
law 8432
subst 8431 148 2227 6878 8433
subst 8394 8395 8385 8429 8434
* 127 25
+ 146 1836
= 8436 8437
all 1852
spec 74 112 1135
spec 8439 5 8440
spec 8438 6150 8441
subst 8384 8391 8385 8435 8442
subst 8384 8385 8359 8389 8443
refl 8381
law 8445
subst 8383 8375 8359 8444 8446
+ 1 8378
= 8379 8448
= 8377 1
* 51 6150
+ 343 8451
+ 2695 6924
= 8453 1
+ 5 8451
+ 17 6924
= 8456 25
spec 56 6150 1135
refl 8455
law 8459
subst 8457 8451 6150 8458 8460
+ 1 6924
= 8453 8462
refl 8452
law 8464
subst 8463 343 5 6938 8465
subst 8454 8455 8364 8461 8466
spec 6945 6150 6951
subst 8450 8452 8364 8467 8468
refl 8376
law 8470
subst 8449 8374 8364 8469 8471
subst 8380 8381 8368 8447 8472
spec 7046 8364 7047
subst 8367 8376 8368 8473 8474
subst 8367 8368 8361 8373 8475
* 6290 8351
* 5648 8353
= 8478 7044
= 8353 1
* 8074 5
* 6290 17
= 8482 1
+ 343 69
+ 2695 662
= 8485 1
+ 5 69
+ 17 662
= 8488 25
refl 8487
law 8490
subst 8489 69 6150 7755 8491
= 8485 7879
refl 8484
law 8494
subst 8493 343 5 6938 8495
subst 8486 8487 8364 8492 8496
= 7025 7028
spec 5670 17 5671
spec 8498 5 8499
subst 8483 8484 8364 8497 8500
= 8353 7484
= 246 1
spec 3942 51 3943
= 1 6498
= 6498 1
= 6503 193
add0 17
law 8508
refl 8098
law 8510
subst 8507 8097 17 8509 8511
addS 17 0
law 8513
subst 8506 8098 168 8512 8514
refl 8092
law 8516
subst 8505 8092 168 8515 8517
subst 8503 8092 8074 8504 8518
refl 8351
law 8520
subst 8502 168 8074 8519 8521
subst 8480 8481 8364 8501 8522
refl 8477
law 8524
subst 8479 8351 8364 8523 8525
* 1 8353
= 8354 8527
subst 8528 246 6290 6516 8357
subst 8363 8477 8365 8526 8529
subst 8363 8365 8361 8476 8530
subst 8362 8352 8361 8531 8357
+ 5 2227
* 8074 8533
+ 17 2518
* 6290 8535
= 8536 1
+ 6150 7854
+ 8533 8538
+ 6129 7953
+ 8535 8540
= 8541 1
+ 2227 8538
+ 5 8543
+ 2518 8540
+ 17 8545
= 8546 25
= 8545 1
+ 6150 8385
+ 2518 7953
+ 6129 8550
= 8551 7548
refl 8549
law 8553
subst 8552 8385 8359 8389 8554
+ 2518 7548
+ 6129 7516
= 8556 8557
+ 989 8
+ 989 1
+ 5 8560
= 8559 8561
all 8562
spec 34 2227 1135
spec 8563 6150 8564
spec 8558 7854 8565
subst 8548 8549 8360 8555 8566
refl 8544
law 8568
subst 8547 8543 8360 8567 8569
+ 8535 1
+ 17 7516
= 8571 8572
spec 5411 2227 5412
spec 8573 8538 8574
subst 8542 8544 8361 8570 8575
* 51 8533
* 17 8533
+ 8577 8578
* 51 8535
* 112 8535
+ 8580 8581
= 8582 1
+ 8533 8578
+ 8535 8581
= 8585 8571
= 8581 1
+ 69 7989
* 112 2518
+ 662 8589
= 8590 1
+ 6150 7989
+ 6129 8589
= 8593 7548
= 8589 1
* 6150 112
spec 7622 112 7623
* 662 127
= 8598 1799
refl 7999
law 8600
subst 8599 69 6150 7755 8601
= 1 8598
spec 7897 112 7898
subst 8603 7999 7989 8604 8601
subst 8595 7999 8596 8602 8605
subst 8595 8596 7854 8597 8606
refl 8592
law 8608
subst 8594 7989 7854 8607 8609
+ 1 8589
= 8590 8611
refl 8588
law 8613
subst 8612 69 6150 7755 8614
subst 8591 8592 8538 8610 8615
* 112 25
+ 662 606
= 8617 8618
spec 6349 5 6350
spec 8619 2227 8620
subst 8587 8588 8538 8616 8621
refl 8584
law 8623
subst 8586 8578 8538 8622 8624
+ 1 8581
= 8582 8626
= 8580 1
+ 343 7658
* 51 2518
+ 2695 8630
= 8631 1
+ 5 7658
+ 17 8630
= 8634 25
spec 56 2227 1135
refl 8633
law 8637
subst 8635 7658 2227 8636 8638
+ 1 8630
= 8631 8640
refl 8629
law 8642
subst 8641 343 5 6938 8643
subst 8632 8633 8533 8639 8644
spec 6945 2227 6951
subst 8628 8629 8533 8645 8646
refl 8579
law 8648
subst 8627 8577 8533 8647 8649
subst 8583 8584 8539 8625 8650
spec 8498 8533 8499
subst 8537 8579 8539 8651 8652
subst 8537 8539 8361 8576 8653
* 8074 8203
* 6290 8194
= 8656 7025
= 8194 1
* 6290 5
* 5648 17
= 8660 1
+ 343 148
+ 2695 146
= 8663 1
+ 5 148
+ 17 146
= 8666 25
refl 8665
law 8668
subst 8667 148 2227 6878 8669
+ 1 146
= 8663 8671
refl 8662
law 8673
subst 8672 343 5 6938 8674
subst 8664 8665 8533 8670 8675
spec 7046 5 7047
subst 8661 8662 8533 8676 8677
= 8194 7484
refl 8203
law 8680
subst 8679 246 6290 6516 8681
subst 8658 8659 8533 8678 8682
refl 8655
law 8684
subst 8657 8203 8533 8683 8685
* 1 8194
= 8348 8687
refl 8342
law 8689
subst 8688 168 8074 8519 8690
subst 8350 8655 8534 8686 8691
subst 8350 8534 8361 8654 8692
subst 8350 8361 8352 8532 8693
subst 8350 8352 2801 8358 8694
subst 8349 8342 2801 8695 8690
* 4417 1
= 8697 8221
= 1 8345
= 8345 1
* 362 246
* 8701 2801
* 449 223
* 8703 4417
* 1 4417
= 8704 8705
* 449 1
= 8707 8279
spec 66 362 1135
spec 8708 246 8709
refl 8702
law 8711
subst 8706 8701 2801 8710 8712
= 1 8704
* 8703 1
* 449 234
= 8715 8716
* 501 5
* 8718 1
* 501 59
= 8719 8720
all 8721
spec 86 362 1135
spec 8722 246 8723
spec 8717 2801 8724
subst 8714 8702 8343 8725 8712
subst 8700 8702 8161 8713 8726
refl 8343
law 8728
subst 8699 8343 8161 8727 8729
refl 8162
law 8731
subst 8698 8161 8343 8730 8732
subst 8347 2801 8342 8696 8733
* 8194 1
* 3381 8735
* 8348 8707
= 8736 8737
* 3427 59
* 501 1
* 231 8740
= 8739 8741
all 8742
* 226 17
* 8744 59
* 521 70
= 8745 8746
all 8747
all 8748
spec 668 168 1135
spec 8749 362 8750
spec 8743 8203 8751
spec 8738 8204 8752
subst 8341 8344 8162 8734 8753
refl 8225
law 8755
subst 8340 8225 8162 8754 8756
refl 8219
law 8758
subst 8339 8162 8225 8757 8759
subst 8224 8227 8210 8337 8760
+ 8216 1
= 8217 8762
refl 8215
law 8764
subst 8763 8160 8163 1135 8765
subst 8218 8219 8210 8761 8766
+ 8196 1
* 4418 8768
+ 8216 8315
= 8769 8770
* 8184 8
+ 8185 8321
= 8772 8773
all 8774
spec 74 2802 1135
spec 8775 8205 8776
spec 8771 1 8777
subst 8213 8215 8210 8767 8778
mp 8211 8212 8779
intro 8780
mp 8202 8207 8781
intro 8782
mp 8193 1135 8783
intro 8784
gen 8785
mp 8166 8182 8786
intro 8787
dne 8788
mp 8159 1135 8789
intro 8790
gen 8791
mp 8057 8150 8792
intro 8793
dne 8794
mp 8054 1135 8795
intro 8796
gen 8797
mp 218 1135 8798
intro 8799
dne 8800
intro 8801
intro 8802
intro 8803
intro 8804
gen 8805
gen 8806
gen 8807
gen 8808
mp 710 8044 8809
intro 8810
* 6123 69
= 8812 1
* 112 83
* 112 69
* 127 8815
= 8816 1
* 112 6451
* 146 148
= 1 8819
spec 8420 70 8421
refl 664
law 8822
subst 8820 664 8818 8821 8823
= 8816 1836
= 8815 1
* 17 148
= 1 8827
= 8827 1
= 8827 70
refl 6451
law 8831
subst 8830 70 7484 7608 8832
subst 8829 7987 7850 8008 8833
subst 8828 6451 7850 8834 8832
* 17 64
= 8390 1
* 1 69
= 8399 59
refl 8838
law 8840
subst 8839 69 6150 7755 8841
* 7484 5
spec 7600 5 7601
* 70 5
= 8411 7484
refl 8845
law 8847
subst 8846 70 7484 7608 8848
= 1 8411
spec 7583 5 7613
subst 8850 8845 8836 8851 8848
subst 8837 8845 8843 8849 8852
subst 8837 8843 8838 8844 8853
subst 8837 8838 7850 8842 8854
= 8815 606
refl 83
law 8857
subst 8856 59 64 7576 8858
subst 8826 8836 7850 8855 8859
subst 8826 7850 6451 8835 8860
refl 8814
law 8862
subst 8825 83 6451 8861 8863
subst 8817 8818 664 8824 8864
spec 6852 59 6855
subst 8813 8814 664 8865 8866
gen 8867
gen 8868
gen 8869
gen 8870
mp 669 8811 8871
intro 8872
spec 651 1 1135
mp 597 8874 1135
* 168 1
* 17 1816
s 8877
= 8876 8878
imp 8879 89
all 8880
imp 8881 89
s 59
* 6 8883
= 8884 655
spec 8880 8883 1135
s 64
* 193 8887
* 1 1786
s 8889
= 8888 8890
subst 3069 5 193 1135 3071
* 6 5
s 8893
* 3053 8894
= 8895 1
+ 1786 8889
+ 1786 8897
+ 1786 8898
+ 1 8899
+ 1 8900
+ 1 8901
+ 51 8902
+ 51 8903
* 193 193
* 193 8905
s 8906
* 6 6
* 6 8908
s 8909
= 1 8910
= 8910 1
+ 8903 51
+ 653 654
+ 653 8914
+ 653 8915
+ 5 8916
+ 5 8917
+ 5 8918
+ 51 8919
+ 8920 51
= 8921 1
+ 8902 51
+ 51 8923
+ 8919 51
+ 51 8925
= 8926 415
= 8925 1
+ 51 8901
+ 1 8929
spec 6981 8901 6983
+ 8901 51
+ 1 8932
+ 8918 51
+ 5 8934
= 8935 8
= 8934 1
+ 51 8900
+ 1 8938
spec 6981 8900 6983
+ 8900 51
+ 1 8941
+ 8917 51
+ 5 8943
= 8944 8
= 8943 1
+ 51 8899
+ 1 8947
spec 6981 8899 6983
+ 8899 51
+ 1 8950
+ 8916 51
+ 5 8952
= 8953 8
= 8952 1
+ 51 8898
+ 1786 8956
+ 653 415
+ 51 1912
= 8958 8959
+ 1816 1
+ 5 8961
= 1819 8962
all 8963
spec 34 1786 1135
spec 8964 51 8965
spec 8960 8898 8966
+ 8898 51
+ 1786 8968
+ 8915 51
+ 653 8970
= 8971 1912
= 8970 1
+ 51 8897
+ 1786 8974
spec 8960 8897 8966
+ 8897 51
+ 1786 8977
+ 8914 51
+ 653 8979
= 8980 1912
= 8979 1
+ 51 8889
+ 1786 8983
spec 8960 8889 8966
+ 8889 51
+ 1786 8986
+ 654 51
+ 653 8988
= 8989 1912
+ 654 1
+ 1 654
= 8991 8992
spec 15 8889 1135
spec 8993 51 8994
refl 8987
law 8996
subst 8990 8986 8983 8995 8997
+ 8914 1
+ 653 8991
= 8999 9000
spec 1821 8889 1822
spec 9001 51 9002
subst 8982 8987 8984 8998 9003
subst 8982 8984 8974 8985 9004
refl 8978
law 9006
subst 8981 8977 8974 9005 9007
+ 8915 1
+ 653 8999
= 9009 9010
spec 1821 8897 1822
spec 9011 51 9012
subst 8973 8978 8975 9008 9013
subst 8973 8975 8956 8976 9014
refl 8969
law 9016
subst 8972 8968 8956 9015 9017
+ 8916 1
+ 653 9009
= 9019 9020
spec 1821 8898 1822
spec 9021 51 9022
subst 8955 8969 8957 9018 9023
subst 8955 8957 8947 8967 9024
refl 8951
law 9026
subst 8954 8950 8947 9025 9027
+ 8917 1
+ 5 9019
= 9029 9030
spec 22 8899 2003
spec 9031 51 9032
subst 8946 8951 8948 9028 9033
subst 8946 8948 8938 8949 9034
refl 8942
law 9036
subst 8945 8941 8938 9035 9037
+ 8918 1
+ 5 9029
= 9039 9040
spec 22 8900 2003
spec 9041 51 9042
subst 8937 8942 8939 9038 9043
subst 8937 8939 8929 8940 9044
refl 8933
law 9046
subst 8936 8932 8929 9045 9047
+ 8919 1
+ 5 9039
= 9049 9050
spec 22 8901 2003
spec 9051 51 9052
subst 8928 8933 8930 9048 9053
subst 8928 8930 8903 8931 9054
refl 8924
law 9056
subst 8927 8923 8903 9055 9057
+ 8920 1
+ 51 9049
= 9059 9060
spec 7531 8902 7532
spec 9061 51 9062
subst 8922 8924 8904 9058 9063
s 8903
= 1 8921
+ 8903 0
s 9067
+ 8920 0
s 9069
= 9070 193
add0 8903
law 9072
refl 9068
law 9074
subst 9071 9067 8903 9073 9075
addS 8903 0
law 9077
subst 8922 9068 9065 9076 9078
refl 8913
law 9080
subst 9066 8913 9065 9079 9081
= 8910 193
= 8909 1
+ 1 1786
+ 1 9085
+ 51 9086
* 415 9087
+ 5 653
+ 5 9089
+ 51 9090
* 5666 9091
= 9092 1
+ 1 8898
+ 9087 9094
+ 5 8915
+ 9091 9096
= 9097 1
+ 9086 9094
+ 51 9099
+ 9090 9096
+ 51 9101
= 9102 415
= 9101 1
+ 9085 9094
+ 1 9105
+ 9089 9096
+ 5 9107
= 9108 8
= 9107 1
+ 1786 9094
+ 1 9111
+ 653 9096
+ 5 9113
= 9114 8
+ 653 8
+ 5 1912
= 9116 9117
spec 8964 1 8965
spec 9118 8898 9119
refl 9112
law 9121
subst 9115 9111 8900 9120 9122
+ 9089 1
= 9124 9117
spec 22 1786 2003
spec 9125 9094 9126
subst 9110 9112 8901 9123 9127
refl 9106
law 9129
subst 9109 9105 8901 9128 9130
+ 9090 1
+ 5 9124
= 9132 9133
spec 22 9085 2003
spec 9134 9094 9135
subst 9104 9106 8902 9131 9136
refl 9100
law 9138
subst 9103 9099 8902 9137 9139
+ 9091 1
+ 51 9132
= 9141 9142
spec 7531 9086 7532
spec 9143 9094 9144
subst 9098 9100 8903 9140 9145
* 51 9087
* 1 9087
+ 9147 9148
* 51 9091
* 5 9091
+ 9150 9151
= 9152 1
+ 9087 9148
+ 9091 9151
= 9155 9141
= 9151 1
* 1 9086
+ 52 9158
* 5 9090
+ 5504 9160
= 9161 1
+ 1 9158
+ 5 9160
= 9164 8
= 9160 1
* 1 9085
+ 1786 9167
* 5 9089
+ 653 9169
= 9170 1912
spec 1869 1786 1871
refl 9168
law 9173
subst 9171 9167 8897 9172 9174
spec 1869 9085 1871
subst 9166 9168 8898 9175 9176
refl 9163
law 9178
subst 9165 9158 8898 9177 9179
+ 1 9160
= 9161 9181
refl 9159
law 9183
subst 9182 52 1 5565 9184
subst 9162 9163 9094 9180 9185
spec 5572 9086 5573
subst 9157 9159 9094 9186 9187
refl 9154
law 9189
subst 9156 9148 9094 9188 9190
+ 1 9151
= 9152 9192
= 9150 1
* 51 9086
+ 2197 9195
* 51 9090
+ 2197 9197
= 9198 1
+ 51 9195
+ 51 9197
= 9201 415
= 9197 1
* 51 9085
+ 55 9204
* 51 9089
+ 343 9206
= 9207 1
+ 1 9204
+ 5 9206
= 9210 8
= 9206 1
* 51 1786
+ 55 9213
* 51 653
+ 343 9215
= 9216 1
+ 1 9213
+ 5 9215
= 9219 8
spec 56 1786 1135
refl 9218
law 9222
subst 9220 9213 1786 9221 9223
+ 1 9215
= 9216 9225
refl 9214
law 9227
subst 9226 55 1 2120 9228
subst 9217 9218 9085 9224 9229
spec 6949 1 6950
spec 6948 1786 9231
subst 9212 9214 9085 9230 9232
refl 9209
law 9234
subst 9211 9204 9085 9233 9235
+ 1 9206
= 9207 9237
refl 9205
law 9239
subst 9238 55 1 2120 9240
subst 9208 9209 9086 9236 9241
spec 6948 9085 9231
subst 9203 9205 9086 9242 9243
refl 9200
law 9245
subst 9202 9195 9086 9244 9246
+ 1 9197
= 9198 9248
refl 9196
law 9250
subst 9249 2197 51 2280 9251
subst 9199 9200 9087 9247 9252
spec 7676 9086 7677
subst 9194 9196 9087 9253 9254
refl 9149
law 9256
subst 9193 9147 9087 9255 9257
subst 9153 9154 9095 9191 9258
spec 5670 1 5671
spec 5669 9087 9260
subst 9093 9149 9095 9259 9261
subst 9093 9095 8903 9146 9262
* 415 8905
* 5666 8908
= 9265 5667
= 8908 1
* 415 415
* 5666 5666
= 9269 1
+ 415 9085
spec 7530 9085 8118
* 1 415
+ 7674 9273
* 51 5666
* 5 5666
+ 9275 9276
= 9277 1
+ 415 9273
+ 5666 9276
= 9280 7529
= 9276 1
+ 52 1786
+ 5504 653
+ 1 653
= 9284 9285
refl 9283
law 9287
subst 9286 52 1 5565 9288
spec 5572 1 5573
subst 9282 9283 9085 9289 9290
refl 9279
law 9292
subst 9281 9273 9085 9291 9293
+ 1 9276
= 9277 9295
= 9275 1
+ 2197 343
= 9298 1
+ 51 55
+ 51 343
= 9301 415
refl 9300
law 9303
subst 9302 55 1 2120 9304
+ 1 343
= 9298 9306
refl 7675
law 9308
subst 9307 2197 51 2280 9309
subst 9299 9300 415 9305 9310
spec 7676 1 7677
subst 9297 7675 415 9311 9312
refl 9274
law 9314
subst 9296 7674 415 9313 9315
subst 9278 9279 9271 9294 9316
spec 5669 415 9260
subst 9270 9274 9271 9317 9318
subst 9270 9271 9087 9272 9319
* 415 193
* 5666 6
= 9322 5667
refl 9321
law 9324
subst 9323 193 415 8139 9325
* 1 6
= 8908 9327
refl 8905
law 9329
subst 9328 193 415 8139 9330
subst 9267 9321 9268 9326 9331
subst 9267 9268 9087 9320 9332
refl 9264
law 9334
subst 9266 8905 9087 9333 9335
* 1 8908
= 8909 9337
refl 8906
law 9339
subst 9338 193 415 8139 9340
subst 9084 9264 9088 9336 9341
subst 9084 9088 8903 9263 9342
refl 8907
law 9344
subst 9083 8906 8903 9343 9345
subst 8912 9065 8913 9082 9346
subst 8912 8913 8904 9064 9347
subst 8911 8907 8904 9348 9345
+ 51 415
+ 51 9085
* 9350 9351
+ 51 5666
+ 51 9089
* 9353 9354
= 9355 1
+ 1 9094
+ 51 9357
+ 9351 9358
+ 5 9096
+ 51 9360
+ 9354 9361
= 9362 1
+ 9085 9358
+ 51 9364
+ 9089 9361
+ 51 9366
= 9367 415
= 9366 1
+ 1786 9358
+ 1 9370
+ 653 9361
+ 5 9372
= 9373 8
= 9372 1
+ 1786 9357
+ 51 9376
+ 653 9360
+ 51 9378
= 9379 415
= 9378 1
spec 9118 9094 9119
subst 9381 9112 8901 9123 9382
refl 9377
law 9384
subst 9380 9376 8901 9383 9385
spec 8960 9357 8966
subst 9375 9377 8929 9386 9387
refl 9371
law 9389
subst 9374 9370 8929 9388 9390
spec 9125 9358 9126
subst 9369 9371 8930 9391 9392
subst 9369 8930 8903 8931 9393
refl 9365
law 9395
subst 9368 9364 8903 9394 9396
+ 9354 1
+ 51 9124
= 9398 9399
spec 7531 9085 7532
spec 9400 9358 9401
subst 9363 9365 8904 9397 9402
* 51 9351
* 415 9351
+ 9404 9405
* 51 9354
* 5666 9354
+ 9407 9408
= 9409 1
+ 9351 9405
+ 9354 9408
= 9412 9398
= 9408 1
+ 1 8897
+ 9351 9415
+ 5 8914
+ 9354 9417
= 9418 1
+ 9085 9415
+ 51 9420
+ 9089 9417
+ 51 9422
= 9423 415
= 9422 1
+ 1786 9415
+ 1 9426
+ 653 9417
+ 5 9428
= 9429 8
spec 9118 8897 9119
refl 9427
law 9432
subst 9430 9426 9094 9431 9433
spec 9125 9415 9126
subst 9425 9427 9357 9434 9435
refl 9421
law 9437
subst 9424 9420 9357 9436 9438
spec 9400 9415 9401
subst 9419 9421 9358 9439 9440
* 1 9351
+ 9404 9442
* 5 9354
+ 9407 9444
= 9445 1
+ 9351 9442
+ 9354 9444
= 9448 9398
= 9444 1
+ 52 9167
+ 5504 9169
= 9452 1
+ 1 9167
+ 5 9169
= 9455 8
refl 9454
law 9457
subst 9456 9167 8897 9172 9458
+ 1 9169
= 9452 9460
refl 9451
law 9462
subst 9461 52 1 5565 9463
subst 9453 9454 9415 9459 9464
spec 5572 9085 5573
subst 9450 9451 9415 9465 9466
refl 9447
law 9468
subst 9449 9442 9415 9467 9469
+ 1 9444
= 9445 9471
= 9407 1
+ 2197 9204
+ 2197 9206
= 9475 1
+ 51 9204
+ 51 9206
= 9478 415
refl 9477
law 9480
subst 9479 9204 9085 9233 9481
= 9475 9237
refl 9474
law 9484
subst 9483 2197 51 2280 9485
subst 9476 9477 9351 9482 9486
spec 7676 9085 7677
subst 9473 9474 9351 9487 9488
refl 9443
law 9490
subst 9472 9404 9351 9489 9491
subst 9446 9447 9416 9470 9492
spec 5669 9351 9260
subst 9414 9443 9416 9493 9494
subst 9414 9416 9358 9441 9495
refl 9411
law 9497
subst 9413 9405 9358 9496 9498
+ 1 9408
= 9409 9500
refl 9406
law 9502
subst 9501 9404 9351 9489 9503
subst 9410 9411 9359 9499 9504
* 9353 1
+ 55 5667
= 9506 9507
spec 5670 415 5671
spec 9508 9351 9509
subst 9356 9406 9359 9505 9510
subst 9356 9359 8904 9403 9511
* 193 1
s 9513
* 9350 9514
* 9353 8894
= 9516 9506
= 8894 1
+ 9085 51
+ 9089 51
= 9520 1
+ 51 1786
+ 1 9522
spec 6981 1786 6983
+ 1786 51
+ 1 9525
+ 653 51
+ 5 9527
= 9528 8
= 1912 9285
spec 15 1786 1135
spec 9530 51 9531
refl 9526
law 9533
subst 9529 9525 9522 9532 9534
spec 9125 51 9126
subst 9521 9526 9523 9535 9536
subst 9521 9523 9351 9524 9537
s 9085
= 1 9520
+ 9085 0
s 9541
+ 9089 0
s 9543
= 9544 193
add0 9085
law 9546
refl 9542
law 9548
subst 9545 9541 9085 9547 9549
addS 9085 0
law 9551
subst 9521 9542 9539 9550 9552
refl 9519
law 9554
subst 9540 9519 9539 9553 9555
= 8894 193
= 8893 1
* 415 1
* 5666 5
= 9560 1
+ 55 1786
+ 343 653
= 9563 9285
refl 9562
law 9565
subst 9564 55 1 2120 9566
spec 5669 1 9260
subst 9561 9562 9085 9567 9568
= 8893 64
refl 9513
law 9571
subst 9570 193 415 8139 9572
subst 9558 9559 9085 9569 9573
refl 9514
law 9575
subst 9557 9513 9085 9574 9576
subst 9518 9539 9519 9556 9577
subst 9518 9519 9351 9538 9578
refl 9515
law 9580
subst 9517 9514 9351 9579 9581
* 1 8894
= 8895 9583
s 193
= 3053 1
+ 415 51
+ 5666 51
= 9588 1
+ 51 2307
+ 51 8090
= 9591 415
refl 9590
law 9593
subst 9592 2307 415 8123 9594
spec 7530 51 8118
subst 9589 9590 9350 9595 9596
s 415
= 1 9588
+ 415 0
s 9600
+ 5666 0
s 9602
= 9603 193
add0 415
law 9605
refl 9601
law 9607
subst 9604 9600 415 9606 9608
addS 415 0
law 9610
subst 9589 9601 9598 9609 9611
refl 9587
law 9613
subst 9599 9587 9598 9612 9614
= 3053 193
refl 9585
law 9617
subst 9616 193 415 8139 9618
subst 9586 9598 9587 9615 9619
subst 9586 9587 9350 9597 9620
* 9585 9514
refl 9622
law 9623
subst 9584 9585 9350 9621 9624
subst 8896 9515 9352 9582 9625
subst 8896 9352 8904 9512 9626
subst 8896 8904 8907 9349 9627
subst 8891 193 5 8892 9628
mp 8885 8886 9629
intro 9630
mp 8882 1135 9631
intro 9632
gen 9633
mp 196 8875 9634
intro 9635
dne 9636
intro 9637
gen 9638
mp 661 8873 9639
intro 9640
spec 198 1 1135
imp 1137 89
imp 597 9643
spec 189 0 1135
spec 9644 1 9645
mp 597 9646 1135
subst 1143 1 0 1135 1175
mp 1137 9647 9648
intro 9649
mp 192 9642 9650
intro 9651
gen 9652
mp 652 9641 9653
intro 9654
= 8 246
imp 9656 89
all 9657
imp 9658 89
imp 9659 636
imp 597 9660
all 9661
imp 9662 640
imp 9663 89
imp 9664 89
imp 597 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 648 9670
all 9671
= 8 0
imp 9673 89
all 9674
imp 9675 89
imp 9676 636
imp 597 9677
all 9678
imp 9679 200
imp 9680 89
imp 9681 89
imp 597 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
ind 648
= 59 168
imp 9689 89
all 9690
imp 9691 89
imp 9676 9692
imp 597 9693
all 9694
imp 102 89
imp 9695 9696
imp 9697 89
imp 9698 89
imp 419 9699
imp 9700 89
spec 9685 193 1135
mp 419 1135 8059
= 415 0
imp 9704 89
all 9705
imp 9706 89
spec 181 0 1135
imp 108 597
imp 593 9709
all 9710
spec 125 51 1135
spec 9711 1 9712
spec 9710 0 9713
mp 597 9714 1135
mp 9676 9715 1135
mp 9707 9708 9716
intro 9717
dne 9718
intro 9719
intro 9720
gen 9721
mp 9695 1135 9722
mp 102 9723 4793
intro 9724
mp 9698 9703 9725
intro 9726
mp 9701 9702 9727
intro 9728
mp 9687 9688 9729
= 8 223
imp 9731 89
all 9732
imp 9733 89
imp 9734 636
imp 597 9735
all 9736
imp 853 89
imp 9737 9738
imp 9739 89
imp 9740 89
imp 597 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
* 5 168
= 415 9747
imp 9748 89
all 9749
imp 9750 89
* 17 246
= 59 9752
imp 9753 89
all 9754
imp 9755 89
imp 9659 9756
imp 597 9757
all 9758
= 113 9747
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
imp 9759 9764
imp 9765 89
imp 9766 89
imp 9751 9767
imp 9768 89
spec 9744 9327 1135
= 415 168
imp 9771 89
all 9772
imp 9773 89
spec 604 1 1135
spec 603 6 9775
mp 597 9776 1135
spec 419 5 1135
mp 9774 9777 9778
mp 9751 1135 9779
= 1 168
imp 9781 89
= 70 112
imp 9783 89
all 9784
imp 9785 89
= 70 148
imp 9787 89
all 9788
imp 9789 89
imp 9786 9790
spec 617 1 1135
spec 616 5 9792
spec 9791 168 9793
imp 677 725
imp 597 9795
spec 9796 1 1135
mp 597 9797 1135
spec 619 17 7364
spec 209 168 7362
mp 9659 9800 1135
mp 9782 9801 1135
mp 263 9799 9802
mp 632 9798 9803
mp 636 9794 9804
mp 9756 1135 9805
intro 9806
= 64 9747
spec 9754 5 1135
= 7484 9752
subst 1143 1 168 1135 1175
* 1 246
= 251 9812
spec 66 168 1135
spec 9813 5 9814
subst 9810 168 1 9811 9815
mp 9808 9809 9816
intro 9817
mp 9756 1135 9818
intro 9819
mp 9782 9807 9820
intro 9821
dne 9822
intro 9823
intro 9824
gen 9825
mp 9759 1135 9826
= 8 9747
imp 9828 89
all 9829
imp 9830 89
spec 3935 1 3936
spec 4973 9327 9832
mp 121 9833 1135
spec 627 1 1135
spec 626 6 9835
mp 9774 9836 9778
mp 9831 9834 9837
mp 9763 9827 9838
intro 9839
mp 9766 9780 9840
intro 9841
mp 9769 9770 9842
intro 9843
intro 9844
mp 121 1135 1135
intro 9846
intro 9847
mp 641 1135 9848
intro 9849
dne 9850
mp 121 9845 9851
intro 9852
mp 639 1135 1135
intro 9854
intro 9855
mp 641 1135 9856
intro 9857
dne 9858
mp 639 9853 9859
intro 9860
mp 642 1135 1135
intro 9862
intro 9863
mp 644 1135 9864
intro 9865
dne 9866
mp 642 9861 9867
intro 9868
mp 644 1135 4116
intro 9870
dne 9871
mp 597 9869 9872
intro 9873
mp 645 9874 1135
mp 9746 1135 9875
intro 9876
gen 9877
mp 647 1135 9878
intro 9879
dne 9880
intro 9881
gen 9882
mp 9672 9730 9883
gen 9884
mp 650 9655 9885
intro 9886
+ 5507 1
= 9888 69
imp 9889 89
all 9890
imp 9891 89
= 25 5507
imp 9893 89
all 9894
imp 9895 89
= 113 6335
imp 9897 89
all 9898
imp 9899 89
+ 6335 1
= 9901 5
imp 9902 89
all 9903
imp 9904 89
imp 9905 121
imp 9900 9906
spec 4974 5504 4975
spec 9907 59 9908
= 5 5504
imp 1136 121
spec 110 5 1135
spec 9911 5504 9912
= 1 5507
refl 5504
law 9915
subst 9914 5504 5 5530 9916
mp 9910 9913 9917
mp 9896 9909 9918
= 9901 148
imp 9920 89
all 9921
imp 9922 89
imp 597 9923
imp 7172 9924
= 147 6346
imp 9926 89
all 9927
imp 9928 89
imp 108 9929
imp 5014 9930
all 9931
= 1126 112
imp 9933 89
all 9934
imp 9935 89
* 225 17
+ 9937 1
= 9938 148
imp 9939 89
all 9940
imp 9941 89
imp 108 9942
imp 9936 9943
all 9944
all 9945
spec 157 5 1135
spec 9946 5 9947
spec 9932 51 9948
spec 9925 1 9949
mp 4151 9950 4153
mp 597 9951 1135
mp 9892 9919 9952
intro 9953
gen 9954
gen 9955
mp 628 9887 9956
intro 9957
+ 8092 1
= 9959 8090
imp 9960 89
all 9961
imp 9962 89
= 6215 18
imp 9964 89
all 9965
imp 9966 89
imp 9967 4971
all 9968
spec 166 5 1135
spec 9969 1 9970
spec 164 51 9971
= 169 8090
imp 9973 89
all 9974
imp 9975 89
= 9959 168
imp 9977 89
all 9978
imp 9979 89
+ 6498 1
= 9981 246
imp 9982 89
all 9983
imp 9984 89
= 9981 5
imp 9986 89
all 9987
imp 9988 89
imp 2343 9989
imp 9985 9990
+ 5679 1
= 9992 17
imp 9993 89
all 9994
imp 9995 89
= 9992 5
imp 9997 89
all 9998
imp 9999 89
imp 108 10000
imp 9996 10001
all 10002
spec 125 8090 1135
spec 10003 6 10004
spec 9991 2307 10005
= 8090 6
imp 8094 9989
spec 110 8090 1135
spec 10008 6 10009
refl 6
law 10011
subst 9781 6 5666 8111 10012
subst 8094 5666 6 10013 8091
mp 10007 10010 10014
mp 9980 10006 10015
= 7 8090
imp 10017 89
all 10018
imp 10019 89
= 386 168
imp 10021 89
all 10022
imp 10023 89
imp 186 2343
imp 10024 10025
spec 2356 193 2357
spec 10026 2307 10027
mp 173 10028 1135
= 193 2307
imp 8121 186
spec 110 193 1135
spec 10031 2307 10032
subst 8124 2307 415 8123 8137
subst 8121 415 2307 10034 8139
mp 10030 10033 10035
mp 10020 10029 10036
mp 9976 10016 10037
mp 9963 9972 10038
intro 10039
gen 10040
gen 10041
mp 621 9958 10042
intro 10043
= 1836 662
imp 10045 89
all 10046
imp 10047 89
* 112 64
= 10049 69
spec 10046 64 1135
* 127 6150
= 10052 1
* 606 5
* 6346 17
= 10055 7484
refl 10054
law 10057
subst 10056 606 17 1135 10058
= 1 10055
spec 6853 1 6854
spec 6381 5 10061
subst 10060 10054 10049 10062 10058
subst 10053 10054 69 10059 10063
mp 10050 10051 10064
intro 10065
mp 10048 1135 10066
intro 10067
gen 10068
mp 609 1135 10069
intro 10070
dne 10071
intro 10072
gen 10073
gen 10074
gen 10075
mp 618 10044 10076
intro 10077
+ 2197 1
= 10079 69
imp 10080 89
all 10081
imp 10082 89
= 415 2197
imp 10084 89
all 10085
imp 10086 89
= 10079 5
imp 10088 89
all 10089
imp 10090 89
imp 10091 597
imp 10087 10092
spec 9711 2197 9712
spec 10093 59 10094
= 51 2197
= 51 1
imp 10097 597
spec 110 51 1135
spec 10098 2197 10099
= 1 2197
refl 2197
law 10102
subst 10101 2197 51 2280 10103
mp 10096 10100 10104
mp 10087 10095 10105
= 10079 148
imp 10107 89
all 10108
imp 10109 89
imp 597 10110
imp 787 10111
= 5033 6346
imp 10113 89
all 10114
imp 10115 89
imp 108 10116
imp 673 10117
all 10118
spec 5048 5 5049
spec 10119 51 10120
spec 10112 1 10121
mp 593 10122 1135
mp 597 10123 1135
mp 10083 10106 10124
intro 10125
intro 10126
gen 10127
gen 10128
mp 605 10078 10129
intro 10130
= 224 2394
imp 10132 89
all 10133
imp 10134 89
+ 2399 127
= 17 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10135 10141
imp 10142 89
imp 10143 89
imp 2388 10144
imp 10145 89
imp 10146 89
imp 357 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
= 386 2394
imp 10156 89
all 10157
imp 10158 89
+ 2399 112
= 17 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10159 10165
imp 10166 89
imp 10167 89
imp 2388 10168
imp 10169 89
imp 10170 89
imp 357 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 104
imp 10155 10180
all 10181
all 10182
imp 587 10183
all 10184
imp 361 465
all 10186
all 10187
= 224 344
imp 10189 89
all 10190
imp 10191 89
+ 349 127
= 17 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10192 10198
imp 10199 89
imp 10200 89
imp 10188 10201
imp 10202 89
imp 10203 89
imp 357 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10188 399
imp 10213 89
imp 10214 89
imp 357 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 104
imp 10212 10224
all 10225
all 10226
ind 587
imp 361 517
all 10229
all 10230
imp 10231 399
imp 10232 89
imp 10233 89
imp 357 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 411
spec 413 17 1135
spec 10243 1 10244
mp 10223 10245 1135
subst 1143 1 51 10246 1175
spec 10243 5 10244
mp 10212 10248 1135
subst 1136 51 1 10247 10249
intro 10250
intro 10251
gen 10252
gen 10253
mp 10227 10228 10254
imp 2723 1620
all 10256
all 10257
= 386 3759
imp 10259 89
all 10260
imp 10261 89
+ 3764 112
= 17 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10262 10268
imp 10269 89
imp 10270 89
imp 10258 10271
imp 10272 89
imp 10273 89
imp 357 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
= 17 1799
imp 10283 89
imp 10282 10284
imp 10285 89
imp 10286 89
all 10287
= 386 2433
imp 10289 89
all 10290
imp 10291 89
+ 2438 112
= 17 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10292 10298
imp 10299 89
imp 10300 89
imp 2427 10301
imp 10302 89
imp 10303 89
imp 357 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 3968 1270
all 10313
all 10314
= 386 3951
imp 10316 89
all 10317
imp 10318 89
+ 3956 112
= 17 10320
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
imp 10319 10325
imp 10326 89
imp 10327 89
imp 10315 10328
imp 10329 89
imp 10330 89
imp 357 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
= 5 1843
imp 10340 89
imp 10339 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10312 10346
imp 448 1270
all 10348
all 10349
imp 10350 485
imp 10351 89
imp 10352 89
imp 357 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 500 1342
all 10362
all 10363
imp 10364 536
imp 10365 89
imp 10366 89
imp 357 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
= 5 5676
imp 10376 89
imp 10375 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10361 10382
all 10383
spec 558 112 1135
spec 10384 17 10385
spec 10347 5 10386
mp 10155 10387 1135
= 17 1843
imp 10389 89
imp 10339 10390
imp 10391 89
imp 10392 89
all 10393
= 224 2433
imp 10395 89
all 10396
imp 10397 89
+ 2438 127
= 17 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10398 10404
imp 10405 89
imp 10406 89
imp 2427 10407
imp 10408 89
imp 10409 89
imp 357 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 2499 89
imp 2547 10419
imp 10420 89
imp 10421 89
imp 357 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 2833 1342
all 10431
all 10432
* 2420 5
s 10434
= 386 10435
imp 10436 89
all 10437
imp 10438 89
* 1 10435
+ 10440 112
= 17 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10439 10446
imp 10447 89
imp 10448 89
imp 10433 10449
imp 10450 89
imp 10451 89
imp 357 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 10377
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10430 10465
imp 448 1342
all 10467
all 10468
imp 10469 485
imp 10470 89
imp 10471 89
imp 357 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
= 5 8279
imp 10481 89
imp 1727 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10480 10487
all 10488
spec 558 127 1135
spec 10489 112 10490
spec 10466 5 10491
mp 10418 10492 1135
= 112 17
= 5356 1
mp 10389 1135 1135
intro 10496
intro 10497
mp 10391 1135 10498
intro 10499
dne 10500
subst 1604 17 1843 10501 1740
= 5356 5676
= 224 3951
imp 10504 89
all 10505
imp 10506 89
+ 3956 127
= 17 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10507 10513
imp 10514 89
imp 10515 89
imp 10315 10516
imp 10517 89
imp 10518 89
imp 357 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
= 1650 10435
imp 10528 89
all 10529
imp 10530 89
+ 10440 225
= 17 10532
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10531 10537
imp 10538 89
imp 10539 89
imp 10433 10540
imp 10541 89
imp 10542 89
imp 357 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10460 1136
imp 10551 10552
= 169 1326
imp 10554 89
all 10555
imp 10556 89
imp 10557 1414
all 10558
all 10559
* 2500 5
s 10561
= 224 10562
imp 10563 89
all 10564
imp 10565 89
* 1 10562
+ 10567 127
= 17 10568
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 10566 10573
imp 10574 89
imp 10575 89
imp 10560 10576
imp 10577 89
imp 10578 89
imp 357 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
= 386 10562
imp 10588 89
all 10589
imp 10590 89
+ 10567 112
= 17 10592
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
imp 10591 10597
imp 10598 89
imp 10599 89
imp 10560 10600
imp 10601 89
imp 10602 89
imp 357 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 104
imp 10587 10612
all 10613
spec 10614 5 1135
spec 10553 1 10615
= 112 1020
imp 10617 89
imp 10527 10618
mp 10527 1135 1135
intro 10620
intro 10621
mp 10619 1135 10622
intro 10623
dne 10624
mp 10527 10616 10625
mp 10339 1135 1135
intro 10627
intro 10628
mp 10391 1135 10629
intro 10630
dne 10631
mp 10339 10626 10632
refl 1020
law 10634
subst 10503 5 1 10633 10635
subst 10495 1843 17 10502 10636
mp 10617 1135 1135
intro 10638
intro 10639
mp 10619 1135 10640
intro 10641
dne 10642
subst 1250 1020 17 10637 10643
mp 10494 1135 10644
intro 10645
gen 10646
mp 10394 10493 10647
intro 10648
dne 10649
mp 37 1135 10650
intro 10651
gen 10652
mp 10288 10388 10653
intro 10654
dne 10655
intro 10656
intro 10657
gen 10658
gen 10659
intro 10660
gen 10661
mp 10185 10255 10662
gen 10663
mp 589 10131 10664
intro 10665
imp 10288 89
= 112 1843
imp 10668 89
imp 10339 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
s 8744
= 7 10675
imp 10676 89
all 10677
imp 10678 89
* 1 10675
+ 10680 5
= 112 10681
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 10679 10686
imp 10687 89
imp 10688 89
all 10689
imp 2627 89
all 10691
imp 10692 89
all 10693
spec 442 5 1135
spec 10694 1 10695
spec 440 112 10696
= 127 5676
imp 10698 89
imp 10460 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
spec 10702 1 1135
= 127 350
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 348 10710
imp 10711 89
= 362 285
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 283 10717
imp 10718 89
= 362 1612
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 1611 10724
imp 10725 89
imp 10719 10726
imp 2723 10727
all 10728
all 10729
= 169 3759
imp 10731 89
all 10732
imp 10733 89
+ 3764 17
= 127 10735
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 10734 10740
imp 10741 89
imp 10742 89
imp 10730 10743
imp 10744 89
imp 10745 89
imp 10712 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
spec 10337 17 1135
= 342 2696
imp 10753 89
all 10754
imp 10755 89
+ 2701 51
= 112 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10756 10762
imp 10763 89
* 366 127
s 10765
= 504 10766
imp 10767 89
all 10768
imp 10769 89
* 1 10766
+ 10771 502
= 225 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 10770 10777
imp 10778 89
imp 963 10779
imp 500 10780
all 10781
all 10782
imp 10783 10689
imp 10784 89
imp 10785 89
imp 10764 10786
imp 10787 89
spec 10749 5 1135
mp 10764 1135 1135
= 386 2420
imp 10791 89
all 10792
imp 10793 89
* 2744 225
s 10795
= 1607 10796
imp 10797 89
all 10798
imp 10799 89
* 1 10796
+ 10801 1605
= 362 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10800 10807
imp 10808 89
imp 3466 10809
imp 10794 10810
* 366 362
s 10812
= 1257 10813
imp 10814 89
all 10815
imp 10816 89
* 1 10813
+ 10818 1255
= 449 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10817 10824
imp 10825 89
imp 820 10826
imp 2504 10827
all 10828
spec 10829 5 1135
spec 10811 1 10830
= 1546 1346
imp 10832 89
all 10833
imp 10834 89
imp 3702 2343
imp 3995 10836
spec 2356 362 2357
spec 10837 444 10838
mp 500 10839 1135
spec 102 362 1135
mp 10835 10840 10841
mp 2385 10831 10842
mp 963 10843 1135
intro 10844
intro 10845
gen 10846
gen 10847
mp 10783 1135 10848
mp 10688 10849 1135
intro 10850
mp 10785 10790 10851
intro 10852
mp 10788 10789 10853
intro 10854
mp 10751 10752 10855
intro 10856
mp 10339 1135 10857
* 2392 17
s 10859
= 365 10860
imp 10861 89
all 10862
imp 10863 89
* 1 10860
+ 10865 363
= 112 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10864 10871
imp 10872 89
= 224 10860
imp 10874 89
all 10875
imp 10876 89
+ 10865 127
= 112 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 10877 10883
imp 10884 89
* 2431 112
s 10886
= 1650 10887
imp 10888 89
all 10889
imp 10890 89
* 1 10887
+ 10892 225
= 127 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10891 10898
imp 10899 89
= 7 10887
imp 10901 89
all 10902
imp 10903 89
+ 10892 5
= 127 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10904 10910
imp 10911 89
imp 10912 1250
imp 10900 10913
* 2484 127
s 10915
= 169 10916
imp 10917 89
all 10918
imp 10919 89
* 1 10916
+ 10921 17
= 225 10922
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 10920 10927
imp 10928 89
= 7 10916
imp 10930 89
all 10931
imp 10932 89
+ 10921 5
= 225 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10933 10939
imp 10940 89
imp 10941 104
imp 10929 10942
all 10943
imp 3466 104
imp 3454 10945
all 10946
all 10947
= 449 314
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 312 10953
imp 10954 89
= 449 326
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 325 10960
imp 10961 89
imp 10962 104
imp 10955 10963
all 10964
all 10965
all 10966
spec 339 17 1135
spec 10967 5 10968
spec 10948 223 10969
spec 10944 112 10970
spec 10914 1843 10971
mp 10885 10972 1135
= 1650 226
imp 10974 89
all 10975
imp 10976 89
= 1301 444
imp 10978 89
all 10979
imp 10980 89
* 444 112
s 10982
= 7 10983
imp 10984 89
all 10985
imp 10986 89
* 1 10983
+ 10988 5
= 127 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10987 10994
imp 10995 89
= 452 10887
imp 10997 89
all 10998
imp 10999 89
+ 10892 450
= 127 11001
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 11000 11006
imp 11007 89
imp 10996 11008
imp 10981 11009
imp 2385 10780
all 11011
spec 11012 127 1135
spec 11010 1 11013
spec 92 223 1135
mp 10977 11014 11015
mp 10688 11016 1135
mp 10873 10973 11017
mp 10668 10858 11018
intro 11019
mp 10671 10705 11020
intro 11021
mp 10704 1135 11022
intro 11023
gen 11024
mp 10690 10697 11025
intro 11026
dne 11027
intro 11028
mp 484 1135 1135
intro 11030
intro 11031
mp 486 1135 11032
intro 11033
dne 11034
mp 484 11029 11035
intro 11036
mp 468 1135 1135
intro 11038
intro 11039
mp 486 1135 11040
intro 11041
dne 11042
mp 468 11037 11043
intro 11044
mp 487 1135 1135
intro 11046
intro 11047
mp 489 1135 11048
intro 11049
dne 11050
mp 487 11045 11051
intro 11052
mp 489 1135 3356
intro 11054
dne 11055
mp 357 11053 11056
intro 11057
mp 490 11058 1135
mp 10674 1135 11059
intro 11060
gen 11061
mp 492 1135 11062
intro 11063
dne 11064
mp 10667 1135 11065
intro 11066
gen 11067
mp 495 1135 11068
intro 11069
dne 11070
intro 11071
gen 11072
gen 11073
gen 11074
mp 559 10666 11075
intro 11076
imp 301 89
all 11078
+ 764 5
= 11080 17
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 325 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
* 193 5
spec 431 11091 1135
spec 11090 17 11092
imp 333 89
all 11094
imp 11095 89
spec 11094 1 1135
= 11080 225
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 325 11102
imp 11103 89
imp 11104 333
* 690 1
+ 11106 5
= 11107 362
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 2462 11112
imp 11113 89
imp 11114 2471
all 11115
= 294 449
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 283 11121
imp 11122 89
= 449 285
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 283 11128
imp 11129 89
imp 11123 11130
all 11131
all 11132
spec 436 112 1135
spec 11133 17 11134
spec 11116 5 11135
spec 11105 1 11136
mp 301 11137 1135
mp 292 11097 11138
intro 11139
mp 11096 1135 11140
intro 11141
gen 11142
mp 11079 11093 11143
intro 11144
dne 11145
gen 11146
gen 11147
gen 11148
mp 443 11077 11149
intro 11150
mp 283 1135 1135
intro 11152
intro 11153
mp 300 1135 11154
intro 11155
dne 11156
mp 283 1135 11157
mp 298 1135 1135
intro 11159
intro 11160
mp 300 1135 11161
intro 11162
dne 11163
spec 316 1 1135
= 225 1
+ 4908 17
= 11167 42
= 764 313
spec 66 279 1135
spec 11169 1 11170
refl 294
law 11172
subst 11168 293 284 11171 11173
= 1 11167
subst 11175 294 127 1135 11173
subst 11166 294 285 11174 11176
mp 286 11165 11177
intro 11178
mp 318 1135 11179
intro 11180
gen 11181
mp 297 11164 11182
intro 11183
dne 11184
mp 289 11158 11185
intro 11186
intro 11187
gen 11188
gen 11189
gen 11190
gen 11191
mp 437 11151 11192
intro 11193
= 264 168
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 263 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 430 11204
all 11205
= 7 168
imp 11207 89
all 11208
imp 11209 89
+ 8876 5
= 11211 0
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11210 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
ind 430
+ 58 0
= 11223 0
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 419 11228
imp 11229 89
spec 11219 0 1135
* 193 0
+ 11232 0
= 11233 0
spec 11225 0 1135
* 6 0
+ 11236 0
= 11237 1
mul0 193
law 11239
add0 11232
law 11241
subst 11238 11232 0 11240 11242
mp 11234 11235 11243
intro 11244
mp 11227 9703 11245
intro 11246
mp 11230 11231 11247
intro 11248
mp 11221 11222 11249
+ 234 5
= 11251 246
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 7150 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
mp 424 1135 1135
intro 11262
intro 11263
mp 426 1135 11264
intro 11265
dne 11266
+ 8268 5
= 11268 223
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 7241 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
= 6 246
imp 11279 89
= 2739 223
imp 11281 89
all 11282
imp 11283 89
+ 234 168
= 11285 246
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 11284 11290
imp 11291 89
spec 11276 6 1135
imp 8089 89
= 2745 5
imp 11295 89
all 11296
imp 11297 89
imp 11294 11298
imp 2343 11299
spec 210 6 1135
spec 11300 246 11301
mp 4159 11302 1135
mp 11280 11303 1135
mp 11284 1135 11304
+ 251 6
= 11306 168
spec 11287 1 1135
+ 231 168
= 11309 1
s 264
+ 231 17
s 11312
= 11313 193
refl 11311
law 11315
subst 11314 264 17 1135 11316
addS 251 5
law 11318
subst 11310 11311 168 11317 11319
mp 11307 11308 11320
intro 11321
mp 11289 11305 11322
intro 11323
mp 11292 11293 11324
intro 11325
mp 11278 1135 11326
intro 11327
+ 234 0
= 11329 246
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 5022 11334
imp 11335 89
spec 11276 0 1135
spec 419 112 1135
mp 5022 1135 11338
* 246 193
+ 11340 0
= 11341 168
spec 11331 193 1135
* 223 6
+ 11344 0
= 11345 1
+ 251 246
+ 231 223
= 11348 1
+ 64 1
+ 64 168
= 11350 11351
= 1 223
subst 9781 6 246 1135 10012
refl 246
law 11355
subst 11353 246 6 11354 11356
+ 58 6
refl 11358
law 11359
subst 11352 6 246 11357 11360
subst 11349 11306 168 11320 11361
mulS 246 1
law 11363
add0 11340
law 11365
subst 11346 11340 11347 11364 11366
subst 11346 11347 168 11362 11367
mp 11342 11343 11368
intro 11369
mp 11333 11339 11370
intro 11371
mp 11336 11337 11372
intro 11373
mp 11278 1135 11374
intro 11375
mp 11280 11328 11376
intro 11377
dne 11378
mp 11278 1135 11379
intro 11380
gen 11381
mp 423 11267 11382
intro 11383
dne 11384
intro 11385
mp 263 1135 1135
intro 11387
intro 11388
mp 426 1135 11389
intro 11390
dne 11391
mp 263 11386 11392
mp 11261 1135 11393
intro 11394
gen 11395
mp 429 1135 11396
intro 11397
dne 11398
intro 11399
gen 11400
mp 11206 11250 11401
gen 11402
mp 432 11194 11403
intro 11404
imp 97 419
spec 175 0 1135
spec 11406 1 11407
mp 97 11408 7132
gen 11409
mp 420 11405 11410
intro 11411
= 5 51
= 17 51
= 224 2696
imp 11415 89
all 11416
imp 11417 89
+ 2701 127
= 112 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 11418 11424
imp 11425 89
imp 2709 1686
imp 11426 11427
= 169 2658
imp 11429 89
all 11430
imp 11431 89
+ 2663 17
= 127 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11432 11438
imp 11439 89
= 7 2658
imp 11441 89
all 11442
imp 11443 89
+ 2663 5
= 127 11445
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 11444 11450
imp 11451 89
imp 11452 104
imp 11440 11453
all 11454
= 362 314
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 312 11460
imp 11461 89
= 362 326
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 325 11467
imp 11468 89
imp 11469 104
imp 11462 11470
all 11471
all 11472
all 11473
spec 339 5 1135
spec 11474 1 11475
spec 337 0 11476
spec 11455 17 11477
spec 11428 51 11478
mp 398 11479 1135
mp 357 11480 1135
intro 11481
mp 398 1135 1135
intro 11483
intro 11484
mp 400 1135 11485
intro 11486
dne 11487
mp 398 11482 11488
intro 11489
mp 385 1135 1135
intro 11491
intro 11492
mp 400 1135 11493
intro 11494
dne 11495
mp 385 11490 11496
intro 11497
mp 401 1135 1135
intro 11499
intro 11500
mp 403 1135 11501
intro 11502
dne 11503
mp 401 11498 11504
intro 11505
mp 403 1135 3356
intro 11507
dne 11508
mp 357 11506 11509
intro 11510
mp 404 11511 1135
mp 11414 1135 11512
intro 11513
gen 11514
mp 406 1135 11515
intro 11516
dne 11517
mp 11413 1135 11518
intro 11519
gen 11520
mp 409 1135 11521
intro 11522
dne 11523
intro 11524
gen 11525
gen 11526
mp 414 11412 11527
intro 11528
+ 764 17
= 11530 225
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 312 11535
imp 11536 89
+ 5075 112
= 11538 362
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 4889 11543
imp 11544 89
= 7 4232
imp 11546 89
all 11547
imp 11548 89
+ 5075 5
= 11550 362
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11549 11555
imp 11556 89
imp 11557 1136
imp 11545 11558
+ 5087 17
= 11560 449
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 4271 11565
imp 11566 89
= 7 4267
imp 11568 89
all 11569
imp 11570 89
+ 5087 5
= 11572 449
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 11571 11577
imp 11578 89
imp 11579 104
imp 11567 11580
all 11581
= 252 501
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 250 11587
imp 11588 89
= 264 501
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 263 11594
imp 11595 89
imp 11596 104
imp 11589 11597
all 11598
all 11599
spec 276 127 1135
spec 11600 278 11601
spec 11582 5 11602
spec 11559 1 11603
+ 4237 5
= 362 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 11549 11610
imp 11611 89
imp 11612 11557
+ 5109 5
= 11614 449
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 811 11619
imp 11620 89
imp 820 11621
all 11622
= 501 285
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
imp 283 11628
imp 11629 89
= 294 501
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 283 11635
imp 11636 89
imp 11630 11637
all 11638
all 11639
spec 305 127 1135
spec 11640 112 11641
spec 11623 17 11642
spec 11613 5 11643
mp 321 11644 1135
mp 11537 11604 11645
spec 11613 1 11643
mp 333 11647 1135
mp 11104 11646 11648
intro 11649
intro 11650
gen 11651
gen 11652
gen 11653
gen 11654
gen 11655
mp 340 11529 11656
intro 11657
mp 291 1135 11154
intro 11659
dne 11660
mp 283 1135 11661
spec 11532 1 1135
= 11167 1
subst 11664 285 127 4826 11174
mp 295 11663 11665
intro 11666
mp 11534 1135 11667
intro 11668
gen 11669
mp 288 4816 11670
intro 11671
dne 11672
mp 298 11662 11673
intro 11674
intro 11675
gen 11676
gen 11677
gen 11678
gen 11679
mp 306 11658 11680
intro 11681
imp 236 89
all 11683
= 232 11312
= 1804 1756
= 127 112
imp 11686 11687
= 1888 13
= 225 5
imp 11689 11690
all 11691
spec 46 112 1135
spec 11692 17 11693
spec 11688 231 11694
+ 8744 127
= 11696 1
= 362 1
+ 8268 112
+ 8744 112
= 11699 11700
imp 632 1136
imp 121 11702
spec 214 5 1135
spec 11703 1 11704
= 386 226
imp 11706 89
all 11707
imp 11708 89
= 224 444
imp 11710 89
all 11711
imp 11712 89
+ 521 112
= 11714 362
+ 8268 127
= 11716 362
imp 11717 204
imp 11715 11718
imp 11713 11719
= 1650 1346
imp 11721 89
all 11722
imp 11723 89
+ 3758 127
= 11725 449
* 444 1
+ 11727 225
= 11728 449
imp 11729 204
imp 11726 11730
imp 11724 11731
all 11732
= 1301 2420
imp 11734 89
all 11735
imp 11736 89
+ 3950 225
= 11738 501
* 1346 1
+ 11740 17
= 11741 501
imp 11742 204
imp 11739 11743
imp 11737 11744
all 11745
all 11746
= 224 2500
imp 11748 89
all 11749
imp 11750 89
+ 10434 112
= 11752 939
* 2420 1
+ 11754 17
= 11755 939
imp 11756 204
imp 11753 11757
imp 11751 11758
all 11759
all 11760
all 11761
= 232 1254
= 235 1254
imp 11764 204
imp 11763 11765
imp 230 11766
all 11767
all 11768
all 11769
all 11770
spec 244 225 1135
spec 11771 127 11772
spec 11762 17 11773
spec 11747 112 11774
spec 11733 1 11775
spec 11720 5 11776
mp 11709 11777 1135
mp 236 11778 1135
mp 233 11779 1135
mp 108 11705 11780
= 1650 444
imp 11782 89
all 11783
imp 11784 89
= 11696 362
= 11699 362
imp 11787 632
imp 11786 11788
imp 11785 11789
= 1301 1346
imp 11791 89
all 11792
imp 11793 89
+ 3758 225
= 11795 449
+ 11727 127
= 11797 449
imp 11798 204
imp 11796 11799
imp 11794 11800
all 11801
= 1347 2420
imp 11803 89
all 11804
imp 11805 89
+ 3950 362
= 11807 501
imp 11808 11743
imp 11806 11809
all 11810
all 11811
spec 11762 112 11773
spec 11812 17 11813
spec 11802 5 11814
spec 11790 1 11815
mp 230 11816 1135
mp 233 11817 1135
mp 236 11818 1135
mp 204 11781 11819
subst 3069 5 1 11820 3071
subst 1143 1 5 11821 1175
refl 11312
law 11823
subst 11701 5 1 11822 11824
= 1 11714
refl 235
law 11827
subst 11826 235 225 1135 11828
subst 11698 235 11312 11825 11829
subst 11697 225 11312 11830 1135
mp 11685 11695 11831
mp 10494 1135 11832
intro 11833
gen 11834
mp 11684 1135 11835
intro 11836
dne 11837
mp 37 1135 11838
intro 11839
gen 11840
mp 255 1135 11841
intro 11842
dne 11843
intro 11844
mp 268 1135 1135
intro 11846
intro 11847
mp 270 1135 11848
intro 11849
dne 11850
mp 268 11845 11851
intro 11852
mp 270 1135 11389
intro 11854
dne 11855
mp 263 11853 11856
intro 11857
mp 271 11858 1135
intro 11859
mp 256 1135 1135
intro 11861
intro 11862
mp 258 1135 11863
intro 11864
dne 11865
mp 256 11860 11866
intro 11867
mp 250 1135 1135
intro 11869
intro 11870
mp 258 1135 11871
intro 11872
dne 11873
mp 250 11868 11874
intro 11875
mp 259 11876 1135
intro 11877
intro 11878
gen 11879
gen 11880
gen 11881
gen 11882
mp 277 11682 11883
intro 11884
s 11696
+ 11886 1
= 11887 11696
imp 11888 89
all 11889
imp 11890 89
spec 181 232 1135
+ 11714 1
= 11893 11696
imp 11894 89
all 11895
imp 11896 89
= 11887 11714
imp 11898 89
all 11899
imp 11900 89
+ 10982 225
s 11902
+ 11903 1
* 444 17
+ 11905 127
= 11904 11906
imp 11907 89
all 11908
imp 11909 89
+ 11906 1
= 11911 5
imp 11912 89
all 11913
imp 11914 89
= 11904 5
imp 11916 89
all 11917
imp 11918 89
imp 11915 11919
imp 11910 11920
* 1346 127
+ 11922 362
s 11923
+ 11924 1
= 11925 17
imp 11926 89
all 11927
imp 11928 89
= 11925 5
imp 11930 89
all 11931
imp 11932 89
imp 108 11933
imp 11929 11934
all 11935
s 232
spec 125 11937 1135
spec 11936 235 11938
spec 11921 232 11939
+ 8744 226
+ 11941 1
= 11942 11714
imp 11943 89
all 11944
imp 11945 89
= 11887 11941
imp 11947 89
all 11948
imp 11949 89
+ 10982 444
= 11904 11951
imp 11952 89
all 11953
imp 11954 89
+ 11951 1
= 11956 5
imp 11957 89
all 11958
imp 11959 89
imp 11960 11919
imp 11955 11961
spec 11936 11348 11938
spec 11962 235 11963
+ 8744 223
+ 11965 1
= 11966 11941
imp 11967 89
all 11968
imp 11969 89
= 11887 11965
imp 11971 89
all 11972
imp 11973 89
+ 10982 226
= 11904 11975
imp 11976 89
all 11977
imp 11978 89
+ 11975 1
= 11980 5
imp 11981 89
all 11982
imp 11983 89
imp 11984 11919
imp 11979 11985
+ 231 246
spec 11936 11987 11938
spec 11986 11348 11988
= 11937 11987
= 11886 1
imp 11991 11919
spec 110 11937 1135
spec 11992 11987 11993
= 1 11965
addS 231 112
law 11996
refl 11987
law 11998
subst 11995 11987 11937 11997 11999
mp 11990 11994 12000
mp 11974 11989 12001
+ 8744 1
= 12003 8744
imp 12004 89
all 12005
imp 12006 89
+ 10982 1
= 12008 10982
imp 12009 89
all 12010
imp 12011 89
= 1650 5
imp 12013 89
all 12014
imp 12015 89
+ 10982 5
= 11980 12017
imp 12018 89
all 12019
imp 12020 89
imp 12016 12021
imp 12012 12022
+ 11922 1
= 12024 11922
imp 12025 89
all 12026
imp 12027 89
+ 11922 17
+ 12029 1
+ 11922 5
= 12030 12031
imp 12032 89
all 12033
imp 12034 89
imp 108 12035
imp 12028 12036
all 12037
+ 3217 1
= 12039 112
imp 12040 89
all 12041
imp 12042 89
+ 3217 17
+ 12044 1
= 12045 135
imp 12046 89
all 12047
imp 12048 89
imp 108 12049
imp 12043 12050
all 12051
all 12052
spec 144 231 1135
spec 12053 231 12054
spec 12038 246 12055
spec 12023 223 12056
spec 92 231 1135
mp 12007 12057 12058
mp 230 12059 1135
mp 11970 12002 12060
mp 11950 11964 12061
+ 521 1
= 12063 11714
imp 12064 89
all 12065
imp 12066 89
= 11942 521
imp 12068 89
all 12069
imp 12070 89
= 11956 11905
imp 12072 89
all 12073
imp 12074 89
+ 11905 1
= 12076 5
imp 12077 89
all 12078
imp 12079 89
imp 12080 11960
imp 12075 12081
+ 11922 1346
+ 12083 1
= 12084 17
imp 12085 89
all 12086
imp 12087 89
= 12084 5
imp 12089 89
all 12090
imp 12091 89
imp 108 12092
imp 12088 12093
all 12094
spec 125 11348 1135
spec 12095 234 12096
spec 12082 235 12097
* 226 168
+ 12099 1
= 12100 521
imp 12101 89
all 12102
imp 12103 89
= 11942 12099
imp 12105 89
all 12106
imp 12107 89
* 444 246
= 11956 12109
imp 12110 89
all 12111
imp 12112 89
+ 12109 1
= 12114 5
imp 12115 89
all 12116
imp 12117 89
imp 12118 11960
imp 12113 12119
spec 12095 11344 12096
spec 12120 234 12121
= 11348 11344
= 11941 1
imp 12124 11960
spec 110 11348 1135
spec 12125 11344 12126
= 1 12099
mulS 223 5
law 12129
refl 11344
law 12131
subst 12128 11344 11348 12130 12132
mp 12123 12127 12133
mp 12108 12122 12134
= 12114 3758
imp 12136 89
all 12137
imp 12138 89
imp 2343 12139
imp 10981 12140
= 1347 1346
imp 12142 89
all 12143
imp 12144 89
* 1346 17
+ 12146 1
= 12147 3950
imp 12148 89
all 12149
imp 12150 89
imp 108 12151
imp 12145 12152
all 12153
= 3116 112
imp 12155 89
all 12156
imp 12157 89
* 2420 17
+ 12159 1
= 12160 148
imp 12161 89
all 12162
imp 12163 89
imp 108 12164
imp 12158 12165
all 12166
all 12167
spec 157 223 1135
spec 12168 223 12169
spec 12154 6 12170
spec 12141 1 12171
mp 10977 12172 11015
mp 186 12173 1135
mp 12104 12135 12174
mp 12071 12098 12175
= 235 235
spec 12065 17 1135
mp 12177 12178 11828
intro 12179
mp 12067 12176 12180
mp 11946 12062 12181
mp 11901 11940 12182
= 235 232
= 11714 1
imp 12185 11915
spec 110 235 1135
spec 12186 232 12187
= 1 11696
refl 232
law 12190
subst 12189 232 225 1135 12191
subst 12185 225 232 12192 1135
mp 12184 12188 12193
mp 11897 12183 12194
mp 11891 11892 12195
intro 12196
imp 204 89
spec 221 1 1135
spec 220 5 12199
mp 12198 12200 1135
mp 186 12197 12201
intro 12202
dne 12203
intro 12204
intro 12205
intro 12206
gen 12207
gen 12208
gen 12209
gen 12210
gen 12211
gen 12212
mp 245 11885 12213
intro 12214
imp 1143 89
spec 209 5 7362
imp 640 632
spec 206 5 1135
spec 12218 1 12219
mp 200 12220 1135
mp 204 12217 12221
spec 9911 1 9912
subst 1143 1 5 1135 1175
mp 104 12223 12224
mp 108 1135 12225
intro 12226
mp 12216 12222 12227
intro 12228
gen 12229
gen 12230
mp 222 12215 12231
intro 12232
spec 2356 1 2357
spec 7126 5 12234
spec 3034 1 3035
mp 108 12236 1135
mp 187 12237 1135
mp 186 12235 12238
mp 204 12239 1135
mp 2330 2331 12240
intro 12241
dne 12242
intro 12243
intro 12244
gen 12245
gen 12246
mp 215 12233 12247
intro 12248
mp 192 9642 1135
= 224 112
imp 12251 89
all 12252
imp 12253 89
spec 12252 1 1135
+ 223 5
= 12256 1
= 1 133
refl 135
law 12259
subst 12258 135 17 1135 12260
subst 1604 17 135 12261 1740
= 12256 128
+ 51 1756
+ 112 193
+ 127 6
= 1 12266
= 12266 1
+ 112 415
+ 127 5666
= 12270 1
+ 51 113
+ 51 3745
= 12273 415
spec 5902 1 5903
refl 12272
law 12276
subst 12274 113 1756 12275 12277
+ 127 415
+ 51 128
= 12279 12280
spec 5913 51 5914
spec 12281 1 12282
subst 12271 12272 12264 12278 12283
= 12266 128
refl 12265
law 12286
subst 12285 193 415 8139 12287
subst 12268 12269 12264 12284 12288
subst 12267 12265 12264 12289 12287
+ 6290 1
+ 5648 5
= 12292 1
+ 5648 1
= 12294 12280
spec 7531 112 7532
spec 12295 1 12296
subst 12293 12272 12264 12278 12297
= 12256 13
refl 386
law 12300
subst 12299 246 6290 6516 12301
subst 12257 12291 12264 12298 12302
subst 12257 12264 12265 12290 12303
subst 12263 193 5 8892 12304
subst 12257 135 17 12262 12305
mp 7121 12255 12306
intro 12307
mp 12254 1135 12308
intro 12309
gen 12310
mp 196 12250 12311
intro 12312
dne 12313
mp 7124 1135 12314
intro 12315
= 112 113
= 1 6502
refl 8097
law 12319
subst 12318 8097 17 8509 12320
subst 12317 0 1 9648 12321
subst 1686 25 5 1135 12322
mp 37 1135 12323
intro 12324
dne 12325
mp 7124 1135 12326
intro 12327
mp 192 12316 12328
intro 12329
dne 12330
mp 7124 1135 12331
intro 12332
gen 12333
mp 107 1135 12334
intro 12335
dne 12336
intro 12337
intro 12338
gen 12339
gen 12340
mp 211 12249 12341
intro 12342
imp 186 89
= 8 168
imp 12345 89
all 12346
imp 12347 89
imp 12344 12348
all 12349
imp 206 12350
all 12351
imp 97 89
imp 12353 9676
all 12354
ind 206
mp 97 1135 7132
intro 12357
dne 12358
intro 12359
gen 12360
mp 12355 12356 12361
= 25 246
imp 12363 89
all 12364
imp 12365 89
spec 175 1 1135
spec 174 17 12367
imp 9738 677
spec 12369 1 1135
= 224 6
imp 12371 89
all 12372
imp 12373 89
imp 853 12374
spec 175 17 1135
spec 12375 1 12376
mp 121 12377 1135
subst 2353 193 5 8892 12378
mp 7124 1135 12379
intro 12380
mp 640 12370 12381
mp 632 12368 12382
subst 9734 193 5 8892 12383
mp 12366 1135 12384
intro 12385
gen 12386
mp 196 12250 12387
intro 12388
dne 12389
mp 12348 1135 12390
intro 12391
spec 97 6 1135
subst 9659 0 1 9648 12393
mp 12348 1135 12394
intro 12395
mp 192 12392 12396
intro 12397
dne 12398
intro 12399
gen 12400
intro 12401
gen 12402
mp 12352 12362 12403
mp 207 12343 12404
intro 12405
= 193 0
imp 12407 89
= 6 193
imp 12409 89
all 12410
imp 12411 89
imp 12408 12412
imp 198 12413
all 12414
= 0 0
imp 12416 89
= 0 193
imp 12418 89
all 12419
imp 12420 89
imp 12417 12421
ind 198
refl 0
law 12424
mp 12416 1135 12425
intro 12426
dne 12427
intro 12428
mp 12422 12423 12429
= 193 193
spec 12410 1 1135
refl 193
law 12433
mp 12431 12432 12434
intro 12435
intro 12436
intro 12437
gen 12438
mp 12415 12430 12439
mp 199 12406 12440
intro 12441
mp 186 12235 1135
spec 110 1 1135
spec 109 5 12444
subst 3069 5 1 1135 3071
mp 1143 12445 12446
mp 204 12443 12447
mp 2330 2331 12448
intro 12449
intro 12450
gen 12451
gen 12452
mp 190 12442 12453
intro 12454
nz 1
law 12456
+ 5 193
= 12458 8095
+ 1 6
= 12460 2289
= 6 0
imp 12461 12462
+ 1 168
= 12464 13
= 168 5
imp 12465 12466
all 12467
spec 46 193 1135
spec 12468 0 12469
spec 12463 5 12470
+ 17 6
= 12472 1
= 1 8097
refl 8095
law 12475
subst 12474 8095 5 8101 12476
subst 8073 5 8095 12477 1135
+ 17 5666
= 12479 1
+ 17 415
= 12481 8083
spec 5755 51 5756
spec 12482 1 12483
subst 12480 6980 8070 8081 12484
= 12472 25
refl 12458
law 12487
subst 12486 193 415 8139 12488
subst 12473 6979 8070 12485 12489
subst 12473 8070 7 8116 12490
subst 12473 7 8095 12478 12491
mp 12459 12471 12492
mp 12407 12457 12493
mp 89 1135 12494
intro 12495
gen 12496
mp 179 1135 12497
intro 12498
dne 12499
intro 12500
gen 12501
mp 182 12455 12502
intro 12503
spec 10022 1 1135
+ 246 5
= 12506 193
= 1 135
refl 25
law 12509
subst 12508 25 5 1135 12510
subst 3069 5 25 12511 3071
= 12506 1
+ 51 42
s 25
s 135
= 1 12516
= 12516 1
+ 42 51
+ 5 112
+ 12520 51
= 12521 1
+ 1 8074
spec 6981 17 6983
+ 1 8092
+ 5 6498
= 12526 8
refl 12525
law 12528
subst 12527 8092 8074 8504 12529
+ 12520 1
= 12531 5753
spec 22 17 2003
spec 12532 51 12533
subst 12522 12525 12523 12530 12534
subst 12522 12523 12514 12524 12535
s 42
= 1 12521
+ 42 0
s 12539
+ 12520 0
s 12541
= 12542 193
add0 42
law 12544
refl 12540
law 12546
subst 12543 12539 42 12545 12547
addS 42 0
law 12549
subst 12522 12540 12537 12548 12550
refl 12519
law 12552
subst 12538 12519 12537 12551 12553
= 12516 193
spec 3942 1 3943
refl 12515
law 12557
subst 12555 25 42 12556 12558
subst 12518 12537 12519 12554 12559
subst 12518 12519 12514 12536 12560
subst 12517 12515 12514 12561 12558
+ 6290 5
= 12563 1
+ 51 135
= 12565 415
refl 8083
law 12567
subst 12566 25 42 12556 12568
= 12291 12272
spec 7531 17 7532
spec 12570 1 12571
subst 12564 8083 12514 12569 12572
= 12506 13
refl 169
law 12575
subst 12574 168 8074 8519 12576
subst 12513 8082 12514 12573 12577
subst 12513 12514 12515 12562 12578
subst 12507 25 5 12512 12579
mp 170 12505 12580
intro 12581
mp 10024 1135 12582
intro 12583
gen 12584
mp 107 1135 12585
intro 12586
dne 12587
intro 12588
gen 12589
gen 12590
mp 176 12504 12591
intro 12592
spec 130 1 1135
+ 113 5
= 12595 18
= 6215 113
= 3745 112
imp 12597 12598
= 3622 8
= 3621 5
imp 12600 12601
all 12602
spec 40 113 1135
spec 12603 17 12604
spec 12599 5 12605
+ 3745 17
= 12607 1
+ 1 12520
+ 133 5
= 1 12610
= 12610 1
+ 17 127
+ 12613 5
= 12614 1
+ 5 1756
spec 32 112 5771
+ 17 3745
= 12618 25
refl 5753
law 12620
subst 12619 113 1756 12275 12621
+ 12613 1
+ 17 128
= 12623 12624
spec 5411 112 5412
spec 12625 1 12626
subst 12615 5753 12616 12622 12627
subst 12615 12616 12609 12617 12628
= 12610 13
spec 5902 5 5903
refl 159
law 12632
subst 12630 135 12520 12631 12633
subst 12612 12531 12609 12629 12634
subst 12611 159 12609 12635 12633
+ 1756 5
+ 5 127
+ 12638 17
= 12639 1
+ 1 135
+ 5 133
= 12642 8
refl 12641
law 12644
subst 12643 135 12520 12631 12645
+ 12638 1
= 12647 5922
spec 22 112 2003
spec 12648 5 12649
subst 12640 12641 12609 12646 12650
= 12607 42
refl 12595
law 12653
subst 12652 113 1756 12275 12654
subst 12608 12637 12609 12651 12655
subst 12608 12609 159 12636 12656
subst 12608 159 18 1135 12657
mp 12596 12606 12658
mp 114 12594 12659
intro 12660
mp 132 1135 12661
intro 12662
gen 12663
mp 162 1135 12664
intro 12665
dne 12666
intro 12667
gen 12668
gen 12669
gen 12670
mp 167 12593 12671
intro 12672
* 225 112
+ 12674 1
= 12675 146
imp 12676 89
all 12677
imp 12678 89
* 362 127
+ 12680 1
= 12681 12674
imp 12682 89
all 12683
imp 12684 89
+ 2227 1836
+ 12674 12686
= 12687 146
spec 12683 12686 1135
+ 2518 64
+ 12680 12690
= 12691 548
= 1 5297
refl 769
law 12694
subst 12693 769 127 1135 12695
subst 4823 127 769 12696 4825
* 5297 5
+ 2518 12698
+ 12680 12699
* 5297 1
= 12700 12701
= 1 3745
refl 113
law 12704
subst 12703 113 17 1135 12705
subst 1604 17 113 12706 1740
= 12700 1
+ 2227 989
+ 1843 12709
+ 64 12710
* 769 113
* 5297 3745
= 1 12713
= 12713 1
* 1806 1756
+ 17 362
* 12717 12638
= 12718 1
+ 64 2227
+ 1843 989
+ 12720 12721
+ 6150 2518
+ 363 2389
+ 12723 12724
= 12725 1
+ 2227 12721
+ 64 12727
+ 2518 12724
+ 6150 12729
= 12730 6166
+ 2518 5381
+ 363 7516
= 12732 12733
spec 8563 1843 8564
spec 12734 989 12735
refl 12728
law 12737
subst 12731 12727 12710 12736 12738
+ 12723 1
+ 6150 7516
= 12740 12741
spec 6281 2227 6282
spec 12742 12721 12743
subst 12726 12728 12711 12739 12744
* 5 1756
* 225 1756
+ 12746 12747
* 17 12638
* 362 12638
+ 12749 12750
= 12751 1
+ 12720 12747
+ 12723 12750
= 12754 12740
= 12750 1
+ 1842 12674
+ 1555 12680
= 12758 1
+ 1843 12674
+ 363 12680
= 12761 5381
spec 5986 112 5987
refl 12760
law 12764
subst 12762 12674 989 12763 12765
+ 1 12680
= 12758 12767
refl 12757
law 12769
subst 12768 1842 1843 5988 12770
subst 12759 12760 12721 12766 12771
* 449 8
+ 1569 8707
= 12773 12774
all 12775
spec 74 225 1135
spec 12776 1 12777
spec 1856 112 12778
subst 12756 12757 12721 12772 12779
refl 12753
law 12781
subst 12755 12747 12721 12780 12782
+ 1 12750
= 12751 12784
= 12749 1
+ 59 2227
+ 69 2518
= 12788 8386
refl 12787
law 12790
subst 12789 59 64 7576 12791
spec 5521 1 5522
spec 72 112 12793
subst 12786 12787 12720 12792 12794
refl 12748
law 12796
subst 12785 12746 12720 12795 12797
subst 12752 12753 12722 12783 12798
* 12717 1
+ 70 1854
= 12800 12801
* 135 1
+ 606 59
= 12803 12804
all 12805
spec 80 5 1135
spec 12806 225 12807
spec 12802 1756 12808
subst 12719 12748 12722 12799 12809
subst 12719 12722 12711 12745 12810
* 1806 113
* 12717 3745
= 12813 12800
refl 12812
law 12815
subst 12814 113 1756 12275 12816
* 1 3745
= 12713 12818
spec 1189 5 1190
refl 12712
law 12821
subst 12819 769 1806 12820 12822
subst 12715 12812 12716 12817 12823
subst 12715 12716 12711 12811 12824
subst 12714 12712 12711 12825 12822
+ 1843 2227
+ 64 12827
+ 989 12828
+ 363 2518
+ 6150 12830
+ 2389 12831
= 12832 1
+ 989 12827
+ 64 12834
+ 2389 12830
+ 6150 12836
= 12837 6166
= 12836 1
+ 989 2227
+ 1843 12840
+ 2389 2518
+ 363 12842
= 12843 5381
+ 2389 1
+ 1 2389
= 12845 12846
spec 15 989 1135
spec 12847 2227 12848
refl 12841
law 12850
subst 12844 12840 12709 12849 12851
+ 2389 5381
+ 363 12845
= 12853 12854
+ 2428 8
+ 2428 1
+ 5 12857
= 12856 12858
all 12859
spec 34 989 1135
spec 12860 1843 12861
spec 12855 2227 12862
subst 12839 12841 12710 12852 12863
refl 12835
law 12865
subst 12838 12834 12710 12864 12866
+ 2389 6166
+ 6150 12845
= 12868 12869
spec 12860 64 12861
spec 12870 12827 12871
subst 12833 12835 12711 12867 12872
* 769 1
+ 2227 12874
+ 989 12875
+ 2389 12699
= 12877 12845
= 12699 1
+ 64 1843
+ 2227 12880
+ 6150 363
+ 2518 12882
= 12883 1
+ 2227 1843
+ 64 12885
+ 2518 363
+ 6150 12887
= 12888 6166
spec 8387 1843 8388
refl 12886
law 12891
subst 12889 12885 12827 12890 12892
+ 2518 6166
= 12894 12741
spec 8563 64 8564
spec 12895 1843 12896
subst 12884 12886 12828 12893 12897
= 12699 7516
= 12698 1
* 12717 5
= 12901 1
+ 69 1555
= 12903 1
+ 64 1842
+ 6150 1555
= 12906 6166
refl 12905
law 12908
subst 12907 1842 1843 5988 12909
= 12903 5992
refl 1878
law 12912
subst 12911 59 64 7576 12913
subst 12904 12905 12880 12910 12914
spec 12802 1 12808
subst 12902 1878 12880 12915 12916
= 12698 64
refl 12874
law 12919
subst 12918 769 1806 12820 12920
subst 12900 1877 12880 12917 12921
refl 12875
law 12923
subst 12899 12874 12880 12922 12924
subst 12879 12881 12828 12898 12925
refl 12876
law 12927
subst 12878 12875 12828 12926 12928
+ 1 12699
= 12700 12930
+ 12674 12875
refl 12932
law 12933
subst 12931 12674 989 12763 12934
subst 12708 12876 12829 12929 12935
subst 12708 12829 12711 12873 12936
subst 12708 12711 12712 12826 12937
subst 12702 113 17 12707 12938
subst 12692 769 127 12697 12939
mp 12688 12689 12940
intro 12941
mp 12685 1135 12942
intro 12943
gen 12944
mp 116 1135 12945
intro 12946
dne 12947
mp 12679 1135 12948
intro 12949
gen 12950
mp 131 1135 12951
intro 12952
dne 12953
intro 12954
intro 12955
gen 12956
gen 12957
gen 12958
gen 12959
mp 158 12673 12960
intro 12961
+ 225 112
+ 12963 1
= 12964 133
imp 12965 89
all 12966
imp 12967 89
+ 362 127
+ 12969 1
= 12970 12963
imp 12971 89
all 12972
imp 12973 89
+ 12963 8
= 12975 133
spec 12972 8 1135
+ 12969 18
= 12978 1756
+ 5297 1
= 12978 12980
= 12978 1
+ 112 225
+ 5 12983
+ 1 12984
+ 769 113
+ 5297 3745
= 1 12987
= 12987 1
+ 1806 1756
+ 12717 12638
= 12991 1
+ 1 12983
+ 5 12993
spec 32 12983 5771
+ 225 1756
+ 5 12996
+ 362 12638
+ 17 12998
= 12999 25
= 12998 1
+ 1 12963
+ 5 12969
= 13003 8
spec 1189 112 1190
refl 13002
law 13006
subst 13004 12963 12983 13005 13007
+ 362 8
+ 5 1144
= 13009 13010
+ 449 8
+ 5 1546
= 13012 13013
all 13014
spec 34 225 1135
spec 13015 1 13016
spec 13011 112 13017
subst 13001 13002 12993 13008 13018
refl 12997
law 13020
subst 13000 12996 12993 13019 13021
+ 12717 1
+ 17 1144
= 13023 13024
spec 5411 225 5412
spec 13025 1756 13026
subst 12992 12997 12994 13022 13027
subst 12992 12994 12985 12995 13028
+ 1806 113
+ 12717 3745
= 13031 13023
refl 13030
law 13033
subst 13032 113 1756 12275 13034
+ 1 3745
= 12987 13036
refl 12986
law 13038
subst 13037 769 1806 12820 13039
subst 12989 13030 12990 13035 13040
subst 12989 12990 12985 13029 13041
subst 12988 12986 12985 13042 13039
+ 12983 13
+ 127 362
+ 13045 5462
= 13046 1
+ 1 1806
+ 112 13048
+ 5 12717
+ 127 13050
= 13051 1
+ 112 1806
+ 1 13053
+ 127 12717
+ 5 13055
= 13056 8
+ 127 25
= 13058 12624
spec 5913 5 5914
spec 13059 225 13060
refl 13054
law 13062
subst 13057 13053 12984 13061 13063
spec 5923 1806 5924
subst 13052 13054 12985 13064 13065
+ 225 13
+ 112 13067
+ 362 5462
+ 127 13069
= 13070 128
= 13069 1
+ 1 769
+ 5 5297
= 13074 8
refl 13073
law 13076
subst 13075 769 1806 12820 13077
spec 13011 5 13017
subst 13072 13073 13048 13078 13079
refl 13068
law 13081
subst 13071 13067 13048 13080 13082
+ 13045 1
+ 127 1144
= 13084 13085
+ 769 1
= 13087 5911
all 13088
spec 23 112 1135
spec 13089 225 13090
spec 13086 13 13091
subst 13047 13068 13049 13083 13092
subst 13047 13049 12985 13066 13093
+ 12983 8
+ 13045 18
= 13096 13084
refl 13095
law 13098
subst 13097 8 13 5713 13099
+ 1 18
= 12978 13101
refl 12975
law 13103
subst 13102 12963 12983 13005 13104
subst 12982 13095 13044 13100 13105
subst 12982 13044 12985 13094 13106
subst 12982 12985 12986 13043 13107
subst 12981 113 17 12707 13108
subst 12979 769 127 12697 13109
mp 12976 12977 13110
intro 13111
mp 12974 1135 13112
intro 13113
gen 13114
mp 116 1135 13115
intro 13116
dne 13117
mp 12968 1135 13118
intro 13119
gen 13120
mp 131 1135 13121
intro 13122
dne 13123
intro 13124
intro 13125
gen 13126
gen 13127
gen 13128
gen 13129
mp 145 12962 13130
intro 13131
= 5921 17
spec 9934 8 1135
+ 225 18
= 13135 1
= 13135 13
= 1 3621
subst 13138 3745 112 1135 3752
subst 1782 112 3745 13139 1784
+ 1 12638
+ 3621 5
= 1 13142
= 13142 1
+ 3939 5
= 13145 1
+ 5 1804
spec 32 127 5771
+ 17 769
= 13149 25
refl 5922
law 13151
subst 13150 128 1804 1891 13152
+ 3939 1
+ 17 1126
= 13154 13155
spec 5411 127 5412
spec 13156 1 13157
subst 13146 5922 13147 13153 13158
subst 13146 13147 13141 13148 13159
= 13142 13
spec 1889 5 1890
refl 6215
law 13163
subst 13161 3745 12638 13162 13164
subst 13144 12647 13141 13160 13165
subst 13143 6215 13141 13166 13164
+ 127 13
+ 225 5462
= 13169 1
+ 5 3621
= 13171 8
refl 13036
law 13173
subst 13172 3745 12638 13162 13174
all 13011
spec 34 127 1135
spec 13176 1 13177
spec 5912 5 13178
subst 13170 13036 13141 13175 13179
= 13135 1126
refl 5921
law 13182
subst 13181 8 13 5713 13183
subst 13136 13168 13141 13180 13184
subst 13136 13141 6215 13167 13185
subst 13137 3745 112 13140 13186
subst 13136 113 17 12707 13187
mp 13133 13134 13188
intro 13189
mp 9936 1135 13190
intro 13191
gen 13192
mp 116 1135 13193
intro 13194
dne 13195
mp 4971 1135 13196
intro 13197
gen 13198
mp 116 1135 13199
intro 13200
dne 13201
intro 13202
intro 13203
gen 13204
gen 13205
gen 13206
mp 126 13132 13207
intro 13208
= 8095 1
spec 106 0 1135
= 8097 1
subst 13212 5 1 1135 8101
mp 13210 13211 13213
intro 13214
intro 13215
gen 13216
gen 13217
mp 111 13209 13218
intro 13219
= 2307 193
spec 100 51 1135
= 1 6
subst 13223 193 415 8139 12434
subst 8125 415 193 13224 8123
mp 13221 13222 13225
intro 13226
gen 13227
mp 103 13220 13228
intro 13229
spec 95 1 1135
spec 3 1 1135
mp 3 13231 13232
intro 13233
gen 13234
mp 98 13230 13235
intro 13236
= 2289 1
spec 90 0 1135
mp 13238 13239 8129
intro 13240
gen 13241
mp 93 13237 13242
intro 13243
* 69 193
* 5 193
* 17 13246
= 13245 13247
imp 84 13248
all 13249
* 59 0
* 5 1186
= 13251 13252
ind 84
* 69 0
= 13255 1
* 5 0
* 17 0
= 13258 70
= 1 13257
mul0 1
law 13261
refl 1186
law 13263
subst 13260 1186 0 13262 13264
refl 13257
law 13266
subst 13259 0 1186 13265 13267
= 1 13258
mul0 5
law 13270
subst 13269 13257 0 13271 13267
subst 1137 13257 13252 13268 13272
mul0 59
law 13274
subst 13256 0 13252 13273 13275
mp 13253 13254 13276
* 662 6
= 13278 1
+ 82 69
* 662 5
+ 13281 662
= 13282 1
+ 83 69
+ 8815 662
= 13285 1
+ 59 5
* 17 13287
+ 69 17
* 112 13289
= 13290 606
* 17 6
= 1 13292
mulS 5 1
law 13294
refl 13246
law 13296
subst 13293 13246 13287 13295 13297
refl 13288
law 13299
subst 13291 13287 13246 13298 13300
= 1 13290
+ 69 1
* 112 13303
+ 8815 606
= 13304 13305
spec 6349 59 6350
spec 13306 5 13307
subst 13302 13288 13284 13308 13300
subst 13286 13288 13247 13301 13309
= 13282 7879
refl 13280
law 13312
subst 13311 82 83 1135 13313
subst 13283 13284 13247 13310 13314
mulS 69 1
law 13316
subst 13279 13280 13247 13315 13317
intro 13318
gen 13319
mp 13250 13277 13320
gen 13321
gen 13322
mp 87 13244 13323
intro 13324
* 1764 5
= 13326 1
* 1 18
* 5 1764
= 13329 1
+ 7484 64
+ 2227 6150
= 13332 1
+ 70 64
+ 148 6150
+ 148 1
= 13335 13336
spec 66 1 1135
spec 65 5 13338
refl 13334
law 13340
subst 13337 64 59 13339 13341
+ 1 6150
= 13332 13343
spec 65 17 13338
refl 13331
law 13346
subst 13344 7484 70 13345 13347
subst 13333 13334 77 13342 13348
* 5 113
+ 2227 59
= 13350 13351
spec 73 17 1870
spec 13352 5 13353
subst 13330 13331 77 13349 13354
* 1764 1
* 1 1764
= 13356 13357
spec 66 18 1135
spec 13358 1 13359
subst 13327 13328 77 13355 13360
gen 13361
gen 13362
gen 13363
mp 81 13325 13364
intro 13365
* 17 12458
* 17 193
+ 69 13368
= 13367 13369
imp 72 13370
all 13371
* 5 2289
+ 59 13257
= 13373 13374
ind 72
* 17 8095
= 13377 1
= 69 1
+ 59 0
+ 69 0
= 13381 13303
refl 13380
law 13383
subst 13382 0 13257 13272 13384
= 1 13381
add0 59
law 13387
subst 13386 13380 59 13388 13384
subst 13379 13380 13374 13385 13389
= 13377 70
refl 13373
law 13392
subst 13391 2289 1 8129 13393
subst 13378 59 13374 13390 13394
mp 13375 13376 13395
* 112 12472
= 13397 1
* 17 9
s 18
* 112 13400
= 13401 1
+ 68 17
* 112 18
+ 13404 112
= 13405 1
+ 71 17
+ 662 148
+ 13408 112
= 13409 1
+ 70 17
+ 69 13411
+ 148 112
+ 662 13413
+ 662 1
= 13414 13415
* 112 6
= 1 13417
mulS 17 1
law 13419
refl 13368
law 13421
subst 13418 13368 13411 13420 13422
refl 13412
law 13424
subst 13416 13411 13368 13423 13425
+ 13408 1
+ 662 13336
= 13427 13428
+ 6123 5
+ 13430 1
+ 6123 8
= 13431 13432
all 13433
spec 23 69 1135
spec 13434 70 13435
spec 13429 17 13436
subst 13410 13412 13369 13426 13437
= 13405 1756
refl 13403
law 13440
subst 13439 68 71 1135 13441
subst 13406 13407 13369 13438 13442
mulS 17 8
law 13444
subst 13402 13403 13369 13443 13445
= 13397 606
addS 5 1
law 13448
refl 13367
law 13450
subst 13447 12458 9 13449 13451
subst 13398 13399 13369 13446 13452
intro 13453
gen 13454
mp 13372 13396 13455
gen 13456
gen 13457
mp 75 13366 13458
intro 13459
= 13246 11091
imp 65 13461
all 13462
= 1186 48
ind 65
= 13257 1
* 0 5
= 1 13467
spec 49 1 1135
refl 48
law 13470
subst 13468 48 0 13469 13471
subst 13466 0 48 13472 13262
mp 13464 13465 13473
= 13292 1
= 13289 1
+ 64 5
* 6 17
= 1 13478
spec 62 1 1135
spec 61 5 13480
refl 11091
law 13482
subst 13479 11091 13477 13481 13483
= 13289 42
refl 13287
law 13486
subst 13485 59 64 1135 13487
subst 13476 13477 11091 13484 13488
subst 13475 13287 11091 13489 13295
intro 13490
gen 13491
mp 13463 13474 13492
gen 13493
mp 67 13460 13494
intro 13495
* 6 193
+ 13246 193
= 13497 13498
imp 61 13499
all 13500
+ 1186 0
= 11232 13502
ind 61
= 11236 1
+ 13257 0
= 1 13506
add0 1186
law 13508
refl 13502
law 13510
subst 13507 13502 1186 13509 13511
subst 1137 1186 13502 13512 13265
subst 13505 0 13502 13513 11240
mp 13503 13504 13514
* 168 6
= 13516 1
+ 8351 168
= 13518 1
+ 60 6
+ 69 5
+ 13521 168
= 13522 1
+ 60 5
s 13524
+ 13521 17
s 13526
= 13527 1
+ 13287 1
s 13529
+ 13289 5
s 13531
= 13532 1
+ 13287 193
+ 13289 6
= 13535 12460
refl 13534
law 13537
subst 13536 13287 13246 13298 13538
= 1 13535
addS 13287 1
law 13541
subst 13540 13534 13530 13542 13538
subst 13533 13534 13498 13539 13543
= 13527 193
+ 13521 1
+ 13303 5
= 13546 13547
+ 752 1
+ 13415 5
= 13549 13550
all 13551
spec 29 59 1135
spec 13552 1 13553
spec 13548 5 13554
refl 13525
law 13556
subst 13545 13524 13529 13555 13557
subst 13528 13530 13498 13544 13558
addS 60 5
law 13560
subst 13523 13525 13498 13559 13561
= 13518 12464
subst 13563 58 60 1135 11360
subst 13519 13520 13498 13562 13564
mulS 6 1
law 13566
subst 13517 11358 13498 13565 13567
intro 13568
gen 13569
mp 13501 13515 13570
gen 13571
mp 63 13496 13572
intro 13573
* 51 193
= 13575 193
imp 56 13576
all 13577
* 51 0
= 13579 0
ind 56
mul0 51
law 13582
mp 13580 13581 13583
* 51 6
= 13585 1
+ 55 51
+ 343 51
= 13588 1
+ 55 0
s 13590
+ 343 0
s 13592
= 13593 1
s 55
= 344 193
refl 13595
law 13597
subst 13596 55 1 1135 13598
= 13593 193
add0 55
law 13601
refl 13591
law 13603
subst 13600 13590 55 13602 13604
subst 13594 13595 193 13599 13605
addS 55 0
law 13607
subst 13589 13591 193 13606 13608
mulS 51 1
law 13610
subst 13586 13587 193 13609 13611
intro 13612
gen 13613
mp 13578 13584 13614
mp 57 13574 13615
intro 13616
= 5504 1
+ 1186 1
+ 13257 5
= 13620 1
= 13620 13
refl 13619
law 13623
subst 13622 1186 0 13262 13624
subst 13621 2 1 13232 13625
mulS 1 0
law 13627
subst 13618 13619 1 13626 13628
gen 13629
mp 54 13617 13630
intro 13631
* 0 193
= 13633 0
imp 49 13634
all 13635
* 0 0
= 13637 0
ind 49
mul0 0
law 13640
mp 13638 13639 13641
* 0 6
= 13643 1
+ 48 0
+ 13467 0
= 13646 1
add0 48
law 13648
subst 13647 48 0 1135 13649
mulS 0 1
law 13651
subst 13644 13645 0 13650 13652
intro 13653
gen 13654
mp 13636 13642 13655
mp 50 13632 13656
intro 13657
= 113 25
imp 13659 10494
= 128 8
= 127 5
imp 13661 13662
all 13663
spec 40 17 1135
spec 13664 5 13665
spec 13660 1 13666
= 135 1
= 12520 1
spec 14 5 8122
subst 13669 13 8 13670 1135
subst 13668 42 8 13671 12556
mp 36 13667 13672
intro 13673
gen 13674
gen 13675
gen 13676
mp 47 13658 13677
intro 13678
+ 17 193
= 13680 12458
imp 13681 37
imp 38 13682
all 13683
= 8095 2289
imp 13685 104
ind 38
subst 13212 2289 1 8129 1135
subst 1136 8095 1 13688 12477
intro 13689
mp 13686 13687 13690
= 12515 9
inj 25 8
law 13693
+ 112 6
= 13695 1
subst 13696 12458 9 13449 1135
= 1 13695
addS 17 1
law 13699
refl 13680
law 13701
subst 13698 13680 12515 13700 13702
subst 12518 13680 9 13697 13703
mp 13692 13694 13704
mp 36 1135 13705
intro 13706
intro 13707
gen 13708
mp 13684 13691 13709
gen 13710
gen 13711
mp 41 13679 13712
intro 13713
+ 112 18
= 13715 1
+ 1764 5
= 13717 1
+ 5462 1
+ 17 112
+ 13720 1
= 13721 6193
spec 5411 17 5412
spec 13722 1 13723
= 13717 13
spec 3942 5 3943
refl 19
law 13727
subst 13725 18 5462 13726 13728
subst 13718 13719 31 13724 13729
= 1 13717
+ 1764 1
= 13732 6192
spec 6217 5 6218
spec 13733 1 13734
subst 13731 19 20 13735 13728
subst 13716 19 31 13730 13736
gen 13737
gen 13738
gen 13739
mp 35 13714 13740
intro 13741
+ 17 13
+ 135 17
= 1 13744
spec 6217 1 6218
spec 5410 5 13746
refl 26
law 13748
subst 13745 26 13743 13747 13749
= 13715 113
refl 20
law 13752
subst 13751 8 13 5713 13753
subst 13716 13743 26 13750 13754
subst 13718 20 26 13755 13735
gen 13756
gen 13757
gen 13758
mp 30 13742 13759
intro 13760
+ 18 193
+ 17 12458
= 13762 13763
imp 21 13764
all 13765
+ 8 0
+ 5 2289
= 13767 13768
ind 21
+ 18 0
= 13771 1
= 18 25
= 1 8095
refl 2289
law 13775
subst 13774 2289 1 8129 13776
refl 8
law 13778
subst 13773 1 2289 13777 13779
add0 8
law 13781
subst 13772 8 13768 13780 13782
mp 13769 13770 13783
+ 1764 6
= 13785 1
s 19
s 13717
= 13788 1
s 20
s 13715
= 13791 1
+ 17 9
+ 112 13400
= 13794 113
= 1 12472
subst 13796 12458 9 13449 12488
refl 13793
law 13798
subst 13795 9 12458 13797 13799
= 1 13794
addS 17 8
law 13802
subst 13801 13793 13790 13803 13799
subst 13792 13793 13763 13800 13804
= 13788 193
refl 13787
law 13807
subst 13806 19 20 1135 13808
subst 13789 13790 13763 13805 13809
addS 18 1
law 13811
subst 13786 13787 13763 13810 13812
intro 13813
gen 13814
mp 13766 13784 13815
gen 13816
gen 13817
mp 24 13761 13818
intro 13819
= 12458 8065
imp 14 13821
all 13822
= 2289 2
ind 14
+ 0 5
= 1 13826
refl 2
law 13828
subst 13827 2 1 13232 13829
subst 13210 1 2 13830 8129
mp 13824 13825 13831
= 13400 1
s 13
= 1 8068
spec 11 1 1135
spec 10 5 13836
subst 13835 8065 13834 13837 8141
= 13400 193
refl 9
law 13840
subst 13839 8 13 1135 13841
subst 13833 13834 8065 13838 13842
subst 12473 9 8065 13843 13449
intro 13844
gen 13845
mp 13823 13832 13846
gen 13847
mp 16 13820 13848
intro 13849
+ 6 193
s 12458
= 13851 13852
imp 10 13853
all 13854
+ 193 0
= 13856 8126
ind 10
+ 6 0
= 13859 1
subst 12409 1 2289 13777 12434
add0 193
law 13862
subst 13860 193 8126 13861 13863
mp 13857 13858 13864
+ 168 6
= 13866 1
s 7
s 8071
= 13869 1
s 9
s 13400
= 13872 193
refl 13871
law 13874
subst 13873 9 12458 13797 13875
= 13869 193
refl 13868
law 13878
subst 13877 7 9 1135 13879
subst 13870 13871 13852 13876 13880
addS 6 1
law 13882
subst 13867 13868 13852 13881 13883
intro 13884
gen 13885
mp 13855 13865 13886
gen 13887
mp 12 13850 13888
intro 13889
+ 0 193
= 13891 193
imp 3 13892
all 13893
+ 0 0
= 13895 0
ind 3
add0 0
law 13898
mp 13896 13897 13899
+ 0 6
= 13901 1
s 2
s 13826
= 13904 193
refl 13903
law 13906
subst 13905 2 1 1135 13907
addS 0 1
law 13909
subst 13902 13903 193 13908 13910
intro 13911
gen 13912
mp 13894 13900 13913
mp 4 13890 13914"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n3 + n6) = n2) → False)) → False) → ((n3 + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n3) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((n1 + n5) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → (n4 = ((n0 + n1) * n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n2)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)))))))) → ((((∃ n6 : Nat, ((n3 + n6) = n2)) → ((n3 + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n3)) → (n4 = 0))) → ((((∃ n6 : Nat, ((n1 + n6) = n0)) → ((n1 + n5) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → (n5 = 0))) → (n4 = ((n0 + n1) * n5)))))))))))) :=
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
