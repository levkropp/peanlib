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
* 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
imp 10 7
= 2 0
= 3 5
imp 12 13
+ 1 3
= 15 2
imp 16 7
all 17
imp 18 7
s 5
+ 20 3
= 21 2
imp 22 7
all 23
imp 24 7
+ 4 5
v n2
= 26 27
imp 28 7
all 29
imp 30 7
imp 31 7
imp 25 32
imp 33 7
imp 19 34
imp 35 7
imp 14 36
imp 37 7
= 3 1
imp 38 39
all 40
imp 11 41
imp 41 11
imp 43 7
imp 42 44
imp 45 7
all 46"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
imp 172 107
all 215
all 216
+ 51 1
= 218 6
imp 219 83
all 220
imp 221 83
all 222
s 51
= 224 0
= 1 5
imp 225 226
= 218 224
imp 228 83
all 229
imp 230 83
= 7 224
imp 232 83
all 233
imp 234 83
* 224 1
+ 236 5
= 237 17
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
imp 231 244
imp 245 83
imp 227 246
imp 247 83
= 1 51
imp 191 249
imp 248 250
all 251
all 252
+ 1 1
= 5 254
imp 255 83
all 256
imp 257 83
= 236 5
imp 259 83
all 260
imp 261 83
imp 258 262
imp 262 258
imp 264 83
imp 263 265
imp 266 83
all 267
= 8 0
imp 269 83
all 270
imp 271 83
imp 272 190
all 273
* 111 1
= 275 17
imp 276 83
all 277
imp 278 83
= 275 18
imp 280 83
all 281
imp 282 83
= 275 5
imp 284 83
all 285
imp 286 83
imp 283 287
imp 279 288
all 289
all 290
all 291
imp 283 279
imp 287 293
all 294
all 295
all 296
+ 17 147
+ 0 275
= 298 299
imp 300 83
all 301
imp 302 83
imp 303 83
all 304
imp 305 83
= 70 5
imp 307 83
all 308
imp 309 83
imp 306 310
all 311
all 312
* 126 5
+ 111 314
* 126 1
+ 17 316
= 315 317
imp 318 83
all 319
imp 320 83
imp 321 83
all 322
imp 323 83
+ 17 314
+ 111 316
= 325 326
imp 327 83
all 328
imp 329 83
imp 330 83
all 331
imp 332 83
imp 324 333
all 334
all 335
all 336
= 218 5
imp 338 83
all 339
imp 340 83
imp 341 196
all 342
s 111
= 7 344
imp 345 83
all 346
imp 347 83
* 344 1
+ 349 5
= 350 17
imp 351 83
all 352
imp 353 83
imp 354 83
imp 348 355
imp 356 83
imp 357 83
all 358
imp 359 83
all 360
all 361
= 7 111
imp 363 83
all 364
imp 365 83
+ 69 1
= 367 111
imp 368 83
imp 366 369
imp 370 83
imp 371 83
all 372
imp 373 83
imp 374 83
all 375
imp 376 83
imp 341 377
all 378
all 379
= 17 0
= 5 0
imp 381 382
= 218 111
imp 384 83
all 385
imp 386 83
= 7 126
imp 388 83
all 389
imp 390 83
* 111 17
+ 392 1
= 393 126
imp 394 83
imp 391 395
imp 396 83
imp 397 83
all 398
imp 399 83
imp 387 400
imp 401 83
imp 383 402
imp 403 83
imp 371 404
all 405
all 406
all 407
all 408
imp 382 190
= 218 17
imp 411 83
all 412
imp 413 83
imp 414 374
imp 415 83
imp 410 416
imp 417 83
imp 418 83
all 419
imp 420 83
all 421
all 422
= 7 17
imp 424 83
all 425
imp 426 83
imp 199 427
all 428
all 429
s 126
+ 431 1
v n5
s 433
= 432 434
imp 435 83
all 436
imp 437 83
* 431 5
+ 439 111
= 440 433
* 431 1
+ 442 17
= 443 433
imp 444 203
imp 441 445
imp 438 446
all 447
all 448
all 449
all 450
all 451
all 452
+ 344 1
= 454 433
imp 455 83
all 456
imp 457 83
* 126 111
+ 459 17
= 460 433
imp 461 83
imp 458 462
imp 463 83
= 7 433
imp 465 83
all 466
imp 467 83
+ 314 1
= 469 433
imp 470 83
imp 468 471
imp 472 83
= 111 5
= 17 1
imp 475 83
imp 474 476
imp 477 83
imp 473 478
imp 464 479
all 480
all 481
all 482
all 483
all 484
all 485
= 1 111
imp 381 487
+ 275 5
= 489 126
imp 490 83
all 491
imp 492 83
imp 493 83
imp 366 494
imp 495 83
imp 387 496
imp 497 83
imp 488 498
imp 499 83
imp 500 371
imp 404 501
imp 387 502
all 503
all 504
all 505
all 506
imp 500 368
imp 404 508
all 509
all 510
all 511
all 512
= 1 17
imp 382 514
+ 70 5
= 516 111
imp 517 83
all 518
imp 519 83
imp 520 83
imp 427 521
imp 522 83
imp 414 523
imp 524 83
imp 515 525
imp 526 83
+ 126 275
= 298 528
imp 529 83
all 530
imp 531 83
imp 532 83
all 533
imp 534 83
imp 527 535
all 536
all 537
all 538
imp 371 500
all 540
all 541
all 542
all 543
imp 527 83
all 545
imp 546 83
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 341 553
all 554
all 555
imp 191 107
imp 310 557
all 558
all 559
+ 17 126
* 433 5
+ 561 562
+ 17 111
* 433 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 310 306
all 593
all 594
+ 111 17
+ 596 316
= 315 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 287
imp 287 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 324 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 324 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 366 103
imp 636 637
imp 324 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 275
= 298 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 218 433
imp 695 83
all 696
imp 697 83
= 168 433
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 514
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 468 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 433 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 381 693
+ 275 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 387 760
imp 761 83
imp 752 762
imp 763 83
imp 500 103
imp 764 765
all 766
all 767
all 768
all 769
= 516 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 427 775
imp 776 83
imp 414 777
imp 778 83
imp 410 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 527 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 382 487
= 516 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 427 812
imp 813 83
imp 414 814
imp 815 83
imp 807 816
imp 817 83
imp 818 514
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 248 190
all 826
imp 258 827
imp 827 258
imp 829 83
imp 828 830
imp 831 83
all 832
imp 258 83
imp 248 249
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
imp 262 83
imp 836 843
imp 843 836
hyp
spec 841 1 846
mp 837 846 846
intro 848
intro 849
mp 840 847 850
intro 851
dne 852
spec 267 1 846
mp 263 846 846
intro 855
intro 856
mp 266 854 857
intro 858
dne 859
mp 258 860 846
mp 262 846 861
intro 862
mp 834 853 863
intro 864
mp 845 846 865
mp 838 846 846
intro 867
intro 868
mp 840 847 869
intro 870
dne 871
mp 836 872 846
mp 264 846 846
intro 874
intro 875
mp 266 854 876
intro 877
dne 878
mp 262 879 846
mp 258 873 880
intro 881
intro 882
mp 844 866 883
intro 884
gen 885
intro 886
imp 225 514
= 237 111
imp 889 83
all 890
imp 891 83
imp 892 83
imp 235 893
imp 894 83
imp 231 895
imp 896 83
imp 888 897
imp 898 83
imp 899 250
spec 252 5 846
spec 900 1 901
mp 248 902 846
= 17 254
imp 904 83
all 905
imp 906 83
= 236 17
imp 908 83
all 909
imp 910 83
imp 907 911
imp 911 907
imp 913 83
imp 912 914
spec 267 5 846
mp 913 846 846
intro 917
intro 918
mp 915 916 919
intro 920
dne 921
imp 190 911
imp 911 190
imp 924 83
imp 923 925
= 236 111
imp 927 83
all 928
imp 929 83
imp 190 930
imp 930 190
imp 932 83
imp 931 933
imp 934 83
imp 899 935
= 70 126
imp 937 83
all 938
imp 939 83
imp 190 940
imp 940 190
imp 942 83
imp 941 943
imp 944 83
imp 818 945
all 946
spec 796 5 846
spec 947 224 948
spec 936 1 949
mp 248 950 846
mp 923 846 846
intro 952
intro 953
mp 926 951 954
intro 955
dne 956
mp 190 957 846
mp 911 922 958
mp 907 846 959
intro 960
mp 191 903 961
intro 962
gen 963
intro 964
mp 837 846 965
imp 248 83
all 967
spec 548 1 846
spec 547 224 969
= 0 51
= 218 51
imp 972 83
all 973
imp 974 83
= 0 1
imp 976 83
imp 341 977
spec 188 0 846
spec 978 51 979
spec 222 0 846
mp 975 980 981
imp 899 249
spec 983 1 846
mp 248 984 846
imp 899 190
all 986
imp 907 987
imp 987 907
imp 989 83
imp 988 990
spec 832 5 846
mp 988 846 846
intro 993
intro 994
mp 991 992 995
intro 996
dne 997
mp 907 998 846
spec 986 1 999
mp 248 1000 846
refl 1
law 1002
subst 226 1 0 1001 1003
subst 976 1 51 985 1004
mp 971 982 1005
mp 83 846 1006
intro 1007
gen 1008
mp 968 970 1009
intro 1010
dne 1011
intro 1012
intro 1013
mp 838 966 1014
intro 1015
gen 1016
mp 842 887 1017
intro 1018
* 224 5
+ 17 1020
+ 0 236
= 1021 1022
imp 1023 83
all 1024
imp 1025 83
imp 1026 83
all 1027
imp 1028 83
+ 111 69
+ 0 70
= 1030 1031
imp 1032 83
all 1033
imp 1034 83
imp 1035 83
all 1036
imp 1037 83
imp 527 190
all 1039
imp 341 1040
imp 1038 1041
spec 824 1 846
spec 823 0 1043
spec 1042 224 1044
imp 262 1029
spec 594 224 846
spec 1046 1 1047
mp 262 1048 861
mp 1029 1045 1049
+ 51 51
= 1051 224
spec 229 51 846
= 1 224
= 1 1051
= 1051 1
+ 51 0
s 1057
= 1058 192
add0 51
law 1060
refl 1058
law 1062
subst 1059 1057 51 1061 1063
addS 51 0
law 1065
subst 1056 1058 224 1064 1066
refl 1051
law 1068
subst 1055 1051 224 1067 1069
refl 224
law 1071
subst 1054 224 1051 1070 1072
mp 1052 1053 1073
intro 1074
mp 231 1050 1075
intro 1076
mp 828 846 1077
imp 1029 262
spec 312 224 846
spec 1079 1 1080
+ 111 1020
= 1082 1022
imp 1083 83
all 1084
imp 1085 83
imp 1086 83
all 1087
imp 1088 83
+ 126 1020
+ 17 236
= 1090 1091
imp 1092 83
all 1093
imp 1094 83
imp 1095 83
all 1096
imp 1097 83
spec 986 1 846
mp 248 1099 846
+ 111 236
= 1021 1101
imp 1102 83
all 1103
imp 1104 83
imp 1105 83
all 1106
imp 1107 83
= 1082 1091
imp 1109 83
all 1110
imp 1111 83
imp 1112 83
all 1113
imp 1114 83
imp 1115 1108
all 1116
spec 336 224 846
spec 1117 1 1118
spec 1116 5 1119
+ 126 236
= 1021 1121
imp 1122 83
all 1123
imp 1124 83
imp 1125 83
all 1126
imp 1127 83
imp 899 1128
+ 433 275
= 298 1130
imp 1131 83
all 1132
imp 1133 83
imp 1134 83
all 1135
imp 1136 83
imp 818 1137
all 1138
spec 538 5 846
spec 1139 224 1140
spec 1129 1 1141
mp 248 1142 846
mp 1108 1120 1143
subst 1098 1 0 1100 1144
mp 1089 846 1145
intro 1146
gen 1147
mp 968 970 1148
intro 1149
dne 1150
mp 1029 1081 1151
mp 262 879 1152
intro 1153
mp 829 1078 1154
intro 1155
gen 1156
mp 833 1019 1157
intro 1158
= 454 17
imp 1160 83
all 1161
imp 1162 83
= 168 126
imp 1164 83
all 1165
imp 1166 83
imp 391 103
imp 1167 1168
imp 651 1169
all 1170
spec 641 5 846
spec 1171 1 1172
spec 639 17 1173
+ 433 147
= 1175 528
imp 1176 83
all 1177
imp 1178 83
imp 1179 83
all 1180
imp 1181 83
+ 728 316
= 315 1183
imp 1184 83
all 1185
imp 1186 83
imp 1187 83
all 1188
imp 1189 83
+ 728 314
= 1191 317
imp 1192 83
all 1193
imp 1194 83
imp 1195 83
all 1196
imp 1197 83
imp 1198 324
imp 1190 1199
+ 126 729
+ 111 731
= 1201 1202
imp 1203 83
all 1204
imp 1205 83
imp 1206 83
all 1207
imp 1208 83
+ 111 729
+ 17 731
= 1210 1211
imp 1212 83
all 1213
imp 1214 83
imp 1215 83
all 1216
imp 1217 83
= 1201 1211
imp 1219 83
all 1220
imp 1221 83
imp 1222 83
all 1223
imp 1224 83
imp 1218 1225
imp 1209 1226
all 1227
all 1228
spec 663 5 846
spec 1229 1 1230
spec 661 111 1231
spec 1200 17 1232
= 1 126
imp 381 1234
= 489 433
imp 1236 83
all 1237
imp 1238 83
imp 1239 83
imp 366 1240
imp 1241 83
imp 387 1242
imp 1243 83
imp 1235 1244
imp 1245 83
= 325 1183
imp 1247 83
all 1248
imp 1249 83
imp 1250 83
all 1251
imp 1252 83
imp 1246 1253
= 1 433
imp 382 1255
= 516 728
imp 1257 83
all 1258
imp 1259 83
imp 1260 83
imp 427 1261
imp 1262 83
imp 414 1263
imp 1264 83
imp 1256 1265
imp 1266 83
v n7
+ 1268 275
= 298 1269
imp 1270 83
all 1271
imp 1272 83
imp 1273 83
all 1274
imp 1275 83
imp 1267 1276
all 1277
spec 538 111 846
spec 1278 5 1279
spec 1254 1 1280
mp 818 1281 846
mp 1137 1233 1282
mp 1182 1283 846
mp 535 1174 1284
mp 815 846 846
intro 1286
intro 1287
mp 817 846 1288
intro 1289
dne 1290
= 218 344
imp 1292 83
all 1293
imp 1294 83
= 218 431
imp 1296 83
all 1297
imp 1298 83
= 432 5
imp 1300 83
all 1301
imp 1302 83
imp 1303 341
imp 1299 1304
imp 107 341
imp 414 1306
all 1307
spec 124 51 846
spec 1308 167 1309
spec 1305 5 1310
= 2 111
imp 1312 83
all 1313
imp 1314 83
imp 96 222
spec 174 0 846
spec 1316 17 1317
spec 96 17 846
mp 1315 1318 1319
mp 1295 1311 1320
mp 1163 1321 846
mp 414 1291 1322
mp 427 846 846
intro 1324
intro 1325
mp 813 1323 1326
intro 1327
dne 1328
mp 427 1285 1329
mp 1163 1330 846
intro 1331
gen 1332
intro 1333
intro 1334
gen 1335
gen 1336
gen 1337
mp 825 1159 1338
intro 1339
+ 126 147
= 1341 299
imp 1342 83
all 1343
imp 1344 83
imp 1345 83
all 1346
imp 1347 83
+ 0 316
= 325 1349
imp 1350 83
all 1351
imp 1352 83
imp 1353 83
all 1354
imp 1355 83
imp 1356 287
spec 312 5 846
spec 1357 17 1358
+ 433 314
= 1360 317
imp 1361 83
all 1362
imp 1363 83
imp 1364 83
all 1365
imp 1366 83
+ 17 562
= 1368 575
imp 1369 83
all 1370
imp 1371 83
imp 1372 83
all 1373
imp 1374 83
imp 651 1375
all 1376
spec 336 5 846
spec 1377 1 1378
spec 334 17 1379
+ 433 316
= 325 1381
imp 1382 83
all 1383
imp 1384 83
imp 1385 83
all 1386
imp 1387 83
imp 500 1388
imp 382 1234
= 516 433
imp 1391 83
all 1392
imp 1393 83
imp 1394 83
imp 427 1395
imp 1396 83
imp 414 1397
imp 1398 83
imp 1390 1399
imp 1400 83
+ 728 275
= 298 1402
imp 1403 83
all 1404
imp 1405 83
imp 1406 83
all 1407
imp 1408 83
imp 1401 1409
all 1410
spec 538 17 846
spec 1411 5 1412
spec 1389 1 1413
mp 527 1414 846
mp 535 1380 1415
subst 1367 1 0 846 1416
mp 1348 1359 1417
intro 1418
mp 789 846 1419
imp 381 190
= 489 0
imp 1422 83
all 1423
imp 1424 83
imp 1425 83
imp 366 1426
imp 1427 83
imp 387 1428
imp 1429 83
imp 1421 1430
imp 1431 83
imp 1432 83
all 1433
imp 781 83
all 1435
imp 1436 83
spec 548 0 846
spec 1437 5 1438
= 111 0
imp 1440 190
= 218 126
imp 1442 83
all 1443
imp 1444 83
+ 316 5
= 1446 0
imp 1447 83
all 1448
imp 1449 83
imp 1450 83
imp 391 1451
imp 1452 83
imp 1445 1453
imp 1454 83
imp 1441 1455
imp 1456 83
imp 1457 190
spec 783 17 846
spec 1458 1 1459
mp 1432 1460 846
= 1360 1349
imp 1462 83
all 1463
imp 1464 83
imp 1465 83
all 1466
imp 1467 83
imp 1468 103
imp 103 1468
imp 1470 83
imp 1469 1471
= 17 126
imp 1440 1473
= 454 126
imp 1475 83
all 1476
imp 1477 83
+ 316 111
= 1479 433
imp 1480 83
all 1481
imp 1482 83
imp 1483 83
imp 1478 1484
imp 1485 83
imp 1445 1486
imp 1487 83
imp 1474 1488
imp 1489 83
+ 728 562
+ 0 565
= 1491 1492
imp 1493 83
all 1494
imp 1495 83
imp 1496 83
all 1497
imp 1498 83
imp 1499 475
imp 475 1499
imp 1501 83
imp 1500 1502
imp 1503 83
imp 1457 1504
imp 1490 1505
= 5 433
imp 692 1507
= 703 728
imp 1509 83
all 1510
imp 1511 83
imp 1512 83
imp 702 1513
imp 1514 83
imp 698 1515
imp 1516 83
imp 1508 1517
imp 1518 83
imp 692 190
= 716 0
imp 1521 83
all 1522
imp 1523 83
imp 1524 83
imp 468 1525
imp 1526 83
imp 698 1527
imp 1528 83
imp 1520 1529
imp 1530 83
+ 1268 729
+ 0 731
= 1532 1533
imp 1534 83
all 1535
imp 1536 83
imp 1537 83
all 1538
imp 1539 83
imp 1540 103
imp 103 1540
imp 1542 83
imp 1541 1543
imp 1544 83
imp 1531 1545
imp 1519 1546
all 1547
= 433 0
= 5 728
imp 1549 1550
= 218 728
imp 1552 83
all 1553
imp 1554 83
= 168 728
imp 1556 83
all 1557
imp 1558 83
+ 731 17
= 1560 1268
imp 1561 83
all 1562
imp 1563 83
imp 1564 83
imp 1559 1565
imp 1566 83
imp 1555 1567
imp 1568 83
imp 1551 1569
imp 1570 83
imp 1549 514
= 7 728
imp 1573 83
all 1574
imp 1575 83
+ 731 5
= 1577 111
imp 1578 83
all 1579
imp 1580 83
imp 1581 83
imp 1576 1582
imp 1583 83
imp 1555 1584
imp 1585 83
imp 1572 1586
imp 1587 83
v n8
* 1268 5
+ 1589 1590
* 1268 1
+ 126 1592
= 1591 1593
imp 1594 83
all 1595
imp 1596 83
imp 1597 83
all 1598
imp 1599 83
imp 1600 103
imp 103 1600
imp 1602 83
imp 1601 1603
imp 1604 83
imp 1588 1605
imp 1571 1606
all 1607
all 1608
= 728 0
imp 1610 693
= 218 1268
imp 1612 83
all 1613
imp 1614 83
= 168 1268
imp 1616 83
all 1617
imp 1618 83
+ 1592 17
= 1620 126
imp 1621 83
all 1622
imp 1623 83
imp 1624 83
imp 1619 1625
imp 1626 83
imp 1615 1627
imp 1628 83
imp 1611 1629
imp 1630 83
imp 1610 514
= 7 1268
imp 1633 83
all 1634
imp 1635 83
+ 1592 5
= 1637 111
imp 1638 83
all 1639
imp 1640 83
imp 1641 83
imp 1636 1642
imp 1643 83
imp 1615 1644
imp 1645 83
imp 1632 1646
imp 1647 83
* 1589 5
+ 433 1649
* 1589 1
+ 126 1651
= 1650 1652
imp 1653 83
all 1654
imp 1655 83
imp 1656 83
all 1657
imp 1658 83
imp 1659 103
imp 103 1659
imp 1661 83
imp 1660 1662
imp 1663 83
imp 1648 1664
imp 1631 1665
all 1666
all 1667
all 1668
spec 750 17 846
spec 1669 111 1670
spec 1609 0 1671
spec 1548 5 1672
spec 1506 1 1673
mp 764 1674 846
mp 1432 1675 846
mp 1469 846 846
intro 1677
intro 1678
mp 1472 1676 1679
intro 1680
dne 1681
= 275 126
imp 1683 83
all 1684
imp 1685 83
= 316 5
imp 1687 83
all 1688
imp 1689 83
= 1368 1492
imp 1691 83
all 1692
imp 1693 83
imp 1694 83
all 1695
imp 1696 83
imp 1690 1697
spec 594 17 846
spec 1698 111 1699
mp 1686 1700 846
mp 1468 1682 1701
subst 475 1 0 1461 1702
mp 382 846 1703
intro 1704
gen 1705
mp 1434 1439 1706
intro 1707
dne 1708
intro 1709
mp 790 1420 1710
intro 1711
intro 1712
gen 1713
gen 1714
gen 1715
mp 797 1340 1716
intro 1717
= 0 0
imp 382 1719
+ 70 0
= 1721 0
imp 1722 83
all 1723
imp 1724 83
imp 1725 83
imp 414 1726
imp 1727 83
imp 414 1728
imp 1729 83
imp 1720 1730
imp 1731 83
= 753 0
imp 1733 83
all 1734
imp 1735 83
imp 1736 83
imp 636 1737
imp 1738 83
imp 387 1739
imp 1740 83
imp 383 1741
imp 1742 83
imp 1432 103
imp 1743 1744
imp 1440 382
+ 316 17
= 1747 0
imp 1748 83
all 1749
imp 1750 83
imp 1751 83
imp 1167 1752
imp 1753 83
imp 1445 1754
imp 1755 83
imp 1746 1756
imp 1757 83
imp 1457 103
imp 1758 1759
all 1760
all 1745
all 1762
spec 769 0 846
spec 1763 5 1764
spec 1761 1 1765
spec 1745 0 1766
mp 781 1767 846
refl 0
law 1769
intro 1770
mp 1720 846 1771
mp 414 846 846
* 5 0
+ 1774 0
= 1775 0
spec 1723 0 846
* 17 0
+ 1778 0
= 1779 1
+ 0 0
add0 0
law 1782
+ 1 0
= 1779 1784
mul0 5
law 1786
refl 1775
law 1788
subst 1785 1774 0 1787 1789
subst 1780 1781 0 1783 1790
mp 1776 1777 1791
intro 1792
mp 1725 1773 1793
intro 1794
intro 1795
mp 1729 1772 1796
intro 1797
mp 1732 1768 1798
intro 1799
gen 1800
gen 1801
mp 784 1718 1802
intro 1803
imp 381 83
imp 1478 755
imp 1806 83
= 1747 433
imp 1808 83
all 1809
imp 1810 83
imp 1811 83
imp 1167 1812
imp 1813 83
= 111 17
imp 458 1809
imp 1816 83
imp 1815 83
imp 103 1818
= 432 433
imp 1820 83
all 1821
imp 1822 83
+ 314 111
= 1824 433
imp 1825 83
imp 1823 1826
imp 1827 83
+ 434 1
= 1829 728
imp 1830 83
all 1831
imp 1832 83
* 433 17
+ 1834 126
= 1835 728
imp 1836 83
imp 1833 1837
imp 1838 83
+ 562 1
= 1840 728
imp 1841 83
imp 1576 1842
imp 1843 83
= 126 1
imp 1845 83
imp 37 1846
imp 1847 83
imp 1844 1848
imp 1839 1849
s 728
+ 1851 1
= 1852 1268
imp 1853 83
all 1854
imp 1855 83
* 728 111
+ 1857 433
= 1858 1268
imp 1859 83
imp 1856 1860
imp 1861 83
+ 729 1
= 1863 1268
imp 1864 83
imp 1636 1865
imp 1866 83
= 433 1
imp 1868 83
imp 474 1869
imp 1870 83
imp 1867 1871
imp 1862 1872
all 1873
= 454 1589
imp 1875 83
all 1876
imp 1877 83
* 1268 126
+ 1879 17
= 1880 1589
imp 1881 83
imp 1878 1882
imp 1883 83
= 7 1589
imp 1885 83
all 1886
imp 1887 83
+ 1590 1
= 1889 1589
imp 1890 83
imp 1888 1891
imp 1892 83
= 126 5
imp 1894 476
imp 1895 83
imp 1893 1896
imp 1884 1897
all 1898
all 1899
v n9
= 454 1901
imp 1902 83
all 1903
imp 1904 83
* 1589 111
+ 1906 17
= 1907 1901
imp 1908 83
imp 1905 1909
imp 1910 83
= 7 1901
imp 1912 83
all 1913
imp 1914 83
+ 1649 1
= 1916 1901
imp 1917 83
imp 1915 1918
imp 1919 83
imp 1920 478
imp 1911 1921
all 1922
all 1923
all 1924
v n10
= 460 1926
imp 1927 83
imp 458 1928
imp 1929 83
= 469 1926
imp 1931 83
imp 468 1932
imp 1933 83
imp 1934 478
imp 1930 1935
all 1936
all 1937
all 1938
all 1939
spec 485 433 846
spec 1940 126 1941
spec 1925 5 1942
spec 1900 111 1943
spec 1874 1 1944
spec 1850 17 1945
mp 1828 1946 846
mp 1817 1947 846
mp 1815 846 846
intro 1949
intro 1950
mp 1819 1948 1951
intro 1952
dne 1953
intro 1954
mp 458 846 846
mp 1808 1956 846
intro 1957
mp 1817 1955 1958
mp 1815 846 1959
intro 1960
gen 1961
mp 1810 846 1962
intro 1963
dne 1964
intro 1965
mp 1811 846 846
intro 1967
intro 1968
mp 1813 846 1969
intro 1970
dne 1971
mp 1811 1966 1972
intro 1973
mp 1167 846 846
intro 1975
intro 1976
mp 1813 846 1977
intro 1978
dne 1979
mp 1167 1974 1980
intro 1981
= 5 126
imp 1440 1983
imp 1445 1814
imp 1985 83
imp 1984 1986
mp 1985 846 846
intro 1988
intro 1989
mp 1987 846 1990
intro 1991
dne 1992
= 0 111
imp 1994 83
= 2 126
imp 1996 83
all 1997
imp 1998 83
imp 977 341
imp 96 2000
spec 209 0 846
spec 2001 111 2002
spec 96 111 846
mp 1999 2003 2004
subst 190 0 111 846 1770
mp 1440 846 2006
intro 2007
mp 1995 2005 2008
mp 1445 1993 2009
mp 1814 1982 2010
intro 2011
mp 1478 846 846
mp 754 2013 846
intro 2014
mp 1807 2012 2015
mp 37 846 2016
intro 2017
gen 2018
mp 756 846 2019
intro 2020
dne 2021
intro 2022
mp 757 846 846
intro 2024
intro 2025
mp 759 846 2026
intro 2027
dne 2028
mp 757 2023 2029
intro 2030
mp 636 846 846
intro 2032
intro 2033
mp 759 846 2034
intro 2035
dne 2036
mp 636 2031 2037
intro 2038
mp 761 846 846
intro 2040
intro 2041
mp 763 846 2042
intro 2043
dne 2044
= 0 17
imp 2046 83
spec 2001 17 2002
mp 1315 2048 1319
subst 190 0 17 846 1770
mp 381 846 2050
intro 2051
mp 2047 2049 2052
mp 387 2045 2053
mp 760 2039 2054
mp 103 846 2055
intro 2056
mp 488 846 846
intro 2058
intro 2059
mp 499 846 2060
intro 2061
dne 2062
mp 381 2063 846
subst 226 1 111 2064 1003
mp 752 846 846
intro 2066
intro 2067
mp 763 846 2068
intro 2069
dne 2070
mp 381 2071 846
subst 475 111 1 2065 2072
mp 103 846 2073
intro 2074
mp 1805 2057 2075
intro 2076
dne 2077
intro 2078
intro 2079
gen 2080
gen 2081
gen 2082
gen 2083
mp 770 1804 2084
intro 2085
imp 692 83
+ 126 1590
+ 17 1592
= 2088 2089
imp 2090 83
all 2091
imp 2092 83
imp 2093 83
all 2094
imp 2095 83
= 454 728
imp 2097 83
all 2098
imp 2099 83
imp 1576 475
imp 2100 2101
imp 2096 2102
+ 111 1649
+ 17 1651
= 2104 2105
imp 2106 83
all 2107
imp 2108 83
imp 2109 83
all 2110
imp 2111 83
imp 1636 103
imp 1619 2113
imp 2112 2114
all 2115
spec 641 126 846
spec 2116 5 2117
spec 2103 1 2118
= 730 1211
imp 2120 83
all 2121
imp 2122 83
imp 2123 83
all 2124
imp 2125 83
+ 433 731
= 1210 2127
imp 2128 83
all 2129
imp 2130 83
imp 2131 83
all 2132
imp 2133 83
+ 728 1592
= 2088 2135
imp 2136 83
all 2137
imp 2138 83
imp 2139 83
all 2140
imp 2141 83
+ 728 1590
= 2143 2089
imp 2144 83
all 2145
imp 2146 83
imp 2147 83
all 2148
imp 2149 83
imp 2150 2096
imp 2142 2151
+ 111 1651
= 1650 2153
imp 2154 83
all 2155
imp 2156 83
imp 2157 83
all 2158
imp 2159 83
= 1650 2105
imp 2161 83
all 2162
imp 2163 83
imp 2164 83
all 2165
imp 2166 83
imp 2112 2167
imp 2160 2168
all 2169
* 1901 5
+ 126 2171
* 1901 1
+ 111 2173
= 2172 2174
imp 2175 83
all 2176
imp 2177 83
imp 2178 83
all 2179
imp 2180 83
+ 111 2171
+ 17 2173
= 2182 2183
imp 2184 83
all 2185
imp 2186 83
imp 2187 83
all 2188
imp 2189 83
= 2172 2183
imp 2191 83
all 2192
imp 2193 83
imp 2194 83
all 2195
imp 2196 83
imp 2190 2197
imp 2181 2198
all 2199
all 2200
spec 663 126 846
spec 2201 5 2202
spec 2170 111 2203
spec 2152 1 2204
imp 1549 1234
= 1577 433
imp 2207 83
all 2208
imp 2209 83
imp 2210 83
imp 1576 2211
imp 2212 83
imp 1555 2213
imp 2214 83
imp 2206 2215
imp 2216 83
+ 17 1590
= 2218 2135
imp 2219 83
all 2220
imp 2221 83
imp 2222 83
all 2223
imp 2224 83
imp 2217 2225
spec 1278 126 1279
spec 2226 5 2227
mp 714 2228 846
mp 2134 2205 2229
+ 433 1592
= 2143 2231
imp 2232 83
all 2233
imp 2234 83
imp 2235 83
all 2236
imp 2237 83
+ 433 1590
= 2239 2089
imp 2240 83
all 2241
imp 2242 83
imp 2243 83
all 2244
imp 2245 83
imp 2246 2150
imp 2238 2247
+ 1268 1649
= 2249 2153
imp 2250 83
all 2251
imp 2252 83
imp 2253 83
all 2254
imp 2255 83
= 2249 2105
imp 2257 83
all 2258
imp 2259 83
imp 2260 83
all 2261
imp 2262 83
imp 2112 2263
imp 2256 2264
all 2265
spec 2201 111 2202
spec 2266 17 2267
spec 2248 1 2268
mp 739 2269 846
+ 17 729
= 2271 732
imp 2272 83
all 2273
imp 2274 83
imp 2275 83
all 2276
imp 2277 83
+ 111 1590
= 2279 2089
imp 2280 83
all 2281
imp 2282 83
imp 2283 83
all 2284
imp 2285 83
+ 111 1592
= 2218 2287
imp 2288 83
all 2289
imp 2290 83
imp 2291 83
all 2292
imp 2293 83
imp 2286 2294
+ 17 1649
= 2296 2153
imp 2297 83
all 2298
imp 2299 83
imp 2300 83
all 2301
imp 2302 83
imp 2112 2303
all 2304
spec 336 126 846
spec 2305 1 2306
spec 2295 17 2307
imp 1549 487
= 1577 126
imp 2310 83
all 2311
imp 2312 83
imp 2313 83
imp 1576 2314
imp 2315 83
imp 1555 2316
imp 2317 83
imp 2309 2318
imp 2319 83
= 2218 2231
imp 2321 83
all 2322
imp 2323 83
imp 2324 83
all 2325
imp 2326 83
imp 2320 2327
spec 1411 126 1412
spec 2328 1 2329
mp 727 2330 846
mp 2278 2308 2331
mp 1225 2270 2332
mp 2126 2230 2333
mp 1218 2119 2334
mp 711 846 846
intro 2336
intro 2337
mp 713 846 2338
intro 2339
dne 2340
= 0 126
imp 2342 83
= 2 433
imp 2344 83
all 2345
imp 2346 83
spec 2001 126 2002
spec 96 126 846
mp 2347 2348 2349
subst 190 0 126 846 1770
mp 692 846 2351
intro 2352
mp 2343 2350 2353
mp 698 2341 2354
mp 702 846 846
intro 2356
intro 2357
mp 709 2355 2358
intro 2359
dne 2360
mp 702 2335 2361
mp 724 846 846
intro 2363
intro 2364
mp 726 846 2365
intro 2366
dne 2367
mp 698 2368 2354
mp 468 846 846
intro 2370
intro 2371
mp 722 2369 2372
intro 2373
dne 2374
mp 468 2362 2375
mp 103 846 2376
intro 2377
mp 715 846 846
intro 2379
intro 2380
mp 726 846 2381
intro 2382
dne 2383
mp 692 2384 846
subst 226 1 17 2385 1003
+ 433 675
+ 126 48
= 2387 2388
imp 2389 83
all 2390
imp 2391 83
imp 2392 83
all 2393
imp 2394 83
imp 2395 1815
imp 1815 2395
imp 2397 83
imp 2396 2398
+ 728 675
= 2400 677
imp 2401 83
all 2402
imp 2403 83
imp 2404 83
all 2405
imp 2406 83
imp 2407 1845
imp 1845 2407
imp 2409 83
imp 2408 2410
imp 2411 83
spec 690 111 846
spec 2412 17 2413
mp 2396 846 846
intro 2415
intro 2416
mp 2399 2414 2417
intro 2418
dne 2419
+ 728 69
+ 433 70
= 2421 2422
imp 2423 83
all 2424
imp 2425 83
imp 2426 83
all 2427
imp 2428 83
subst 2429 126 0 846 846
mp 2395 2420 2430
subst 1845 17 1 2386 2431
mp 694 846 846
intro 2433
intro 2434
mp 713 846 2435
intro 2436
dne 2437
mp 692 2438 846
subst 475 111 1 2432 2439
mp 103 846 2440
intro 2441
mp 2087 2378 2442
intro 2443
dne 2444
intro 2445
mp 740 846 2446
= 1210 732
imp 2448 83
all 2449
imp 2450 83
imp 2451 83
all 2452
imp 2453 83
= 730 1202
imp 2455 83
all 2456
imp 2457 83
imp 2458 83
all 2459
imp 2460 83
= 2143 1593
imp 2462 83
all 2463
imp 2464 83
imp 2465 83
all 2466
imp 2467 83
imp 2096 2150
imp 2468 2469
spec 2266 5 2267
spec 2470 17 2471
= 2218 1593
imp 2473 83
all 2474
imp 2475 83
imp 2476 83
all 2477
imp 2478 83
imp 2096 2479
spec 2305 5 2306
spec 2480 111 2481
mp 2134 2482 2229
mp 2461 2472 2483
refl 5
law 2485
subst 514 5 1 846 2486
subst 2327 1 5 2487 2331
mp 2454 2484 2488
intro 2489
mp 741 2447 2490
intro 2491
intro 2492
intro 2493
gen 2494
gen 2495
gen 2496
gen 2497
gen 2498
mp 751 2086 2499
intro 2500
* 0 17
+ 126 2502
= 2503 1
= 676 1
+ 17 0
add0 17
law 2507
= 676 112
spec 49 1 846
refl 677
law 2511
subst 2509 48 0 2510 2512
subst 2505 2506 17 2508 2513
subst 2504 677 17 2514 846
= 1 2503
+ 111 0
add0 111
law 2518
= 2503 127
spec 49 5 846
refl 676
law 2522
subst 2520 675 0 2521 2523
subst 2504 2517 111 2519 2524
subst 2516 676 111 2525 2523
subst 1845 676 17 2515 2526
mp 1815 846 2527
intro 2528
gen 2529
mp 680 846 2530
intro 2531
dne 2532
mp 37 846 2533
intro 2534
gen 2535
mp 683 846 2536
intro 2537
dne 2538
intro 2539
mp 685 846 2540
+ 126 675
= 2542 677
imp 2543 83
all 2544
imp 2545 83
imp 2546 83
all 2547
imp 2548 83
+ 17 675
= 2550 677
imp 2551 83
all 2552
imp 2553 83
imp 2554 83
all 2555
imp 2556 83
spec 673 0 846
spec 2557 5 2558
subst 2549 5 1 846 2559
intro 2560
mp 686 2541 2561
intro 2562
gen 2563
gen 2564
mp 691 2501 2565
intro 2566
+ 5 1778
+ 5 70
= 2568 2569
imp 2570 83
all 2571
imp 2572 83
spec 670 0 846
+ 1 1774
= 2575 2575
spec 2571 0 846
refl 2575
law 2578
mp 2576 2577 2579
intro 2580
mp 2573 2574 2581
intro 2582
gen 2583
gen 2584
mp 674 2567 2585
intro 2586
= 2239 1593
imp 2588 83
all 2589
imp 2590 83
imp 2591 83
all 2592
+ 433 1651
= 2249 2594
imp 2595 83
all 2596
imp 2597 83
imp 2598 83
all 2599
imp 2600 83
+ 1589 2171
+ 728 2173
= 2602 2603
imp 2604 83
all 2605
imp 2606 83
imp 2607 83
all 2608
imp 2609 83
* 1589 132
+ 1268 2611
= 2612 2594
imp 2613 83
all 2614
imp 2615 83
spec 2608 134 846
* 1268 134
+ 728 2618
* 1268 25
+ 126 2620
= 2619 2621
spec 2614 25 846
= 2612 1
* 1268 111
+ 728 2625
+ 2626 1590
* 1589 126
+ 1268 2628
* 1589 17
+ 2629 2630
= 2631 1
* 1268 17
+ 433 2633
+ 2634 1590
+ 728 1906
+ 2636 2630
= 2637 1
+ 2239 2633
+ 728 2630
+ 2640 1906
= 2641 1
+ 1593 2633
+ 1650 1906
= 2644 1
* 1 1268
* 17 1268
+ 2647 126
+ 2646 2648
* 1589 134
+ 433 2650
= 1 2651
= 2651 1
+ 2646 2647
+ 126 2654
* 5 1589
* 111 1589
+ 2656 2657
+ 433 2658
= 2659 1
+ 126 2647
+ 2646 2661
+ 433 2657
+ 2656 2663
+ 2656 1
= 2664 2665
+ 433 1
+ 1 433
= 2667 2668
spec 15 126 846
spec 2669 2647 2670
refl 2662
law 2672
subst 2666 2661 2648 2671 2673
+ 433 2665
+ 2656 2667
= 2675 2676
+ 728 8
+ 728 1
+ 5 2679
= 2678 2680
all 2681
spec 34 126 846
spec 2682 2646 2683
spec 2677 2647 2684
subst 2660 2662 2649 2674 2685
= 2651 2667
= 2650 1
* 1268 42
* 1589 623
= 2690 1
+ 1592 2633
+ 1649 1906
= 2693 1
+ 2646 2633
+ 2656 1906
= 2696 2665
* 1 1589
= 1651 2698
spec 66 1268 846
spec 2699 17 2700
refl 2695
law 2702
subst 2697 2633 2647 2701 2703
+ 1 1906
= 2693 2705
spec 2699 1 2700
refl 2692
law 2708
subst 2706 1592 2646 2707 2709
subst 2694 2695 2654 2704 2710
* 1589 8
+ 1649 1651
= 2712 2713
* 1901 8
+ 2171 2173
= 2715 2716
all 2717
spec 74 1268 846
spec 2718 1 2719
spec 2714 17 2720
subst 2691 2692 2654 2711 2721
= 2650 1651
+ 1 111
= 112 2724
spec 15 17 846
spec 2725 1 2726
refl 2620
law 2728
subst 2723 25 42 2727 2729
subst 2688 2689 2654 2722 2730
refl 2621
law 2732
subst 2687 2620 2654 2731 2733
subst 2653 2655 2649 2686 2734
subst 2652 2621 2649 2735 2733
+ 2646 126
+ 2737 2647
+ 2656 433
+ 2739 2657
= 2740 1
+ 2739 1
= 2742 2676
* 17 1901
+ 2744 5
+ 2745 1
+ 2744 8
= 2746 2747
all 2748
spec 23 2646 846
spec 2749 126 2750
spec 2743 2647 2751
subst 2741 2662 2649 2674 2752
+ 2737 2633
+ 2739 1906
= 2755 2742
refl 2754
law 2757
subst 2756 2633 2647 2701 2758
= 2644 2705
= 1650 1
+ 126 2646
spec 2669 2646 2670
= 1650 2667
refl 1593
law 2765
subst 2764 1592 2646 2707 2766
subst 2761 2762 2737 2763 2767
refl 2643
law 2769
subst 2760 1593 2737 2768 2770
subst 2645 2754 2738 2759 2771
subst 2645 2738 2649 2753 2772
subst 2645 2649 2621 2736 2773
= 2641 2705
refl 2639
law 2776
subst 2775 2239 1593 846 2777
subst 2642 2643 2621 2774 2778
* 5 1268
+ 2647 433
+ 2780 2781
= 1 2641
+ 2780 433
+ 2784 2647
* 17 1589
+ 2786 728
+ 2787 2657
= 2788 1
+ 433 2647
+ 2780 2790
+ 728 2657
+ 2786 2792
+ 2786 1
= 2793 2794
+ 1 728
= 2679 2796
spec 15 433 846
spec 2797 2647 2798
refl 2791
law 2800
subst 2795 2790 2781 2799 2801
+ 2787 1
+ 2786 2679
= 2803 2804
* 111 1901
+ 2806 5
+ 2807 1
+ 2806 8
= 2808 2809
all 2810
spec 23 2780 846
spec 2811 433 2812
spec 2805 2647 2813
subst 2789 2791 2782 2802 2814
+ 2784 2633
+ 2787 1906
= 2817 2803
refl 2816
law 2819
subst 2818 2633 2647 2701 2820
= 2640 1
+ 433 2780
spec 2797 2780 2798
= 2640 2679
spec 2699 5 2700
refl 2239
law 2827
subst 2825 1590 2780 2826 2828
subst 2822 2823 2784 2824 2829
subst 2775 2239 2784 2830 2777
subst 2642 2816 2785 2821 2831
subst 2642 2785 2782 2815 2832
subst 2783 2639 2782 2833 2777
+ 2781 2780
+ 2657 728
+ 2836 2786
= 2837 1
+ 2647 2784
+ 2657 2794
+ 2657 1
+ 2786 2841
= 2840 2842
* 126 1901
+ 2844 8
+ 2844 1
+ 5 2846
= 2845 2847
all 2848
spec 34 2647 846
spec 2849 2780 2850
spec 2843 433 2851
+ 2647 2823
+ 728 2786
+ 2657 2854
= 2855 2841
refl 2853
law 2857
subst 2856 2823 2784 2824 2858
+ 2836 1
+ 2657 2679
= 2860 2861
+ 2844 5
+ 2863 1
= 2864 2845
all 2865
spec 23 2647 846
spec 2866 433 2867
spec 2862 2780 2868
subst 2838 2853 2839 2859 2869
subst 2838 2839 2782 2852 2870
+ 2781 1590
+ 2836 2630
= 2873 2860
refl 2872
law 2875
subst 2874 1590 2780 2826 2876
+ 1 2630
= 2637 2878
= 2636 1
= 2636 2679
refl 2634
law 2882
subst 2881 2633 2647 2701 2883
subst 2880 2790 2781 2799 2884
refl 2635
law 2886
subst 2879 2634 2781 2885 2887
subst 2638 2872 2835 2877 2888
subst 2638 2835 2782 2871 2889
subst 2638 2782 2639 2834 2890
subst 2638 2639 2621 2779 2891
= 2631 2878
refl 2627
law 2894
subst 2893 2626 2634 846 2895
subst 2632 2635 2621 2892 2896
* 111 1268
+ 2898 728
+ 2780 2899
= 1 2631
+ 2899 2780
* 126 1589
+ 2903 1268
+ 2904 2786
= 2905 1
+ 2780 728
+ 2898 2907
+ 2903 2794
+ 2903 1
+ 2786 2910
= 2909 2911
* 433 1901
+ 2913 8
+ 2913 1
+ 5 2915
= 2914 2916
all 2917
spec 34 2898 846
spec 2918 2780 2919
spec 2912 728 2920
+ 728 2780
+ 2898 2922
+ 1268 2786
+ 2903 2924
= 2925 2910
+ 1268 1
+ 1 1268
= 2927 2928
spec 15 728 846
spec 2929 2780 2930
refl 2923
law 2932
subst 2926 2922 2907 2931 2933
+ 2904 1
+ 2903 2927
= 2935 2936
+ 2913 5
+ 2938 1
= 2939 2914
all 2940
spec 23 2898 846
spec 2941 728 2942
spec 2937 2780 2943
subst 2906 2923 2908 2934 2944
subst 2906 2908 2900 2921 2945
+ 2899 1590
+ 2904 2630
= 2948 2935
refl 2947
law 2950
subst 2949 1590 2780 2826 2951
= 2629 1
+ 728 2898
spec 2929 2898 2930
= 2629 2927
spec 2699 111 2700
refl 2626
law 2958
subst 2956 2625 2898 2957 2959
subst 2953 2954 2899 2955 2960
subst 2893 2626 2899 2961 2895
subst 2632 2947 2902 2952 2962
subst 2632 2902 2900 2946 2963
subst 2901 2627 2900 2964 2895
+ 2780 2898
+ 728 2966
+ 2786 2903
+ 1268 2968
= 2969 1
+ 2780 2954
+ 1268 2903
+ 2786 2972
= 2973 2794
refl 2971
law 2975
subst 2974 2954 2899 2955 2976
+ 1268 2794
+ 2786 2927
= 2978 2979
+ 1589 8
+ 1589 1
+ 5 2982
= 2981 2983
all 2984
spec 34 728 846
spec 2985 2780 2986
spec 2980 2898 2987
subst 2970 2971 2900 2977 2988
= 2612 2927
= 2611 1
* 1268 623
* 1589 561
= 2993 1
+ 1590 2625
+ 2630 2628
= 2996 1
+ 2780 2625
+ 2786 2628
= 2999 2794
refl 2998
law 3001
subst 3000 2625 2898 2957 3002
+ 1 2628
= 2996 3004
refl 2995
law 3006
subst 3005 1590 2780 2826 3007
subst 2997 2998 2966 3003 3008
* 1589 25
+ 2630 1651
= 3010 3011
spec 2718 5 2719
spec 3012 111 3013
subst 2994 2995 2966 3009 3014
= 2611 1651
+ 1 126
= 127 3017
spec 15 111 846
spec 3018 5 3019
refl 2618
law 3021
subst 3016 134 623 3020 3022
subst 2991 2992 2966 3015 3023
refl 2619
law 3025
subst 2990 2618 2966 3024 3026
subst 2624 2967 2900 2989 3027
subst 2624 2900 2627 2965 3028
subst 2624 2627 2621 2897 3029
mp 2622 2623 3030
intro 3031
mp 2616 2617 3032
intro 3033
mp 2610 846 3034
intro 3035
gen 3036
mp 2590 846 3037
intro 3038
dne 3039
mp 2601 846 3040
intro 3041
gen 3042
mp 2593 846 3043
intro 3044
dne 3045
mp 2468 846 3046
intro 3047
gen 3048
mp 578 846 3049
intro 3050
dne 3051
mp 2461 846 3052
intro 3053
gen 3054
mp 581 846 3055
intro 3056
dne 3057
intro 3058
intro 3059
gen 3060
gen 3061
gen 3062
gen 3063
mp 664 2587 3064
intro 3065
= 8 111
imp 3067 83
all 3068
imp 3069 83
imp 3070 475
imp 120 3071
spec 213 5 846
spec 3072 1 3073
+ 5 126
= 454 3075
imp 3076 83
all 3077
imp 3078 83
imp 3079 120
imp 658 3080
+ 5 433
= 168 3082
imp 3083 83
all 3084
imp 3085 83
imp 3086 107
imp 1218 3087
all 3088
spec 631 17 846
spec 3089 5 3090
spec 3081 1 3091
mp 324 3092 846
= 112 623
imp 3094 83
all 3095
imp 3096 83
= 127 5
imp 3098 83
all 3099
imp 3100 83
= 454 5
imp 3102 83
all 3103
imp 3104 83
imp 3101 3105
imp 1478 3106
= 432 17
imp 3108 83
all 3109
imp 3110 83
imp 107 1303
imp 3111 3112
all 3113
spec 124 6 846
spec 3114 17 3115
spec 3107 42 3116
mp 636 3117 846
= 25 42
spec 3095 1 846
mp 3119 3120 2727
intro 3121
mp 3097 3118 3122
mp 627 3093 3123
mp 107 3074 3124
= 7 564
imp 3126 83
all 3127
imp 3128 83
= 168 3075
imp 3130 83
all 3131
imp 3132 83
imp 3133 107
imp 651 3134
spec 3089 1 3090
spec 3135 5 3136
+ 126 565
= 1368 3138
imp 3139 83
all 3140
imp 3141 83
imp 3142 83
all 3143
imp 3144 83
imp 658 3145
= 2271 1202
imp 3147 83
all 3148
imp 3149 83
imp 3150 83
all 3151
imp 3152 83
imp 1218 3153
all 3154
spec 336 17 846
spec 3155 5 3156
spec 3146 1 3157
mp 324 3158 846
mp 333 3137 3159
= 112 564
imp 3161 83
all 3162
imp 3163 83
imp 3101 185
imp 1167 3165
+ 5 17
imp 107 3105
imp 1163 3168
all 3169
spec 124 192 846
spec 3170 17 3171
spec 3166 3167 3172
mp 366 3173 846
= 18 3167
spec 3162 5 846
spec 2725 5 2726
mp 3175 3176 3177
intro 3178
mp 3164 3174 3179
mp 3129 3160 3180
mp 203 3125 3181
intro 3182
intro 3183
intro 3184
gen 3185
gen 3186
gen 3187
mp 642 3066 3188
intro 3189
= 168 17
imp 3191 83
all 3192
imp 3193 83
spec 180 5 846
+ 623 1
= 3196 17
imp 3197 83
all 3198
imp 3199 83
= 454 561
imp 3201 83
all 3202
imp 3203 83
+ 561 1
= 3205 5
imp 3206 83
all 3207
imp 3208 83
imp 3209 3105
imp 3204 3210
spec 3114 42 3115
spec 3211 5 3212
mp 627 3213 846
imp 185 3209
imp 651 3215
+ 17 433
+ 3217 1
= 3218 5
imp 3219 83
all 3220
imp 3221 83
imp 185 3222
imp 1218 3223
all 3224
spec 621 17 846
spec 3225 1 3226
spec 3216 5 3227
mp 333 3228 3159
imp 120 83
imp 3230 366
spec 429 5 846
spec 3231 1 3232
mp 199 3233 846
mp 427 3229 3234
mp 3200 3214 3235
mp 3194 3195 3236
intro 3237
dne 3238
intro 3239
intro 3240
gen 3241
gen 3242
gen 3243
mp 632 3190 3244
intro 3245
= 25 167
imp 3247 83
all 3248
imp 3249 83
= 112 344
imp 3251 83
all 3252
imp 3253 83
imp 3105 120
imp 3254 3255
= 127 17
imp 3257 83
all 3258
imp 3259 83
imp 107 3101
imp 3260 3261
all 3262
spec 124 5 846
spec 3263 6 3264
spec 3256 1 3265
spec 101 5 846
mp 3250 3266 3267
mp 185 3268 846
+ 111 126
+ 3270 1
= 3271 17
imp 3272 83
all 3273
imp 3274 83
= 158 17
imp 3276 83
all 3277
imp 3278 83
= 3271 134
imp 3280 83
all 3281
imp 3282 83
+ 126 433
+ 3284 1
= 3285 132
imp 3286 83
all 3287
imp 3288 83
= 133 5
imp 3290 83
all 3291
imp 3292 83
= 3285 5
imp 3294 83
all 3295
imp 3296 83
imp 3293 3297
imp 3289 3298
+ 433 728
+ 3300 1
= 3301 17
imp 3302 83
all 3303
imp 3304 83
= 3301 5
imp 3306 83
all 3307
imp 3308 83
imp 107 3309
imp 3305 3310
all 3311
spec 124 564 846
spec 3312 25 3313
spec 3299 5 3314
= 112 111
imp 3316 83
all 3317
imp 3318 83
= 127 126
imp 3320 83
all 3321
imp 3322 83
= 2667 5
imp 3324 83
all 3325
imp 3326 83
+ 126 5
= 3285 3328
imp 3329 83
all 3330
imp 3331 83
imp 3327 3332
imp 3323 3333
= 2667 433
imp 3335 83
all 3336
imp 3337 83
+ 433 17
+ 3339 1
+ 433 5
= 3340 3341
imp 3342 83
all 3343
imp 3344 83
imp 107 3345
imp 3338 3346
all 3347
= 2679 111
imp 3349 83
all 3350
imp 3351 83
+ 728 17
+ 3353 1
= 3354 134
imp 3355 83
all 3356
imp 3357 83
imp 107 3358
imp 3352 3359
all 3360
all 3361
spec 143 17 846
spec 3362 17 3363
spec 3348 111 3364
spec 3334 1 3365
spec 91 17 846
mp 3319 3366 3367
= 565 5
imp 3369 83
all 3370
imp 3371 83
imp 191 3327
imp 3372 3373
spec 559 111 846
spec 3374 1 3375
+ 132 565
= 574 3377
imp 3378 83
all 3379
imp 3380 83
imp 3381 83
all 3382
imp 3383 83
imp 3384 1690
imp 1690 3384
imp 3386 83
imp 3385 3387
+ 3339 731
= 730 3389
imp 3390 83
all 3391
imp 3392 83
imp 3393 83
all 3394
imp 3395 83
imp 3396 3372
imp 3372 3396
imp 3398 83
imp 3397 3399
imp 3400 83
+ 596 1592
= 2279 3402
imp 3403 83
all 3404
imp 3405 83
imp 3406 83
all 3407
imp 3408 83
= 731 5
imp 3410 83
all 3411
imp 3412 83
imp 3409 3413
imp 3413 3409
imp 3415 83
imp 3414 3416
imp 3417 83
all 3418
spec 611 111 846
spec 3419 17 3420
spec 3401 1 3421
mp 3385 846 846
intro 3423
intro 3424
mp 3388 3422 3425
intro 3426
dne 3427
= 1 134
refl 25
law 3430
subst 3429 25 5 846 3431
subst 2126 5 25 3432 846
mp 3384 3428 3433
mp 1690 3376 3434
mp 191 3435 846
mp 3101 3368 3436
mp 3283 3315 3437
= 134 1
imp 3439 3293
spec 109 25 846
spec 3440 5 3441
mp 104 3442 846
mp 3279 3438 3443
intro 3444
= 111 1
imp 3446 83
imp 1303 3447
spec 188 17 846
spec 3448 5 3449
mp 1163 3450 846
= 2517 1
= 2517 112
subst 226 1 0 846 1003
refl 2506
law 3455
subst 3453 0 1 3454 3456
subst 3452 25 5 846 3457
= 1 2517
subst 3459 2506 17 2508 3456
subst 3446 2506 5 3458 3460
mp 37 3451 3461
intro 3462
mp 191 3445 3463
mp 3275 846 3464
intro 3465
gen 3466
mp 106 3269 3467
intro 3468
dne 3469
intro 3470
intro 3471
gen 3472
gen 3473
gen 3474
mp 622 3246 3475
intro 3476
imp 1697 1690
spec 312 17 846
spec 3478 1 3479
+ 596 314
+ 2517 316
= 3481 3482
imp 3483 83
all 3484
imp 3485 83
imp 3486 83
all 3487
imp 3488 83
+ 564 562
+ 2506 565
= 3490 3491
imp 3492 83
all 3493
imp 3494 83
imp 3495 83
all 3496
imp 3497 83
= 643 1492
imp 3499 83
all 3500
imp 3501 83
imp 3502 83
all 3503
imp 3504 83
imp 3498 3505
+ 561 729
+ 564 731
= 3507 3508
imp 3509 83
all 3510
imp 3511 83
imp 3512 83
all 3513
imp 3514 83
imp 3515 1209
all 3516
+ 561 1590
+ 564 1592
= 3518 3519
imp 3520 83
all 3521
imp 3522 83
imp 3523 83
all 3524
imp 3525 83
= 2088 2287
imp 3527 83
all 3528
imp 3529 83
imp 3530 83
all 3531
imp 3532 83
imp 3526 3533
all 3534
all 3535
spec 586 17 846
spec 3536 1 3537
spec 3517 0 3538
spec 3506 5 3539
+ 126 111
+ 3541 562
= 3542 644
imp 3543 83
all 3544
imp 3545 83
imp 3546 83
all 3547
imp 3548 83
+ 5 0
= 1 2506
add0 5
law 3552
refl 3550
law 3554
subst 3551 3550 5 3553 3555
refl 8
law 3557
spec 3146 8 3157
mp 604 3559 846
subst 3145 8 8 3558 3560
subst 3549 5 3550 3556 3561
mp 3489 3540 3562
mp 1356 3480 3563
intro 3564
mp 605 846 3565
= 3481 326
imp 3567 83
all 3568
imp 3569 83
imp 3570 83
all 3571
imp 3572 83
+ 3541 565
= 1368 3574
imp 3575 83
all 3576
imp 3577 83
imp 3578 83
all 3579
imp 3580 83
imp 3549 3581
spec 3155 8 3156
spec 3582 5 3583
+ 126 0
+ 3585 565
= 1368 3586
imp 3587 83
all 3588
imp 3589 83
imp 3590 83
all 3591
imp 3592 83
imp 3505 3498
imp 1209 3515
all 3595
imp 3533 3526
all 3597
all 3598
spec 591 17 846
spec 3599 1 3600
spec 3596 0 3601
spec 3594 5 3602
spec 1698 1 1699
mp 287 3604 846
mp 1356 3603 3605
subst 3593 8 8 3558 3606
subst 3549 3550 5 3553 3607
mp 3573 3584 3608
intro 3609
mp 606 3566 3610
intro 3611
gen 3612
gen 3613
gen 3614
mp 612 3477 3615
intro 3616
= 315 1349
imp 3618 83
all 3619
imp 3620 83
imp 3621 83
all 3622
imp 3623 83
* 111 0
+ 17 3625
= 3626 299
imp 3627 83
all 3628
imp 3629 83
spec 3622 0 846
= 2568 1031
spec 3628 1 846
= 3626 1
= 147 1
* 1 17
+ 0 147
= 1 3637
= 3637 1
+ 0 3636
spec 3 3636 846
= 3637 2
* 1 111
= 275 3643
spec 66 17 846
spec 3644 1 3645
refl 1031
law 3647
subst 3642 70 3636 3646 3648
subst 3639 3640 3636 3641 3649
subst 3638 1031 3636 3650 3648
subst 3635 3636 1031 3651 3646
= 1 147
refl 70
law 3654
subst 3653 70 5 846 3655
subst 475 70 1031 3652 3656
= 3626 25
mul0 17
law 3659
refl 2568
law 3661
subst 3658 1778 0 3660 3662
subst 3634 3550 5 3553 3663
subst 3634 5 1031 3657 3664
mp 3632 3633 3665
intro 3666
mp 3630 3631 3667
intro 3668
mp 3624 846 3669
intro 3670
gen 3671
mp 309 846 3672
intro 3673
dne 3674
intro 3675
gen 3676
gen 3677
mp 595 3617 3678
intro 3679
+ 111 433
+ 3681 729
+ 3270 731
= 3682 3683
imp 3684 83
all 3685
imp 3686 83
imp 3687 83
all 3688
imp 3689 83
+ 126 728
+ 3691 1590
+ 3284 1592
= 3692 3693
imp 3694 83
all 3695
imp 3696 83
imp 3697 83
all 3698
imp 3699 83
* 728 17
+ 3681 3701
= 3702 3683
imp 3703 83
all 3704
imp 3705 83
spec 3698 5 846
spec 3704 1 846
= 3702 1
+ 17 574
+ 433 3701
+ 111 3711
= 3712 1
+ 17 575
+ 111 1201
= 3715 1
* 1 433
+ 3717 564
+ 3270 729
= 1 3719
= 3719 1
+ 564 3717
* 5 728
+ 3270 3723
= 3724 1
+ 3717 111
+ 17 3726
+ 3723 1
+ 111 3728
+ 3723 112
= 3729 3730
+ 126 8
+ 5 127
= 3732 3733
all 3734
spec 34 17 846
spec 3735 3717 3736
spec 3731 111 3737
+ 111 3717
+ 17 3739
+ 126 3723
+ 111 3741
= 3742 112
spec 3018 3717 3019
refl 3740
law 3745
subst 3743 3739 3726 3744 3746
+ 111 127
= 3271 3748
+ 3328 1
= 3750 3732
all 3751
spec 23 17 846
spec 3752 111 3753
spec 3749 3717 3754
subst 3725 3740 3727 3747 3755
subst 3725 3727 3718 3738 3756
= 3719 3271
* 1 728
= 731 3759
spec 66 433 846
spec 3760 1 3761
refl 566
law 3763
subst 3758 565 3717 3762 3764
subst 3721 3722 3718 3757 3765
subst 3720 566 3718 3766 3764
= 3715 112
= 1201 1
= 1201 127
refl 575
law 3771
subst 3770 565 3717 3762 3772
subst 3769 3739 3726 3744 3773
refl 3714
law 3775
subst 3768 575 3726 3774 3776
subst 3716 3727 3718 3738 3777
subst 3716 3718 566 3767 3778
= 3712 112
refl 3710
law 3781
subst 3780 574 575 846 3782
subst 3713 3714 566 3779 3783
* 5 433
+ 3785 561
= 1 3712
+ 3785 126
+ 17 3788
* 17 728
+ 3790 1
+ 111 3791
+ 3790 112
= 3792 3793
spec 3735 3785 3736
spec 3794 126 3795
= 3711 1
+ 126 3785
spec 2669 3785 2670
= 3711 2667
spec 3760 5 3761
refl 574
law 3802
subst 3800 562 3785 3801 3803
subst 3797 3798 3788 3799 3804
subst 3780 574 3788 3805 3782
subst 3713 3789 3786 3796 3806
subst 3787 3710 3786 3807 3782
+ 561 3785
+ 3681 3790
= 3810 1
+ 17 3798
+ 433 3790
+ 111 3813
= 3814 112
refl 3812
law 3816
subst 3815 3798 3788 3799 3817
+ 3681 1
+ 111 2667
= 3819 3820
spec 3752 126 3753
spec 3821 3785 3822
subst 3811 3812 3789 3818 3823
subst 3811 3789 3786 3796 3824
= 3702 3819
refl 563
law 3827
subst 3826 562 3785 3801 3828
subst 3709 3809 3786 3825 3829
subst 3709 3786 3710 3808 3830
subst 3709 3710 566 3784 3831
mp 567 3708 3832
intro 3833
mp 3706 3707 3834
intro 3835
mp 3700 846 3836
intro 3837
gen 3838
mp 578 846 3839
intro 3840
dne 3841
mp 3690 846 3842
intro 3843
gen 3844
mp 581 846 3845
intro 3846
dne 3847
intro 3848
gen 3849
gen 3850
gen 3851
gen 3852
mp 592 3680 3853
intro 3854
= 3711 732
imp 3856 83
all 3857
imp 3858 83
spec 2236 5 846
spec 3857 1 846
= 3710 3714
+ 1 3711
+ 1 1201
= 3863 3864
= 3711 1201
imp 3865 3866
+ 1 2626
= 3868 13
= 2626 5
imp 3869 3870
all 3871
spec 46 574 846
spec 3872 575 3873
spec 3867 17 3874
= 1 3715
subst 3876 3714 3718 3778 3776
subst 3721 3718 3714 3877 3766
subst 3709 566 3714 3878 846
= 1 3702
subst 3880 563 3786 3830 3828
subst 3713 3786 563 3881 3807
subst 3713 563 3714 3879 3882
mp 3862 3875 3883
mp 576 3861 3884
intro 3885
mp 3859 3860 3886
intro 3887
mp 2238 846 3888
intro 3889
gen 3890
mp 569 846 3891
intro 3892
dne 3893
mp 739 846 3894
intro 3895
gen 3896
mp 572 846 3897
intro 3898
dne 3899
intro 3900
gen 3901
gen 3902
gen 3903
gen 3904
mp 587 3855 3905
intro 3906
+ 147 1
= 3908 17
imp 3909 83
all 3910
imp 3911 83
= 112 147
imp 3913 83
all 3914
imp 3915 83
= 127 145
imp 3917 83
all 3918
imp 3919 83
= 146 5
imp 3921 83
all 3922
imp 3923 83
imp 3924 3101
imp 3920 3925
= 2667 17
imp 3927 83
all 3928
imp 3929 83
imp 107 3327
imp 3930 3931
all 3932
spec 124 17 846
spec 3933 70 3934
spec 3926 5 3935
= 127 314
imp 3937 83
all 3938
imp 3939 83
imp 341 3940
spec 555 17 846
spec 3941 1 3942
spec 2001 1 2002
spec 96 1 846
mp 96 3944 3945
subst 190 0 1 846 1770
mp 190 846 3947
intro 3948
mp 977 3946 3949
mp 341 3943 3950
mp 3916 3936 3951
imp 3635 3924
spec 109 70 846
spec 3953 5 3954
mp 307 3955 846
mp 3912 3952 3956
intro 3957
= 147 275
subst 3959 1 0 846 3655
subst 3635 1778 0 3660 3960
subst 475 70 0 3961 3656
mp 382 846 3962
intro 3963
mp 191 3958 3964
mp 116 846 3965
intro 3966
gen 3967
mp 309 846 3968
intro 3969
dne 3970
intro 3971
intro 3972
gen 3973
gen 3974
mp 560 3907 3975
intro 3976
* 17 51
+ 3978 1
= 3979 69
imp 3980 83
all 3981
imp 3982 83
= 25 3978
imp 3984 83
all 3985
imp 3986 83
* 111 51
= 112 3988
imp 3989 83
all 3990
imp 3991 83
+ 3988 1
= 3993 5
imp 3994 83
all 3995
imp 3996 83
imp 3997 120
imp 3992 3998
* 5 51
spec 3263 4000 3264
spec 3999 59 4001
= 5 4000
imp 475 120
spec 109 5 846
spec 4004 4000 4005
= 1 3978
spec 53 5 846
refl 4000
law 4009
subst 4007 4000 5 4008 4010
mp 4003 4006 4011
mp 3987 4002 4012
= 25 17
imp 4014 83
all 4015
imp 4016 83
= 3993 147
imp 4018 83
all 4019
imp 4020 83
imp 341 4021
imp 3319 4022
= 146 314
imp 4024 83
all 4025
imp 4026 83
imp 107 4027
imp 3323 4028
all 4029
= 2667 111
imp 4031 83
all 4032
imp 4033 83
+ 1834 1
= 4035 147
imp 4036 83
all 4037
imp 4038 83
imp 107 4039
imp 4034 4040
all 4041
all 4042
spec 156 5 846
spec 4043 5 4044
spec 4030 51 4045
spec 4023 1 4046
spec 91 5 846
mp 4017 4047 4048
mp 341 4049 846
mp 3983 4013 4050
intro 4051
gen 4052
gen 4053
mp 556 3977 4054
intro 4055
= 367 126
imp 4057 83
imp 366 4058
imp 4059 83
imp 4060 83
all 4061
imp 4062 83
imp 4063 83
all 4064
imp 4065 83
imp 341 4066
spec 379 5 846
spec 4067 1 4068
mp 341 4069 3950
imp 500 83
all 4071
imp 4072 83
imp 1440 1234
= 1446 433
imp 4075 83
all 4076
imp 4077 83
imp 4078 83
imp 391 4079
imp 4080 83
imp 1445 4081
imp 4082 83
imp 4074 4083
imp 4084 83
imp 4085 83
all 4086
imp 4087 83
spec 4086 1 846
imp 397 4085
imp 692 1255
= 716 728
imp 4092 83
all 4093
imp 4094 83
imp 4095 83
imp 468 4096
imp 4097 83
imp 698 4098
imp 4099 83
imp 4091 4100
imp 4101 83
imp 473 4102
all 4103
= 367 728
imp 4105 83
imp 366 4106
imp 4107 83
= 1 728
imp 381 4109
= 489 1268
imp 4111 83
all 4112
imp 4113 83
imp 4114 83
imp 366 4115
imp 4116 83
imp 387 4117
imp 4118 83
imp 4110 4119
imp 4120 83
imp 4108 4121
all 4122
all 4123
spec 543 111 846
spec 4124 17 4125
spec 4104 5 4126
spec 4090 1 4127
mp 371 4128 846
mp 500 4089 4129
intro 4130
mp 4088 846 4131
intro 4132
gen 4133
mp 373 846 4134
intro 4135
dne 4136
mp 4073 846 4137
intro 4138
gen 4139
mp 376 4070 4140
intro 4141
dne 4142
mp 547 846 4143
intro 4144
= 5 5
imp 190 4146
+ 59 17
= 4148 17
imp 4149 83
all 4150
imp 4151 83
imp 4152 83
imp 185 4153
imp 4154 83
imp 341 4155
imp 4156 83
imp 4147 4157
imp 4158 83
spec 545 5 846
intro 2486
mp 4147 846 4161
spec 978 1 979
mp 341 4163 846
mp 976 4164 3454
intro 4165
dne 4166
intro 4167
mp 4156 4162 4168
intro 4169
mp 4159 4160 4170
intro 4171
mp 547 846 4172
intro 4173
mp 191 4145 4174
intro 4175
dne 4176
gen 4177
gen 4178
mp 549 4056 4179
intro 4180
spec 978 17 979
= 218 167
imp 4183 83
all 4184
imp 4185 83
imp 185 341
imp 4186 4187
spec 1308 192 1309
spec 4188 17 4189
spec 1316 1 1317
mp 96 4191 3945
mp 222 4190 4192
mp 366 846 846
intro 4194
intro 4195
mp 370 846 4196
intro 4197
dne 4198
mp 366 4193 4199
mp 387 4182 4200
refl 17
law 4202
subst 487 17 0 846 4203
mp 2046 4201 4204
intro 4205
dne 4206
intro 4207
mp 488 846 4208
mp 366 846 4199
spec 491 5 846
mp 368 846 846
intro 4212
intro 4213
mp 370 846 4214
intro 4215
dne 4216
mp 368 4211 4217
intro 4218
mp 493 4210 4219
intro 4220
intro 4221
mp 497 4209 4222
intro 4223
intro 4224
gen 4225
gen 4226
gen 4227
gen 4228
mp 544 4181 4229
intro 4230
= 3908 126
imp 4232 83
imp 391 4233
imp 4234 83
imp 4235 83
all 4236
imp 4237 83
imp 387 4238
imp 4239 83
imp 1421 4240
imp 4241 83
imp 4242 83
all 4243
= 367 433
imp 4245 83
imp 366 4246
imp 4247 83
imp 4248 83
all 4249
imp 4250 83
imp 414 4251
imp 4252 83
imp 410 4253
imp 4254 83
imp 4255 83
all 4256
imp 4257 83
spec 422 17 846
spec 4258 5 4259
= 315 1381
imp 4261 83
all 4262
imp 4263 83
imp 4264 83
all 4265
imp 4266 83
spec 4265 1 846
+ 111 1778
= 2569 4269
spec 530 0 846
= 298 1
+ 147 17
= 4273 1
+ 126 3625
= 1 4275
= 4275 1
= 4275 127
refl 4269
law 4279
subst 4278 1778 0 3660 4280
subst 4277 2517 111 2519 4281
subst 4276 4269 111 4282 4280
= 146 433
imp 4284 83
imp 468 4285
imp 4286 83
imp 4287 83
all 4288
imp 4289 83
imp 1445 4290
imp 4291 83
imp 1746 4292
imp 4293 83
imp 4085 4232
imp 4294 4295
imp 692 382
= 4035 728
imp 4298 83
imp 1576 4299
imp 4300 83
imp 4301 83
all 4302
imp 4303 83
imp 698 4304
imp 4305 83
imp 4297 4306
imp 4307 83
imp 4102 470
imp 4308 4309
all 4310
= 393 1268
imp 4312 83
imp 391 4313
imp 4314 83
imp 4315 83
all 4316
imp 4317 83
imp 387 4318
imp 4319 83
imp 383 4320
imp 4321 83
imp 4121 4105
imp 4322 4323
all 4324
all 4325
spec 512 111 846
spec 4326 17 4327
spec 4311 1 4328
spec 4296 5 4329
mp 4242 4330 846
mp 764 4331 846
subst 4274 111 4269 4283 4332
+ 3636 5
= 1 4273
= 4273 42
refl 516
law 4337
subst 4336 70 3636 3646 4338
subst 4335 516 4334 4339 4338
+ 5 3636
spec 15 5 846
spec 3119 3636 4342
= 298 25
refl 2569
law 4345
subst 4344 70 3636 3646 4346
subst 4272 4341 4334 4343 4347
subst 4272 4334 516 4340 4348
subst 4272 516 4269 4333 4349
mp 4270 4271 4350
intro 4351
mp 532 4268 4352
intro 4353
mp 4267 846 4354
intro 4355
gen 4356
mp 4244 4260 4357
intro 4358
dne 4359
intro 4360
gen 4361
gen 4362
gen 4363
mp 539 4231 4364
intro 4365
imp 1440 381
+ 459 1
= 4368 433
imp 4369 83
imp 468 4370
imp 4371 83
imp 4372 83
all 4373
imp 4374 83
imp 1445 4375
imp 4376 83
imp 4367 4377
imp 4378 83
imp 4085 397
imp 4379 4380
imp 1445 4381
imp 4102 473
imp 4308 4383
imp 698 4384
all 4385
imp 4121 4108
imp 4322 4387
imp 387 4388
all 4389
all 4390
spec 506 111 846
spec 4391 17 4392
spec 4386 5 4393
spec 4382 1 4394
mp 387 4395 2053
mp 404 4396 846
mp 500 4397 846
mp 370 4398 4214
intro 4399
dne 4400
mp 368 846 4401
intro 4402
+ 392 5
= 4404 1
spec 3 1 846
= 4404 13
= 392 1
= 392 3636
refl 69
law 4410
subst 4409 17 0 846 4411
subst 4408 675 0 2521 4412
refl 367
law 4414
subst 4407 69 0 4413 4415
subst 4405 2 1 4406 4416
subst 4405 1 111 2064 4417
mp 368 846 4418
intro 4419
mp 1805 4403 4420
intro 4421
dne 4422
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
gen 4428
mp 513 4366 4429
intro 4430
mp 401 846 846
intro 4432
intro 4433
mp 403 846 4434
intro 4435
dne 4436
mp 387 4437 846
= 4404 126
imp 4439 83
imp 1167 4440
imp 4441 83
* 433 126
+ 4443 1
= 4444 728
imp 4445 83
imp 1576 4446
imp 4447 83
= 5 17
imp 4449 83
imp 3446 4450
+ 459 5
= 4452 433
imp 4453 83
imp 702 4454
imp 4455 83
+ 4443 17
= 4457 728
imp 4458 83
imp 2100 4459
imp 4460 83
imp 1844 1896
imp 4461 4462
= 432 1268
imp 4464 83
all 4465
imp 4466 83
* 728 433
+ 4468 111
= 4469 1268
imp 4470 83
imp 4467 4471
imp 4472 83
= 433 5
imp 4474 3447
imp 4475 83
imp 1867 4476
imp 4473 4477
all 4478
* 1268 728
+ 4480 17
= 4481 1589
imp 4482 83
imp 1878 4483
imp 4484 83
= 728 5
imp 4486 476
imp 4487 83
imp 1893 4488
imp 4485 4489
all 4490
all 4491
spec 1925 111 1942
spec 4492 5 4493
spec 4479 1 4494
spec 4463 17 4495
mp 4456 4496 846
mp 1817 4497 846
mp 4449 846 846
intro 4499
intro 4500
mp 4451 4498 4501
intro 4502
dne 4503
subst 4448 5 17 4504 846
intro 4505
mp 1817 4506 1958
mp 464 846 4507
intro 4508
gen 4509
mp 1810 846 4510
intro 4511
dne 4512
intro 4513
mp 1811 4514 1972
intro 4515
mp 1167 4516 1980
intro 4517
mp 1445 1993 846
mp 1814 4518 4519
intro 4520
mp 394 846 846
intro 4522
intro 4523
mp 396 846 4524
intro 4525
dne 4526
mp 394 4521 4527
intro 4528
mp 391 846 846
intro 4530
intro 4531
mp 396 846 4532
intro 4533
dne 4534
mp 391 4529 4535
intro 4536
mp 397 4537 846
mp 4442 846 4538
intro 4539
gen 4540
mp 399 4438 4541
intro 4542
dne 4543
intro 4544
intro 4545
intro 4546
gen 4547
gen 4548
gen 4549
gen 4550
mp 507 4431 4551
intro 4552
= 433 192
imp 4554 83
all 4555
spec 342 126 846
spec 1305 126 1310
mp 1295 4558 1320
intro 1956
intro 4560
mp 463 846 4561
intro 4562
dne 4563
mp 458 4559 4564
mp 698 4557 4565
= 126 17
imp 474 83
imp 4567 4568
imp 4569 83
= 432 6
imp 4571 83
all 4572
imp 4573 83
* 192 126
+ 4575 111
= 4576 728
imp 4577 83
imp 4574 4578
imp 4579 83
* 192 17
+ 4581 5
= 4582 728
imp 4583 83
imp 172 4584
imp 4585 83
= 112 433
imp 4587 83
all 4588
imp 4589 83
= 2679 5
imp 4591 83
all 4592
imp 4593 83
= 8 728
imp 4595 83
all 4596
imp 4597 83
imp 4598 1868
imp 4594 4599
spec 213 126 846
spec 4600 17 4601
= 454 167
imp 4603 83
all 4604
imp 4605 83
* 6 111
+ 4607 17
= 4608 1268
+ 58 126
= 4610 1268
= 8 126
imp 4612 83
all 4613
imp 4614 83
imp 4611 4615
imp 4609 4616
imp 4606 4617
= 432 344
imp 4619 83
all 4620
imp 4621 83
* 167 5
+ 4623 111
= 4624 1589
* 167 1
+ 4626 433
= 4627 1589
imp 4628 203
imp 4625 4629
imp 4622 4630
all 4631
= 1829 431
imp 4633 83
all 4634
imp 4635 83
* 344 5
+ 4637 126
= 4638 1901
+ 349 17
= 4640 1901
imp 4641 203
imp 4639 4642
imp 4636 4643
all 4644
all 4645
= 440 1926
= 443 1926
imp 4648 203
imp 4647 4649
imp 438 4650
all 4651
all 4652
all 4653
v n11
= 440 4655
= 443 4655
imp 4657 203
imp 4656 4658
imp 438 4659
all 4660
all 4661
all 4662
all 4663
spec 452 728 846
spec 4664 1 4665
spec 4654 5 4666
spec 4646 111 4667
spec 4632 17 4668
spec 4618 126 4669
mp 172 4670 846
mp 4583 4671 846
mp 4577 4672 846
mp 4034 4602 4673
= 1829 167
imp 4675 83
all 4676
imp 4677 83
* 6 433
+ 4679 126
= 4680 1268
+ 58 17
= 4682 1268
imp 4683 4598
imp 4681 4684
imp 4678 4685
= 1852 344
imp 4687 83
all 4688
imp 4689 83
+ 4623 433
= 4691 1589
+ 4626 111
= 4693 1589
imp 4694 203
imp 4692 4695
imp 4690 4696
all 4697
s 1268
+ 4699 1
= 4700 431
imp 4701 83
all 4702
imp 4703 83
+ 4637 728
= 4705 1901
imp 4706 4642
imp 4704 4707
all 4708
all 4709
spec 4654 111 4666
spec 4710 5 4711
spec 4698 126 4712
spec 4686 17 4713
mp 4574 4714 846
mp 4577 4715 846
mp 4583 4716 846
mp 4590 4674 4717
mp 4567 846 4718
+ 4575 5
= 4576 4720
= 3017 42
imp 4722 4567
= 2668 13
imp 4724 4474
all 4725
spec 46 111 846
spec 4726 5 4727
spec 4723 4575 4728
= 4680 1
= 1268 1
= 4608 4682
refl 126
law 4733
subst 1255 126 17 4718 4734
refl 4582
law 4736
subst 4732 17 126 4735 4737
= 1 4608
subst 4739 4582 728 846 4737
subst 4731 4582 4720 4738 4740
subst 4730 728 4720 4741 846
mp 4721 4729 4742
mp 474 4719 4743
intro 4744
intro 4745
mp 4583 846 846
intro 4747
intro 4748
mp 4585 846 4749
intro 4750
dne 4751
mp 4583 4746 4752
intro 4753
mp 172 846 846
intro 4755
intro 4756
mp 4585 846 4757
intro 4758
dne 4759
mp 172 4754 4760
intro 4761
+ 3643 17
= 4763 1268
imp 4764 83
imp 3105 4765
imp 4766 83
subst 4767 433 192 846 846
mp 4586 4762 4768
intro 4769
mp 4577 846 846
intro 4771
intro 4772
mp 4579 846 4773
intro 4774
dne 4775
mp 4577 4770 4776
intro 4777
mp 4574 846 846
intro 4779
intro 4780
mp 4579 846 4781
intro 4782
dne 4783
mp 4574 4778 4784
intro 4785
= 1829 5
imp 4787 83
all 4788
imp 4789 83
+ 3717 126
= 4791 1268
imp 4792 83
imp 4790 4793
imp 4794 83
subst 4795 433 192 846 846
mp 4580 4786 4796
mp 4570 846 4797
intro 4798
gen 4799
mp 4556 4566 4800
intro 4801
dne 4802
intro 4803
intro 4804
gen 4805
gen 4806
gen 4807
gen 4808
gen 4809
gen 4810
mp 486 4553 4811
intro 4812
* 434 17
+ 4814 126
s 4815
+ 4816 1
= 4817 4815
imp 4818 83
all 4819
imp 4820 83
spec 180 440 846
* 434 5
+ 4823 111
+ 4824 1
= 4825 4815
imp 4826 83
all 4827
imp 4828 83
= 4817 4824
imp 4830 83
all 4831
imp 4832 83
* 1851 111
+ 4834 433
s 4835
+ 4836 1
* 1851 17
+ 4838 126
= 4837 4839
imp 4840 83
all 4841
imp 4842 83
+ 4839 1
= 4844 5
imp 4845 83
all 4846
imp 4847 83
= 4837 5
imp 4849 83
all 4850
imp 4851 83
imp 4848 4852
imp 4843 4853
* 4699 126
+ 4855 728
s 4856
+ 4857 1
= 4858 17
imp 4859 83
all 4860
imp 4861 83
= 4858 5
imp 4863 83
all 4864
imp 4865 83
imp 107 4866
imp 4862 4867
all 4868
s 440
spec 124 4870 846
spec 4869 443 4871
spec 4854 440 4872
+ 4814 434
+ 4874 1
= 4875 4824
imp 4876 83
all 4877
imp 4878 83
= 4817 4874
imp 4880 83
all 4881
imp 4882 83
+ 4834 1851
= 4837 4884
imp 4885 83
all 4886
imp 4887 83
+ 4884 1
= 4889 5
imp 4890 83
all 4891
imp 4892 83
imp 4893 4852
imp 4888 4894
+ 439 431
spec 4869 4896 4871
spec 4895 443 4897
+ 4814 431
+ 4899 1
= 4900 4874
imp 4901 83
all 4902
imp 4903 83
= 4817 4899
imp 4905 83
all 4906
imp 4907 83
+ 4834 434
= 4837 4909
imp 4910 83
all 4911
imp 4912 83
+ 4909 1
= 4914 5
imp 4915 83
all 4916
imp 4917 83
imp 4918 4852
imp 4913 4919
+ 439 344
spec 4869 4921 4871
spec 4920 4896 4922
= 4870 4921
= 4816 1
imp 4925 4852
spec 109 4870 846
spec 4926 4921 4927
= 1 4899
addS 439 111
law 4930
refl 4921
law 4932
subst 4929 4921 4870 4931 4933
mp 4924 4928 4934
mp 4908 4923 4935
+ 4814 1
= 4937 4814
imp 4938 83
all 4939
imp 4940 83
+ 4834 1
= 4942 4834
imp 4943 83
all 4944
imp 4945 83
+ 4834 5
= 4914 4947
imp 4948 83
all 4949
imp 4950 83
imp 4790 4951
imp 4946 4952
+ 4855 1
= 4954 4855
imp 4955 83
all 4956
imp 4957 83
+ 4855 17
+ 4959 1
+ 4855 5
= 4960 4961
imp 4962 83
all 4963
imp 4964 83
imp 107 4965
imp 4958 4966
all 4967
s 1589
* 4969 433
+ 4970 1
= 4971 111
imp 4972 83
all 4973
imp 4974 83
+ 4970 17
+ 4976 1
= 4977 134
imp 4978 83
all 4979
imp 4980 83
imp 107 4981
imp 4975 4982
all 4983
all 4984
spec 143 439 846
spec 4985 439 4986
spec 4968 344 4987
spec 4953 431 4988
spec 91 439 846
mp 4941 4989 4990
mp 438 4991 846
mp 4904 4936 4992
mp 4883 4898 4993
+ 4823 1
= 4995 4824
imp 4996 83
all 4997
imp 4998 83
= 4875 4823
imp 5000 83
all 5001
imp 5002 83
= 4889 4838
imp 5004 83
all 5005
imp 5006 83
+ 4838 1
= 5008 5
imp 5009 83
all 5010
imp 5011 83
imp 5012 4893
imp 5007 5013
+ 4855 4699
+ 5015 1
= 5016 17
imp 5017 83
all 5018
imp 5019 83
= 5016 5
imp 5021 83
all 5022
imp 5023 83
imp 107 5024
imp 5020 5025
all 5026
spec 124 4896 846
spec 5027 442 5028
spec 5014 443 5029
* 434 167
+ 5031 1
= 5032 4823
imp 5033 83
all 5034
imp 5035 83
= 4875 5031
imp 5037 83
all 5038
imp 5039 83
* 1851 344
= 4889 5041
imp 5042 83
all 5043
imp 5044 83
+ 5041 1
= 5046 5
imp 5047 83
all 5048
imp 5049 83
imp 5050 4893
imp 5045 5051
* 431 6
spec 5027 5053 5028
spec 5052 442 5054
= 4896 5053
= 4874 1
imp 5057 4893
spec 109 4896 846
spec 5058 5053 5059
= 1 5031
mulS 431 5
law 5062
refl 5053
law 5064
subst 5061 5053 4896 5063 5065
mp 5056 5060 5066
mp 5040 5055 5067
= 1829 434
imp 5069 83
all 5070
imp 5071 83
= 1852 1851
imp 5073 83
all 5074
imp 5075 83
* 1851 5
= 5046 5077
imp 5078 83
all 5079
imp 5080 83
imp 3105 5081
imp 5076 5082
= 4700 4699
imp 5084 83
all 5085
imp 5086 83
* 4699 17
+ 5088 1
* 4699 5
= 5089 5090
imp 5091 83
all 5092
imp 5093 83
imp 107 5094
imp 5087 5095
all 5096
+ 4969 1
= 5098 111
imp 5099 83
all 5100
imp 5101 83
* 4969 17
+ 5103 1
= 5104 147
imp 5105 83
all 5106
imp 5107 83
imp 107 5108
imp 5102 5109
all 5110
all 5111
spec 156 431 846
spec 5112 431 5113
spec 5097 6 5114
spec 5083 1 5115
spec 91 431 846
mp 5072 5116 5117
mp 185 5118 846
mp 5036 5068 5119
mp 5003 5030 5120
= 443 443
spec 4997 17 846
refl 443
law 5124
mp 5122 5123 5125
intro 5126
mp 4999 5121 5127
mp 4879 4994 5128
mp 4833 4873 5129
= 443 440
= 4824 1
imp 5132 4848
spec 109 443 846
spec 5133 440 5134
= 1 4815
refl 440
law 5137
subst 5136 440 433 846 5138
subst 5132 433 440 5139 846
mp 5131 5135 5140
mp 4829 5130 5141
mp 4821 4822 5142
intro 5143
imp 203 83
spec 429 1 846
spec 428 5 5146
mp 5145 5147 846
mp 185 5144 5148
intro 5149
dne 5150
intro 5151
intro 5152
intro 5153
gen 5154
gen 5155
gen 5156
gen 5157
gen 5158
gen 5159
mp 453 4813 5160
intro 5161
imp 226 83
spec 209 1 846
spec 208 5 5164
imp 3230 3070
spec 205 5 846
spec 5166 1 5167
mp 199 5168 846
mp 203 5165 5169
spec 4004 1 4005
subst 226 1 5 846 1003
mp 103 5171 5172
mp 107 846 5173
intro 5174
mp 5163 5170 5175
intro 5176
gen 5177
gen 5178
mp 430 5162 5179
intro 5180
imp 4244 83
imp 473 83
all 5183
imp 5184 83
imp 1445 5185
imp 5186 83
imp 1441 5187
imp 5188 83
imp 5189 83
all 5190
imp 5191 83
spec 5190 5 846
imp 397 4379
imp 473 4308
all 5195
imp 4108 4322
all 5197
all 5198
spec 408 111 846
spec 5199 17 5200
spec 5196 5 5201
spec 5194 1 5202
mp 371 5203 846
mp 404 5193 5204
intro 5205
mp 5192 846 5206
intro 5207
gen 5208
mp 373 846 5209
intro 5210
dne 5211
mp 5182 846 5212
intro 5213
gen 5214
mp 376 4070 5215
intro 5216
dne 5217
mp 421 846 5218
intro 5219
imp 190 1719
+ 1774 1
= 5222 17
imp 5223 83
imp 427 5224
imp 5225 83
imp 5226 83
all 5227
imp 5228 83
imp 341 5229
imp 5230 83
imp 5221 5231
imp 5232 83
spec 419 0 846
mp 5221 846 1771
mp 5230 5235 4168
intro 5236
mp 5233 5234 5237
intro 5238
mp 421 846 5239
intro 5240
mp 191 5220 5241
intro 5242
dne 5243
gen 5244
gen 5245
mp 423 5181 5246
intro 5247
mp 383 846 4208
spec 398 1 846
mp 371 5250 846
intro 5251
intro 5252
mp 401 5249 5253
intro 5254
intro 5255
gen 5256
gen 5257
gen 5258
gen 5259
mp 409 5248 5260
intro 5261
spec 342 1 846
mp 341 5263 846
imp 4238 83
all 5265
imp 5266 83
imp 4251 83
all 5268
imp 5269 83
subst 514 5 192 846 2486
= 7 167
imp 5272 83
all 5273
imp 5274 83
+ 4626 5
= 5276 126
imp 5277 83
all 5278
imp 5279 83
imp 5280 83
imp 5275 5281
imp 5282 83
imp 5283 83
all 5284
spec 361 1 846
spec 360 17 5286
= 7 431
imp 5288 83
all 5289
imp 5290 83
+ 4637 1
= 5292 433
imp 5293 83
imp 5291 5294
imp 5295 83
imp 5296 83
all 5297
imp 5298 83
imp 5299 83
all 5300
imp 5301 83
= 7 434
imp 5303 83
all 5304
imp 5305 83
+ 439 1
= 5307 728
imp 5308 83
imp 5306 5309
imp 5310 83
imp 5311 83
all 5312
imp 5313 83
imp 5314 83
all 5315
imp 5316 83
spec 5315 1 846
= 168 344
imp 5319 83
all 5320
imp 5321 83
imp 5322 5278
imp 5323 83
spec 5297 5 846
mp 5322 846 846
mp 5277 5326 846
intro 5327
mp 5324 5325 5328
intro 5329
mp 5299 5318 5330
intro 5331
mp 5317 846 5332
intro 5333
gen 5334
mp 5279 846 5335
intro 5336
dne 5337
intro 5338
mp 5280 846 846
intro 5340
intro 5341
mp 5282 846 5342
intro 5343
dne 5344
mp 5280 5339 5345
intro 5346
mp 5275 846 846
intro 5348
intro 5349
mp 5282 846 5350
intro 5351
dne 5352
mp 5275 5347 5353
intro 5354
mp 5283 5355 846
mp 5302 846 5356
intro 5357
gen 5358
mp 5285 5287 5359
intro 5360
dne 5361
subst 5270 192 5 5271 5362
mp 5267 846 5363
intro 5364
gen 5365
mp 195 5264 5366
intro 5367
dne 5368
intro 5369
gen 5370
gen 5371
mp 380 5262 5372
intro 5373
= 350 167
imp 5375 83
all 5376
imp 5377 83
imp 5378 83
imp 348 5379
imp 5380 83
imp 5381 83
all 5382
imp 5383 83
imp 360 5384
all 5385
= 5276 0
imp 5387 83
all 5388
imp 5389 83
imp 5390 83
imp 5275 5391
imp 5392 83
imp 5393 83
all 5394
imp 5395 83
ind 360
+ 58 0
= 5398 0
imp 5399 83
all 5400
imp 5401 83
imp 5402 83
imp 222 5403
imp 5404 83
spec 5394 0 846
spec 222 1 846
mp 222 846 5407
* 192 0
+ 5409 0
= 5410 0
spec 5400 0 846
* 6 0
+ 5413 0
= 5414 1
mul0 192
law 5416
add0 5409
law 5418
subst 5415 5409 0 5417 5419
mp 5411 5412 5420
intro 5421
mp 5402 5408 5422
intro 5423
mp 5405 5406 5424
intro 5425
mp 5396 5397 5426
+ 442 5
= 5428 344
imp 5429 83
all 5430
imp 5431 83
imp 5432 83
imp 5291 5433
imp 5434 83
imp 5435 83
all 5436
imp 5437 83
mp 354 846 846
intro 5439
intro 5440
mp 356 846 5441
intro 5442
dne 5443
* 434 1
+ 5445 5
= 5446 431
imp 5447 83
all 5448
imp 5449 83
imp 5450 83
imp 5306 5451
imp 5452 83
imp 5453 83
all 5454
imp 5455 83
= 6 344
imp 5457 83
s 167
+ 5459 1
= 5460 431
imp 5461 83
all 5462
imp 5463 83
+ 442 167
= 5465 344
imp 5466 83
all 5467
imp 5468 83
imp 5469 83
imp 5464 5470
imp 5471 83
spec 5454 6 846
= 168 431
imp 5474 83
all 5475
imp 5476 83
= 167 1
imp 5478 83
s 344
+ 5480 1
= 5481 5
imp 5482 83
all 5483
imp 5484 83
imp 5479 5485
imp 3105 5486
spec 209 6 846
spec 5487 344 5488
mp 5477 5489 846
mp 5458 5490 846
mp 5464 846 5491
+ 349 6
= 5493 167
spec 5467 1 846
+ 439 167
= 5496 1
s 350
+ 439 17
s 5499
= 5500 192
refl 5498
law 5502
subst 5501 350 17 846 5503
addS 349 5
law 5505
subst 5497 5498 167 5504 5506
mp 5494 5495 5507
intro 5508
mp 5469 5492 5509
intro 5510
mp 5472 5473 5511
intro 5512
mp 5456 846 5513
intro 5514
+ 442 0
= 5516 344
imp 5517 83
all 5518
imp 5519 83
imp 5520 83
imp 1299 5521
imp 5522 83
spec 5454 0 846
spec 222 111 846
mp 1299 846 5525
* 344 192
+ 5527 0
= 5528 167
spec 5518 192 846
+ 5053 0
= 5531 1
+ 349 344
= 4896 1
+ 64 1
+ 64 167
= 5535 5536
= 1 431
= 1 167
refl 6
law 5540
subst 5539 6 344 846 5541
refl 344
law 5543
subst 5538 344 6 5542 5544
+ 58 6
refl 5546
law 5547
subst 5537 6 344 5545 5548
subst 5534 5493 167 5507 5549
mulS 344 1
law 5551
add0 5527
law 5553
subst 5532 5527 5533 5552 5554
subst 5532 5533 167 5550 5555
mp 5529 5530 5556
intro 5557
mp 5520 5526 5558
intro 5559
mp 5523 5524 5560
intro 5561
mp 5456 846 5562
intro 5563
mp 5458 5515 5564
intro 5565
dne 5566
mp 5456 846 5567
intro 5568
gen 5569
mp 353 5444 5570
intro 5571
dne 5572
intro 5573
mp 348 846 846
intro 5575
intro 5576
mp 356 846 5577
intro 5578
dne 5579
mp 348 5574 5580
mp 5438 846 5581
intro 5582
gen 5583
mp 359 846 5584
intro 5585
dne 5586
intro 5587
gen 5588
mp 5386 5427 5589
gen 5590
mp 362 5374 5591
intro 5592
spec 197 1 846
mp 191 5594 4166
intro 5595
gen 5596
mp 343 5593 5597
intro 5598
= 643 3138
imp 5600 83
all 5601
imp 5602 83
imp 5603 83
all 5604
imp 5605 83
= 1201 2127
imp 5607 83
all 5608
imp 5609 83
imp 5610 83
all 5611
imp 5612 83
spec 5611 1 846
= 317 315
spec 5601 5 846
+ 126 1834
= 1 5617
refl 315
law 5619
subst 5618 315 317 846 5620
mp 5615 5616 5621
intro 5622
mp 5603 5614 5623
intro 5624
mp 5613 846 5625
intro 5626
gen 5627
mp 320 846 5628
intro 5629
dne 5630
mp 5606 846 5631
intro 5632
gen 5633
mp 323 846 5634
intro 5635
dne 5636
intro 5637
gen 5638
gen 5639
gen 5640
mp 337 5599 5641
intro 5642
= 316 111
imp 5644 83
all 5645
imp 5646 83
+ 111 145
= 316 5648
imp 5649 83
all 5650
imp 5651 83
= 316 145
imp 5653 83
all 5654
imp 5655 83
= 565 3328
imp 5657 83
all 5658
imp 5659 83
= 565 126
imp 5661 83
all 5662
imp 5663 83
imp 5660 5664
imp 3372 5665
= 731 18
imp 5667 83
all 5668
imp 5669 83
= 731 17
imp 5671 83
all 5672
imp 5673 83
imp 5670 5674
imp 3413 5675
all 5676
spec 296 111 846
spec 5677 17 5678
spec 5666 147 5679
= 147 147
spec 5654 5 846
refl 147
law 5683
mp 5681 5682 5684
intro 5685
mp 5656 5680 5686
= 275 298
spec 5650 1 846
= 314 1
= 1 5648
refl 298
law 5692
subst 5691 298 299 846 5693
+ 0 314
= 1 5695
= 5695 1
+ 0 3643
spec 3 3643 846
= 5695 2
* 1 126
= 316 5701
spec 66 111 846
spec 5702 1 5703
refl 299
law 5705
subst 5700 275 3643 5704 5706
subst 5697 5698 3643 5699 5707
subst 5696 299 3643 5708 5706
subst 5690 3643 299 5709 5704
subst 5690 299 298 5694 5710
mp 5688 5689 5711
intro 5712
mp 5652 5687 5713
mp 5647 846 5714
intro 5715
gen 5716
mp 302 846 5717
intro 5718
dne 5719
mp 279 846 5720
intro 5721
gen 5722
mp 305 846 5723
intro 5724
dne 5725
intro 5726
gen 5727
gen 5728
mp 313 5643 5729
intro 5730
= 275 3167
imp 5732 83
all 5733
imp 5734 83
= 316 17
imp 5736 83
all 5737
imp 5738 83
= 316 18
imp 5740 83
all 5741
imp 5742 83
imp 5743 1690
imp 5739 5744
= 565 17
imp 5746 83
all 5747
imp 5748 83
= 565 18
imp 5750 83
all 5751
imp 5752 83
imp 5753 3372
imp 5749 5754
all 5755
spec 291 17 846
spec 5756 1 5757
spec 5745 5 5758
mp 287 5759 846
spec 3119 1 4342
subst 1690 8 13 5761 846
mp 5735 5760 5762
intro 5763
intro 5764
gen 5765
gen 5766
gen 5767
mp 297 5731 5768
intro 5769
= 316 596
imp 5771 83
all 5772
= 565 111
imp 5774 83
all 5775
imp 5776 83
+ 3541 1
= 5778 126
imp 5779 83
all 5780
imp 5781 83
spec 86 126 846
subst 3413 0 17 4204 5783
intro 5784
= 112 0
imp 5786 83
all 5787
imp 5788 83
spec 273 17 846
+ 0 126
= 3271 5791
imp 5792 83
all 5793
imp 5794 83
+ 0 5
= 3750 5796
imp 5797 83
all 5798
imp 5799 83
= 127 0
imp 5801 83
all 5802
imp 5803 83
imp 5800 5804
+ 3341 1
= 5806 18
imp 5807 83
all 5808
imp 5809 83
imp 5810 3930
all 5811
spec 165 17 846
spec 5812 0 5813
spec 5805 111 5814
= 5778 5791
imp 5816 83
all 5817
imp 5818 83
= 3271 3541
imp 5820 83
all 5821
imp 5822 83
+ 433 126
= 3285 5824
imp 5825 83
all 5826
imp 5827 83
+ 5824 1
= 5829 5
imp 5830 83
all 5831
imp 5832 83
imp 5833 3297
imp 5828 5834
+ 0 111
spec 3312 596 3313
spec 5835 5836 5837
= 564 596
= 3270 1
imp 5840 3297
spec 109 564 846
spec 5841 596 5842
= 1 3541
spec 3018 17 3019
refl 596
law 5846
subst 5844 596 564 5845 5847
mp 5839 5843 5848
mp 5823 5838 5849
= 127 5791
imp 5851 83
all 5852
imp 5853 83
= 5829 433
imp 5855 83
all 5856
imp 5857 83
imp 3327 5833
imp 5858 5859
+ 728 433
+ 5861 1
= 5862 17
imp 5863 83
all 5864
imp 5865 83
= 5862 5
imp 5867 83
all 5868
imp 5869 83
imp 107 5870
imp 5866 5871
all 5872
spec 124 596 846
spec 5873 111 5874
spec 5860 5836 5875
mp 5782 5876 846
= 111 5836
imp 1845 3327
spec 109 111 846
spec 5879 5836 5880
= 1 5791
spec 3 111 846
refl 5836
law 5884
subst 5882 5836 111 5883 5885
mp 5878 5881 5886
mp 5854 5877 5887
mp 5819 5850 5888
mp 5795 5815 5889
mp 5789 5790 5890
mp 381 5785 5891
intro 5892
= 1840 126
imp 5894 83
all 5895
imp 5896 83
= 5778 562
imp 5898 83
all 5899
imp 5900 83
= 5829 3701
imp 5902 83
all 5903
imp 5904 83
+ 3701 1
= 5906 5
imp 5907 83
all 5908
imp 5909 83
imp 5910 5833
imp 5905 5911
spec 5873 316 5874
spec 5912 111 5913
= 596 316
= 3541 1
imp 5916 5833
spec 109 596 846
spec 5917 316 5918
= 1 562
refl 316
law 5921
subst 5920 316 596 846 5922
mp 5915 5919 5923
mp 5901 5914 5924
= 4035 126
imp 5926 83
all 5927
imp 5928 83
= 1840 1834
imp 5930 83
all 5931
imp 5932 83
= 5906 1857
imp 5934 83
all 5935
imp 5936 83
+ 1857 1
= 5938 5
imp 5939 83
all 5940
imp 5941 83
imp 5942 5910
imp 5937 5943
+ 2625 1
= 5945 17
imp 5946 83
all 5947
imp 5948 83
= 5945 5
imp 5950 83
all 5951
imp 5952 83
imp 107 5953
imp 5949 5954
all 5955
spec 124 316 846
spec 5956 314 5957
spec 5944 111 5958
= 2679 728
imp 5960 83
all 5961
imp 5962 83
= 5906 729
imp 5964 83
all 5965
imp 5966 83
imp 107 5967
imp 5963 5968
= 2927 1268
imp 5970 83
all 5971
imp 5972 83
+ 2633 1
= 5974 1590
imp 5975 83
all 5976
imp 5977 83
imp 107 5978
imp 5973 5979
all 5980
= 2982 111
imp 5982 83
all 5983
imp 5984 83
+ 2630 1
= 5986 147
imp 5987 83
all 5988
imp 5989 83
imp 107 5990
imp 5985 5991
all 5992
all 5993
spec 156 126 846
spec 5994 126 5995
spec 5981 1 5996
spec 5969 5 5997
spec 91 126 846
mp 3338 5998 5999
mp 203 6000 5169
mp 5933 5959 6001
= 314 111
= 1834 1
imp 6004 5942
spec 109 314 846
spec 6005 111 6006
mp 6003 6007 846
mp 5929 6002 6008
mp 5897 5925 6009
mp 5782 5893 6010
mp 5777 846 6011
intro 6012
= 731 126
imp 6014 83
all 6015
imp 6016 83
spec 6015 1 846
= 3138 3541
+ 1 729
= 6020 3017
= 729 126
imp 6021 6022
+ 1 2633
= 6024 13
= 2633 5
imp 6025 6026
all 6027
spec 46 565 846
spec 6028 111 6029
spec 6023 126 6030
= 730 1
+ 1834 565
+ 1857 729
= 6034 1
* 433 25
* 728 134
= 6037 1
= 6037 731
refl 6036
law 6040
subst 6039 25 5 846 6041
subst 6038 562 3541 846 6042
= 1 6037
* 728 112
+ 1857 731
= 6045 6046
* 1268 8
+ 1590 1592
= 6048 6049
all 6050
spec 74 433 846
spec 6051 17 6052
spec 6047 1 6053
subst 6044 6036 6033 6054 6041
subst 6035 6036 3541 6043 6055
= 730 6020
= 1 1857
refl 1834
law 6059
subst 6058 1834 126 846 6060
refl 3138
law 6062
subst 6057 126 1834 6061 6063
subst 6032 6033 3541 6056 6064
mp 6019 6031 6065
mp 5774 6018 6066
intro 6067
mp 6017 846 6068
intro 6069
gen 6070
mp 106 846 6071
intro 6072
dne 6073
mp 5777 846 6074
intro 6075
mp 199 6013 6076
intro 6077
dne 6078
mp 5777 846 6079
intro 6080
gen 6081
mp 5773 846 6082
intro 6083
dne 6084
mp 5739 846 6085
intro 6086
gen 6087
mp 278 846 6088
intro 6089
dne 6090
intro 6091
intro 6092
gen 6093
gen 6094
gen 6095
mp 292 5770 6096
intro 6097
spec 213 1 846
spec 212 0 6099
mp 272 6100 846
mp 96 6101 3945
intro 6102
gen 6103
mp 274 6098 6104
intro 6105
spec 909 1 846
= 1020 1
subst 514 5 254 846 2486
* 1051 1
* 1051 5
= 6111 1
+ 55 55
* 51 5
+ 6114 6114
= 6115 1
+ 1 55
+ 5 6114
= 6118 8
spec 56 1 846
refl 6117
law 6121
subst 6119 55 1 6120 6122
+ 1 6114
= 6115 6124
refl 6113
law 6126
subst 6125 55 1 6120 6127
subst 6116 6117 254 6123 6128
= 6110 6113
+ 51 5
* 6131 1
+ 55 59
= 6132 6133
all 6134
spec 80 51 846
spec 6135 51 6136
spec 6130 1 6137
subst 6112 6113 254 6129 6138
= 1020 64
refl 236
law 6141
subst 6140 224 1051 1070 6142
subst 6108 6110 254 6139 6143
subst 6108 254 5 6109 6144
mp 259 6107 6145
intro 6146
mp 911 846 6147
intro 6148
gen 6149
mp 257 846 6150
intro 6151
dne 6152
intro 6153
mp 263 846 6154
spec 905 1 846
= 1 1020
subst 6157 236 5 846 6142
subst 475 236 254 6144 6158
mp 255 6156 6159
intro 6160
mp 907 846 6161
intro 6162
gen 6163
mp 261 846 6164
intro 6165
dne 6166
intro 6167
mp 264 6155 6168
intro 6169
gen 6170
mp 268 6106 6171
intro 6172
= 8 51
imp 6174 83
all 6175
imp 6176 83
spec 212 51 6099
spec 216 1 846
spec 215 51 6179
mp 245 846 846
intro 6181
intro 6182
mp 247 846 6183
intro 6184
dne 6185
spec 222 51 846
mp 231 6186 6187
mp 235 846 846
intro 6189
intro 6190
mp 243 6188 6191
intro 6192
dne 6193
mp 235 6180 6194
mp 6177 6178 6195
mp 341 6196 3950
intro 6197
intro 6198
gen 6199
gen 6200
mp 253 6173 6201
intro 6202
gen 4192
mp 223 6203 6204
intro 6205
+ 17 51
+ 6207 1
+ 5 51
= 6208 6209
imp 6210 83
all 6211
imp 6212 83
= 3750 18
imp 6214 83
all 6215
imp 6216 83
imp 6217 3260
all 6218
spec 165 5 846
spec 6219 1 6220
spec 163 51 6221
= 168 6209
imp 6223 83
all 6224
imp 6225 83
= 6208 167
imp 6227 83
all 6228
imp 6229 83
+ 111 51
+ 6231 1
= 6232 344
imp 6233 83
all 6234
imp 6235 83
= 6232 5
imp 6237 83
all 6238
imp 6239 83
imp 3105 6240
imp 6236 6241
+ 1 51
+ 126 51
+ 6244 1
= 6245 17
imp 6246 83
all 6247
imp 6248 83
= 6245 5
imp 6250 83
all 6251
imp 6252 83
imp 107 6253
imp 6249 6254
all 6255
spec 124 6209 846
spec 6256 6 6257
spec 6242 6243 6258
= 6209 6
= 6207 1
imp 6261 6240
spec 109 6209 846
spec 6262 6 6263
spec 3119 51 4342
= 1 6207
s 3550
s 2506
= 6268 192
refl 6267
law 6270
subst 6269 3550 5 3553 6271
addS 5 0
law 6273
subst 6261 6267 6 6272 6274
refl 6209
law 6276
subst 6266 6209 6 6275 6277
subst 5478 6209 6131 6265 6278
subst 5539 6 6131 6279 5541
subst 6261 6131 6 6280 6265
mp 6260 6264 6281
mp 6230 6259 6282
= 7 6209
imp 6284 83
all 6285
imp 6286 83
imp 185 3105
imp 4606 6288
spec 3114 192 3115
spec 6289 6243 6290
mp 172 6291 846
= 192 6243
= 6 1
imp 6294 185
spec 109 192 846
spec 6295 6243 6296
= 1 6209
spec 15 1 846
spec 14 51 6299
refl 6243
law 6301
subst 6298 6243 218 6300 6302
= 6209 1
s 1784
= 6267 192
add0 1
law 6307
refl 6305
law 6309
subst 6306 1784 1 6308 6310
addS 1 0
law 6312
subst 6304 6305 192 6311 6313
subst 6298 6243 192 6314 6302
subst 6294 6243 218 6300 6315
subst 6294 218 6243 6303 6316
mp 6293 6297 6317
mp 6287 6292 6318
mp 6226 6283 6319
mp 6213 6222 6320
intro 6321
gen 6322
gen 6323
mp 217 6206 6324
intro 6325
spec 3114 1 3115
spec 3169 5 6327
imp 476 3105
imp 120 6329
spec 209 5 846
spec 6330 1 6331
mp 107 6332 846
mp 186 6333 846
mp 185 6328 6334
mp 203 6335 846
mp 3194 3195 6336
intro 6337
dne 6338
intro 6339
intro 6340
gen 6341
gen 6342
mp 214 6326 6343
intro 6344
mp 191 5594 846
= 432 111
imp 6347 83
all 6348
imp 6349 83
spec 6348 1 846
+ 431 5
= 6352 1
= 1 132
refl 134
law 6355
subst 6354 134 17 846 6356
subst 487 17 134 6357 4203
= 6352 127
+ 51 2724
+ 111 192
+ 126 6
= 1 6362
= 6362 1
+ 111 218
+ 126 6131
= 6366 1
+ 51 112
+ 51 3328
= 6369 218
spec 3018 1 3019
refl 6368
law 6372
subst 6370 112 2724 6371 6373
+ 126 218
+ 51 127
= 6375 6376
+ 433 8
+ 5 2667
= 6378 6379
all 6380
spec 34 111 846
spec 6381 51 6382
spec 6377 1 6383
subst 6367 6368 6360 6374 6384
= 6362 127
refl 6361
law 6387
subst 6386 192 218 6316 6388
subst 6364 6365 6360 6385 6389
subst 6363 6361 6360 6390 6388
+ 51 111
+ 6392 1
+ 51 126
+ 6394 5
= 6395 1
+ 6394 1
= 6397 6376
+ 6131 1
+ 51 8
= 6399 6400
all 6401
spec 23 51 846
spec 6402 111 6403
spec 6398 1 6404
subst 6396 6368 6360 6374 6405
= 6352 13
= 431 1
spec 3018 51 3019
= 1 6244
= 6244 1
s 2517
s 3585
= 6413 192
refl 6412
law 6415
subst 6414 2517 111 2519 6416
addS 111 0
law 6418
subst 6411 6412 344 6417 6419
refl 6231
law 6421
subst 6410 6231 344 6420 6422
subst 6408 6231 6392 6409 6423
refl 454
law 6425
subst 6407 344 6392 6424 6426
subst 6353 6393 6360 6406 6427
subst 6353 6360 6361 6391 6428
subst 6359 192 5 5271 6429
subst 6353 134 17 6358 6430
mp 1160 6351 6431
intro 6432
mp 6350 846 6433
intro 6434
gen 6435
mp 195 6346 6436
intro 6437
dne 6438
mp 1163 846 6439
intro 6440
= 111 112
subst 6442 0 1 3454 3460
subst 3446 25 5 846 6443
mp 37 846 6444
intro 6445
dne 6446
mp 1163 846 6447
intro 6448
mp 191 6441 6449
intro 6450
dne 6451
mp 1163 846 6452
intro 6453
gen 6454
mp 106 846 6455
intro 6456
dne 6457
intro 6458
intro 6459
gen 6460
gen 6461
mp 210 6345 6462
intro 6463
imp 185 83
= 8 167
imp 6466 83
all 6467
imp 6468 83
imp 6465 6469
all 6470
imp 205 6471
all 6472
imp 96 83
imp 6474 272
all 6475
ind 205
mp 96 846 3945
intro 6478
dne 6479
intro 6480
gen 6481
mp 6476 6477 6482
= 25 344
imp 6484 83
all 6485
imp 6486 83
= 8 431
imp 6488 83
all 6489
imp 6490 83
spec 174 1 846
spec 173 17 6492
imp 3101 83
imp 6494 4615
spec 6495 1 846
imp 3101 4574
spec 174 17 846
spec 6497 1 6498
mp 120 6499 846
subst 1303 192 5 5271 6500
mp 1163 846 6501
intro 6502
mp 3230 6496 6503
mp 3070 6493 6504
subst 6491 192 5 5271 6505
mp 6487 846 6506
intro 6507
gen 6508
mp 195 6346 6509
intro 6510
dne 6511
mp 6469 846 6512
intro 6513
= 8 344
imp 6515 83
all 6516
imp 6517 83
spec 96 6 846
subst 6518 0 1 3454 6519
mp 6469 846 6520
intro 6521
mp 191 6514 6522
intro 6523
dne 6524
intro 6525
gen 6526
intro 6527
gen 6528
mp 6473 6483 6529
mp 206 6464 6530
intro 6531
= 192 0
imp 6533 83
= 6 192
imp 6535 83
all 6536
imp 6537 83
imp 6534 6538
imp 197 6539
all 6540
imp 1719 83
= 0 192
imp 6543 83
all 6544
imp 6545 83
imp 6542 6546
ind 197
mp 1719 846 1770
intro 6549
dne 6550
intro 6551
mp 6547 6548 6552
= 192 192
spec 6536 1 846
refl 192
law 6556
mp 6554 6555 6557
intro 6558
intro 6559
intro 6560
gen 6561
mp 6541 6553 6562
mp 198 6532 6563
intro 6564
mp 185 6328 846
spec 109 1 846
spec 108 5 6567
mp 226 6568 2487
mp 203 6566 6569
mp 3194 3195 6570
intro 6571
intro 6572
gen 6573
gen 6574
mp 189 6565 6575
intro 6576
nz 1
law 6578
+ 5 192
= 6580 3550
+ 1 6
= 6582 1784
= 6 0
imp 6583 6584
+ 1 167
= 6586 13
= 167 5
imp 6587 6588
all 6589
spec 46 192 846
spec 6590 0 6591
spec 6585 5 6592
+ 17 6
= 6594 1
+ 167 5
= 6596 1
subst 6597 5 3550 3556 846
+ 51 13
= 1 6596
+ 51 17
+ 6601 5
= 6602 1
+ 51 18
= 6604 218
refl 6400
law 6606
subst 6605 8 13 5761 6607
+ 6601 1
+ 51 25
= 6609 6610
spec 6402 5 6403
spec 6611 1 6612
subst 6603 6400 6599 6608 6613
= 6596 13
refl 7
law 6616
subst 6615 6 6131 6279 6617
subst 6597 6399 6599 6614 6618
subst 6600 7 6599 6619 6617
+ 5 218
+ 17 6131
= 6622 1
+ 17 218
= 6624 6610
+ 111 8
+ 5 112
= 6626 6627
all 6628
spec 34 5 846
spec 6629 51 6630
spec 6625 1 6631
subst 6623 6400 6599 6608 6632
= 6594 25
refl 6580
law 6635
subst 6634 192 218 6316 6636
subst 6595 6621 6599 6633 6637
subst 6595 6599 7 6620 6638
subst 6595 7 3550 6598 6639
mp 6581 6593 6640
mp 6533 6579 6641
mp 83 846 6642
intro 6643
gen 6644
mp 178 846 6645
intro 6646
dne 6647
intro 6648
gen 6649
mp 181 6577 6650
intro 6651
spec 4604 1 846
+ 344 5
= 6654 192
subst 514 5 25 3432 2486
= 6654 1
+ 51 42
s 25
s 134
= 1 6660
= 6660 1
+ 42 51
+ 623 51
= 6664 1
+ 1 6601
= 6621 6400
spec 34 1 846
spec 33 51 6668
spec 6667 17 6669
+ 1 6207
+ 5 6231
= 6672 8
spec 2725 51 2726
refl 6671
law 6675
subst 6673 6207 6601 6674 6676
= 3196 6627
spec 23 1 846
spec 22 17 6679
spec 6678 51 6680
subst 6665 6671 6666 6677 6681
subst 6665 6666 6658 6670 6682
s 42
= 1 6664
+ 42 0
s 6686
+ 623 0
s 6688
= 6689 192
add0 42
law 6691
refl 6687
law 6693
subst 6690 6686 42 6692 6694
addS 42 0
law 6696
subst 6665 6687 6684 6695 6697
refl 6663
law 6699
subst 6685 6663 6684 6698 6700
= 6660 192
refl 6659
law 6703
subst 6702 25 42 2727 6704
subst 6662 6684 6663 6701 6705
subst 6662 6663 6658 6683 6706
subst 6661 6659 6658 6707 6704
+ 6392 5
= 6709 1
+ 51 134
= 6711 218
refl 6610
law 6713
subst 6712 25 42 2727 6714
= 6393 6368
spec 6402 17 6403
spec 6716 1 6717
subst 6710 6610 6658 6715 6718
= 6654 13
= 344 1
= 1 6231
= 6231 1
= 6412 192
refl 6268
law 6725
subst 6724 2506 17 2508 6726
addS 17 0
law 6728
subst 6723 6268 167 6727 6729
refl 6207
law 6731
subst 6722 6207 167 6730 6732
subst 6721 6207 6601 6674 6733
refl 168
law 6735
subst 6720 167 6601 6734 6736
subst 6657 6609 6658 6719 6737
subst 6657 6658 6659 6708 6738
subst 6655 25 5 6656 6739
mp 169 6653 6740
intro 6741
mp 4606 846 6742
intro 6743
gen 6744
mp 106 846 6745
intro 6746
dne 6747
intro 6748
gen 6749
gen 6750
mp 175 6652 6751
intro 6752
spec 129 1 846
+ 112 5
= 6755 18
= 3750 112
= 3328 111
imp 6757 6758
= 3340 8
= 3339 5
imp 6760 6761
all 6762
spec 40 112 846
spec 6763 17 6764
spec 6759 5 6765
+ 3328 17
= 6767 1
+ 1 623
+ 132 5
= 1 6770
= 6770 1
+ 561 5
= 6773 1
+ 5 2724
spec 6629 1 6630
spec 32 111 6776
+ 17 3328
= 6778 25
refl 6627
law 6780
subst 6779 112 2724 6371 6781
+ 17 127
= 3205 6783
= 158 6626
all 6785
spec 23 5 846
spec 6786 111 6787
spec 6784 1 6788
subst 6774 6627 6775 6782 6789
subst 6774 6775 6769 6777 6790
= 6770 13
refl 158
law 6793
subst 6792 134 623 3020 6794
subst 6772 3196 6769 6791 6795
subst 6771 158 6769 6796 6794
+ 2724 5
+ 3075 17
= 6799 1
+ 1 134
+ 5 132
= 6802 8
refl 6801
law 6804
subst 6803 134 623 3020 6805
+ 3075 1
= 6807 3733
spec 22 111 6679
spec 6808 5 6809
subst 6800 6801 6769 6806 6810
= 6767 42
refl 6755
law 6813
subst 6812 112 2724 6371 6814
subst 6768 6798 6769 6811 6815
subst 6768 6769 158 6797 6816
subst 6768 158 18 846 6817
mp 6756 6766 6818
mp 113 6754 6819
intro 6820
mp 131 846 6821
intro 6822
gen 6823
mp 161 846 6824
intro 6825
dne 6826
intro 6827
gen 6828
gen 6829
gen 6830
mp 166 6753 6831
intro 6832
* 433 111
+ 6834 1
= 6835 145
imp 6836 83
all 6837
imp 6838 83
* 728 126
+ 6840 1
= 6841 6834
imp 6842 83
all 6843
imp 6844 83
* 5 111
+ 6846 316
+ 6834 6847
= 6848 145
spec 6843 6847 846
* 17 126
+ 6851 64
+ 6840 6852
= 6853 3643
= 1 3353
refl 3341
law 6856
subst 6855 3341 126 846 6857
subst 1255 126 3341 6858 4734
* 3353 5
+ 6851 6860
+ 6840 6861
* 3353 1
= 6862 6863
= 1 3328
refl 112
law 6866
subst 6865 112 17 846 6867
subst 487 17 112 6868 4203
= 6862 1
* 111 433
+ 6846 6871
+ 3717 6872
+ 64 6873
* 3341 112
* 3353 3328
= 1 6876
= 6876 1
* 3082 2724
+ 17 728
* 6880 3075
= 6881 1
+ 64 6846
+ 3717 6871
+ 6883 6884
* 5 17
+ 6886 6851
* 126 728
+ 3723 6888
+ 6887 6889
= 6890 1
+ 6846 6884
+ 64 6892
+ 6851 6889
+ 6886 6894
+ 6886 1
= 6895 6896
+ 6851 3728
+ 6851 1
+ 3723 6899
= 6898 6900
+ 6871 8
+ 6871 1
+ 5 6903
= 6902 6904
all 6905
spec 34 6846 846
spec 6906 3717 6907
spec 6901 6871 6908
refl 6893
law 6910
subst 6897 6892 6873 6909 6911
+ 6887 1
+ 6886 6899
= 6913 6914
* 17 111
+ 6916 5
+ 6917 1
+ 6916 8
= 6918 6919
all 6920
spec 23 64 846
spec 6921 6846 6922
spec 6915 6884 6923
subst 6891 6893 6874 6912 6924
* 5 2724
* 433 2724
+ 6926 6927
* 17 3075
* 728 3075
+ 6929 6930
= 6931 1
+ 6883 6927
+ 6887 6930
= 6934 6913
= 6930 1
+ 565 6834
+ 729 6840
= 6938 1
+ 3717 6834
+ 3723 6840
= 6941 3728
spec 3760 111 3761
refl 6940
law 6944
subst 6942 6834 6871 6943 6945
+ 1 6840
= 6938 6947
refl 6937
law 6949
subst 6948 565 3717 3762 6950
subst 6939 6940 6884 6946 6951
* 728 8
+ 729 731
= 6953 6954
spec 6051 1 6052
spec 6955 111 6956
subst 6936 6937 6884 6952 6957
refl 6933
law 6959
subst 6935 6927 6884 6958 6960
+ 1 6930
= 6931 6962
= 6929 1
+ 59 6846
+ 69 6851
+ 1 6851
= 6966 6967
= 70 3636
spec 66 5 846
spec 6969 1 6970
refl 6965
law 6972
subst 6968 59 64 6971 6973
* 111 8
+ 147 275
= 6975 6976
all 6977
spec 74 5 846
spec 6978 1 6979
spec 72 111 6980
subst 6964 6965 6883 6974 6981
refl 6928
law 6983
subst 6963 6926 6883 6982 6984
subst 6932 6933 6885 6961 6985
* 6880 1
+ 70 731
= 6987 6988
* 134 1
+ 275 59
= 6990 6991
all 6992
spec 80 5 846
spec 6993 433 6994
spec 6989 2724 6995
subst 6882 6928 6885 6986 6996
subst 6882 6885 6874 6925 6997
* 3082 112
* 6880 3328
= 7000 6987
refl 6999
law 7002
subst 7001 112 2724 6371 7003
* 1 3328
= 6876 7005
spec 2797 5 2798
refl 6875
law 7008
subst 7006 3341 3082 7007 7009
subst 6878 6999 6879 7004 7010
subst 6878 6879 6874 6998 7011
subst 6877 6875 6874 7012 7009
+ 3717 6846
+ 64 7014
+ 6871 7015
+ 3723 6851
+ 6886 7017
+ 6888 7018
= 7019 1
+ 6871 7014
+ 64 7021
+ 6888 7017
+ 6886 7023
= 7024 6896
= 7023 1
+ 6871 6846
+ 3717 7027
+ 6888 6851
+ 3723 7029
= 7030 3728
+ 6888 1
+ 1 6888
= 7032 7033
spec 15 6871 846
spec 7034 6846 7035
refl 7028
law 7037
subst 7031 7027 6872 7036 7038
+ 6888 3728
+ 3723 7032
= 7040 7041
* 433 1268
+ 7043 8
+ 7043 1
+ 5 7045
= 7044 7046
all 7047
spec 34 6871 846
spec 7048 3717 7049
spec 7042 6846 7050
subst 7026 7028 6873 7039 7051
refl 7022
law 7053
subst 7025 7021 6873 7052 7054
+ 6888 6896
+ 6886 7032
= 7056 7057
spec 7048 64 7049
spec 7058 7014 7059
subst 7020 7022 6874 7055 7060
* 3341 1
+ 6846 7062
+ 6871 7063
+ 6888 6861
= 7065 7032
= 6861 1
+ 64 3717
+ 6846 7068
+ 6886 3723
+ 6851 7070
= 7071 1
+ 6846 3717
+ 64 7073
+ 6851 3723
+ 6886 7075
= 7076 6896
= 6899 6967
spec 15 6846 846
spec 7078 3717 7079
refl 7074
law 7081
subst 7077 7073 7014 7080 7082
+ 6851 6896
= 7084 6914
spec 6906 64 6907
spec 7085 3717 7086
subst 7072 7074 7015 7083 7087
= 6861 6899
= 6860 1
* 3082 1
* 6880 5
= 7092 1
+ 59 565
+ 69 729
= 7095 1
+ 64 565
+ 6886 729
= 7098 6896
refl 7097
law 7100
subst 7099 565 3717 3762 7101
= 7095 6020
refl 7094
law 7104
subst 7103 59 64 6971 7105
subst 7096 7097 7068 7102 7106
spec 6989 1 6995
subst 7093 7094 7068 7107 7108
= 6860 64
refl 7062
law 7111
subst 7110 3341 3082 7007 7112
subst 7090 7091 7068 7109 7113
refl 7063
law 7115
subst 7089 7062 7068 7114 7116
subst 7067 7069 7015 7088 7117
refl 7064
law 7119
subst 7066 7063 7015 7118 7120
+ 1 6861
= 6862 7122
+ 6834 7063
refl 7124
law 7125
subst 7123 6834 6871 6943 7126
subst 6870 7064 7016 7121 7127
subst 6870 7016 6874 7061 7128
subst 6870 6874 6875 7013 7129
subst 6864 112 17 6869 7130
subst 6854 3341 126 6859 7131
mp 6849 6850 7132
intro 7133
mp 6845 846 7134
intro 7135
gen 7136
mp 115 846 7137
intro 7138
dne 7139
mp 6839 846 7140
intro 7141
gen 7142
mp 130 846 7143
intro 7144
dne 7145
intro 7146
intro 7147
gen 7148
gen 7149
gen 7150
gen 7151
mp 157 6833 7152
intro 7153
+ 433 111
+ 7155 1
= 7156 132
imp 7157 83
all 7158
imp 7159 83
+ 728 126
+ 7161 1
= 7162 7155
imp 7163 83
all 7164
imp 7165 83
+ 7155 8
= 7167 132
spec 7164 8 846
+ 7161 18
= 7170 2724
= 7170 3354
= 7170 1
+ 5 3681
+ 1 7174
+ 3341 112
+ 3353 3328
= 1 7177
= 7177 1
+ 3082 2724
+ 6880 3075
= 7181 1
+ 1 3681
+ 5 7183
spec 32 3681 6776
+ 433 2724
+ 5 7186
+ 728 3075
+ 17 7188
= 7189 25
= 7188 1
+ 1 7155
+ 5 7161
= 7193 8
spec 2797 111 2798
refl 7192
law 7196
subst 7194 7155 3681 7195 7197
+ 1268 8
+ 5 2927
= 7199 7200
all 7201
spec 34 433 846
spec 7202 1 7203
spec 2681 111 7204
subst 7191 7192 7183 7198 7205
refl 7187
law 7207
subst 7190 7186 7183 7206 7208
+ 6880 1
+ 17 2679
= 7210 7211
spec 6786 433 6787
spec 7212 2724 7213
subst 7182 7187 7184 7209 7214
subst 7182 7184 7175 7185 7215
+ 3082 112
+ 6880 3328
= 7218 7210
refl 7217
law 7220
subst 7219 112 2724 6371 7221
+ 1 3328
= 7177 7223
refl 7176
law 7225
subst 7224 3341 3082 7007 7226
subst 7179 7217 7180 7222 7227
subst 7179 7180 7175 7216 7228
subst 7178 7176 7175 7229 7226
+ 3681 13
+ 3691 3167
= 7232 1
+ 1 3082
+ 111 7234
+ 5 6880
+ 126 7236
= 7237 1
+ 111 3082
+ 1 7239
+ 126 6880
+ 5 7241
= 7242 8
+ 126 25
= 7244 6783
spec 6381 5 6382
spec 7245 433 7246
refl 7240
law 7248
subst 7243 7239 7174 7247 7249
spec 6381 1 6382
spec 3734 3082 7251
subst 7238 7240 7175 7250 7252
+ 433 13
+ 111 7254
+ 728 3167
+ 126 7256
= 7257 127
= 7256 1
+ 1 3341
+ 5 3353
= 7261 8
refl 7260
law 7263
subst 7262 3341 3082 7007 7264
spec 2681 5 7204
subst 7259 7260 7234 7265 7266
refl 7255
law 7268
subst 7258 7254 7234 7267 7269
+ 3691 1
+ 126 2679
= 7271 7272
= 5806 6378
all 7274
spec 23 111 846
spec 7275 433 7276
spec 7273 13 7277
subst 7233 7255 7235 7270 7278
subst 7233 7235 7175 7253 7279
+ 3681 8
+ 3691 18
= 7282 7271
refl 7281
law 7284
subst 7283 8 13 5761 7285
+ 1 18
= 7170 7287
refl 7167
law 7289
subst 7288 7155 3681 7195 7290
subst 7173 7281 7231 7286 7291
subst 7173 7231 7175 7280 7292
subst 7173 7175 7176 7230 7293
subst 7172 112 17 6869 7294
subst 7171 3341 126 6859 7295
mp 7168 7169 7296
intro 7297
mp 7166 846 7298
intro 7299
gen 7300
mp 115 846 7301
intro 7302
dne 7303
mp 7160 846 7304
intro 7305
gen 7306
mp 130 846 7307
intro 7308
dne 7309
intro 7310
intro 7311
gen 7312
gen 7313
gen 7314
gen 7315
mp 144 7154 7316
intro 7317
= 3732 17
spec 4032 8 846
+ 433 18
= 7321 1
= 7321 13
= 1 3339
refl 3328
law 7325
subst 7324 3328 111 846 7326
refl 111
law 7328
subst 1234 111 3328 7327 7329
+ 1 3075
+ 3339 5
= 1 7332
= 7332 1
+ 3217 5
= 7335 1
+ 5 3017
spec 32 126 6776
+ 17 3341
= 7339 25
spec 2669 1 2670
refl 3733
law 7342
subst 7340 127 3017 7341 7343
+ 17 2667
= 3218 7345
spec 6786 126 6787
spec 7346 1 7347
subst 7336 3733 7337 7344 7348
subst 7336 7337 7331 7338 7349
= 7332 13
spec 2669 5 2670
refl 3750
law 7353
subst 7351 3328 3075 7352 7354
subst 7334 6807 7331 7350 7355
subst 7333 3750 7331 7356 7354
+ 126 13
+ 433 3167
= 7359 1
+ 5 3339
= 7361 8
refl 7223
law 7363
subst 7362 3328 3075 7352 7364
spec 2682 1 2683
spec 6380 5 7366
subst 7360 7223 7331 7365 7367
= 7321 2667
refl 3732
law 7370
subst 7369 8 13 5761 7371
subst 7322 7358 7331 7368 7372
subst 7322 7331 3750 7357 7373
subst 7323 3328 111 7330 7374
subst 7322 112 17 6869 7375
mp 7319 7320 7376
intro 7377
mp 4034 846 7378
intro 7379
gen 7380
mp 115 846 7381
intro 7382
dne 7383
mp 3260 846 7384
intro 7385
gen 7386
mp 115 846 7387
intro 7388
dne 7389
intro 7390
intro 7391
gen 7392
gen 7393
gen 7394
mp 125 7318 7395
intro 7396
= 3550 1
spec 105 0 846
= 2506 1
subst 7400 5 1 846 3553
mp 7398 7399 7401
intro 7402
intro 7403
gen 7404
gen 7405
mp 110 7397 7406
intro 7407
= 6243 192
spec 99 51 846
= 1 6
subst 7411 192 218 6316 6557
subst 6304 218 192 7412 6300
mp 7409 7410 7413
intro 7414
gen 7415
mp 102 7408 7416
intro 7417
spec 94 1 846
mp 3 7419 4406
intro 7420
gen 7421
mp 97 7418 7422
intro 7423
= 1784 1
spec 89 0 846
mp 7425 7426 6308
intro 7427
gen 7428
mp 92 7424 7429
intro 7430
* 1 0
= 7432 0
spec 84 0 846
mul0 1
law 7435
mp 7433 7434 7436
intro 7437
gen 7438
mp 87 7431 7439
intro 7440
* 596 5
= 7442 1
* 1 18
* 5 596
= 7445 1
+ 3636 64
+ 6846 6886
= 7448 1
+ 70 64
+ 147 6886
= 7451 3908
spec 66 1 846
spec 65 5 7453
refl 7450
law 7455
subst 7452 64 59 7454 7456
+ 1 6886
= 7448 7458
spec 65 17 7453
refl 7447
law 7461
subst 7459 3636 70 7460 7462
subst 7449 7450 77 7457 7463
* 5 112
+ 6846 59
= 7465 7466
spec 74 1 846
spec 73 17 7468
spec 7467 5 7469
subst 7446 7447 77 7464 7470
* 596 1
* 1 596
= 7472 7473
spec 66 18 846
spec 7474 1 7475
subst 7443 7444 77 7471 7476
gen 7477
gen 7478
gen 7479
mp 81 7441 7480
intro 7481
* 17 6580
* 17 192
+ 69 7484
= 7483 7485
imp 72 7486
all 7487
* 5 1784
+ 59 1774
= 7489 7490
ind 72
* 17 3550
= 7493 1
= 69 1
+ 59 0
+ 69 0
= 7497 367
= 1 1778
refl 1774
law 7500
subst 7499 1774 0 1787 7501
refl 7496
law 7503
subst 7498 0 1774 7502 7504
= 1 7497
add0 59
law 7507
subst 7506 7496 59 7508 7504
subst 7495 7496 7490 7505 7509
= 7493 70
refl 7489
law 7512
subst 7511 1784 1 6308 7513
subst 7494 59 7490 7510 7514
mp 7491 7492 7515
* 111 6594
= 7517 1
* 17 9
s 18
* 111 7520
= 7521 1
+ 68 17
* 111 18
+ 7524 111
= 7525 1
+ 71 17
+ 392 147
+ 7528 111
= 7529 1
+ 70 17
+ 69 7531
+ 147 111
+ 392 7533
= 7534 393
* 111 6
= 1 7536
mulS 17 1
law 7538
refl 7484
law 7540
subst 7537 7484 7531 7539 7541
refl 7532
law 7543
subst 7535 7531 7484 7542 7544
+ 7528 1
+ 392 3908
= 7546 7547
+ 4452 1
+ 459 8
= 7549 7550
all 7551
spec 23 69 846
spec 7552 70 7553
spec 7548 17 7554
subst 7530 7532 7485 7545 7555
= 7525 2724
refl 7523
law 7558
subst 7557 68 71 846 7559
subst 7526 7527 7485 7556 7560
mulS 17 8
law 7562
subst 7522 7523 7485 7561 7563
= 7517 275
addS 5 1
law 7566
refl 7483
law 7568
subst 7565 6580 9 7567 7569
subst 7518 7519 7485 7564 7570
intro 7571
gen 7572
mp 7488 7516 7573
gen 7574
gen 7575
mp 75 7482 7576
intro 7577
* 5 192
* 192 5
= 7579 7580
imp 65 7581
all 7582
= 7432 48
ind 65
= 1774 1
= 1 675
refl 48
law 7588
subst 7587 48 0 2510 7589
subst 7586 0 48 7590 7436
mp 7584 7585 7591
* 17 6
= 7593 1
+ 59 5
+ 69 17
= 7596 1
+ 64 5
* 6 17
= 1 7599
spec 62 1 846
spec 61 5 7601
refl 7580
law 7603
subst 7600 7580 7598 7602 7604
= 7596 42
refl 7595
law 7607
subst 7606 59 64 846 7608
subst 7597 7598 7580 7605 7609
mulS 5 1
law 7611
subst 7594 7595 7580 7610 7612
intro 7613
gen 7614
mp 7583 7592 7615
gen 7616
mp 67 7578 7617
intro 7618
* 6 192
+ 7579 192
= 7620 7621
imp 61 7622
all 7623
+ 7432 0
= 5409 7625
ind 61
= 5413 1
= 1 1775
add0 7432
law 7630
refl 7625
law 7632
subst 7629 7625 7432 7631 7633
= 1 1774
refl 7432
law 7636
subst 7635 7432 0 7436 7637
subst 976 7432 7625 7634 7638
subst 7628 0 7625 7639 5417
mp 7626 7627 7640
* 167 6
= 7642 1
+ 4623 167
= 7644 1
+ 60 6
+ 69 5
+ 7647 167
= 7648 1
+ 60 5
s 7650
+ 7647 17
s 7652
= 7653 1
+ 7595 1
s 7655
+ 7596 5
s 7657
= 7658 1
+ 7595 192
+ 7596 6
= 7661 6582
= 1 7593
refl 7579
law 7664
subst 7663 7579 7595 7612 7665
refl 7660
law 7667
subst 7662 7595 7579 7666 7668
= 1 7661
addS 7595 1
law 7671
subst 7670 7660 7656 7672 7668
subst 7659 7660 7621 7669 7673
= 7653 192
+ 7647 1
+ 367 5
= 7676 7677
+ 4404 1
+ 393 5
= 7679 7680
all 7681
spec 29 59 846
spec 7682 1 7683
spec 7678 5 7684
refl 7651
law 7686
subst 7675 7650 7655 7685 7687
subst 7654 7656 7621 7674 7688
addS 60 5
law 7690
subst 7649 7651 7621 7689 7691
= 7644 6586
subst 7693 58 60 846 5548
subst 7645 7646 7621 7692 7694
mulS 6 1
law 7696
subst 7643 5546 7621 7695 7697
intro 7698
gen 7699
mp 7624 7641 7700
gen 7701
mp 63 7619 7702
intro 7703
* 51 192
= 7705 192
imp 56 7706
all 7707
* 51 0
= 7709 0
ind 56
mul0 51
law 7712
mp 7710 7711 7713
* 51 6
= 7715 1
+ 55 51
+ 6114 51
= 7718 1
+ 55 0
s 7720
+ 6114 0
s 7722
= 7723 1
s 55
s 6114
= 7726 192
refl 7725
law 7728
subst 7727 55 1 846 7729
= 7723 192
add0 55
law 7732
refl 7721
law 7734
subst 7731 7720 55 7733 7735
subst 7724 7725 192 7730 7736
addS 55 0
law 7738
subst 7719 7721 192 7737 7739
mulS 51 1
law 7741
subst 7716 7717 192 7740 7742
intro 7743
gen 7744
mp 7708 7714 7745
mp 57 7704 7746
intro 7747
= 4000 1
+ 7432 1
+ 1774 5
= 7751 1
= 7751 13
refl 7750
law 7754
subst 7753 7432 0 7436 7755
subst 7752 2 1 4406 7756
mulS 1 0
law 7758
subst 7749 7750 1 7757 7759
gen 7760
mp 54 7748 7761
intro 7762
* 0 192
= 7764 0
imp 49 7765
all 7766
* 0 0
= 7768 0
ind 49
mul0 0
law 7771
mp 7769 7770 7772
* 0 6
= 7774 1
+ 48 0
+ 675 0
= 7777 1
add0 48
law 7779
subst 7778 48 0 846 7780
mulS 0 1
law 7782
subst 7775 7776 0 7781 7783
intro 7784
gen 7785
mp 7767 7773 7786
mp 50 7763 7787
intro 7788
= 112 25
imp 7790 1815
= 127 8
imp 7792 1894
all 7793
spec 40 17 846
spec 7794 5 7795
spec 7791 1 7796
= 623 1
spec 14 5 6299
subst 7798 13 8 7799 846
subst 3439 42 8 7800 2727
mp 36 7797 7801
intro 7802
gen 7803
gen 7804
gen 7805
mp 47 7789 7806
intro 7807
+ 17 192
= 7809 6580
imp 7810 37
imp 38 7811
all 7812
= 3550 1784
imp 7814 103
ind 38
subst 7400 1784 1 6308 846
subst 475 3550 1 7817 3556
intro 7818
mp 7815 7816 7819
= 6659 9
inj 25 8
law 7822
+ 111 6
= 7824 1
subst 7825 6580 9 7567 846
= 1 7824
addS 17 1
law 7828
refl 7809
law 7830
subst 7827 7809 6659 7829 7831
subst 6662 7809 9 7826 7832
mp 7821 7823 7833
mp 36 846 7834
intro 7835
intro 7836
gen 7837
mp 7813 7820 7838
gen 7839
gen 7840
mp 41 7808 7841
intro 7842
+ 111 18
= 7844 1
+ 596 5
= 7846 1
+ 3167 1
+ 17 112
= 613 7849
spec 6786 17 6787
spec 7850 1 7851
= 7846 13
refl 19
law 7854
subst 7853 18 3167 3177 7855
subst 7847 7848 31 7852 7856
= 1 7846
+ 596 1
+ 111 25
= 7859 7860
spec 3752 5 3753
spec 7861 1 7862
subst 7858 19 20 7863 7855
subst 7845 19 31 7857 7864
gen 7865
gen 7866
gen 7867
mp 35 7843 7868
intro 7869
+ 17 13
+ 134 17
= 1 7872
spec 3752 1 3753
spec 6785 5 7874
refl 26
law 7876
subst 7873 26 7871 7875 7877
= 7844 112
refl 20
law 7880
subst 7879 8 13 5761 7881
subst 7845 7871 26 7878 7882
subst 7847 20 26 7883 7863
gen 7884
gen 7885
gen 7886
mp 30 7870 7887
intro 7888
+ 18 192
+ 17 6580
= 7890 7891
imp 21 7892
all 7893
+ 8 0
+ 5 1784
= 7895 7896
ind 21
+ 18 0
= 7899 1
= 18 25
= 1 3550
refl 1784
law 7903
subst 7902 1784 1 6308 7904
subst 7901 1 1784 7905 3558
add0 8
law 7907
subst 7900 8 7896 7906 7908
mp 7897 7898 7909
+ 596 6
= 7911 1
s 19
s 7846
= 7914 1
s 20
s 7844
= 7917 1
+ 17 9
+ 111 7520
= 7920 112
= 1 6594
subst 7922 6580 9 7567 6636
refl 7919
law 7924
subst 7921 9 6580 7923 7925
= 1 7920
addS 17 8
law 7928
subst 7927 7919 7916 7929 7925
subst 7918 7919 7891 7926 7930
= 7914 192
refl 7913
law 7933
subst 7932 19 20 846 7934
subst 7915 7916 7891 7931 7935
addS 18 1
law 7937
subst 7912 7913 7891 7936 7938
intro 7939
gen 7940
mp 7894 7910 7941
gen 7942
gen 7943
mp 24 7889 7944
intro 7945
+ 192 5
= 6580 7947
imp 14 7948
all 7949
= 1784 2
ind 14
= 1 5796
refl 2
law 7954
subst 7953 2 1 4406 7955
subst 7398 1 2 7956 6308
mp 7951 7952 7957
= 7520 1
s 13
+ 6 17
= 1 7961
spec 11 1 846
spec 10 5 7963
refl 7947
law 7965
subst 7962 7947 7960 7964 7966
= 7520 192
refl 9
law 7969
subst 7968 8 13 846 7970
subst 7959 7960 7947 7967 7971
subst 6595 9 7947 7972 7567
intro 7973
gen 7974
mp 7950 7958 7975
gen 7976
mp 16 7946 7977
intro 7978
+ 6 192
s 6580
= 7980 7981
imp 10 7982
all 7983
+ 192 0
= 7985 6305
ind 10
+ 6 0
= 7988 1
subst 6535 1 1784 7905 6557
add0 192
law 7991
subst 7989 192 6305 7990 7992
mp 7986 7987 7993
+ 167 6
= 7995 1
s 7
s 6596
= 7998 1
s 9
s 7520
= 8001 192
refl 8000
law 8003
subst 8002 9 6580 7923 8004
= 7998 192
refl 7997
law 8007
subst 8006 7 9 846 8008
subst 7999 8000 7981 8005 8009
addS 6 1
law 8011
subst 7996 7997 7981 8010 8012
intro 8013
gen 8014
mp 7984 7994 8015
gen 8016
mp 12 7979 8017
intro 8018
+ 0 192
= 8020 192
imp 3 8021
all 8022
= 1781 0
ind 3
mp 8024 8025 1783
+ 0 6
= 8027 1
s 2
s 5796
= 8030 192
refl 8029
law 8032
subst 8031 2 1 846 8033
addS 0 1
law 8035
subst 8028 8029 192 8034 8036
intro 8037
gen 8038
mp 8023 8026 8039
mp 4 8019 8040"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0))))) → ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) ∧ (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)))) → False)) :=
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
