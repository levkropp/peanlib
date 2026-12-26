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
v n0
* 0 1
z
s 3
s 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
v n2
= 2 11
imp 12 7
all 13
imp 14 7
= 1 4
imp 15 16
imp 10 17
all 18
* 5 1
+ 20 4
= 0 21
imp 22 7
all 23
imp 24 7
imp 19 25
all 26"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 212
all 236
= 231 6
imp 238 89
all 239
imp 240 89
all 241
s 127
= 7 243
imp 244 89
all 245
imp 246 89
* 243 1
+ 248 5
= 249 17
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
imp 256 89
all 257
imp 258 89
all 259
all 260
= 7 127
imp 262 89
all 263
imp 264 89
+ 69 1
= 266 127
imp 267 89
imp 265 268
imp 269 89
imp 270 89
all 271
imp 272 89
imp 273 89
all 274
imp 275 89
imp 235 276
all 277
all 278
= 17 0
= 5 0
imp 280 281
= 231 127
imp 283 89
all 284
imp 285 89
= 7 142
imp 287 89
all 288
imp 289 89
* 127 17
+ 291 1
= 292 142
imp 293 89
imp 290 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 286 299
imp 300 89
imp 282 301
imp 302 89
imp 270 303
all 304
all 305
all 306
all 307
imp 281 206
= 231 17
imp 310 89
all 311
imp 312 89
imp 313 273
imp 314 89
imp 309 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
all 321
= 1 127
imp 280 323
* 127 1
+ 325 5
= 326 142
imp 327 89
all 328
imp 329 89
imp 330 89
imp 265 331
imp 332 89
imp 286 333
imp 334 89
imp 324 335
imp 336 89
imp 270 337
all 338
all 339
all 340
all 341
= 1 17
imp 281 343
= 7 17
imp 345 89
all 346
imp 347 89
+ 70 5
= 349 127
imp 350 89
all 351
imp 352 89
imp 353 89
imp 348 354
imp 355 89
imp 313 356
imp 357 89
imp 344 358
imp 359 89
imp 360 89
all 361
imp 362 89
all 363
all 364
imp 188 123
all 366
all 367
s 51
= 369 0
= 1 5
imp 370 371
= 231 369
imp 373 89
all 374
imp 375 89
= 7 369
imp 377 89
all 378
imp 379 89
* 369 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 376 389
imp 390 89
imp 372 391
imp 392 89
= 1 51
imp 207 394
imp 393 395
all 396
all 397
+ 1 1
= 5 399
imp 400 89
all 401
imp 402 89
= 381 5
imp 404 89
all 405
imp 406 89
imp 403 407
imp 407 403
imp 409 89
imp 408 410
imp 411 89
all 412
= 8 0
imp 414 89
all 415
imp 416 89
imp 417 206
all 418
= 325 17
imp 420 89
all 421
imp 422 89
= 325 18
imp 424 89
all 425
imp 426 89
= 325 5
imp 428 89
all 429
imp 430 89
imp 427 431
imp 423 432
all 433
all 434
all 435
imp 427 423
imp 431 437
all 438
all 439
all 440
+ 17 163
+ 0 325
= 442 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
= 70 5
imp 451 89
all 452
imp 453 89
imp 450 454
all 455
all 456
* 142 5
+ 127 458
* 142 1
+ 17 460
= 459 461
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
+ 17 458
+ 127 460
= 469 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 468 477
all 478
all 479
all 480
imp 215 348
all 482
all 483
s 142
+ 485 1
v n5
s 487
= 486 488
imp 489 89
all 490
imp 491 89
* 485 5
+ 493 127
= 494 487
* 485 1
+ 496 17
= 497 487
imp 498 219
imp 495 499
imp 492 500
all 501
all 502
all 503
all 504
all 505
all 506
+ 243 1
= 508 487
imp 509 89
all 510
imp 511 89
* 142 127
+ 513 17
= 514 487
imp 515 89
imp 512 516
imp 517 89
= 7 487
imp 519 89
all 520
imp 521 89
+ 458 1
= 523 487
imp 524 89
imp 522 525
imp 526 89
= 127 5
= 17 1
imp 529 89
imp 528 530
imp 531 89
imp 527 532
imp 518 533
all 534
all 535
all 536
all 537
all 538
all 539
imp 337 270
imp 303 541
imp 286 542
all 543
all 544
all 545
all 546
imp 337 267
imp 303 548
all 549
all 550
all 551
all 552
+ 142 325
= 442 554
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 360 561
all 562
all 563
all 564
= 25 69
imp 566 89
all 567
imp 568 89
imp 235 569
all 570
all 571
imp 207 123
imp 454 573
all 574
all 575
+ 17 142
* 487 5
+ 577 578
+ 17 127
* 487 1
+ 580 581
= 579 582
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
+ 142 578
+ 127 581
= 590 591
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 589 598
all 599
all 600
all 601
all 602
imp 598 589
all 604
all 605
all 606
all 607
imp 454 450
all 609
all 610
+ 127 17
+ 612 460
= 459 613
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
imp 620 431
imp 431 620
imp 622 89
imp 621 623
imp 624 89
all 625
all 626
all 627
+ 580 1
= 629 5
imp 630 89
all 631
imp 632 89
imp 201 633
imp 468 634
all 635
all 636
all 637
+ 5 127
= 184 639
imp 640 89
all 641
imp 642 89
imp 643 123
imp 468 644
all 645
all 646
all 647
= 184 127
imp 649 89
all 650
imp 651 89
imp 265 119
imp 652 653
imp 468 654
all 655
all 656
all 657
+ 127 578
+ 17 581
= 659 660
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
= 590 660
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
imp 673 89
imp 667 674
imp 598 675
all 676
all 677
all 678
all 679
+ 17 325
= 442 681
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
all 688
all 689
* 0 5
+ 127 691
+ 17 48
= 692 693
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 119
imp 119 700
imp 702 89
imp 701 703
imp 704 89
all 705
all 706
= 142 0
= 5 127
imp 708 709
= 231 487
imp 711 89
all 712
imp 713 89
= 184 487
imp 715 89
all 716
imp 717 89
+ 581 17
= 719 142
imp 720 89
all 721
imp 722 89
imp 723 89
imp 718 724
imp 725 89
imp 714 726
imp 727 89
imp 710 728
imp 729 89
imp 708 343
+ 581 5
= 732 127
imp 733 89
all 734
imp 735 89
imp 736 89
imp 522 737
imp 738 89
imp 714 739
imp 740 89
imp 731 741
imp 742 89
v n6
* 744 5
+ 487 745
* 744 1
+ 142 747
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 119
imp 119 755
imp 757 89
imp 756 758
imp 759 89
imp 743 760
imp 730 761
all 762
all 763
all 764
all 765
all 766
imp 280 709
+ 325 17
= 769 142
imp 770 89
all 771
imp 772 89
imp 773 89
imp 652 774
imp 775 89
imp 286 776
imp 777 89
imp 768 778
imp 779 89
imp 337 119
imp 780 781
all 782
all 783
all 784
all 785
= 349 0
imp 787 89
all 788
imp 789 89
imp 790 89
imp 348 791
imp 792 89
imp 313 793
imp 794 89
imp 309 795
imp 796 89
imp 797 206
all 798
all 799
= 70 127
imp 801 89
all 802
imp 803 89
imp 206 804
imp 804 206
imp 806 89
imp 805 807
imp 808 89
imp 360 809
all 810
all 811
all 812
+ 142 69
+ 127 70
= 814 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 281 323
= 349 142
imp 824 89
all 825
imp 826 89
imp 827 89
imp 348 828
imp 829 89
imp 313 830
imp 831 89
imp 823 832
imp 833 89
imp 834 343
all 835
imp 201 836
imp 822 837
all 838
all 839
all 840
imp 393 206
all 842
imp 403 843
imp 843 403
imp 845 89
imp 844 846
imp 847 89
all 848
imp 403 89
imp 393 394
all 851
imp 850 852
imp 852 850
imp 854 89
imp 853 855
imp 856 89
all 857
* 369 5
+ 859 51
= 381 860
imp 861 89
all 862
all 863
imp 863 89
imp 865 89
all 866
= 860 399
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
+ 381 51
= 5 874
imp 875 89
all 876
imp 877 89
imp 850 878
imp 878 850
imp 880 89
imp 879 881
imp 882 89
all 883
= 59 127
imp 885 89
all 886
imp 887 89
= 59 17
imp 889 89
all 890
imp 891 89
imp 892 394
imp 888 893
all 894
imp 888 394
imp 892 896
all 897
imp 895 898
all 899
all 900
= 48 5
imp 902 89
all 903
imp 904 89
imp 905 206
all 906
imp 892 119
imp 454 908
all 909
all 910
= 59 51
imp 912 89
all 913
imp 914 89
imp 915 394
all 916
= 325 69
imp 918 89
all 919
imp 920 89
imp 423 921
all 922
all 923
all 924
+ 291 51
= 59 926
imp 927 89
all 928
imp 929 89
imp 930 893
all 931
all 932
all 933
= 59 369
imp 935 89
all 936
imp 937 89
imp 938 893
all 939
imp 940 878
imp 878 940
imp 942 89
imp 941 943
imp 944 89
all 945
hyp
spec 945 1 947
mp 941 947 947
intro 949
intro 950
mp 944 948 951
intro 952
dne 953
mp 940 954 947
intro 955
gen 956
intro 957
spec 883 1 947
mp 879 947 947
intro 960
intro 961
mp 882 959 962
intro 963
dne 964
= 51 369
+ 369 1
= 967 369
imp 968 89
all 969
imp 970 89
= 967 5
imp 972 89
all 973
imp 974 89
= 51 1
imp 976 89
imp 975 977
spec 204 51 947
spec 978 369 979
+ 369 0
= 981 369
spec 969 0 947
= 981 1
+ 51 51
= 1 369
= 1 985
= 985 1
+ 51 0
s 989
= 990 208
add0 51
law 992
refl 990
law 994
subst 991 989 51 993 995
addS 51 0
law 997
subst 988 990 369 996 998
refl 985
law 1000
subst 987 985 369 999 1001
refl 369
law 1003
subst 986 369 985 1002 1004
+ 985 0
add0 985
law 1007
+ 1 0
= 981 1009
refl 981
law 1011
subst 1010 369 985 1002 1012
subst 984 1006 985 1008 1013
subst 984 985 369 1005 1014
mp 982 983 1015
intro 1016
mp 971 980 1017
= 381 369
imp 1019 89
all 1020
imp 1021 89
spec 939 369 947
spec 92 369 947
mp 1022 1023 1024
spec 412 1 947
mp 408 947 947
intro 1027
intro 1028
mp 411 1026 1029
intro 1030
dne 1031
mp 403 1032 947
mp 407 1025 1033
subst 986 369 51 1034 1004
mp 966 1018 1035
intro 1036
mp 850 965 1037
intro 1038
mp 941 947 1039
imp 938 896
all 1041
* 1 369
+ 1043 51
* 5 369
+ 1045 51
= 1046 1
refl 5
law 1048
subst 343 5 874 947 1049
+ 51 399
= 1 860
= 860 1
+ 399 51
+ 5 5
+ 1055 51
= 1056 1
+ 1 231
+ 5 231
+ 51 8
= 1059 1060
spec 34 1 947
spec 33 51 1062
spec 1061 1 1063
+ 1 51
+ 1 1065
+ 5 51
+ 5 1067
= 1068 8
spec 15 1 947
spec 14 51 1070
refl 1066
law 1072
subst 1069 1065 231 1071 1073
+ 1055 1
+ 5 8
= 1075 1076
spec 23 1 947
spec 22 1 1078
spec 1077 51 1079
subst 1057 1066 1058 1074 1080
subst 1057 1058 1051 1064 1081
= 860 1065
= 859 1
* 985 1
* 985 5
= 1086 1
+ 55 55
* 51 5
+ 1089 1089
= 1090 1
+ 1 55
+ 5 1089
= 1093 8
spec 56 1 947
refl 1092
law 1096
subst 1094 55 1 1095 1097
+ 1 1089
= 1090 1099
refl 1088
law 1101
subst 1100 55 1 1095 1102
subst 1091 1092 399 1098 1103
= 1085 1088
+ 51 5
* 1106 1
+ 55 59
= 1107 1108
all 1109
spec 80 51 947
spec 1110 51 1111
spec 1105 1 1112
subst 1087 1088 399 1104 1113
= 859 64
refl 381
law 1116
subst 1115 369 985 1002 1117
subst 1084 1085 399 1114 1118
refl 874
law 1120
subst 1083 381 399 1119 1121
subst 1053 1054 1051 1082 1122
subst 1052 874 1051 1123 1121
= 1046 1065
= 1045 1
* 1 985
* 5 985
= 1128 1
+ 52 52
* 5 51
+ 1131 1131
= 1132 1
+ 1 52
+ 5 1131
= 1135 8
spec 53 1 947
refl 1134
law 1138
subst 1136 52 1 1137 1139
+ 1 1131
= 1132 1141
refl 1130
law 1143
subst 1142 52 1 1137 1144
subst 1133 1134 399 1140 1145
* 5 231
+ 1131 59
= 1147 1148
spec 74 1 947
spec 73 51 1150
spec 1149 51 1151
subst 1129 1130 399 1146 1152
= 1045 59
refl 1043
law 1155
subst 1154 369 985 1002 1156
subst 1126 1127 399 1153 1157
refl 1044
law 1159
subst 1125 1043 399 1158 1160
subst 1047 1054 1051 1082 1161
subst 1047 1051 874 1124 1162
subst 1047 874 5 1050 1163
* 17 369
+ 1165 51
= 59 1166
imp 1167 89
all 1168
imp 1169 89
imp 938 394
imp 1170 1171
all 1172
* 127 369
+ 1174 51
= 59 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 893
all 1180
imp 1179 394
imp 892 1182
all 1183
imp 1181 1184
spec 900 1044 947
spec 1185 369 1186
spec 933 1 947
spec 932 369 1188
mp 1173 1187 1189
subst 940 1044 5 1164 1190
mp 1042 947 1191
intro 1192
gen 1193
mp 877 947 1194
intro 1195
dne 1196
intro 1197
mp 942 1040 1198
intro 1199
gen 1200
mp 946 958 1201
intro 1202
spec 916 1 947
= 59 291
imp 1205 89
all 1206
imp 1207 89
= 70 513
imp 1209 89
all 1210
imp 1211 89
+ 513 5
= 70 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 454
imp 1212 1218
spec 435 1 947
spec 434 69 1220
spec 1219 51 1221
* 5 17
= 1 291
* 1 127
= 325 1225
spec 66 17 947
spec 1226 5 1227
refl 69
law 1229
subst 1224 69 1223 1228 1230
= 70 163
imp 1232 89
all 1233
imp 1234 89
imp 804 1235
spec 924 1 947
spec 923 5 1237
spec 1236 17 1238
mp 892 1239 947
subst 454 1223 69 1231 1240
mp 1208 1222 1241
mp 930 1242 947
mp 915 1204 1243
intro 1244
intro 1245
gen 1246
gen 1247
gen 1248
mp 934 1203 1249
intro 1250
= 460 291
imp 1252 89
all 1253
imp 1254 89
* 127 64
= 1256 69
spec 1253 64 947
* 142 1223
= 1259 1
* 325 5
* 458 17
* 1 17
= 1262 1263
refl 1261
law 1265
subst 1264 325 17 947 1266
= 1 1262
* 458 1
* 142 59
= 1269 1270
* 578 1
* 487 59
= 1272 1273
all 1274
spec 86 127 947
spec 1275 1 1276
spec 1271 5 1277
subst 1268 1261 1256 1278 1266
subst 1260 1261 69 1267 1279
mp 1257 1258 1280
intro 1281
mp 1255 947 1282
intro 1283
gen 1284
mp 422 947 1285
intro 1286
dne 1287
intro 1288
gen 1289
gen 1290
gen 1291
mp 925 1251 1292
intro 1293
spec 910 1 947
spec 909 51 1295
mp 915 1296 947
spec 97 1 947
mp 97 1297 1298
intro 1299
gen 1300
mp 917 1294 1301
intro 1302
imp 281 89
= 8 127
imp 1305 89
all 1306
imp 1307 89
imp 1308 529
imp 136 1309
spec 229 5 947
spec 1310 1 1311
imp 207 136
imp 431 1313
spec 575 5 947
spec 1314 1 1315
mp 454 1316 947
mp 207 1317 947
mp 123 1312 1318
spec 575 1 947
spec 574 5 1320
mp 892 1321 947
mp 1304 1322 947
mp 219 1319 1323
mp 119 947 1324
intro 1325
subst 343 5 0 947 1049
subst 119 0 5 1327 947
intro 1328
= 48 17
imp 1330 89
all 1331
imp 1332 89
spec 906 5 947
subst 888 1 0 947 947
mp 1333 1334 1335
mp 281 1329 1336
refl 1
law 1338
subst 371 1 5 1337 1339
mp 119 947 1340
intro 1341
mp 207 1326 1342
intro 1343
dne 1344
mp 119 947 1345
intro 1346
subst 371 1 0 947 1339
subst 529 0 1 1348 947
intro 1349
spec 906 1 947
subst 892 5 0 947 947
mp 905 1351 1352
mp 206 1350 1353
mp 119 947 1354
intro 1355
mp 1304 1347 1356
intro 1357
dne 1358
intro 1359
intro 1360
gen 1361
gen 1362
mp 911 1303 1363
intro 1364
spec 49 1 947
= 1 691
refl 48
law 1368
subst 1367 48 5 947 1369
subst 529 48 0 1366 1370
mp 281 947 1371
intro 1372
gen 1373
mp 904 947 1374
intro 1375
dne 1376
intro 1377
gen 1378
mp 907 1365 1379
intro 1380
= 59 142
imp 1382 89
all 1383
imp 1384 89
imp 1385 896
spec 1386 1 947
mp 888 1387 947
mp 892 1388 947
intro 1389
intro 1390
gen 1391
intro 1392
gen 1393
gen 1394
mp 901 1381 1395
intro 1396
imp 370 206
+ 859 1
= 1399 17
imp 1400 89
imp 380 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 376 1406
imp 1407 89
imp 1398 1408
imp 1409 89
imp 1410 89
all 1411
spec 321 1 947
spec 320 369 1413
= 17 874
imp 1415 89
all 1416
imp 1417 89
imp 370 343
= 382 127
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 380 1424
imp 1425 89
imp 376 1426
imp 1427 89
imp 1419 1428
imp 1429 89
imp 1430 89
all 1431
imp 834 89
all 1433
imp 1434 89
spec 364 5 947
spec 1435 369 1436
= 127 874
imp 1438 89
all 1439
imp 1440 89
= 17 860
spec 1439 5 947
* 369 17
+ 1444 51
= 1 1445
= 1445 1
imp 370 281
+ 1444 1
= 1449 127
imp 1450 89
imp 380 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 376 1456
imp 1457 89
imp 1448 1458
imp 1459 89
imp 370 280
* 369 127
+ 1462 1
= 1463 142
imp 1464 89
imp 380 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 376 1470
imp 1471 89
imp 1461 1472
imp 1473 89
imp 370 323
= 382 142
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 380 1480
imp 1481 89
imp 376 1482
imp 1483 89
imp 1475 1484
imp 1485 89
imp 1486 1450
imp 1474 1487
= 1449 487
imp 1489 89
imp 380 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 376 1495
imp 1496 89
imp 1448 1497
imp 1498 89
= 1 142
imp 370 1500
= 382 487
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 380 1506
imp 1507 89
imp 376 1508
imp 1509 89
imp 1501 1510
imp 1511 89
= 1399 142
imp 1512 1513
imp 1499 1514
all 1515
= 292 744
imp 1517 89
imp 290 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 286 1523
imp 1524 89
imp 282 1525
imp 1526 89
= 1 487
imp 280 1528
= 326 744
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 265 1534
imp 1535 89
imp 286 1536
imp 1537 89
imp 1529 1538
imp 1539 89
= 266 487
imp 1540 1541
imp 1527 1542
all 1543
all 1544
spec 552 17 947
spec 1545 369 1546
spec 1516 5 1547
spec 1488 1 1548
mp 1460 1549 947
mp 1430 1550 947
= 1445 1449
imp 1486 394
= 127 399
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1553
imp 1558 1559
imp 1559 1558
imp 1561 89
imp 1560 1562
spec 857 17 947
mp 1560 947 947
intro 1565
intro 1566
mp 1563 1564 1567
intro 1568
dne 1569
mp 1558 1570 947
spec 1553 1 1571
mp 1430 1572 947
subst 371 1 51 1573 1339
refl 860
law 1575
subst 1552 51 1 1574 1576
subst 1447 1399 17 1551 1577
subst 1446 860 17 1578 1576
mp 1442 1443 1579
intro 1580
mp 1441 947 1581
intro 1582
gen 1583
mp 1432 1437 1584
intro 1585
dne 1586
mp 1418 947 1587
intro 1588
gen 1589
mp 1412 1414 1590
intro 1591
dne 1592
intro 1593
mp 879 947 1594
= 17 399
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
spec 872 1 947
subst 850 874 5 1050 1601
mp 1600 947 1602
intro 1603
gen 1604
mp 877 947 1605
intro 1606
dne 1607
intro 1608
mp 880 1595 1609
intro 1610
gen 1611
mp 884 1397 1612
intro 1613
spec 866 1 947
imp 871 865
imp 865 871
imp 1617 89
imp 1616 1618
spec 412 874 947
mp 1616 947 947
intro 1621
intro 1622
mp 1619 1620 1623
intro 1624
dne 1625
mp 871 1626 947
mp 865 1615 1627
intro 1628
gen 1629
mp 873 1614 1630
intro 1631
= 381 1445
imp 1633 89
spec 863 5 947
spec 1634 1 1635
mp 861 1636 947
mp 89 947 1637
intro 1638
gen 1639
mp 863 947 1640
intro 1641
dne 1642
intro 1643
gen 1644
mp 867 1632 1645
intro 1646
imp 219 89
s 1445
+ 1649 1
= 1650 1445
imp 1651 89
all 1652
imp 1653 89
spec 196 860 947
+ 1445 1
= 1656 1445
imp 1657 89
all 1658
imp 1659 89
+ 1462 51
s 1661
+ 1662 1
= 1663 1661
imp 1664 89
all 1665
imp 1666 89
+ 1661 1
= 1668 5
imp 1669 89
all 1670
imp 1671 89
= 1663 5
imp 1673 89
all 1674
imp 1675 89
imp 1672 1676
imp 1667 1677
* 369 142
+ 1679 51
s 1680
+ 1681 1
= 1682 17
imp 1683 89
all 1684
imp 1685 89
= 1682 5
imp 1687 89
all 1688
imp 1689 89
imp 123 1690
imp 1686 1691
all 1692
s 860
spec 140 1694 947
spec 1693 860 1695
spec 1678 860 1696
* 369 183
+ 1698 1
= 1699 1445
imp 1700 89
all 1701
imp 1702 89
= 1650 1698
imp 1704 89
all 1705
imp 1706 89
* 369 243
= 1663 1708
imp 1709 89
all 1710
imp 1711 89
+ 1708 1
= 1713 5
imp 1714 89
all 1715
imp 1716 89
imp 1717 1676
imp 1712 1718
* 369 6
spec 1693 1720 1695
spec 1719 860 1721
= 1694 1720
= 1649 1
imp 1724 1676
spec 125 1694 947
spec 1725 1720 1726
+ 51 1055
+ 51 1728
= 1 1698
= 1698 1
* 985 1106
+ 51 17
* 985 1733
= 1734 1
+ 1106 1106
+ 1733 1733
= 1737 1
+ 5 1106
+ 51 1739
+ 17 1733
+ 51 1741
= 1742 231
+ 17 231
+ 51 25
= 1744 1745
+ 127 8
+ 5 128
= 1747 1748
all 1749
spec 34 5 947
spec 1750 51 1751
spec 1746 5 1752
refl 1740
law 1754
subst 1743 1739 1728 1753 1755
+ 1733 1
= 1757 1745
+ 1106 1
= 1759 1060
all 1760
spec 23 51 947
spec 1761 5 1762
spec 1758 1106 1763
subst 1738 1740 1729 1756 1764
* 51 1106
+ 1766 1766
* 51 1733
+ 1768 1768
= 1769 1
+ 1106 1766
+ 1733 1768
= 1772 1757
= 1768 1
* 51 51
+ 1775 1089
* 51 17
+ 1775 1777
= 1778 1
+ 51 1089
+ 51 1777
= 1781 231
spec 56 5 947
refl 1780
law 1784
subst 1782 1089 5 1783 1785
+ 1 1777
= 1778 1787
spec 56 51 947
refl 1776
law 1790
subst 1788 1775 51 1789 1791
subst 1779 1780 1106 1786 1792
* 51 231
+ 1775 55
= 1794 1795
* 51 8
+ 1089 55
= 1797 1798
all 1799
spec 74 51 947
spec 1800 51 1801
spec 1796 5 1802
subst 1774 1776 1106 1793 1803
refl 1771
law 1805
subst 1773 1766 1106 1804 1806
+ 1 1768
= 1769 1808
refl 1767
law 1810
subst 1809 1766 1106 1804 1811
subst 1770 1771 1736 1807 1812
spec 1105 1106 1112
subst 1735 1767 1736 1813 1814
subst 1735 1736 1729 1765 1815
* 985 6
* 985 183
= 1818 1085
= 183 1
= 25 42
spec 15 5 947
spec 1821 51 1822
+ 17 51
= 1 1824
= 1824 1
+ 5 0
s 1827
+ 17 0
s 1829
= 1830 208
add0 5
law 1832
refl 1828
law 1834
subst 1831 1827 5 1833 1835
addS 5 0
law 1837
subst 1826 1828 6 1836 1838
refl 1067
law 1840
subst 1825 1067 6 1839 1841
subst 1820 1067 1106 1823 1842
refl 1817
law 1844
subst 1819 6 1106 1843 1845
* 1 183
= 1698 1847
refl 1720
law 1849
subst 1848 369 985 1002 1850
subst 1731 1817 1732 1846 1851
subst 1731 1732 1729 1816 1852
subst 1730 1720 1729 1853 1850
+ 1728 51
+ 17 17
+ 51 1856
+ 1857 51
= 1858 1
+ 51 1056
+ 1856 51
+ 51 1861
= 1862 231
= 1861 1
+ 17 1824
= 1865 25
refl 1068
law 1867
subst 1866 1067 1106 1823 1868
+ 1856 1
+ 17 25
= 1870 1871
= 174 1747
all 1873
spec 23 5 947
spec 1874 5 1875
spec 1872 51 1876
subst 1864 1068 1739 1869 1877
subst 1864 1739 1728 1753 1878
refl 1860
law 1880
subst 1863 1056 1728 1879 1881
+ 1857 1
+ 51 1870
= 1883 1884
spec 1761 1055 1762
spec 1885 51 1886
subst 1859 1860 1729 1882 1887
s 1728
= 1 1858
+ 1728 0
s 1891
+ 1857 0
s 1893
= 1894 208
add0 1728
law 1896
refl 1892
law 1898
subst 1895 1891 1728 1897 1899
addS 1728 0
law 1901
subst 1859 1892 1889 1900 1902
refl 1855
law 1904
subst 1890 1855 1889 1903 1905
= 1649 208
= 1445 1065
= 1444 1
* 985 17
= 1910 1
+ 1777 1777
= 1912 1
+ 17 1777
= 1914 25
refl 1093
law 1916
subst 1915 1089 5 1783 1917
= 1912 1787
refl 1090
law 1920
subst 1919 1089 5 1783 1921
subst 1913 1093 1055 1918 1922
spec 1105 5 1112
subst 1911 1090 1055 1923 1924
= 1444 1263
refl 859
law 1927
subst 1926 369 985 1002 1928
subst 1909 1086 1055 1925 1929
subst 1908 859 1055 1930 1576
subst 1447 1056 1728 1879 1931
refl 1694
law 1933
subst 1907 860 1728 1932 1934
subst 1724 1889 1855 1906 1935
subst 1724 1855 1729 1888 1936
subst 1724 1729 1720 1854 1937
mp 1723 1727 1938
mp 1707 1722 1939
= 1399 1445
imp 1941 89
all 1942
imp 1943 89
= 1699 859
imp 1945 89
all 1946
imp 1947 89
= 1713 1444
imp 1949 89
all 1950
imp 1951 89
= 1449 5
imp 1953 89
all 1954
imp 1955 89
imp 1956 1717
imp 1952 1957
* 369 485
+ 1959 1
= 1960 17
imp 1961 89
all 1962
imp 1963 89
= 1960 5
imp 1965 89
all 1966
imp 1967 89
imp 123 1968
imp 1964 1969
all 1970
spec 140 1720 947
spec 1971 381 1972
spec 1958 860 1973
= 508 5
imp 1975 89
all 1976
imp 1977 89
= 1713 859
imp 1979 89
all 1980
imp 1981 89
imp 1978 1982
imp 971 1983
= 1449 859
imp 1985 89
all 1986
imp 1987 89
imp 123 1988
imp 971 1989
all 1990
= 967 127
imp 1992 89
all 1993
imp 1994 89
= 1449 163
imp 1996 89
all 1997
imp 1998 89
imp 123 1999
imp 1995 2000
all 2001
all 2002
spec 172 369 947
spec 2003 369 2004
spec 1991 6 2005
spec 1984 1 2006
spec 107 369 947
mp 971 2007 2008
spec 483 1 947
spec 482 5 2010
mp 1648 2011 947
mp 201 2009 2012
mp 1948 1974 2013
imp 1084 1956
spec 125 381 947
spec 2015 860 2016
mp 861 2017 947
mp 1944 2014 2018
mp 1703 1940 2019
mp 1654 1697 2020
spec 107 860 947
mp 1660 2021 2022
mp 1654 1655 2023
mp 89 947 2024
intro 2025
s 1444
+ 2027 1
= 2028 1444
imp 2029 89
all 2030
imp 2031 89
spec 196 859 947
= 1449 1444
imp 2034 89
all 2035
imp 2036 89
s 1462
+ 2038 1
= 2039 1462
imp 2040 89
all 2041
imp 2042 89
= 1463 5
imp 2044 89
all 2045
imp 2046 89
= 2039 5
imp 2048 89
all 2049
imp 2050 89
imp 2047 2051
imp 2043 2052
s 1679
+ 2054 1
= 2055 17
imp 2056 89
all 2057
imp 2058 89
= 2055 5
imp 2060 89
all 2061
imp 2062 89
imp 123 2063
imp 2059 2064
all 2065
s 859
spec 140 2067 947
spec 2066 859 2068
spec 2053 859 2069
= 1399 1444
imp 2071 89
all 2072
imp 2073 89
= 2028 859
imp 2075 89
all 2076
imp 2077 89
= 2039 1444
imp 2079 89
all 2080
imp 2081 89
imp 1956 2051
imp 2082 2083
spec 2066 381 2068
spec 2084 859 2085
= 2067 381
= 2027 1
imp 2088 2051
spec 125 2067 947
spec 2089 381 2090
= 1 859
subst 2092 381 860 947 1117
subst 1446 860 1728 1932 1576
s 1055
= 1 1861
+ 1055 0
s 2097
+ 1856 0
s 2099
= 2100 208
add0 1055
law 2102
refl 2098
law 2104
subst 2101 2097 1055 2103 2105
addS 1055 0
law 2107
subst 1864 2098 2095 2106 2108
refl 1056
law 2110
subst 2096 1056 2095 2109 2111
= 2027 208
refl 2067
law 2114
subst 2113 859 1055 1930 2115
subst 2088 2095 1056 2112 2116
subst 2088 1056 1728 1879 2117
subst 2088 1728 860 2094 2118
subst 2088 860 381 2093 2119
mp 2087 2091 2120
mp 2078 2086 2121
spec 1991 1 2005
spec 1990 5 2123
mp 971 2124 2008
mp 219 2125 947
mp 2074 2122 2126
mp 2032 2070 2127
spec 107 859 947
mp 2037 2128 2129
mp 2032 2033 2130
mp 89 947 2131
intro 2132
mp 1648 2026 2133
intro 2134
dne 2135
intro 2136
gen 2137
gen 2138
mp 864 1647 2139
intro 2140
imp 1430 395
spec 397 5 947
spec 2142 1 2143
mp 393 2144 947
= 381 17
imp 2146 89
all 2147
imp 2148 89
imp 1599 2149
imp 2149 1599
imp 2151 89
imp 2150 2152
spec 412 5 947
mp 2151 947 947
intro 2155
intro 2156
mp 2153 2154 2157
intro 2158
dne 2159
imp 206 2149
imp 2149 206
imp 2162 89
imp 2161 2163
= 381 127
imp 2165 89
all 2166
imp 2167 89
imp 206 2168
imp 2168 206
imp 2170 89
imp 2169 2171
imp 2172 89
imp 1430 2173
= 70 142
imp 2175 89
all 2176
imp 2177 89
imp 206 2178
imp 2178 206
imp 2180 89
imp 2179 2181
imp 2182 89
imp 834 2183
all 2184
spec 812 5 947
spec 2185 369 2186
spec 2174 1 2187
mp 393 2188 947
mp 2161 947 947
intro 2190
intro 2191
mp 2164 2189 2192
intro 2193
dne 2194
mp 206 2195 947
mp 2149 2160 2196
mp 1599 947 2197
intro 2198
mp 207 2145 2199
intro 2200
gen 2201
intro 2202
mp 853 947 2203
imp 393 89
all 2205
spec 364 1 947
spec 363 369 2207
= 0 51
= 231 51
imp 2210 89
all 2211
imp 2212 89
= 0 1
imp 2214 89
imp 235 2215
spec 204 0 947
spec 2216 51 2217
spec 241 0 947
mp 2213 2218 2219
imp 1430 394
spec 2221 1 947
mp 393 2222 947
imp 1430 206
all 2224
imp 1599 2225
imp 2225 1599
imp 2227 89
imp 2226 2228
spec 848 5 947
mp 2226 947 947
intro 2231
intro 2232
mp 2229 2230 2233
intro 2234
dne 2235
mp 1599 2236 947
spec 2224 1 2237
mp 393 2238 947
subst 371 1 0 2239 1339
subst 2214 1 51 2223 2240
mp 2209 2220 2241
mp 89 947 2242
intro 2243
gen 2244
mp 2206 2208 2245
intro 2246
dne 2247
intro 2248
intro 2249
mp 854 2204 2250
intro 2251
gen 2252
mp 858 2141 2253
intro 2254
+ 17 859
+ 0 381
= 2256 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
+ 127 69
+ 0 70
= 2265 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 360 206
all 2274
imp 235 2275
imp 2273 2276
spec 840 1 947
spec 839 0 2278
spec 2277 369 2279
imp 407 2264
spec 610 369 947
spec 2281 1 2282
mp 407 2283 1033
mp 2264 2280 2284
= 985 369
spec 374 51 947
mp 2286 2287 1005
intro 2288
mp 376 2285 2289
intro 2290
mp 844 947 2291
mp 409 947 947
intro 2293
intro 2294
mp 411 1026 2295
intro 2296
dne 2297
imp 2264 407
spec 456 369 947
spec 2299 1 2300
+ 127 859
= 2302 2257
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
+ 142 859
+ 17 381
= 2310 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
spec 2224 1 947
mp 393 2319 947
+ 127 381
= 2256 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
= 2302 2311
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 2328
all 2336
spec 480 369 947
spec 2337 1 2338
spec 2336 5 2339
+ 142 381
= 2256 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 1430 2348
+ 487 325
= 442 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 834 2357
all 2358
spec 564 5 947
spec 2359 369 2360
spec 2349 1 2361
mp 393 2362 947
mp 2328 2340 2363
subst 2318 1 0 2320 2364
mp 2309 947 2365
intro 2366
gen 2367
mp 2206 2208 2368
intro 2369
dne 2370
mp 2264 2301 2371
mp 407 2298 2372
intro 2373
mp 845 2292 2374
intro 2375
gen 2376
mp 849 2255 2377
intro 2378
= 508 17
imp 2380 89
all 2381
imp 2382 89
= 184 142
imp 2384 89
all 2385
imp 2386 89
imp 290 119
imp 2387 2388
imp 667 2389
all 2390
spec 657 5 947
spec 2391 1 2392
spec 655 17 2393
+ 487 163
= 2395 554
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
+ 744 460
= 459 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
+ 744 458
= 2411 461
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 468
imp 2410 2419
+ 142 745
+ 127 747
= 2421 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
+ 127 745
+ 17 747
= 2430 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
= 2421 2431
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2438 2445
imp 2429 2446
all 2447
all 2448
spec 679 5 947
spec 2449 1 2450
spec 677 127 2451
spec 2420 17 2452
imp 280 1500
= 326 487
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 265 2459
imp 2460 89
imp 286 2461
imp 2462 89
imp 2454 2463
imp 2464 89
= 469 2403
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2465 2472
imp 281 1528
= 349 744
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 348 2479
imp 2480 89
imp 313 2481
imp 2482 89
imp 2474 2483
imp 2484 89
v n7
+ 2486 325
= 442 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2485 2494
all 2495
spec 564 127 947
spec 2496 5 2497
spec 2473 1 2498
mp 834 2499 947
mp 2357 2453 2500
mp 2402 2501 947
mp 561 2394 2502
mp 831 947 947
intro 2504
intro 2505
mp 833 947 2506
intro 2507
dne 2508
= 231 243
imp 2510 89
all 2511
imp 2512 89
= 231 485
imp 2514 89
all 2515
imp 2516 89
= 486 5
imp 2518 89
all 2519
imp 2520 89
imp 2521 235
imp 2517 2522
imp 123 235
imp 313 2524
all 2525
spec 140 51 947
spec 2526 183 2527
spec 2523 5 2528
= 2 127
imp 2530 89
all 2531
imp 2532 89
imp 112 241
spec 190 0 947
spec 2534 17 2535
spec 112 17 947
mp 2533 2536 2537
mp 2513 2529 2538
mp 2383 2539 947
mp 313 2509 2540
mp 348 947 947
intro 2542
intro 2543
mp 829 2541 2544
intro 2545
dne 2546
mp 348 2503 2547
mp 2383 2548 947
intro 2549
gen 2550
intro 2551
intro 2552
gen 2553
gen 2554
gen 2555
mp 841 2379 2556
intro 2557
+ 142 163
= 2559 443
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
+ 0 460
= 469 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 431
spec 456 5 947
spec 2575 17 2576
+ 487 458
= 2578 461
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
+ 17 578
= 2586 591
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 667 2593
all 2594
spec 480 5 947
spec 2595 1 2596
spec 478 17 2597
+ 487 460
= 469 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 337 2606
imp 281 1500
= 349 487
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 348 2613
imp 2614 89
imp 313 2615
imp 2616 89
imp 2608 2617
imp 2618 89
+ 744 325
= 442 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2619 2627
all 2628
spec 564 17 947
spec 2629 5 2630
spec 2607 1 2631
mp 360 2632 947
mp 561 2598 2633
subst 2585 1 0 947 2634
mp 2566 2577 2635
intro 2636
mp 805 947 2637
imp 280 206
= 326 0
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 265 2644
imp 2645 89
imp 286 2646
imp 2647 89
imp 2639 2648
imp 2649 89
imp 2650 89
all 2651
imp 797 89
all 2653
imp 2654 89
spec 364 0 947
spec 2655 5 2656
= 127 0
imp 2658 206
= 231 142
imp 2660 89
all 2661
imp 2662 89
+ 460 5
= 2664 0
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 290 2669
imp 2670 89
imp 2663 2671
imp 2672 89
imp 2659 2673
imp 2674 89
imp 2675 206
spec 799 17 947
spec 2676 1 2677
mp 2650 2678 947
= 2578 2567
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 119
imp 119 2686
imp 2688 89
imp 2687 2689
= 17 142
imp 2658 2691
= 508 142
imp 2693 89
all 2694
imp 2695 89
+ 460 127
= 2697 487
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2663 2704
imp 2705 89
imp 2692 2706
imp 2707 89
+ 744 578
+ 0 581
= 2709 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 529
imp 529 2717
imp 2719 89
imp 2718 2720
imp 2721 89
imp 2675 2722
imp 2708 2723
= 5 487
imp 708 2725
= 719 744
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 718 2731
imp 2732 89
imp 714 2733
imp 2734 89
imp 2726 2735
imp 2736 89
imp 708 206
= 732 0
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 522 2743
imp 2744 89
imp 714 2745
imp 2746 89
imp 2738 2747
imp 2748 89
+ 2486 745
+ 0 747
= 2750 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 119
imp 119 2758
imp 2760 89
imp 2759 2761
imp 2762 89
imp 2749 2763
imp 2737 2764
all 2765
= 487 0
= 5 744
imp 2767 2768
= 231 744
imp 2770 89
all 2771
imp 2772 89
= 184 744
imp 2774 89
all 2775
imp 2776 89
+ 747 17
= 2778 2486
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
imp 2773 2785
imp 2786 89
imp 2769 2787
imp 2788 89
imp 2767 343
= 7 744
imp 2791 89
all 2792
imp 2793 89
+ 747 5
= 2795 127
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 2773 2802
imp 2803 89
imp 2790 2804
imp 2805 89
v n8
* 2486 5
+ 2807 2808
* 2486 1
+ 142 2810
= 2809 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 119
imp 119 2818
imp 2820 89
imp 2819 2821
imp 2822 89
imp 2806 2823
imp 2789 2824
all 2825
all 2826
= 744 0
imp 2828 709
= 231 2486
imp 2830 89
all 2831
imp 2832 89
= 184 2486
imp 2834 89
all 2835
imp 2836 89
+ 2810 17
= 2838 142
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2833 2845
imp 2846 89
imp 2829 2847
imp 2848 89
imp 2828 343
= 7 2486
imp 2851 89
all 2852
imp 2853 89
+ 2810 5
= 2855 127
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2854 2860
imp 2861 89
imp 2833 2862
imp 2863 89
imp 2850 2864
imp 2865 89
* 2807 5
+ 487 2867
* 2807 1
+ 142 2869
= 2868 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 119
imp 119 2877
imp 2879 89
imp 2878 2880
imp 2881 89
imp 2866 2882
imp 2849 2883
all 2884
all 2885
all 2886
spec 766 17 947
spec 2887 127 2888
spec 2827 0 2889
spec 2766 5 2890
spec 2724 1 2891
mp 780 2892 947
mp 2650 2893 947
mp 2687 947 947
intro 2895
intro 2896
mp 2690 2894 2897
intro 2898
dne 2899
= 325 142
imp 2901 89
all 2902
imp 2903 89
= 460 5
imp 2905 89
all 2906
imp 2907 89
= 2586 2710
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2908 2915
spec 610 17 947
spec 2916 127 2917
mp 2904 2918 947
mp 2686 2900 2919
subst 529 1 0 2679 2920
mp 281 947 2921
intro 2922
gen 2923
mp 2652 2657 2924
intro 2925
dne 2926
intro 2927
mp 806 2638 2928
intro 2929
intro 2930
gen 2931
gen 2932
gen 2933
mp 813 2558 2934
intro 2935
= 0 0
imp 281 2937
+ 70 0
= 2939 0
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 313 2944
imp 2945 89
imp 313 2946
imp 2947 89
imp 2938 2948
imp 2949 89
= 769 0
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 652 2955
imp 2956 89
imp 286 2957
imp 2958 89
imp 282 2959
imp 2960 89
imp 2650 119
imp 2961 2962
imp 2658 281
+ 460 17
= 2965 0
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2387 2970
imp 2971 89
imp 2663 2972
imp 2973 89
imp 2964 2974
imp 2975 89
imp 2675 119
imp 2976 2977
all 2978
all 2963
all 2980
spec 785 0 947
spec 2981 5 2982
spec 2979 1 2983
spec 2963 0 2984
mp 797 2985 947
refl 0
law 2987
intro 2988
mp 2938 947 2989
mp 313 947 947
* 5 0
+ 2992 0
= 2993 0
spec 2941 0 947
* 17 0
+ 2996 0
= 2997 1
+ 0 0
add0 0
law 3000
= 2997 1009
mul0 5
law 3003
refl 2993
law 3005
subst 3002 2992 0 3004 3006
subst 2998 2999 0 3001 3007
mp 2994 2995 3008
intro 3009
mp 2943 2991 3010
intro 3011
intro 3012
mp 2947 2990 3013
intro 3014
mp 2950 2986 3015
intro 3016
gen 3017
gen 3018
mp 800 2936 3019
intro 3020
imp 280 89
imp 2696 771
imp 3023 89
= 2965 487
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 2387 3029
imp 3030 89
= 127 17
imp 512 3026
imp 3033 89
imp 3032 89
imp 119 3035
= 486 487
imp 3037 89
all 3038
imp 3039 89
+ 458 127
= 3041 487
imp 3042 89
imp 3040 3043
imp 3044 89
+ 488 1
= 3046 744
imp 3047 89
all 3048
imp 3049 89
* 487 17
+ 3051 142
= 3052 744
imp 3053 89
imp 3050 3054
imp 3055 89
+ 578 1
= 3057 744
imp 3058 89
imp 2794 3059
imp 3060 89
= 142 1
imp 3062 89
imp 37 3063
imp 3064 89
imp 3061 3065
imp 3056 3066
s 744
+ 3068 1
= 3069 2486
imp 3070 89
all 3071
imp 3072 89
* 744 127
+ 3074 487
= 3075 2486
imp 3076 89
imp 3073 3077
imp 3078 89
+ 745 1
= 3080 2486
imp 3081 89
imp 2854 3082
imp 3083 89
= 487 1
imp 3085 89
imp 528 3086
imp 3087 89
imp 3084 3088
imp 3079 3089
all 3090
= 508 2807
imp 3092 89
all 3093
imp 3094 89
* 2486 142
+ 3096 17
= 3097 2807
imp 3098 89
imp 3095 3099
imp 3100 89
= 7 2807
imp 3102 89
all 3103
imp 3104 89
+ 2808 1
= 3106 2807
imp 3107 89
imp 3105 3108
imp 3109 89
= 142 5
imp 3111 530
imp 3112 89
imp 3110 3113
imp 3101 3114
all 3115
all 3116
v n9
= 508 3118
imp 3119 89
all 3120
imp 3121 89
* 2807 127
+ 3123 17
= 3124 3118
imp 3125 89
imp 3122 3126
imp 3127 89
= 7 3118
imp 3129 89
all 3130
imp 3131 89
+ 2867 1
= 3133 3118
imp 3134 89
imp 3132 3135
imp 3136 89
imp 3137 532
imp 3128 3138
all 3139
all 3140
all 3141
v n10
= 514 3143
imp 3144 89
imp 512 3145
imp 3146 89
= 523 3143
imp 3148 89
imp 522 3149
imp 3150 89
imp 3151 532
imp 3147 3152
all 3153
all 3154
all 3155
all 3156
spec 539 487 947
spec 3157 142 3158
spec 3142 5 3159
spec 3117 127 3160
spec 3091 1 3161
spec 3067 17 3162
mp 3045 3163 947
mp 3034 3164 947
mp 3032 947 947
intro 3166
intro 3167
mp 3036 3165 3168
intro 3169
dne 3170
intro 3171
mp 512 947 947
mp 3025 3173 947
intro 3174
mp 3034 3172 3175
mp 3032 947 3176
intro 3177
gen 3178
mp 3027 947 3179
intro 3180
dne 3181
intro 3182
mp 3028 947 947
intro 3184
intro 3185
mp 3030 947 3186
intro 3187
dne 3188
mp 3028 3183 3189
intro 3190
mp 2387 947 947
intro 3192
intro 3193
mp 3030 947 3194
intro 3195
dne 3196
mp 2387 3191 3197
intro 3198
= 5 142
imp 2658 3200
imp 2663 3031
imp 3202 89
imp 3201 3203
mp 3202 947 947
intro 3205
intro 3206
mp 3204 947 3207
intro 3208
dne 3209
= 0 127
imp 3211 89
= 2 142
imp 3213 89
all 3214
imp 3215 89
imp 2215 235
imp 112 3217
spec 225 0 947
spec 3218 127 3219
spec 112 127 947
mp 3216 3220 3221
subst 206 0 127 947 2988
mp 2658 947 3223
intro 3224
mp 3212 3222 3225
mp 2663 3210 3226
mp 3031 3199 3227
intro 3228
mp 2696 947 947
mp 770 3230 947
intro 3231
mp 3024 3229 3232
mp 37 947 3233
intro 3234
gen 3235
mp 772 947 3236
intro 3237
dne 3238
intro 3239
mp 773 947 947
intro 3241
intro 3242
mp 775 947 3243
intro 3244
dne 3245
mp 773 3240 3246
intro 3247
mp 652 947 947
intro 3249
intro 3250
mp 775 947 3251
intro 3252
dne 3253
mp 652 3248 3254
intro 3255
mp 777 947 947
intro 3257
intro 3258
mp 779 947 3259
intro 3260
dne 3261
= 0 17
imp 3263 89
spec 3218 17 3219
mp 2533 3265 2537
subst 206 0 17 947 2988
mp 280 947 3267
intro 3268
mp 3264 3266 3269
mp 286 3262 3270
mp 776 3256 3271
mp 119 947 3272
intro 3273
mp 324 947 947
intro 3275
intro 3276
mp 336 947 3277
intro 3278
dne 3279
mp 280 3280 947
subst 371 1 127 3281 1339
mp 768 947 947
intro 3283
intro 3284
mp 779 947 3285
intro 3286
dne 3287
mp 280 3288 947
subst 529 127 1 3282 3289
mp 119 947 3290
intro 3291
mp 3022 3274 3292
intro 3293
dne 3294
intro 3295
intro 3296
gen 3297
gen 3298
gen 3299
gen 3300
mp 786 3021 3301
intro 3302
imp 708 89
+ 142 2808
+ 17 2810
= 3305 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
= 508 744
imp 3314 89
all 3315
imp 3316 89
imp 2794 529
imp 3317 3318
imp 3313 3319
+ 127 2867
+ 17 2869
= 3321 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 2854 119
imp 2837 3330
imp 3329 3331
all 3332
spec 657 142 947
spec 3333 5 3334
spec 3320 1 3335
= 746 2431
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
+ 487 747
= 2430 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
+ 744 2810
= 3305 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
+ 744 2808
= 3360 3306
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 3313
imp 3359 3368
+ 127 2869
= 2868 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
= 2868 3322
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3329 3384
imp 3377 3385
all 3386
* 3118 5
+ 142 3388
* 3118 1
+ 127 3390
= 3389 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
+ 127 3388
+ 17 3390
= 3399 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
= 3389 3400
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3407 3414
imp 3398 3415
all 3416
all 3417
spec 679 142 947
spec 3418 5 3419
spec 3387 127 3420
spec 3369 1 3421
imp 2767 1500
= 2795 487
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 2794 3428
imp 3429 89
imp 2773 3430
imp 3431 89
imp 3423 3432
imp 3433 89
+ 17 2808
= 3435 3352
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3434 3442
spec 2496 142 2497
spec 3443 5 3444
mp 730 3445 947
mp 3351 3422 3446
+ 487 2810
= 3360 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
+ 487 2808
= 3456 3306
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 3367
imp 3455 3464
+ 2486 2867
= 3466 3370
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
= 3466 3322
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3329 3480
imp 3473 3481
all 3482
spec 3418 127 3419
spec 3483 17 3484
spec 3465 1 3485
mp 755 3486 947
+ 17 745
= 3488 748
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
+ 127 2808
= 3496 3306
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
+ 127 2810
= 3435 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3503 3511
+ 17 2867
= 3513 3370
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3329 3520
all 3521
spec 480 142 947
spec 3522 1 3523
spec 3512 17 3524
imp 2767 323
= 2795 142
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 2794 3531
imp 3532 89
imp 2773 3533
imp 3534 89
imp 3526 3535
imp 3536 89
= 3435 3448
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3537 3544
spec 2629 142 2630
spec 3545 1 3546
mp 743 3547 947
mp 3495 3525 3548
mp 2445 3487 3549
mp 3343 3447 3550
mp 2438 3336 3551
mp 727 947 947
intro 3553
intro 3554
mp 729 947 3555
intro 3556
dne 3557
= 0 142
imp 3559 89
= 2 487
imp 3561 89
all 3562
imp 3563 89
spec 3218 142 3219
spec 112 142 947
mp 3564 3565 3566
subst 206 0 142 947 2988
mp 708 947 3568
intro 3569
mp 3560 3567 3570
mp 714 3558 3571
mp 718 947 947
intro 3573
intro 3574
mp 725 3572 3575
intro 3576
dne 3577
mp 718 3552 3578
mp 740 947 947
intro 3580
intro 3581
mp 742 947 3582
intro 3583
dne 3584
mp 714 3585 3571
mp 522 947 947
intro 3587
intro 3588
mp 738 3586 3589
intro 3590
dne 3591
mp 522 3579 3592
mp 119 947 3593
intro 3594
mp 731 947 947
intro 3596
intro 3597
mp 742 947 3598
intro 3599
dne 3600
mp 708 3601 947
subst 371 1 17 3602 1339
+ 487 691
+ 142 48
= 3604 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 3032
imp 3032 3612
imp 3614 89
imp 3613 3615
+ 744 691
= 3617 693
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 3062
imp 3062 3624
imp 3626 89
imp 3625 3627
imp 3628 89
spec 706 127 947
spec 3629 17 3630
mp 3613 947 947
intro 3632
intro 3633
mp 3616 3631 3634
intro 3635
dne 3636
+ 744 69
+ 487 70
= 3638 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
subst 3646 142 0 947 947
mp 3612 3637 3647
subst 3062 17 1 3603 3648
mp 710 947 947
intro 3650
intro 3651
mp 729 947 3652
intro 3653
dne 3654
mp 708 3655 947
subst 529 127 1 3649 3656
mp 119 947 3657
intro 3658
mp 3304 3595 3659
intro 3660
dne 3661
intro 3662
mp 756 947 3663
= 2430 748
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 746 2422
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
= 3360 2811
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3313 3367
imp 3685 3686
spec 3483 5 3484
spec 3687 17 3688
= 3435 2811
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3313 3696
spec 3522 5 3523
spec 3697 127 3698
mp 3351 3699 3446
mp 3678 3689 3700
subst 343 5 1 947 1049
subst 3544 1 5 3702 3548
mp 3671 3701 3703
intro 3704
mp 757 3664 3705
intro 3706
intro 3707
intro 3708
gen 3709
gen 3710
gen 3711
gen 3712
gen 3713
mp 767 3303 3714
intro 3715
* 0 17
+ 142 3717
= 3718 1
= 692 1
add0 17
law 3721
= 692 128
refl 693
law 3724
subst 3723 48 0 1366 3725
subst 3720 1829 17 3722 3726
subst 3719 693 17 3727 947
= 1 3718
+ 127 0
add0 127
law 3731
= 3718 143
spec 49 5 947
refl 692
law 3735
subst 3733 691 0 3734 3736
subst 3719 3730 127 3732 3737
subst 3729 692 127 3738 3736
subst 3062 692 17 3728 3739
mp 3032 947 3740
intro 3741
gen 3742
mp 696 947 3743
intro 3744
dne 3745
mp 37 947 3746
intro 3747
gen 3748
mp 699 947 3749
intro 3750
dne 3751
intro 3752
mp 701 947 3753
+ 142 691
= 3755 693
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
+ 17 691
= 3763 693
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
spec 689 0 947
spec 3770 5 3771
subst 3762 5 1 947 3772
intro 3773
mp 702 3754 3774
intro 3775
gen 3776
gen 3777
mp 707 3716 3778
intro 3779
+ 5 2996
+ 5 70
= 3781 3782
imp 3783 89
all 3784
imp 3785 89
spec 686 0 947
+ 1 2992
= 3788 3788
spec 3784 0 947
refl 3788
law 3791
mp 3789 3790 3792
intro 3793
mp 3786 3787 3794
intro 3795
gen 3796
gen 3797
mp 690 3780 3798
intro 3799
= 3456 2811
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
+ 487 2869
= 3466 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
+ 2807 3388
+ 744 3390
= 3815 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
* 2807 148
+ 2486 3824
= 3825 3807
imp 3826 89
all 3827
imp 3828 89
spec 3821 150 947
* 2486 150
+ 744 3831
* 2486 25
+ 142 3833
= 3832 3834
spec 3827 25 947
= 3825 1
* 2486 127
+ 744 3838
+ 3839 2808
* 2807 142
+ 2486 3841
* 2807 17
+ 3842 3843
= 3844 1
* 2486 17
+ 487 3846
+ 3847 2808
+ 744 3123
+ 3849 3843
= 3850 1
+ 3456 3846
+ 744 3843
+ 3853 3123
= 3854 1
+ 2811 3846
+ 2868 3123
= 3857 1
* 1 2486
* 17 2486
+ 3860 142
+ 3859 3861
* 2807 150
+ 487 3863
= 1 3864
= 3864 1
+ 3859 3860
+ 142 3867
* 5 2807
* 127 2807
+ 3869 3870
+ 487 3871
= 3872 1
+ 142 3860
+ 3859 3874
+ 487 3870
+ 3869 3876
+ 3869 1
= 3877 3878
+ 487 1
+ 1 487
= 3880 3881
spec 15 142 947
spec 3882 3860 3883
refl 3875
law 3885
subst 3879 3874 3861 3884 3886
+ 487 3878
+ 3869 3880
= 3888 3889
+ 744 8
+ 744 1
+ 5 3892
= 3891 3893
all 3894
spec 34 142 947
spec 3895 3859 3896
spec 3890 3860 3897
subst 3873 3875 3862 3887 3898
= 3864 3880
= 3863 1
* 2486 42
* 2807 639
= 3903 1
+ 2810 3846
+ 2867 3123
= 3906 1
+ 3859 3846
+ 3869 3123
= 3909 3878
* 1 2807
= 2869 3911
spec 66 2486 947
spec 3912 17 3913
refl 3908
law 3915
subst 3910 3846 3860 3914 3916
+ 1 3123
= 3906 3918
spec 3912 1 3913
refl 3905
law 3921
subst 3919 2810 3859 3920 3922
subst 3907 3908 3867 3917 3923
* 2807 8
+ 2867 2869
= 3925 3926
* 3118 8
+ 3388 3390
= 3928 3929
all 3930
spec 74 2486 947
spec 3931 1 3932
spec 3927 17 3933
subst 3904 3905 3867 3924 3934
= 3863 2869
+ 1 127
= 128 3937
spec 15 17 947
spec 3938 1 3939
refl 3833
law 3941
subst 3936 25 42 3940 3942
subst 3901 3902 3867 3935 3943
refl 3834
law 3945
subst 3900 3833 3867 3944 3946
subst 3866 3868 3862 3899 3947
subst 3865 3834 3862 3948 3946
+ 3859 142
+ 3950 3860
+ 3869 487
+ 3952 3870
= 3953 1
+ 3952 1
= 3955 3889
* 17 3118
+ 3957 5
+ 3958 1
+ 3957 8
= 3959 3960
all 3961
spec 23 3859 947
spec 3962 142 3963
spec 3956 3860 3964
subst 3954 3875 3862 3887 3965
+ 3950 3846
+ 3952 3123
= 3968 3955
refl 3967
law 3970
subst 3969 3846 3860 3914 3971
= 3857 3918
= 2868 1
+ 142 3859
spec 3882 3859 3883
= 2868 3880
refl 2811
law 3978
subst 3977 2810 3859 3920 3979
subst 3974 3975 3950 3976 3980
refl 3856
law 3982
subst 3973 2811 3950 3981 3983
subst 3858 3967 3951 3972 3984
subst 3858 3951 3862 3966 3985
subst 3858 3862 3834 3949 3986
= 3854 3918
refl 3852
law 3989
subst 3988 3456 2811 947 3990
subst 3855 3856 3834 3987 3991
* 5 2486
+ 3860 487
+ 3993 3994
= 1 3854
+ 3993 487
+ 3997 3860
* 17 2807
+ 3999 744
+ 4000 3870
= 4001 1
+ 487 3860
+ 3993 4003
+ 744 3870
+ 3999 4005
+ 3999 1
= 4006 4007
+ 1 744
= 3892 4009
spec 15 487 947
spec 4010 3860 4011
refl 4004
law 4013
subst 4008 4003 3994 4012 4014
+ 4000 1
+ 3999 3892
= 4016 4017
* 127 3118
+ 4019 5
+ 4020 1
+ 4019 8
= 4021 4022
all 4023
spec 23 3993 947
spec 4024 487 4025
spec 4018 3860 4026
subst 4002 4004 3995 4015 4027
+ 3997 3846
+ 4000 3123
= 4030 4016
refl 4029
law 4032
subst 4031 3846 3860 3914 4033
= 3853 1
+ 487 3993
spec 4010 3993 4011
= 3853 3892
spec 3912 5 3913
refl 3456
law 4040
subst 4038 2808 3993 4039 4041
subst 4035 4036 3997 4037 4042
subst 3988 3456 3997 4043 3990
subst 3855 4029 3998 4034 4044
subst 3855 3998 3995 4028 4045
subst 3996 3852 3995 4046 3990
+ 3994 3993
+ 3870 744
+ 4049 3999
= 4050 1
+ 3860 3997
+ 3870 4007
+ 3870 1
+ 3999 4054
= 4053 4055
* 142 3118
+ 4057 8
+ 4057 1
+ 5 4059
= 4058 4060
all 4061
spec 34 3860 947
spec 4062 3993 4063
spec 4056 487 4064
+ 3860 4036
+ 744 3999
+ 3870 4067
= 4068 4054
refl 4066
law 4070
subst 4069 4036 3997 4037 4071
+ 4049 1
+ 3870 3892
= 4073 4074
+ 4057 5
+ 4076 1
= 4077 4058
all 4078
spec 23 3860 947
spec 4079 487 4080
spec 4075 3993 4081
subst 4051 4066 4052 4072 4082
subst 4051 4052 3995 4065 4083
+ 3994 2808
+ 4049 3843
= 4086 4073
refl 4085
law 4088
subst 4087 2808 3993 4039 4089
+ 1 3843
= 3850 4091
= 3849 1
= 3849 3892
refl 3847
law 4095
subst 4094 3846 3860 3914 4096
subst 4093 4003 3994 4012 4097
refl 3848
law 4099
subst 4092 3847 3994 4098 4100
subst 3851 4085 4048 4090 4101
subst 3851 4048 3995 4084 4102
subst 3851 3995 3852 4047 4103
subst 3851 3852 3834 3992 4104
= 3844 4091
refl 3840
law 4107
subst 4106 3839 3847 947 4108
subst 3845 3848 3834 4105 4109
* 127 2486
+ 4111 744
+ 3993 4112
= 1 3844
+ 4112 3993
* 142 2807
+ 4116 2486
+ 4117 3999
= 4118 1
+ 3993 744
+ 4111 4120
+ 4116 4007
+ 4116 1
+ 3999 4123
= 4122 4124
* 487 3118
+ 4126 8
+ 4126 1
+ 5 4128
= 4127 4129
all 4130
spec 34 4111 947
spec 4131 3993 4132
spec 4125 744 4133
+ 744 3993
+ 4111 4135
+ 2486 3999
+ 4116 4137
= 4138 4123
+ 2486 1
+ 1 2486
= 4140 4141
spec 15 744 947
spec 4142 3993 4143
refl 4136
law 4145
subst 4139 4135 4120 4144 4146
+ 4117 1
+ 4116 4140
= 4148 4149
+ 4126 5
+ 4151 1
= 4152 4127
all 4153
spec 23 4111 947
spec 4154 744 4155
spec 4150 3993 4156
subst 4119 4136 4121 4147 4157
subst 4119 4121 4113 4134 4158
+ 4112 2808
+ 4117 3843
= 4161 4148
refl 4160
law 4163
subst 4162 2808 3993 4039 4164
= 3842 1
+ 744 4111
spec 4142 4111 4143
= 3842 4140
spec 3912 127 3913
refl 3839
law 4171
subst 4169 3838 4111 4170 4172
subst 4166 4167 4112 4168 4173
subst 4106 3839 4112 4174 4108
subst 3845 4160 4115 4165 4175
subst 3845 4115 4113 4159 4176
subst 4114 3840 4113 4177 4108
+ 3993 4111
+ 744 4179
+ 3999 4116
+ 2486 4181
= 4182 1
+ 3993 4167
+ 2486 4116
+ 3999 4185
= 4186 4007
refl 4184
law 4188
subst 4187 4167 4112 4168 4189
+ 2486 4007
+ 3999 4140
= 4191 4192
+ 2807 8
+ 2807 1
+ 5 4195
= 4194 4196
all 4197
spec 34 744 947
spec 4198 3993 4199
spec 4193 4111 4200
subst 4183 4184 4113 4190 4201
= 3825 4140
= 3824 1
* 2486 639
* 2807 577
= 4206 1
+ 2808 3838
+ 3843 3841
= 4209 1
+ 3993 3838
+ 3999 3841
= 4212 4007
refl 4211
law 4214
subst 4213 3838 4111 4170 4215
+ 1 3841
= 4209 4217
refl 4208
law 4219
subst 4218 2808 3993 4039 4220
subst 4210 4211 4179 4216 4221
* 2807 25
+ 3843 2869
= 4223 4224
spec 3931 5 3932
spec 4225 127 4226
subst 4207 4208 4179 4222 4227
= 3824 2869
+ 1 142
= 143 4230
spec 15 127 947
spec 4231 5 4232
refl 3831
law 4234
subst 4229 150 639 4233 4235
subst 4204 4205 4179 4228 4236
refl 3832
law 4238
subst 4203 3831 4179 4237 4239
subst 3837 4180 4113 4202 4240
subst 3837 4113 3840 4178 4241
subst 3837 3840 3834 4110 4242
mp 3835 3836 4243
intro 4244
mp 3829 3830 4245
intro 4246
mp 3823 947 4247
intro 4248
gen 4249
mp 3803 947 4250
intro 4251
dne 4252
mp 3814 947 4253
intro 4254
gen 4255
mp 3806 947 4256
intro 4257
dne 4258
mp 3685 947 4259
intro 4260
gen 4261
mp 594 947 4262
intro 4263
dne 4264
mp 3678 947 4265
intro 4266
gen 4267
mp 597 947 4268
intro 4269
dne 4270
intro 4271
intro 4272
gen 4273
gen 4274
gen 4275
gen 4276
mp 680 3800 4277
intro 4278
+ 5 142
= 508 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 136
imp 674 4285
+ 5 487
= 184 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 123
imp 2438 4292
all 4293
spec 647 17 947
spec 4294 5 4295
spec 4286 1 4296
mp 468 4297 947
= 128 639
imp 4299 89
all 4300
imp 4301 89
= 143 5
imp 4303 89
all 4304
imp 4305 89
imp 4306 1978
imp 2696 4307
= 486 17
imp 4309 89
all 4310
imp 4311 89
imp 123 2521
imp 4312 4313
all 4314
spec 140 6 947
spec 4315 17 4316
spec 4308 42 4317
mp 652 4318 947
spec 4300 1 947
mp 1821 4320 3940
intro 4321
mp 4302 4319 4322
mp 643 4298 4323
mp 123 1312 4324
= 7 580
imp 4326 89
all 4327
imp 4328 89
= 184 4280
imp 4330 89
all 4331
imp 4332 89
imp 4333 123
imp 667 4334
spec 4294 1 4295
spec 4335 5 4336
+ 142 581
= 2586 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 674 4345
= 3488 2422
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 2438 4353
all 4354
spec 480 17 947
spec 4355 5 4356
spec 4346 1 4357
mp 468 4358 947
mp 477 4337 4359
= 128 580
imp 4361 89
all 4362
imp 4363 89
imp 4306 201
imp 2387 4365
+ 5 17
imp 123 1978
imp 2383 4368
all 4369
spec 140 208 947
spec 4370 17 4371
spec 4366 4367 4372
mp 265 4373 947
= 18 4367
spec 4362 5 947
spec 3938 5 3939
mp 4375 4376 4377
intro 4378
mp 4364 4374 4379
mp 4329 4360 4380
mp 219 4325 4381
intro 4382
intro 4383
intro 4384
gen 4385
gen 4386
gen 4387
mp 658 4279 4388
intro 4389
= 184 17
imp 4391 89
all 4392
imp 4393 89
spec 196 5 947
+ 639 1
= 4396 17
imp 4397 89
all 4398
imp 4399 89
= 508 577
imp 4401 89
all 4402
imp 4403 89
+ 577 1
= 4405 5
imp 4406 89
all 4407
imp 4408 89
imp 4409 1978
imp 4404 4410
spec 4315 42 4316
spec 4411 5 4412
mp 643 4413 947
imp 201 4409
imp 667 4415
+ 17 487
+ 4417 1
= 4418 5
imp 4419 89
all 4420
imp 4421 89
imp 201 4422
imp 2438 4423
all 4424
spec 637 17 947
spec 4425 1 4426
spec 4416 5 4427
mp 477 4428 4359
imp 136 89
imp 4430 265
spec 483 5 947
spec 4431 1 4432
mp 215 4433 947
mp 348 4429 4434
mp 4400 4414 4435
mp 4394 4395 4436
intro 4437
dne 4438
intro 4439
intro 4440
gen 4441
gen 4442
gen 4443
mp 648 4390 4444
intro 4445
= 25 183
imp 4447 89
all 4448
imp 4449 89
= 128 243
imp 4451 89
all 4452
imp 4453 89
imp 1978 136
imp 4454 4455
= 143 17
imp 4457 89
all 4458
imp 4459 89
imp 123 4306
imp 4460 4461
all 4462
spec 140 5 947
spec 4463 6 4464
spec 4456 1 4465
spec 117 5 947
mp 4450 4466 4467
mp 201 4468 947
+ 127 142
+ 4470 1
= 4471 17
imp 4472 89
all 4473
imp 4474 89
= 174 17
imp 4476 89
all 4477
imp 4478 89
= 4471 150
imp 4480 89
all 4481
imp 4482 89
+ 142 487
+ 4484 1
= 4485 148
imp 4486 89
all 4487
imp 4488 89
= 149 5
imp 4490 89
all 4491
imp 4492 89
= 4485 5
imp 4494 89
all 4495
imp 4496 89
imp 4493 4497
imp 4489 4498
+ 487 744
+ 4500 1
= 4501 17
imp 4502 89
all 4503
imp 4504 89
= 4501 5
imp 4506 89
all 4507
imp 4508 89
imp 123 4509
imp 4505 4510
all 4511
spec 140 580 947
spec 4512 25 4513
spec 4499 5 4514
= 128 127
imp 4516 89
all 4517
imp 4518 89
= 143 142
imp 4520 89
all 4521
imp 4522 89
= 3880 5
imp 4524 89
all 4525
imp 4526 89
+ 142 5
= 4485 4528
imp 4529 89
all 4530
imp 4531 89
imp 4527 4532
imp 4523 4533
= 3880 487
imp 4535 89
all 4536
imp 4537 89
+ 487 17
+ 4539 1
+ 487 5
= 4540 4541
imp 4542 89
all 4543
imp 4544 89
imp 123 4545
imp 4538 4546
all 4547
= 3892 127
imp 4549 89
all 4550
imp 4551 89
+ 744 17
+ 4553 1
= 4554 150
imp 4555 89
all 4556
imp 4557 89
imp 123 4558
imp 4552 4559
all 4560
all 4561
spec 159 17 947
spec 4562 17 4563
spec 4548 127 4564
spec 4534 1 4565
spec 107 17 947
mp 4519 4566 4567
= 581 5
imp 4569 89
all 4570
imp 4571 89
imp 207 4527
imp 4572 4573
spec 575 127 947
spec 4574 1 4575
+ 148 581
= 590 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 2908
imp 2908 4584
imp 4586 89
imp 4585 4587
+ 4539 747
= 746 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 4572
imp 4572 4596
imp 4598 89
imp 4597 4599
imp 4600 89
+ 612 2810
= 3496 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
= 747 5
imp 4610 89
all 4611
imp 4612 89
imp 4609 4613
imp 4613 4609
imp 4615 89
imp 4614 4616
imp 4617 89
all 4618
spec 627 127 947
spec 4619 17 4620
spec 4601 1 4621
mp 4585 947 947
intro 4623
intro 4624
mp 4588 4622 4625
intro 4626
dne 4627
= 1 150
refl 25
law 4630
subst 4629 25 5 947 4631
subst 3343 5 25 4632 947
mp 4584 4628 4633
mp 2908 4576 4634
mp 207 4635 947
mp 4306 4568 4636
mp 4483 4515 4637
= 150 1
imp 4639 4493
spec 125 25 947
spec 4640 5 4641
mp 120 4642 947
mp 4479 4638 4643
intro 4644
= 127 1
imp 4646 89
imp 2521 4647
spec 204 17 947
spec 4648 5 4649
mp 2383 4650 947
= 3730 1
= 3730 128
refl 1829
law 4654
subst 4653 0 1 1348 4655
subst 4652 25 5 947 4656
= 1 3730
subst 4658 1829 17 3722 4655
subst 4646 1829 5 4657 4659
mp 37 4651 4660
intro 4661
mp 207 4645 4662
mp 4475 947 4663
intro 4664
gen 4665
mp 122 4469 4666
intro 4667
dne 4668
intro 4669
intro 4670
gen 4671
gen 4672
gen 4673
mp 638 4446 4674
intro 4675
imp 2915 2908
spec 456 17 947
spec 4677 1 4678
+ 612 458
+ 3730 460
= 4680 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
+ 580 578
+ 1829 581
= 4689 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
= 659 2710
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4697 4704
+ 577 745
+ 580 747
= 4706 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 2429
all 4715
+ 577 2808
+ 580 2810
= 4717 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
= 3305 3504
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4725 4732
all 4733
all 4734
spec 602 17 947
spec 4735 1 4736
spec 4716 0 4737
spec 4705 5 4738
+ 142 127
+ 4740 578
= 4741 660
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
= 1 1829
refl 1827
law 4750
subst 4749 1827 5 1833 4751
refl 8
law 4753
spec 4346 8 4357
mp 620 4755 947
subst 4345 8 8 4754 4756
subst 4748 5 1827 4752 4757
mp 4688 4739 4758
mp 2574 4679 4759
intro 4760
mp 621 947 4761
= 4680 470
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
+ 4740 581
= 2586 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4748 4777
spec 4355 8 4356
spec 4778 5 4779
+ 142 0
+ 4781 581
= 2586 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4704 4697
imp 2429 4714
all 4791
imp 4732 4725
all 4793
all 4794
spec 607 17 947
spec 4795 1 4796
spec 4792 0 4797
spec 4790 5 4798
spec 2916 1 2917
mp 431 4800 947
mp 2574 4799 4801
subst 4789 8 8 4754 4802
subst 4748 1827 5 1833 4803
mp 4769 4780 4804
intro 4805
mp 622 4762 4806
intro 4807
gen 4808
gen 4809
gen 4810
mp 628 4676 4811
intro 4812
= 459 2567
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
* 127 0
+ 17 4821
= 4822 443
imp 4823 89
all 4824
imp 4825 89
spec 4818 0 947
= 3781 2266
spec 4824 1 947
= 4822 1
= 163 1
+ 0 163
= 1 4832
= 4832 1
+ 0 1263
spec 3 1263 947
= 4832 2
spec 1226 1 1227
refl 2266
law 4839
subst 4837 70 1263 4838 4840
subst 4834 4835 1263 4836 4841
subst 4833 2266 1263 4842 4840
subst 4831 1263 2266 4843 4838
= 1 163
refl 70
law 4846
subst 4845 70 5 947 4847
subst 529 70 2266 4844 4848
= 4822 25
mul0 17
law 4851
refl 3781
law 4853
subst 4850 2996 0 4852 4854
subst 4830 1827 5 1833 4855
subst 4830 5 2266 4849 4856
mp 4828 4829 4857
intro 4858
mp 4826 4827 4859
intro 4860
mp 4820 947 4861
intro 4862
gen 4863
mp 453 947 4864
intro 4865
dne 4866
intro 4867
gen 4868
gen 4869
mp 611 4813 4870
intro 4871
+ 127 487
+ 4873 745
+ 4470 747
= 4874 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
+ 142 744
+ 4883 2808
+ 4484 2810
= 4884 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
* 744 17
+ 4873 4893
= 4894 4875
imp 4895 89
all 4896
imp 4897 89
spec 4890 5 947
spec 4896 1 947
= 4894 1
+ 17 590
+ 487 4893
+ 127 4903
= 4904 1
+ 17 591
+ 127 2421
= 4907 1
* 1 487
+ 4909 580
+ 4470 745
= 1 4911
= 4911 1
+ 580 4909
* 5 744
+ 4470 4915
= 4916 1
+ 4909 127
+ 17 4918
+ 4915 1
+ 127 4920
+ 4915 128
= 4921 4922
+ 142 8
+ 5 143
= 4924 4925
all 4926
spec 34 17 947
spec 4927 4909 4928
spec 4923 127 4929
+ 127 4909
+ 17 4931
+ 142 4915
+ 127 4933
= 4934 128
spec 4231 4909 4232
refl 4932
law 4937
subst 4935 4931 4918 4936 4938
+ 127 143
= 4471 4940
+ 4528 1
= 4942 4924
all 4943
spec 23 17 947
spec 4944 127 4945
spec 4941 4909 4946
subst 4917 4932 4919 4939 4947
subst 4917 4919 4910 4930 4948
= 4911 4471
* 1 744
= 747 4951
spec 66 487 947
spec 4952 1 4953
refl 582
law 4955
subst 4950 581 4909 4954 4956
subst 4913 4914 4910 4949 4957
subst 4912 582 4910 4958 4956
= 4907 128
= 2421 1
= 2421 143
refl 591
law 4963
subst 4962 581 4909 4954 4964
subst 4961 4931 4918 4936 4965
refl 4906
law 4967
subst 4960 591 4918 4966 4968
subst 4908 4919 4910 4930 4969
subst 4908 4910 582 4959 4970
= 4904 128
refl 4902
law 4973
subst 4972 590 591 947 4974
subst 4905 4906 582 4971 4975
* 5 487
+ 4977 577
= 1 4904
+ 4977 142
+ 17 4980
* 17 744
+ 4982 1
+ 127 4983
+ 4982 128
= 4984 4985
spec 4927 4977 4928
spec 4986 142 4987
= 4903 1
+ 142 4977
spec 3882 4977 3883
= 4903 3880
spec 4952 5 4953
refl 590
law 4994
subst 4992 578 4977 4993 4995
subst 4989 4990 4980 4991 4996
subst 4972 590 4980 4997 4974
subst 4905 4981 4978 4988 4998
subst 4979 4902 4978 4999 4974
+ 577 4977
+ 4873 4982
= 5002 1
+ 17 4990
+ 487 4982
+ 127 5005
= 5006 128
refl 5004
law 5008
subst 5007 4990 4980 4991 5009
+ 4873 1
+ 127 3880
= 5011 5012
spec 4944 142 4945
spec 5013 4977 5014
subst 5003 5004 4981 5010 5015
subst 5003 4981 4978 4988 5016
= 4894 5011
refl 579
law 5019
subst 5018 578 4977 4993 5020
subst 4901 5001 4978 5017 5021
subst 4901 4978 4902 5000 5022
subst 4901 4902 582 4976 5023
mp 583 4900 5024
intro 5025
mp 4898 4899 5026
intro 5027
mp 4892 947 5028
intro 5029
gen 5030
mp 594 947 5031
intro 5032
dne 5033
mp 4882 947 5034
intro 5035
gen 5036
mp 597 947 5037
intro 5038
dne 5039
intro 5040
gen 5041
gen 5042
gen 5043
gen 5044
mp 608 4872 5045
intro 5046
= 4903 748
imp 5048 89
all 5049
imp 5050 89
spec 3453 5 947
spec 5049 1 947
= 4902 4906
+ 1 4903
+ 1 2421
= 5055 5056
= 4903 2421
imp 5057 5058
+ 1 3839
= 5060 13
= 3839 5
imp 5061 5062
all 5063
spec 46 590 947
spec 5064 591 5065
spec 5059 17 5066
= 1 4907
subst 5068 4906 4910 4970 4968
subst 4913 4910 4906 5069 4958
subst 4901 582 4906 5070 947
= 1 4894
subst 5072 579 4978 5022 5020
subst 4905 4978 579 5073 4999
subst 4905 579 4906 5071 5074
mp 5054 5067 5075
mp 592 5053 5076
intro 5077
mp 5051 5052 5078
intro 5079
mp 3455 947 5080
intro 5081
gen 5082
mp 585 947 5083
intro 5084
dne 5085
mp 755 947 5086
intro 5087
gen 5088
mp 588 947 5089
intro 5090
dne 5091
intro 5092
gen 5093
gen 5094
gen 5095
gen 5096
mp 603 5047 5097
intro 5098
+ 163 1
= 5100 17
imp 5101 89
all 5102
imp 5103 89
= 128 163
imp 5105 89
all 5106
imp 5107 89
= 143 161
imp 5109 89
all 5110
imp 5111 89
= 162 5
imp 5113 89
all 5114
imp 5115 89
imp 5116 4306
imp 5112 5117
= 3880 17
imp 5119 89
all 5120
imp 5121 89
imp 123 4527
imp 5122 5123
all 5124
spec 140 17 947
spec 5125 70 5126
spec 5118 5 5127
= 143 458
imp 5129 89
all 5130
imp 5131 89
imp 235 5132
spec 571 17 947
spec 5133 1 5134
spec 3218 1 3219
spec 112 1 947
mp 112 5136 5137
subst 206 0 1 947 2988
mp 206 947 5139
intro 5140
mp 2215 5138 5141
mp 235 5135 5142
mp 5108 5128 5143
imp 4831 5116
spec 125 70 947
spec 5145 5 5146
mp 451 5147 947
mp 5104 5144 5148
intro 5149
= 163 325
subst 5151 1 0 947 4847
subst 4831 2996 0 4852 5152
subst 529 70 0 5153 4848
mp 281 947 5154
intro 5155
mp 207 5150 5156
mp 132 947 5157
intro 5158
gen 5159
mp 453 947 5160
intro 5161
dne 5162
intro 5163
intro 5164
gen 5165
gen 5166
mp 576 5099 5167
intro 5168
* 17 51
+ 5170 1
= 5171 69
imp 5172 89
all 5173
imp 5174 89
= 25 5170
imp 5176 89
all 5177
imp 5178 89
* 127 51
= 128 5180
imp 5181 89
all 5182
imp 5183 89
+ 5180 1
= 5185 5
imp 5186 89
all 5187
imp 5188 89
imp 5189 136
imp 5184 5190
spec 4463 1131 4464
spec 5191 59 5192
= 5 1131
imp 529 136
spec 125 5 947
spec 5195 1131 5196
= 1 5170
spec 53 5 947
refl 1131
law 5200
subst 5198 1131 5 5199 5201
mp 5194 5197 5202
mp 5179 5193 5203
= 25 17
imp 5205 89
all 5206
imp 5207 89
= 5185 163
imp 5209 89
all 5210
imp 5211 89
imp 235 5212
imp 4519 5213
= 162 458
imp 5215 89
all 5216
imp 5217 89
imp 123 5218
imp 4523 5219
all 5220
= 3880 127
imp 5222 89
all 5223
imp 5224 89
+ 3051 1
= 5226 163
imp 5227 89
all 5228
imp 5229 89
imp 123 5230
imp 5225 5231
all 5232
all 5233
spec 172 5 947
spec 5234 5 5235
spec 5221 51 5236
spec 5214 1 5237
spec 107 5 947
mp 5208 5238 5239
mp 235 5240 947
mp 5175 5204 5241
intro 5242
gen 5243
gen 5244
mp 572 5169 5245
intro 5246
= 5100 142
imp 5248 89
imp 290 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 286 5254
imp 5255 89
imp 2639 5256
imp 5257 89
imp 5258 89
all 5259
imp 1541 89
imp 265 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 313 5266
imp 5267 89
imp 309 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
spec 321 17 947
spec 5273 5 5274
= 459 2599
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
spec 5280 1 947
+ 127 2996
= 3782 5284
spec 556 0 947
= 442 1
+ 163 17
= 5288 1
+ 142 4821
= 1 5290
= 5290 1
= 5290 143
refl 5284
law 5294
subst 5293 2996 0 4852 5295
subst 5292 3730 127 3732 5296
subst 5291 5284 127 5297 5295
= 162 487
imp 5299 89
imp 522 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 2663 5305
imp 5306 89
imp 2964 5307
imp 5308 89
imp 2658 1500
= 2664 487
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 290 5315
imp 5316 89
imp 2663 5317
imp 5318 89
imp 5310 5319
imp 5320 89
imp 5321 5248
imp 5309 5322
imp 708 281
= 5226 744
imp 5325 89
imp 2794 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 714 5331
imp 5332 89
imp 5324 5333
imp 5334 89
imp 708 1528
= 732 744
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 522 5341
imp 5342 89
imp 714 5343
imp 5344 89
imp 5336 5345
imp 5346 89
imp 5347 524
imp 5335 5348
all 5349
= 292 2486
imp 5351 89
imp 290 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 286 5357
imp 5358 89
imp 282 5359
imp 5360 89
= 1 744
imp 280 5362
= 326 2486
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 265 5368
imp 5369 89
imp 286 5370
imp 5371 89
imp 5363 5372
imp 5373 89
= 266 744
imp 5374 5375
imp 5361 5376
all 5377
all 5378
spec 552 127 947
spec 5379 17 5380
spec 5350 1 5381
spec 5323 5 5382
mp 5258 5383 947
mp 780 5384 947
subst 5289 127 5284 5298 5385
+ 1263 5
= 1 5288
= 5288 42
refl 349
law 5390
subst 5389 70 1263 4838 5391
subst 5388 349 5387 5392 5391
+ 5 1263
spec 1821 1263 1822
= 442 25
refl 3782
law 5397
subst 5396 70 1263 4838 5398
subst 5287 5394 5387 5395 5399
subst 5287 5387 349 5393 5400
subst 5287 349 5284 5386 5401
mp 5285 5286 5402
intro 5403
mp 558 5283 5404
intro 5405
mp 5282 947 5406
intro 5407
gen 5408
mp 5260 5275 5409
intro 5410
dne 5411
intro 5412
gen 5413
gen 5414
gen 5415
mp 565 5247 5416
intro 5417
imp 2658 280
+ 513 1
= 5420 487
imp 5421 89
imp 522 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 2663 5427
imp 5428 89
imp 5419 5429
imp 5430 89
imp 5321 296
imp 5431 5432
imp 2663 5433
imp 5347 527
imp 5335 5435
imp 714 5436
all 5437
imp 5375 89
imp 265 5439
imp 5440 89
imp 5374 5441
imp 5361 5442
imp 286 5443
all 5444
all 5445
spec 546 127 947
spec 5446 17 5447
spec 5438 5 5448
spec 5434 1 5449
mp 286 5450 3270
mp 303 5451 947
mp 337 5452 947
mp 267 947 947
intro 5454
intro 5455
mp 269 5453 5456
intro 5457
dne 5458
mp 267 947 5459
intro 5460
+ 291 5
= 5462 1
spec 3 1 947
= 5462 13
= 291 1
= 291 1263
subst 5467 17 0 947 1230
subst 5466 691 0 3734 5468
refl 266
law 5470
subst 5465 69 0 5469 5471
subst 5463 2 1 5464 5472
subst 5463 1 127 3281 5473
mp 267 947 5474
intro 5475
mp 3022 5461 5476
intro 5477
dne 5478
intro 5479
intro 5480
gen 5481
gen 5482
gen 5483
gen 5484
mp 553 5418 5485
intro 5486
mp 300 947 947
intro 5488
intro 5489
mp 302 947 5490
intro 5491
dne 5492
mp 286 5493 947
= 5462 142
imp 5495 89
imp 2387 5496
imp 5497 89
* 487 142
+ 5499 1
= 5500 744
imp 5501 89
imp 2794 5502
imp 5503 89
= 5 17
imp 5505 89
imp 4646 5506
= 1213 487
imp 5508 89
imp 718 5509
imp 5510 89
+ 5499 17
= 5512 744
imp 5513 89
imp 3317 5514
imp 5515 89
imp 3061 3113
imp 5516 5517
= 486 2486
imp 5519 89
all 5520
imp 5521 89
* 744 487
+ 5523 127
= 5524 2486
imp 5525 89
imp 5522 5526
imp 5527 89
= 487 5
imp 5529 4647
imp 5530 89
imp 3084 5531
imp 5528 5532
all 5533
* 2486 744
+ 5535 17
= 5536 2807
imp 5537 89
imp 3095 5538
imp 5539 89
= 744 5
imp 5541 530
imp 5542 89
imp 3110 5543
imp 5540 5544
all 5545
all 5546
spec 3142 127 3159
spec 5547 5 5548
spec 5534 1 5549
spec 5518 17 5550
mp 5511 5551 947
mp 3034 5552 947
mp 5505 947 947
intro 5554
intro 5555
mp 5507 5553 5556
intro 5557
dne 5558
subst 5504 5 17 5559 947
intro 5560
mp 3034 5561 3175
mp 518 947 5562
intro 5563
gen 5564
mp 3027 947 5565
intro 5566
dne 5567
intro 5568
mp 3028 5569 3189
intro 5570
mp 2387 5571 3197
intro 5572
mp 2663 3210 947
mp 3031 5573 5574
intro 5575
mp 293 947 947
intro 5577
intro 5578
mp 295 947 5579
intro 5580
dne 5581
mp 293 5576 5582
intro 5583
mp 290 947 947
intro 5585
intro 5586
mp 295 947 5587
intro 5588
dne 5589
mp 290 5584 5590
intro 5591
mp 296 5592 947
mp 5498 947 5593
intro 5594
gen 5595
mp 298 5494 5596
intro 5597
dne 5598
intro 5599
intro 5600
intro 5601
gen 5602
gen 5603
gen 5604
gen 5605
mp 547 5487 5606
intro 5607
= 487 208
imp 5609 89
all 5610
spec 236 142 947
spec 2523 142 2528
mp 2513 5613 2538
intro 3173
intro 5615
mp 517 947 5616
intro 5617
dne 5618
mp 512 5614 5619
mp 714 5612 5620
= 142 17
imp 528 89
imp 5622 5623
imp 5624 89
= 486 6
imp 5626 89
all 5627
imp 5628 89
* 208 142
+ 5630 127
= 5631 744
imp 5632 89
imp 5629 5633
imp 5634 89
* 208 17
+ 5636 5
= 5637 744
imp 5638 89
imp 188 5639
imp 5640 89
= 128 487
imp 5642 89
all 5643
imp 5644 89
= 3892 5
imp 5646 89
all 5647
imp 5648 89
= 8 744
imp 5650 89
all 5651
imp 5652 89
imp 5653 3085
imp 5649 5654
spec 229 142 947
spec 5655 17 5656
= 508 183
imp 5658 89
all 5659
imp 5660 89
* 6 127
+ 5662 17
= 5663 2486
+ 58 142
= 5665 2486
= 8 142
imp 5667 89
all 5668
imp 5669 89
imp 5666 5670
imp 5664 5671
imp 5661 5672
= 486 243
imp 5674 89
all 5675
imp 5676 89
* 183 5
+ 5678 127
= 5679 2807
* 183 1
+ 5681 487
= 5682 2807
imp 5683 219
imp 5680 5684
imp 5677 5685
all 5686
= 3046 485
imp 5688 89
all 5689
imp 5690 89
* 243 5
+ 5692 142
= 5693 3118
+ 248 17
= 5695 3118
imp 5696 219
imp 5694 5697
imp 5691 5698
all 5699
all 5700
= 494 3143
= 497 3143
imp 5703 219
imp 5702 5704
imp 492 5705
all 5706
all 5707
all 5708
v n11
= 494 5710
= 497 5710
imp 5712 219
imp 5711 5713
imp 492 5714
all 5715
all 5716
all 5717
all 5718
spec 506 744 947
spec 5719 1 5720
spec 5709 5 5721
spec 5701 127 5722
spec 5687 17 5723
spec 5673 142 5724
mp 188 5725 947
mp 5638 5726 947
mp 5632 5727 947
mp 5225 5657 5728
= 3046 183
imp 5730 89
all 5731
imp 5732 89
* 6 487
+ 5734 142
= 5735 2486
+ 58 17
= 5737 2486
imp 5738 5653
imp 5736 5739
imp 5733 5740
= 3069 243
imp 5742 89
all 5743
imp 5744 89
+ 5678 487
= 5746 2807
+ 5681 127
= 5748 2807
imp 5749 219
imp 5747 5750
imp 5745 5751
all 5752
s 2486
+ 5754 1
= 5755 485
imp 5756 89
all 5757
imp 5758 89
+ 5692 744
= 5760 3118
imp 5761 5697
imp 5759 5762
all 5763
all 5764
spec 5709 127 5721
spec 5765 5 5766
spec 5753 142 5767
spec 5741 17 5768
mp 5629 5769 947
mp 5632 5770 947
mp 5638 5771 947
mp 5645 5729 5772
mp 5622 947 5773
+ 5630 5
= 5631 5775
= 4230 42
imp 5777 5622
= 3881 13
imp 5779 5529
all 5780
spec 46 127 947
spec 5781 5 5782
spec 5778 5630 5783
= 5735 1
= 2486 1
= 5663 5737
refl 142
law 5788
subst 1528 142 17 5773 5789
refl 5637
law 5791
subst 5787 17 142 5790 5792
= 1 5663
subst 5794 5637 744 947 5792
subst 5786 5637 5775 5793 5795
subst 5785 744 5775 5796 947
mp 5776 5784 5797
mp 528 5774 5798
intro 5799
intro 5800
mp 5638 947 947
intro 5802
intro 5803
mp 5640 947 5804
intro 5805
dne 5806
mp 5638 5801 5807
intro 5808
mp 188 947 947
intro 5810
intro 5811
mp 5640 947 5812
intro 5813
dne 5814
mp 188 5809 5815
intro 5816
+ 1225 17
= 5818 2486
imp 5819 89
imp 1978 5820
imp 5821 89
subst 5822 487 208 947 947
mp 5641 5817 5823
intro 5824
mp 5632 947 947
intro 5826
intro 5827
mp 5634 947 5828
intro 5829
dne 5830
mp 5632 5825 5831
intro 5832
mp 5629 947 947
intro 5834
intro 5835
mp 5634 947 5836
intro 5837
dne 5838
mp 5629 5833 5839
intro 5840
= 3046 5
imp 5842 89
all 5843
imp 5844 89
+ 4909 142
= 5846 2486
imp 5847 89
imp 5845 5848
imp 5849 89
subst 5850 487 208 947 947
mp 5635 5841 5851
mp 5625 947 5852
intro 5853
gen 5854
mp 5611 5621 5855
intro 5856
dne 5857
intro 5858
intro 5859
gen 5860
gen 5861
gen 5862
gen 5863
gen 5864
gen 5865
mp 540 5608 5866
intro 5867
* 488 17
+ 5869 142
s 5870
+ 5871 1
= 5872 5870
imp 5873 89
all 5874
imp 5875 89
spec 196 494 947
* 488 5
+ 5878 127
+ 5879 1
= 5880 5870
imp 5881 89
all 5882
imp 5883 89
= 5872 5879
imp 5885 89
all 5886
imp 5887 89
* 3068 127
+ 5889 487
s 5890
+ 5891 1
* 3068 17
+ 5893 142
= 5892 5894
imp 5895 89
all 5896
imp 5897 89
+ 5894 1
= 5899 5
imp 5900 89
all 5901
imp 5902 89
= 5892 5
imp 5904 89
all 5905
imp 5906 89
imp 5903 5907
imp 5898 5908
* 5754 142
+ 5910 744
s 5911
+ 5912 1
= 5913 17
imp 5914 89
all 5915
imp 5916 89
= 5913 5
imp 5918 89
all 5919
imp 5920 89
imp 123 5921
imp 5917 5922
all 5923
s 494
spec 140 5925 947
spec 5924 497 5926
spec 5909 494 5927
+ 5869 488
+ 5929 1
= 5930 5879
imp 5931 89
all 5932
imp 5933 89
= 5872 5929
imp 5935 89
all 5936
imp 5937 89
+ 5889 3068
= 5892 5939
imp 5940 89
all 5941
imp 5942 89
+ 5939 1
= 5944 5
imp 5945 89
all 5946
imp 5947 89
imp 5948 5907
imp 5943 5949
+ 493 485
spec 5924 5951 5926
spec 5950 497 5952
+ 5869 485
+ 5954 1
= 5955 5929
imp 5956 89
all 5957
imp 5958 89
= 5872 5954
imp 5960 89
all 5961
imp 5962 89
+ 5889 488
= 5892 5964
imp 5965 89
all 5966
imp 5967 89
+ 5964 1
= 5969 5
imp 5970 89
all 5971
imp 5972 89
imp 5973 5907
imp 5968 5974
+ 493 243
spec 5924 5976 5926
spec 5975 5951 5977
= 5925 5976
= 5871 1
imp 5980 5907
spec 125 5925 947
spec 5981 5976 5982
= 1 5954
addS 493 127
law 5985
refl 5976
law 5987
subst 5984 5976 5925 5986 5988
mp 5979 5983 5989
mp 5963 5978 5990
+ 5869 1
= 5992 5869
imp 5993 89
all 5994
imp 5995 89
+ 5889 1
= 5997 5889
imp 5998 89
all 5999
imp 6000 89
+ 5889 5
= 5969 6002
imp 6003 89
all 6004
imp 6005 89
imp 5845 6006
imp 6001 6007
+ 5910 1
= 6009 5910
imp 6010 89
all 6011
imp 6012 89
+ 5910 17
+ 6014 1
+ 5910 5
= 6015 6016
imp 6017 89
all 6018
imp 6019 89
imp 123 6020
imp 6013 6021
all 6022
s 2807
* 6024 487
+ 6025 1
= 6026 127
imp 6027 89
all 6028
imp 6029 89
+ 6025 17
+ 6031 1
= 6032 150
imp 6033 89
all 6034
imp 6035 89
imp 123 6036
imp 6030 6037
all 6038
all 6039
spec 159 493 947
spec 6040 493 6041
spec 6023 243 6042
spec 6008 485 6043
spec 107 493 947
mp 5996 6044 6045
mp 492 6046 947
mp 5959 5991 6047
mp 5938 5953 6048
+ 5878 1
= 6050 5879
imp 6051 89
all 6052
imp 6053 89
= 5930 5878
imp 6055 89
all 6056
imp 6057 89
= 5944 5893
imp 6059 89
all 6060
imp 6061 89
+ 5893 1
= 6063 5
imp 6064 89
all 6065
imp 6066 89
imp 6067 5948
imp 6062 6068
+ 5910 5754
+ 6070 1
= 6071 17
imp 6072 89
all 6073
imp 6074 89
= 6071 5
imp 6076 89
all 6077
imp 6078 89
imp 123 6079
imp 6075 6080
all 6081
spec 140 5951 947
spec 6082 496 6083
spec 6069 497 6084
* 488 183
+ 6086 1
= 6087 5878
imp 6088 89
all 6089
imp 6090 89
= 5930 6086
imp 6092 89
all 6093
imp 6094 89
* 3068 243
= 5944 6096
imp 6097 89
all 6098
imp 6099 89
+ 6096 1
= 6101 5
imp 6102 89
all 6103
imp 6104 89
imp 6105 5948
imp 6100 6106
* 485 6
spec 6082 6108 6083
spec 6107 496 6109
= 5951 6108
= 5929 1
imp 6112 5948
spec 125 5951 947
spec 6113 6108 6114
= 1 6086
mulS 485 5
law 6117
refl 6108
law 6119
subst 6116 6108 5951 6118 6120
mp 6111 6115 6121
mp 6095 6110 6122
= 3046 488
imp 6124 89
all 6125
imp 6126 89
= 3069 3068
imp 6128 89
all 6129
imp 6130 89
* 3068 5
= 6101 6132
imp 6133 89
all 6134
imp 6135 89
imp 1978 6136
imp 6131 6137
= 5755 5754
imp 6139 89
all 6140
imp 6141 89
* 5754 17
+ 6143 1
* 5754 5
= 6144 6145
imp 6146 89
all 6147
imp 6148 89
imp 123 6149
imp 6142 6150
all 6151
+ 6024 1
= 6153 127
imp 6154 89
all 6155
imp 6156 89
* 6024 17
+ 6158 1
= 6159 163
imp 6160 89
all 6161
imp 6162 89
imp 123 6163
imp 6157 6164
all 6165
all 6166
spec 172 485 947
spec 6167 485 6168
spec 6152 6 6169
spec 6138 1 6170
spec 107 485 947
mp 6127 6171 6172
mp 201 6173 947
mp 6091 6123 6174
mp 6058 6085 6175
= 497 497
spec 6052 17 947
refl 497
law 6179
mp 6177 6178 6180
intro 6181
mp 6054 6176 6182
mp 5934 6049 6183
mp 5888 5928 6184
= 497 494
= 5879 1
imp 6187 5903
spec 125 497 947
spec 6188 494 6189
= 1 5870
refl 494
law 6192
subst 6191 494 487 947 6193
subst 6187 487 494 6194 947
mp 6186 6190 6195
mp 5884 6185 6196
mp 5876 5877 6197
intro 6198
mp 201 6199 2012
intro 6200
dne 6201
intro 6202
intro 6203
intro 6204
gen 6205
gen 6206
gen 6207
gen 6208
gen 6209
gen 6210
mp 507 5868 6211
intro 6212
imp 371 89
spec 225 1 947
spec 224 5 6215
imp 4430 1308
spec 221 5 947
spec 6217 1 6218
mp 215 6219 947
mp 219 6216 6220
spec 5195 1 5196
subst 371 1 5 947 1339
mp 119 6222 6223
mp 123 947 6224
intro 6225
mp 6214 6221 6226
intro 6227
gen 6228
gen 6229
mp 484 6213 6230
intro 6231
= 659 4338
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
= 2421 3344
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
spec 6244 1 947
= 461 459
spec 6234 5 947
+ 142 3051
= 1 6250
refl 459
law 6252
subst 6251 459 461 947 6253
mp 6248 6249 6254
intro 6255
mp 6236 6247 6256
intro 6257
mp 6246 947 6258
intro 6259
gen 6260
mp 464 947 6261
intro 6262
dne 6263
mp 6239 947 6264
intro 6265
gen 6266
mp 467 947 6267
intro 6268
dne 6269
intro 6270
gen 6271
gen 6272
gen 6273
mp 481 6232 6274
intro 6275
= 460 127
imp 6277 89
all 6278
imp 6279 89
+ 127 161
= 460 6281
imp 6282 89
all 6283
imp 6284 89
= 460 161
imp 6286 89
all 6287
imp 6288 89
= 581 4528
imp 6290 89
all 6291
imp 6292 89
= 581 142
imp 6294 89
all 6295
imp 6296 89
imp 6293 6297
imp 4572 6298
= 747 18
imp 6300 89
all 6301
imp 6302 89
= 747 17
imp 6304 89
all 6305
imp 6306 89
imp 6303 6307
imp 4613 6308
all 6309
spec 440 127 947
spec 6310 17 6311
spec 6299 163 6312
= 163 163
spec 6287 5 947
refl 163
law 6316
mp 6314 6315 6317
intro 6318
mp 6289 6313 6319
= 325 442
spec 6283 1 947
= 458 1
= 1 6281
refl 442
law 6325
subst 6324 442 443 947 6326
+ 0 458
= 1 6328
= 6328 1
+ 0 1225
spec 3 1225 947
= 6328 2
* 1 142
= 460 6334
spec 66 127 947
spec 6335 1 6336
refl 443
law 6338
subst 6333 325 1225 6337 6339
subst 6330 6331 1225 6332 6340
subst 6329 443 1225 6341 6339
subst 6323 1225 443 6342 6337
subst 6323 443 442 6327 6343
mp 6321 6322 6344
intro 6345
mp 6285 6320 6346
mp 6280 947 6347
intro 6348
gen 6349
mp 446 947 6350
intro 6351
dne 6352
mp 423 947 6353
intro 6354
gen 6355
mp 449 947 6356
intro 6357
dne 6358
intro 6359
gen 6360
gen 6361
mp 457 6276 6362
intro 6363
= 325 4367
imp 6365 89
all 6366
imp 6367 89
= 460 17
imp 6369 89
all 6370
imp 6371 89
= 460 18
imp 6373 89
all 6374
imp 6375 89
imp 6376 2908
imp 6372 6377
= 581 17
imp 6379 89
all 6380
imp 6381 89
= 581 18
imp 6383 89
all 6384
imp 6385 89
imp 6386 4572
imp 6382 6387
all 6388
spec 435 17 947
spec 6389 1 6390
spec 6378 5 6391
mp 431 6392 947
spec 1821 1 1822
subst 2908 8 13 6394 947
mp 6368 6393 6395
intro 6396
intro 6397
gen 6398
gen 6399
gen 6400
mp 441 6364 6401
intro 6402
= 460 612
imp 6404 89
all 6405
= 581 127
imp 6407 89
all 6408
imp 6409 89
+ 4740 1
= 6411 142
imp 6412 89
all 6413
imp 6414 89
refl 17
law 6416
subst 323 17 0 947 6417
spec 102 142 947
subst 4613 0 17 6418 6419
intro 6420
= 128 0
imp 6422 89
all 6423
imp 6424 89
spec 418 17 947
+ 0 142
= 4471 6427
imp 6428 89
all 6429
imp 6430 89
+ 0 5
= 4942 6432
imp 6433 89
all 6434
imp 6435 89
= 143 0
imp 6437 89
all 6438
imp 6439 89
imp 6436 6440
+ 4541 1
= 6442 18
imp 6443 89
all 6444
imp 6445 89
imp 6446 5122
all 6447
spec 181 17 947
spec 6448 0 6449
spec 6441 127 6450
= 6411 6427
imp 6452 89
all 6453
imp 6454 89
= 4471 4740
imp 6456 89
all 6457
imp 6458 89
+ 487 142
= 4485 6460
imp 6461 89
all 6462
imp 6463 89
+ 6460 1
= 6465 5
imp 6466 89
all 6467
imp 6468 89
imp 6469 4497
imp 6464 6470
+ 0 127
spec 4512 612 4513
spec 6471 6472 6473
= 580 612
= 4470 1
imp 6476 4497
spec 125 580 947
spec 6477 612 6478
= 1 4740
spec 4231 17 4232
refl 612
law 6482
subst 6480 612 580 6481 6483
mp 6475 6479 6484
mp 6459 6474 6485
= 143 6427
imp 6487 89
all 6488
imp 6489 89
= 6465 487
imp 6491 89
all 6492
imp 6493 89
imp 4527 6469
imp 6494 6495
+ 744 487
+ 6497 1
= 6498 17
imp 6499 89
all 6500
imp 6501 89
= 6498 5
imp 6503 89
all 6504
imp 6505 89
imp 123 6506
imp 6502 6507
all 6508
spec 140 612 947
spec 6509 127 6510
spec 6496 6472 6511
mp 6415 6512 947
= 127 6472
imp 3062 4527
spec 125 127 947
spec 6515 6472 6516
= 1 6427
spec 3 127 947
refl 6472
law 6520
subst 6518 6472 127 6519 6521
mp 6514 6517 6522
mp 6490 6513 6523
mp 6455 6486 6524
mp 6431 6451 6525
mp 6425 6426 6526
mp 280 6421 6527
intro 6528
= 3057 142
imp 6530 89
all 6531
imp 6532 89
= 6411 578
imp 6534 89
all 6535
imp 6536 89
= 6465 4893
imp 6538 89
all 6539
imp 6540 89
+ 4893 1
= 6542 5
imp 6543 89
all 6544
imp 6545 89
imp 6546 6469
imp 6541 6547
spec 6509 460 6510
spec 6548 127 6549
= 612 460
= 4740 1
imp 6552 6469
spec 125 612 947
spec 6553 460 6554
= 1 578
refl 460
law 6557
subst 6556 460 612 947 6558
mp 6551 6555 6559
mp 6537 6550 6560
= 5226 142
imp 6562 89
all 6563
imp 6564 89
= 3057 3051
imp 6566 89
all 6567
imp 6568 89
= 6542 3074
imp 6570 89
all 6571
imp 6572 89
+ 3074 1
= 6574 5
imp 6575 89
all 6576
imp 6577 89
imp 6578 6546
imp 6573 6579
+ 3838 1
= 6581 17
imp 6582 89
all 6583
imp 6584 89
= 6581 5
imp 6586 89
all 6587
imp 6588 89
imp 123 6589
imp 6585 6590
all 6591
spec 140 460 947
spec 6592 458 6593
spec 6580 127 6594
= 3892 744
imp 6596 89
all 6597
imp 6598 89
= 6542 745
imp 6600 89
all 6601
imp 6602 89
imp 123 6603
imp 6599 6604
= 4140 2486
imp 6606 89
all 6607
imp 6608 89
+ 3846 1
= 6610 2808
imp 6611 89
all 6612
imp 6613 89
imp 123 6614
imp 6609 6615
all 6616
= 4195 127
imp 6618 89
all 6619
imp 6620 89
+ 3843 1
= 6622 163
imp 6623 89
all 6624
imp 6625 89
imp 123 6626
imp 6621 6627
all 6628
all 6629
spec 172 142 947
spec 6630 142 6631
spec 6617 1 6632
spec 6605 5 6633
spec 107 142 947
mp 4538 6634 6635
mp 219 6636 6220
mp 6569 6595 6637
= 458 127
= 3051 1
imp 6640 6578
spec 125 458 947
spec 6641 127 6642
mp 6639 6643 947
mp 6565 6638 6644
mp 6533 6561 6645
mp 6415 6529 6646
mp 6410 947 6647
intro 6648
= 747 142
imp 6650 89
all 6651
imp 6652 89
spec 6651 1 947
= 4338 4740
+ 1 745
= 6656 4230
= 745 142
imp 6657 6658
+ 1 3846
= 6660 13
= 3846 5
imp 6661 6662
all 6663
spec 46 581 947
spec 6664 127 6665
spec 6659 142 6666
= 746 1
+ 3051 581
+ 3074 745
= 6670 1
* 487 25
* 744 150
= 6673 1
= 6673 747
refl 6672
law 6676
subst 6675 25 5 947 6677
subst 6674 578 4740 947 6678
= 1 6673
* 744 128
+ 3074 747
= 6681 6682
* 2486 8
+ 2808 2810
= 6684 6685
all 6686
spec 74 487 947
spec 6687 17 6688
spec 6683 1 6689
subst 6680 6672 6669 6690 6677
subst 6671 6672 4740 6679 6691
= 746 6656
= 1 3074
refl 3051
law 6695
subst 6694 3051 142 947 6696
refl 4338
law 6698
subst 6693 142 3051 6697 6699
subst 6668 6669 4740 6692 6700
mp 6655 6667 6701
mp 6407 6654 6702
intro 6703
mp 6653 947 6704
intro 6705
gen 6706
mp 122 947 6707
intro 6708
dne 6709
mp 6410 947 6710
intro 6711
mp 215 6649 6712
intro 6713
dne 6714
mp 6410 947 6715
intro 6716
gen 6717
mp 6406 947 6718
intro 6719
dne 6720
mp 6372 947 6721
intro 6722
gen 6723
mp 422 947 6724
intro 6725
dne 6726
intro 6727
intro 6728
gen 6729
gen 6730
gen 6731
mp 436 6403 6732
intro 6733
spec 229 1 947
spec 228 0 6735
mp 417 6736 947
mp 112 6737 5137
intro 6738
gen 6739
mp 419 6734 6740
intro 6741
spec 2147 1 947
subst 343 5 399 947 1049
subst 1084 399 5 6744 1119
mp 404 6743 6745
intro 6746
mp 2149 947 6747
intro 6748
gen 6749
mp 402 947 6750
intro 6751
dne 6752
intro 6753
mp 408 947 6754
spec 1597 1 947
subst 2092 381 5 947 1117
subst 529 381 399 1119 6757
mp 400 6756 6758
intro 6759
mp 1599 947 6760
intro 6761
gen 6762
mp 406 947 6763
intro 6764
dne 6765
intro 6766
mp 409 6755 6767
intro 6768
gen 6769
mp 413 6742 6770
intro 6771
= 8 51
imp 6773 89
all 6774
imp 6775 89
spec 228 51 6735
spec 367 1 947
spec 366 51 6778
mp 390 947 947
intro 6780
intro 6781
mp 392 947 6782
intro 6783
dne 6784
spec 241 51 947
mp 376 6785 6786
mp 380 947 947
intro 6788
intro 6789
mp 388 6787 6790
intro 6791
dne 6792
mp 380 6779 6793
mp 6776 6777 6794
mp 235 6795 5142
intro 6796
intro 6797
gen 6798
gen 6799
mp 398 6772 6800
intro 6801
+ 1824 1
= 6803 1067
imp 6804 89
all 6805
imp 6806 89
= 4942 18
imp 6808 89
all 6809
imp 6810 89
imp 6811 4460
all 6812
spec 181 5 947
spec 6813 1 6814
spec 179 51 6815
= 184 1067
imp 6817 89
all 6818
imp 6819 89
= 6803 183
imp 6821 89
all 6822
imp 6823 89
+ 127 51
+ 6825 1
= 6826 243
imp 6827 89
all 6828
imp 6829 89
= 6826 5
imp 6831 89
all 6832
imp 6833 89
imp 1978 6834
imp 6830 6835
+ 142 51
+ 6837 1
= 6838 17
imp 6839 89
all 6840
imp 6841 89
= 6838 5
imp 6843 89
all 6844
imp 6845 89
imp 123 6846
imp 6842 6847
all 6848
spec 140 1067 947
spec 6849 6 6850
spec 6836 1065 6851
= 1067 6
imp 1826 6834
spec 125 1067 947
spec 6854 6 6855
= 1 183
refl 6
law 6858
subst 6857 6 1106 1843 6859
subst 1826 1106 6 6860 1823
mp 6853 6856 6861
mp 6824 6852 6862
= 7 1067
imp 6864 89
all 6865
imp 6866 89
imp 201 1978
imp 5661 6868
spec 4315 208 4316
spec 6869 1065 6870
mp 188 6871 947
= 208 1065
= 6 1
imp 6874 201
spec 125 208 947
spec 6875 1065 6876
= 1 1067
refl 1065
law 6879
subst 6878 1065 231 1071 6880
= 1067 1
s 1009
= 1828 208
add0 1
law 6885
refl 6883
law 6887
subst 6884 1009 1 6886 6888
addS 1 0
law 6890
subst 6882 6883 208 6889 6891
subst 6878 1065 208 6892 6880
subst 6874 1065 231 1071 6893
subst 6874 231 1065 6881 6894
mp 6873 6877 6895
mp 6867 6872 6896
mp 6820 6863 6897
mp 6807 6816 6898
intro 6899
gen 6900
gen 6901
mp 368 6802 6902
intro 6903
= 266 142
imp 6905 89
imp 265 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 235 6914
spec 278 5 947
spec 6915 1 6916
mp 235 6917 5142
imp 337 89
all 6919
imp 6920 89
imp 5321 89
all 6922
imp 6923 89
spec 6922 1 947
imp 296 5321
imp 527 5347
all 6927
imp 5441 5374
all 6929
all 6930
spec 341 127 947
spec 6931 17 6932
spec 6928 5 6933
spec 6926 1 6934
mp 270 6935 947
mp 337 6925 6936
intro 6937
mp 6924 947 6938
intro 6939
gen 6940
mp 272 947 6941
intro 6942
dne 6943
mp 6921 947 6944
intro 6945
gen 6946
mp 275 6918 6947
intro 6948
dne 6949
mp 363 947 6950
intro 6951
= 5 5
imp 206 6953
+ 59 17
= 6955 17
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 201 6960
imp 6961 89
imp 235 6962
imp 6963 89
imp 6954 6964
imp 6965 89
spec 361 5 947
intro 1049
mp 6954 947 6968
spec 2216 1 2217
mp 235 6970 947
mp 2214 6971 1348
intro 6972
dne 6973
intro 6974
mp 6963 6969 6975
intro 6976
mp 6966 6967 6977
intro 6978
mp 363 947 6979
intro 6980
mp 207 6952 6981
intro 6982
dne 6983
gen 6984
gen 6985
mp 365 6904 6986
intro 6987
spec 2216 17 2217
= 231 183
imp 6990 89
all 6991
imp 6992 89
imp 201 235
imp 6993 6994
spec 2526 208 2527
spec 6995 17 6996
spec 2534 1 2535
mp 112 6998 5137
mp 241 6997 6999
mp 265 947 947
intro 7001
intro 7002
mp 269 947 7003
intro 7004
dne 7005
mp 265 7000 7006
mp 286 6989 7007
mp 3263 7008 6418
intro 7009
dne 7010
intro 7011
mp 324 947 7012
mp 265 947 7006
spec 328 5 947
mp 269 947 5456
intro 7016
dne 7017
mp 267 7015 7018
intro 7019
mp 330 7014 7020
intro 7021
intro 7022
mp 334 7013 7023
intro 7024
intro 7025
gen 7026
gen 7027
gen 7028
gen 7029
mp 342 6988 7030
intro 7031
imp 5260 89
imp 527 89
all 7034
imp 7035 89
imp 2663 7036
imp 7037 89
imp 2659 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
spec 7041 5 947
imp 296 5431
imp 527 5335
all 7046
imp 5441 5361
all 7048
all 7049
spec 307 127 947
spec 7050 17 7051
spec 7047 5 7052
spec 7045 1 7053
mp 270 7054 947
mp 303 7044 7055
intro 7056
mp 7043 947 7057
intro 7058
gen 7059
mp 272 947 7060
intro 7061
dne 7062
mp 7033 947 7063
intro 7064
gen 7065
mp 275 6918 7066
intro 7067
dne 7068
mp 320 947 7069
intro 7070
imp 206 2937
+ 2992 1
= 7073 17
imp 7074 89
imp 348 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 235 7080
imp 7081 89
imp 7072 7082
imp 7083 89
spec 318 0 947
mp 7072 947 2989
mp 7081 7086 6975
intro 7087
mp 7084 7085 7088
intro 7089
mp 320 947 7090
intro 7091
mp 207 7071 7092
intro 7093
dne 7094
gen 7095
gen 7096
mp 322 7032 7097
intro 7098
mp 282 947 7012
spec 297 1 947
mp 270 7101 947
intro 7102
intro 7103
mp 300 7100 7104
intro 7105
intro 7106
gen 7107
gen 7108
gen 7109
gen 7110
mp 308 7099 7111
intro 7112
spec 236 1 947
mp 235 7114 947
imp 5254 89
all 7116
imp 7117 89
imp 5266 89
all 7119
imp 7120 89
subst 343 5 208 947 1049
= 7 183
imp 7123 89
all 7124
imp 7125 89
+ 5681 5
= 7127 142
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7126 7132
imp 7133 89
imp 7134 89
all 7135
spec 260 1 947
spec 259 17 7137
= 7 485
imp 7139 89
all 7140
imp 7141 89
+ 5692 1
= 7143 487
imp 7144 89
imp 7142 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
= 7 488
imp 7154 89
all 7155
imp 7156 89
+ 493 1
= 7158 744
imp 7159 89
imp 7157 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
spec 7166 1 947
= 184 243
imp 7170 89
all 7171
imp 7172 89
imp 7173 7129
imp 7174 89
spec 7148 5 947
mp 7173 947 947
mp 7128 7177 947
intro 7178
mp 7175 7176 7179
intro 7180
mp 7150 7169 7181
intro 7182
mp 7168 947 7183
intro 7184
gen 7185
mp 7130 947 7186
intro 7187
dne 7188
intro 7189
mp 7131 947 947
intro 7191
intro 7192
mp 7133 947 7193
intro 7194
dne 7195
mp 7131 7190 7196
intro 7197
mp 7126 947 947
intro 7199
intro 7200
mp 7133 947 7201
intro 7202
dne 7203
mp 7126 7198 7204
intro 7205
mp 7134 7206 947
mp 7153 947 7207
intro 7208
gen 7209
mp 7136 7138 7210
intro 7211
dne 7212
subst 7121 208 5 7122 7213
mp 7118 947 7214
intro 7215
gen 7216
mp 211 7115 7217
intro 7218
dne 7219
intro 7220
gen 7221
gen 7222
mp 279 7113 7223
intro 7224
= 249 183
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 247 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 259 7235
all 7236
= 7127 0
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7126 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
ind 259
+ 58 0
= 7249 0
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 241 7254
imp 7255 89
spec 7245 0 947
spec 241 1 947
mp 241 947 7258
* 208 0
+ 7260 0
= 7261 0
spec 7251 0 947
* 6 0
+ 7264 0
= 7265 1
mul0 208
law 7267
add0 7260
law 7269
subst 7266 7260 0 7268 7270
mp 7262 7263 7271
intro 7272
mp 7253 7259 7273
intro 7274
mp 7256 7257 7275
intro 7276
mp 7247 7248 7277
+ 496 5
= 7279 243
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7142 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
mp 253 947 947
intro 7290
intro 7291
mp 255 947 7292
intro 7293
dne 7294
* 488 1
+ 7296 5
= 7297 485
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7157 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
= 6 243
imp 7308 89
s 183
+ 7310 1
= 7311 485
imp 7312 89
all 7313
imp 7314 89
+ 496 183
= 7316 243
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
spec 7305 6 947
= 184 485
imp 7325 89
all 7326
imp 7327 89
imp 1820 89
s 243
+ 7330 1
= 7331 5
imp 7332 89
all 7333
imp 7334 89
imp 7329 7335
imp 1978 7336
spec 225 6 947
spec 7337 243 7338
mp 7328 7339 947
mp 7309 7340 947
mp 7315 947 7341
+ 248 6
= 7343 183
spec 7318 1 947
+ 493 183
= 7346 1
s 249
+ 493 17
s 7349
= 7350 208
refl 7348
law 7352
subst 7351 249 17 947 7353
addS 248 5
law 7355
subst 7347 7348 183 7354 7356
mp 7344 7345 7357
intro 7358
mp 7320 7342 7359
intro 7360
mp 7323 7324 7361
intro 7362
mp 7307 947 7363
intro 7364
+ 496 0
= 7366 243
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 2517 7371
imp 7372 89
spec 7305 0 947
spec 241 127 947
mp 2517 947 7375
* 243 208
+ 7377 0
= 7378 183
spec 7368 208 947
+ 6108 0
= 7381 1
+ 248 243
= 5951 1
+ 64 1
+ 64 183
= 7385 7386
= 1 485
subst 6857 6 243 947 6859
refl 243
law 7390
subst 7388 243 6 7389 7391
+ 58 6
refl 7393
law 7394
subst 7387 6 243 7392 7395
subst 7384 7343 183 7357 7396
mulS 243 1
law 7398
add0 7377
law 7400
subst 7382 7377 7383 7399 7401
subst 7382 7383 183 7397 7402
mp 7379 7380 7403
intro 7404
mp 7370 7376 7405
intro 7406
mp 7373 7374 7407
intro 7408
mp 7307 947 7409
intro 7410
mp 7309 7365 7411
intro 7412
dne 7413
mp 7307 947 7414
intro 7415
gen 7416
mp 252 7295 7417
intro 7418
dne 7419
intro 7420
mp 247 947 947
intro 7422
intro 7423
mp 255 947 7424
intro 7425
dne 7426
mp 247 7421 7427
mp 7289 947 7428
intro 7429
gen 7430
mp 258 947 7431
intro 7432
dne 7433
intro 7434
gen 7435
mp 7237 7278 7436
gen 7437
mp 261 7225 7438
intro 7439
gen 6999
mp 242 7440 7441
intro 7442
spec 213 1 947
mp 207 7444 6973
intro 7445
gen 7446
mp 237 7443 7447
intro 7448
spec 4315 1 4316
spec 4369 5 7450
imp 530 1978
imp 136 7452
spec 225 5 947
spec 7453 1 7454
mp 123 7455 947
mp 202 7456 947
mp 201 7451 7457
mp 219 7458 947
mp 4394 4395 7459
intro 7460
dne 7461
intro 7462
intro 7463
gen 7464
gen 7465
mp 230 7449 7466
intro 7467
mp 207 7444 947
= 486 127
imp 7470 89
all 7471
imp 7472 89
spec 7471 1 947
+ 485 5
= 7475 1
= 1 148
refl 150
law 7478
subst 7477 150 17 947 7479
subst 323 17 150 7480 6417
= 7475 143
+ 51 3937
+ 127 208
+ 142 6
= 1 7485
= 7485 1
+ 127 231
+ 142 1106
= 7489 1
+ 51 128
+ 51 4528
= 7492 231
spec 4231 1 4232
refl 7491
law 7495
subst 7493 128 3937 7494 7496
+ 142 231
+ 51 143
= 7498 7499
+ 487 8
+ 5 3880
= 7501 7502
all 7503
spec 34 127 947
spec 7504 51 7505
spec 7500 1 7506
subst 7490 7491 7483 7497 7507
= 7485 143
refl 7484
law 7510
subst 7509 208 231 6894 7511
subst 7487 7488 7483 7508 7512
subst 7486 7484 7483 7513 7511
+ 51 127
+ 7515 1
+ 51 142
+ 7517 5
= 7518 1
+ 7517 1
= 7520 7499
spec 1761 127 1762
spec 7521 1 7522
subst 7519 7491 7483 7497 7523
= 7475 13
= 485 1
spec 4231 51 4232
= 1 6837
= 6837 1
s 3730
s 4781
= 7531 208
refl 7530
law 7533
subst 7532 3730 127 3732 7534
addS 127 0
law 7536
subst 7529 7530 243 7535 7537
refl 6825
law 7539
subst 7528 6825 243 7538 7540
subst 7526 6825 7515 7527 7541
refl 508
law 7543
subst 7525 243 7515 7542 7544
subst 7476 7516 7483 7524 7545
subst 7476 7483 7484 7514 7546
subst 7482 208 5 7122 7547
subst 7476 150 17 7481 7548
mp 2380 7474 7549
intro 7550
mp 7473 947 7551
intro 7552
gen 7553
mp 211 7469 7554
intro 7555
dne 7556
mp 2383 947 7557
intro 7558
= 127 128
subst 7560 0 1 1348 4659
subst 4646 25 5 947 7561
mp 37 947 7562
intro 7563
dne 7564
mp 2383 947 7565
intro 7566
mp 207 7559 7567
intro 7568
dne 7569
mp 2383 947 7570
intro 7571
gen 7572
mp 122 947 7573
intro 7574
dne 7575
intro 7576
intro 7577
gen 7578
gen 7579
mp 226 7468 7580
intro 7581
imp 201 89
= 8 183
imp 7584 89
all 7585
imp 7586 89
imp 7583 7587
all 7588
imp 221 7589
all 7590
imp 112 89
imp 7592 417
all 7593
ind 221
mp 112 947 5137
intro 7596
dne 7597
intro 7598
gen 7599
mp 7594 7595 7600
= 25 243
imp 7602 89
all 7603
imp 7604 89
= 8 485
imp 7606 89
all 7607
imp 7608 89
spec 190 1 947
spec 189 17 7610
imp 4306 89
imp 7612 5670
spec 7613 1 947
imp 4306 5629
spec 190 17 947
spec 7615 1 7616
mp 136 7617 947
subst 2521 208 5 7122 7618
mp 2383 947 7619
intro 7620
mp 4430 7614 7621
mp 1308 7611 7622
subst 7609 208 5 7122 7623
mp 7605 947 7624
intro 7625
gen 7626
mp 211 7469 7627
intro 7628
dne 7629
mp 7587 947 7630
intro 7631
= 8 243
imp 7633 89
all 7634
imp 7635 89
spec 112 6 947
subst 7636 0 1 1348 7637
mp 7587 947 7638
intro 7639
mp 207 7632 7640
intro 7641
dne 7642
intro 7643
gen 7644
intro 7645
gen 7646
mp 7591 7601 7647
mp 222 7582 7648
intro 7649
= 208 0
imp 7651 89
= 6 208
imp 7653 89
all 7654
imp 7655 89
imp 7652 7656
imp 213 7657
all 7658
imp 2937 89
= 0 208
imp 7661 89
all 7662
imp 7663 89
imp 7660 7664
ind 213
mp 2937 947 2988
intro 7667
dne 7668
intro 7669
mp 7665 7666 7670
= 208 208
spec 7654 1 947
refl 208
law 7674
mp 7672 7673 7675
intro 7676
intro 7677
intro 7678
gen 7679
mp 7659 7671 7680
mp 214 7650 7681
intro 7682
mp 201 7451 947
spec 125 1 947
spec 124 5 7685
mp 371 7686 3702
mp 219 7684 7687
mp 4394 4395 7688
intro 7689
intro 7690
gen 7691
gen 7692
mp 205 7683 7693
intro 7694
nz 1
law 7696
+ 5 208
= 7698 1827
+ 1 6
= 7700 1009
= 6 0
imp 7701 7702
+ 1 183
= 7704 13
= 183 5
imp 7705 7706
all 7707
spec 46 208 947
spec 7708 0 7709
spec 7703 5 7710
+ 17 6
= 7712 1
+ 183 5
= 7714 1
subst 7715 5 1827 4752 947
+ 51 13
= 1 7714
+ 1733 5
= 7719 1
+ 51 18
= 7721 231
refl 1060
law 7723
subst 7722 8 13 6394 7724
spec 1758 1 1763
subst 7720 1060 7717 7725 7726
= 7714 13
refl 7
law 7729
subst 7728 6 1106 1843 7730
subst 7715 1759 7717 7727 7731
subst 7718 7 7717 7732 7730
+ 17 1106
= 7734 1
spec 1746 1 1752
subst 7735 1060 7717 7725 7736
= 7712 25
refl 7698
law 7739
subst 7738 208 231 6894 7740
subst 7713 1059 7717 7737 7741
subst 7713 7717 7 7733 7742
subst 7713 7 1827 7716 7743
mp 7699 7711 7744
mp 7651 7697 7745
mp 89 947 7746
intro 7747
gen 7748
mp 194 947 7749
intro 7750
dne 7751
intro 7752
gen 7753
mp 197 7695 7754
intro 7755
spec 5659 1 947
+ 243 5
= 7758 208
subst 343 5 25 4632 1049
= 7758 1
+ 51 42
s 25
s 150
= 1 7764
= 7764 1
+ 42 51
+ 639 51
= 7768 1
+ 1 1733
spec 1061 17 1063
+ 1 1824
+ 5 6825
= 7773 8
spec 3938 51 3939
refl 7772
law 7776
subst 7774 1824 1733 7775 7777
= 4396 1748
spec 22 17 1078
spec 7779 51 7780
subst 7769 7772 7770 7778 7781
subst 7769 7770 7762 7771 7782
s 42
= 1 7768
+ 42 0
s 7786
+ 639 0
s 7788
= 7789 208
add0 42
law 7791
refl 7787
law 7793
subst 7790 7786 42 7792 7794
addS 42 0
law 7796
subst 7769 7787 7784 7795 7797
refl 7767
law 7799
subst 7785 7767 7784 7798 7800
= 7764 208
refl 7763
law 7803
subst 7802 25 42 3940 7804
subst 7766 7784 7767 7801 7805
subst 7766 7767 7762 7783 7806
subst 7765 7763 7762 7807 7804
+ 7515 5
= 7809 1
+ 51 150
= 7811 231
refl 1745
law 7813
subst 7812 25 42 3940 7814
= 7516 7491
spec 1761 17 1762
spec 7816 1 7817
subst 7810 1745 7762 7815 7818
= 7758 13
= 243 1
= 1 6825
= 6825 1
= 7530 208
refl 1830
law 7825
subst 7824 1829 17 3722 7826
addS 17 0
law 7828
subst 7823 1830 183 7827 7829
refl 1824
law 7831
subst 7822 1824 183 7830 7832
subst 7821 1824 1733 7775 7833
refl 184
law 7835
subst 7820 183 1733 7834 7836
subst 7761 1757 7762 7819 7837
subst 7761 7762 7763 7808 7838
subst 7759 25 5 7760 7839
mp 185 7757 7840
intro 7841
mp 5661 947 7842
intro 7843
gen 7844
mp 122 947 7845
intro 7846
dne 7847
intro 7848
gen 7849
gen 7850
mp 191 7756 7851
intro 7852
spec 145 1 947
+ 128 5
= 7855 18
= 4942 128
= 4528 127
imp 7857 7858
= 4540 8
= 4539 5
imp 7860 7861
all 7862
spec 40 128 947
spec 7863 17 7864
spec 7859 5 7865
+ 4528 17
= 7867 1
+ 1 639
+ 148 5
= 1 7870
= 7870 1
+ 577 5
= 7873 1
+ 5 3937
spec 1750 1 1751
spec 32 127 7876
+ 17 4528
= 7878 25
refl 1748
law 7880
subst 7879 128 3937 7494 7881
+ 17 143
= 4405 7883
spec 1874 127 1875
spec 7884 1 7885
subst 7874 1748 7875 7882 7886
subst 7874 7875 7869 7877 7887
= 7870 13
refl 174
law 7890
subst 7889 150 639 4233 7891
subst 7872 4396 7869 7888 7892
subst 7871 174 7869 7893 7891
+ 3937 5
+ 4280 17
= 7896 1
+ 1 150
+ 5 148
= 7899 8
refl 7898
law 7901
subst 7900 150 639 4233 7902
+ 4280 1
= 7904 4925
spec 22 127 1078
spec 7905 5 7906
subst 7897 7898 7869 7903 7907
= 7867 42
refl 7855
law 7910
subst 7909 128 3937 7494 7911
subst 7868 7895 7869 7908 7912
subst 7868 7869 174 7894 7913
subst 7868 174 18 947 7914
mp 7856 7866 7915
mp 129 7854 7916
intro 7917
mp 147 947 7918
intro 7919
gen 7920
mp 177 947 7921
intro 7922
dne 7923
intro 7924
gen 7925
gen 7926
gen 7927
mp 182 7853 7928
intro 7929
* 487 127
+ 7931 1
= 7932 161
imp 7933 89
all 7934
imp 7935 89
* 744 142
+ 7937 1
= 7938 7931
imp 7939 89
all 7940
imp 7941 89
* 5 127
+ 7943 460
+ 7931 7944
= 7945 161
spec 7940 7944 947
* 17 142
+ 7948 64
+ 7937 7949
= 7950 1225
= 1 4553
refl 4541
law 7953
subst 7952 4541 142 947 7954
subst 1528 142 4541 7955 5789
* 4553 5
+ 7948 7957
+ 7937 7958
* 4553 1
= 7959 7960
= 1 4528
refl 128
law 7963
subst 7962 128 17 947 7964
subst 323 17 128 7965 6417
= 7959 1
* 127 487
+ 7943 7968
+ 4909 7969
+ 64 7970
* 4541 128
* 4553 4528
= 1 7973
= 7973 1
* 4287 3937
+ 17 744
* 7977 4280
= 7978 1
+ 64 7943
+ 4909 7968
+ 7980 7981
+ 1223 7948
* 142 744
+ 4915 7984
+ 7983 7985
= 7986 1
+ 7943 7981
+ 64 7988
+ 7948 7985
+ 1223 7990
+ 1223 1
= 7991 7992
+ 7948 4920
+ 7948 1
+ 4915 7995
= 7994 7996
+ 7968 8
+ 7968 1
+ 5 7999
= 7998 8000
all 8001
spec 34 7943 947
spec 8002 4909 8003
spec 7997 7968 8004
refl 7989
law 8006
subst 7993 7988 7970 8005 8007
+ 7983 1
+ 1223 7995
= 8009 8010
* 17 127
+ 8012 5
+ 8013 1
+ 8012 8
= 8014 8015
all 8016
spec 23 64 947
spec 8017 7943 8018
spec 8011 7981 8019
subst 7987 7989 7971 8008 8020
* 5 3937
* 487 3937
+ 8022 8023
* 17 4280
* 744 4280
+ 8025 8026
= 8027 1
+ 7980 8023
+ 7983 8026
= 8030 8009
= 8026 1
+ 581 7931
+ 745 7937
= 8034 1
+ 4909 7931
+ 4915 7937
= 8037 4920
spec 4952 127 4953
refl 8036
law 8040
subst 8038 7931 7968 8039 8041
+ 1 7937
= 8034 8043
refl 8033
law 8045
subst 8044 581 4909 4954 8046
subst 8035 8036 7981 8042 8047
* 744 8
+ 745 747
= 8049 8050
spec 6687 1 6688
spec 8051 127 8052
subst 8032 8033 7981 8048 8053
refl 8029
law 8055
subst 8031 8023 7981 8054 8056
+ 1 8026
= 8027 8058
= 8025 1
+ 59 7943
+ 69 7948
+ 1 7948
= 8062 8063
= 70 1263
spec 66 5 947
spec 8065 1 8066
refl 8061
law 8068
subst 8064 59 64 8067 8069
* 127 8
+ 163 325
= 8071 8072
all 8073
spec 74 5 947
spec 8074 1 8075
spec 72 127 8076
subst 8060 8061 7980 8070 8077
refl 8024
law 8079
subst 8059 8022 7980 8078 8080
subst 8028 8029 7982 8057 8081
* 7977 1
+ 70 747
= 8083 8084
* 150 1
+ 325 59
= 8086 8087
all 8088
spec 80 5 947
spec 8089 487 8090
spec 8085 3937 8091
subst 7979 8024 7982 8082 8092
subst 7979 7982 7971 8021 8093
* 4287 128
* 7977 4528
= 8096 8083
refl 8095
law 8098
subst 8097 128 3937 7494 8099
* 1 4528
= 7973 8101
spec 4010 5 4011
refl 7972
law 8104
subst 8102 4541 4287 8103 8105
subst 7975 8095 7976 8100 8106
subst 7975 7976 7971 8094 8107
subst 7974 7972 7971 8108 8105
+ 4909 7943
+ 64 8110
+ 7968 8111
+ 4915 7948
+ 1223 8113
+ 7984 8114
= 8115 1
+ 7968 8110
+ 64 8117
+ 7984 8113
+ 1223 8119
= 8120 7992
= 8119 1
+ 7968 7943
+ 4909 8123
+ 7984 7948
+ 4915 8125
= 8126 4920
+ 7984 1
+ 1 7984
= 8128 8129
spec 15 7968 947
spec 8130 7943 8131
refl 8124
law 8133
subst 8127 8123 7969 8132 8134
+ 7984 4920
+ 4915 8128
= 8136 8137
* 487 2486
+ 8139 8
+ 8139 1
+ 5 8141
= 8140 8142
all 8143
spec 34 7968 947
spec 8144 4909 8145
spec 8138 7943 8146
subst 8122 8124 7970 8135 8147
refl 8118
law 8149
subst 8121 8117 7970 8148 8150
+ 7984 7992
+ 1223 8128
= 8152 8153
spec 8144 64 8145
spec 8154 8110 8155
subst 8116 8118 7971 8151 8156
* 4541 1
+ 7943 8158
+ 7968 8159
+ 7984 7958
= 8161 8128
= 7958 1
+ 64 4909
+ 7943 8164
+ 1223 4915
+ 7948 8166
= 8167 1
+ 7943 4909
+ 64 8169
+ 7948 4915
+ 1223 8171
= 8172 7992
= 7995 8063
spec 15 7943 947
spec 8174 4909 8175
refl 8170
law 8177
subst 8173 8169 8110 8176 8178
+ 7948 7992
= 8180 8010
spec 8002 64 8003
spec 8181 4909 8182
subst 8168 8170 8111 8179 8183
= 7958 7995
= 7957 1
* 4287 1
* 7977 5
= 8188 1
+ 59 581
+ 69 745
= 8191 1
+ 64 581
+ 1223 745
= 8194 7992
refl 8193
law 8196
subst 8195 581 4909 4954 8197
= 8191 6656
refl 8190
law 8200
subst 8199 59 64 8067 8201
subst 8192 8193 8164 8198 8202
spec 8085 1 8091
subst 8189 8190 8164 8203 8204
= 7957 64
refl 8158
law 8207
subst 8206 4541 4287 8103 8208
subst 8186 8187 8164 8205 8209
refl 8159
law 8211
subst 8185 8158 8164 8210 8212
subst 8163 8165 8111 8184 8213
refl 8160
law 8215
subst 8162 8159 8111 8214 8216
+ 1 7958
= 7959 8218
+ 7931 8159
refl 8220
law 8221
subst 8219 7931 7968 8039 8222
subst 7967 8160 8112 8217 8223
subst 7967 8112 7971 8157 8224
subst 7967 7971 7972 8109 8225
subst 7961 128 17 7966 8226
subst 7951 4541 142 7956 8227
mp 7946 7947 8228
intro 8229
mp 7942 947 8230
intro 8231
gen 8232
mp 131 947 8233
intro 8234
dne 8235
mp 7936 947 8236
intro 8237
gen 8238
mp 146 947 8239
intro 8240
dne 8241
intro 8242
intro 8243
gen 8244
gen 8245
gen 8246
gen 8247
mp 173 7930 8248
intro 8249
+ 487 127
+ 8251 1
= 8252 148
imp 8253 89
all 8254
imp 8255 89
+ 744 142
+ 8257 1
= 8258 8251
imp 8259 89
all 8260
imp 8261 89
+ 8251 8
= 8263 148
spec 8260 8 947
+ 8257 18
= 8266 3937
= 8266 4554
= 8266 1
+ 5 4873
+ 1 8270
+ 4541 128
+ 4553 4528
= 1 8273
= 8273 1
+ 4287 3937
+ 7977 4280
= 8277 1
+ 1 4873
+ 5 8279
spec 32 4873 7876
+ 487 3937
+ 5 8282
+ 744 4280
+ 17 8284
= 8285 25
= 8284 1
+ 1 8251
+ 5 8257
= 8289 8
spec 4010 127 4011
refl 8288
law 8292
subst 8290 8251 4873 8291 8293
+ 2486 8
+ 5 4140
= 8295 8296
all 8297
spec 34 487 947
spec 8298 1 8299
spec 3894 127 8300
subst 8287 8288 8279 8294 8301
refl 8283
law 8303
subst 8286 8282 8279 8302 8304
+ 7977 1
+ 17 3892
= 8306 8307
spec 1874 487 1875
spec 8308 3937 8309
subst 8278 8283 8280 8305 8310
subst 8278 8280 8271 8281 8311
+ 4287 128
+ 7977 4528
= 8314 8306
refl 8313
law 8316
subst 8315 128 3937 7494 8317
+ 1 4528
= 8273 8319
refl 8272
law 8321
subst 8320 4541 4287 8103 8322
subst 8275 8313 8276 8318 8323
subst 8275 8276 8271 8312 8324
subst 8274 8272 8271 8325 8322
+ 4873 13
+ 4883 4367
= 8328 1
+ 1 4287
+ 127 8330
+ 5 7977
+ 142 8332
= 8333 1
+ 127 4287
+ 1 8335
+ 142 7977
+ 5 8337
= 8338 8
+ 142 25
= 8340 7883
spec 7504 5 7505
spec 8341 487 8342
refl 8336
law 8344
subst 8339 8335 8270 8343 8345
spec 7504 1 7505
spec 4926 4287 8347
subst 8334 8336 8271 8346 8348
+ 487 13
+ 127 8350
+ 744 4367
+ 142 8352
= 8353 143
= 8352 1
+ 1 4541
+ 5 4553
= 8357 8
refl 8356
law 8359
subst 8358 4541 4287 8103 8360
spec 3894 5 8300
subst 8355 8356 8330 8361 8362
refl 8351
law 8364
subst 8354 8350 8330 8363 8365
+ 4883 1
+ 142 3892
= 8367 8368
= 6442 7501
all 8370
spec 23 127 947
spec 8371 487 8372
spec 8369 13 8373
subst 8329 8351 8331 8366 8374
subst 8329 8331 8271 8349 8375
+ 4873 8
+ 4883 18
= 8378 8367
refl 8377
law 8380
subst 8379 8 13 6394 8381
+ 1 18
= 8266 8383
refl 8263
law 8385
subst 8384 8251 4873 8291 8386
subst 8269 8377 8327 8382 8387
subst 8269 8327 8271 8376 8388
subst 8269 8271 8272 8326 8389
subst 8268 128 17 7966 8390
subst 8267 4541 142 7956 8391
mp 8264 8265 8392
intro 8393
mp 8262 947 8394
intro 8395
gen 8396
mp 131 947 8397
intro 8398
dne 8399
mp 8256 947 8400
intro 8401
gen 8402
mp 146 947 8403
intro 8404
dne 8405
intro 8406
intro 8407
gen 8408
gen 8409
gen 8410
gen 8411
mp 160 8250 8412
intro 8413
= 4924 17
spec 5223 8 947
+ 487 18
= 8417 1
= 8417 13
= 1 4539
refl 4528
law 8421
subst 8420 4528 127 947 8422
refl 127
law 8424
subst 1500 127 4528 8423 8425
+ 1 4280
+ 4539 5
= 1 8428
= 8428 1
+ 4417 5
= 8431 1
+ 5 4230
spec 32 142 7876
+ 17 4541
= 8435 25
spec 3882 1 3883
refl 4925
law 8438
subst 8436 143 4230 8437 8439
+ 17 3880
= 4418 8441
spec 1874 142 1875
spec 8442 1 8443
subst 8432 4925 8433 8440 8444
subst 8432 8433 8427 8434 8445
= 8428 13
spec 3882 5 3883
refl 4942
law 8449
subst 8447 4528 4280 8448 8450
subst 8430 7904 8427 8446 8451
subst 8429 4942 8427 8452 8450
+ 142 13
+ 487 4367
= 8455 1
+ 5 4539
= 8457 8
refl 8319
law 8459
subst 8458 4528 4280 8448 8460
spec 3895 1 3896
spec 7503 5 8462
subst 8456 8319 8427 8461 8463
= 8417 3880
refl 4924
law 8466
subst 8465 8 13 6394 8467
subst 8418 8454 8427 8464 8468
subst 8418 8427 4942 8453 8469
subst 8419 4528 127 8426 8470
subst 8418 128 17 7966 8471
mp 8415 8416 8472
intro 8473
mp 5225 947 8474
intro 8475
gen 8476
mp 131 947 8477
intro 8478
dne 8479
mp 4460 947 8480
intro 8481
gen 8482
mp 131 947 8483
intro 8484
dne 8485
intro 8486
intro 8487
gen 8488
gen 8489
gen 8490
mp 141 8414 8491
intro 8492
= 1827 1
spec 121 0 947
= 1829 1
subst 8496 5 1 947 1833
mp 8494 8495 8497
intro 8498
intro 8499
gen 8500
gen 8501
mp 126 8493 8502
intro 8503
= 1065 208
spec 115 51 947
= 1 6
subst 8507 208 231 6894 7675
subst 6882 231 208 8508 1071
mp 8505 8506 8509
intro 8510
gen 8511
mp 118 8504 8512
intro 8513
spec 110 1 947
mp 3 8515 5464
intro 8516
gen 8517
mp 113 8514 8518
intro 8519
= 1009 1
spec 105 0 947
mp 8521 8522 6886
intro 8523
gen 8524
mp 108 8520 8525
intro 8526
* 1 0
= 8528 0
spec 100 0 947
mul0 1
law 8531
mp 8529 8530 8532
intro 8533
gen 8534
mp 103 8527 8535
intro 8536
spec 95 1 947
mp 56 8538 1095
intro 8539
gen 8540
mp 98 8537 8541
intro 8542
spec 90 51 947
mp 53 8544 1137
intro 8545
gen 8546
mp 93 8543 8547
intro 8548
* 69 208
* 5 208
* 17 8551
= 8550 8552
imp 84 8553
all 8554
* 59 0
* 5 8528
= 8556 8557
ind 84
* 69 0
= 8560 1
= 2996 70
= 1 2992
refl 8528
law 8564
subst 8563 8528 0 8532 8565
refl 2992
law 8567
subst 8562 0 8528 8566 8568
= 1 2996
subst 8570 2992 0 3004 8568
subst 2214 2992 8557 8569 8571
mul0 59
law 8573
subst 8561 0 8557 8572 8574
mp 8558 8559 8575
* 291 6
= 8577 1
+ 82 69
* 291 5
+ 8580 291
= 8581 1
+ 83 69
* 127 69
+ 8584 291
= 8585 1
+ 59 5
* 17 8587
+ 69 17
* 127 8589
= 8590 325
* 17 6
= 1 8592
mulS 5 1
law 8594
refl 8551
law 8596
subst 8593 8551 8587 8595 8597
refl 8588
law 8599
subst 8591 8587 8551 8598 8600
= 1 8590
* 127 266
+ 8584 325
= 8603 8604
* 142 8
+ 458 460
= 8606 8607
all 8608
spec 74 17 947
spec 8609 59 8610
spec 8605 5 8611
subst 8602 8588 8583 8612 8600
subst 8586 8588 8552 8601 8613
+ 1 291
= 8581 8615
refl 8579
law 8617
subst 8616 82 83 947 8618
subst 8582 8583 8552 8614 8619
mulS 69 1
law 8621
subst 8578 8579 8552 8620 8622
intro 8623
gen 8624
mp 8555 8576 8625
gen 8626
gen 8627
mp 87 8549 8628
intro 8629
* 612 5
= 8631 1
* 1 18
* 5 612
= 8634 1
+ 1263 64
+ 7943 1223
= 8637 1
+ 70 64
+ 163 1223
= 8640 5100
spec 66 1 947
spec 65 5 8642
refl 8639
law 8644
subst 8641 64 59 8643 8645
+ 1 1223
= 8637 8647
spec 65 17 8642
refl 8636
law 8650
subst 8648 1263 70 8649 8651
subst 8638 8639 77 8646 8652
* 5 128
+ 7943 59
= 8654 8655
spec 73 17 1150
spec 8656 5 8657
subst 8635 8636 77 8653 8658
* 612 1
* 1 612
= 8660 8661
spec 66 18 947
spec 8662 1 8663
subst 8632 8633 77 8659 8664
gen 8665
gen 8666
gen 8667
mp 81 8630 8668
intro 8669
* 17 7698
* 17 208
+ 69 8672
= 8671 8673
imp 72 8674
all 8675
* 5 1009
+ 59 2992
= 8677 8678
ind 72
* 17 1827
= 8681 1
= 69 1
+ 59 0
+ 69 0
= 8685 266
refl 8684
law 8687
subst 8686 0 2992 8571 8688
= 1 8685
add0 59
law 8691
subst 8690 8684 59 8692 8688
subst 8683 8684 8678 8689 8693
= 8681 70
refl 8677
law 8696
subst 8695 1009 1 6886 8697
subst 8682 59 8678 8694 8698
mp 8679 8680 8699
* 127 7712
= 8701 1
* 17 9
s 18
* 127 8704
= 8705 1
+ 68 17
* 127 18
+ 8708 127
= 8709 1
+ 71 17
+ 291 163
+ 8712 127
= 8713 1
+ 70 17
+ 69 8715
+ 163 127
+ 291 8717
= 8718 292
* 127 6
= 1 8720
mulS 17 1
law 8722
refl 8672
law 8724
subst 8721 8672 8715 8723 8725
refl 8716
law 8727
subst 8719 8715 8672 8726 8728
+ 8712 1
+ 291 5100
= 8730 8731
+ 1213 1
+ 513 8
= 8733 8734
all 8735
spec 23 69 947
spec 8736 70 8737
spec 8732 17 8738
subst 8714 8716 8673 8729 8739
= 8709 3937
refl 8707
law 8742
subst 8741 68 71 947 8743
subst 8710 8711 8673 8740 8744
mulS 17 8
law 8746
subst 8706 8707 8673 8745 8747
= 8701 325
addS 5 1
law 8750
refl 8671
law 8752
subst 8749 7698 9 8751 8753
subst 8702 8703 8673 8748 8754
intro 8755
gen 8756
mp 8676 8700 8757
gen 8758
gen 8759
mp 75 8670 8760
intro 8761
* 208 5
= 8551 8763
imp 65 8764
all 8765
= 8528 48
ind 65
= 2992 1
subst 1367 48 0 1366 1369
subst 8769 0 48 8770 8532
mp 8767 8768 8771
= 8592 1
= 8589 1
+ 64 5
* 6 17
= 1 8776
spec 62 1 947
spec 61 5 8778
refl 8763
law 8780
subst 8777 8763 8775 8779 8781
= 8589 42
refl 8587
law 8784
subst 8783 59 64 947 8785
subst 8774 8775 8763 8782 8786
subst 8773 8587 8763 8787 8595
intro 8788
gen 8789
mp 8766 8772 8790
gen 8791
mp 67 8762 8792
intro 8793
* 6 208
+ 8551 208
= 8795 8796
imp 61 8797
all 8798
+ 8528 0
= 7260 8800
ind 61
= 7264 1
= 1 2993
add0 8528
law 8805
refl 8800
law 8807
subst 8804 8800 8528 8806 8808
subst 2214 8528 8800 8809 8566
subst 8803 0 8800 8810 7268
mp 8801 8802 8811
* 183 6
= 8813 1
+ 5678 183
= 8815 1
+ 60 6
+ 69 5
+ 8818 183
= 8819 1
+ 60 5
s 8821
+ 8818 17
s 8823
= 8824 1
+ 8587 1
s 8826
+ 8589 5
s 8828
= 8829 1
+ 8587 208
+ 8589 6
= 8832 7700
refl 8831
law 8834
subst 8833 8587 8551 8598 8835
= 1 8832
addS 8587 1
law 8838
subst 8837 8831 8827 8839 8835
subst 8830 8831 8796 8836 8840
= 8824 208
+ 8818 1
+ 266 5
= 8843 8844
+ 5462 1
+ 292 5
= 8846 8847
all 8848
spec 29 59 947
spec 8849 1 8850
spec 8845 5 8851
refl 8822
law 8853
subst 8842 8821 8826 8852 8854
subst 8825 8827 8796 8841 8855
addS 60 5
law 8857
subst 8820 8822 8796 8856 8858
= 8815 7704
subst 8860 58 60 947 7395
subst 8816 8817 8796 8859 8861
mulS 6 1
law 8863
subst 8814 7393 8796 8862 8864
intro 8865
gen 8866
mp 8799 8812 8867
gen 8868
mp 63 8794 8869
intro 8870
* 51 208
= 8872 208
imp 56 8873
all 8874
* 51 0
= 8876 0
ind 56
mul0 51
law 8879
mp 8877 8878 8880
* 51 6
= 8882 1
+ 55 51
+ 1089 51
= 8885 1
+ 55 0
s 8887
+ 1089 0
s 8889
= 8890 1
s 55
s 1089
= 8893 208
refl 8892
law 8895
subst 8894 55 1 947 8896
= 8890 208
add0 55
law 8899
refl 8888
law 8901
subst 8898 8887 55 8900 8902
subst 8891 8892 208 8897 8903
addS 55 0
law 8905
subst 8886 8888 208 8904 8906
mulS 51 1
law 8908
subst 8883 8884 208 8907 8909
intro 8910
gen 8911
mp 8875 8881 8912
mp 57 8871 8913
intro 8914
= 1131 1
+ 8528 1
+ 2992 5
= 8918 1
= 8918 13
refl 8917
law 8921
subst 8920 8528 0 8532 8922
subst 8919 2 1 5464 8923
mulS 1 0
law 8925
subst 8916 8917 1 8924 8926
gen 8927
mp 54 8915 8928
intro 8929
* 0 208
= 8931 0
imp 49 8932
all 8933
* 0 0
= 8935 0
ind 49
mul0 0
law 8938
mp 8936 8937 8939
* 0 6
= 8941 1
+ 48 0
+ 691 0
= 8944 1
add0 48
law 8946
subst 8945 48 0 947 8947
mulS 0 1
law 8949
subst 8942 8943 0 8948 8950
intro 8951
gen 8952
mp 8934 8940 8953
mp 50 8930 8954
intro 8955
= 128 25
imp 8957 3032
= 143 8
imp 8959 3111
all 8960
spec 40 17 947
spec 8961 5 8962
spec 8958 1 8963
= 639 1
spec 14 5 1070
subst 8965 13 8 8966 947
subst 4639 42 8 8967 3940
mp 36 8964 8968
intro 8969
gen 8970
gen 8971
gen 8972
mp 47 8956 8973
intro 8974
+ 17 208
= 8976 7698
imp 8977 37
imp 38 8978
all 8979
= 1827 1009
imp 8981 119
ind 38
subst 8496 1009 1 6886 947
subst 529 1827 1 8984 4752
intro 8985
mp 8982 8983 8986
= 7763 9
inj 25 8
law 8989
+ 127 6
= 8991 1
subst 8992 7698 9 8751 947
= 1 8991
addS 17 1
law 8995
refl 8976
law 8997
subst 8994 8976 7763 8996 8998
subst 7766 8976 9 8993 8999
mp 8988 8990 9000
mp 36 947 9001
intro 9002
intro 9003
gen 9004
mp 8980 8987 9005
gen 9006
gen 9007
mp 41 8975 9008
intro 9009
+ 127 18
= 9011 1
+ 612 5
= 9013 1
+ 4367 1
+ 17 128
= 629 9016
spec 1874 17 1875
spec 9017 1 9018
= 9013 13
refl 19
law 9021
subst 9020 18 4367 4377 9022
subst 9014 9015 31 9019 9023
= 1 9013
+ 612 1
+ 127 25
= 9026 9027
spec 4944 5 4945
spec 9028 1 9029
subst 9025 19 20 9030 9022
subst 9012 19 31 9024 9031
gen 9032
gen 9033
gen 9034
mp 35 9010 9035
intro 9036
+ 17 13
+ 150 17
= 1 9039
spec 4944 1 4945
spec 1873 5 9041
refl 26
law 9043
subst 9040 26 9038 9042 9044
= 9011 128
refl 20
law 9047
subst 9046 8 13 6394 9048
subst 9012 9038 26 9045 9049
subst 9014 20 26 9050 9030
gen 9051
gen 9052
gen 9053
mp 30 9037 9054
intro 9055
+ 18 208
+ 17 7698
= 9057 9058
imp 21 9059
all 9060
+ 8 0
+ 5 1009
= 9062 9063
ind 21
+ 18 0
= 9066 1
= 18 25
= 1 1827
refl 1009
law 9070
subst 9069 1009 1 6886 9071
subst 9068 1 1009 9072 4754
add0 8
law 9074
subst 9067 8 9063 9073 9075
mp 9064 9065 9076
+ 612 6
= 9078 1
s 19
s 9013
= 9081 1
s 20
s 9011
= 9084 1
+ 17 9
+ 127 8704
= 9087 128
= 1 7712
subst 9089 7698 9 8751 7740
refl 9086
law 9091
subst 9088 9 7698 9090 9092
= 1 9087
addS 17 8
law 9095
subst 9094 9086 9083 9096 9092
subst 9085 9086 9058 9093 9097
= 9081 208
refl 9080
law 9100
subst 9099 19 20 947 9101
subst 9082 9083 9058 9098 9102
addS 18 1
law 9104
subst 9079 9080 9058 9103 9105
intro 9106
gen 9107
mp 9061 9077 9108
gen 9109
gen 9110
mp 24 9056 9111
intro 9112
+ 208 5
= 7698 9114
imp 14 9115
all 9116
= 1009 2
ind 14
= 1 6432
refl 2
law 9121
subst 9120 2 1 5464 9122
subst 8494 1 2 9123 6886
mp 9118 9119 9124
= 8704 1
s 13
+ 6 17
= 1 9128
spec 11 1 947
spec 10 5 9130
refl 9114
law 9132
subst 9129 9114 9127 9131 9133
= 8704 208
refl 9
law 9136
subst 9135 8 13 947 9137
subst 9126 9127 9114 9134 9138
subst 7713 9 9114 9139 8751
intro 9140
gen 9141
mp 9117 9125 9142
gen 9143
mp 16 9113 9144
intro 9145
+ 6 208
s 7698
= 9147 9148
imp 10 9149
all 9150
+ 208 0
= 9152 6883
ind 10
+ 6 0
= 9155 1
subst 7653 1 1009 9072 7675
add0 208
law 9158
subst 9156 208 6883 9157 9159
mp 9153 9154 9160
+ 183 6
= 9162 1
s 7
s 7714
= 9165 1
s 9
s 8704
= 9168 208
refl 9167
law 9170
subst 9169 9 7698 9090 9171
= 9165 208
refl 9164
law 9174
subst 9173 7 9 947 9175
subst 9166 9167 9148 9172 9176
addS 6 1
law 9178
subst 9163 9164 9148 9177 9179
intro 9180
gen 9181
mp 9151 9161 9182
gen 9183
mp 12 9146 9184
intro 9185
+ 0 208
= 9187 208
imp 3 9188
all 9189
= 2999 0
ind 3
mp 9191 9192 3001
+ 0 6
= 9194 1
s 2
s 6432
= 9197 208
refl 9196
law 9199
subst 9198 2 1 947 9200
addS 0 1
law 9202
subst 9195 9196 208 9201 9203
intro 9204
gen 9205
mp 9190 9193 9206
mp 4 9186 9207"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0))))) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) :=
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
