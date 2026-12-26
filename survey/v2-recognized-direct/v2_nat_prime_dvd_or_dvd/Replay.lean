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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
v n2
* 28 11
= 27 29
imp 30 7
all 31
imp 32 7
= 27 28
imp 34 7
all 35
imp 36 7
imp 37 7
= 27 11
imp 39 7
all 40
imp 41 7
imp 38 42
imp 33 43
imp 26 44
all 45
all 46
all 47"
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
s 51
+ 825 1
= 826 122
imp 827 89
all 828
imp 829 89
imp 765 89
imp 831 310
imp 372 832
all 833
imp 834 89
imp 830 835
imp 836 89
imp 398 89
imp 838 406
imp 792 839
imp 839 792
imp 841 89
imp 840 842
imp 843 89
imp 837 844
all 845
all 846
all 847
= 826 137
imp 849 89
all 850
imp 851 89
= 1 137
imp 831 853
imp 507 854
all 855
imp 856 89
imp 852 857
imp 858 89
= 469 158
imp 860 89
all 861
imp 862 89
imp 494 89
= 469 5
imp 865 89
all 866
imp 867 89
imp 864 868
imp 863 869
imp 869 863
imp 871 89
imp 870 872
imp 873 89
imp 859 874
= 826 433
imp 876 89
all 877
imp 878 89
= 1 433
imp 831 880
imp 729 881
all 882
imp 883 89
imp 879 884
imp 885 89
= 436 69
imp 887 89
all 888
imp 889 89
= 436 17
imp 891 89
all 892
imp 893 89
imp 894 89
= 436 5
imp 896 89
all 897
imp 898 89
imp 895 899
imp 890 900
imp 900 890
imp 902 89
imp 901 903
imp 904 89
imp 886 905
all 906
hyp
spec 847 17 908
spec 907 5 909
spec 875 1 910
mp 837 911 908
mp 840 908 908
intro 913
intro 914
mp 843 912 915
intro 916
dne 917
mp 792 918 908
intro 919
intro 920
gen 921
gen 922
gen 923
intro 924
imp 792 406
imp 406 792
imp 927 89
imp 926 928
imp 372 797
all 930
imp 507 765
imp 249 932
all 933
= 59 156
imp 935 89
all 936
imp 937 89
imp 938 249
imp 249 938
imp 940 89
imp 939 941
imp 942 89
imp 934 943
all 944
spec 823 5 908
spec 945 1 946
spec 821 17 947
mp 856 908 908
intro 949
intro 950
mp 858 908 951
intro 952
dne 953
spec 855 1 954
mp 372 955 908
mp 831 956 908
subst 372 1 122 957 908
mp 494 908 958
intro 959
dne 960
intro 961
intro 962
gen 963
mp 931 948 964
mp 926 908 908
intro 966
intro 967
mp 929 965 968
intro 969
dne 970
mp 792 971 908
intro 972
intro 973
mp 840 908 974
= 1 69
* 1 17
= 70 977
spec 66 5 908
spec 978 1 979
refl 59
law 981
subst 976 59 64 980 982
= 469 17
imp 984 89
all 985
imp 986 89
= 469 69
imp 988 89
all 989
imp 990 89
imp 987 991
imp 894 890
all 993
spec 795 17 908
spec 994 1 995
spec 992 5 996
mp 838 908 908
mp 406 997 998
subst 868 64 59 983 999
mp 792 908 1000
intro 1001
imp 494 863
spec 994 5 995
spec 1003 1 1004
mp 398 1005 908
mp 792 908 1006
intro 1007
mp 838 1002 1008
intro 1009
dne 1010
intro 1011
mp 841 975 1012
intro 1013
intro 1014
gen 1015
gen 1016
gen 1017
mp 848 925 1018
intro 1019
imp 753 249
imp 249 753
imp 1022 89
imp 1021 1023
* 122 137
= 59 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 368
imp 368 1029
imp 1031 89
imp 1030 1032
imp 1033 89
imp 934 1034
imp 938 372
imp 372 938
imp 1037 89
imp 1036 1038
imp 1039 89
imp 799 1040
all 1041
spec 811 5 908
spec 1042 17 1043
spec 1035 1 1044
mp 815 1045 908
mp 1021 908 908
intro 1047
intro 1048
mp 1024 1046 1049
intro 1050
dne 1051
* 5 17
* 1 122
= 316 1054
spec 66 17 908
spec 1055 5 1056
subst 429 69 1053 1057 908
mp 753 1052 1058
intro 1059
mp 816 908 1060
= 1 536
refl 69
law 1063
subst 1062 69 1053 1057 1064
= 70 122
imp 1066 89
all 1067
imp 1068 89
= 70 158
imp 1070 89
all 1071
imp 1072 89
imp 1069 1073
spec 795 1 908
spec 794 5 1075
spec 1074 17 1076
mp 249 1077 908
subst 429 1053 69 1065 1078
intro 1079
mp 817 1061 1080
intro 1081
intro 1082
gen 1083
gen 1084
gen 1085
mp 824 1020 1086
intro 1087
* 17 51
spec 53 17 908
= 59 158
imp 1091 89
all 1092
imp 1093 89
imp 368 776
imp 249 1095
all 1096
imp 1097 89
imp 772 1098
imp 1099 89
imp 1100 89
imp 97 1101
imp 1102 89
= 55 122
imp 1104 89
all 1105
imp 1106 89
imp 372 776
imp 368 1108
all 1109
imp 1110 89
imp 1107 1111
imp 1112 89
imp 1113 89
imp 772 1114
imp 1115 89
= 59 594
imp 1117 89
all 1118
imp 1119 89
* 137 51
= 59 1121
imp 1122 89
all 1123
imp 1124 89
imp 1120 1125
imp 938 1126
imp 1116 1127
= 55 137
imp 1129 89
all 1130
imp 1131 89
imp 507 776
imp 372 1133
all 1134
imp 1135 89
imp 1132 1136
imp 1137 89
imp 1138 89
imp 1107 1139
imp 1140 89
= 59 1089
imp 1142 89
all 1143
imp 1144 89
imp 748 1145
imp 753 1146
imp 1141 1147
all 1148
imp 729 372
imp 507 1150
all 1151
imp 1152 89
imp 720 1153
imp 1154 89
imp 1155 89
imp 724 1156
imp 1157 89
imp 743 753
imp 748 1159
imp 1158 1160
all 1161
all 1162
spec 760 1 908
spec 759 5 1164
spec 1163 51 1165
spec 1149 17 1166
spec 1128 1 1167
spec 787 1 908
spec 786 5 1169
mp 799 1170 908
mp 1103 1168 1171
= 977 70
spec 1092 17 908
= 1 158
spec 1055 1 1056
refl 70
law 1177
subst 1175 70 977 1176 1178
mp 1173 1174 1179
intro 1180
mp 1094 1172 1181
mp 803 1182 908
subst 429 1089 17 1090 1183
intro 1184
mp 804 908 1185
= 70 137
imp 1187 89
all 1188
imp 1189 89
= 70 467
imp 1191 89
all 1192
imp 1193 89
imp 1190 1194
spec 794 17 1075
spec 1195 5 1196
mp 368 1197 908
intro 1198
mp 805 1186 1199
intro 1200
intro 1201
gen 1202
gen 1203
gen 1204
mp 812 1088 1205
intro 1206
= 469 536
imp 1208 89
all 1209
imp 1210 89
* 122 64
= 1212 69
spec 1209 64 908
* 137 1053
= 1215 1
* 316 5
* 467 17
= 1218 977
refl 1217
law 1220
subst 1219 316 17 908 1221
= 1 1218
* 467 1
* 137 59
= 1224 1225
* 434 1
* 433 59
= 1227 1228
all 1229
spec 86 122 908
spec 1230 1 1231
spec 1226 5 1232
subst 1223 1217 1212 1233 1221
subst 1216 1217 69 1222 1234
mp 1213 1214 1235
intro 1236
mp 1211 908 1237
intro 1238
gen 1239
mp 397 908 1240
intro 1241
dne 1242
intro 1243
gen 1244
gen 1245
gen 1246
mp 796 1207 1247
intro 1248
spec 97 5 908
mp 772 908 1250
spec 97 1 908
mp 97 908 1252
spec 763 1 908
spec 762 51 1254
spec 930 1 908
mp 368 1256 908
mp 249 1257 908
mp 765 1255 1258
intro 1259
intro 1260
gen 1261
mp 779 1253 1262
intro 1263
mp 782 1251 1264
intro 1265
intro 1266
gen 1267
gen 1268
mp 788 1249 1269
intro 1270
spec 92 5 908
subst 406 5 1 908 1272
intro 1273
gen 1274
gen 1275
mp 764 1271 1276
intro 1277
imp 334 89
* 122 725
= 59 1280
imp 1281 89
all 1282
imp 1283 89
* 122 433
= 59 1285
imp 1286 89
all 1287
imp 1288 89
v n7
* 137 1290
= 59 1291
imp 1292 89
all 1293
imp 1294 89
* 137 725
= 59 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 249
imp 1295 1301
all 1302
imp 1303 89
imp 1289 1304
imp 1305 89
imp 1306 89
imp 1284 1307
imp 1308 89
imp 1309 89
all 1310
v n8
* 433 1312
= 59 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 373
all 1318
imp 1319 89
imp 249 1320
imp 1321 89
imp 1322 89
imp 1295 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
* 5 122
* 5 137
spec 695 1330 908
spec 1328 1329 1331
= 70 1025
imp 1333 89
all 1334
imp 1335 89
= 316 1285
imp 1337 89
all 1338
imp 1339 89
= 316 1280
imp 1341 89
all 1342
imp 1343 89
mp 1306 908 908
intro 1345
intro 1346
mp 1308 908 1347
intro 1348
dne 1349
mp 1303 908 908
intro 1351
intro 1352
mp 1305 1350 1353
intro 1354
dne 1355
spec 1302 17 1356
= 739 739
spec 1342 433 908
refl 739
law 1360
mp 1358 1359 1361
intro 1362
mp 1344 1357 1363
= 744 744
spec 1338 137 908
refl 744
law 1367
mp 1365 1366 1368
intro 1369
mp 1340 1364 1370
* 137 433
= 316 1372
imp 1373 89
all 1374
imp 1375 89
= 70 1372
imp 1377 89
all 1378
imp 1379 89
imp 406 868
imp 494 1381
imp 429 899
imp 894 1383
all 1384
spec 700 17 908
spec 1385 5 1386
spec 1382 1025 1387
= 316 1296
imp 1389 89
all 1390
imp 1391 89
= 316 1291
imp 1393 89
all 1394
imp 1395 89
* 433 1290
= 59 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 368
imp 1317 1402
= 70 1296
imp 1404 89
all 1405
imp 1406 89
all 1403
imp 1408 89
imp 1407 1409
= 70 1291
imp 1411 89
all 1412
imp 1413 89
imp 1410 89
imp 1415 89
imp 1414 1416
mp 1415 908 908
intro 1418
intro 1419
mp 1417 908 1420
intro 1421
dne 1422
mp 1408 908 908
intro 1424
intro 1425
mp 1410 1423 1426
intro 1427
dne 1428
spec 1403 17 1429
mp 1396 1430 908
mp 1392 1431 908
mp 398 1388 1432
* 433 725
= 59 1434
imp 1435 89
all 1436
imp 1437 89
* 433 17
* 1439 1
= 1440 434
imp 1441 89
all 1442
imp 1443 89
imp 429 1444
* 725 17
* 1446 1
* 725 5
= 1447 1448
imp 1449 89
all 1450
imp 1451 89
imp 429 1452
all 1453
spec 709 122 908
spec 1454 1 1455
spec 1445 137 1456
= 59 1290
imp 1458 89
all 1459
imp 1460 89
= 59 1312
imp 1462 89
all 1463
imp 1464 89
imp 1461 729
imp 1465 1466
= 436 725
imp 1468 89
all 1469
imp 1470 89
all 1467
imp 1472 89
imp 1471 1473
= 436 1290
imp 1475 89
all 1476
imp 1477 89
imp 1474 89
imp 1479 89
imp 1478 1480
mp 1479 908 908
intro 1482
intro 1483
mp 1481 908 1484
intro 1485
dne 1486
mp 1472 908 908
intro 1488
intro 1489
mp 1474 1487 1490
intro 1491
dne 1492
spec 1467 1 1493
= 1224 1291
imp 1495 89
all 1496
imp 1497 89
imp 647 89
= 137 0
imp 1500 89
imp 1444 429
imp 1501 1502
= 433 0
imp 1504 89
imp 1452 429
imp 1505 1506
all 1507
spec 715 122 908
spec 1508 1 1509
spec 1503 725 1510
mp 1499 1511 908
= 1 467
refl 316
law 1514
subst 1513 316 5 908 1515
mp 1414 908 908
intro 1517
intro 1518
mp 1417 908 1519
intro 1520
dne 1521
subst 1317 5 316 1516 1522
mp 1498 1512 1523
mp 1461 1494 1524
= 1224 1296
imp 1526 89
all 1527
imp 1528 89
spec 1503 433 1510
mp 1499 1530 908
mp 1407 908 908
intro 1532
intro 1533
mp 1410 1423 1534
intro 1535
dne 1536
subst 1401 5 316 1516 1537
mp 1529 1531 1538
mp 729 1525 1539
mp 507 1457 1540
subst 1438 316 5 908 1541
mp 1380 1433 1542
mp 1376 908 1543
intro 1544
gen 1545
mp 405 1371 1546
intro 1547
dne 1548
mp 1336 908 1549
intro 1550
gen 1551
mp 1311 1332 1552
intro 1553
dne 1554
mp 753 908 1555
intro 1556
= 1 749
= 1054 0
refl 5
law 1560
subst 335 5 0 908 1561
spec 49 17 908
subst 1559 0 5 1562 1563
refl 1053
law 1565
subst 1558 1053 0 1564 1566
spec 102 1 908
subst 429 0 1053 1567 1568
mp 753 908 1569
intro 1570
mp 1279 1557 1571
intro 1572
dne 1573
intro 1574
intro 1575
intro 1576
gen 1577
gen 1578
gen 1579
gen 1580
gen 1581
mp 761 1278 1582
intro 1583
spec 396 1 908
= 137 203
imp 1586 89
all 1587
spec 208 122 908
mp 1499 1589 908
= 158 17
* 158 203
= 1592 230
* 156 203
* 122 203
= 1594 1595
= 156 122
imp 1596 1597
* 433 122
* 1599 203
= 1600 231
= 1599 5
imp 1601 1602
all 1603
spec 239 158 908
spec 1604 17 1605
spec 1598 1 1606
* 156 1
= 1608 316
* 156 433
= 1610 1
* 594 5
* 433 137
* 1613 17
= 1614 1
* 1 433
= 436 1616
spec 66 137 908
spec 1617 17 1618
subst 1615 156 744 1619 908
* 5 1025
= 1 1614
* 1025 5
* 1372 17
= 1624 1
* 122 1330
* 137 739
= 1627 1
* 1329 137
* 744 1
* 17 469
= 1630 1631
* 158 1
* 122 59
= 1633 1634
all 1635
spec 86 5 908
spec 1636 122 1637
spec 1632 137 1638
* 158 137
= 1610 1616
* 1 137
= 469 1642
spec 66 122 908
spec 1643 5 1644
refl 1640
law 1646
subst 1641 158 1329 1645 1647
= 1 1610
* 137 70
= 1608 1650
spec 1230 5 1231
spec 1651 137 1652
subst 1649 1640 1626 1653 1647
subst 1628 1640 1629 1648 1654
subst 1628 1629 1621 1639 1655
* 122 467
* 137 1439
= 1658 469
spec 1617 5 1618
refl 1657
law 1661
subst 1659 467 1330 1660 1662
* 1372 1
* 137 436
= 1664 1665
spec 1230 137 1231
spec 1666 5 1667
subst 1625 1657 1626 1663 1668
subst 1625 1626 1621 1656 1669
= 1614 977
spec 1617 122 1618
refl 1612
law 1673
subst 1671 594 1025 1672 1674
subst 1615 1623 1621 1670 1675
subst 1622 1612 1621 1676 1674
subst 1611 1629 1621 1639 1648
subst 1611 1621 1612 1677 1678
subst 1611 1612 744 1620 1679
subst 1609 137 203 908 1680
mp 1593 1607 1681
mp 1591 908 1682
intro 1683
gen 1684
mp 1588 1590 1685
intro 1686
dne 1687
mp 426 1585 1688
intro 1689
mp 398 908 1690
intro 1691
gen 1692
mp 705 908 1693
intro 1694
dne 1695
intro 1696
intro 1697
gen 1698
gen 1699
gen 1700
mp 716 1584 1701
intro 1702
* 594 1
= 1704 156
imp 1705 89
all 1706
imp 1707 89
spec 1706 1 908
= 1612 1
* 122 70
* 137 158
= 1712 469
refl 1711
law 1714
subst 1713 70 5 908 1715
* 1 749
= 1 1712
= 1712 1
* 122 977
* 137 1329
= 1721 1
* 1 536
* 5 594
= 1724 59
spec 1643 17 1644
refl 1723
law 1727
subst 1725 536 749 1726 1728
* 1054 17
* 1330 1
* 5 469
= 1731 1732
spec 86 1 908
spec 85 122 1734
spec 1733 17 1735
* 316 17
* 467 122
= 1738 1054
spec 1643 1 1644
refl 1737
law 1741
subst 1739 316 1054 1740 1742
= 1 1738
spec 1226 17 1232
subst 1744 1737 1720 1745 1742
subst 1722 1737 1730 1743 1746
subst 1722 1730 1723 1736 1747
subst 1722 1723 1717 1729 1748
subst 1713 70 977 1176 1715
subst 1719 1720 1717 1749 1750
subst 1718 1711 1717 1751 1715
* 749 1
= 1623 1
* 17 1054
= 1626 1
* 977 122
* 1329 1
* 5 316
= 1758 1759
spec 85 17 1734
spec 1760 122 1761
* 70 122
= 1640 1642
refl 1763
law 1765
subst 1764 70 977 1176 1766
= 1 1640
all 1226
spec 86 17 908
spec 1769 1 1770
spec 1635 122 1771
subst 1768 1763 1755 1772 1766
subst 1756 1763 1757 1767 1773
subst 1756 1757 1717 1762 1774
* 17 316
= 1657 316
refl 1776
law 1778
subst 1777 316 1054 1740 1779
* 1025 1
* 122 469
= 1781 1782
spec 1769 122 1770
spec 1783 1 1784
subst 1754 1776 1755 1780 1785
subst 1754 1755 1717 1775 1786
= 1612 64
refl 702
law 1789
subst 1788 536 749 1726 1790
subst 1710 1753 1717 1787 1791
subst 1710 1717 1711 1752 1792
subst 1710 1711 158 1716 1793
mp 703 1709 1794
intro 1795
mp 1708 908 1796
intro 1797
gen 1798
mp 428 908 1799
intro 1800
dne 1801
intro 1802
gen 1803
gen 1804
gen 1805
mp 710 1703 1806
intro 1807
= 436 122
imp 1809 89
all 1810
imp 1811 89
= 1225 17
spec 1810 59 908
* 433 69
= 1815 1
* 1439 5
= 1817 1
= 1817 64
refl 1224
law 1820
subst 1819 467 122 908 1821
subst 1818 316 17 908 1822
= 1 1817
* 433 70
= 1440 1825
* 1448 1
* 725 59
= 1827 1828
all 1829
spec 86 137 908
spec 1830 5 1831
spec 1826 1 1832
subst 1824 1224 1225 1833 1821
subst 1816 1224 17 1823 1834
mp 1813 1814 1835
intro 1836
mp 1812 908 1837
intro 1838
gen 1839
mp 397 908 1840
intro 1841
dne 1842
mp 987 908 1843
intro 1844
gen 1845
mp 397 908 1846
intro 1847
dne 1848
intro 1849
intro 1850
gen 1851
gen 1852
gen 1853
mp 701 1808 1854
intro 1855
= 25 17
imp 1857 89
all 1858
imp 1859 89
= 123 122
imp 1861 89
all 1862
imp 1863 89
imp 507 373
all 1865
imp 1866 89
imp 249 1867
imp 1868 89
imp 1869 89
imp 372 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1864 1875
= 25 137
imp 1877 89
all 1878
imp 1879 89
imp 1880 690
all 1881
spec 693 5 908
spec 1882 5 1883
spec 1876 1 1884
spec 107 5 908
mp 1860 1885 1886
gen 1887
gen 1888
mp 696 1856 1889
intro 1890
= 25 272
imp 1892 89
all 1893
imp 1894 89
imp 1895 690
all 1896
all 1897
imp 693 1898
all 1899
= 25 0
imp 1901 89
all 1902
imp 1903 89
imp 1904 690
all 1905
all 1906
ind 693
imp 368 250
all 1909
imp 1910 89
imp 92 1911
imp 1912 89
imp 1913 89
imp 249 1914
imp 1915 89
spec 688 1 908
= 70 17
imp 1918 89
all 1919
imp 1920 89
imp 368 368
imp 249 1922
all 1923
imp 1924 89
imp 1921 1925
imp 1926 89
imp 1927 89
imp 429 1928
imp 1929 89
spec 244 5 908
mp 1904 1931 908
subst 335 5 0 1932 1561
spec 258 1 908
subst 1930 0 5 1933 1934
mp 1916 1917 1935
intro 1936
intro 1937
gen 1938
gen 1939
mp 1907 1908 1940
= 1 5
imp 309 1942
= 317 17
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 294 1948
imp 1949 89
imp 315 1950
imp 1951 89
imp 1943 1952
imp 1953 89
imp 1954 89
all 1955
spec 360 1 908
spec 359 5 1957
imp 677 89
all 1959
imp 1960 89
imp 524 89
all 1962
= 8 137
imp 1964 89
all 1965
imp 1966 89
= 25 433
imp 1968 89
all 1969
imp 1970 89
imp 1971 690
= 25 725
imp 1973 89
all 1974
imp 1975 89
imp 1976 690
all 1977
spec 1978 1 908
spec 1972 17 1979
= 7 567
imp 1981 89
all 1982
imp 1983 89
spec 363 1 908
spec 362 122 1985
= 123 567
imp 1987 89
all 1988
imp 1989 89
= 138 5
imp 1991 89
all 1992
imp 1993 89
imp 1994 196
imp 657 1995
= 589 17
imp 1997 89
all 1998
imp 1999 89
= 589 5
imp 2001 89
all 2002
imp 2003 89
imp 118 2004
imp 2000 2005
all 2006
spec 135 203 908
spec 2007 17 2008
spec 1996 272 2009
mp 1951 908 908
intro 2011
intro 2012
mp 1953 908 2013
intro 2014
dne 2015
= 0 17
imp 2017 89
= 2 122
imp 2019 89
all 2020
imp 2021 89
= 0 1
imp 2023 89
imp 2024 264
imp 112 2025
spec 220 0 908
spec 2026 17 2027
spec 112 17 908
mp 2022 2028 2029
refl 0
law 2031
subst 201 0 17 908 2032
mp 309 908 2033
intro 2034
mp 2018 2030 2035
mp 315 2016 2036
mp 294 908 908
intro 2038
intro 2039
mp 1949 2037 2040
intro 2041
dne 2042
mp 294 2010 2043
mp 1990 2044 908
mp 1984 1986 2045
mp 1967 1980 2046
imp 729 508
all 2048
imp 2049 89
imp 372 2050
imp 2051 89
imp 2052 89
imp 507 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
spec 2056 1 908
= 17 122
imp 1500 2060
= 260 433
imp 2062 89
all 2063
imp 2064 89
+ 436 122
= 2066 137
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 593 2071
imp 2072 89
imp 2065 2073
imp 2074 89
imp 2061 2075
imp 2076 89
imp 729 249
imp 372 2078
all 2079
imp 2080 89
imp 507 2081
imp 2082 89
imp 2083 89
imp 368 2084
imp 2085 89
imp 2086 2055
imp 2077 2087
= 5 137
imp 1504 2089
= 260 725
imp 2091 89
all 2092
imp 2093 89
= 179 725
imp 2095 89
all 2096
imp 2097 89
* 725 1
+ 2099 17
= 2100 433
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
imp 2094 2107
imp 2108 89
imp 2090 2109
imp 2110 89
imp 1461 249
imp 368 2112
all 2113
imp 2114 89
imp 729 2115
imp 2116 89
imp 2117 89
imp 249 2118
imp 2119 89
imp 1461 2078
all 2121
imp 2122 89
imp 507 2123
imp 2124 89
imp 2125 89
imp 729 2126
imp 2127 89
imp 2120 2128
imp 2111 2129
all 2130
= 725 0
imp 2132 648
= 260 1290
imp 2134 89
all 2135
imp 2136 89
= 179 1290
imp 2138 89
all 2139
imp 2140 89
* 1290 1
+ 2142 17
= 2143 122
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2137 2150
imp 2151 89
imp 2133 2152
imp 2153 89
imp 1465 249
imp 368 2155
all 2156
imp 2157 89
imp 1461 2158
imp 2159 89
imp 2160 89
imp 249 2161
imp 2162 89
imp 1465 382
all 2164
imp 2165 89
imp 368 2166
imp 2167 89
imp 2168 89
imp 1461 2169
imp 2170 89
imp 2163 2171
imp 2154 2172
all 2173
all 2174
spec 682 122 908
spec 2175 17 2176
spec 2131 5 2177
spec 2088 1 2178
mp 669 2179 908
mp 524 2180 908
mp 677 2059 2181
intro 2182
mp 2058 908 2183
intro 2184
gen 2185
mp 1963 2047 2186
intro 2187
dne 2188
mp 1961 908 2189
intro 2190
gen 2191
mp 1956 1958 2192
intro 2193
dne 2194
mp 690 908 2195
intro 2196
subst 1930 0 5 1562 1934
mp 1916 1917 2198
intro 2199
mp 690 908 2200
intro 2201
mp 1279 2197 2202
intro 2203
dne 2204
intro 2205
gen 2206
gen 2207
intro 2208
gen 2209
mp 1900 1941 2210
mp 694 1891 2211
intro 2212
imp 507 2078
all 2214
imp 2215 89
imp 507 2216
imp 2217 89
imp 2218 89
imp 372 2219
imp 2220 89
imp 2221 2055
imp 729 373
all 2223
imp 2224 89
imp 249 2225
imp 2226 89
imp 2227 89
imp 507 2228
imp 2229 89
imp 368 2078
all 2231
imp 2232 89
imp 507 2233
imp 2234 89
imp 2235 89
imp 249 2236
imp 2237 89
imp 2230 2238
all 2239
spec 393 17 908
spec 2240 122 2241
spec 2222 1 2242
+ 137 436
= 445 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
+ 137 1448
+ 433 2099
= 2252 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2086 2221
imp 2260 2261
* 1290 5
+ 433 2263
+ 122 2142
= 2264 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 507 2112
all 2273
imp 2274 89
imp 729 2275
imp 2276 89
imp 2277 89
imp 372 2278
imp 2279 89
imp 2280 2120
imp 2272 2281
all 2282
* 1312 5
+ 137 2284
* 1312 1
+ 122 2286
= 2285 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 372 2155
all 2295
imp 2296 89
imp 1461 2297
imp 2298 89
imp 2299 89
imp 368 2300
imp 2301 89
imp 2302 2163
imp 2294 2303
all 2304
all 2305
spec 529 122 908
spec 2306 5 2307
spec 2283 17 2308
spec 2262 1 2309
imp 1500 310
+ 436 5
= 2312 137
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 603 2317
imp 2318 89
imp 2065 2319
imp 2320 89
imp 2311 2321
imp 2322 89
+ 17 1448
= 2324 2253
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2323 2331
imp 334 853
= 345 433
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 344 2338
imp 2339 89
imp 340 2340
imp 2341 89
imp 2333 2342
imp 2343 89
+ 725 316
= 417 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2344 2352
all 2353
spec 645 17 908
spec 2354 122 2355
spec 2332 5 2356
mp 669 2357 908
mp 2251 2310 2358
mp 524 2359 908
mp 516 2243 2360
intro 2361
intro 2362
gen 2363
gen 2364
gen 2365
gen 2366
mp 683 2213 2367
intro 2368
imp 309 201
+ 158 1
= 2371 137
imp 2372 89
imp 535 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 315 2378
imp 2379 89
imp 2370 2380
imp 2381 89
imp 2382 89
all 2383
= 295 433
imp 2385 89
imp 294 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 340 2391
imp 2392 89
imp 554 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
spec 562 17 908
spec 2398 5 2399
+ 433 469
= 468 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
spec 2406 1 908
+ 5 70
* 17 0
+ 122 2411
= 2410 2412
spec 637 0 908
= 417 1
+ 158 17
= 2416 1
* 122 0
+ 137 2418
= 1 2419
= 2419 1
+ 122 0
add0 122
law 2423
= 2419 138
mul0 17
law 2426
refl 2412
law 2428
subst 2425 2411 0 2427 2429
subst 2421 2422 122 2424 2430
subst 2420 2412 122 2431 2429
= 5 122
imp 309 2433
= 179 122
imp 2435 89
all 2436
imp 2437 89
+ 316 17
= 2439 137
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 315 2446
imp 2447 89
imp 2434 2448
imp 2449 89
imp 647 334
= 157 433
imp 2452 89
imp 603 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 653 2458
imp 2459 89
imp 2451 2460
imp 2461 89
imp 647 853
+ 469 5
= 2464 433
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 535 2469
imp 2470 89
imp 653 2471
imp 2472 89
imp 2463 2473
imp 2474 89
imp 2475 2372
imp 2462 2476
imp 1500 334
= 7 725
imp 2479 89
all 2480
imp 2481 89
+ 1439 1
= 2483 725
imp 2484 89
imp 2482 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2065 2490
imp 2491 89
imp 2478 2492
imp 2493 89
imp 1500 880
= 2312 725
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 603 2500
imp 2501 89
imp 2065 2502
imp 2503 89
imp 2495 2504
imp 2505 89
imp 2506 605
imp 2494 2507
all 2508
= 537 1290
imp 2510 89
imp 535 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 315 2516
imp 2517 89
imp 531 2518
imp 2519 89
= 1 725
imp 309 2521
= 317 1290
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 294 2527
imp 2528 89
imp 315 2529
imp 2530 89
imp 2522 2531
imp 2532 89
= 295 725
imp 2533 2534
imp 2520 2535
all 2536
all 2537
spec 633 122 908
spec 2538 17 2539
spec 2509 1 2540
spec 2477 5 2541
mp 2382 2542 908
mp 2450 2543 908
subst 2417 122 2412 2432 2544
+ 977 5
= 1 2416
= 2416 42
refl 345
law 2549
subst 2548 70 977 1176 2550
subst 2547 345 2546 2551 2550
+ 5 977
= 25 42
spec 15 5 908
spec 2554 977 2555
= 417 25
refl 2410
law 2558
subst 2557 70 977 1176 2559
subst 2415 2553 2546 2556 2560
subst 2415 2546 345 2552 2561
subst 2415 345 2412 2545 2562
mp 2413 2414 2563
intro 2564
mp 639 2409 2565
intro 2566
mp 2408 908 2567
intro 2568
gen 2569
mp 2384 2400 2570
intro 2571
dne 2572
intro 2573
gen 2574
gen 2575
gen 2576
mp 646 2369 2577
intro 2578
imp 647 309
+ 594 1
= 2581 433
imp 2582 89
imp 603 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 653 2588
imp 2589 89
imp 2580 2590
imp 2591 89
imp 2475 541
imp 2592 2593
imp 653 2594
imp 2506 608
imp 2494 2596
imp 2065 2597
all 2598
imp 2534 89
imp 294 2600
imp 2601 89
imp 2533 2602
imp 2520 2603
imp 315 2604
all 2605
all 2606
spec 627 122 908
spec 2607 17 2608
spec 2599 5 2609
spec 2595 1 2610
mp 315 2611 2036
mp 548 2612 908
mp 328 2613 908
mp 296 908 908
intro 2615
intro 2616
mp 298 2614 2617
intro 2618
dne 2619
mp 296 908 2620
intro 2621
+ 536 5
= 2623 1
mp 311 908 908
intro 2625
intro 2626
mp 327 908 2627
intro 2628
dne 2629
mp 309 2630 908
spec 3 1 908
= 2623 13
= 536 1
* 0 5
spec 49 5 908
= 536 977
subst 2637 17 0 908 1064
subst 2634 2635 0 2636 2638
refl 295
law 2640
subst 2633 69 0 2639 2641
subst 2624 2 1 2632 2642
subst 2624 1 122 2631 2643
mp 296 908 2644
intro 2645
mp 711 2622 2646
intro 2647
dne 2648
intro 2649
intro 2650
gen 2651
gen 2652
gen 2653
gen 2654
mp 634 2579 2655
intro 2656
mp 545 908 908
intro 2658
intro 2659
mp 547 908 2660
intro 2661
dne 2662
mp 315 2663 908
= 2623 137
imp 2665 89
imp 657 2666
imp 2667 89
= 658 433
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 657 2673
imp 2674 89
imp 593 2670
imp 2676 89
+ 1613 1
= 2678 725
imp 2679 89
imp 2482 2680
imp 2681 89
= 122 1
imp 648 89
imp 2683 2684
= 179 433
imp 2686 89
all 2687
imp 2688 89
+ 594 5
= 2690 433
imp 2691 89
imp 2689 2692
imp 2693 89
= 589 725
imp 2695 89
all 2696
imp 2697 89
+ 1613 17
= 2699 725
imp 2700 89
imp 2698 2701
imp 2702 89
+ 434 1
= 2704 725
imp 2705 89
imp 2482 2706
imp 2707 89
= 137 5
imp 2709 611
imp 2710 89
imp 2708 2711
imp 2703 2712
= 568 1290
imp 2714 89
all 2715
imp 2716 89
* 725 433
+ 2718 122
= 2719 1290
imp 2720 89
imp 2717 2721
imp 2722 89
= 7 1290
imp 2724 89
all 2725
imp 2726 89
+ 1448 1
= 2728 1290
imp 2729 89
imp 2727 2730
imp 2731 89
= 433 5
imp 2683 89
imp 2733 2734
imp 2735 89
imp 2732 2736
imp 2723 2737
all 2738
= 589 1312
imp 2740 89
all 2741
imp 2742 89
* 1290 725
+ 2744 17
= 2745 1312
imp 2746 89
imp 2743 2747
imp 2748 89
= 7 1312
imp 2750 89
all 2751
imp 2752 89
+ 2263 1
= 2754 1312
imp 2755 89
imp 2753 2756
imp 2757 89
= 725 5
imp 2759 611
imp 2760 89
imp 2758 2761
imp 2749 2762
all 2763
all 2764
v n9
= 589 2766
imp 2767 89
all 2768
imp 2769 89
* 1312 122
+ 2771 17
= 2772 2766
imp 2773 89
imp 2770 2774
imp 2775 89
= 7 2766
imp 2777 89
all 2778
imp 2779 89
+ 2284 1
= 2781 2766
imp 2782 89
imp 2780 2783
imp 2784 89
imp 2785 613
imp 2776 2786
all 2787
all 2788
all 2789
v n10
= 595 2791
imp 2792 89
imp 593 2793
imp 2794 89
= 604 2791
imp 2796 89
imp 603 2797
imp 2798 89
imp 2799 613
imp 2795 2800
all 2801
all 2802
all 2803
all 2804
spec 620 433 908
spec 2805 137 2806
spec 2790 122 2807
spec 2765 5 2808
spec 2739 1 2809
spec 2713 17 2810
mp 2694 2811 908
mp 2677 2812 908
mp 648 908 908
intro 2814
intro 2815
mp 2685 2813 2816
intro 2817
dne 2818
subst 2682 5 17 2819 908
intro 2820
mp 593 908 908
mp 2669 2822 908
intro 2823
mp 2677 2821 2824
mp 599 908 2825
intro 2826
gen 2827
mp 2671 908 2828
intro 2829
dne 2830
intro 2831
mp 2672 908 908
intro 2833
intro 2834
mp 2674 908 2835
intro 2836
dne 2837
mp 2672 2832 2838
intro 2839
mp 657 908 908
intro 2841
intro 2842
mp 2674 908 2843
intro 2844
dne 2845
mp 657 2840 2846
intro 2847
imp 647 2089
imp 653 2675
imp 2850 89
imp 2849 2851
mp 2850 908 908
intro 2853
intro 2854
mp 2852 908 2855
intro 2856
dne 2857
mp 653 2858 908
mp 2675 2848 2859
intro 2860
mp 538 908 908
intro 2862
intro 2863
mp 540 908 2864
intro 2865
dne 2866
mp 538 2861 2867
intro 2868
mp 535 908 908
intro 2870
intro 2871
mp 540 908 2872
intro 2873
dne 2874
mp 535 2869 2875
intro 2876
mp 541 2877 908
mp 2668 908 2878
intro 2879
gen 2880
mp 543 2664 2881
intro 2882
dne 2883
intro 2884
intro 2885
intro 2886
gen 2887
gen 2888
gen 2889
gen 2890
mp 628 2657 2891
intro 2892
= 433 203
imp 2894 89
all 2895
spec 265 137 908
= 260 272
imp 2898 89
all 2899
imp 2900 89
= 260 567
imp 2902 89
all 2903
imp 2904 89
= 568 5
imp 2906 89
all 2907
imp 2908 89
imp 2909 264
imp 2905 2910
imp 118 264
imp 340 2912
all 2913
spec 135 51 908
spec 2914 178 2915
spec 2911 137 2916
imp 112 270
spec 185 0 908
spec 2918 17 2919
mp 2022 2920 2029
mp 2901 2917 2921
intro 2822
intro 2923
mp 598 908 2924
intro 2925
dne 2926
mp 593 2922 2927
mp 2065 2897 2928
= 137 17
imp 609 89
imp 2930 2931
imp 2932 89
= 568 6
imp 2934 89
all 2935
imp 2936 89
* 203 137
+ 2938 122
= 2939 725
imp 2940 89
imp 2937 2941
imp 2942 89
* 203 17
+ 2944 5
= 2945 725
imp 2946 89
imp 183 2947
imp 2948 89
= 123 433
imp 2950 89
all 2951
imp 2952 89
+ 433 1
= 2954 122
imp 2955 89
all 2956
imp 2957 89
+ 725 1
= 2959 5
imp 2960 89
all 2961
imp 2962 89
= 8 725
imp 2964 89
all 2965
imp 2966 89
= 433 1
imp 2967 2968
imp 2963 2969
spec 224 137 908
spec 2970 17 2971
= 589 178
imp 2973 89
all 2974
imp 2975 89
* 6 122
+ 2977 17
= 2978 1290
+ 58 137
= 2980 1290
imp 2981 1967
imp 2979 2982
imp 2976 2983
= 568 272
imp 2985 89
all 2986
imp 2987 89
* 178 5
+ 2989 122
= 2990 1312
* 178 1
+ 2992 433
= 2993 1312
imp 2994 214
imp 2991 2995
imp 2988 2996
all 2997
+ 569 1
= 2999 567
imp 3000 89
all 3001
imp 3002 89
* 272 5
+ 3004 137
= 3005 2766
+ 277 17
= 3007 2766
imp 3008 214
imp 3006 3009
imp 3003 3010
all 3011
all 3012
= 575 2791
= 578 2791
imp 3015 214
imp 3014 3016
imp 573 3017
all 3018
all 3019
all 3020
v n11
= 575 3022
= 578 3022
imp 3024 214
imp 3023 3025
imp 573 3026
all 3027
all 3028
all 3029
all 3030
spec 587 725 908
spec 3031 1 3032
spec 3021 5 3033
spec 3013 122 3034
spec 2998 17 3035
spec 2984 137 3036
mp 183 3037 908
mp 2946 3038 908
mp 2940 3039 908
mp 2958 2972 3040
= 2999 178
imp 3042 89
all 3043
imp 3044 89
* 6 433
+ 3046 137
= 3047 1290
+ 58 17
= 3049 1290
imp 3050 2967
imp 3048 3051
imp 3045 3052
s 725
+ 3054 1
= 3055 272
imp 3056 89
all 3057
imp 3058 89
+ 2989 433
= 3060 1312
+ 2992 122
= 3062 1312
imp 3063 214
imp 3061 3064
imp 3059 3065
all 3066
s 1290
+ 3068 1
= 3069 567
imp 3070 89
all 3071
imp 3072 89
+ 3004 725
= 3074 2766
imp 3075 3009
imp 3073 3076
all 3077
all 3078
spec 3021 122 3033
spec 3079 5 3080
spec 3067 137 3081
spec 3053 17 3082
mp 2937 3083 908
mp 2940 3084 908
mp 2946 3085 908
mp 2953 3041 3086
mp 2930 908 3087
+ 2938 5
= 2939 3089
+ 1 137
= 3091 42
imp 3092 2930
+ 1 433
= 3094 13
imp 3095 2733
all 3096
spec 46 122 908
spec 3097 5 3098
spec 3093 2938 3099
= 3047 1
= 1290 1
= 2978 3049
refl 137
law 3104
subst 880 137 17 3087 3105
refl 2945
law 3107
subst 3103 17 137 3106 3108
= 1 2978
subst 3110 2945 725 908 3108
subst 3102 2945 3089 3109 3111
subst 3101 725 3089 3112 908
mp 3090 3100 3113
mp 609 3088 3114
intro 3115
intro 3116
mp 2946 908 908
intro 3118
intro 3119
mp 2948 908 3120
intro 3121
dne 3122
mp 2946 3117 3123
intro 3124
mp 183 908 908
intro 3126
intro 3127
mp 2948 908 3128
intro 3129
dne 3130
mp 183 3125 3131
intro 3132
+ 1054 17
= 3134 1290
imp 3135 89
imp 2004 3136
imp 3137 89
subst 3138 433 203 908 908
mp 2949 3133 3139
intro 3140
mp 2940 908 908
intro 3142
intro 3143
mp 2942 908 3144
intro 3145
dne 3146
mp 2940 3141 3147
intro 3148
mp 2937 908 908
intro 3150
intro 3151
mp 2942 908 3152
intro 3153
dne 3154
mp 2937 3149 3155
intro 3156
= 2999 5
imp 3158 89
all 3159
imp 3160 89
+ 1616 137
= 3162 1290
imp 3163 89
imp 3161 3164
imp 3165 89
subst 3166 433 203 908 908
mp 2943 3157 3167
mp 2933 908 3168
intro 3169
gen 3170
mp 2896 2929 3171
intro 3172
dne 3173
intro 3174
intro 3175
gen 3176
gen 3177
gen 3178
gen 3179
gen 3180
gen 3181
mp 621 2893 3182
intro 3183
* 569 17
+ 3185 137
s 3186
+ 3187 1
= 3188 3186
imp 3189 89
all 3190
imp 3191 89
spec 191 575 908
* 569 5
+ 3194 122
+ 3195 1
= 3196 3186
imp 3197 89
all 3198
imp 3199 89
= 3188 3195
imp 3201 89
all 3202
imp 3203 89
* 3054 122
+ 3205 433
s 3206
+ 3207 1
* 3054 17
+ 3209 137
= 3208 3210
imp 3211 89
all 3212
imp 3213 89
+ 3210 1
= 3215 5
imp 3216 89
all 3217
imp 3218 89
= 3208 5
imp 3220 89
all 3221
imp 3222 89
imp 3219 3223
imp 3214 3224
* 3068 137
+ 3226 725
s 3227
+ 3228 1
= 3229 17
imp 3230 89
all 3231
imp 3232 89
= 3229 5
imp 3234 89
all 3235
imp 3236 89
imp 118 3237
imp 3233 3238
all 3239
s 575
spec 135 3241 908
spec 3240 578 3242
spec 3225 575 3243
+ 3185 569
+ 3245 1
= 3246 3195
imp 3247 89
all 3248
imp 3249 89
= 3188 3245
imp 3251 89
all 3252
imp 3253 89
+ 3205 3054
= 3208 3255
imp 3256 89
all 3257
imp 3258 89
+ 3255 1
= 3260 5
imp 3261 89
all 3262
imp 3263 89
imp 3264 3223
imp 3259 3265
+ 574 567
spec 3240 3267 3242
spec 3266 578 3268
+ 3185 567
+ 3270 1
= 3271 3245
imp 3272 89
all 3273
imp 3274 89
= 3188 3270
imp 3276 89
all 3277
imp 3278 89
+ 3205 569
= 3208 3280
imp 3281 89
all 3282
imp 3283 89
+ 3280 1
= 3285 5
imp 3286 89
all 3287
imp 3288 89
imp 3289 3223
imp 3284 3290
+ 574 272
spec 3240 3292 3242
spec 3291 3267 3293
= 3241 3292
= 3187 1
imp 3296 3223
spec 120 3241 908
spec 3297 3292 3298
= 1 3270
addS 574 122
law 3301
refl 3292
law 3303
subst 3300 3292 3241 3302 3304
mp 3295 3299 3305
mp 3279 3294 3306
+ 3185 1
= 3308 3185
imp 3309 89
all 3310
imp 3311 89
+ 3205 1
= 3313 3205
imp 3314 89
all 3315
imp 3316 89
+ 3205 5
= 3285 3318
imp 3319 89
all 3320
imp 3321 89
imp 3161 3322
imp 3317 3323
+ 3226 1
= 3325 3226
imp 3326 89
all 3327
imp 3328 89
+ 3226 17
+ 3330 1
+ 3226 5
= 3331 3332
imp 3333 89
all 3334
imp 3335 89
imp 118 3336
imp 3329 3337
all 3338
s 1312
* 3340 433
+ 3341 1
= 3342 122
imp 3343 89
all 3344
imp 3345 89
+ 3341 17
+ 3347 1
= 3348 145
imp 3349 89
all 3350
imp 3351 89
imp 118 3352
imp 3346 3353
all 3354
all 3355
spec 154 574 908
spec 3356 574 3357
spec 3339 272 3358
spec 3324 567 3359
spec 107 574 908
mp 3312 3360 3361
mp 573 3362 908
mp 3275 3307 3363
mp 3254 3269 3364
+ 3194 1
= 3366 3195
imp 3367 89
all 3368
imp 3369 89
= 3246 3194
imp 3371 89
all 3372
imp 3373 89
= 3260 3209
imp 3375 89
all 3376
imp 3377 89
+ 3209 1
= 3379 5
imp 3380 89
all 3381
imp 3382 89
imp 3383 3264
imp 3378 3384
+ 3226 3068
+ 3386 1
= 3387 17
imp 3388 89
all 3389
imp 3390 89
= 3387 5
imp 3392 89
all 3393
imp 3394 89
imp 118 3395
imp 3391 3396
all 3397
spec 135 3267 908
spec 3398 577 3399
spec 3385 578 3400
* 569 178
+ 3402 1
= 3403 3194
imp 3404 89
all 3405
imp 3406 89
= 3246 3402
imp 3408 89
all 3409
imp 3410 89
* 3054 272
= 3260 3412
imp 3413 89
all 3414
imp 3415 89
+ 3412 1
= 3417 5
imp 3418 89
all 3419
imp 3420 89
imp 3421 3264
imp 3416 3422
* 567 6
spec 3398 3424 3399
spec 3423 577 3425
= 3267 3424
= 3245 1
imp 3428 3264
spec 120 3267 908
spec 3429 3424 3430
= 1 3402
mulS 567 5
law 3433
refl 3424
law 3435
subst 3432 3424 3267 3434 3436
mp 3427 3431 3437
mp 3411 3426 3438
= 2999 569
imp 3440 89
all 3441
imp 3442 89
= 3055 3054
imp 3444 89
all 3445
imp 3446 89
* 3054 5
= 3417 3448
imp 3449 89
all 3450
imp 3451 89
imp 2004 3452
imp 3447 3453
= 3069 3068
imp 3455 89
all 3456
imp 3457 89
* 3068 17
+ 3459 1
* 3068 5
= 3460 3461
imp 3462 89
all 3463
imp 3464 89
imp 118 3465
imp 3458 3466
all 3467
+ 3340 1
= 3469 122
imp 3470 89
all 3471
imp 3472 89
* 3340 17
+ 3474 1
= 3475 158
imp 3476 89
all 3477
imp 3478 89
imp 118 3479
imp 3473 3480
all 3481
all 3482
spec 167 567 908
spec 3483 567 3484
spec 3468 6 3485
spec 3454 1 3486
spec 107 567 908
mp 3443 3487 3488
mp 196 3489 908
mp 3407 3439 3490
mp 3374 3401 3491
= 578 578
spec 3368 17 908
refl 578
law 3495
mp 3493 3494 3496
intro 3497
mp 3370 3492 3498
mp 3250 3365 3499
mp 3204 3244 3500
= 578 575
= 3195 1
imp 3503 3219
spec 120 578 908
spec 3504 575 3505
= 1 3186
refl 575
law 3508
subst 3507 575 433 908 3509
subst 3503 433 575 3510 908
mp 3502 3506 3511
mp 3200 3501 3512
mp 3192 3193 3513
intro 3514
imp 214 89
spec 565 1 908
spec 564 5 3517
mp 3516 3518 908
mp 196 3515 3519
intro 3520
dne 3521
intro 3522
intro 3523
intro 3524
gen 3525
gen 3526
gen 3527
gen 3528
gen 3529
gen 3530
mp 588 3184 3531
intro 3532
imp 1942 89
spec 220 1 908
spec 219 5 3535
imp 131 89
= 8 122
imp 3538 89
all 3539
imp 3540 89
imp 3537 3541
spec 216 5 908
spec 3542 1 3543
mp 210 3544 908
mp 214 3536 3545
imp 610 131
spec 120 5 908
spec 3547 1 3548
refl 1
law 3550
subst 1942 1 5 908 3551
mp 114 3549 3552
mp 118 908 3553
intro 3554
mp 3534 3546 3555
intro 3556
gen 3557
gen 3558
mp 566 3533 3559
intro 3560
= 295 137
imp 3562 89
imp 294 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 264 3571
spec 307 5 908
spec 3572 1 3573
spec 2026 1 2027
spec 112 1 908
mp 112 3575 3576
subst 201 0 1 908 2032
mp 201 908 3578
intro 3579
mp 2024 3577 3580
mp 264 3574 3581
imp 2384 89
imp 647 201
imp 608 89
all 3585
imp 3586 89
imp 653 3587
imp 3588 89
imp 3584 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
spec 3592 5 908
imp 541 2592
imp 608 2494
all 3597
imp 2602 2520
all 3599
all 3600
spec 552 122 908
spec 3601 17 3602
spec 3598 5 3603
spec 3596 1 3604
mp 299 3605 908
mp 548 3595 3606
intro 3607
mp 3594 908 3608
intro 3609
gen 3610
mp 301 908 3611
intro 3612
dne 3613
mp 3583 908 3614
intro 3615
gen 3616
mp 304 3582 3617
intro 3618
dne 3619
mp 561 908 3620
intro 3621
= 0 0
imp 201 3623
* 5 0
+ 3625 1
= 3626 17
imp 3627 89
imp 344 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 264 3633
imp 3634 89
imp 3624 3635
imp 3636 89
spec 559 0 908
intro 2032
mp 3624 908 3639
imp 264 2024
spec 199 0 908
spec 3641 1 3642
mp 264 3643 908
subst 1942 1 0 908 3551
mp 2023 3644 3645
intro 3646
dne 3647
intro 3648
mp 3634 3640 3649
intro 3650
mp 3637 3638 3651
intro 3652
mp 561 908 3653
intro 3654
mp 202 3622 3655
intro 3656
dne 3657
gen 3658
gen 3659
mp 563 3561 3660
intro 3661
spec 3641 17 3642
= 260 178
imp 3664 89
all 3665
imp 3666 89
imp 196 264
imp 3667 3668
spec 2914 203 2915
spec 3669 17 3670
spec 2918 1 2919
mp 112 3672 3576
mp 270 3671 3673
mp 298 908 2040
intro 3675
dne 3676
mp 294 3674 3677
mp 315 3663 3678
refl 17
law 3680
subst 310 17 0 908 3681
mp 2017 3679 3682
intro 3683
dne 3684
intro 3685
mp 531 908 3686
spec 542 1 908
mp 299 3688 908
intro 3689
intro 3690
mp 545 3687 3691
intro 3692
intro 3693
gen 3694
gen 3695
gen 3696
gen 3697
mp 553 3662 3698
intro 3699
+ 122 69
+ 0 70
= 3701 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
spec 431 1 908
spec 430 5 3710
+ 137 69
= 3712 3702
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
+ 137 70
= 3701 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
+ 137 158
+ 433 316
= 3728 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
+ 433 158
+ 17 316
= 3737 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
= 3728 3738
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3745 3752
imp 3736 3753
+ 433 467
= 3755 479
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
= 3755 470
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 477 3769
imp 3762 3770
all 3771
spec 465 1 908
spec 464 5 3773
spec 3772 17 3774
spec 3754 0 3775
+ 122 70
= 3712 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
= 417 3729
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3745 3791
spec 489 1 908
spec 488 17 3793
spec 3792 5 3794
= 70 433
imp 3796 89
all 3797
imp 3798 89
+ 433 1448
+ 17 2099
= 3800 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 3745
imp 3799 3809
= 316 725
imp 3811 89
all 3812
imp 3813 89
+ 122 2263
+ 17 2142
= 3815 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 477
imp 3814 3824
all 3825
spec 499 1 908
spec 498 122 3827
spec 3826 17 3828
spec 3810 5 3829
mp 513 908 908
intro 3831
intro 3832
mp 515 908 3833
intro 3834
dne 3835
mp 372 908 908
intro 3837
intro 3838
mp 512 3836 3839
intro 3840
dne 3841
mp 372 3830 3842
mp 444 3843 908
mp 3784 3795 3844
mp 3727 3776 3845
spec 502 1 908
spec 501 17 3847
mp 368 908 908
intro 3849
intro 3850
mp 515 908 3851
intro 3852
dne 3853
mp 368 3848 3854
mp 3719 3846 3855
mp 3709 3711 3856
mp 249 908 3857
mp 372 908 3842
imp 729 368
imp 507 3860
all 3861
imp 3862 89
imp 3799 3863
imp 3864 89
imp 3865 89
imp 1190 3866
mp 3865 908 908
intro 3868
intro 3869
mp 3867 908 3870
intro 3871
dne 3872
mp 3862 908 908
intro 3874
intro 3875
mp 3864 3873 3876
intro 3877
dne 3878
spec 3861 1 3879
+ 433 69
= 3881 3702
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
spec 430 122 3710
= 3881 3720
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
+ 725 158
= 3897 3729
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
= 3897 3738
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3745 3911
imp 3904 3912
+ 1290 467
= 3914 479
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
= 3914 470
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 477 3928
imp 3921 3929
all 3930
spec 464 122 3773
spec 3931 17 3932
spec 3913 0 3933
+ 433 70
= 3712 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
spec 3792 122 3794
= 70 725
imp 3944 89
all 3945
imp 3946 89
= 2264 3816
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 3745
imp 3947 3955
= 316 1290
imp 3957 89
all 3958
imp 3959 89
+ 122 2284
+ 17 2286
= 3961 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 477
imp 3960 3970
all 3971
spec 498 137 3827
spec 3972 17 3973
spec 3956 122 3974
mp 507 3975 908
+ 137 2099
= 3800 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
+ 725 2263
= 3985 3816
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
+ 17 2263
+ 725 2142
= 3993 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 3992 4001
+ 17 2284
= 4003 2287
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 3969 4010
all 4011
spec 489 137 908
spec 4012 122 4013
spec 4002 17 4014
mp 3984 4015 908
mp 2260 3976 4016
mp 3942 3943 4017
mp 3896 3934 4018
mp 368 3848 908
mp 3719 4019 4020
mp 3888 3889 4021
mp 372 3880 4022
mp 507 4023 908
intro 4024
intro 4025
gen 4026
mp 518 3859 4027
intro 4028
mp 521 3858 4029
intro 4030
intro 4031
intro 4032
gen 4033
gen 4034
gen 4035
gen 4036
mp 530 3700 4037
intro 4038
+ 0 469
= 468 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
+ 17 2418
= 4048 418
imp 4049 89
all 4050
imp 4051 89
spec 4045 0 908
+ 5 2411
= 4054 3702
spec 4050 1 908
= 4048 1
= 158 1
+ 0 158
= 1 4059
= 4059 1
+ 0 977
spec 3 977 908
= 4059 2
refl 3702
law 4065
subst 4064 70 977 1176 4066
subst 4061 4062 977 4063 4067
subst 4060 3702 977 4068 4066
subst 4058 977 3702 4069 1176
subst 1175 70 5 908 1178
subst 610 70 3702 4070 4071
+ 5 0
add0 5
law 4074
= 4048 25
refl 4054
law 4077
subst 4076 2411 0 2427 4078
subst 4057 4073 5 4075 4079
subst 4057 5 3702 4072 4080
mp 4055 4056 4081
intro 4082
mp 4052 4053 4083
intro 4084
mp 4047 908 4085
intro 4086
gen 4087
mp 428 908 4088
intro 4089
dne 4090
intro 4091
gen 4092
gen 4093
mp 503 4039 4094
intro 4095
+ 122 2099
= 2252 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
+ 137 2142
= 2264 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
+ 725 2284
+ 433 2286
= 4113 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
* 1290 536
+ 433 4122
= 4123 4105
imp 4124 89
all 4125
imp 4126 89
spec 4119 69 908
* 725 69
+ 137 4129
* 725 70
+ 122 4131
= 4130 4132
spec 4125 70 908
= 4123 1
* 1446 5
+ 137 4136
* 1290 122
* 4138 17
+ 433 4139
= 4140 1
+ 433 1446
= 4142 1
= 2252 1
+ 122 1447
* 4138 5
+ 137 4146
= 4147 1
* 17 725
* 1 4149
+ 4150 122
* 1290 158
+ 137 4152
= 1 4153
= 4153 1
+ 122 4150
= 138 3091
spec 15 122 908
spec 4157 4150 4158
= 4153 138
= 4152 1
* 725 977
* 1290 1329
= 4163 1
* 1 1446
* 5 4138
= 4166 59
* 1 1290
= 2142 4168
spec 66 725 908
spec 4169 17 4170
refl 4165
law 4172
subst 4167 1446 4149 4171 4173
* 1 725
* 4175 17
* 5 1290
* 4177 1
* 5 2142
= 4178 4179
spec 85 725 1734
spec 4180 17 4181
* 2099 17
* 2263 122
= 4184 1054
spec 4169 1 4170
refl 4183
law 4187
subst 4185 2099 4175 4186 4188
= 1 4184
* 2263 1
* 1290 59
= 4191 4192
* 2284 1
* 1312 59
= 4194 4195
all 4196
spec 86 725 908
spec 4197 1 4198
spec 4193 17 4199
subst 4190 4183 4162 4200 4188
subst 4164 4183 4176 4189 4201
subst 4164 4176 4165 4182 4202
subst 4164 4165 4150 4174 4203
= 4152 2142
refl 4131
law 4206
subst 4205 70 977 1176 4207
subst 4161 4162 4150 4204 4208
refl 4132
law 4210
subst 4160 4131 4150 4209 4211
subst 4155 4156 4151 4159 4212
subst 4154 4132 4151 4213 4211
= 4147 138
= 4146 1
* 4149 1
* 122 1290
* 4218 5
= 4219 1
* 17 4175
* 122 4177
= 4222 1
* 977 725
spec 1760 725 1761
* 70 725
* 158 1290
= 4227 4168
refl 4226
law 4229
subst 4228 70 977 1176 4230
= 1 4227
spec 1635 725 1771
subst 4232 4226 4221 4233 4230
subst 4223 4226 4224 4231 4234
subst 4223 4224 4150 4225 4235
* 17 2099
* 122 2263
= 4238 316
refl 4237
law 4240
subst 4239 2099 4175 4186 4241
* 4218 1
* 122 2142
= 4243 4244
spec 1769 725 1770
spec 4245 1 4246
subst 4220 4237 4221 4242 4247
subst 4220 4221 4150 4236 4248
= 4146 64
refl 1447
law 4251
subst 4250 1446 4149 4171 4252
subst 4216 4217 4150 4249 4253
refl 4145
law 4255
subst 4215 1447 4150 4254 4256
subst 4148 4156 4151 4159 4257
subst 4148 4151 4132 4214 4258
+ 137 64
= 2252 4260
= 1 4138
refl 1446
law 4263
subst 4262 1446 433 908 4264
refl 437
law 4266
subst 4261 433 1446 4265 4267
subst 4144 4145 4132 4259 4268
subst 4143 437 4132 4269 908
+ 433 977
= 4140 4271
refl 4137
law 4273
subst 4272 1446 433 908 4274
subst 4141 435 4132 4270 4275
* 5 4149
+ 4277 137
= 1 4140
+ 137 4277
= 2954 3094
spec 15 137 908
spec 4281 4277 4282
= 4140 2954
= 4139 1
* 4149 5
* 4218 17
= 4287 1
* 5 725
* 17 4289
* 17 1290
* 122 4291
= 4292 1
* 1053 725
= 1753 1776
spec 1636 17 1637
spec 4295 725 4296
* 69 725
* 536 1290
= 4299 4168
refl 4298
law 4301
subst 4300 69 1053 1057 4302
= 1 4299
= 702 1711
spec 1769 5 1770
spec 4305 725 4306
subst 4304 4298 4290 4307 4302
subst 4293 4298 4294 4303 4308
subst 4293 4294 4277 4297 4309
* 17 1448
* 1290 17
* 122 4312
= 4313 316
spec 4169 5 4170
refl 4311
law 4316
subst 4314 1448 4289 4315 4317
spec 4245 5 4246
subst 4288 4311 4290 4318 4319
subst 4288 4290 4277 4310 4320
= 4139 977
refl 4136
law 4323
subst 4322 1446 4149 4171 4324
subst 4285 4286 4277 4321 4325
subst 4284 4136 4277 4326 4274
subst 4141 4280 4278 4283 4327
subst 4279 4137 4278 4328 4274
= 4123 2954
= 4122 1
* 725 1053
* 1290 749
= 4333 1
* 5 1446
* 17 4138
= 4336 70
refl 4335
law 4338
subst 4337 1446 4149 4171 4339
* 4289 17
* 4291 1
* 17 2142
= 4342 4343
spec 1636 725 1637
spec 4344 17 4345
* 1448 17
* 4312 122
= 4348 1054
refl 4347
law 4350
subst 4349 1448 4289 4315 4351
= 1 4348
* 4312 1
* 1290 70
= 4354 4355
spec 4197 5 4198
spec 4356 17 4357
subst 4353 4347 4332 4358 4351
subst 4334 4347 4341 4352 4359
subst 4334 4341 4335 4346 4360
subst 4334 4335 4277 4340 4361
= 4122 2142
refl 4129
law 4364
subst 4363 69 1053 1057 4365
subst 4331 4332 4277 4362 4366
refl 4130
law 4368
subst 4330 4129 4277 4367 4369
subst 4135 4280 4278 4283 4370
subst 4135 4278 4137 4329 4371
subst 4135 4137 4132 4276 4372
mp 4133 4134 4373
intro 4374
mp 4127 4128 4375
intro 4376
mp 4121 908 4377
intro 4378
gen 4379
mp 440 908 4380
intro 4381
dne 4382
mp 4112 908 4383
intro 4384
gen 4385
mp 443 908 4386
intro 4387
dne 4388
mp 4104 908 4389
intro 4390
gen 4391
mp 493 908 4392
intro 4393
dne 4394
intro 4395
intro 4396
gen 4397
gen 4398
gen 4399
gen 4400
mp 500 4096 4401
intro 4402
spec 2258 1 908
= 470 468
spec 2246 5 908
+ 137 1439
= 1 4407
refl 468
law 4409
subst 4408 468 470 908 4410
mp 4405 4406 4411
intro 4412
mp 2248 4404 4413
intro 4414
mp 2260 908 4415
intro 4416
gen 4417
mp 473 908 4418
intro 4419
dne 4420
mp 2251 908 4421
intro 4422
gen 4423
mp 476 908 4424
intro 4425
dne 4426
intro 4427
gen 4428
gen 4429
gen 4430
mp 490 4403 4431
intro 4432
= 3800 4097
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
= 3985 4105
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
+ 1290 2284
= 4448 4114
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
* 2766 5
+ 1312 4456
* 2766 1
+ 725 4458
= 4457 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
* 1312 143
+ 1290 4467
= 4468 4114
imp 4469 89
all 4470
imp 4471 89
spec 4464 145 908
* 1290 145
+ 725 4474
* 1290 25
+ 137 4476
= 4475 4477
spec 4470 25 908
= 4468 1
+ 725 4138
+ 4481 2263
* 1312 137
+ 1290 4483
* 1312 17
+ 4484 4485
= 4486 1
+ 433 4312
+ 4488 2263
+ 725 2771
+ 4490 4485
= 4491 1
+ 2264 4312
+ 725 4485
+ 4494 2771
= 4495 1
+ 4105 4312
+ 433 2284
+ 4498 2771
= 4499 1
+ 4291 137
+ 4168 4501
* 1312 145
+ 433 4503
= 1 4504
= 4504 1
+ 4168 4291
+ 137 4507
* 5 1312
* 122 1312
+ 4509 4510
+ 433 4511
= 4512 1
+ 137 4291
+ 4168 4514
+ 433 4510
+ 4509 4516
+ 4509 1
= 4517 4518
spec 4281 4291 4282
refl 4515
law 4521
subst 4519 4514 4501 4520 4522
+ 433 4518
+ 4509 2954
= 4524 4525
+ 725 8
+ 5 2959
= 4527 4528
all 4529
spec 34 137 908
spec 4530 4168 4531
spec 4526 4291 4532
subst 4513 4515 4502 4523 4533
= 4504 2954
= 4503 1
* 1290 42
+ 5 122
* 1312 4538
= 4539 1
+ 2142 4312
+ 2284 2771
= 4542 1
+ 4168 4312
+ 4509 2771
= 4545 4518
* 1 1312
= 2286 4547
spec 66 1290 908
spec 4548 17 4549
refl 4544
law 4551
subst 4546 4312 4291 4550 4552
+ 1 2771
= 4542 4554
spec 4548 1 4549
refl 4541
law 4557
subst 4555 2142 4168 4556 4558
subst 4543 4544 4507 4553 4559
* 1312 8
+ 2284 2286
= 4561 4562
* 2766 8
+ 4456 4458
= 4564 4565
all 4566
spec 74 1290 908
spec 4567 1 4568
spec 4563 17 4569
subst 4540 4541 4507 4560 4570
= 4503 2286
+ 1 122
= 123 4573
spec 15 17 908
spec 4574 1 4575
refl 4476
law 4577
subst 4572 25 42 4576 4578
subst 4536 4537 4507 4571 4579
refl 4477
law 4581
subst 4535 4476 4507 4580 4582
subst 4506 4508 4502 4534 4583
subst 4505 4477 4502 4584 4582
+ 4168 137
+ 4586 4291
+ 4509 433
+ 4588 4510
= 4589 1
+ 4588 1
= 4591 4525
* 17 2766
+ 4593 5
+ 4594 1
+ 4593 8
= 4595 4596
all 4597
spec 23 4168 908
spec 4598 137 4599
spec 4592 4291 4600
subst 4590 4515 4502 4523 4601
+ 4586 4312
+ 4588 2771
= 4604 4591
refl 4603
law 4606
subst 4605 4312 4291 4550 4607
= 4499 4554
= 4498 1
+ 137 4168
spec 4281 4168 4282
= 4498 2954
refl 4105
law 4614
subst 4613 2142 4168 4556 4615
subst 4610 4611 4586 4612 4616
refl 4497
law 4618
subst 4609 4105 4586 4617 4619
subst 4500 4603 4587 4608 4620
subst 4500 4587 4502 4602 4621
subst 4500 4502 4477 4585 4622
= 4495 4554
refl 4493
law 4625
subst 4624 2264 4105 908 4626
subst 4496 4497 4477 4623 4627
+ 4291 433
+ 4177 4629
= 1 4495
+ 4177 433
+ 4632 4291
* 17 1312
+ 4634 725
+ 4635 4510
= 4636 1
+ 433 4291
+ 4177 4638
+ 725 4510
+ 4634 4640
+ 4634 1
= 4641 4642
+ 1 725
= 2959 4644
spec 15 433 908
spec 4645 4291 4646
refl 4639
law 4648
subst 4643 4638 4629 4647 4649
+ 4635 1
+ 4634 2959
= 4651 4652
* 122 2766
+ 4654 5
+ 4655 1
+ 4654 8
= 4656 4657
all 4658
spec 23 4177 908
spec 4659 433 4660
spec 4653 4291 4661
subst 4637 4639 4630 4650 4662
+ 4632 4312
+ 4635 2771
= 4665 4651
refl 4664
law 4667
subst 4666 4312 4291 4550 4668
= 4494 1
+ 433 4177
spec 4645 4177 4646
= 4494 2959
spec 4548 5 4549
refl 2264
law 4675
subst 4673 2263 4177 4674 4676
subst 4670 4671 4632 4672 4677
subst 4624 2264 4632 4678 4626
subst 4496 4664 4633 4669 4679
subst 4496 4633 4630 4663 4680
subst 4631 4493 4630 4681 4626
+ 4629 4177
+ 4510 725
+ 4684 4634
= 4685 1
+ 4291 4632
+ 4510 4642
+ 4510 1
+ 4634 4689
= 4688 4690
* 137 2766
+ 4692 8
+ 4692 1
+ 5 4694
= 4693 4695
all 4696
spec 34 4291 908
spec 4697 4177 4698
spec 4691 433 4699
+ 4291 4671
+ 725 4634
+ 4510 4702
= 4703 4689
refl 4701
law 4705
subst 4704 4671 4632 4672 4706
+ 4684 1
+ 4510 2959
= 4708 4709
+ 4692 5
+ 4711 1
= 4712 4693
all 4713
spec 23 4291 908
spec 4714 433 4715
spec 4710 4177 4716
subst 4686 4701 4687 4707 4717
subst 4686 4687 4630 4700 4718
+ 4629 2263
+ 4684 4485
= 4721 4708
refl 4720
law 4723
subst 4722 2263 4177 4674 4724
+ 1 4485
= 4491 4726
= 4490 1
= 4490 2959
refl 4488
law 4730
subst 4729 4312 4291 4550 4731
subst 4728 4638 4629 4647 4732
refl 4489
law 4734
subst 4727 4488 4629 4733 4735
subst 4492 4720 4683 4725 4736
subst 4492 4683 4630 4719 4737
subst 4492 4630 4493 4682 4738
subst 4492 4493 4477 4628 4739
= 4486 4726
refl 4482
law 4742
subst 4741 4481 4488 908 4743
subst 4487 4489 4477 4740 4744
+ 4218 725
+ 4177 4746
= 1 4486
+ 4746 4177
* 137 1312
+ 4750 1290
+ 4751 4634
= 4752 1
+ 4177 725
+ 4218 4754
+ 4750 4642
+ 4750 1
+ 4634 4757
= 4756 4758
* 433 2766
+ 4760 8
+ 4760 1
+ 5 4762
= 4761 4763
all 4764
spec 34 4218 908
spec 4765 4177 4766
spec 4759 725 4767
+ 725 4177
+ 4218 4769
+ 1290 4634
+ 4750 4771
= 4772 4757
+ 1290 1
+ 1 1290
= 4774 4775
spec 15 725 908
spec 4776 4177 4777
refl 4770
law 4779
subst 4773 4769 4754 4778 4780
+ 4751 1
+ 4750 4774
= 4782 4783
+ 4760 5
+ 4785 1
= 4786 4761
all 4787
spec 23 4218 908
spec 4788 725 4789
spec 4784 4177 4790
subst 4753 4770 4755 4781 4791
subst 4753 4755 4747 4768 4792
+ 4746 2263
+ 4751 4485
= 4795 4782
refl 4794
law 4797
subst 4796 2263 4177 4674 4798
= 4484 1
+ 725 4218
spec 4776 4218 4777
= 4484 4774
spec 4548 122 4549
refl 4481
law 4805
subst 4803 4138 4218 4804 4806
subst 4800 4801 4746 4802 4807
subst 4741 4481 4746 4808 4743
subst 4487 4794 4749 4799 4809
subst 4487 4749 4747 4793 4810
subst 4748 4482 4747 4811 4743
+ 4177 4218
+ 725 4813
+ 4634 4750
+ 1290 4815
= 4816 1
+ 4177 4801
+ 1290 4750
+ 4634 4819
= 4820 4642
refl 4818
law 4822
subst 4821 4801 4746 4802 4823
+ 1290 4642
+ 4634 4774
= 4825 4826
+ 1312 8
+ 1312 1
+ 5 4829
= 4828 4830
all 4831
spec 34 725 908
spec 4832 4177 4833
spec 4827 4218 4834
subst 4817 4818 4747 4824 4835
= 4468 4774
= 4467 1
* 1290 4538
+ 17 137
* 1312 4840
= 4841 1
+ 2263 4138
+ 4485 4483
= 4844 1
+ 4177 4138
+ 4634 4483
= 4847 4642
refl 4846
law 4849
subst 4848 4138 4218 4804 4850
+ 1 4483
= 4844 4852
refl 4843
law 4854
subst 4853 2263 4177 4674 4855
subst 4845 4846 4813 4851 4856
* 1312 25
+ 4485 2286
= 4858 4859
spec 4567 5 4568
spec 4860 122 4861
subst 4842 4843 4813 4857 4862
= 4467 2286
spec 4157 5 4158
refl 4474
law 4866
subst 4864 145 4538 4865 4867
subst 4838 4839 4813 4863 4868
refl 4475
law 4870
subst 4837 4474 4813 4869 4871
subst 4480 4814 4747 4836 4872
subst 4480 4747 4482 4812 4873
subst 4480 4482 4477 4745 4874
mp 4478 4479 4875
intro 4876
mp 4472 4473 4877
intro 4878
mp 4466 908 4879
intro 4880
gen 4881
mp 4108 908 4882
intro 4883
dne 4884
mp 4455 908 4885
intro 4886
gen 4887
mp 4111 908 4888
intro 4889
dne 4890
mp 4447 908 4891
intro 4892
gen 4893
mp 440 908 4894
intro 4895
dne 4896
mp 4440 908 4897
intro 4898
gen 4899
mp 443 908 4900
intro 4901
dne 4902
intro 4903
intro 4904
gen 4905
gen 4906
gen 4907
gen 4908
mp 466 4433 4909
intro 4910
+ 122 156
= 469 4912
imp 4913 89
all 4914
imp 4915 89
= 469 156
imp 4917 89
all 4918
imp 4919 89
+ 137 5
= 436 4921
imp 4922 89
all 4923
imp 4924 89
= 436 137
imp 4926 89
all 4927
imp 4928 89
imp 4925 4929
imp 899 4930
= 2099 5
imp 4932 89
all 4933
imp 4934 89
= 2099 18
imp 4936 89
all 4937
imp 4938 89
= 2099 17
imp 4940 89
all 4941
imp 4942 89
imp 4939 4943
imp 4935 4944
all 4945
spec 415 122 908
spec 4946 17 4947
spec 4931 158 4948
= 158 158
spec 4918 5 908
refl 158
law 4952
mp 4950 4951 4953
intro 4954
mp 4920 4949 4955
= 316 417
spec 4914 1 908
= 467 1
= 1 4912
refl 417
law 4961
subst 4960 417 418 908 4962
+ 0 467
= 1 4964
= 4964 1
+ 0 1054
spec 3 1054 908
= 4964 2
refl 418
law 4970
subst 4969 316 1054 1740 4971
subst 4966 4967 1054 4968 4972
subst 4965 418 1054 4973 4971
subst 4959 1054 418 4974 1740
subst 4959 418 417 4963 4975
mp 4957 4958 4976
intro 4977
mp 4916 4956 4978
mp 494 908 4979
intro 4980
gen 4981
mp 421 908 4982
intro 4983
dne 4984
mp 398 908 4985
intro 4986
gen 4987
mp 424 908 4988
intro 4989
dne 4990
intro 4991
gen 4992
gen 4993
mp 432 4911 4994
intro 4995
+ 5 17
= 316 4997
imp 4998 89
all 4999
imp 5000 89
= 469 18
imp 5002 89
all 5003
imp 5004 89
imp 5005 868
imp 987 5006
= 436 18
imp 5008 89
all 5009
imp 5010 89
imp 5011 899
imp 894 5012
all 5013
spec 410 17 908
spec 5014 1 5015
spec 5007 5 5016
mp 406 5017 908
spec 2554 1 2555
subst 868 8 13 5019 908
mp 5001 5018 5020
intro 5021
intro 5022
gen 5023
gen 5024
gen 5025
mp 416 4996 5026
intro 5027
+ 122 17
= 469 5029
imp 5030 89
all 5031
+ 137 122
+ 5033 1
= 5034 137
imp 5035 89
all 5036
imp 5037 89
spec 102 137 908
subst 4935 0 17 3682 5039
intro 5040
= 123 0
imp 5042 89
all 5043
imp 5044 89
spec 244 17 908
+ 122 137
+ 5047 1
+ 0 137
= 5048 5049
imp 5050 89
all 5051
imp 5052 89
+ 4921 1
+ 0 5
= 5054 5055
imp 5056 89
all 5057
imp 5058 89
= 138 0
imp 5060 89
all 5061
imp 5062 89
imp 5059 5063
+ 433 5
+ 5065 1
= 5066 18
imp 5067 89
all 5068
imp 5069 89
= 2954 17
imp 5071 89
all 5072
imp 5073 89
imp 5070 5074
all 5075
spec 176 17 908
spec 5076 0 5077
spec 5064 122 5078
= 5034 5049
imp 5080 89
all 5081
imp 5082 89
= 5048 5033
imp 5084 89
all 5085
imp 5086 89
+ 137 433
+ 5088 1
+ 433 137
= 5089 5090
imp 5091 89
all 5092
imp 5093 89
+ 5090 1
= 5095 5
imp 5096 89
all 5097
imp 5098 89
= 5089 5
imp 5100 89
all 5101
imp 5102 89
imp 5099 5103
imp 5094 5104
+ 0 122
+ 433 725
+ 5107 1
= 5108 17
imp 5109 89
all 5110
imp 5111 89
= 5108 5
imp 5113 89
all 5114
imp 5115 89
imp 118 5116
imp 5112 5117
all 5118
+ 17 122
spec 135 5120 908
spec 5119 5029 5121
spec 5105 5106 5122
= 5120 5029
= 5047 1
imp 5125 5103
spec 120 5120 908
spec 5126 5029 5127
= 1 5033
spec 4157 17 4158
refl 5029
law 5131
subst 5129 5029 5120 5130 5132
mp 5124 5128 5133
mp 5087 5123 5134
= 138 5049
imp 5136 89
all 5137
imp 5138 89
= 5095 433
imp 5140 89
all 5141
imp 5142 89
= 2954 5
imp 5144 89
all 5145
imp 5146 89
imp 5147 5099
imp 5143 5148
+ 725 433
+ 5150 1
= 5151 17
imp 5152 89
all 5153
imp 5154 89
= 5151 5
imp 5156 89
all 5157
imp 5158 89
imp 118 5159
imp 5155 5160
all 5161
spec 135 5029 908
spec 5162 122 5163
spec 5149 5106 5164
mp 5038 5165 908
= 122 5106
= 137 1
imp 5168 5147
spec 120 122 908
spec 5169 5106 5170
= 1 5049
spec 3 122 908
refl 5106
law 5174
subst 5172 5106 122 5173 5175
mp 5167 5171 5176
mp 5139 5166 5177
mp 5083 5135 5178
mp 5053 5079 5179
mp 5045 5046 5180
mp 309 5041 5181
intro 5182
= 2704 137
imp 5184 89
all 5185
imp 5186 89
= 5034 434
imp 5188 89
all 5189
imp 5190 89
= 5095 1446
imp 5192 89
all 5193
imp 5194 89
+ 1446 1
= 5196 5
imp 5197 89
all 5198
imp 5199 89
imp 5200 5099
imp 5195 5201
spec 5162 469 5163
spec 5202 122 5203
= 5029 469
= 5033 1
imp 5206 5099
spec 120 5029 908
spec 5207 469 5208
= 1 434
refl 469
law 5211
subst 5210 469 5029 908 5212
mp 5205 5209 5213
mp 5191 5204 5214
= 2483 137
imp 5216 89
all 5217
imp 5218 89
= 2704 1439
imp 5220 89
all 5221
imp 5222 89
* 725 122
= 5196 5224
imp 5225 89
all 5226
imp 5227 89
+ 5224 1
= 5229 5
imp 5230 89
all 5231
imp 5232 89
imp 5233 5200
imp 5228 5234
+ 4138 1
= 5236 17
imp 5237 89
all 5238
imp 5239 89
= 5236 5
imp 5241 89
all 5242
imp 5243 89
imp 118 5244
imp 5240 5245
all 5246
spec 135 469 908
spec 5247 467 5248
spec 5235 122 5249
= 2954 433
imp 5251 89
all 5252
imp 5253 89
= 2959 725
imp 5255 89
all 5256
imp 5257 89
= 5196 1448
imp 5259 89
all 5260
imp 5261 89
imp 118 5262
imp 5258 5263
= 4774 1290
imp 5265 89
all 5266
imp 5267 89
+ 4312 1
= 5269 2263
imp 5270 89
all 5271
imp 5272 89
imp 118 5273
imp 5268 5274
all 5275
= 4829 122
imp 5277 89
all 5278
imp 5279 89
+ 4485 1
= 5281 158
imp 5282 89
all 5283
imp 5284 89
imp 118 5285
imp 5280 5286
all 5287
all 5288
spec 167 137 908
spec 5289 137 5290
spec 5276 1 5291
spec 5264 5 5292
spec 107 137 908
mp 5254 5293 5294
mp 214 5295 3545
mp 5223 5250 5296
= 467 122
= 1439 1
imp 5299 5233
spec 120 467 908
spec 5300 122 5301
mp 5298 5302 908
mp 5219 5297 5303
mp 5187 5215 5304
mp 5038 5183 5305
mp 1812 908 5306
intro 5307
= 2099 137
imp 5309 89
all 5310
imp 5311 89
spec 5310 1 908
= 2244 5033
+ 1 1448
= 5315 3091
= 1448 137
imp 5316 5317
+ 1 4312
= 5319 13
= 4312 5
imp 5320 5321
all 5322
spec 46 436 908
spec 5323 122 5324
spec 5318 137 5325
= 3800 1
+ 1439 436
+ 5224 1448
= 5329 1
* 433 25
* 725 145
= 5332 1
= 5332 2099
refl 5331
law 5335
subst 5334 25 5 908 5336
subst 5333 434 5033 908 5337
= 1 5332
* 725 123
+ 5224 2099
= 5340 5341
* 1290 8
+ 2263 2142
= 5343 5344
all 5345
spec 74 433 908
spec 5346 17 5347
spec 5342 1 5348
subst 5339 5331 5328 5349 5336
subst 5330 5331 5033 5338 5350
= 3800 5315
= 1 5224
refl 1439
law 5354
subst 5353 1439 137 908 5355
refl 2244
law 5357
subst 5352 137 1439 5356 5358
subst 5327 5328 5033 5351 5359
mp 5314 5326 5360
mp 1809 5313 5361
intro 5362
mp 5312 908 5363
intro 5364
gen 5365
mp 117 908 5366
intro 5367
dne 5368
mp 1812 908 5369
intro 5370
mp 210 5308 5371
intro 5372
dne 5373
mp 1812 908 5374
intro 5375
gen 5376
mp 5032 908 5377
intro 5378
dne 5379
mp 987 908 5380
intro 5381
gen 5382
mp 397 908 5383
intro 5384
dne 5385
intro 5386
intro 5387
gen 5388
gen 5389
gen 5390
mp 411 5028 5391
intro 5392
mp 378 908 908
intro 5394
intro 5395
mp 380 908 5396
intro 5397
dne 5398
mp 249 908 908
intro 5400
intro 5401
mp 377 5399 5402
intro 5403
dne 5404
mp 249 908 5405
mp 380 908 3851
intro 5407
dne 5408
mp 368 908 5409
imp 372 368
imp 507 5411
all 5412
imp 5413 89
imp 1069 5414
imp 5415 89
imp 5416 89
imp 1190 5417
mp 5416 908 908
intro 5419
intro 5420
mp 5418 908 5421
intro 5422
dne 5423
mp 5413 908 908
intro 5425
intro 5426
mp 5415 5424 5427
intro 5428
dne 5429
spec 5412 1 5430
mp 372 5431 908
mp 368 5432 908
intro 5433
intro 5434
gen 5435
mp 384 5410 5436
intro 5437
mp 387 5406 5438
intro 5439
intro 5440
gen 5441
gen 5442
gen 5443
mp 394 5393 5444
intro 5445
+ 17 51
+ 5447 1
+ 5 51
= 5448 5449
imp 5450 89
all 5451
imp 5452 89
= 5054 18
imp 5454 89
all 5455
imp 5456 89
= 138 17
imp 5458 89
all 5459
imp 5460 89
imp 5457 5461
all 5462
spec 176 5 908
spec 5463 1 5464
spec 174 51 5465
= 179 5449
imp 5467 89
all 5468
imp 5469 89
= 5448 178
imp 5471 89
all 5472
imp 5473 89
+ 122 51
+ 5475 1
= 5476 272
imp 5477 89
all 5478
imp 5479 89
= 5476 5
imp 5481 89
all 5482
imp 5483 89
imp 2004 5484
imp 5480 5485
+ 1 51
+ 137 51
+ 5488 1
= 5489 17
imp 5490 89
all 5491
imp 5492 89
= 5489 5
imp 5494 89
all 5495
imp 5496 89
imp 118 5497
imp 5493 5498
all 5499
spec 135 5449 908
spec 5500 6 5501
spec 5486 5487 5502
= 5449 6
= 5447 1
imp 5505 5484
spec 120 5449 908
spec 5506 6 5507
+ 51 5
= 1 178
= 178 1
spec 2554 51 2555
= 1 5447
s 4073
+ 17 0
s 5515
= 5516 203
refl 5514
law 5518
subst 5517 4073 5 4075 5519
addS 5 0
law 5521
subst 5505 5514 6 5520 5522
refl 5449
law 5524
subst 5513 5449 6 5523 5525
subst 5511 5449 5509 5512 5526
refl 6
law 5528
subst 5510 6 5509 5527 5529
subst 5505 5509 6 5530 5512
mp 5504 5508 5531
mp 5474 5503 5532
= 7 5449
imp 5534 89
all 5535
imp 5536 89
imp 196 2004
imp 2976 5538
= 568 17
imp 5540 89
all 5541
imp 5542 89
imp 118 2909
imp 5543 5544
all 5545
spec 135 6 908
spec 5546 203 5547
spec 5539 5487 5548
mp 183 5549 908
= 203 5487
= 6 1
imp 5552 196
spec 120 203 908
spec 5553 5487 5554
= 1 5449
spec 15 1 908
spec 14 51 5557
refl 5487
law 5559
subst 5556 5487 260 5558 5560
= 5449 1
+ 1 0
s 5563
= 5514 203
add0 1
law 5566
refl 5564
law 5568
subst 5565 5563 1 5567 5569
addS 1 0
law 5571
subst 5562 5564 203 5570 5572
subst 5556 5487 203 5573 5560
subst 5552 5487 260 5558 5574
subst 5552 260 5487 5561 5575
mp 5551 5555 5576
mp 5537 5550 5577
mp 5470 5533 5578
mp 5453 5466 5579
intro 5580
gen 5581
gen 5582
mp 364 5446 5583
intro 5584
imp 328 89
all 5586
imp 5587 89
imp 2475 89
all 5589
imp 5590 89
spec 5589 1 908
imp 541 2475
imp 608 2506
all 5594
imp 2602 2533
all 5596
all 5597
spec 332 122 908
spec 5598 17 5599
spec 5595 5 5600
spec 5593 1 5601
mp 299 5602 908
mp 328 5592 5603
intro 5604
mp 5591 908 5605
intro 5606
gen 5607
mp 301 908 5608
intro 5609
dne 5610
mp 5588 908 5611
intro 5612
gen 5613
mp 304 3582 5614
intro 5615
dne 5616
mp 359 908 5617
intro 5618
= 5 5
imp 201 5620
+ 59 17
= 5622 17
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 196 5627
imp 5628 89
imp 264 5629
imp 5630 89
imp 5621 5631
imp 5632 89
spec 357 5 908
intro 1561
mp 5621 908 5635
mp 5630 5636 3649
intro 5637
mp 5633 5634 5638
intro 5639
mp 359 908 5640
intro 5641
mp 202 5619 5642
intro 5643
dne 5644
gen 5645
gen 5646
mp 361 5585 5647
intro 5648
mp 311 908 3686
mp 294 908 3677
spec 319 5 908
mp 298 908 2617
intro 5653
dne 5654
mp 296 5652 5655
intro 5656
mp 321 5651 5657
intro 5658
intro 5659
mp 325 5650 5660
intro 5661
intro 5662
gen 5663
gen 5664
gen 5665
gen 5666
mp 333 5649 5667
intro 5668
spec 265 1 908
mp 264 5670 908
imp 2378 89
all 5672
imp 5673 89
imp 2391 89
all 5675
imp 5676 89
subst 335 5 203 908 1561
= 7 178
imp 5679 89
all 5680
imp 5681 89
+ 2992 5
= 5683 137
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
all 5691
spec 289 1 908
spec 288 17 5693
+ 3004 1
= 5695 433
imp 5696 89
imp 1984 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
= 7 569
imp 5706 89
all 5707
imp 5708 89
+ 574 1
= 5710 725
imp 5711 89
imp 5709 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
spec 5718 1 908
= 179 272
imp 5722 89
all 5723
imp 5724 89
imp 5725 5685
imp 5726 89
spec 5700 5 908
mp 5725 908 908
mp 5684 5729 908
intro 5730
mp 5727 5728 5731
intro 5732
mp 5702 5721 5733
intro 5734
mp 5720 908 5735
intro 5736
gen 5737
mp 5686 908 5738
intro 5739
dne 5740
intro 5741
mp 5687 908 908
intro 5743
intro 5744
mp 5689 908 5745
intro 5746
dne 5747
mp 5687 5742 5748
intro 5749
mp 5682 908 908
intro 5751
intro 5752
mp 5689 908 5753
intro 5754
dne 5755
mp 5682 5750 5756
intro 5757
mp 5690 5758 908
mp 5705 908 5759
intro 5760
gen 5761
mp 5692 5694 5762
intro 5763
dne 5764
subst 5677 203 5 5678 5765
mp 5674 908 5766
intro 5767
gen 5768
mp 206 5671 5769
intro 5770
dne 5771
intro 5772
gen 5773
gen 5774
mp 308 5669 5775
intro 5776
= 278 178
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 276 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 288 5787
all 5788
= 5683 0
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5682 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
ind 288
+ 58 0
= 5801 0
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 270 5806
imp 5807 89
spec 5797 0 908
spec 270 1 908
mp 270 908 5810
* 203 0
+ 5812 0
= 5813 0
spec 5803 0 908
* 6 0
+ 5816 0
= 5817 1
mul0 203
law 5819
add0 5812
law 5821
subst 5818 5812 0 5820 5822
mp 5814 5815 5823
intro 5824
mp 5805 5811 5825
intro 5826
mp 5808 5809 5827
intro 5828
mp 5799 5800 5829
+ 577 5
= 5831 272
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 1984 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
mp 282 908 908
intro 5842
intro 5843
mp 284 908 5844
intro 5845
dne 5846
* 569 1
+ 5848 5
= 5849 567
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5709 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
= 6 272
imp 5860 89
s 178
+ 5862 1
= 5863 567
imp 5864 89
all 5865
imp 5866 89
+ 577 178
= 5868 272
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
spec 5857 6 908
= 179 567
imp 5877 89
all 5878
imp 5879 89
imp 5511 89
s 272
+ 5882 1
= 5883 5
imp 5884 89
all 5885
imp 5886 89
imp 5881 5887
imp 2004 5888
spec 220 6 908
spec 5889 272 5890
mp 5880 5891 908
mp 5861 5892 908
mp 5867 908 5893
+ 277 6
= 5895 178
spec 5870 1 908
+ 574 178
= 5898 1
s 278
+ 574 17
s 5901
= 5902 203
refl 5900
law 5904
subst 5903 278 17 908 5905
addS 277 5
law 5907
subst 5899 5900 178 5906 5908
mp 5896 5897 5909
intro 5910
mp 5872 5894 5911
intro 5912
mp 5875 5876 5913
intro 5914
mp 5859 908 5915
intro 5916
+ 577 0
= 5918 272
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 2905 5923
imp 5924 89
spec 5857 0 908
spec 270 122 908
mp 2905 908 5927
* 272 203
+ 5929 0
= 5930 178
spec 5920 203 908
+ 3424 0
= 5933 1
+ 277 272
= 3267 1
+ 64 1
+ 64 178
= 5937 5938
= 1 567
subst 5510 6 272 908 5529
refl 272
law 5942
subst 5940 272 6 5941 5943
+ 58 6
refl 5945
law 5946
subst 5939 6 272 5944 5947
subst 5936 5895 178 5909 5948
mulS 272 1
law 5950
add0 5929
law 5952
subst 5934 5929 5935 5951 5953
subst 5934 5935 178 5949 5954
mp 5931 5932 5955
intro 5956
mp 5922 5928 5957
intro 5958
mp 5925 5926 5959
intro 5960
mp 5859 908 5961
intro 5962
mp 5861 5917 5963
intro 5964
dne 5965
mp 5859 908 5966
intro 5967
gen 5968
mp 281 5847 5969
intro 5970
dne 5971
intro 5972
mp 276 908 908
intro 5974
intro 5975
mp 284 908 5976
intro 5977
dne 5978
mp 276 5973 5979
mp 5841 908 5980
intro 5981
gen 5982
mp 287 908 5983
intro 5984
dne 5985
intro 5986
gen 5987
mp 5789 5830 5988
gen 5989
mp 290 5777 5990
intro 5991
gen 3673
mp 271 5992 5993
intro 5994
spec 208 1 908
mp 202 5996 3647
intro 5997
gen 5998
mp 266 5995 5999
intro 6000
mp 102 908 1568
spec 92 1 908
mp 92 908 6003
intro 908
intro 6005
gen 6006
mp 252 6004 6007
intro 6008
mp 255 6002 6009
intro 6010
gen 6011
mp 259 6001 6012
intro 6013
spec 224 1 908
spec 223 0 6015
mp 243 6016 908
mp 112 6017 3576
intro 6018
gen 6019
mp 245 6014 6020
intro 6021
imp 127 89
= 231 230
= 123 137
imp 6025 89
all 6026
imp 6027 89
= 230 1595
imp 6029 2060
imp 6028 6030
= 1595 231
imp 6032 609
imp 5461 6033
all 6034
spec 236 5 908
spec 6035 17 6036
spec 6031 1 6037
imp 1994 89
imp 6039 1967
spec 216 17 908
spec 6040 5 6041
mp 6023 6042 908
mp 687 6038 6043
* 122 6
= 1 6045
refl 230
law 6047
subst 6046 230 231 908 6048
mp 6024 6044 6049
subst 335 5 17 6050 1561
mp 37 908 6051
intro 6052
= 1595 230
= 122 17
imp 6054 6055
imp 142 6056
* 137 203
= 6058 231
imp 6059 2709
imp 5074 6060
all 6061
spec 236 17 908
spec 6062 5 6063
spec 6057 1 6064
mp 127 6065 908
mp 232 6066 908
mp 37 908 6067
intro 6068
mp 6023 6053 6069
intro 6070
dne 6071
intro 6072
gen 6073
gen 6074
gen 6075
mp 240 6022 6076
intro 6077
* 1 6
= 6079 0
= 137 138
+ 137 0
= 1 6082
refl 2422
law 6084
subst 6083 2422 122 2424 6085
subst 6081 0 1 3645 6086
subst 5168 123 17 908 6087
intro 6088
= 5937 0
+ 1053 1
= 6091 0
imp 6092 201
spec 228 64 908
spec 6093 1 6094
+ 1053 5
= 6096 1
* 5 178
= 1 6098
mulS 1 5
law 6100
refl 6079
law 6102
subst 6099 6079 5937 6101 6103
subst 6097 6079 0 908 6104
mp 6090 6095 6105
mp 201 6089 6106
intro 6107
+ 6045 6079
+ 6045 0
= 6109 6110
+ 1 6098
= 6112 5563
= 6098 0
imp 6113 6114
* 17 272
+ 1 6116
= 6117 13
= 6116 5
imp 6118 6119
all 6120
spec 46 6079 908
spec 6121 0 6122
spec 6115 6045 6123
* 137 178
+ 6125 6098
= 6126 1
* 123 6
* 4921 178
= 6129 1
* 17 6
* 122 178
= 6132 1
+ 6125 0
= 1 6134
add0 6045
law 6136
refl 6110
law 6138
subst 6135 6110 6045 6137 6139
= 1 6125
refl 6045
law 6142
subst 6141 6045 6131 908 6143
subst 6133 6045 6110 6140 6144
* 1 178
= 6129 6146
refl 6128
law 6148
subst 6147 123 17 908 6149
subst 6130 6131 6110 6145 6150
+ 1329 122
+ 64 6152
+ 1 6153
= 1 6129
* 4573 5509
+ 5 137
+ 51 17
* 6157 6158
= 6159 1
+ 1 64
+ 6161 6152
+ 5 1053
+ 6163 1
+ 5 6091
= 6164 6165
spec 23 1 908
spec 22 64 6167
spec 6166 6152 6168
* 1 5509
* 122 5509
+ 6170 6171
* 5 6158
* 137 6158
+ 6173 6174
= 6175 1
+ 6161 6171
+ 6163 6174
= 6178 6164
= 6174 1
+ 122 1329
spec 4157 1329 4158
* 122 51
+ 6183 158
+ 1121 156
= 6185 1
+ 122 158
+ 137 156
= 6188 138
refl 6187
law 6190
subst 6189 158 1329 1645 6191
+ 1 156
= 6185 6193
spec 53 122 908
refl 6184
law 6196
subst 6194 6183 122 6195 6197
subst 6186 6187 6181 6192 6198
* 137 260
+ 1121 469
= 6200 6201
* 433 8
+ 434 436
= 6203 6204
all 6205
spec 74 122 908
spec 6206 51 6207
spec 6202 5 6208
subst 6180 6184 6181 6199 6209
subst 6180 6181 6152 6182 6210
refl 6177
law 6212
subst 6179 6171 6152 6211 6213
+ 1 6174
= 6175 6215
= 6173 1
+ 52 64
* 5 51
+ 6219 1053
+ 1 1053
= 6220 6221
spec 53 1 908
refl 6218
law 6224
subst 6222 52 1 6223 6225
* 5 260
+ 6219 59
= 6227 6228
spec 74 1 908
spec 73 51 6230
spec 6229 5 6231
subst 6217 6218 6161 6226 6232
refl 6172
law 6234
subst 6216 6170 6161 6233 6235
subst 6176 6177 6162 6214 6236
* 6157 1
+ 59 469
= 6238 6239
spec 80 1 908
spec 79 122 6241
spec 6240 5509 6242
subst 6160 6172 6162 6237 6243
subst 6160 6162 6154 6169 6244
* 4573 6
* 6157 178
= 6247 6238
refl 6246
law 6249
subst 6248 6 5509 5527 6250
spec 4157 1 4158
subst 6147 123 4573 6252 6149
subst 6130 6246 6156 6251 6253
subst 6130 6156 6154 6245 6254
subst 6155 6128 6154 6255 6149
+ 6152 6161
+ 744 137
+ 6258 6163
= 6259 1
+ 64 122
+ 1 6261
+ 1329 6262
+ 1053 137
+ 5 6264
+ 744 6265
= 6266 1
+ 1329 6261
+ 1 6268
+ 744 6264
+ 5 6270
= 6271 8
+ 744 6091
+ 744 1
+ 1053 6274
= 6273 6275
+ 1285 8
+ 1285 1
+ 5 6278
= 6277 6279
all 6280
spec 34 1329 908
spec 6281 64 6282
spec 6276 122 6283
refl 6269
law 6285
subst 6272 6268 6153 6284 6286
+ 744 8
+ 5 6274
= 6288 6289
spec 6281 1 6282
spec 6290 6261 6291
subst 6267 6269 6154 6287 6292
+ 122 6161
+ 1329 6294
+ 137 6163
+ 744 6296
= 6297 6274
= 6296 1
+ 122 64
+ 1 6300
+ 137 1053
+ 5 6302
= 6303 8
spec 4157 64 4158
refl 6301
law 6306
subst 6304 6300 6261 6305 6307
+ 137 8
+ 5 138
= 6309 6310
+ 433 8
+ 5 2954
= 6312 6313
all 6314
spec 34 122 908
spec 6315 1 6316
spec 6311 64 6317
subst 6299 6301 6262 6308 6318
refl 6295
law 6320
subst 6298 6294 6262 6319 6321
+ 6258 1
+ 744 138
= 6323 6324
+ 1285 5
+ 6326 1
= 6327 6277
all 6328
spec 23 1329 908
spec 6329 122 6330
spec 6325 6161 6331
subst 6260 6295 6263 6322 6332
subst 6260 6263 6154 6293 6333
+ 6152 6079
+ 6258 6098
= 6336 6323
= 6098 1
= 6098 59
subst 6339 6 5509 5527 6103
subst 6338 6170 6161 6233 6340
refl 6335
law 6342
subst 6337 6079 6161 6341 6343
= 6126 6112
= 6125 1
= 6125 469
subst 6347 6 5509 5527 6143
subst 6346 6171 6152 6211 6348
refl 6109
law 6350
subst 6345 6045 6152 6349 6351
subst 6127 6335 6257 6344 6352
subst 6127 6257 6154 6334 6353
subst 6127 6154 6128 6256 6354
subst 6127 6128 6110 6151 6355
mp 6111 6124 6356
mp 6080 6108 6357
mp 6055 908 6358
intro 6359
gen 6360
mp 126 908 6361
intro 6362
dne 6363
intro 6364
intro 6365
gen 6366
gen 6367
gen 6368
mp 237 6078 6369
intro 6370
+ 5 203
= 6372 0
= 203 0
imp 6373 6374
imp 227 6375
all 6376
= 5563 0
imp 6378 3623
ind 227
mp 6379 6380 3639
= 9 0
nz 8
law 6383
s 18
= 6385 1
+ 17 6
= 1 6387
addS 5 1
law 6389
refl 6372
law 6391
subst 6388 6372 9 6390 6392
subst 6386 6372 0 908 6393
mp 6382 6384 6394
intro 6395
dne 6396
intro 6397
intro 6398
gen 6399
mp 6377 6381 6400
gen 6401
mp 229 6371 6402
intro 6403
= 179 17
imp 6405 89
all 6406
imp 6407 89
spec 191 5 908
spec 5546 1 5547
spec 2006 5 6410
imp 611 2004
imp 131 6412
spec 220 5 908
spec 6413 1 6414
mp 118 6415 908
mp 197 6416 908
mp 196 6411 6417
mp 214 6418 908
mp 6408 6409 6419
intro 6420
dne 6421
intro 6422
intro 6423
gen 6424
gen 6425
mp 225 6404 6426
intro 6427
mp 202 5996 908
= 568 122
imp 6430 89
all 6431
imp 6432 89
spec 6431 1 908
+ 567 5
= 6435 1
= 1 143
refl 145
law 6438
subst 6437 145 17 908 6439
subst 310 17 145 6440 3681
= 6435 138
+ 51 4573
+ 122 203
+ 137 6
= 1 6445
= 6445 1
+ 122 260
+ 137 5509
= 6449 1
+ 51 123
+ 51 4921
= 6452 260
refl 6451
law 6454
subst 6453 123 4573 6252 6455
+ 137 260
+ 51 138
= 6457 6458
spec 6315 51 6316
spec 6459 1 6460
subst 6450 6451 6443 6456 6461
= 6445 138
refl 6444
law 6464
subst 6463 203 260 5575 6465
subst 6447 6448 6443 6462 6466
subst 6446 6444 6443 6467 6465
+ 51 122
+ 6469 1
+ 51 137
+ 6471 5
= 6472 1
+ 6471 1
= 6474 6458
+ 5509 1
+ 51 8
= 6476 6477
all 6478
spec 23 51 908
spec 6479 122 6480
spec 6475 1 6481
subst 6473 6451 6443 6456 6482
= 6435 13
= 567 1
spec 4157 51 4158
= 1 5488
= 5488 1
s 2422
s 6082
= 6490 203
refl 6489
law 6492
subst 6491 2422 122 2424 6493
addS 122 0
law 6495
subst 6488 6489 272 6494 6496
refl 5475
law 6498
subst 6487 5475 272 6497 6499
subst 6485 5475 6469 6486 6500
refl 589
law 6502
subst 6484 272 6469 6501 6503
subst 6436 6470 6443 6483 6504
subst 6436 6443 6444 6468 6505
subst 6442 203 5 5678 6506
subst 6436 145 17 6441 6507
mp 1997 6434 6508
intro 6509
mp 6433 908 6510
intro 6511
gen 6512
mp 206 6429 6513
intro 6514
dne 6515
mp 2000 908 6516
intro 6517
= 122 123
= 1 2422
add0 17
law 6521
refl 5515
law 6523
subst 6520 5515 17 6522 6524
subst 6519 0 1 3645 6525
subst 2683 25 5 908 6526
mp 37 908 6527
intro 6528
dne 6529
mp 2000 908 6530
intro 6531
mp 202 6518 6532
intro 6533
dne 6534
mp 2000 908 6535
intro 6536
gen 6537
mp 117 908 6538
intro 6539
dne 6540
intro 6541
intro 6542
gen 6543
gen 6544
mp 221 6428 6545
intro 6546
imp 196 89
= 8 178
imp 6549 89
all 6550
imp 6551 89
imp 6548 6552
all 6553
imp 216 6554
all 6555
imp 112 89
imp 6557 243
all 6558
ind 216
mp 112 908 3576
intro 6561
dne 6562
intro 6563
gen 6564
mp 6559 6560 6565
= 8 567
imp 6567 89
all 6568
imp 6569 89
spec 185 1 908
spec 184 17 6571
spec 6040 1 908
imp 1994 2937
spec 185 17 908
spec 6574 1 6575
mp 131 6576 908
subst 2909 203 5 5678 6577
mp 2000 908 6578
intro 6579
mp 3537 6573 6580
mp 3541 6572 6581
subst 6570 203 5 5678 6582
mp 1895 908 6583
intro 6584
gen 6585
mp 206 6429 6586
intro 6587
dne 6588
mp 6552 908 6589
intro 6590
= 8 272
imp 6592 89
all 6593
imp 6594 89
spec 112 6 908
subst 6595 0 1 3645 6596
mp 6552 908 6597
intro 6598
mp 202 6591 6599
intro 6600
dne 6601
intro 6602
gen 6603
intro 6604
gen 6605
mp 6556 6566 6606
mp 217 6547 6607
intro 6608
imp 6374 89
= 6 203
imp 6611 89
all 6612
imp 6613 89
imp 6610 6614
imp 208 6615
all 6616
imp 3623 89
= 0 203
imp 6619 89
all 6620
imp 6621 89
imp 6618 6622
ind 208
mp 3623 908 2032
intro 6625
dne 6626
intro 6627
mp 6623 6624 6628
= 203 203
spec 6612 1 908
refl 203
law 6632
mp 6630 6631 6633
intro 6634
intro 6635
intro 6636
gen 6637
mp 6617 6629 6638
mp 209 6609 6639
intro 6640
mp 196 6411 908
spec 120 1 908
spec 119 5 6643
subst 335 5 1 908 1561
mp 1942 6644 6645
mp 214 6642 6646
mp 6408 6409 6647
intro 6648
intro 6649
gen 6650
gen 6651
mp 200 6641 6652
intro 6653
nz 1
law 6655
= 6372 4073
+ 1 6
= 6658 5563
= 6 0
imp 6659 6660
+ 1 178
= 6662 13
= 178 5
imp 6663 6664
all 6665
spec 46 203 908
spec 6666 0 6667
spec 6661 5 6668
= 6387 1
+ 178 5
= 6671 1
= 1 5515
refl 4073
law 6674
subst 6673 4073 5 4075 6675
subst 6672 5 4073 6676 908
+ 51 13
= 1 6671
+ 6158 5
= 6680 1
+ 51 18
= 6682 260
refl 6477
law 6684
subst 6683 8 13 5019 6685
+ 6158 1
+ 51 25
= 6687 6688
spec 6479 5 6480
spec 6689 1 6690
subst 6681 6477 6678 6686 6691
= 6671 13
refl 7
law 6694
subst 6693 6 5509 5527 6695
subst 6672 6476 6678 6692 6696
subst 6679 7 6678 6697 6695
+ 5 260
+ 17 5509
= 6700 1
+ 17 260
= 6702 6688
+ 122 8
+ 5 123
= 6704 6705
all 6706
spec 34 5 908
spec 6707 51 6708
spec 6703 1 6709
subst 6701 6477 6678 6686 6710
= 6387 25
subst 6712 203 260 5575 6392
subst 6670 6699 6678 6711 6713
subst 6670 6678 7 6698 6714
subst 6670 7 4073 6677 6715
mp 6657 6669 6716
mp 6374 6656 6717
mp 89 908 6718
intro 6719
gen 6720
mp 189 908 6721
intro 6722
dne 6723
intro 6724
gen 6725
mp 192 6654 6726
intro 6727
spec 2974 1 908
+ 272 5
= 6730 203
= 1 145
refl 25
law 6733
subst 6732 25 5 908 6734
subst 335 5 25 6735 1561
= 6730 1
+ 51 42
s 25
s 145
= 1 6740
= 6740 1
+ 42 51
+ 4538 51
= 6744 1
+ 1 6158
= 6699 6477
spec 34 1 908
spec 33 51 6748
spec 6747 17 6749
+ 1 5447
+ 5 5475
= 6752 8
spec 4574 51 4575
refl 6751
law 6755
subst 6753 5447 6158 6754 6756
+ 4538 1
= 6758 6705
spec 22 17 6167
spec 6759 51 6760
subst 6745 6751 6746 6757 6761
subst 6745 6746 6738 6750 6762
s 42
= 1 6744
+ 42 0
s 6766
+ 4538 0
s 6768
= 6769 203
add0 42
law 6771
refl 6767
law 6773
subst 6770 6766 42 6772 6774
addS 42 0
law 6776
subst 6745 6767 6764 6775 6777
refl 6743
law 6779
subst 6765 6743 6764 6778 6780
= 6740 203
refl 6739
law 6783
subst 6782 25 42 4576 6784
subst 6742 6764 6743 6781 6785
subst 6742 6743 6738 6763 6786
subst 6741 6739 6738 6787 6784
+ 6469 5
= 6789 1
+ 51 145
= 6791 260
refl 6688
law 6793
subst 6792 25 42 4576 6794
= 6470 6451
spec 6479 17 6480
spec 6796 1 6797
subst 6790 6688 6738 6795 6798
= 6730 13
= 272 1
= 1 5475
= 5475 1
= 6489 203
refl 5516
law 6805
subst 6804 5515 17 6522 6806
addS 17 0
law 6808
subst 6803 5516 178 6807 6809
refl 5447
law 6811
subst 6802 5447 178 6810 6812
subst 6801 5447 6158 6754 6813
refl 179
law 6815
subst 6800 178 6158 6814 6816
subst 6737 6687 6738 6799 6817
subst 6737 6738 6739 6788 6818
subst 6731 25 5 6736 6819
mp 180 6729 6820
intro 6821
mp 2976 908 6822
intro 6823
gen 6824
mp 117 908 6825
intro 6826
dne 6827
intro 6828
gen 6829
gen 6830
mp 186 6728 6831
intro 6832
spec 140 1 908
+ 123 5
= 6835 18
= 5054 123
= 4921 122
imp 6837 6838
+ 433 17
+ 6840 1
= 6841 8
= 6840 5
imp 6842 6843
all 6844
spec 40 123 908
spec 6845 17 6846
spec 6839 5 6847
+ 4921 17
= 6849 1
+ 1 4538
+ 143 5
= 1 6852
= 6852 1
+ 4840 5
= 6855 1
+ 5 4573
spec 6707 1 6708
spec 32 122 6858
+ 17 4921
= 6860 25
refl 6705
law 6862
subst 6861 123 4573 6252 6863
+ 4840 1
+ 17 138
= 6865 6866
= 169 6704
all 6868
spec 23 5 908
spec 6869 122 6870
spec 6867 1 6871
subst 6856 6705 6857 6864 6872
subst 6856 6857 6851 6859 6873
= 6852 13
refl 169
law 6876
subst 6875 145 4538 4865 6877
subst 6854 6758 6851 6874 6878
subst 6853 169 6851 6879 6877
+ 4573 5
+ 6157 17
= 6882 1
+ 1 145
+ 5 143
= 6885 8
refl 6884
law 6887
subst 6886 145 4538 4865 6888
+ 6157 1
= 6890 6310
spec 22 122 6167
spec 6891 5 6892
subst 6883 6884 6851 6889 6893
= 6849 42
refl 6835
law 6896
subst 6895 123 4573 6252 6897
subst 6850 6881 6851 6894 6898
subst 6850 6851 169 6880 6899
subst 6850 169 18 908 6900
mp 6836 6848 6901
mp 124 6834 6902
intro 6903
mp 142 908 6904
intro 6905
gen 6906
mp 172 908 6907
intro 6908
dne 6909
intro 6910
gen 6911
gen 6912
gen 6913
mp 177 6833 6914
intro 6915
+ 1599 1
= 6917 156
imp 6918 89
all 6919
imp 6920 89
* 725 137
+ 6922 1
= 6923 1599
imp 6924 89
all 6925
imp 6926 89
+ 1329 469
+ 1599 6928
= 6929 156
spec 6925 6928 908
+ 744 64
+ 6922 6932
= 6933 1054
+ 725 17
= 1 6935
refl 5065
law 6937
subst 6936 5065 137 908 6938
subst 880 137 5065 6939 3105
* 6935 5
+ 744 6941
+ 6922 6942
* 6935 1
= 6943 6944
= 1 4921
refl 123
law 6947
subst 6946 123 17 908 6948
subst 310 17 123 6949 3681
= 6943 1
+ 1329 1285
+ 1616 6952
+ 64 6953
* 5065 123
* 6935 4921
= 1 6956
= 6956 1
+ 5 433
* 6959 4573
+ 17 725
* 6961 6157
= 6962 1
+ 64 1329
+ 1616 1285
+ 6964 6965
+ 1053 744
+ 4289 1296
+ 6967 6968
= 6969 1
+ 1329 6965
+ 64 6971
+ 744 6968
+ 1053 6973
= 6974 6091
+ 4289 1
+ 744 6976
+ 4289 6274
= 6977 6978
spec 6281 1616 6282
spec 6979 1285 6980
refl 6972
law 6982
subst 6975 6971 6953 6981 6983
+ 6967 1
= 6985 6275
+ 749 5
+ 6987 1
+ 749 8
= 6988 6989
all 6990
spec 23 64 908
spec 6991 1329 6992
spec 6986 6965 6993
subst 6970 6972 6954 6984 6994
* 5 4573
* 433 4573
+ 6996 6997
* 17 6157
* 725 6157
+ 6999 7000
= 7001 1
+ 6964 6997
+ 6967 7000
= 7004 6985
= 7000 1
+ 436 1599
+ 1448 6922
= 7008 1
+ 1616 1599
+ 4289 6922
= 7011 6976
= 2099 4175
spec 66 433 908
spec 7013 122 7014
refl 7010
law 7016
subst 7012 1599 1285 7015 7017
+ 1 6922
= 7008 7019
spec 7013 1 7014
refl 7007
law 7022
subst 7020 436 1616 7021 7023
subst 7009 7010 6965 7018 7024
* 725 8
+ 1448 2099
= 7026 7027
spec 5346 1 5347
spec 7028 122 7029
subst 7006 7007 6965 7025 7030
refl 7003
law 7032
subst 7005 6997 6965 7031 7033
+ 1 7000
= 7001 7035
= 6999 1
+ 59 1329
+ 69 744
+ 1 744
= 7039 7040
refl 7038
law 7042
subst 7041 59 64 980 7043
* 122 8
+ 158 316
= 7045 7046
all 7047
spec 74 5 908
spec 7048 1 7049
spec 72 122 7050
subst 7037 7038 6964 7044 7051
refl 6998
law 7053
subst 7036 6996 6964 7052 7054
subst 7002 7003 6966 7034 7055
* 6961 1
+ 70 2099
= 7057 7058
* 145 1
+ 316 59
= 7060 7061
all 7062
spec 80 5 908
spec 7063 433 7064
spec 7059 4573 7065
subst 6963 6998 6966 7056 7066
subst 6963 6966 6954 6995 7067
* 6959 123
* 6961 4921
= 7070 7057
refl 7069
law 7072
subst 7071 123 4573 6252 7073
* 1 4921
= 6956 7075
spec 4645 5 4646
refl 6955
law 7078
subst 7076 5065 6959 7077 7079
subst 6958 7069 6960 7074 7080
subst 6958 6960 6954 7068 7081
subst 6957 6955 6954 7082 7079
+ 1616 1329
+ 64 7084
+ 1285 7085
+ 4289 744
+ 1053 7087
+ 1296 7088
= 7089 1
+ 1285 7084
+ 64 7091
+ 1296 7087
+ 1053 7093
= 7094 6091
= 7093 1
+ 1285 1329
+ 1616 7097
+ 1296 744
+ 4289 7099
= 7100 6976
+ 1296 1
+ 1 1296
= 7102 7103
spec 15 1285 908
spec 7104 1329 7105
refl 7098
law 7107
subst 7101 7097 6952 7106 7108
+ 1296 6976
+ 4289 7102
= 7110 7111
+ 1397 8
+ 1397 1
+ 5 7114
= 7113 7115
all 7116
spec 34 1285 908
spec 7117 1616 7118
spec 7112 1329 7119
subst 7096 7098 6953 7109 7120
refl 7092
law 7122
subst 7095 7091 6953 7121 7123
+ 1296 6091
+ 1053 7102
= 7125 7126
spec 7117 64 7118
spec 7127 7084 7128
subst 7090 7092 6954 7124 7129
* 5065 1
+ 1329 7131
+ 1285 7132
+ 1296 6942
= 7134 7102
= 6942 1
+ 64 1616
+ 1329 7137
+ 1053 4289
+ 744 7139
= 7140 1
+ 1329 1616
+ 64 7142
+ 744 4289
+ 1053 7144
= 7145 6091
= 6274 7040
spec 15 1329 908
spec 7147 1616 7148
refl 7143
law 7150
subst 7146 7142 7084 7149 7151
spec 6276 1616 6283
subst 7141 7143 7085 7152 7153
= 6942 6274
= 6941 1
* 6959 1
* 6961 5
= 7158 1
+ 59 436
+ 69 1448
= 7161 1
+ 64 436
+ 1053 1448
= 7164 6091
refl 7163
law 7166
subst 7165 436 1616 7021 7167
= 7161 5315
refl 7160
law 7170
subst 7169 59 64 980 7171
subst 7162 7163 7137 7168 7172
spec 7059 1 7065
subst 7159 7160 7137 7173 7174
= 6941 64
refl 7131
law 7177
subst 7176 5065 6959 7077 7178
subst 7156 7157 7137 7175 7179
refl 7132
law 7181
subst 7155 7131 7137 7180 7182
subst 7136 7138 7085 7154 7183
refl 7133
law 7185
subst 7135 7132 7085 7184 7186
+ 1 6942
= 6943 7188
+ 1599 7132
refl 7190
law 7191
subst 7189 1599 1285 7015 7192
subst 6951 7133 7086 7187 7193
subst 6951 7086 6954 7130 7194
subst 6951 6954 6955 7083 7195
subst 6945 123 17 6950 7196
subst 6934 5065 137 6940 7197
mp 6930 6931 7198
intro 7199
mp 6927 908 7200
intro 7201
gen 7202
mp 126 908 7203
intro 7204
dne 7205
mp 6921 908 7206
intro 7207
gen 7208
mp 141 908 7209
intro 7210
dne 7211
intro 7212
intro 7213
gen 7214
gen 7215
gen 7216
gen 7217
mp 168 6916 7218
intro 7219
+ 433 122
+ 7221 1
= 7222 143
imp 7223 89
all 7224
imp 7225 89
+ 725 137
+ 7227 1
= 7228 7221
imp 7229 89
all 7230
imp 7231 89
+ 7221 8
= 7233 143
spec 7230 8 908
+ 7227 18
= 7236 4573
+ 6935 1
= 7236 7238
= 7236 1
+ 122 433
+ 5 7241
+ 1 7242
+ 5065 123
+ 6935 4921
= 1 7245
= 7245 1
+ 6959 4573
+ 6961 6157
= 7249 1
+ 1 7241
+ 5 7251
spec 32 7241 6858
+ 433 4573
+ 5 7254
+ 725 6157
+ 17 7256
= 7257 25
= 7256 1
+ 1 7221
+ 5 7227
= 7261 8
spec 4645 122 4646
refl 7260
law 7264
subst 7262 7221 7241 7263 7265
+ 1290 8
+ 5 4774
= 7267 7268
all 7269
spec 34 433 908
spec 7270 1 7271
spec 4529 122 7272
subst 7259 7260 7251 7266 7273
refl 7255
law 7275
subst 7258 7254 7251 7274 7276
+ 6961 1
+ 17 2959
= 7278 7279
spec 6869 433 6870
spec 7280 4573 7281
subst 7250 7255 7252 7277 7282
subst 7250 7252 7243 7253 7283
+ 6959 123
+ 6961 4921
= 7286 7278
refl 7285
law 7288
subst 7287 123 4573 6252 7289
+ 1 4921
= 7245 7291
refl 7244
law 7293
subst 7292 5065 6959 7077 7294
subst 7247 7285 7248 7290 7295
subst 7247 7248 7243 7284 7296
subst 7246 7244 7243 7297 7294
+ 7241 13
+ 137 725
+ 7300 4997
= 7301 1
+ 1 6959
+ 122 7303
+ 5 6961
+ 137 7305
= 7306 1
+ 122 6959
+ 1 7308
+ 137 6961
+ 5 7310
= 7311 8
+ 137 25
= 7313 6866
spec 6315 5 6316
spec 7314 433 7315
refl 7309
law 7317
subst 7312 7308 7242 7316 7318
spec 6311 6959 6317
subst 7307 7309 7243 7319 7320
+ 433 13
+ 122 7322
+ 725 4997
+ 137 7324
= 7325 138
= 7324 1
+ 1 5065
+ 5 6935
= 7329 8
refl 7328
law 7331
subst 7330 5065 6959 7077 7332
spec 4529 5 7272
subst 7327 7328 7303 7333 7334
refl 7323
law 7336
subst 7326 7322 7303 7335 7337
+ 7300 1
+ 137 2959
= 7339 7340
= 5066 6312
all 7342
spec 23 122 908
spec 7343 433 7344
spec 7341 13 7345
subst 7302 7323 7304 7338 7346
subst 7302 7304 7243 7321 7347
+ 7241 8
+ 7300 18
= 7350 7339
refl 7349
law 7352
subst 7351 8 13 5019 7353
+ 1 18
= 7236 7355
refl 7233
law 7357
subst 7356 7221 7241 7263 7358
subst 7240 7349 7299 7354 7359
subst 7240 7299 7243 7348 7360
subst 7240 7243 7244 7298 7361
subst 7239 123 17 6950 7362
subst 7237 5065 137 6940 7363
mp 7234 7235 7364
intro 7365
mp 7232 908 7366
intro 7367
gen 7368
mp 126 908 7369
intro 7370
dne 7371
mp 7226 908 7372
intro 7373
gen 7374
mp 141 908 7375
intro 7376
dne 7377
intro 7378
intro 7379
gen 7380
gen 7381
gen 7382
gen 7383
mp 155 7220 7384
intro 7385
= 6309 17
spec 2956 8 908
+ 433 18
= 7389 1
= 7389 13
= 1 6840
refl 4921
law 7393
subst 7392 4921 122 908 7394
refl 122
law 7396
subst 853 122 4921 7395 7397
+ 1 6157
+ 6840 5
= 1 7400
= 7400 1
+ 17 433
+ 7403 5
= 7404 1
+ 5 3091
spec 32 137 6858
+ 17 5065
= 7408 25
spec 4281 1 4282
refl 6310
law 7411
subst 7409 138 3091 7410 7412
+ 7403 1
+ 17 2954
= 7414 7415
spec 6869 137 6870
spec 7416 1 7417
subst 7405 6310 7406 7413 7418
subst 7405 7406 7399 7407 7419
= 7400 13
spec 4281 5 4282
refl 5054
law 7423
subst 7421 4921 6157 7422 7424
subst 7402 6890 7399 7420 7425
subst 7401 5054 7399 7426 7424
+ 137 13
+ 433 4997
= 7429 1
+ 5 6840
= 7431 8
refl 7291
law 7433
subst 7432 4921 6157 7422 7434
spec 4530 1 4531
spec 6314 5 7436
subst 7430 7291 7399 7435 7437
= 7389 2954
refl 6309
law 7440
subst 7439 8 13 5019 7441
subst 7390 7428 7399 7438 7442
subst 7390 7399 5054 7427 7443
subst 7391 4921 122 7398 7444
subst 7390 123 17 6950 7445
mp 7387 7388 7446
intro 7447
mp 2958 908 7448
intro 7449
gen 7450
mp 126 908 7451
intro 7452
dne 7453
mp 5461 908 7454
intro 7455
gen 7456
mp 126 908 7457
intro 7458
dne 7459
intro 7460
intro 7461
gen 7462
gen 7463
gen 7464
mp 136 7386 7465
intro 7466
= 4073 1
spec 116 0 908
= 5515 1
subst 7470 5 1 908 4075
mp 7468 7469 7471
intro 7472
intro 7473
gen 7474
gen 7475
mp 121 7467 7476
intro 7477
spec 110 1 908
mp 3 7479 2632
intro 7480
gen 7481
mp 113 7478 7482
intro 7483
= 5563 1
spec 105 0 908
mp 7485 7486 5567
intro 7487
gen 7488
mp 108 7484 7489
intro 7490
* 1 0
= 7492 0
spec 100 0 908
mul0 1
law 7495
mp 7493 7494 7496
intro 7497
gen 7498
mp 103 7491 7499
intro 7500
spec 95 1 908
spec 56 1 908
mp 56 7502 7503
intro 7504
gen 7505
mp 98 7501 7506
intro 7507
spec 90 51 908
mp 53 7509 6223
intro 7510
gen 7511
mp 93 7508 7512
intro 7513
* 69 203
* 17 231
= 7515 7516
imp 84 7517
all 7518
* 59 0
* 5 7492
= 7520 7521
ind 84
* 69 0
= 7524 1
= 2411 70
= 1 3625
refl 7492
law 7528
subst 7527 7492 0 7496 7529
refl 3625
law 7531
subst 7526 0 7492 7530 7532
= 1 2411
mul0 5
law 7535
subst 7534 3625 0 7536 7532
subst 2023 3625 7521 7533 7537
mul0 59
law 7539
subst 7525 0 7521 7538 7540
mp 7522 7523 7541
* 536 6
= 7543 1
+ 82 69
* 536 5
+ 7546 536
= 7547 1
+ 83 69
* 122 69
+ 7550 536
= 7551 1
+ 59 5
* 17 7553
+ 69 17
* 122 7555
= 7556 316
= 1 6131
mulS 5 1
law 7559
refl 231
law 7561
subst 7558 231 7553 7560 7562
refl 7554
law 7564
subst 7557 7553 231 7563 7565
= 1 7556
* 122 295
+ 7550 316
= 7568 7569
* 137 8
+ 467 469
= 7571 7572
all 7573
spec 74 17 908
spec 7574 59 7575
spec 7570 5 7576
subst 7567 7554 7549 7577 7565
subst 7552 7554 7516 7566 7578
+ 1 536
= 7547 7580
refl 7545
law 7582
subst 7581 82 83 908 7583
subst 7548 7549 7516 7579 7584
mulS 69 1
law 7586
subst 7544 7545 7516 7585 7587
intro 7588
gen 7589
mp 7519 7542 7590
gen 7591
gen 7592
mp 87 7514 7593
intro 7594
* 5029 5
= 7596 1
* 1 18
* 5 5029
= 7599 1
+ 977 64
+ 1329 1053
= 7602 1
+ 70 64
+ 158 1053
= 7605 2371
spec 66 1 908
spec 65 5 7607
refl 7604
law 7609
subst 7606 64 59 7608 7610
= 7602 6221
spec 65 17 7607
refl 7601
law 7614
subst 7612 977 70 7613 7615
subst 7603 7604 77 7611 7616
* 5 123
+ 1329 59
= 7618 7619
spec 73 17 6230
spec 7620 5 7621
subst 7600 7601 77 7617 7622
* 5029 1
* 1 5029
= 7624 7625
spec 66 18 908
spec 7626 1 7627
subst 7597 7598 77 7623 7628
gen 7629
gen 7630
gen 7631
mp 81 7595 7632
intro 7633
* 17 6372
+ 69 230
= 7635 7636
imp 72 7637
all 7638
* 5 5563
+ 59 3625
= 7640 7641
ind 72
* 17 4073
= 7644 1
= 69 1
+ 59 0
+ 69 0
= 7648 295
refl 7647
law 7650
subst 7649 0 3625 7537 7651
= 1 7648
add0 59
law 7654
subst 7653 7647 59 7655 7651
subst 7646 7647 7641 7652 7656
= 7644 70
refl 7640
law 7659
subst 7658 5563 1 5567 7660
subst 7645 59 7641 7657 7661
mp 7642 7643 7662
* 122 6387
= 7664 1
* 17 9
* 122 6385
= 7667 1
+ 68 17
* 122 18
+ 7670 122
= 7671 1
+ 71 17
+ 536 158
+ 7674 122
= 7675 1
+ 70 17
+ 69 7677
+ 158 122
+ 536 7679
= 7680 537
mulS 17 1
law 7682
subst 6046 230 7677 7683 6048
refl 7678
law 7685
subst 7681 7677 230 7684 7686
+ 7674 1
+ 536 2371
= 7688 7689
+ 2690 1
+ 594 8
= 7691 7692
all 7693
spec 23 69 908
spec 7694 70 7695
spec 7690 17 7696
subst 7676 7678 7636 7687 7697
= 7671 4573
refl 7669
law 7700
subst 7699 68 71 908 7701
subst 7672 7673 7636 7698 7702
mulS 17 8
law 7704
subst 7668 7669 7636 7703 7705
= 7664 316
refl 7635
law 7708
subst 7707 6372 9 6390 7709
subst 7665 7666 7636 7706 7710
intro 7711
gen 7712
mp 7639 7663 7713
gen 7714
gen 7715
mp 75 7634 7716
intro 7717
* 203 5
= 231 7719
imp 65 7720
all 7721
= 7492 48
ind 65
= 3625 1
= 1 2635
spec 49 1 908
refl 48
law 7728
subst 7726 48 0 7727 7729
subst 7725 0 48 7730 7496
mp 7723 7724 7731
= 6131 1
= 7555 1
+ 64 5
* 6 17
= 1 7736
spec 62 1 908
spec 61 5 7738
refl 7719
law 7740
subst 7737 7719 7735 7739 7741
= 7555 42
refl 7553
law 7744
subst 7743 59 64 908 7745
subst 7734 7735 7719 7742 7746
subst 7733 7553 7719 7747 7560
intro 7748
gen 7749
mp 7722 7732 7750
gen 7751
mp 67 7718 7752
intro 7753
* 6 203
+ 231 203
= 7755 7756
imp 61 7757
all 7758
+ 7492 0
= 5812 7760
ind 61
= 5816 1
+ 3625 0
= 1 7764
add0 7492
law 7766
refl 7760
law 7768
subst 7765 7760 7492 7767 7769
subst 2023 7492 7760 7770 7530
subst 7763 0 7760 7771 5820
mp 7761 7762 7772
* 178 6
= 7774 1
+ 2989 178
= 7776 1
+ 60 6
+ 69 5
+ 7779 178
= 7780 1
+ 60 5
s 7782
+ 7779 17
s 7784
= 7785 1
+ 7553 1
s 7787
+ 7555 5
s 7789
= 7790 1
+ 7553 203
+ 7555 6
= 7793 6658
refl 7792
law 7795
subst 7794 7553 231 7563 7796
= 1 7793
addS 7553 1
law 7799
subst 7798 7792 7788 7800 7796
subst 7791 7792 7756 7797 7801
= 7785 203
+ 7779 1
+ 295 5
= 7804 7805
+ 2623 1
+ 537 5
= 7807 7808
all 7809
spec 29 59 908
spec 7810 1 7811
spec 7806 5 7812
refl 7783
law 7814
subst 7803 7782 7787 7813 7815
subst 7786 7788 7756 7802 7816
addS 60 5
law 7818
subst 7781 7783 7756 7817 7819
= 7776 6662
subst 7821 58 60 908 5947
subst 7777 7778 7756 7820 7822
mulS 6 1
law 7824
subst 7775 5945 7756 7823 7825
intro 7826
gen 7827
mp 7759 7773 7828
gen 7829
mp 63 7754 7830
intro 7831
* 51 203
= 7833 203
imp 56 7834
all 7835
* 51 0
= 7837 0
ind 56
mul0 51
law 7840
mp 7838 7839 7841
* 51 6
= 7843 1
+ 55 51
* 51 5
+ 7846 51
= 7847 1
+ 55 0
s 7849
+ 7846 0
s 7851
= 7852 1
s 55
s 7846
= 7855 203
refl 7854
law 7857
subst 7856 55 1 908 7858
= 7852 203
add0 55
law 7861
refl 7850
law 7863
subst 7860 7849 55 7862 7864
subst 7853 7854 203 7859 7865
addS 55 0
law 7867
subst 7848 7850 203 7866 7868
mulS 51 1
law 7870
subst 7844 7845 203 7869 7871
intro 7872
gen 7873
mp 7836 7842 7874
mp 57 7832 7875
intro 7876
= 6219 1
+ 7492 1
+ 3625 5
= 7880 1
= 7880 13
refl 7879
law 7883
subst 7882 7492 0 7496 7884
subst 7881 2 1 2632 7885
mulS 1 0
law 7887
subst 7878 7879 1 7886 7888
gen 7889
mp 54 7877 7890
intro 7891
* 0 203
= 7893 0
imp 49 7894
all 7895
* 0 0
= 7897 0
ind 49
mul0 0
law 7900
mp 7898 7899 7901
* 0 6
= 7903 1
+ 48 0
+ 2635 0
= 7906 1
add0 48
law 7908
subst 7907 48 0 908 7909
mulS 0 1
law 7911
subst 7904 7905 0 7910 7912
intro 7913
gen 7914
mp 7896 7902 7915
mp 50 7892 7916
intro 7917
= 123 25
imp 7919 6055
= 138 8
imp 7921 2709
all 7922
spec 40 17 908
spec 7923 5 7924
spec 7920 1 7925
= 145 1
= 4538 1
spec 14 5 5557
subst 7928 13 8 7929 908
subst 7927 42 8 7930 4576
mp 36 7926 7931
intro 7932
gen 7933
gen 7934
gen 7935
mp 47 7918 7936
intro 7937
+ 17 203
= 7939 6372
imp 7940 37
imp 38 7941
all 7942
= 4073 5563
imp 7944 114
ind 38
subst 7470 5563 1 5567 908
subst 610 4073 1 7947 6676
intro 7948
mp 7945 7946 7949
= 6739 9
inj 25 8
law 7952
+ 122 6
= 7954 1
subst 7955 6372 9 6390 908
= 1 7954
addS 17 1
law 7958
refl 7939
law 7960
subst 7957 7939 6739 7959 7961
subst 6742 7939 9 7956 7962
mp 7951 7953 7963
mp 36 908 7964
intro 7965
intro 7966
gen 7967
mp 7943 7950 7968
gen 7969
gen 7970
mp 41 7938 7971
intro 7972
+ 122 18
= 7974 1
+ 5029 5
= 7976 1
+ 4997 1
+ 5120 1
+ 17 123
= 7979 7980
spec 6869 17 6870
spec 7981 1 7982
= 7976 13
spec 4574 5 4575
refl 19
law 7986
subst 7984 18 4997 7985 7987
subst 7977 7978 31 7983 7988
= 1 7976
+ 5029 1
+ 122 25
= 7991 7992
= 5054 6309
all 7994
spec 23 17 908
spec 7995 5 7996
spec 7993 1 7997
subst 7990 19 20 7998 7987
subst 7975 19 31 7989 7999
gen 8000
gen 8001
gen 8002
mp 35 7973 8003
intro 8004
+ 17 13
+ 145 17
= 1 8007
spec 7995 1 7996
spec 6868 5 8009
refl 26
law 8011
subst 8008 26 8006 8010 8012
= 7974 123
refl 20
law 8015
subst 8014 8 13 5019 8016
subst 7975 8006 26 8013 8017
subst 7977 20 26 8018 7998
gen 8019
gen 8020
gen 8021
mp 30 8005 8022
intro 8023
+ 18 203
+ 17 6372
= 8025 8026
imp 21 8027
all 8028
+ 8 0
+ 5 5563
= 8030 8031
ind 21
+ 18 0
= 8034 1
= 18 25
= 1 4073
refl 5563
law 8038
subst 8037 5563 1 5567 8039
refl 8
law 8041
subst 8036 1 5563 8040 8042
add0 8
law 8044
subst 8035 8 8031 8043 8045
mp 8032 8033 8046
+ 5029 6
= 8048 1
s 19
s 7976
= 8051 1
s 20
s 7974
= 8054 1
+ 17 9
+ 122 6385
= 8057 123
refl 8056
law 8059
subst 8058 9 6372 6393 8060
= 1 8057
addS 17 8
law 8063
subst 8062 8056 8053 8064 8060
subst 8055 8056 8026 8061 8065
= 8051 203
refl 8050
law 8068
subst 8067 19 20 908 8069
subst 8052 8053 8026 8066 8070
addS 18 1
law 8072
subst 8049 8050 8026 8071 8073
intro 8074
gen 8075
mp 8029 8047 8076
gen 8077
gen 8078
mp 24 8024 8079
intro 8080
+ 203 5
= 6372 8082
imp 14 8083
all 8084
= 5563 2
ind 14
= 1 5055
refl 2
law 8089
subst 8088 2 1 2632 8090
subst 7468 1 2 8091 5567
mp 8086 8087 8092
s 13
+ 6 17
= 1 8095
spec 11 1 908
spec 10 5 8097
refl 8082
law 8099
subst 8096 8082 8094 8098 8100
= 6385 203
refl 9
law 8103
subst 8102 8 13 908 8104
subst 6386 8094 8082 8101 8105
subst 6670 9 8082 8106 6390
intro 8107
gen 8108
mp 8085 8093 8109
gen 8110
mp 16 8081 8111
intro 8112
+ 6 203
s 6372
= 8114 8115
imp 10 8116
all 8117
+ 203 0
= 8119 5564
ind 10
+ 6 0
= 8122 1
subst 6611 1 5563 8040 6633
add0 203
law 8125
subst 8123 203 5564 8124 8126
mp 8120 8121 8127
+ 178 6
= 8129 1
s 7
s 6671
= 8132 1
s 9
s 6385
= 8135 203
refl 8134
law 8137
subst 8136 9 6372 6393 8138
= 8132 203
refl 8131
law 8141
subst 8140 7 9 908 8142
subst 8133 8134 8115 8139 8143
addS 6 1
law 8145
subst 8130 8131 8115 8144 8146
intro 8147
gen 8148
mp 8118 8128 8149
gen 8150
mp 12 8113 8151
intro 8152
+ 0 203
= 8154 203
imp 3 8155
all 8156
+ 0 0
= 8158 0
ind 3
add0 0
law 8161
mp 8159 8160 8162
+ 0 6
= 8164 1
s 2
s 5055
= 8167 203
refl 8166
law 8169
subst 8168 2 1 908 8170
addS 0 1
law 8172
subst 8165 8166 203 8171 8173
intro 8174
gen 8175
mp 8157 8163 8176
mp 4 8153 8177"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))))))) :=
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
