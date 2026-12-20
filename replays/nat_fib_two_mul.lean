-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n11
* 22 43
= 42 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n4
* 40 51
s 52
= 50 53
imp 54 8
all 55
imp 56 8
v n5
* 2 53
+ 59 12
= 58 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 57 65
imp 66 8
s 4
+ 68 2
* 41 51
s 70
= 69 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 4
= 58 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
+ 12 4
s 85
+ 86 2
s 41
* 88 51
s 89
= 87 90
imp 91 8
all 92
imp 93 8
* 2 90
+ 95 85
= 58 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 94 101
imp 102 8
imp 84 103
imp 67 104
imp 48 105
all 106
all 107
all 108
v n7
s 110
+ 111 2
v n8
* 22 113
s 114
* 115 4
s 116
= 112 117
imp 118 8
all 119
imp 120 8
* 2 117
+ 122 110
= 12 123
imp 124 8
all 125
imp 126 8
imp 127 8
imp 121 128
imp 129 8
imp 130 8
imp 109 131
imp 132 8
imp 133 8
imp 38 134
imp 135 8
imp 136 8
imp 21 137
imp 138 8
imp 139 8
all 140
imp 141 8
imp 142 8
all 143
imp 144 8
= 42 43
imp 146 8
all 147
imp 148 8
imp 149 105
all 150
all 151
all 152
v n6
s 154
+ 155 2
s 113
* 157 4
s 158
= 156 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 154
= 12 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 172 8
imp 153 173
imp 174 8
imp 175 8
imp 38 176
imp 177 8
imp 178 8
imp 21 179
imp 180 8
imp 181 8
all 182
imp 183 8
imp 184 8
all 185
imp 186 8
+ 43 1
= 42 188
imp 189 8
all 190
imp 191 8
imp 192 105
all 193
all 194
all 195
s 58
+ 197 2
+ 113 1
s 199
* 200 4
s 201
= 198 202
imp 203 8
all 204
imp 205 8
* 2 202
+ 207 58
= 12 208
imp 209 8
all 210
imp 211 8
imp 212 8
imp 206 213
imp 214 8
imp 215 8
imp 196 216
imp 217 8
imp 218 8
imp 38 219
imp 220 8
imp 221 8
imp 21 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
s 51
+ 231 2
= 232 159
imp 233 8
all 234
imp 235 8
+ 164 51
= 12 237
imp 238 8
all 239
imp 240 8
imp 241 8
imp 236 242
imp 243 8
imp 244 8
imp 153 245
imp 246 8
imp 247 8
imp 38 248
imp 249 8
imp 250 8
imp 21 251
imp 252 8
imp 253 8
all 254
imp 255 8
imp 256 8
all 257
imp 258 8
+ 12 2
* 22 39
= 260 261
imp 262 8
all 263
imp 264 8
+ 4 2
* 22 12
= 266 267
imp 265 268
+ 261 2
= 270 12
imp 271 8
all 272
imp 273 8
= 2 0
imp 274 275
imp 276 8
imp 269 277
imp 278 8
* 39 2
= 51 280
imp 279 281
imp 259 282
imp 230 283
imp 187 284
imp 145 285
all 286
all 287
all 288
all 289
all 290
all 291"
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
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
s 51
+ 357 1
* 357 5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 51
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
s 246
+ 374 1
= 375 0
imp 376 89
all 377
imp 378 89
* 374 127
s 380
= 7 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 5
= 225 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
s 18
+ 395 1
s 374
* 397 127
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 18
= 225 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 394 412
imp 321 413
imp 379 414
all 415
all 416
all 417
+ 246 1
= 419 343
imp 420 89
all 421
imp 422 89
+ 348 112
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 373 435
imp 436 89
imp 437 89
imp 356 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 191
all 447
= 375 51
imp 449 89
all 450
imp 451 89
imp 452 414
all 453
all 454
all 455
= 419 360
imp 457 89
all 458
imp 459 89
+ 365 112
= 17 461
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
imp 373 472
imp 473 89
imp 474 89
imp 356 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
= 1 51
imp 483 484
all 485
= 341 6
imp 487 89
all 488
imp 489 89
all 490
= 264 17
imp 492 89
all 493
imp 494 89
imp 495 89
imp 263 496
imp 497 89
imp 498 89
all 499
imp 500 89
all 501
all 502
imp 301 292
all 504
all 505
all 506
all 507
imp 292 89
all 509
imp 510 89
all 511
all 512
all 513
v n7
s 515
s 516
= 375 517
imp 518 89
all 519
imp 520 89
imp 521 414
all 522
all 523
all 524
s 223
s 526
* 527 5
s 528
= 419 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 112
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 525 543
imp 544 89
imp 545 89
imp 373 546
imp 547 89
imp 548 89
imp 356 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
v n9
= 375 558
imp 559 89
all 560
imp 561 89
imp 562 414
all 563
all 564
all 565
v n6
s 567
* 568 5
s 569
= 224 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 127
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
imp 583 89
imp 566 584
imp 585 89
imp 586 89
imp 373 587
imp 588 89
imp 589 89
imp 356 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
s 558
= 375 599
imp 600 89
all 601
imp 602 89
imp 603 414
all 604
all 605
all 606
s 568
* 608 5
s 609
= 419 610
imp 611 89
all 612
imp 613 89
* 1 610
+ 615 112
= 17 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 614 621
imp 622 89
imp 623 89
imp 607 624
imp 625 89
imp 626 89
imp 373 627
imp 628 89
imp 629 89
imp 356 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
= 17 8
imp 639 89
imp 638 640
imp 641 89
imp 642 89
imp 598 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 557 651
all 652
all 653
v n8
= 375 655
imp 656 89
all 657
imp 658 89
imp 659 414
all 660
all 661
all 662
* 226 5
s 664
= 224 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 127
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 663 679
imp 680 89
imp 681 89
imp 373 682
imp 683 89
imp 684 89
imp 356 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 419 665
imp 694 89
all 695
imp 696 89
+ 670 112
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 705 89
imp 663 706
imp 707 89
imp 708 89
imp 373 709
imp 710 89
imp 711 89
imp 356 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 104
imp 693 721
all 722
all 723
s 655
= 375 725
imp 726 89
all 727
imp 728 89
imp 729 414
all 730
all 731
all 732
s 226
* 734 5
s 735
= 224 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 127
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
imp 749 89
imp 733 750
imp 751 89
imp 752 89
imp 373 753
imp 754 89
imp 755 89
imp 356 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
= 419 736
imp 765 89
all 766
imp 767 89
+ 741 112
= 17 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 768 774
imp 775 89
imp 776 89
imp 733 777
imp 778 89
imp 779 89
imp 373 780
imp 781 89
imp 782 89
imp 356 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 104
imp 764 792
all 793
all 794
imp 795 89
imp 724 796
imp 797 89
all 798
all 724
= 341 17
imp 801 89
all 802
imp 803 89
= 341 5
imp 805 89
all 806
imp 807 89
= 341 69
imp 809 89
all 810
imp 811 89
imp 808 812
imp 804 813
all 814
all 815
* 112 1
= 817 17
imp 818 89
all 819
imp 820 89
= 817 69
imp 822 89
all 823
imp 824 89
imp 821 825
all 826
all 827
all 828
imp 173 108
all 830
all 831
= 25 69
imp 833 89
all 834
imp 835 89
imp 808 836
all 837
all 838
= 8 112
imp 840 89
all 841
imp 842 89
= 59 17
imp 844 89
all 845
imp 846 89
imp 843 847
imp 808 848
all 849
imp 121 89
imp 850 851
imp 852 89
imp 853 89
imp 808 854
imp 855 89
imp 856 89
all 857
imp 858 89
all 859
all 860
imp 808 197
all 862
* 5 5
* 5 864
s 865
= 58 866
imp 867 89
all 868
imp 869 89
imp 808 870
all 871
* 112 17
* 873 59
* 148 70
= 874 875
all 876
all 877
all 878
all 879
= 341 127
imp 881 89
all 882
imp 883 89
= 8 127
imp 885 89
all 886
imp 887 89
= 59 225
imp 889 89
all 890
imp 891 89
imp 888 892
imp 808 893
all 894
= 25 112
imp 896 89
all 897
imp 898 89
* 168 225
s 900
* 901 5
* 246 225
s 903
* 904 1
s 905
= 902 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 219 913
imp 899 914
imp 895 915
imp 884 916
all 917
all 918
all 919
all 920
s 70
* 5 922
+ 923 1
* 17 924
s 925
s 69
* 927 922
= 926 928
all 929
all 930
all 931
= 59 112
imp 933 89
all 934
imp 935 89
imp 204 936
imp 808 937
all 938
= 7 112
imp 940 89
all 941
imp 942 89
* 6 127
s 944
* 945 1
* 308 17
s 947
= 946 948
imp 949 89
all 950
imp 951 89
imp 943 952
all 953
imp 954 89
all 955
imp 956 89
imp 939 957
imp 804 958
all 959
all 960
s 251
+ 873 5
* 962 963
+ 17 964
* 1 963
+ 966 17
* 967 246
+ 968 5
= 965 969
all 970
all 971
all 972
all 973
* 308 1
= 975 5
imp 976 89
all 977
imp 978 89
+ 225 5
= 980 314
imp 981 89
all 982
imp 983 89
imp 984 89
imp 312 985
imp 986 89
imp 979 987
imp 321 988
all 989
all 990
all 991
all 992
all 993
= 341 112
imp 995 89
all 996
imp 997 89
= 59 127
imp 999 89
all 1000
imp 1001 89
imp 843 1002
imp 808 1003
all 1004
= 5 314
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 312 1010
imp 1011 89
= 169 225
imp 1013 89
all 1014
imp 1015 89
* 168 567
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 5
= 515 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
= 112 1024
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1022 1036
imp 1037 89
imp 1031 1038
imp 1016 1039
all 1040
all 1041
imp 1042 89
imp 1012 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 843 1048
imp 1005 1049
imp 998 1050
all 1051
all 1052
all 1053
all 1054
imp 292 888
all 1056
all 1057
all 1058
all 1059
= 128 5
imp 1061 89
all 1062
imp 1063 89
* 168 127
s 1065
= 7 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 5
= 112 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1031 1079
imp 1016 1080
all 1081
all 1082
imp 1083 89
all 1084
imp 1085 89
imp 1064 1086
imp 850 1087
imp 808 1088
all 1089
all 1090
all 1091
all 1092
s 231
= 419 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 112
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
= 169 567
imp 1108 89
all 1109
imp 1110 89
* 168 515
s 1112
= 7 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 5
= 655 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 292
imp 1111 1127
all 1128
all 1129
imp 1130 89
imp 1107 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
all 1140
all 1141
all 1142
* 168 655
s 1144
= 7 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 5
= 558 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 1031
imp 1016 1159
all 1160
all 1161
= 169 112
imp 1163 89
all 1164
imp 1165 89
= 225 1072
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1070 1171
imp 1172 89
imp 1173 1031
imp 1166 1174
imp 1162 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
= 375 516
imp 1184 89
all 1185
imp 1186 89
imp 1187 414
all 1188
all 1189
all 1190
* 526 5
s 1192
= 419 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1191 1207
imp 1208 89
imp 1209 89
imp 373 1210
imp 1211 89
imp 1212 89
imp 356 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
s 725
= 375 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 414
all 1227
all 1228
all 1229
+ 112 127
s 1231
+ 1232 1
s 734
* 1234 5
s 1235
= 1233 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 1231
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1230 1250
imp 1251 89
imp 1252 89
imp 373 1253
imp 1254 89
imp 1255 89
imp 356 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 720 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1221 1270
all 1271
all 1272
+ 127 112
s 1274
+ 1275 1
= 1276 1236
imp 1277 89
all 1278
imp 1279 89
+ 1241 1274
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1230 1289
imp 1290 89
imp 1291 89
imp 373 1292
imp 1293 89
imp 1294 89
imp 356 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 791 1303
imp 693 1304
all 1305
all 1306
all 1307
+ 226 1
= 1309 570
imp 1310 89
all 1311
imp 1312 89
+ 575 225
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 1321 89
imp 566 1322
imp 1323 89
imp 1324 89
imp 373 1325
imp 1326 89
imp 1327 89
imp 356 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 224 610
imp 1337 89
all 1338
imp 1339 89
+ 615 127
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 607 1349
imp 1350 89
imp 1351 89
imp 373 1352
imp 1353 89
imp 1354 89
imp 356 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
s 599
= 375 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 414
all 1369
all 1370
all 1371
s 608
* 1373 5
s 1374
= 419 1375
imp 1376 89
all 1377
imp 1378 89
* 1 1375
+ 1380 112
= 17 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1379 1386
imp 1387 89
imp 1388 89
imp 1372 1389
imp 1390 89
imp 1391 89
imp 373 1392
imp 1393 89
imp 1394 89
imp 356 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 1 18
imp 1403 1404
imp 1363 1405
imp 1336 1406
all 1407
all 1408
all 1409
all 1410
imp 356 89
imp 418 1412
imp 1413 89
imp 1414 89
imp 373 1415
imp 1416 89
imp 1417 89
imp 356 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 373 89
imp 456 1427
imp 1428 89
imp 1429 89
imp 373 1430
imp 1431 89
imp 1432 89
imp 356 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1221 89
all 1442
imp 1443 89
all 1444
= 375 515
imp 1446 89
all 1447
imp 1448 89
imp 1449 414
all 1450
all 1451
all 1452
imp 1107 89
imp 1453 1454
imp 1455 89
imp 1456 89
imp 373 1457
imp 1458 89
imp 1459 89
imp 356 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
all 1471
v n11
+ 1473 655
s 1474
= 375 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 414
all 1480
all 1481
all 1482
* 515 127
* 567 112
+ 1484 1485
s 1486
+ 1487 1
+ 655 225
s 1489
s 1490
* 1491 5
s 1492
= 1488 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 1486
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1483 1507
imp 1508 89
imp 1509 89
imp 373 1510
imp 1511 89
imp 1512 89
imp 356 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
s 1475
= 375 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 414
all 1527
all 1528
all 1529
* 515 112
* 567 1274
+ 1531 1532
s 1533
+ 1534 1
s 1491
* 1536 5
s 1537
= 1535 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 1533
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1530 1552
imp 1553 89
imp 1554 89
imp 373 1555
imp 1556 89
imp 1557 89
imp 356 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1521 1567
imp 1568 89
imp 791 1569
imp 693 1570
all 1571
all 1572
all 1573
imp 791 1574
imp 693 1575
all 1576
all 1577
all 1578
* 357 655
s 1580
= 375 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 414
all 1586
all 1587
all 1588
* 127 127
* 112 112
+ 1590 1591
s 1592
+ 1593 1
* 357 225
s 1595
s 1596
* 1597 5
s 1598
= 1594 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 1592
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1589 1613
imp 1614 89
imp 1615 89
imp 373 1616
imp 1617 89
imp 1618 89
imp 356 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
s 1581
= 375 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 414
all 1633
all 1634
all 1635
* 127 112
* 112 1274
+ 1637 1638
s 1639
+ 1640 1
s 1597
* 1642 5
s 1643
= 1641 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 1639
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
imp 1636 1658
imp 1659 89
imp 1660 89
imp 373 1661
imp 1662 89
imp 1663 89
imp 356 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1627 1673
imp 1674 89
imp 791 1675
imp 693 1676
all 1677
all 1678
all 1679
imp 791 108
imp 693 1681
all 1682
all 1683
all 1684
* 17 17
+ 1591 1686
+ 127 1687
+ 817 1687
= 1688 1689
+ 225 1
* 127 5
+ 1692 1
= 1691 1693
= 225 1692
imp 1694 1695
+ 567 1
= 1697 8
= 567 5
imp 1698 1699
all 1700
hyp
spec 40 127 1702
spec 1701 817 1703
spec 1696 1687 1704
+ 225 1592
= 1706 1
+ 112 17
* 17 1708
+ 873 1709
= 1639 1
* 357 17
* 112 1712
+ 1713 1686
* 357 112
* 127 1715
+ 1716 1591
= 1717 1
* 112 113
+ 1719 1686
+ 127 5
* 127 1721
+ 1722 1591
= 1723 1
* 1 112
+ 1686 1591
+ 1725 1726
+ 1692 1592
= 1 1728
= 1728 1
+ 1725 1687
* 5 127
+ 1732 1592
+ 1732 1
= 1733 1734
+ 1590 1
+ 1 1590
= 1736 1737
spec 15 1591 1702
spec 1738 1686 1739
refl 1731
law 1741
subst 1735 1687 1726 1740 1742
+ 1 1592
= 1728 1744
* 127 1
* 1 127
= 1746 1747
spec 66 112 1702
spec 1748 1 1749
refl 1689
law 1751
subst 1745 817 1725 1750 1752
subst 1730 1731 1727 1743 1753
subst 1729 1689 1727 1754 1752
+ 1725 1591
+ 1756 1686
+ 1732 1590
+ 1758 1591
= 1759 1
+ 1758 1
+ 1732 1736
= 1761 1762
* 17 225
+ 1764 5
+ 1765 1
+ 1764 8
= 1766 1767
all 1768
spec 23 1725 1702
spec 1769 1591 1770
spec 1763 1686 1771
subst 1760 1731 1727 1743 1772
+ 1 1591
= 1723 1774
= 1722 1
+ 1 112
* 112 1777
+ 5 127
* 127 1779
= 1780 1
+ 817 1591
+ 1692 1590
= 1783 1737
refl 1782
law 1785
subst 1784 817 1725 1750 1786
* 127 8
+ 1692 1746
= 1788 1789
* 225 8
* 225 5
* 225 1
+ 1792 1793
= 1791 1794
all 1795
spec 74 112 1702
spec 1796 1 1797
spec 1790 112 1798
subst 1781 1782 1756 1787 1799
= 1722 1746
+ 1 127
= 128 1802
spec 15 112 1702
spec 1803 1 1804
refl 1719
law 1806
subst 1801 113 1777 1805 1807
subst 1776 1778 1756 1800 1808
refl 1720
law 1810
subst 1775 1719 1756 1809 1811
subst 1724 1757 1727 1773 1812
subst 1724 1727 1689 1755 1813
+ 1746 1591
= 1717 1815
= 1 1721
= 1721 1
= 25 1715
imp 1819 89
all 1820
imp 1821 89
= 8 1712
imp 1822 1823
+ 1715 1
= 1825 17
imp 1826 89
all 1827
imp 1828 89
imp 1829 191
imp 1830 89
imp 1824 1831
mp 1824 1702 1702
intro 1833
intro 1834
mp 1832 1702 1835
intro 1836
dne 1837
= 113 1715
imp 1839 89
all 1840
imp 1841 89
= 113 127
imp 1843 89
all 1844
imp 1845 89
imp 1064 121
imp 1846 1847
= 128 17
imp 1849 89
all 1850
imp 1851 89
imp 108 1064
imp 1852 1853
all 1854
spec 125 5 1702
spec 1855 17 1856
spec 1848 1712 1857
s 1473
= 375 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 414
all 1864
all 1865
all 1866
* 1222 5
s 1868
= 1309 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 225
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
imp 1882 89
imp 1867 1883
imp 1884 89
imp 1885 89
imp 373 1886
imp 1887 89
imp 1888 89
imp 356 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
= 375 1473
imp 1898 89
all 1899
imp 1900 89
imp 1901 414
all 1902
all 1903
all 1904
* 725 5
s 1906
= 224 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 127
= 17 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
imp 1920 89
imp 1905 1921
imp 1922 89
imp 1923 89
imp 373 1924
imp 1925 89
imp 1926 89
imp 356 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
v n12
= 375 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 414
all 1941
all 1942
all 1943
* 599 5
s 1945
= 1309 1946
imp 1947 89
all 1948
imp 1949 89
* 1 1946
+ 1951 225
= 17 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1950 1957
imp 1958 89
imp 1959 89
imp 1944 1960
imp 1961 89
imp 1962 89
imp 373 1963
imp 1964 89
imp 1965 89
imp 356 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
s 1936
= 375 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 414
all 1980
all 1981
all 1982
* 1364 5
s 1984
= 419 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 112
= 17 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
imp 1998 89
imp 1983 1999
imp 2000 89
imp 2001 89
imp 373 2002
imp 2003 89
imp 2004 89
imp 356 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 121
imp 1974 2014
v n13
= 375 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 414
all 2021
all 2022
all 2023
v n10
s 2025
* 2026 5
s 2027
= 224 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 127
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
imp 2041 89
imp 2024 2042
imp 2043 89
imp 2044 89
imp 373 2045
imp 2046 89
imp 2047 89
imp 356 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
s 2016
= 375 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 414
all 2062
all 2063
all 2064
s 2026
* 2066 5
s 2067
= 419 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 112
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2065 2082
imp 2083 89
imp 2084 89
imp 373 2085
imp 2086 89
imp 2087 89
imp 356 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 108
imp 2056 2097
all 2098
spec 1684 225 1702
spec 2099 5 2100
spec 2015 17 2101
mp 1935 2102 1702
= 375 567
imp 2104 89
all 2105
imp 2106 89
imp 2107 414
all 2108
all 2109
all 2110
+ 568 1
* 246 5
s 2113
= 2112 2114
imp 2115 89
all 2116
imp 2117 89
* 1 2114
+ 2119 567
= 17 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2118 2125
imp 2126 89
imp 2127 89
imp 2111 2128
imp 2129 89
imp 2130 89
imp 373 2131
imp 2132 89
imp 2133 89
imp 356 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
+ 225 51
+ 567 51
= 2144 1
+ 51 225
= 1 568
= 568 1
+ 1 567
= 1697 2149
spec 15 225 1702
spec 2150 51 2151
= 1 2144
+ 225 0
s 2154
+ 567 0
s 2156
= 2157 193
add0 225
law 2159
refl 2155
law 2161
subst 2158 2154 225 2160 2162
addS 225 0
law 2164
subst 2145 2155 226 2163 2165
refl 2143
law 2167
subst 2153 2143 226 2166 2168
subst 2148 2143 2146 2152 2169
refl 226
law 2171
subst 2147 226 2146 2170 2172
subst 2145 2146 226 2173 2152
subst 2142 2143 226 2174 1702
mp 1897 2103 2175
mp 899 1858 2176
+ 17 17
= 2178 1712
spec 1840 17 1702
= 1 1715
= 1715 1
+ 51 51
* 2183 17
* 2183 112
= 2185 1
* 51 17
+ 2187 2187
* 51 112
+ 2189 2189
= 2190 1
+ 17 2187
+ 112 2189
= 2193 113
spec 56 17 1702
refl 2192
law 2196
subst 2194 2187 17 2195 2197
+ 1 2189
= 2190 2199
refl 2188
law 2201
subst 2200 2187 17 2195 2202
subst 2191 2192 2178 2198 2203
* 2183 1
+ 55 55
= 2205 2206
+ 51 5
* 2208 1
+ 55 59
= 2209 2210
all 2211
spec 80 51 1702
spec 2212 51 2213
spec 2207 17 2214
subst 2186 2188 2178 2204 2215
= 1715 1725
= 1 2183
= 2183 1
+ 51 0
s 2220
= 2221 193
add0 51
law 2223
refl 2221
law 2225
subst 2222 2220 51 2224 2226
addS 51 0
law 2228
subst 2219 2221 357 2227 2229
refl 2183
law 2231
subst 2218 2183 357 2230 2232
refl 1712
law 2234
subst 2217 357 2183 2233 2235
subst 2182 2184 2178 2216 2236
subst 2181 1712 2178 2237 2235
mp 2179 2180 2238
intro 2239
mp 1842 2177 2240
mp 1822 1838 2241
= 13 1721
= 1 17
= 2112 1907
imp 2245 89
all 2246
imp 2247 89
+ 1912 567
= 17 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2248 2254
imp 2255 89
imp 2256 89
imp 1905 2257
imp 2258 89
imp 2259 89
imp 373 2260
imp 2261 89
imp 2262 89
imp 356 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
= 419 1946
imp 2272 89
all 2273
imp 2274 89
+ 1951 112
= 17 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
imp 2283 89
imp 1944 2284
imp 2285 89
imp 2286 89
imp 373 2287
imp 2288 89
imp 2289 89
imp 356 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
= 17 1
imp 2298 2299
imp 1974 2300
= 419 2028
imp 2302 89
all 2303
imp 2304 89
+ 2033 112
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2312 89
imp 2313 89
imp 2024 2314
imp 2315 89
imp 2316 89
imp 373 2317
imp 2318 89
imp 2319 89
imp 356 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 104
imp 2056 2329
all 2330
spec 724 225 1702
spec 2331 5 2332
spec 2301 112 2333
mp 1935 2334 1702
mp 2271 2335 1702
refl 5
law 2337
subst 2244 5 112 2336 2338
refl 113
law 2340
subst 2243 112 5 2339 2341
refl 8
law 2343
subst 1404 8 113 2342 2344
subst 1818 8 1712 2242 2345
subst 1817 113 1712 2346 2341
refl 1714
law 2348
subst 1816 1712 113 2347 2349
subst 1718 1720 1689 1814 2350
* 17 112
+ 2352 2352
+ 1686 2353
= 1 1717
+ 2353 1686
* 112 127
+ 2357 2357
+ 2358 1591
= 2359 1
+ 1686 2352
+ 2352 2361
+ 1591 1
+ 2357 2363
+ 2357 1
+ 1591 2365
= 2364 2366
* 127 225
+ 2368 8
+ 2368 1
+ 5 2370
= 2369 2371
all 2372
spec 34 2352 1702
spec 2373 1686 2374
spec 2367 2352 2375
+ 2352 1686
+ 2352 2377
+ 2357 1591
+ 2357 2379
= 2380 2365
+ 1 2357
= 2365 2382
spec 15 2352 1702
spec 2383 1686 2384
refl 2378
law 2386
subst 2381 2377 2361 2385 2387
+ 2358 1
+ 2357 2365
= 2389 2390
+ 2368 5
+ 2392 1
= 2393 2369
all 2394
spec 23 2352 1702
spec 2395 2352 2396
spec 2391 1686 2397
subst 2360 2378 2362 2388 2398
subst 2360 2362 2354 2376 2399
= 1717 1774
= 1716 1
* 112 2178
+ 112 112
* 127 2404
= 2405 1
+ 873 873
+ 1637 1637
= 2408 1
+ 2352 873
+ 2357 1637
= 2411 2365
spec 1748 17 1749
refl 2410
law 2414
subst 2412 873 2352 2413 2415
+ 1 1637
= 2408 2417
refl 2407
law 2419
subst 2418 873 2352 2413 2420
subst 2409 2410 2353 2416 2421
* 127 113
+ 1637 1746
= 2423 2424
spec 1796 17 1797
spec 2425 17 2426
subst 2406 2407 2353 2422 2427
= 1716 1746
refl 1713
law 2430
subst 2429 1712 2178 2237 2431
subst 2402 2403 2353 2428 2432
subst 2401 1713 2353 2433 2349
subst 1718 2356 2354 2400 2434
subst 2355 1714 2354 2435 2349
+ 2352 1709
+ 2357 1638
= 2438 2365
= 1638 1
+ 17 112
* 17 2441
+ 1591 817
= 1719 2443
all 1790
spec 74 17 1702
spec 2445 17 2446
spec 2444 112 2447
= 1638 817
spec 1803 17 1804
refl 1709
law 2451
subst 2449 1708 2441 2450 2452
subst 2440 2442 2361 2448 2453
refl 2437
law 2455
subst 2439 1709 2361 2454 2456
+ 1 1638
= 1639 2458
refl 1710
law 2460
subst 2459 873 2352 2413 2461
subst 1711 2437 2362 2457 2462
subst 1711 2362 2354 2376 2463
subst 1711 2354 1714 2436 2464
subst 1711 1714 1689 2351 2465
= 1 1639
* 357 1473
s 2468
s 2469
= 375 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 414
all 2475
all 2476
all 2477
* 567 225
+ 567 225
* 225 2480
+ 2479 2481
s 2482
+ 2483 1
s 1628
* 2485 5
s 2486
= 2484 2487
imp 2488 89
all 2489
imp 2490 89
* 1 2487
+ 2492 2482
= 17 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2491 2498
imp 2499 89
imp 2500 89
imp 2478 2501
imp 2502 89
imp 2503 89
imp 373 2504
imp 2505 89
imp 2506 89
imp 356 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
= 375 2469
imp 2516 89
all 2517
imp 2518 89
imp 2519 414
all 2520
all 2521
all 2522
* 567 567
* 225 225
+ 2524 2525
s 2526
+ 2527 1
* 1628 5
s 2529
= 2528 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 2526
= 17 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 89
imp 2523 2544
imp 2545 89
imp 2546 89
imp 373 2547
imp 2548 89
imp 2549 89
imp 356 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
= 375 2468
imp 2559 89
all 2560
imp 2561 89
imp 2562 414
all 2563
all 2564
all 2565
+ 516 1
* 1581 5
s 2568
= 2567 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 515
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 89
imp 2566 2583
imp 2584 89
imp 2585 89
imp 373 2586
imp 2587 89
imp 2588 89
imp 356 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
* 357 1936
= 375 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 414
all 2603
all 2604
all 2605
+ 725 1
* 357 558
s 2608
* 2609 5
s 2610
= 2607 2611
imp 2612 89
all 2613
imp 2614 89
* 1 2611
+ 2616 655
= 17 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2615 2622
imp 2623 89
imp 2624 89
imp 2606 2625
imp 2626 89
imp 2627 89
imp 373 2628
imp 2629 89
imp 2630 89
imp 356 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
s 2598
= 375 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 414
all 2645
all 2646
all 2647
* 515 515
+ 2649 2524
s 2650
+ 2651 1
s 2609
* 2653 5
s 2654
= 2652 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 2650
= 17 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
imp 2668 89
imp 2648 2669
imp 2670 89
imp 2671 89
imp 373 2672
imp 2673 89
imp 2674 89
imp 356 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
s 2640
= 375 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 414
all 2689
all 2690
all 2691
s 2653
* 2693 5
s 2694
= 419 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 112
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2708 89
imp 2692 2709
imp 2710 89
imp 2711 89
imp 373 2712
imp 2713 89
imp 2714 89
imp 356 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
= 1 1706
imp 2723 2724
imp 2683 2725
imp 2639 2726
* 357 2016
= 375 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 414
all 2733
all 2734
all 2735
+ 599 1
* 357 2025
s 2738
* 2739 5
s 2740
= 2737 2741
imp 2742 89
all 2743
imp 2744 89
* 1 2741
+ 2746 558
= 17 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2745 2752
imp 2753 89
imp 2754 89
imp 2736 2755
imp 2756 89
imp 2757 89
imp 373 2758
imp 2759 89
imp 2760 89
imp 356 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
s 2728
= 375 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 414
all 2775
all 2776
all 2777
s 2739
* 2779 5
s 2780
= 224 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 127
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 89
imp 2778 2795
imp 2796 89
imp 2797 89
imp 373 2798
imp 2799 89
imp 2800 89
imp 356 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
s 2770
= 375 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 414
all 2815
all 2816
all 2817
s 2779
* 2819 5
s 2820
= 419 2821
imp 2822 89
all 2823
imp 2824 89
* 1 2821
+ 2826 112
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2825 2832
imp 2833 89
imp 2834 89
imp 2818 2835
imp 2836 89
imp 2837 89
imp 373 2838
imp 2839 89
imp 2840 89
imp 356 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
+ 567 5
= 1 2850
imp 2849 2851
imp 2809 2852
imp 2769 2853
all 2854
v n14
* 357 2856
= 375 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 414
all 2862
all 2863
all 2864
* 2469 5
s 2866
= 1309 2867
imp 2868 89
all 2869
imp 2870 89
* 1 2867
+ 2872 225
= 17 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2871 2878
imp 2879 89
imp 2880 89
imp 2865 2881
imp 2882 89
imp 2883 89
imp 373 2884
imp 2885 89
imp 2886 89
imp 356 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
s 2857
= 375 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 414
all 2901
all 2902
all 2903
* 2470 5
s 2905
= 224 2906
imp 2907 89
all 2908
imp 2909 89
* 1 2906
+ 2911 127
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
imp 2919 89
imp 2904 2920
imp 2921 89
imp 2922 89
imp 373 2923
imp 2924 89
imp 2925 89
imp 356 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
s 2896
= 375 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 414
all 2940
all 2941
all 2942
s 2470
* 2944 5
s 2945
= 419 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 112
= 17 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
imp 2959 89
imp 2943 2960
imp 2961 89
imp 2962 89
imp 373 2963
imp 2964 89
imp 2965 89
imp 356 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 1404
imp 2934 2975
imp 2895 2976
all 2977
all 2978
spec 1410 1595 1702
spec 2979 127 2980
spec 2855 1687 2981
spec 2727 1710 2982
mp 2597 2983 1702
imp 2515 89
imp 2558 2985
= 2567 1946
imp 2987 89
all 2988
imp 2989 89
+ 1951 515
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 2998 89
imp 1944 2999
imp 3000 89
imp 3001 89
imp 373 3002
imp 3003 89
imp 3004 89
imp 356 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
+ 2649 1591
s 3014
+ 3015 1
= 3016 2655
imp 3017 89
all 3018
imp 3019 89
+ 2660 3014
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 89
imp 2648 3029
imp 3030 89
imp 3031 89
imp 373 3032
imp 3033 89
imp 3034 89
imp 356 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
+ 515 112
* 112 3044
+ 1531 3045
s 3046
+ 3047 1
= 3048 2695
imp 3049 89
all 3050
imp 3051 89
+ 2700 3046
= 17 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
imp 3060 89
imp 2692 3061
imp 3062 89
imp 3063 89
imp 373 3064
imp 3065 89
imp 3066 89
imp 356 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3043 3076
imp 3077 89
imp 2013 3078
imp 3013 3079
= 1594 2781
imp 3081 89
all 3082
imp 3083 89
+ 2786 1592
= 17 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
imp 3092 89
imp 2778 3093
imp 3094 89
imp 3095 89
imp 373 3096
imp 3097 89
imp 3098 89
imp 356 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
= 1641 2821
imp 3108 89
all 3109
imp 3110 89
+ 2826 1639
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 3119 89
imp 2818 3120
imp 3121 89
imp 3122 89
imp 373 3123
imp 3124 89
imp 3125 89
imp 356 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3107 3135
imp 3136 89
imp 2096 3137
imp 2056 3138
all 3139
spec 1679 225 1702
spec 3140 112 3141
spec 3080 17 3142
mp 2271 3143 1702
mp 1897 3144 2175
mp 2558 1702 1702
intro 3146
intro 3147
mp 2986 3145 3148
intro 3149
dne 3150
mp 2558 2984 3151
mp 2515 1702 1702
intro 3153
intro 3154
mp 2986 3145 3155
intro 3156
dne 3157
mp 2515 3152 3158
subst 2467 1710 1688 3159 2461
subst 1707 1710 1689 2466 3160
mp 1690 1705 3161
intro 3162
intro 3163
intro 3164
intro 3165
intro 3166
gen 3167
gen 3168
gen 3169
gen 3170
gen 3171
gen 3172
intro 3173
= 17 0
imp 3175 89
= 112 193
imp 3177 89
all 3178
spec 198 17 1702
mp 3176 3180 1702
spec 1471 1 1702
spec 130 1 1702
= 1 112
= 1309 529
imp 3185 89
all 3186
imp 3187 89
+ 534 225
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 89
imp 525 3197
imp 3198 89
imp 3199 89
imp 373 3200
imp 3201 89
imp 3202 89
imp 356 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
= 2112 1193
imp 3212 89
all 3213
imp 3214 89
+ 1198 567
= 17 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3215 3221
imp 3222 89
imp 3223 89
imp 1191 3224
imp 3225 89
imp 3226 89
imp 373 3227
imp 3228 89
imp 3229 89
imp 356 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
= 2567 736
imp 3239 89
all 3240
imp 3241 89
+ 741 515
= 17 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
imp 3250 89
imp 733 3251
imp 3252 89
imp 3253 89
imp 373 3254
imp 3255 89
imp 3256 89
imp 356 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 419 1236
imp 3266 89
all 3267
imp 3268 89
+ 1241 112
= 17 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3276 89
imp 3277 89
imp 1230 3278
imp 3279 89
imp 3280 89
imp 373 3281
imp 3282 89
imp 3283 89
imp 356 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
= 1 1779
imp 3292 3293
imp 3265 3294
imp 693 3295
= 375 2025
imp 3297 89
all 3298
imp 3299 89
imp 3300 414
all 3301
all 3302
all 3303
* 516 5
s 3305
= 1309 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 225
= 17 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
imp 3319 89
imp 3304 3320
imp 3321 89
imp 3322 89
imp 373 3323
imp 3324 89
imp 3325 89
imp 356 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
= 375 2026
imp 3335 89
all 3336
imp 3337 89
imp 3338 414
all 3339
all 3340
all 3341
* 517 5
s 3343
= 224 3344
imp 3345 89
all 3346
imp 3347 89
* 1 3344
+ 3349 127
= 17 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3348 3355
imp 3356 89
imp 3357 89
imp 3342 3358
imp 3359 89
imp 3360 89
imp 373 3361
imp 3362 89
imp 3363 89
imp 356 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
= 375 2066
imp 3373 89
all 3374
imp 3375 89
imp 3376 414
all 3377
all 3378
all 3379
s 517
* 3381 5
s 3382
= 419 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 112
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
imp 3396 89
imp 3380 3397
imp 3398 89
imp 3399 89
imp 373 3400
imp 3401 89
imp 3402 89
imp 356 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 1404
imp 3372 3412
imp 3334 3413
all 3414
all 3415
spec 1410 5 1702
spec 3416 1 3417
spec 1408 112 3418
spec 3296 17 3419
mp 1468 3420 1702
= 2567 2114
imp 3422 89
all 3423
imp 3424 89
+ 2119 515
= 17 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3425 3431
imp 3432 89
imp 3433 89
imp 2111 3434
imp 3435 89
imp 3436 89
imp 373 3437
imp 3438 89
imp 3439 89
imp 356 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
subst 3448 127 6 1702 1702
mp 3238 3421 3449
s 6
= 226 193
refl 223
law 3453
subst 3452 127 6 1702 3454
subst 2142 223 3451 3455 1702
mp 3211 3450 3456
refl 17
law 3458
subst 3184 17 1777 3457 3459
subst 1818 1777 17 3460 1805
mp 114 3183 3461
intro 3462
mp 132 1702 3463
intro 3464
gen 3465
mp 1470 3182 3466
intro 3467
dne 3468
mp 117 1702 3469
intro 3470
gen 3471
mp 3179 3181 3472
intro 3473
dne 3474
mp 108 1702 3475
intro 3476
= 224 343
imp 3478 89
all 3479
imp 3480 89
+ 348 127
= 17 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3481 3487
imp 3488 89
imp 3489 89
imp 418 3490
imp 3491 89
imp 3492 89
imp 373 3493
imp 3494 89
imp 3495 89
imp 356 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
spec 447 5 1702
= 1309 2114
imp 3506 89
all 3507
imp 3508 89
+ 2119 225
= 17 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3509 3515
imp 3516 89
imp 3517 89
imp 2111 3518
imp 3519 89
imp 3520 89
imp 373 3521
imp 3522 89
imp 3523 89
imp 356 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
subst 3532 17 0 1702 1702
mp 3504 3505 3533
subst 2244 5 0 3534 2338
spec 97 1 1702
subst 204 0 5 3535 3536
mp 108 1702 3537
intro 3538
mp 3176 3477 3539
intro 3540
dne 3541
intro 3542
intro 3543
gen 3544
gen 3545
gen 3546
mp 1685 3174 3547
intro 3548
+ 2525 1590
s 3550
+ 3551 1
= 3552 2114
imp 3553 89
all 3554
imp 3555 89
+ 2119 3550
= 17 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3556 3562
imp 3563 89
imp 3564 89
imp 2111 3565
imp 3566 89
imp 3567 89
imp 373 3568
imp 3569 89
imp 3570 89
imp 356 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
s 2178
s 1712
s 2404
= 3582 1
+ 51 2178
s 1715
= 1 3585
= 3585 1
+ 2178 51
+ 2404 51
= 3589 1
+ 51 17
+ 17 3591
+ 112 341
+ 51 113
= 3593 3594
+ 127 8
+ 5 128
= 3596 3597
all 3598
spec 34 17 1702
spec 3599 51 3600
spec 3595 17 3601
+ 17 51
+ 17 3603
+ 112 51
+ 112 3605
= 3606 113
= 113 1777
spec 15 17 1702
spec 3608 51 3609
refl 3604
law 3611
subst 3607 3603 3591 3610 3612
+ 2404 1
+ 112 113
= 3614 3615
+ 1721 1
= 3617 3596
all 3618
spec 23 17 1702
spec 3619 17 3620
spec 3616 51 3621
subst 3590 3604 3592 3613 3622
subst 3590 3592 3584 3602 3623
= 1 3589
+ 2178 0
s 3626
+ 2404 0
s 3628
= 3629 193
add0 2178
law 3631
refl 3627
law 3633
subst 3630 3626 2178 3632 3634
addS 2178 0
law 3636
subst 3590 3627 3580 3635 3637
refl 3588
law 3639
subst 3625 3588 3580 3638 3640
= 3585 193
refl 3581
law 3643
subst 3642 1712 2178 2237 3644
subst 3587 3580 3588 3641 3645
subst 3587 3588 3584 3624 3646
subst 3586 3581 3584 3647 3644
subst 3583 3588 3584 3624 3641
subst 3583 3584 3581 3648 3649
+ 655 655
s 3651
= 375 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 414
all 3657
all 3658
all 3659
+ 225 225
s 3661
s 3662
* 3663 5
s 3664
= 1594 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 1592
= 17 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 89
imp 3660 3679
imp 3680 89
imp 3681 89
imp 373 3682
imp 3683 89
imp 3684 89
imp 356 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
s 3652
= 375 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 414
all 3699
all 3700
all 3701
s 3663
* 3703 5
s 3704
= 1641 3705
imp 3706 89
all 3707
imp 3708 89
* 1 3705
+ 3710 1639
= 17 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
imp 3718 89
imp 3702 3719
imp 3720 89
imp 3721 89
imp 373 3722
imp 3723 89
imp 3724 89
imp 356 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3693 3734
+ 558 558
s 3736
= 375 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 414
all 3742
all 3743
all 3744
+ 2525 1637
s 3746
+ 3747 1
+ 567 567
s 3749
s 3750
* 3751 5
s 3752
= 3748 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 3746
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
imp 3766 89
imp 3745 3767
imp 3768 89
imp 3769 89
imp 373 3770
imp 3771 89
imp 3772 89
imp 356 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
s 3737
= 375 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 414
all 3787
all 3788
all 3789
* 225 112
+ 225 112
* 127 3792
+ 3791 3793
s 3794
+ 3795 1
s 3751
* 3797 5
s 3798
= 3796 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 3794
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
imp 3812 89
imp 3790 3813
imp 3814 89
imp 3815 89
imp 373 3816
imp 3817 89
imp 3818 89
imp 356 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3781 3828
imp 3829 89
imp 638 3830
imp 1336 3831
= 224 3306
imp 3833 89
all 3834
imp 3835 89
+ 3311 127
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 3844 89
imp 3304 3845
imp 3846 89
imp 3847 89
imp 373 3848
imp 3849 89
imp 3850 89
imp 356 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
= 419 3344
imp 3860 89
all 3861
imp 3862 89
+ 3349 112
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
imp 3871 89
imp 3342 3872
imp 3873 89
imp 3874 89
imp 373 3875
imp 3876 89
imp 3877 89
imp 356 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
+ 2025 2025
s 3887
= 375 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 414
all 3893
all 3894
all 3895
* 567 127
+ 3897 3791
s 3898
+ 3899 1
+ 515 515
s 3901
s 3902
* 3903 5
s 3904
= 3900 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 3898
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
imp 3918 89
imp 3896 3919
imp 3920 89
imp 3921 89
imp 373 3922
imp 3923 89
imp 3924 89
imp 356 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
s 3888
= 375 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 414
all 3939
all 3940
all 3941
* 225 1274
+ 1485 3943
s 3944
+ 3945 1
s 3903
* 3947 5
s 3948
= 3946 3949
imp 3950 89
all 3951
imp 3952 89
* 1 3949
+ 3954 3944
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
imp 3962 89
imp 3942 3963
imp 3964 89
imp 3965 89
imp 373 3966
imp 3967 89
imp 3968 89
imp 356 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3933 3978
imp 3979 89
imp 3886 3980
imp 3859 3981
all 3982
+ 1936 655
s 3984
= 375 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 414
all 3990
all 3991
all 3992
* 655 127
+ 3994 1485
s 3995
+ 3996 1
+ 558 225
s 3998
s 3999
* 4000 5
s 4001
= 3997 4002
imp 4003 89
all 4004
imp 4005 89
* 1 4002
+ 4007 3995
= 17 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4006 4013
imp 4014 89
imp 4015 89
imp 3993 4016
imp 4017 89
imp 4018 89
imp 373 4019
imp 4020 89
imp 4021 89
imp 356 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
s 3985
= 375 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 414
all 4036
all 4037
all 4038
* 655 112
+ 4040 1532
s 4041
+ 4042 1
s 4000
* 4044 5
s 4045
= 4043 4046
imp 4047 89
all 4048
imp 4049 89
* 1 4046
+ 4051 4041
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4050 4057
imp 4058 89
imp 4059 89
imp 4039 4060
imp 4061 89
imp 4062 89
imp 373 4063
imp 4064 89
imp 4065 89
imp 356 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4030 4075
imp 4076 89
imp 791 4077
imp 693 4078
all 4079
all 4080
all 4081
imp 638 4082
imp 1336 4083
+ 2016 655
s 4085
= 375 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 414
all 4091
all 4092
all 4093
+ 2025 225
s 4095
s 4096
* 4097 5
s 4098
= 1488 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 1486
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
imp 4112 89
imp 4094 4113
imp 4114 89
imp 4115 89
imp 373 4116
imp 4117 89
imp 4118 89
imp 356 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
s 4086
= 375 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 414
all 4133
all 4134
all 4135
s 4097
* 4137 5
s 4138
= 1535 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 1533
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
imp 4152 89
imp 4136 4153
imp 4154 89
imp 4155 89
imp 373 4156
imp 4157 89
imp 4158 89
imp 356 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4127 4168
imp 4169 89
imp 791 4170
imp 693 4171
all 4172
all 4173
all 4174
imp 3886 4175
imp 3859 4176
all 4177
spec 1578 17 1702
spec 4178 5 4179
spec 4084 1 4180
mp 693 4181 1702
mp 791 4182 1702
spec 1573 17 4183
spec 3983 5 4184
spec 3832 1 4185
mp 693 4186 1702
mp 791 4187 1702
mp 3693 1702 1702
intro 4189
intro 4190
mp 3735 4188 4191
intro 4192
dne 4193
subst 3579 3580 3581 3650 4194
mp 1627 1702 4195
* 225 127
+ 225 127
* 127 4198
+ 4197 4199
s 4200
+ 4201 1
= 4202 2114
imp 4203 89
all 4204
imp 4205 89
+ 2119 4200
= 17 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4206 4212
imp 4213 89
imp 4214 89
imp 2111 4215
imp 4216 89
imp 4217 89
imp 373 4218
imp 4219 89
imp 4220 89
imp 356 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
s 3580
s 3581
s 3582
= 4232 1
+ 51 3584
s 3585
= 1 4235
= 4235 1
+ 3584 51
+ 51 2404
+ 4239 51
= 4240 1
+ 51 3588
+ 51 3589
= 4243 341
refl 4242
law 4245
subst 4244 3588 3584 3624 4246
+ 4239 1
+ 51 3614
= 4248 4249
+ 2208 1
+ 51 8
= 4251 4252
all 4253
spec 23 51 1702
spec 4254 2178 4255
spec 4250 51 4256
subst 4241 4242 4234 4247 4257
s 3584
= 1 4240
+ 3584 0
s 4261
+ 4239 0
s 4263
= 4264 193
add0 3584
law 4266
refl 4262
law 4268
subst 4265 4261 3584 4267 4269
addS 3584 0
law 4271
subst 4241 4262 4259 4270 4272
refl 4238
law 4274
subst 4260 4238 4259 4273 4275
= 4235 193
refl 4231
law 4278
subst 4277 3581 3584 3647 4279
subst 4237 4259 4238 4276 4280
subst 4237 4238 4234 4258 4281
subst 4236 4231 4234 4282 4279
= 4232 193
refl 4230
law 4285
subst 4284 3580 3584 3649 4286
subst 4233 4259 4238 4276 4287
subst 4233 4238 4234 4258 4288
subst 4233 4234 4231 4283 4289
mp 3733 1702 1702
intro 4291
intro 4292
mp 3735 4188 4293
intro 4294
dne 4295
subst 4229 4230 4231 4290 4296
mp 1672 4196 4297
intro 4298
intro 4299
intro 4300
gen 4301
gen 4302
gen 4303
mp 1680 3549 4304
intro 4305
+ 1473 725
s 4307
= 375 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 414
all 4313
all 4314
all 4315
+ 655 226
s 4317
s 4318
* 4319 5
s 4320
= 1488 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 1486
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4334 89
imp 4316 4335
imp 4336 89
imp 4337 89
imp 373 4338
imp 4339 89
imp 4340 89
imp 356 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
s 4308
= 375 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 414
all 4355
all 4356
all 4357
s 4319
* 4359 5
s 4360
= 1535 4361
imp 4362 89
all 4363
imp 4364 89
* 1 4361
+ 4366 1533
= 17 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4365 4372
imp 4373 89
imp 4374 89
imp 4358 4375
imp 4376 89
imp 4377 89
imp 373 4378
imp 4379 89
imp 4380 89
imp 356 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4349 4390
imp 4391 89
imp 3292 4392
imp 764 4393
all 4394
all 4395
imp 1573 4396
all 4397
+ 2025 0
s 4399
= 375 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 414
all 4405
all 4406
all 4407
+ 515 0
s 4409
s 4410
* 4411 5
s 4412
= 3900 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 3898
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
imp 4426 89
imp 4408 4427
imp 4428 89
imp 4429 89
imp 373 4430
imp 4431 89
imp 4432 89
imp 356 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
s 4400
= 375 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 414
all 4447
all 4448
all 4449
s 4411
* 4451 5
s 4452
= 3946 4453
imp 4454 89
all 4455
imp 4456 89
* 1 4453
+ 4458 3944
= 17 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4457 4464
imp 4465 89
imp 4466 89
imp 4450 4467
imp 4468 89
imp 4469 89
imp 373 4470
imp 4471 89
imp 4472 89
imp 356 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4441 4482
imp 4483 89
imp 483 4484
imp 3504 4485
all 4486
all 4487
ind 1573
+ 1473 0
s 4490
= 375 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 414
all 4496
all 4497
all 4498
+ 655 0
s 4500
s 4501
* 4502 5
s 4503
= 419 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 112
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
imp 4517 89
imp 4499 4518
imp 4519 89
imp 4520 89
imp 373 4521
imp 4522 89
imp 4523 89
imp 356 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
+ 148 70
+ 146 148
= 1 4534
+ 1746 148
= 4536 112
mp 3504 3505 1702
subst 2244 5 0 4538 2338
* 127 0
+ 4540 817
= 4541 112
= 1 5
spec 485 1 1702
mp 483 4544 1702
refl 1
law 4546
subst 4543 1 51 4545 4547
* 112 51
+ 4540 4549
= 4550 1
+ 0 17
spec 3 17 1702
* 17 51
+ 0 4554
+ 0 4549
= 4556 2
spec 53 17 1702
refl 4555
law 4559
subst 4557 4554 17 4558 4560
+ 1 4549
= 4550 4562
* 112 0
mul0 112
law 4565
+ 4564 4554
refl 4567
law 4568
subst 4563 4564 0 4566 4569
subst 4551 4555 4552 4561 4570
subst 4551 4552 17 4553 4571
subst 4542 51 1 4548 4572
subst 4537 0 5 4539 4573
refl 4533
law 4575
subst 4535 4533 17 4574 4576
+ 127 0
s 4578
= 226 1
+ 51 127
= 1 2155
= 2155 1
+ 127 51
+ 1 225
= 1691 4585
spec 15 127 1702
spec 4586 51 4587
= 1 2143
= 2143 1
= 2155 193
add0 127
law 4592
refl 4579
law 4594
subst 4591 4578 127 4593 4595
addS 127 0
law 4597
subst 4590 4579 223 4596 4598
refl 4584
law 4600
subst 4589 4584 223 4599 4601
subst 4583 223 4584 4602 4596
subst 4583 4584 4581 4588 4603
subst 4582 4579 4581 4604 4595
subst 4580 4584 4581 4588 4602
subst 4580 4581 4579 4605 4606
subst 2142 223 4579 4607 1702
subst 4532 17 4533 4577 4608
mp 4441 1702 4609
s 4491
= 375 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 414
all 4616
all 4617
all 4618
s 4502
* 4620 5
s 4621
= 419 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 112
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
imp 4635 89
imp 4619 4636
imp 4637 89
imp 4638 89
imp 373 4639
imp 4640 89
imp 4641 89
imp 356 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
+ 817 68
* 112 18
+ 1692 4652
= 1 4653
* 112 13
+ 1692 4655
= 4656 1274
* 112 2
+ 1746 4658
= 4659 1274
* 127 51
+ 0 51
* 112 4662
+ 4661 4663
= 4664 1
= 1 1274
refl 1708
law 4667
subst 4666 1708 2441 2450 4668
* 17 4662
+ 112 4670
+ 127 4663
= 4672 128
= 4663 1
= 4663 817
spec 3 51 1702
refl 4670
law 4677
subst 4675 4662 51 4676 4678
subst 4674 4554 17 4558 4679
refl 4671
law 4681
subst 4673 4670 17 4680 4682
+ 1 4663
= 4664 4684
spec 53 112 1702
+ 4549 4670
refl 4687
law 4688
subst 4685 4549 112 4686 4689
subst 4665 4671 1708 4683 4690
subst 4665 1708 2441 2450 4691
subst 4665 2441 1708 4669 4692
subst 4660 51 1 4548 4693
subst 4657 0 5 4539 4694
refl 4651
law 4696
subst 4654 4651 1708 4695 4697
+ 515 567
s 4699
+ 4700 1
= 4701 2114
imp 4702 89
all 4703
imp 4704 89
+ 2119 4699
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 4713 89
imp 2111 4714
imp 4715 89
imp 4716 89
imp 373 4717
imp 4718 89
imp 4719 89
imp 356 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
s 4579
= 734 1
+ 51 4581
s 2155
= 1 4732
= 4732 1
+ 4581 51
+ 2146 51
= 4736 1
+ 51 4584
+ 51 2143
= 4739 341
refl 4738
law 4741
subst 4740 4584 4581 4588 4742
+ 2146 1
+ 51 1691
= 4744 4745
spec 4254 127 4255
spec 4746 51 4747
subst 4737 4738 4731 4743 4748
s 4581
= 1 4736
+ 4581 0
s 4752
+ 2146 0
s 4754
= 4755 193
add0 4581
law 4757
refl 4753
law 4759
subst 4756 4752 4581 4758 4760
addS 4581 0
law 4762
subst 4737 4753 4750 4761 4763
refl 4735
law 4765
subst 4751 4735 4750 4764 4766
= 4732 193
refl 4729
law 4769
subst 4768 4579 4581 4604 4770
subst 4734 4750 4735 4767 4771
subst 4734 4735 4731 4749 4772
subst 4733 4729 4731 4773 4770
= 734 193
refl 526
law 4776
subst 4775 223 4581 4606 4777
subst 4730 4750 4735 4767 4778
subst 4730 4735 4731 4749 4779
subst 4730 4731 4729 4774 4780
= 1309 3344
imp 4782 89
all 4783
imp 4784 89
+ 3349 225
= 17 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4785 4791
imp 4792 89
imp 4793 89
imp 3342 4794
imp 4795 89
imp 4796 89
imp 373 4797
imp 4798 89
imp 4799 89
imp 356 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
= 2112 3306
imp 4809 89
all 4810
imp 4811 89
+ 3311 567
= 17 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
imp 4820 89
imp 3304 4821
imp 4822 89
imp 4823 89
imp 373 4824
imp 4825 89
imp 4826 89
imp 356 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
= 2567 1907
imp 4836 89
all 4837
imp 4838 89
+ 1912 515
= 17 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4839 4845
imp 4846 89
imp 4847 89
imp 1905 4848
imp 4849 89
imp 4850 89
imp 373 4851
imp 4852 89
imp 4853 89
imp 356 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
= 419 1869
imp 4863 89
all 4864
imp 4865 89
+ 1874 112
= 17 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4866 4872
imp 4873 89
imp 4874 89
imp 1867 4875
imp 4876 89
imp 4877 89
imp 373 4878
imp 4879 89
imp 4880 89
imp 356 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
s 1859
= 375 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 414
all 4895
all 4896
all 4897
s 3044
+ 4899 1
s 1222
* 4901 5
s 4902
= 4900 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 3044
= 17 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
imp 4916 89
imp 4898 4917
imp 4918 89
imp 4919 89
imp 373 4920
imp 4921 89
imp 4922 89
imp 356 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4889 4931
imp 4862 4932
= 224 1946
imp 4934 89
all 4935
imp 4936 89
+ 1951 127
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
imp 4945 89
imp 1944 4946
imp 4947 89
imp 4948 89
imp 373 4949
imp 4950 89
imp 4951 89
imp 356 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
s 1975
= 375 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 414
all 4966
all 4967
all 4968
s 1364
* 4970 5
s 4971
= 1276 4972
imp 4973 89
all 4974
imp 4975 89
* 1 4972
+ 4977 1274
= 17 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4976 4983
imp 4984 89
imp 4985 89
imp 4969 4986
imp 4987 89
imp 4988 89
imp 373 4989
imp 4990 89
imp 4991 89
imp 356 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 2013 5000
imp 4960 5001
all 5002
spec 1307 127 1702
spec 5003 112 5004
spec 4933 17 5005
mp 4835 5006 1702
mp 4808 5007 1702
subst 4728 526 4729 4781 5008
subst 4650 1708 4651 4698 5009
mp 4481 4610 5010
intro 5011
intro 5012
intro 5013
gen 5014
gen 5015
mp 4488 4489 5016
= 419 570
imp 5018 89
all 5019
imp 5020 89
+ 575 112
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 89
imp 566 5030
imp 5031 89
imp 5032 89
imp 373 5033
imp 5034 89
imp 5035 89
imp 356 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
spec 1471 17 1702
+ 1936 599
s 5048
= 375 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 414
all 5054
all 5055
all 5056
* 655 225
+ 5058 1484
s 5059
+ 5060 1
+ 558 568
s 5062
s 5063
* 5064 5
s 5065
= 5061 5066
imp 5067 89
all 5068
imp 5069 89
* 1 5066
+ 5071 5059
= 17 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5070 5077
imp 5078 89
imp 5079 89
imp 5057 5080
imp 5081 89
imp 5082 89
imp 373 5083
imp 5084 89
imp 5085 89
imp 356 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
s 5049
= 375 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 414
all 5100
all 5101
all 5102
* 515 4198
+ 3994 5104
s 5105
+ 5106 1
s 5064
* 5108 5
s 5109
= 5107 5110
imp 5111 89
all 5112
imp 5113 89
* 1 5110
+ 5115 5105
= 17 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5114 5121
imp 5122 89
imp 5123 89
imp 5103 5124
imp 5125 89
imp 5126 89
imp 373 5127
imp 5128 89
imp 5129 89
imp 356 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5094 5139
imp 5140 89
+ 1936 558
s 5142
= 375 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 414
all 5148
all 5149
all 5150
* 515 225
+ 4040 5152
s 5153
+ 5154 1
+ 558 567
s 5156
s 5157
* 5158 5
s 5159
= 5155 5160
imp 5161 89
all 5162
imp 5163 89
* 1 5160
+ 5165 5153
= 17 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
imp 5173 89
imp 5151 5174
imp 5175 89
imp 5176 89
imp 373 5177
imp 5178 89
imp 5179 89
imp 356 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
s 5143
= 375 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 414
all 5194
all 5195
all 5196
+ 112 225
* 515 5198
+ 5058 5199
s 5200
+ 5201 1
s 5158
* 5203 5
s 5204
= 5202 5205
imp 5206 89
all 5207
imp 5208 89
* 1 5205
+ 5210 5200
= 17 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5209 5216
imp 5217 89
imp 5218 89
imp 5197 5219
imp 5220 89
imp 5221 89
imp 373 5222
imp 5223 89
imp 5224 89
imp 356 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5188 5234
imp 5235 89
+ 2016 2026
s 5237
= 375 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 414
all 5243
all 5244
all 5245
+ 2025 516
s 5247
s 5248
* 5249 5
s 5250
= 419 5251
imp 5252 89
all 5253
imp 5254 89
* 1 5251
+ 5256 112
= 17 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5255 5262
imp 5263 89
imp 5264 89
imp 5246 5265
imp 5266 89
imp 5267 89
imp 373 5268
imp 5269 89
imp 5270 89
imp 356 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
* 225 17
* 127 42
+ 5280 5281
+ 5280 1692
+ 1485 5280
= 1 5284
+ 1485 1793
+ 5 112
* 225 5287
+ 1485 5288
= 5286 5289
= 224 1375
imp 5291 89
all 5292
imp 5293 89
+ 1380 127
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5294 5300
imp 5301 89
imp 5302 89
imp 1372 5303
imp 5304 89
imp 5305 89
imp 373 5306
imp 5307 89
imp 5308 89
imp 356 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
= 1309 610
imp 5318 89
all 5319
imp 5320 89
+ 615 225
= 17 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5321 5327
imp 5328 89
imp 5329 89
imp 607 5330
imp 5331 89
imp 5332 89
imp 373 5333
imp 5334 89
imp 5335 89
imp 356 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
= 2112 3344
imp 5345 89
all 5346
imp 5347 89
+ 3349 567
= 17 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5348 5354
imp 5355 89
imp 5356 89
imp 3342 5357
imp 5358 89
imp 5359 89
imp 373 5360
imp 5361 89
imp 5362 89
imp 356 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
= 1 5287
imp 3411 5372
imp 5371 5373
imp 3859 5374
= 1309 1907
imp 5376 89
all 5377
imp 5378 89
+ 1912 225
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5379 5385
imp 5386 89
imp 5387 89
imp 1905 5388
imp 5389 89
imp 5390 89
imp 373 5391
imp 5392 89
imp 5393 89
imp 356 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
= 224 1869
imp 5403 89
all 5404
imp 5405 89
+ 1874 127
= 17 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5406 5412
imp 5413 89
imp 5414 89
imp 1867 5415
imp 5416 89
imp 5417 89
imp 373 5418
imp 5419 89
imp 5420 89
imp 356 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
= 419 4903
imp 5430 89
all 5431
imp 5432 89
+ 4908 112
= 17 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 5433 5439
imp 5440 89
imp 5441 89
imp 4898 5442
imp 5443 89
imp 5444 89
imp 373 5445
imp 5446 89
imp 5447 89
imp 356 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 1404
imp 5429 5457
imp 5402 5458
all 5459
= 224 1985
imp 5461 89
all 5462
imp 5463 89
+ 1990 127
= 17 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
imp 5472 89
imp 1983 5473
imp 5474 89
imp 5475 89
imp 373 5476
imp 5477 89
imp 5478 89
imp 356 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
= 419 4972
imp 5488 89
all 5489
imp 5490 89
+ 4977 112
= 17 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5491 5497
imp 5498 89
imp 5499 89
imp 4969 5500
imp 5501 89
imp 5502 89
imp 373 5503
imp 5504 89
imp 5505 89
imp 356 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 1404
imp 5487 5515
imp 1974 5516
all 5517
all 5518
spec 1410 112 1702
spec 5519 1 5520
spec 5460 17 5521
spec 5375 5 5522
mp 5044 5523 1702
mp 5344 5524 1702
mp 5317 5525 1702
subst 2244 5 42 5526 2338
refl 5282
law 5528
subst 5290 42 5 5527 5529
refl 5283
law 5531
subst 5285 5283 5282 5530 5532
* 558 567
+ 127 567
* 655 5535
+ 5534 5536
s 5537
+ 5538 1
= 5539 2114
imp 5540 89
all 5541
imp 5542 89
+ 2119 5537
= 17 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5543 5549
imp 5550 89
imp 5551 89
imp 2111 5552
imp 5553 89
imp 5554 89
imp 373 5555
imp 5556 89
imp 5557 89
imp 356 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
+ 567 112
s 5567
s 5568
+ 567 246
s 5570
+ 515 127
s 5572
s 5573
= 5574 1
+ 112 567
+ 51 5576
+ 51 5577
+ 515 223
s 5579
= 1 5580
= 5580 1
+ 5577 51
+ 127 515
+ 51 5584
+ 5585 51
= 5586 1
+ 5576 51
+ 51 5588
+ 5584 51
+ 51 5590
= 5591 341
= 5590 1
+ 51 567
+ 112 5594
+ 127 341
+ 51 128
= 5596 5597
+ 225 8
+ 5 1691
= 5599 5600
all 5601
spec 34 112 1702
spec 5602 51 5603
spec 5598 567 5604
+ 112 2144
+ 515 51
+ 127 5607
= 5608 128
+ 515 1
+ 1 515
= 5610 5611
spec 15 567 1702
spec 5612 51 5613
refl 5606
law 5615
subst 5609 2144 5594 5614 5616
+ 5584 1
+ 127 5610
= 5618 5619
+ 980 1
= 5621 5599
all 5622
spec 23 112 1702
spec 5623 567 5624
spec 5620 51 5625
subst 5593 5606 5595 5617 5626
subst 5593 5595 5577 5605 5627
refl 5589
law 5629
subst 5592 5588 5577 5628 5630
+ 5585 1
+ 51 5618
= 5632 5633
spec 4254 5576 4255
spec 5634 51 5635
subst 5587 5589 5578 5631 5636
s 5577
= 1 5586
+ 5577 0
s 5640
+ 5585 0
s 5642
= 5643 193
add0 5577
law 5645
refl 5641
law 5647
subst 5644 5640 5577 5646 5648
addS 5577 0
law 5650
subst 5587 5641 5638 5649 5651
refl 5583
law 5653
subst 5639 5583 5638 5652 5654
= 5580 193
= 5579 1
+ 51 112
+ 567 5658
+ 515 4581
= 5660 1
+ 51 5567
+ 51 5572
= 5663 341
spec 5612 112 5613
refl 5662
law 5666
subst 5664 5567 5576 5665 5667
+ 515 341
+ 51 5610
= 5669 5670
+ 655 8
+ 655 1
+ 5 5673
= 5672 5674
all 5675
spec 34 567 1702
spec 5676 51 5677
spec 5671 112 5678
subst 5661 5662 5577 5668 5679
= 5579 5610
= 223 1
spec 1803 51 1804
= 1 4584
= 4584 1
+ 112 0
s 5686
= 4579 193
add0 112
law 5689
refl 5687
law 5691
subst 5688 5686 112 5690 5692
addS 112 0
law 5694
subst 5685 5687 246 5693 5695
refl 3605
law 5697
subst 5684 3605 246 5696 5698
subst 5682 3605 5658 5683 5699
refl 5570
law 5701
subst 5681 246 5658 5700 5702
subst 5657 5659 5577 5680 5703
refl 5571
law 5705
subst 5656 5570 5577 5704 5706
subst 5582 5638 5583 5655 5707
subst 5582 5583 5578 5637 5708
subst 5581 5571 5578 5709 5706
= 5574 193
= 5573 1
s 5576
= 1 5590
+ 5576 0
s 5715
+ 5584 0
s 5717
= 5718 193
add0 5576
law 5720
refl 5716
law 5722
subst 5719 5715 5576 5721 5723
addS 5576 0
law 5725
subst 5593 5716 5713 5724 5726
refl 5588
law 5728
subst 5714 5588 5713 5727 5729
= 5573 193
refl 5568
law 5732
subst 5731 5567 5576 5665 5733
subst 5712 5713 5588 5730 5734
subst 5712 5588 5577 5628 5735
refl 5569
law 5737
subst 5711 5568 5577 5736 5738
subst 5575 5638 5583 5655 5739
subst 5575 5583 5578 5637 5740
subst 5575 5578 5571 5710 5741
mp 5233 1702 1702
intro 5743
intro 5744
mp 5235 1702 5745
intro 5746
dne 5747
subst 5566 5569 5571 5742 5748
subst 5279 5282 5283 5533 5749
mp 5094 1702 5750
s 5238
= 375 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 414
all 5757
all 5758
all 5759
s 5249
* 5761 5
s 5762
= 419 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 112
= 17 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
imp 5776 89
imp 5760 5777
imp 5778 89
imp 5779 89
imp 373 5780
imp 5781 89
imp 5782 89
imp 356 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
+ 1793 146
+ 5792 5282
* 127 18
+ 1792 5794
* 567 17
* 225 1708
+ 5796 5797
= 1 5798
* 567 1
* 225 113
+ 5800 5801
* 567 5
+ 5803 3791
+ 5804 5289
= 5802 5805
* 567 5287
+ 112 5287
* 225 5808
+ 5807 5809
= 5810 1
* 1 225
* 17 127
+ 5813 1764
+ 5813 5814
+ 5812 5815
+ 1747 5816
= 1 5805
= 5805 1
+ 5812 5813
+ 1747 5814
+ 5820 5821
* 5 567
* 112 225
+ 5823 5824
* 5 225
* 112 567
+ 5824 5827
+ 5826 5828
+ 5825 5829
= 5830 1
+ 1747 5815
+ 5812 5832
+ 5826 1
+ 5823 5834
+ 5823 1
+ 5826 5836
= 5835 5837
* 17 515
+ 5839 8
+ 5839 1
+ 5 5841
= 5840 5842
all 5843
spec 34 5812 1702
spec 5844 1747 5845
spec 5838 5815 5846
+ 5813 5821
+ 5812 5848
+ 5824 5829
+ 5823 5850
= 5851 5836
+ 5824 5834
+ 5824 1
+ 5826 5854
= 5853 5855
* 127 567
+ 5857 8
+ 5857 1
+ 5 5859
= 5858 5860
all 5861
spec 34 5813 1702
spec 5862 1747 5863
spec 5856 5814 5864
refl 5849
law 5866
subst 5852 5848 5832 5865 5867
+ 5825 1
+ 5823 5854
= 5869 5870
+ 5839 5
+ 5872 1
= 5873 5840
all 5874
spec 23 5812 1702
spec 5875 5813 5876
spec 5871 5821 5877
subst 5831 5849 5833 5868 5878
subst 5831 5833 5817 5847 5879
+ 5820 5282
+ 5825 5289
= 5882 5869
= 5289 1
+ 1747 5813
+ 1764 5885
+ 5826 5824
+ 5827 5887
= 5888 1
+ 1764 5813
+ 1747 5890
+ 5827 5824
+ 5826 5892
= 5893 5834
+ 5827 1
+ 1 5827
= 5895 5896
spec 15 1764 1702
spec 5897 5813 5898
refl 5891
law 5900
subst 5894 5890 5814 5899 5901
+ 5827 5834
+ 5826 5895
= 5903 5904
* 127 515
+ 5906 8
+ 5906 1
+ 5 5908
= 5907 5909
all 5910
spec 34 1764 1702
spec 5911 1747 5912
spec 5905 5813 5913
subst 5889 5891 5821 5902 5914
+ 1764 5281
+ 5827 5288
= 5917 5895
= 5288 1
+ 1746 146
+ 1792 3791
= 5921 1
+ 1747 146
+ 5826 3791
= 5924 5834
= 1793 5812
spec 66 127 1702
spec 5926 17 5927
refl 5923
law 5929
subst 5925 146 5813 5928 5930
+ 1 3791
= 5921 5932
spec 5926 1 5927
refl 5920
law 5935
subst 5933 1746 1747 5934 5936
subst 5922 5923 5885 5931 5937
* 567 8
+ 5803 5800
= 5939 5940
all 5941
spec 74 127 1702
spec 5942 1 5943
spec 1795 17 5944
subst 5919 5920 5885 5938 5945
refl 5916
law 5947
subst 5918 5281 5885 5946 5948
+ 1 5288
= 5289 5950
* 1 567
= 5800 5952
spec 66 225 1702
spec 5953 17 5954
subst 5951 5280 1764 5955 5529
subst 5884 5916 5886 5949 5956
subst 5884 5886 5821 5915 5957
refl 5881
law 5959
subst 5883 5282 5821 5958 5960
+ 1 5289
= 5805 5962
= 5804 1
+ 5812 146
+ 5823 3791
= 5966 5836
refl 5965
law 5968
subst 5967 146 5813 5928 5969
= 5804 5932
spec 5953 1 5954
refl 5792
law 5973
subst 5971 1793 5812 5972 5974
subst 5964 5965 5820 5970 5975
refl 5793
law 5977
subst 5963 5792 5820 5976 5978
subst 5819 5881 5822 5961 5979
subst 5819 5822 5817 5880 5980
subst 5818 5793 5817 5981 5978
+ 5812 1764
+ 5813 5813
+ 1747 5984
+ 5983 5985
+ 5823 5827
+ 5824 5824
+ 5826 5988
+ 5987 5989
= 5990 1
+ 1764 5985
+ 5812 5992
+ 5827 5989
+ 5823 5994
= 5995 5836
= 5994 1
+ 1764 5984
+ 1747 5998
+ 5827 5988
+ 5826 6000
= 6001 5834
= 6000 1
+ 5813 5890
+ 5824 5892
= 6005 5854
refl 6004
law 6007
subst 6006 5890 5814 5899 6008
+ 5827 5854
+ 5824 5895
= 6010 6011
spec 5911 5813 5912
spec 6012 5813 6013
subst 6003 6004 5815 6009 6014
refl 5999
law 6016
subst 6002 5998 5815 6015 6017
spec 5905 5984 5913
subst 5997 5999 5832 6018 6019
refl 5993
law 6021
subst 5996 5992 5832 6020 6022
+ 5987 1
+ 5823 5895
= 6024 6025
spec 5875 1764 5876
spec 6026 5985 6027
subst 5991 5993 5833 6023 6028
subst 5991 5833 5817 5847 6029
+ 17 42
* 127 6031
+ 5983 6032
+ 5987 5809
= 6034 6024
= 5809 1
+ 1 2178
* 127 6037
+ 5 2404
* 225 6039
= 6040 1
* 127 2178
+ 1746 6042
* 225 2404
+ 1792 6044
= 6045 1
+ 1747 6042
+ 5826 6044
= 6048 5834
= 6044 1
+ 146 146
+ 3791 3791
= 6052 1
+ 5813 146
+ 5824 3791
= 6055 5854
refl 6054
law 6057
subst 6056 146 5813 5928 6058
= 6052 5932
refl 6051
law 6061
subst 6060 146 5813 5928 6062
subst 6053 6054 5984 6059 6063
+ 3791 1793
= 5801 6065
spec 5942 17 5943
spec 6066 17 6067
subst 6050 6051 5984 6064 6068
refl 6047
law 6070
subst 6049 6042 5984 6069 6071
+ 1 6044
= 6045 6073
refl 6043
law 6075
subst 6074 1746 1747 5934 6076
subst 6046 6047 5985 6072 6077
spec 1795 2178 5944
subst 6041 6043 5985 6078 6079
= 5809 1793
+ 112 8
+ 5 113
= 6082 6083
spec 3599 1 3600
spec 6084 17 6085
refl 6032
law 6087
subst 6081 6031 6037 6086 6088
subst 6036 6038 5985 6080 6089
refl 6033
law 6091
subst 6035 6032 5985 6090 6092
+ 1 5809
= 5810 6094
* 225 42
= 5807 1
+ 1793 5280
+ 5803 1485
= 6099 1
+ 5812 5280
+ 5823 1485
= 6102 5836
refl 6101
law 6104
subst 6103 5280 1764 5955 6105
+ 1 1485
= 6099 6107
refl 6098
law 6109
subst 6108 1793 5812 5972 6110
subst 6100 6101 5983 6106 6111
* 515 8
* 515 5
* 515 1
+ 6114 6115
= 6113 6116
all 6117
spec 74 225 1702
spec 6118 1 6119
spec 5941 17 6120
subst 6097 6098 5983 6112 6121
+ 6096 6032
refl 6123
law 6124
subst 6095 6096 5983 6122 6125
subst 5811 6033 5986 6093 6126
subst 5811 5986 5817 6030 6127
subst 5811 5817 5793 5982 6128
subst 5806 42 5 5527 6129
refl 5795
law 6131
subst 5799 5795 5793 6130 6132
* 558 127
* 655 567
+ 6134 6135
+ 6136 5537
s 6137
+ 6138 1
= 6139 2114
imp 6140 89
all 6141
imp 6142 89
+ 2119 6137
= 17 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6143 6149
imp 6150 89
imp 6151 89
imp 2111 6152
imp 6153 89
imp 6154 89
imp 373 6155
imp 6156 89
imp 6157 89
imp 356 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
s 5569
s 5571
s 5574
= 6169 1
+ 51 5578
s 5580
= 1 6172
= 6172 1
+ 5578 51
+ 51 5585
+ 6176 51
= 6177 1
+ 51 5583
+ 51 5586
= 6180 341
refl 6179
law 6182
subst 6181 5583 5578 5637 6183
+ 6176 1
+ 51 5632
= 6185 6186
spec 4254 5577 4255
spec 6187 51 6188
subst 6178 6179 6171 6184 6189
s 5578
= 1 6177
+ 5578 0
s 6193
+ 6176 0
s 6195
= 6196 193
add0 5578
law 6198
refl 6194
law 6200
subst 6197 6193 5578 6199 6201
addS 5578 0
law 6203
subst 6178 6194 6191 6202 6204
refl 6175
law 6206
subst 6192 6175 6191 6205 6207
= 6172 193
refl 6168
law 6210
subst 6209 5571 5578 5709 6211
subst 6174 6191 6175 6208 6212
subst 6174 6175 6171 6190 6213
subst 6173 6168 6171 6214 6211
= 6169 193
refl 6167
law 6217
subst 6216 5569 5578 5741 6218
subst 6170 6191 6175 6208 6219
subst 6170 6175 6171 6190 6220
subst 6170 6171 6168 6215 6221
+ 2016 2025
s 6223
= 375 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 414
all 6229
all 6230
all 6231
s 6136
+ 6233 1
+ 2025 515
s 6235
s 6236
* 6237 5
s 6238
= 6234 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 6136
= 17 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
imp 6252 89
imp 6232 6253
imp 6254 89
imp 6255 89
imp 373 6256
imp 6257 89
imp 6258 89
imp 356 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
s 6224
= 375 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 414
all 6273
all 6274
all 6275
s 6237
* 6277 5
s 6278
= 419 6279
imp 6280 89
all 6281
imp 6282 89
* 1 6279
+ 6284 112
= 17 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6283 6290
imp 6291 89
imp 6292 89
imp 6276 6293
imp 6294 89
imp 6295 89
imp 373 6296
imp 6297 89
imp 6298 89
imp 356 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
s 6268
= 375 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 414
all 6313
all 6314
all 6315
+ 6136 112
s 6317
+ 6318 1
s 6277
* 6320 5
s 6321
= 6319 6322
imp 6323 89
all 6324
imp 6325 89
* 1 6322
+ 6327 6317
= 17 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
imp 6335 89
imp 6316 6336
imp 6337 89
imp 6338 89
imp 373 6339
imp 6340 89
imp 6341 89
imp 356 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6307 6350
imp 6267 6351
+ 2856 1473
s 6353
= 375 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 414
all 6359
all 6360
all 6361
* 1522 5
s 6363
= 224 6364
imp 6365 89
all 6366
imp 6367 89
* 1 6364
+ 6369 127
= 17 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6368 6375
imp 6376 89
imp 6377 89
imp 6362 6378
imp 6379 89
imp 6380 89
imp 373 6381
imp 6382 89
imp 6383 89
imp 356 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
s 6354
= 375 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 414
all 6398
all 6399
all 6400
s 1522
* 6402 5
s 6403
= 419 6404
imp 6405 89
all 6406
imp 6407 89
* 1 6404
+ 6409 112
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6408 6415
imp 6416 89
imp 6417 89
imp 6401 6418
imp 6419 89
imp 6420 89
imp 373 6421
imp 6422 89
imp 6423 89
imp 356 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
s 6393
= 375 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 414
all 6438
all 6439
all 6440
s 6402
* 6442 5
s 6443
= 1276 6444
imp 6445 89
all 6446
imp 6447 89
* 1 6444
+ 6449 1274
= 17 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6448 6455
imp 6456 89
imp 6457 89
imp 6441 6458
imp 6459 89
imp 6460 89
imp 373 6461
imp 6462 89
imp 6463 89
imp 356 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6432 6472
imp 6392 6473
all 6474
spec 1307 5568 1702
spec 6475 5792 6476
spec 6352 5282 6477
mp 5188 1702 1702
intro 6479
intro 6480
mp 5235 1702 6481
intro 6482
dne 6483
mp 5188 6478 6484
mp 5233 6485 5748
subst 6166 6167 6168 6222 6486
subst 5791 5793 5795 6133 6487
mp 5138 5751 6488
intro 6489
intro 6490
+ 6134 4040
s 6492
+ 6493 1
= 6494 6239
imp 6495 89
all 6496
imp 6497 89
+ 6244 6492
= 17 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6498 6504
imp 6505 89
imp 6506 89
imp 6232 6507
imp 6508 89
imp 6509 89
imp 373 6510
imp 6511 89
imp 6512 89
imp 356 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
* 558 112
* 655 1274
+ 6522 6523
s 6524
+ 6525 1
= 6526 6279
imp 6527 89
all 6528
imp 6529 89
+ 6284 6524
= 17 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 6538 89
imp 6276 6539
imp 6540 89
imp 6541 89
imp 373 6542
imp 6543 89
imp 6544 89
imp 356 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6521 6554
imp 6555 89
imp 3886 6556
imp 3859 6557
* 2025 127
+ 6559 6522
s 6560
+ 6561 1
= 6562 6364
imp 6563 89
all 6564
imp 6565 89
+ 6369 6560
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
imp 6574 89
imp 6362 6575
imp 6576 89
imp 6577 89
imp 373 6578
imp 6579 89
imp 6580 89
imp 356 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
* 2025 112
* 558 1274
+ 6590 6591
s 6592
+ 6593 1
= 6594 6404
imp 6595 89
all 6596
imp 6597 89
+ 6409 6592
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
imp 6606 89
imp 6401 6607
imp 6608 89
imp 6609 89
imp 373 6610
imp 6611 89
imp 6612 89
imp 356 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6589 6622
imp 6623 89
imp 4889 6624
imp 1935 6625
all 6626
spec 6627 1 1702
spec 6558 17 6628
mp 5044 6629 1702
mp 5344 6630 1702
mp 5236 6491 6631
mp 5141 1702 6632
intro 6633
gen 6634
mp 5046 5047 6635
intro 6636
dne 6637
intro 6638
intro 6639
gen 6640
gen 6641
intro 6642
gen 6643
mp 4398 5017 6644
intro 6645
intro 6646
gen 6647
gen 6648
gen 6649
mp 1579 4306 6650
intro 6651
imp 1471 1444
all 6653
imp 446 89
all 6655
imp 6656 89
ind 1471
spec 6655 0 1702
mp 1426 6659 1702
intro 6660
mp 6657 6658 6661
spec 1444 1 1702
intro 6663
gen 6664
mp 6654 6662 6665
mp 1472 6652 6666
intro 6667
imp 557 89
all 6669
imp 6670 89
imp 1444 6671
all 6672
imp 483 89
all 6674
imp 6675 89
ind 1444
spec 6674 51 1702
mp 1441 6678 1702
intro 6679
mp 6676 6677 6680
imp 3292 89
all 6682
imp 6683 89
= 1233 1375
imp 6685 89
all 6686
imp 6687 89
+ 1380 1231
= 17 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6688 6694
imp 6695 89
imp 6696 89
imp 1372 6697
imp 6698 89
imp 6699 89
imp 373 6700
imp 6701 89
imp 6702 89
imp 356 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 5044 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 791 6717
spec 1272 5 1702
spec 6718 1 6719
mp 1221 6720 1702
imp 1403 89
all 6722
imp 6723 89
spec 6722 13 1702
mp 1264 1702 1702
intro 6726
intro 6727
mp 1266 1702 6728
intro 6729
dne 6730
mp 1264 6725 6731
intro 6732
mp 6724 1702 6733
intro 6734
gen 6735
mp 1269 6721 6736
intro 6737
dne 6738
mp 6684 1702 6739
intro 6740
gen 6741
mp 1443 1702 6742
intro 6743
dne 6744
intro 6745
gen 6746
mp 6673 6681 6747
mp 1445 6668 6748
intro 6749
s 357
s 6751
= 6752 349
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 347 6757
imp 6758 89
= 6752 366
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 364 6764
imp 6765 89
= 6752 314
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 312 6771
imp 6772 89
= 6752 387
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 385 6778
imp 6779 89
= 6752 405
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 403 6785
imp 6786 89
imp 6780 6787
imp 6773 6788
imp 452 6789
all 6790
all 6791
all 6792
imp 6766 89
imp 6793 6794
imp 6795 89
imp 6796 89
imp 6766 6797
imp 6798 89
imp 6799 89
imp 6759 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
spec 1439 6752 1702
* 51 51
s 6807
= 341 6808
imp 6809 89
all 6810
imp 6811 89
* 1 6808
+ 6813 0
= 6752 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 6812 6819
imp 6820 89
* 357 51
s 6822
= 358 6823
imp 6824 89
all 6825
imp 6826 89
* 1 6823
+ 6828 51
= 6752 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6827 6834
imp 6835 89
* 246 51
s 6837
= 169 6838
imp 6839 89
all 6840
imp 6841 89
* 1 6838
+ 6843 17
= 6752 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6842 6849
imp 6850 89
* 374 51
s 6852
= 7 6853
imp 6854 89
all 6855
imp 6856 89
* 1 6853
+ 6858 5
= 6752 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6857 6864
imp 6865 89
* 397 51
s 6867
= 396 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 18
= 6752 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
imp 6866 6881
imp 6851 6882
imp 452 6883
all 6884
all 6885
all 6886
imp 6836 89
imp 6887 6888
imp 6889 89
imp 6890 89
imp 6836 6891
imp 6892 89
imp 6893 89
imp 6821 6894
imp 6895 89
spec 6803 51 1702
= 2183 6808
spec 6810 51 1702
= 1 6808
= 6808 1
= 6808 193
spec 56 51 1702
refl 6808
law 6904
subst 6902 6807 51 6903 6905
subst 6901 357 2183 2233 6906
subst 6900 6808 2183 6907 6905
mp 6898 6899 6908
intro 6909
mp 6812 1702 6910
* 357 6808
+ 6912 0
= 6752 6913
spec 6816 357 1702
= 6752 1
+ 51 2183
+ 51 6917
= 1 6913
= 6913 1
+ 6918 0
add0 6918
law 6922
+ 1 0
= 6913 6924
= 6912 1
* 2183 2183
= 6927 1
+ 2183 2183
+ 2183 1
+ 51 341
= 6930 6931
spec 4254 51 4255
spec 6932 2183 6933
* 51 2183
+ 6935 6935
= 6936 1
+ 2183 6935
= 6938 6930
= 6935 1
+ 6807 6807
= 6941 1
+ 51 6807
= 6943 341
refl 6943
law 6945
subst 6944 6807 51 6903 6946
+ 1 6807
= 6941 6948
refl 6941
law 6950
subst 6949 6807 51 6903 6951
subst 6942 6943 2183 6947 6952
* 51 341
+ 6807 55
= 6954 6955
* 51 8
+ 342 55
= 6957 6958
all 6959
spec 74 51 1702
spec 6960 51 6961
spec 6956 51 6962
subst 6940 6941 2183 6953 6963
refl 6938
law 6965
subst 6939 6935 2183 6964 6966
+ 1 6935
= 6936 6968
refl 6936
law 6970
subst 6969 6935 2183 6964 6971
subst 6937 6938 6929 6967 6972
spec 2207 2183 2214
subst 6928 6936 6929 6973 6974
subst 6928 6929 6918 6934 6975
* 2183 6808
= 6977 2205
refl 6977
law 6979
subst 6978 6808 2183 6907 6980
= 6912 6813
refl 6912
law 6983
subst 6982 357 2183 2233 6984
subst 6926 6977 6927 6981 6985
subst 6926 6927 6918 6976 6986
refl 6913
law 6988
subst 6925 6912 6918 6987 6989
subst 6920 6921 6918 6923 6990
subst 6919 6913 6918 6991 6989
+ 6917 51
= 6993 1
+ 2183 51
+ 51 6995
= 6996 341
spec 6932 51 6933
refl 6996
law 6999
subst 6997 6995 6917 6998 7000
+ 6917 1
+ 51 6930
= 7002 7003
spec 4254 2183 4255
spec 7004 51 7005
subst 6994 6996 6918 7001 7006
s 6917
= 1 6993
+ 6917 0
s 7010
= 7011 193
add0 6917
law 7013
refl 7011
law 7015
subst 7012 7010 6917 7014 7016
addS 6917 0
law 7018
subst 6994 7011 7008 7017 7019
refl 6993
law 7021
subst 7009 6993 7008 7020 7022
= 6752 193
= 6751 1
s 2183
= 1 6995
= 6995 1
+ 2183 0
s 7029
= 7030 193
add0 2183
law 7032
refl 7030
law 7034
subst 7031 7029 2183 7033 7035
addS 2183 0
law 7037
subst 7028 7030 7026 7036 7038
refl 6995
law 7040
subst 7027 6995 7026 7039 7041
= 6751 193
refl 6751
law 7044
subst 7043 357 2183 2233 7045
subst 7025 7026 6995 7042 7046
subst 7025 6995 6917 6998 7047
refl 6752
law 7049
subst 7024 6751 6917 7048 7050
subst 6916 7008 6993 7023 7051
subst 6916 6993 6918 7007 7052
subst 6916 6918 6913 6992 7053
mp 6914 6915 7054
intro 7055
mp 6818 6911 7056
intro 7057
mp 6821 1702 7058
+ 357 51
= 7060 6823
spec 6825 51 1702
= 7060 1
= 1 6823
= 6823 1
= 6823 193
= 6822 1
* 2183 51
= 7068 1
spec 2207 51 2214
subst 7069 6941 2183 6953 7070
= 6822 52
refl 6822
law 7073
subst 7072 357 2183 2233 7074
subst 7067 7068 2183 7071 7075
refl 6823
law 7077
subst 7066 6822 2183 7076 7078
subst 7065 7026 6995 7042 7079
subst 7065 6995 6917 6998 7080
subst 7064 6823 6917 7081 7078
+ 1 51
= 7060 7083
refl 7060
law 7085
subst 7084 357 2183 2233 7086
subst 7063 6995 6917 6998 7087
subst 7063 6917 6823 7082 7088
mp 7061 7062 7089
intro 7090
mp 6827 1702 7091
* 51 6823
+ 7093 51
= 6752 7094
spec 6831 51 1702
= 1 7094
= 7094 1
= 7094 7083
= 7093 1
* 51 6917
= 7101 1
+ 6807 6935
= 7103 1
+ 51 6935
= 7105 341
refl 7105
law 7107
subst 7106 6935 2183 6964 7108
= 7103 6968
refl 7103
law 7111
subst 7110 6807 51 6903 7112
subst 7104 7105 6917 7109 7113
spec 6956 2183 6962
subst 7102 7103 6917 7114 7115
= 7093 55
refl 7093
law 7118
subst 7117 6823 6917 7081 7119
subst 7100 7101 6917 7116 7120
refl 7094
law 7122
subst 7099 7093 6917 7121 7123
subst 7098 6993 6918 7007 7124
subst 7097 7094 6918 7125 7123
subst 6916 6918 7094 7126 7053
mp 7095 7096 7127
intro 7128
mp 6833 7092 7129
intro 7130
mp 6836 1702 7131
= 375 246
imp 7133 89
all 7134
imp 7135 89
spec 181 168 1702
= 341 246
imp 7138 89
all 7139
imp 7140 89
+ 526 1
= 7142 51
imp 7143 89
all 7144
imp 7145 89
= 7142 5
imp 7147 89
all 7148
imp 7149 89
imp 808 7150
imp 7146 7151
+ 734 1
= 7153 17
imp 7154 89
all 7155
imp 7156 89
= 7153 5
imp 7158 89
all 7159
imp 7160 89
imp 108 7161
imp 7157 7162
all 7163
s 168
spec 125 7165 1702
spec 7164 51 7166
spec 7152 168 7167
mp 452 7168 1702
spec 490 17 1702
mp 7141 7169 7170
mp 7136 7137 7171
intro 7172
dne 7173
intro 7174
intro 7175
intro 7176
gen 7177
gen 7178
gen 7179
mp 6887 1702 7180
mp 6836 7181 7131
intro 7182
mp 6890 7132 7183
intro 7184
mp 6893 7059 7185
intro 7186
mp 6896 6897 7187
intro 7188
mp 6805 6806 7189
intro 7190
mp 1441 6750 7191
intro 7192
imp 379 6789
all 7194
all 7195
all 7196
imp 6759 89
imp 7197 7198
imp 7199 89
imp 7200 89
imp 6766 7201
imp 7202 89
imp 7203 89
imp 6759 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
spec 1424 6752 1702
imp 379 6883
all 7211
all 7212
all 7213
imp 6821 89
imp 7214 7215
imp 7216 89
imp 7217 89
imp 6836 7218
imp 7219 89
imp 7220 89
imp 6821 7221
imp 7222 89
spec 7207 51 1702
= 2 246
imp 7225 89
all 7226
imp 7227 89
= 7142 0
imp 7229 89
all 7230
imp 7231 89
imp 97 7150
imp 7232 7233
spec 7164 0 7166
spec 7234 168 7235
mp 379 7236 1702
spec 97 168 1702
mp 7228 7237 7238
mp 7136 7137 7239
intro 7240
dne 7241
intro 7242
intro 7243
intro 7244
gen 7245
gen 7246
gen 7247
mp 7214 1702 7248
mp 6821 7249 7058
intro 7250
mp 7217 7132 7251
intro 7252
mp 7220 7059 7253
intro 7254
mp 7223 7224 7255
intro 7256
mp 7209 7210 7257
intro 7258
mp 1426 7193 7259
intro 7260
s 4198
+ 7262 1
= 7263 1375
imp 7264 89
all 7265
imp 7266 89
+ 1380 4198
= 17 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7267 7273
imp 7274 89
imp 7275 89
imp 1372 7276
imp 7277 89
imp 7278 89
imp 373 7279
imp 7280 89
imp 7281 89
imp 356 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
= 224 3383
imp 7291 89
all 7292
imp 7293 89
+ 3388 127
= 17 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
imp 7302 89
imp 3380 7303
imp 7304 89
imp 7305 89
imp 373 7306
imp 7307 89
imp 7308 89
imp 356 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 3411 104
imp 7317 7318
= 224 4903
imp 7320 89
all 7321
imp 7322 89
+ 4908 127
= 17 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7323 7329
imp 7330 89
imp 7331 89
imp 4898 7332
imp 7333 89
imp 7334 89
imp 373 7335
imp 7336 89
imp 7337 89
imp 356 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 5456 104
imp 7346 7347
all 7348
spec 724 374 1702
spec 7349 1 7350
spec 7319 18 7351
mp 1403 7352 1702
+ 5568 1
= 7354 3383
imp 7355 89
all 7356
imp 7357 89
+ 3388 5567
= 17 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
imp 7366 89
imp 3380 7367
imp 7368 89
imp 7369 89
imp 373 7370
imp 7371 89
imp 7372 89
imp 356 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 3886 7381
imp 4835 7382
= 1276 4903
imp 7384 89
all 7385
imp 7386 89
+ 4908 1274
= 17 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7387 7393
imp 7394 89
imp 7395 89
imp 4898 7396
imp 7397 89
imp 7398 89
imp 373 7399
imp 7400 89
imp 7401 89
imp 356 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 4889 7410
imp 1935 7411
all 7412
spec 1307 112 1702
spec 7413 17 7414
spec 7383 5 7415
mp 1336 7416 1702
mp 1363 7417 1702
mp 7290 7353 7418
intro 7419
intro 7420
intro 7421
gen 7422
gen 7423
gen 7424
gen 7425
mp 1411 7261 7426
intro 7427
= 419 3306
imp 7429 89
all 7430
imp 7431 89
+ 3311 112
= 17 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7432 7438
imp 7439 89
imp 7440 89
imp 3304 7441
imp 7442 89
imp 7443 89
imp 373 7444
imp 7445 89
imp 7446 89
imp 356 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
= 1233 3383
imp 7456 89
all 7457
imp 7458 89
+ 3388 1231
= 17 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
imp 7467 89
imp 3380 7468
imp 7469 89
imp 7470 89
imp 373 7471
imp 7472 89
imp 7473 89
imp 356 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 7455 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 638 7488
spec 1272 17 1702
spec 7489 1 7490
mp 791 7491 1702
s 5198
+ 7493 1
= 7494 3383
imp 7495 89
all 7496
imp 7497 89
+ 3388 5198
= 17 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7498 7504
imp 7505 89
imp 7506 89
imp 3380 7507
imp 7508 89
imp 7509 89
imp 373 7510
imp 7511 89
imp 7512 89
imp 356 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7455 104
imp 3859 7522
= 419 1907
imp 7524 89
all 7525
imp 7526 89
+ 1912 112
= 17 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7527 7533
imp 7534 89
imp 7535 89
imp 1905 7536
imp 7537 89
imp 7538 89
imp 373 7539
imp 7540 89
imp 7541 89
imp 356 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 104
imp 1935 7551
all 7552
spec 724 112 1702
spec 7553 1 7554
spec 7523 17 7555
mp 5044 1702 1702
intro 7557
intro 7558
mp 6713 1702 7559
intro 7560
dne 7561
mp 5044 7556 7562
mp 1336 7563 1702
mp 6711 1702 1702
intro 7565
intro 7566
mp 6713 1702 7567
intro 7568
dne 7569
subst 7521 1 17 7564 7570
mp 7290 1702 7571
intro 7572
gen 7573
mp 6716 7492 7574
intro 7575
dne 7576
intro 7577
intro 7578
gen 7579
gen 7580
gen 7581
mp 1308 7428 7582
intro 7583
= 7494 1375
imp 7585 89
all 7586
imp 7587 89
+ 1380 5198
= 17 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 7596 89
imp 1372 7597
imp 7598 89
imp 7599 89
imp 373 7600
imp 7601 89
imp 7602 89
imp 356 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 5044 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
+ 5713 1
= 7618 3383
imp 7619 89
all 7620
imp 7621 89
+ 3388 5576
= 17 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7630 89
imp 3380 7631
imp 7632 89
imp 7633 89
imp 373 7634
imp 7635 89
imp 7636 89
imp 356 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7455 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
* 226 17
s 7652
= 7 7653
imp 7654 89
all 7655
imp 7656 89
* 1 7653
+ 7658 5
= 112 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7657 7664
imp 7665 89
imp 7666 89
all 7667
= 225 285
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 283 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
all 7678
spec 513 5 1702
spec 7679 1 7680
spec 511 112 7681
+ 112 515
s 7683
+ 7684 1
= 7685 4903
imp 7686 89
all 7687
imp 7688 89
+ 4908 7683
= 17 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7689 7695
imp 7696 89
imp 7697 89
imp 4898 7698
imp 7699 89
imp 7700 89
imp 373 7701
imp 7702 89
imp 7703 89
imp 356 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 7550 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
spec 7716 1 1702
= 127 349
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 347 7724
imp 7725 89
= 127 366
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 364 7731
imp 7732 89
= 515 314
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 312 7738
imp 7739 89
= 515 387
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 385 7745
imp 7746 89
= 515 405
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 403 7752
imp 7753 89
imp 7747 7754
imp 7740 7755
imp 562 7756
all 7757
all 7758
all 7759
= 169 570
imp 7761 89
all 7762
imp 7763 89
+ 575 17
= 127 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
imp 7772 89
imp 7760 7773
imp 7774 89
imp 7775 89
imp 7733 7776
imp 7777 89
imp 7778 89
imp 7726 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
spec 7453 17 1702
s 2187
= 341 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 0
= 112 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
= 358 3581
imp 7800 89
all 7801
imp 7802 89
* 1 3581
+ 7804 51
= 112 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7803 7810
imp 7811 89
= 169 904
imp 7813 89
all 7814
imp 7815 89
* 1 904
+ 7817 17
= 567 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7816 7823
imp 7824 89
* 374 225
s 7826
= 7 7827
imp 7828 89
all 7829
imp 7830 89
* 1 7827
+ 7832 5
= 567 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
* 397 225
s 7841
= 396 7842
imp 7843 89
all 7844
imp 7845 89
* 1 7842
+ 7847 18
= 567 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7846 7853
imp 7854 89
imp 7840 7855
imp 7825 7856
imp 659 7857
all 7858
all 7859
all 7860
imp 7861 7667
imp 7862 89
imp 7863 89
imp 7812 7864
imp 7865 89
imp 7866 89
imp 7799 7867
imp 7868 89
spec 7782 5 1702
mp 7799 1702 1702
mp 7812 1702 1702
= 7142 599
imp 7873 89
all 7874
imp 7875 89
* 223 567
s 7877
= 419 7878
imp 7879 89
all 7880
imp 7881 89
* 1 7878
+ 7883 112
= 515 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7882 7889
imp 7890 89
* 526 567
s 7892
= 7 7893
imp 7894 89
all 7895
imp 7896 89
* 1 7893
+ 7898 5
= 515 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
s 135
+ 7907 1
* 527 567
s 7909
= 7908 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 135
= 515 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
imp 7906 7923
imp 7891 7924
imp 7876 7925
= 7153 2026
imp 7927 89
all 7928
imp 7929 89
* 226 515
s 7931
= 169 7932
imp 7933 89
all 7934
imp 7935 89
* 1 7932
+ 7937 17
= 655 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7936 7943
imp 7944 89
* 734 515
s 7946
= 7 7947
imp 7948 89
all 7949
imp 7950 89
* 1 7947
+ 7952 5
= 655 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7951 7958
imp 7959 89
* 1234 515
s 7961
= 396 7962
imp 7963 89
all 7964
imp 7965 89
* 1 7962
+ 7967 18
= 655 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7966 7973
imp 7974 89
imp 7960 7975
imp 7945 7976
imp 7930 7977
all 7978
* 246 655
s 7980
= 169 7981
imp 7982 89
all 7983
imp 7984 89
* 1 7981
+ 7986 17
= 558 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7985 7992
imp 7993 89
* 374 655
s 7995
= 7 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 5
= 558 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
* 397 655
s 8010
= 396 8011
imp 8012 89
all 8013
imp 8014 89
* 1 8011
+ 8016 18
= 558 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8015 8022
imp 8023 89
imp 8009 8024
imp 7994 8025
imp 1863 8026
all 8027
all 8028
spec 8029 17 1702
spec 7979 5 8030
spec 7926 1 8031
= 5673 725
imp 8033 89
all 8034
imp 8035 89
= 7142 558
imp 8037 89
all 8038
imp 8039 89
+ 558 1
= 8041 5
imp 8042 89
all 8043
imp 8044 89
imp 8045 7150
imp 8040 8046
spec 7164 515 7166
spec 8047 516 8048
mp 659 8049 1702
spec 102 515 1702
mp 8036 8050 8051
mp 729 8032 8052
mp 7825 8053 1702
mp 7840 8054 1702
intro 8055
intro 8056
intro 8057
gen 8058
gen 8059
gen 8060
mp 7861 1702 8061
mp 7666 8062 1702
intro 8063
mp 7863 7872 8064
intro 8065
mp 7866 7871 8066
intro 8067
mp 7869 7870 8068
intro 8069
mp 7784 7785 8070
intro 8071
mp 7455 1702 8072
= 169 1364
imp 8074 89
all 8075
imp 8076 89
imp 1031 292
imp 8077 8078
all 8079
all 8080
imp 8081 89
imp 7630 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
= 169 2066
imp 8090 89
all 8091
imp 8092 89
imp 8093 1127
all 8094
all 8095
imp 8096 89
imp 5441 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 1158 292
imp 1111 8106
all 8107
all 8108
imp 8109 89
imp 1107 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
all 8118
= 2025 1119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 1117 8124
imp 8125 89
imp 8126 292
imp 1111 8127
all 8128
all 8129
imp 8130 89
imp 1107 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
all 8139
all 8140
spec 1142 17 1702
spec 8141 5 8142
spec 8119 526 8143
spec 8105 1777 8144
s 5584
+ 8146 1
= 8147 4903
imp 8148 89
all 8149
imp 8150 89
+ 4908 5584
= 17 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8151 8157
imp 8158 89
imp 8159 89
imp 4898 8160
imp 8161 89
imp 8162 89
imp 373 8163
imp 8164 89
imp 8165 89
imp 356 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
+ 225 655
s 8175
+ 8176 1
= 8177 4972
imp 8178 89
all 8179
imp 8180 89
+ 4977 8175
= 17 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8181 8187
imp 8188 89
imp 8189 89
imp 4969 8190
imp 8191 89
imp 8192 89
imp 373 8193
imp 8194 89
imp 8195 89
imp 356 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
= 112 349
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 347 8209
imp 8210 89
= 112 366
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 364 8216
imp 8217 89
= 567 314
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 312 8223
imp 8224 89
= 567 387
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 385 8230
imp 8231 89
= 567 405
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 403 8237
imp 8238 89
imp 8232 8239
imp 8225 8240
imp 4894 8241
all 8242
all 8243
all 8244
= 112 8152
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8151 8250
imp 8251 89
imp 8252 89
imp 8245 8253
imp 8254 89
imp 8255 89
imp 8218 8256
imp 8257 89
imp 8258 89
imp 8211 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
spec 8202 5 1702
spec 8262 1 1702
* 51 127
s 8267
= 341 8268
imp 8269 89
all 8270
imp 8271 89
* 1 8268
+ 8273 0
= 225 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8272 8279
imp 8280 89
= 341 517
imp 8282 89
all 8283
imp 8284 89
= 341 1222
imp 8286 89
all 8287
imp 8288 89
* 51 225
s 8290
= 7 8291
imp 8292 89
all 8293
imp 8294 89
* 1 8291
+ 8296 5
= 567 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
= 7 7786
imp 8305 89
all 8306
imp 8307 89
+ 7791 5
= 112 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8308 8314
imp 8315 89
imp 8304 8316
imp 8289 8317
spec 8080 0 1702
spec 8318 0 8319
spec 490 568 1702
mp 8285 8320 8321
mp 8281 8322 1702
mp 356 1702 8323
* 357 127
s 8325
= 358 8326
imp 8327 89
all 8328
imp 8329 89
* 1 8326
+ 8331 51
= 225 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8330 8337
imp 8338 89
= 358 517
imp 8340 89
all 8341
imp 8342 89
= 358 1222
imp 8344 89
all 8345
imp 8346 89
= 7 1596
imp 8348 89
all 8349
imp 8350 89
* 1 1596
+ 8352 5
= 567 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
= 7 3581
imp 8361 89
all 8362
imp 8363 89
+ 7804 5
= 112 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 8364 8370
imp 8371 89
imp 8360 8372
imp 8347 8373
spec 8080 51 1702
spec 8374 51 8375
= 341 516
imp 8377 89
all 8378
imp 8379 89
= 358 6
imp 8381 89
all 8382
imp 8383 89
imp 808 8384
spec 175 51 1702
spec 8385 568 8386
spec 490 567 1702
mp 8380 8387 8388
mp 8343 8376 8389
mp 8339 8390 1702
mp 373 1702 8391
= 17 558
imp 8393 89
* 397 515
s 8395
= 396 8396
imp 8397 89
all 8398
imp 8399 89
* 1 8396
+ 8401 18
= 655 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
+ 397 1
= 8410 2066
imp 8411 89
all 8412
imp 8413 89
+ 527 1
= 8415 4890
imp 8416 89
all 8417
imp 8418 89
* 527 655
s 8420
= 7 8421
imp 8422 89
all 8423
imp 8424 89
* 1 8421
+ 8426 5
= 558 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8425 8432
imp 8433 89
* 527 225
s 8435
= 7 8436
imp 8437 89
all 8438
imp 8439 89
* 1 8436
+ 8441 5
= 567 8442
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 8440 8447
imp 8448 89
imp 8434 8449
imp 8419 8450
= 169 4961
imp 8452 89
all 8453
imp 8454 89
* 168 558
s 8456
= 7 8457
imp 8458 89
all 8459
imp 8460 89
* 1 8457
+ 8462 5
= 2025 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 8461 8468
imp 8469 89
imp 8470 1031
imp 8455 8471
all 8472
spec 8473 7165 1702
spec 8451 8 8474
= 8415 6
imp 8476 89
all 8477
imp 8478 89
imp 7150 8479
spec 175 7165 1702
spec 8480 599 8481
mp 3338 8482 1702
mp 8414 8475 8483
* 374 515
s 8485
= 7 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 5
= 655 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
* 246 515
s 8500
= 169 8501
imp 8502 89
all 8503
imp 8504 89
* 1 8501
+ 8506 17
= 655 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8505 8512
imp 8513 89
= 7142 1859
imp 8515 89
all 8516
imp 8517 89
* 223 655
s 8519
= 419 8520
imp 8521 89
all 8522
imp 8523 89
* 1 8520
+ 8525 112
= 558 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8524 8531
imp 8532 89
* 526 655
s 8534
= 7 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 5
= 558 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
= 7908 8421
imp 8549 89
all 8550
imp 8551 89
+ 8426 135
= 558 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
imp 8548 8560
imp 8533 8561
imp 8518 8562
= 7153 1975
imp 8564 89
all 8565
imp 8566 89
* 226 558
s 8568
= 169 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 17
= 2025 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
* 734 558
s 8583
= 7 8584
imp 8585 89
all 8586
imp 8587 89
* 1 8584
+ 8589 5
= 2025 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8588 8595
imp 8596 89
* 1234 558
s 8598
= 396 8599
imp 8600 89
all 8601
imp 8602 89
* 1 8599
+ 8604 18
= 2025 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8603 8610
imp 8611 89
imp 8597 8612
imp 8582 8613
imp 8567 8614
all 8615
* 246 2025
s 8617
= 169 8618
imp 8619 89
all 8620
imp 8621 89
* 1 8618
+ 8623 17
= 1473 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8622 8629
imp 8630 89
* 374 2025
s 8632
= 7 8633
imp 8634 89
all 8635
imp 8636 89
* 1 8633
+ 8638 5
= 1473 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8637 8644
imp 8645 89
* 397 2025
s 8647
= 396 8648
imp 8649 89
all 8650
imp 8651 89
* 1 8648
+ 8653 18
= 1473 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8652 8659
imp 8660 89
imp 8646 8661
imp 8631 8662
imp 2061 8663
all 8664
all 8665
spec 8666 17 1702
spec 8616 5 8667
spec 8563 1 8668
mp 3338 8669 1702
= 419 2066
imp 8671 89
all 8672
imp 8673 89
all 8473
s 2057
= 169 8676
imp 8677 89
all 8678
imp 8679 89
* 168 2025
s 8681
= 7 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 5
= 1473 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8686 8693
imp 8694 89
imp 8695 1126
imp 8680 8696
all 8697
all 8698
= 224 4890
imp 8700 89
all 8701
imp 8702 89
* 223 225
s 8704
= 7 8705
imp 8706 89
all 8707
imp 8708 89
* 1 8705
+ 8710 5
= 567 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
= 7 8520
imp 8719 89
all 8720
imp 8721 89
+ 8525 5
= 558 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 8722 8728
imp 8729 89
imp 8718 8730
imp 8703 8731
imp 8699 8732
s 2856
s 8734
= 169 8735
imp 8736 89
all 8737
imp 8738 89
* 168 1473
s 8740
= 7 8741
imp 8742 89
all 8743
imp 8744 89
* 1 8741
+ 8746 5
= 1936 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8745 8752
imp 8753 89
imp 8754 1158
imp 8739 8755
all 8756
all 8757
imp 1031 8470
imp 8455 8759
imp 8758 8760
all 8761
* 168 1936
s 8763
= 7 8764
imp 8765 89
all 8766
imp 8767 89
* 1 8764
+ 8769 5
= 2016 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8768 8775
imp 8776 89
imp 8777 8470
imp 1016 8778
all 8779
all 8780
imp 1126 8695
imp 1166 8782
imp 8781 8783
all 8784
all 8785
* 168 2016
s 8787
= 7 8788
imp 8789 89
all 8790
imp 8791 89
* 1 8788
+ 8793 5
= 2856 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8792 8799
imp 8800 89
= 1473 1024
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 1022 8806
imp 8807 89
imp 8801 8808
imp 1016 8809
all 8810
all 8811
= 558 1072
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 1070 8817
imp 8818 89
imp 8819 8754
imp 1166 8820
imp 8812 8821
all 8822
all 8823
all 8824
* 168 2856
s 8826
= 7 8827
imp 8828 89
all 8829
imp 8830 89
v n15
* 1 8827
+ 8833 5
= 8832 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8831 8839
imp 8840 89
imp 8841 1031
imp 1016 8842
all 8843
all 8844
imp 1173 8777
imp 1166 8846
imp 8845 8847
all 8848
all 8849
all 8850
all 8851
v n16
= 8853 1151
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 1149 8858
imp 8859 89
imp 8860 1031
imp 1016 8861
all 8862
all 8863
= 2856 1024
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 1022 8869
imp 8870 89
imp 1173 8871
imp 1166 8872
imp 8864 8873
all 8874
all 8875
all 8876
all 8877
all 8878
spec 1182 515 1702
spec 8879 567 8880
spec 8852 127 8881
spec 8825 112 8882
spec 8786 1364 8883
spec 8762 17 8884
spec 8733 5 8885
mp 8675 8886 1702
= 419 374
imp 8888 89
all 8889
imp 8890 89
= 224 526
imp 8892 89
all 8893
imp 8894 89
= 224 5
imp 8896 89
all 8897
imp 8898 89
imp 7150 8899
imp 8895 8900
= 1309 17
imp 8902 89
all 8903
imp 8904 89
= 1309 5
imp 8906 89
all 8907
imp 8908 89
imp 108 8909
imp 8905 8910
all 8911
spec 125 168 1702
spec 8912 7165 8913
spec 8901 1364 8914
spec 102 168 1702
mp 8891 8915 8916
mp 3376 8917 1702
mp 8674 8887 8918
mp 321 8919 1702
mp 8514 8670 8920
= 7142 4890
imp 8922 89
all 8923
imp 8924 89
* 526 225
s 8926
= 7 8927
imp 8928 89
all 8929
imp 8930 89
* 1 8927
+ 8932 5
= 567 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8931 8938
imp 8939 89
imp 8940 8548
imp 8925 8941
imp 8699 8942
spec 8762 168 8884
spec 8943 1 8944
mp 8675 8945 1702
mp 3376 8946 1702
mp 394 8947 1702
mp 8499 8921 8948
mp 8409 8484 8949
intro 8950
= 419 2025
imp 8952 89
all 8953
imp 8954 89
= 7142 6
imp 8956 89
all 8957
imp 8958 89
imp 8899 8959
spec 175 168 1702
spec 8960 558 8961
= 113 2025
imp 8963 89
all 8964
imp 8965 89
= 112 1
imp 8967 89
imp 8968 8899
imp 1064 8969
spec 210 17 1702
spec 8970 558 8971
= 419 2026
imp 8973 89
all 8974
imp 8975 89
= 224 6
imp 8977 89
all 8978
imp 8979 89
imp 8980 1064
spec 831 17 1702
spec 8981 558 8982
imp 8959 8899
spec 831 168 1702
spec 8984 599 8985
mp 3376 8986 1702
mp 8976 8983 8987
mp 8966 8972 8988
mp 8394 8989 1702
mp 8955 8962 8990
mp 3338 8951 8991
mp 412 1702 8992
intro 8993
s 1708
+ 8995 1
s 3451
* 8997 225
s 8998
= 8996 8999
imp 9000 89
all 9001
imp 9002 89
* 1 8999
+ 9004 1708
= 567 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9003 9010
imp 9011 89
subst 3184 17 558 1702 3459
+ 5 17
s 9014
+ 9015 1
s 4890
* 9017 225
s 9018
= 9016 9019
imp 9020 89
all 9021
imp 9022 89
* 1 9019
+ 9024 9014
= 567 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9023 9030
imp 9031 89
* 2026 127
s 9033
= 169 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 17
= 225 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
= 2112 9034
imp 9048 89
all 9049
imp 9050 89
+ 9039 567
= 225 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9051 9057
imp 9058 89
* 1859 225
s 9060
= 2567 9061
imp 9062 89
all 9063
imp 9064 89
* 1 9061
+ 9066 515
= 567 9067
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
imp 9065 9072
imp 9073 89
= 7 9061
imp 9075 89
all 9076
imp 9077 89
+ 9066 5
= 567 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9078 9084
imp 9085 89
= 567 1
imp 9086 9087
imp 9074 9088
* 1975 567
s 9090
= 169 9091
imp 9092 89
all 9093
imp 9094 89
* 1 9091
+ 9096 17
= 515 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9095 9102
imp 9103 89
= 7 9091
imp 9105 89
all 9106
imp 9107 89
+ 9096 5
= 515 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9108 9114
imp 9115 89
imp 9116 104
imp 9104 9117
all 9118
= 7 8501
imp 9120 89
all 9121
imp 9122 89
+ 8506 5
= 655 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 9123 9129
imp 9130 89
imp 9131 104
imp 8514 9132
all 9133
all 9134
= 558 314
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 312 9140
imp 9141 89
= 558 326
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 325 9147
imp 9148 89
imp 9149 104
imp 9142 9150
all 9151
all 9152
all 9153
spec 339 127 1702
spec 9154 112 9155
spec 9135 558 9156
spec 9119 225 9157
spec 9089 5 9158
* 2026 515
s 9160
= 2112 9161
imp 9162 89
all 9163
imp 9164 89
* 1 9161
+ 9166 567
= 655 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9165 9172
imp 9173 89
+ 2026 1
= 9175 2066
imp 9176 89
all 9177
imp 9178 89
+ 1859 1
= 9180 4890
imp 9181 89
all 9182
imp 9183 89
* 1859 655
s 9185
= 7 9186
imp 9187 89
all 9188
imp 9189 89
* 1 9186
+ 9191 5
= 558 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9190 9197
imp 9198 89
imp 9199 9086
imp 9184 9200
spec 8473 558 1702
spec 9201 225 9202
= 9175 2026
imp 9204 89
all 9205
imp 9206 89
= 9180 1859
imp 9208 89
all 9209
imp 9210 89
= 9180 5
imp 9212 89
all 9213
imp 9214 89
imp 9215 9215
imp 9211 9216
+ 1975 1
= 9218 17
imp 9219 89
all 9220
imp 9221 89
= 9218 5
imp 9223 89
all 9224
imp 9225 89
imp 108 9226
imp 9222 9227
all 9228
spec 125 599 1702
spec 9229 599 9230
spec 9217 1364 9231
spec 92 599 1702
mp 9207 9232 9233
spec 102 599 1702
mp 9179 9234 9235
mp 9179 9203 9236
mp 9174 9237 1702
mp 9059 9159 9238
* 6 225
s 9240
= 419 9241
imp 9242 89
all 9243
imp 9244 89
* 1 9241
+ 9246 112
= 567 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9245 9252
imp 9253 89
subst 9254 17 558 1702 1702
mp 9047 9239 9255
+ 515 5
s 9257
+ 9258 1
= 9259 9019
imp 9260 89
all 9261
imp 9262 89
+ 9024 9257
= 567 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9263 9269
imp 9270 89
* 2066 127
s 9272
= 7 9273
imp 9274 89
all 9275
imp 9276 89
* 1 9273
+ 9278 5
= 225 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9277 9284
imp 9285 89
= 2737 9273
imp 9287 89
all 9288
imp 9289 89
+ 9278 558
= 225 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9290 9296
imp 9297 89
* 4890 225
s 9299
= 9175 9300
imp 9301 89
all 9302
imp 9303 89
* 1 9300
+ 9305 2025
= 567 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9304 9311
imp 9312 89
= 7 9300
imp 9314 89
all 9315
imp 9316 89
+ 9305 5
= 567 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9317 9323
imp 9324 89
= 558 1
imp 9325 9326
imp 9313 9327
* 4961 567
s 9329
= 169 9330
imp 9331 89
all 9332
imp 9333 89
* 1 9330
+ 9335 17
= 515 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9334 9341
imp 9342 89
= 7 9330
imp 9344 89
all 9345
imp 9346 89
+ 9335 5
= 515 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 9347 9353
imp 9354 89
imp 9355 104
imp 9343 9356
all 9357
spec 9135 599 9156
spec 9358 655 9359
spec 9328 1 9360
* 2066 515
s 9362
= 2737 9363
imp 9364 89
all 9365
imp 9366 89
* 1 9363
+ 9368 558
= 655 9369
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 9367 9374
imp 9375 89
+ 2066 1
= 9377 2066
imp 9378 89
all 9379
imp 9380 89
+ 4890 1
= 9382 4890
imp 9383 89
all 9384
imp 9385 89
* 4890 655
s 9387
= 7 9388
imp 9389 89
all 9390
imp 9391 89
* 1 9388
+ 9393 5
= 558 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9392 9399
imp 9400 89
imp 9401 9325
imp 9386 9402
spec 8473 599 1702
spec 9403 655 9404
spec 92 1364 1702
mp 9381 9405 9406
mp 9376 9407 1702
mp 9298 9361 9408
* 3451 225
s 9410
= 169 9411
imp 9412 89
all 9413
imp 9414 89
* 1 9411
+ 9416 17
= 567 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9415 9422
imp 9423 89
subst 9424 17 558 1702 1702
mp 9286 9409 9425
subst 9271 655 1 9426 1702
subst 9032 225 5 9256 9427
subst 9012 558 17 9013 9428
mp 412 1702 9429
intro 9430
mp 8394 8994 9431
intro 9432
dne 9433
intro 9434
intro 9435
intro 9436
gen 9437
gen 9438
gen 9439
mp 3380 1702 9440
mp 7630 9441 1702
intro 9442
mp 7633 8392 9443
intro 9444
mp 7636 8324 9445
intro 9446
mp 7639 8266 9447
intro 9448
mp 8264 8265 9449
intro 9450
intro 9451
mp 8081 1702 1702
intro 9453
intro 9454
mp 8083 1702 9455
intro 9456
dne 9457
mp 8081 9452 9458
intro 9459
mp 7630 1702 1702
intro 9461
intro 9462
mp 8083 1702 9463
intro 9464
dne 9465
mp 7630 9460 9466
intro 9467
mp 8084 9468 1702
mp 8204 1702 9469
intro 9470
gen 9471
mp 8086 1702 9472
intro 9473
dne 9474
mp 8174 1702 9475
intro 9476
gen 9477
mp 8089 8145 9478
intro 9479
dne 9480
mp 7645 8073 9481
intro 9482
mp 7648 7719 9483
intro 9484
mp 7718 1702 9485
intro 9486
gen 9487
mp 7668 7682 9488
intro 9489
dne 9490
intro 9491
mp 1206 1702 1702
intro 9493
intro 9494
mp 1208 1702 9495
intro 9496
dne 9497
mp 1206 9492 9498
intro 9499
mp 1191 1702 1702
intro 9501
intro 9502
mp 1208 1702 9503
intro 9504
dne 9505
mp 1191 9500 9506
intro 9507
mp 1209 1702 1702
intro 9509
intro 9510
mp 1211 1702 9511
intro 9512
dne 9513
mp 1209 9508 9514
intro 9515
mp 373 1702 1702
intro 9517
intro 9518
mp 1211 1702 9519
intro 9520
dne 9521
mp 373 9516 9522
intro 9523
mp 1212 1702 1702
intro 9525
intro 9526
mp 1214 1702 9527
intro 9528
dne 9529
mp 1212 9524 9530
intro 9531
mp 356 1702 1702
intro 9533
intro 9534
mp 1214 1702 9535
intro 9536
dne 9537
mp 356 9532 9538
intro 9539
mp 1215 9540 1702
mp 7651 1702 9541
intro 9542
gen 9543
mp 1217 1702 9544
intro 9545
dne 9546
mp 7617 1702 9547
intro 9548
gen 9549
mp 1220 1702 9550
intro 9551
dne 9552
intro 9553
gen 9554
gen 9555
mp 1273 7584 9556
intro 9557
imp 9131 89
all 9559
imp 1158 89
all 9561
imp 9562 89
= 2025 285
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 283 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
all 9573
spec 513 567 1702
spec 9574 225 9575
spec 9563 5 9576
= 7 904
imp 9578 89
all 9579
imp 9580 89
+ 7817 5
= 567 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9581 9587
imp 9588 89
= 169 7878
imp 9590 89
all 9591
imp 9592 89
+ 7883 17
= 515 9594
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9593 9599
imp 9600 89
= 7 7878
imp 9602 89
all 9603
imp 9604 89
+ 7883 5
= 515 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9605 9611
imp 9612 89
imp 9613 104
imp 9601 9614
= 7 7932
imp 9616 89
all 9617
imp 9618 89
+ 7937 5
= 655 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 104
imp 7945 9628
all 9629
= 7 7981
imp 9631 89
all 9632
imp 9633 89
+ 7986 5
= 558 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9634 9640
imp 9641 89
imp 9642 104
imp 7994 9643
all 9644
all 9645
= 2025 314
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 312 9651
imp 9652 89
= 2025 326
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 325 9658
imp 9659 89
imp 9660 104
imp 9653 9661
all 9662
all 9663
all 9664
spec 339 225 1702
spec 9665 127 9666
spec 9646 17 9667
spec 9630 1 9668
spec 9615 5 9669
= 419 127
imp 9671 89
all 9672
imp 9673 89
= 224 225
imp 9675 89
all 9676
imp 9677 89
imp 8730 9613
imp 9678 9679
imp 8470 1126
imp 1111 9681
all 9682
spec 9683 17 1702
spec 9680 1 9684
mp 9674 9685 1702
mp 9131 9686 1702
mp 9589 9670 9687
mp 7825 9688 1702
subst 8730 1 5 9689 1702
mp 8514 1702 9690
intro 9691
gen 9692
mp 9560 9577 9693
intro 9694
dne 9695
intro 9696
intro 9697
intro 9698
gen 9699
gen 9700
gen 9701
gen 9702
gen 9703
gen 9704
gen 9705
mp 1183 9558 9706
intro 9707
imp 888 847
imp 808 9709
all 9710
+ 225 17
+ 9712 1
= 9713 5
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9711 9718
imp 9719 89
imp 9720 89
imp 808 9721
imp 9722 89
imp 9723 89
all 9724
+ 5567 1
= 9726 5
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 850 9731
imp 9732 89
imp 9733 89
imp 808 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
spec 860 113 1702
spec 9739 5 9740
= 169 515
imp 9742 89
all 9743
imp 9744 89
imp 9745 8106
all 9746
all 9747
imp 9748 89
imp 678 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 1126 1079
imp 1111 9758
all 9759
all 9760
imp 9761 89
all 9762
= 1691 5
imp 9764 89
all 9765
imp 9766 89
= 8 225
imp 9768 89
all 9769
imp 9770 89
imp 9771 847
imp 808 9772
all 9773
= 1697 5
imp 9775 89
all 9776
imp 9777 89
imp 1158 1079
imp 9745 9779
all 9780
all 9781
imp 9782 89
all 9783
imp 9784 89
imp 9778 9785
imp 9774 9786
imp 808 9787
= 5610 5
imp 9789 89
all 9790
imp 9791 89
imp 8470 1079
imp 1016 9793
all 9794
all 9795
imp 9796 89
all 9797
imp 9798 89
imp 9792 9799
imp 850 9800
imp 808 9801
all 9802
= 5673 5
imp 9804 89
all 9805
imp 9806 89
imp 8808 1079
imp 1016 9808
all 9809
all 9810
imp 9811 89
all 9812
imp 9813 89
imp 9807 9814
imp 850 9815
imp 808 9816
all 9817
all 9818
spec 1092 127 1702
spec 9819 112 9820
spec 9803 17 9821
spec 9788 1 9822
mp 808 9823 1702
mp 9711 9824 1702
= 1691 9712
imp 9826 89
all 9827
imp 9828 89
= 1697 5567
imp 9830 89
all 9831
imp 9832 89
imp 9730 9778
imp 9833 9834
= 5610 17
imp 9836 89
all 9837
imp 9838 89
imp 108 9792
imp 9839 9840
all 9841
spec 125 127 1702
spec 9842 1721 9843
spec 9835 1 9844
= 1721 1721
spec 9827 5 1702
refl 1721
law 9848
mp 9846 9847 9849
intro 9850
mp 9829 9845 9851
mp 9717 9852 1702
mp 9767 9825 9853
= 169 655
imp 9855 89
all 9856
imp 9857 89
imp 8470 292
imp 9858 9859
all 9860
all 9861
imp 9862 89
imp 1321 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
* 226 112
s 9872
= 224 9873
imp 9874 89
all 9875
imp 9876 89
* 1 9873
+ 9878 127
= 5 9879
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
imp 9877 9884
imp 9885 89
= 7 901
imp 9887 89
all 9888
imp 9889 89
* 1 901
+ 9891 5
= 127 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 9890 9897
imp 9898 89
= 112 9892
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9890 9904
imp 9905 89
imp 9899 9906
imp 9745 9907
all 9908
all 9909
imp 9910 89
imp 9886 9911
imp 9912 89
imp 9913 89
all 9914
imp 9771 936
imp 808 9916
all 9917
= 8 567
imp 9919 89
all 9920
imp 9921 89
imp 9922 1002
imp 808 9923
all 9924
* 568 127
s 9926
= 169 9927
imp 9928 89
all 9929
imp 9930 89
* 1 9927
+ 9932 17
= 5 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9931 9938
imp 9939 89
= 225 1024
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 1022 9945
imp 9946 89
imp 9947 1038
imp 9858 9948
all 9949
all 9950
imp 9951 89
imp 9940 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 843 9957
imp 9925 9958
imp 998 9959
imp 843 892
imp 808 9961
all 9962
= 5 7818
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 7816 9968
imp 9969 89
= 567 1119
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 1117 9975
imp 9976 89
= 112 1119
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 1117 9982
imp 9983 89
imp 9977 9984
imp 1016 9985
all 9986
all 9987
imp 9988 89
imp 9970 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 888 9994
imp 9963 9995
imp 884 9996
all 9997
spec 1054 1 1702
spec 1053 5 9999
spec 9998 112 10000
spec 9960 17 10001
mp 804 10002 1702
mp 9918 10003 1702
= 9726 17
imp 10005 89
all 10006
imp 10007 89
= 113 5567
imp 10009 89
all 10010
imp 10011 89
= 128 5572
imp 10013 89
all 10014
imp 10015 89
+ 5572 1
= 10017 5
imp 10018 89
all 10019
imp 10020 89
imp 10021 1064
imp 10016 10022
= 1691 17
imp 10024 89
all 10025
imp 10026 89
imp 108 9767
imp 10027 10028
all 10029
spec 125 17 1702
spec 10030 9712 10031
spec 10023 5 10032
+ 17 225
= 10034 9712
spec 10010 225 1702
spec 3608 225 3609
mp 10035 10036 10037
intro 10038
mp 10012 10033 10039
mp 10008 10040 1702
mp 117 10004 10041
= 169 558
imp 10043 89
all 10044
imp 10045 89
imp 8695 292
imp 10046 10047
all 10048
all 10049
imp 10050 89
imp 4820 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
spec 10057 1 1702
imp 1158 9906
imp 9745 10061
all 10062
all 10063
imp 10064 89
imp 9886 10065
imp 10066 89
spec 9866 17 1702
mp 9886 1702 1702
= 419 655
imp 10070 89
all 10071
imp 10072 89
* 246 567
s 10074
= 7 10075
imp 10076 89
all 10077
imp 10078 89
* 1 10075
+ 10080 5
= 225 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10079 10086
imp 10087 89
= 127 10081
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10079 10093
imp 10094 89
imp 10088 10095
imp 10073 10096
= 225 1119
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 1117 10102
imp 10103 89
imp 9977 10104
imp 10046 10105
all 10106
spec 10107 5 1702
spec 10097 1 10108
mp 9745 10109 1702
* 246 558
s 10111
= 7 10112
imp 10113 89
all 10114
imp 10115 89
* 1 10112
+ 10117 5
= 2025 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 10116 10123
imp 10124 89
imp 10125 10088
imp 10073 10126
imp 8695 9977
imp 10046 10128
all 10129
spec 10130 5 1702
spec 10127 1 10131
mp 9745 10132 1702
mp 1158 10133 1702
mp 9899 10110 10134
intro 10135
intro 10136
gen 10137
gen 10138
mp 10064 10069 10139
intro 10140
mp 10067 10068 10141
intro 10142
mp 9868 10060 10143
intro 10144
intro 10145
mp 9910 1702 1702
intro 10147
intro 10148
mp 9912 1702 10149
intro 10150
dne 10151
mp 9910 10146 10152
intro 10153
intro 10069
intro 10155
mp 9912 1702 10156
intro 10157
dne 10158
mp 9886 10154 10159
intro 10160
mp 9913 10161 1702
mp 10059 1702 10162
intro 10163
gen 10164
mp 9915 10042 10165
intro 10166
dne 10167
mp 9871 1702 10168
intro 10169
gen 10170
mp 9763 9854 10171
intro 10172
dne 10173
intro 10174
mp 9717 1702 1702
intro 10176
intro 10177
mp 9719 1702 10178
intro 10179
dne 10180
mp 9717 10175 10181
intro 10182
mp 9711 1702 1702
intro 10184
intro 10185
mp 9719 1702 10186
intro 10187
dne 10188
mp 9711 10183 10189
intro 10190
mp 9720 1702 1702
intro 10192
intro 10193
mp 9722 1702 10194
intro 10195
dne 10196
mp 9720 10191 10197
intro 10198
mp 808 1702 1702
intro 10200
intro 10201
mp 9722 1702 10202
intro 10203
dne 10204
mp 808 10199 10205
intro 10206
mp 9723 10207 1702
mp 9757 1702 10208
intro 10209
gen 10210
mp 9725 9741 10211
intro 10212
dne 10213
gen 10214
gen 10215
gen 10216
gen 10217
mp 1143 9708 10218
intro 10219
= 169 127
imp 10221 89
all 10222
imp 10223 89
imp 1126 9906
imp 10224 10225
all 10226
all 10227
imp 10228 89
all 10229
imp 10230 89
imp 843 10231
all 10232
= 25 17
imp 10234 89
all 10235
imp 10236 89
spec 10232 5 1702
spec 92 5 1702
mp 10237 10238 10239
intro 10240
= 169 223
imp 10242 89
all 10243
imp 10244 89
imp 10245 10225
all 10246
all 10247
imp 10248 89
all 10249
imp 10250 89
imp 943 10251
imp 10232 10252
all 10253
= 2 17
imp 10255 89
all 10256
imp 10257 89
= 169 0
imp 10259 89
all 10260
imp 10261 89
imp 10262 1080
all 10263
all 10264
imp 10265 89
all 10266
imp 10267 89
imp 10258 10268
ind 10232
= 567 9892
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 9890 10275
imp 10276 89
= 0 285
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 283 10282
imp 10283 89
imp 10277 10284
imp 10262 10285
all 10286
all 10287
spec 10266 0 1702
= 169 17
imp 10290 89
all 10291
imp 10292 89
spec 181 5 1702
= 419 0
imp 10295 89
all 10296
imp 10297 89
= 419 5
imp 10299 89
all 10300
imp 10301 89
imp 97 10302
imp 10298 10303
= 224 17
imp 10305 89
all 10306
imp 10307 89
imp 108 8899
imp 10308 10309
all 10310
spec 125 6 1702
spec 10311 0 10312
spec 10304 5 10313
mp 10262 10314 1702
spec 97 5 1702
mp 10258 10315 10316
mp 10293 10294 10317
intro 10318
dne 10319
intro 10320
intro 10321
gen 10322
gen 10323
mp 10288 10289 10324
intro 10325
intro 10326
mp 10269 10270 10327
mp 843 1702 1702
= 169 226
imp 10330 89
all 10331
imp 10332 89
imp 1158 1038
imp 10333 10334
all 10335
all 10336
imp 10337 89
all 10338
imp 10339 89
= 515 10081
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 10079 10345
imp 10346 89
imp 10347 89
all 10348
imp 1126 89
all 10350
imp 10351 89
= 558 285
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 283 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
all 10362
spec 513 225 1702
spec 10363 127 10364
spec 10352 5 10365
= 169 568
imp 10367 89
all 10368
imp 10369 89
imp 8470 9984
imp 10370 10371
all 10372
all 10373
imp 10374 89
all 10375
imp 10376 89
= 169 8705
imp 10378 89
all 10379
imp 10380 89
+ 8710 17
= 5 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10381 10387
imp 10388 89
imp 10104 9984
imp 1111 10390
all 10391
all 10392
imp 10393 89
imp 10389 10394
imp 10395 89
imp 10396 89
all 10397
= 341 225
imp 10399 89
all 10400
imp 10401 89
= 59 567
imp 10403 89
all 10404
imp 10405 89
imp 9771 10406
imp 808 10407
all 10408
* 226 567
s 10410
= 169 10411
imp 10412 89
all 10413
imp 10414 89
* 1 10411
+ 10416 17
= 5 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10415 10422
imp 10423 89
= 567 1151
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 1149 10429
imp 10430 89
= 112 1151
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 1149 10436
imp 10437 89
imp 10431 10438
imp 9745 10439
all 10440
all 10441
imp 10442 89
imp 10424 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 9771 10448
imp 10409 10449
imp 10402 10450
= 341 567
imp 10452 89
all 10453
imp 10454 89
= 59 515
imp 10456 89
all 10457
imp 10458 89
imp 843 10459
imp 808 10460
all 10461
= 5 8507
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 8505 10467
imp 10468 89
= 515 8463
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 8461 10474
imp 10475 89
= 112 8463
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 8461 10481
imp 10482 89
imp 10476 10483
imp 1016 10484
all 10485
all 10486
imp 10487 89
imp 10469 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 9922 10493
imp 10462 10494
imp 10455 10495
all 10496
= 655 1024
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 1022 10502
imp 10503 89
imp 10504 1038
imp 1016 10505
all 10506
all 10507
imp 10508 89
imp 1012 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 843 10514
imp 1005 10515
imp 998 10516
all 10517
all 10518
spec 1054 5 1702
spec 10519 112 10520
spec 10497 17 10521
spec 10451 1 10522
mp 884 10523 1702
= 8 515
imp 10525 89
all 10526
imp 10527 89
imp 10528 10406
imp 808 10529
spec 10530 1 1702
mp 808 10531 1702
= 128 567
imp 10533 89
all 10534
imp 10535 89
= 25 225
imp 10537 89
all 10538
imp 10539 89
imp 9767 108
imp 10540 10541
spec 125 1 1702
spec 124 112 10543
spec 10542 225 10544
mp 888 10545 1702
mp 10536 10546 1702
mp 9922 10532 10547
intro 10548
intro 10549
gen 10550
mp 895 10524 10551
= 5610 127
imp 10553 89
all 10554
imp 10555 89
= 25 655
imp 10557 89
all 10558
imp 10559 89
imp 9807 108
imp 10560 10561
spec 124 567 10543
spec 10562 112 10563
* 223 515
s 10565
= 7 10566
imp 10567 89
all 10568
imp 10569 89
* 1 10566
+ 10571 5
= 655 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10570 10577
imp 10578 89
= 8 655
imp 10580 89
all 10581
imp 10582 89
imp 10579 10583
= 8 558
imp 10585 89
all 10586
imp 10587 89
imp 1158 10588
all 10589
= 8 2025
imp 10591 89
all 10592
imp 10593 89
imp 9570 10594
all 10595
all 10596
spec 1059 567 1702
spec 10597 225 10598
spec 10590 17 10599
spec 10584 1 10600
mp 10347 10601 1702
mp 10528 10564 10602
mp 10556 10603 1702
mp 888 10552 10604
= 169 516
imp 10606 89
all 10607
imp 10608 89
imp 8695 10438
imp 10609 10610
all 10611
all 10612
imp 10613 89
all 10614
imp 10615 89
spec 10614 1 1702
= 5 225
imp 10618 89
= 419 515
imp 10620 89
all 10621
imp 10622 89
= 567 9635
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 9634 10628
imp 10629 89
= 127 9635
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 9634 10635
imp 10636 89
imp 10630 10637
imp 10623 10638
= 225 8463
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 8461 10644
imp 10645 89
imp 10476 10646
imp 9858 10647
all 10648
spec 10649 5 1702
spec 10639 1 10650
mp 1111 10651 1702
= 7 8618
imp 10653 89
all 10654
imp 10655 89
+ 8623 5
= 1473 10657
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 10656 10662
imp 10663 89
imp 10664 10630
imp 10623 10665
imp 8754 10476
imp 9858 10667
all 10668
spec 10669 5 1702
spec 10666 1 10670
mp 1111 10671 1702
mp 8470 10672 1702
mp 10104 10652 10673
intro 10674
= 25 567
imp 10676 89
all 10677
imp 10678 89
imp 2299 89
imp 10680 10302
imp 121 10681
spec 210 5 1702
spec 10682 225 10683
= 419 6
imp 10685 89
all 10686
imp 10687 89
imp 10688 121
spec 831 5 1702
spec 10689 225 10690
mp 10370 10691 1702
mp 10679 10684 10692
mp 10619 10693 1702
mp 1111 10675 10694
mp 9984 1702 10695
intro 10696
* 6 655
s 10698
= 169 10699
imp 10700 89
all 10701
imp 10702 89
* 1 10699
+ 10704 17
= 127 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10703 10710
imp 10711 89
subst 2244 5 225 1702 2338
* 568 558
s 10714
= 7 10715
imp 10716 89
all 10717
imp 10718 89
* 1 10715
+ 10720 5
= 2025 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10719 10726
imp 10727 89
* 516 655
s 10729
= 7 10730
imp 10731 89
all 10732
imp 10733 89
* 1 10730
+ 10735 5
= 127 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 10734 10741
imp 10742 89
= 224 10715
imp 10744 89
all 10745
imp 10746 89
+ 10720 127
= 2025 10748
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
imp 10747 10753
imp 10754 89
* 516 2025
s 10756
= 1309 10757
imp 10758 89
all 10759
imp 10760 89
* 1 10757
+ 10762 225
= 1473 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10761 10768
imp 10769 89
= 7 10757
imp 10771 89
all 10772
imp 10773 89
+ 10762 5
= 1473 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10774 10780
imp 10781 89
= 127 1
imp 10782 10783
imp 10770 10784
* 725 1473
s 10786
= 169 10787
imp 10788 89
all 10789
imp 10790 89
* 1 10787
+ 10792 17
= 1936 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10791 10798
imp 10799 89
= 7 10787
imp 10801 89
all 10802
imp 10803 89
+ 10792 5
= 1936 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10804 10810
imp 10811 89
imp 10812 104
imp 10800 10813
all 10814
* 246 1936
s 10816
= 169 10817
imp 10818 89
all 10819
imp 10820 89
* 1 10817
+ 10822 17
= 2016 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 10821 10828
imp 10829 89
= 7 10817
imp 10831 89
all 10832
imp 10833 89
+ 10822 5
= 2016 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10834 10840
imp 10841 89
imp 10842 104
imp 10830 10843
all 10844
all 10845
= 2856 314
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 312 10851
imp 10852 89
= 2856 326
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 325 10858
imp 10859 89
imp 10860 104
imp 10853 10861
all 10862
all 10863
all 10864
spec 339 558 1702
spec 10865 655 10866
spec 10846 225 10867
spec 10815 112 10868
spec 10785 1 10869
mp 10755 10870 1702
mp 10728 10871 1702
subst 10743 112 1 10872 1702
intro 10873
* 6 2025
s 10875
= 169 10876
imp 10877 89
all 10878
imp 10879 89
* 1 10876
+ 10881 17
= 1473 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
= 1 567
refl 225
law 10891
subst 10890 225 5 10713 10892
subst 10889 5 225 10893 1702
mp 10728 10874 10894
subst 10712 225 5 10713 10895
mp 9984 1702 10896
intro 10897
mp 10619 10697 10898
intro 10899
dne 10900
intro 10901
intro 10902
gen 10903
gen 10904
mp 10374 10617 10905
intro 10906
intro 10907
mp 10393 1702 1702
intro 10909
intro 10910
mp 10395 1702 10911
intro 10912
dne 10913
mp 10393 10908 10914
intro 10915
mp 10389 1702 1702
intro 10917
intro 10918
mp 10395 1702 10919
intro 10920
dne 10921
mp 10389 10916 10922
intro 10923
mp 10396 10924 1702
mp 10616 1702 10925
intro 10926
gen 10927
mp 10398 10605 10928
intro 10929
dne 10930
mp 10377 1702 10931
intro 10932
gen 10933
mp 10349 10366 10934
intro 10935
dne 10936
mp 10340 1702 10937
intro 10938
gen 10939
mp 10230 10329 10940
intro 10941
dne 10942
intro 10943
= 25 168
imp 10945 89
all 10946
imp 10947 89
imp 186 108
imp 10948 10949
spec 124 193 10543
spec 10950 17 10951
spec 102 1 1702
mp 102 10952 10953
mp 943 10954 1702
mp 843 10944 10955
intro 10956
intro 10957
gen 10958
mp 10254 10328 10959
mp 10233 10241 10960
intro 10961
intro 10962
intro 10963
gen 10964
gen 10965
gen 10966
gen 10967
mp 1093 10220 10968
intro 10969
mp 289 1702 1702
intro 10971
intro 10972
mp 291 1702 10973
intro 10974
dne 10975
+ 5 284
= 10977 127
spec 10538 284 1702
* 5 308
+ 17 10980
= 10981 1
= 1 225
refl 127
law 10984
subst 10983 127 285 1702 10985
= 25 42
spec 15 5 1702
spec 10987 284 10988
subst 10982 285 127 10986 10989
mp 10978 10979 10990
intro 10991
mp 10540 1702 10992
intro 10993
gen 10994
mp 288 10976 10995
intro 10996
dne 10997
intro 10998
gen 10999
gen 11000
gen 11001
gen 11002
mp 1060 10970 11003
intro 11004
= 7 127
imp 11006 89
all 11007
imp 11008 89
* 9241 1
* 8705 17
s 11011
= 11010 11012
imp 11013 89
all 11014
imp 11015 89
imp 11009 11016
all 11017
imp 11018 89
all 11019
imp 204 892
imp 808 11021
all 11022
* 6 567
s 11024
* 11025 1
* 10075 17
s 11027
= 11026 11028
imp 11029 89
all 11030
imp 11031 89
imp 943 11032
all 11033
imp 11034 89
all 11035
imp 11036 89
imp 11023 11037
imp 884 11038
spec 960 17 1702
spec 11039 5 11040
mp 998 11041 1702
mp 1005 11042 1702
= 419 8705
imp 11044 89
all 11045
imp 11046 89
+ 8710 112
= 5 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
imp 1126 9984
imp 1111 11056
all 11057
all 11058
imp 11059 89
imp 11055 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
* 308 5
s 11066
* 307 225
+ 11068 17
* 11067 11069
+ 225 11070
= 11071 314
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 312 11076
imp 11077 89
* 10411 112
s 11079
* 10410 515
+ 11081 127
* 11080 11082
+ 515 11083
= 11084 1024
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 1022 11089
imp 11090 89
imp 1031 11091
imp 1016 11092
all 11093
all 11094
imp 11095 89
imp 11078 11096
imp 11097 89
s 293
* 278 127
+ 11100 5
* 11099 11101
+ 127 11102
spec 11063 11103 1702
= 25 307
imp 11105 89
all 11106
imp 11107 89
imp 121 10688
spec 175 5 1702
spec 11109 278 11110
= 128 307
imp 11112 89
all 11113
imp 11114 89
= 25 127
imp 11116 89
all 11117
imp 11118 89
= 113 225
imp 11120 89
all 11121
imp 11122 89
imp 9767 121
imp 11123 11124
spec 1855 112 1856
spec 11125 278 11126
mp 11119 11127 1702
+ 8267 1
= 11129 307
imp 11130 89
all 11131
imp 11132 89
= 128 8267
imp 11134 89
all 11135
imp 11136 89
= 1691 8290
imp 11138 89
all 11139
imp 11140 89
+ 8290 1
= 11142 5
imp 11143 89
all 11144
imp 11145 89
imp 11146 9767
imp 11141 11147
= 1697 17
imp 11149 89
all 11150
imp 11151 89
imp 108 9778
imp 11152 11153
all 11154
spec 125 112 1702
spec 11155 2189 11156
spec 11148 278 11157
= 112 2189
imp 10783 9767
spec 110 112 1702
spec 11160 2189 11161
= 1 8267
spec 56 112 1702
refl 2189
law 11165
subst 11163 2189 112 11164 11166
mp 11159 11162 11167
mp 11137 11158 11168
= 128 127
imp 11170 89
all 11171
imp 11172 89
= 341 223
imp 11174 89
all 11175
imp 11176 89
= 11142 231
imp 11178 89
all 11179
imp 11180 89
imp 9767 11181
imp 11177 11182
= 341 226
imp 11184 89
all 11185
imp 11186 89
+ 2187 1
= 11188 664
imp 11189 89
all 11190
imp 11191 89
imp 108 11192
imp 11187 11193
all 11194
= 11188 148
imp 11196 89
all 11197
imp 11198 89
imp 108 11199
imp 998 11200
all 11201
all 11202
spec 157 51 1702
spec 11203 168 11204
spec 11195 112 11205
spec 11183 112 11206
mp 7141 11207 7170
spec 92 112 1702
mp 11173 11208 11209
mp 11133 11169 11210
mp 11115 11128 11211
mp 11108 11111 11212
mp 312 1702 11213
* 1 11101
+ 11215 127
* 11216 279
+ 11217 5
= 11103 11218
spec 11073 11216 1702
s 975
* 11221 11069
+ 225 11222
* 1 11069
+ 11224 225
* 11225 308
+ 11226 17
= 11223 11227
* 8705 1
s 11229
* 8704 567
+ 11231 5
* 11230 11232
+ 567 11233
* 1 11232
+ 11235 567
* 11236 8705
+ 11237 5
= 11234 11238
all 11239
* 10411 1
s 11241
* 10410 17
+ 11243 5
* 11242 11244
+ 17 11245
* 1 11244
+ 11247 17
* 11248 10411
+ 11249 5
= 11246 11250
all 11251
all 11252
spec 973 278 1702
spec 11253 127 11254
spec 11240 5 11255
spec 11228 1 11256
mp 11219 11220 11257
intro 11258
mp 11075 11214 11259
intro 11260
mp 11078 1702 11261
* 1018 1
= 11263 11083
imp 11264 89
all 11265
imp 11266 89
* 8501 1
= 11268 5
imp 11269 89
all 11270
imp 11271 89
+ 655 5
= 11273 8507
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 8505 11278
imp 11279 89
imp 11272 11280
imp 8514 11281
+ 11231 112
* 11012 11283
= 169 8520
imp 11285 89
all 11286
imp 11287 89
+ 8525 17
= 558 11289
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
imp 11288 11294
imp 11295 89
* 8520 1
= 11297 5
imp 11298 89
all 11299
imp 11300 89
+ 558 5
= 11302 11289
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11288 11307
imp 11308 89
imp 11301 11309
imp 11296 11310
all 11311
= 169 10112
imp 11313 89
all 11314
imp 11315 89
+ 10117 17
= 2025 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11316 11322
imp 11323 89
* 10112 1
= 11325 5
imp 11326 89
all 11327
imp 11328 89
+ 2025 5
= 11330 11317
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11316 11335
imp 11336 89
imp 11329 11337
imp 11324 11338
all 11339
all 11340
= 1473 314
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 312 11346
imp 11347 89
+ 1473 5
= 11349 314
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 312 11354
imp 11355 89
imp 979 11356
imp 11348 11357
all 11358
all 11359
all 11360
spec 993 567 1702
spec 11361 225 11362
spec 11341 5 11363
spec 11312 1 11364
spec 11282 11284 11365
mp 1031 11366 1702
= 11263 11080
imp 11368 89
all 11369
imp 11370 89
* 568 515
s 11372
* 11373 127
s 11374
= 11268 11375
imp 11376 89
all 11377
imp 11378 89
* 11375 5
= 11268 11380
imp 11381 89
all 11382
imp 11383 89
imp 11379 11384
= 11297 17
imp 11386 89
all 11387
imp 11388 89
= 11297 69
imp 11390 89
all 11391
imp 11392 89
imp 11389 11393
all 11394
spec 828 9241 1702
spec 11395 11012 11396
spec 11385 11283 11397
= 7 567
imp 11399 89
all 11400
imp 11401 89
* 6 515
s 11403
* 11404 1
= 11405 11375
imp 11406 89
all 11407
imp 11408 89
imp 11402 11409
spec 11410 5 1702
mp 1016 11411 1702
mp 11371 11398 11412
mp 11267 11367 11413
intro 11414
intro 11415
gen 11416
gen 11417
mp 11095 11262 11418
intro 11419
mp 11098 11104 11420
intro 11421
mp 11065 1702 11422
intro 11423
gen 11424
mp 11020 11043 11425
intro 11426
dne 11427
intro 11428
intro 11429
intro 11430
gen 11431
gen 11432
gen 11433
gen 11434
mp 1055 11005 11435
intro 11436
mp 312 1702 1702
intro 11438
intro 11439
mp 320 1702 11440
intro 11441
dne 11442
mp 312 1702 11443
mp 318 1702 1702
intro 11445
intro 11446
mp 320 1702 11447
intro 11448
dne 11449
+ 567 17
= 11451 11048
imp 11452 89
all 11453
imp 11454 89
= 11229 17
imp 11456 89
all 11457
+ 10416 127
= 3044 11459
imp 11460 89
all 11461
imp 11462 89
* 8 8705
+ 11464 112
= 11451 11465
spec 11461 8 1702
* 18 10411
+ 11468 127
= 1777 11469
* 5 8705
+ 11471 112
= 1 515
refl 567
law 11474
subst 11473 567 11472 1702 11475
* 17 10411
+ 11477 127
+ 11478 1
= 11479 11469
* 10411 5
= 1 11481
refl 11229
law 11483
subst 11482 11229 17 1702 11484
subst 3184 17 11229 11485 3459
+ 11478 11481
= 11487 1
* 1 2368
* 5 2368
+ 5826 112
+ 11490 11491
+ 5 11492
+ 5812 11493
+ 11489 11494
+ 1 11495
= 1 11469
= 11469 1
+ 11490 5826
+ 5 11499
+ 5812 11500
+ 11489 11501
+ 1 11502
+ 11503 112
* 225 567
* 5 11505
* 17 11505
* 17 567
+ 11507 11508
+ 17 11509
+ 5823 11510
+ 11506 11511
+ 5 11512
+ 11513 127
= 11514 1
+ 11502 112
+ 1 11516
+ 11512 127
+ 5 11518
= 11519 8
= 11518 1
+ 11501 112
+ 11489 11522
+ 11511 127
+ 11506 11524
+ 11506 1
= 11525 11526
= 11524 1
+ 11500 112
+ 5812 11529
+ 11510 127
+ 5823 11531
= 11532 5836
= 11531 1
+ 11499 112
+ 5 11535
+ 11509 127
+ 17 11537
= 11538 25
+ 11509 1
+ 11508 1
+ 11507 11541
= 11540 11542
* 567 515
* 112 11544
+ 11545 5
+ 11546 1
+ 11545 8
= 11547 11548
all 11549
spec 23 11490 1702
spec 11550 5826 11551
spec 11543 112 11552
refl 11536
law 11554
subst 11539 11535 11492 11553 11555
+ 11510 1
+ 17 11540
= 11557 11558
= 159 6082
all 11560
spec 23 5 1702
spec 11561 11499 11562
spec 11559 112 11563
subst 11534 11536 11493 11556 11564
refl 11530
law 11566
subst 11533 11529 11493 11565 11567
+ 11511 1
+ 5823 11557
= 11569 11570
spec 5875 11500 5876
spec 11571 112 11572
subst 11528 11530 11494 11568 11573
refl 11523
law 11575
subst 11527 11522 11494 11574 11576
+ 11512 1
+ 11506 11569
= 11578 11579
* 17 11544
+ 11581 5
+ 11582 1
+ 11581 8
= 11583 11584
all 11585
spec 23 11489 1702
spec 11586 11501 11587
spec 11580 112 11588
subst 11521 11523 11495 11577 11589
refl 11517
law 11591
subst 11520 11516 11495 11590 11592
+ 11513 1
+ 5 11578
= 11594 11595
spec 23 1 1702
spec 22 11502 11597
spec 11596 112 11598
subst 11515 11517 11496 11593 11599
= 11469 1802
= 11468 1
+ 2368 225
+ 51 11603
* 13 11604
+ 11505 567
+ 51 11606
* 9014 11607
= 11608 1
+ 11489 5812
+ 1 11610
+ 11611 11500
+ 11506 5823
+ 5 11613
+ 11614 11510
= 11615 1
+ 11610 11500
+ 1 11617
+ 11613 11510
+ 5 11619
= 11620 8
+ 11613 1
+ 11506 5836
= 11622 11623
spec 11586 5812 11587
spec 11624 11500 11625
refl 11618
law 11627
subst 11621 11617 11502 11626 11628
+ 11614 1
+ 5 11622
= 11630 11631
spec 22 11610 11597
spec 11632 11500 11633
subst 11616 11618 11503 11629 11634
* 1 11604
* 5 11604
+ 11636 11637
* 5 11607
* 17 11607
+ 11639 11640
= 11641 1
+ 11611 11637
+ 11614 11640
= 11644 11630
= 11640 1
* 5 51
* 5 11603
+ 11647 11648
* 17 11606
+ 4554 11650
= 11651 1
+ 5 11648
+ 17 11650
= 11654 25
+ 11505 1
* 17 11656
+ 11507 70
= 11657 11658
* 112 8
+ 148 817
= 11660 11661
all 11662
spec 74 5 1702
spec 11663 2368 11664
spec 11659 225 11665
refl 11653
law 11667
subst 11655 11648 11499 11666 11668
+ 1 11650
= 11651 11670
spec 53 5 1702
refl 11649
law 11673
subst 11671 11647 5 11672 11674
subst 11652 11653 11500 11669 11675
* 17 341
+ 4554 70
= 11677 11678
spec 11663 51 11664
spec 11679 11603 11680
subst 11646 11649 11500 11676 11681
refl 11643
law 11683
subst 11645 11637 11500 11682 11684
+ 1 11640
= 11641 11686
= 11639 1
* 1 11603
+ 52 11689
* 5 11606
+ 11647 11691
= 11692 1
+ 1 11689
+ 5 11691
= 11695 8
* 5 11656
+ 11506 59
= 11697 11698
spec 74 1 1702
spec 73 2368 11700
spec 11699 225 11701
refl 11694
law 11703
subst 11696 11689 11610 11702 11704
+ 1 11691
= 11692 11706
spec 53 1 1702
refl 11690
law 11709
subst 11707 52 1 11708 11710
subst 11693 11694 11611 11705 11711
* 5 341
+ 11647 59
= 11713 11714
spec 73 51 11700
spec 11715 11603 11716
subst 11688 11690 11611 11712 11717
refl 11638
law 11719
subst 11687 11636 11611 11718 11720
subst 11642 11643 11612 11685 11721
* 9014 1
+ 59 70
= 11723 11724
spec 80 1 1702
spec 79 5 11726
spec 11725 11604 11727
subst 11609 11638 11612 11722 11728
subst 11609 11612 11503 11635 11729
* 13 8705
* 9014 10411
= 11732 11723
= 10411 1
+ 11603 51
+ 11606 51
= 11736 1
+ 2368 2146
+ 11505 341
+ 51 11656
= 11739 11740
+ 11544 8
+ 11544 1
+ 5 11743
= 11742 11744
all 11745
spec 34 2368 1702
spec 11746 51 11747
spec 11741 225 11748
+ 2368 2143
+ 11505 2144
= 11751 11656
refl 11750
law 11753
subst 11752 2143 2146 2152 11754
+ 11606 1
+ 11505 1697
= 11756 11757
+ 11544 5
+ 11759 1
= 11760 11742
all 11761
spec 23 2368 1702
spec 11762 225 11763
spec 11758 51 11764
subst 11737 11750 11738 11755 11765
subst 11737 11738 11604 11749 11766
s 11603
= 1 11736
+ 11603 0
s 11770
+ 11606 0
s 11772
= 11773 193
add0 11603
law 11775
refl 11771
law 11777
subst 11774 11770 11603 11776 11778
addS 11603 0
law 11780
subst 11737 11771 11768 11779 11781
refl 11735
law 11783
subst 11769 11735 11768 11782 11784
= 10411 193
= 10410 1
* 4581 225
* 2146 567
= 11789 1
+ 225 2368
spec 2150 2368 2151
+ 8290 2368
* 51 567
+ 11794 11505
+ 1 11505
= 11795 11796
spec 56 225 1702
refl 11793
law 11799
subst 11797 8290 225 11798 11800
* 2146 1
+ 55 1793
= 11802 11803
spec 2212 127 2213
spec 11804 225 11805
subst 11790 11793 11791 11801 11806
subst 11790 11791 11603 11792 11807
= 10410 5952
refl 8704
law 11810
subst 11809 223 4581 4606 11811
subst 11787 11788 11603 11808 11812
refl 8705
law 11814
subst 11786 8704 11603 11813 11815
subst 11734 11768 11735 11785 11816
subst 11734 11735 11604 11767 11817
refl 11731
law 11819
subst 11733 8705 11604 11818 11820
= 11468 10416
spec 10987 1 10988
refl 11464
law 11824
subst 11822 8 13 11823 11825
subst 11602 11731 11605 11821 11826
subst 11602 11605 11503 11730 11827
refl 11465
law 11829
subst 11601 11464 11503 11828 11830
subst 11498 11504 11496 11600 11831
subst 11497 11465 11496 11832 11830
+ 11493 11611
+ 11508 127
+ 11507 11835
+ 17 11836
+ 11837 11614
= 11838 1
+ 5812 11492
+ 11489 11840
+ 1 11841
+ 5 11842
+ 5823 11836
+ 11506 11844
+ 5 11845
+ 17 11846
= 11847 1
+ 5 11841
+ 1 11849
+ 17 11845
+ 5 11851
= 11852 8
= 11851 1
+ 5 11840
+ 11489 11855
+ 17 11844
+ 11506 11857
= 11858 11526
+ 17 5836
+ 5823 25
= 11860 11861
all 6084
spec 34 5 1702
spec 11863 5812 11864
spec 11862 11492 11865
refl 11856
law 11867
subst 11859 11855 11494 11866 11868
+ 17 11526
+ 11506 25
= 11870 11871
spec 11863 11489 11864
spec 11872 11840 11873
subst 11854 11856 11495 11869 11874
refl 11850
law 11876
subst 11853 11849 11495 11875 11877
spec 11863 1 11864
spec 32 11841 11879
subst 11848 11850 11496 11878 11880
+ 11492 11611
+ 5 11882
+ 11836 11614
+ 17 11884
= 11885 25
= 11884 1
+ 5812 11491
+ 11489 11888
+ 1 11889
+ 11490 11890
+ 5823 11835
+ 11506 11892
+ 5 11893
+ 11507 11894
= 11895 1
+ 11490 11889
+ 1 11897
+ 11507 11893
+ 5 11899
= 11900 8
= 11899 1
+ 11490 11888
+ 11489 11903
+ 11507 11892
+ 11506 11905
= 11906 11526
+ 11507 5836
+ 11507 1
+ 5823 11909
= 11908 11910
+ 11545 1
+ 5 11912
= 11548 11913
all 11914
spec 34 11490 1702
spec 11915 5812 11916
spec 11911 11491 11917
refl 11904
law 11919
subst 11907 11903 11840 11918 11920
+ 11507 11526
+ 11506 11909
= 11922 11923
spec 11915 11489 11916
spec 11924 11888 11925
subst 11902 11904 11841 11921 11926
refl 11898
law 11928
subst 11901 11897 11841 11927 11929
+ 11507 8
+ 5 11909
= 11931 11932
spec 11915 1 11916
spec 11933 11889 11934
subst 11896 11898 11842 11930 11935
+ 11491 11611
+ 11490 11937
+ 11835 11614
+ 11507 11939
= 11940 11909
= 11939 1
+ 5812 112
+ 11489 11943
+ 1 11944
+ 5826 11945
+ 5823 127
+ 11506 11947
+ 5 11948
+ 11508 11949
= 11950 1
+ 5826 11944
+ 1 11952
+ 11508 11948
+ 5 11954
= 11955 8
= 11954 1
+ 5826 11943
+ 11489 11958
+ 11508 11947
+ 11506 11960
= 11961 11526
+ 11508 5836
+ 5823 11541
= 11963 11964
* 112 515
+ 11966 8
+ 11966 1
+ 5 11968
= 11967 11969
all 11970
spec 34 5826 1702
spec 11971 5812 11972
spec 11965 112 11973
refl 11959
law 11975
subst 11962 11958 11888 11974 11976
+ 11508 11526
+ 11506 11541
= 11978 11979
spec 11971 11489 11972
spec 11980 11943 11981
subst 11957 11959 11889 11977 11982
refl 11953
law 11984
subst 11956 11952 11889 11983 11985
+ 11508 8
+ 5 11541
= 11987 11988
spec 11971 1 11972
spec 11989 11944 11990
subst 11951 11953 11890 11986 11991
+ 112 11611
+ 5826 11993
+ 127 11614
+ 11508 11995
= 11996 11541
= 11995 1
+ 112 11610
+ 1 11999
+ 127 11613
+ 5 12001
= 12002 8
= 12001 1
+ 112 5812
+ 11489 12005
+ 127 5823
+ 11506 12007
= 12008 11526
spec 1803 5812 1804
refl 12006
law 12011
subst 12009 12005 11943 12010 12012
+ 127 11526
+ 11506 128
= 12014 12015
spec 5602 11489 5603
spec 12016 5812 12017
subst 12004 12006 11944 12013 12018
refl 12000
law 12020
subst 12003 11999 11944 12019 12021
spec 5602 1 5603
spec 3598 11610 12023
subst 11998 12000 11945 12022 12024
refl 11994
law 12026
subst 11997 11993 11945 12025 12027
+ 11835 1
+ 11508 128
= 12029 12030
+ 11966 5
+ 12032 1
= 12033 11967
all 12034
spec 23 5826 1702
spec 12035 112 12036
spec 12031 11611 12037
subst 11942 11994 11946 12028 12038
subst 11942 11946 11890 11992 12039
refl 11938
law 12041
subst 11941 11937 11890 12040 12042
+ 11836 1
+ 11507 12029
= 12044 12045
spec 11550 11491 11551
spec 12046 11611 12047
subst 11887 11938 11891 12043 12048
subst 11887 11891 11842 11936 12049
refl 11883
law 12051
subst 11886 11882 11842 12050 12052
+ 11837 1
+ 17 12044
= 12054 12055
spec 11561 11492 11562
spec 12056 11611 12057
subst 11839 11883 11843 12053 12058
subst 11839 11843 11496 11881 12059
+ 11493 11229
+ 11837 11481
= 12062 12054
= 11481 1
* 11604 1
* 11607 5
= 12066 1
* 11603 1
+ 55 12068
* 11606 5
+ 342 12070
= 12071 1
+ 1 12068
+ 5 12070
= 12074 8
= 12070 1
* 2368 1
+ 12077 1793
* 11505 5
+ 12079 5803
= 12080 1
+ 11489 1793
+ 11506 5803
= 12083 11526
refl 12082
law 12085
subst 12084 1793 5812 5972 12086
+ 1 5803
= 12080 12088
= 12079 1
* 127 5812
* 225 5823
= 12092 1
* 1747 225
* 5826 1
* 5 1793
= 12095 12096
spec 86 1 1702
spec 85 127 12098
spec 12097 225 12099
* 1746 225
* 1792 567
= 12102 5952
refl 12101
law 12104
subst 12103 1746 1747 5934 12105
= 1 12102
* 1792 1
* 225 59
= 12108 12109
* 5803 1
* 567 59
= 12111 12112
all 12113
spec 86 127 1702
spec 12114 1 12115
spec 12110 225 12116
subst 12107 12101 12091 12117 12105
subst 12093 12101 12094 12106 12118
subst 12093 12094 11489 12100 12119
* 127 1793
* 225 5803
= 12122 1793
refl 12121
law 12124
subst 12123 1793 5812 5972 12125
* 11505 1
* 225 5800
= 12127 12128
spec 12114 225 12115
spec 12129 1 12130
subst 12090 12121 12091 12126 12131
subst 12090 12091 11489 12120 12132
refl 12078
law 12134
subst 12089 12077 11489 12133 12135
subst 12081 12082 11610 12087 12136
* 11606 1
+ 12127 5800
= 12138 12139
* 11759 1
* 11544 1
+ 12142 59
= 12141 12143
all 12144
spec 80 2368 1702
spec 12145 225 12146
spec 12140 1 12147
subst 12076 12078 11610 12137 12148
refl 12073
law 12150
subst 12075 12068 11610 12149 12151
+ 1 12070
= 12071 12153
spec 56 1 1702
refl 12069
law 12156
subst 12154 55 1 12155 12157
subst 12072 12073 11611 12152 12158
* 11607 1
+ 55 12138
= 12160 12161
spec 2212 11603 2213
spec 12162 1 12163
subst 12067 12069 11611 12159 12164
= 11481 64
subst 12166 8705 11604 11818 11484
subst 12064 12065 11611 12165 12167
refl 12061
law 12169
subst 12063 11229 11611 12168 12170
+ 1 11481
= 11487 12172
= 11478 1
= 11478 1802
= 11477 1
= 11477 70
refl 11471
law 12178
subst 12177 8705 11604 11818 12179
subst 12176 11637 11500 11682 12180
refl 11472
law 12182
subst 12175 11471 11500 12181 12183
subst 12174 11529 11493 11565 12184
+ 11472 11229
refl 12186
law 12187
subst 12173 11472 11493 12185 12188
subst 11488 12061 11834 12171 12189
subst 11488 11834 11496 12060 12190
subst 11488 11496 11465 11833 12191
subst 11480 11229 17 11486 12192
subst 11470 11472 567 11476 12193
mp 11466 11467 12194
intro 12195
mp 11463 1702 12196
intro 12197
gen 12198
mp 11458 1702 12199
intro 12200
dne 12201
mp 11455 1702 12202
intro 12203
gen 12204
mp 317 11450 12205
intro 12206
dne 12207
mp 984 11444 12208
intro 12209
intro 12210
intro 12211
gen 12212
gen 12213
gen 12214
gen 12215
gen 12216
mp 994 11437 12217
intro 12218
+ 1637 17
* 1094 12220
+ 112 12221
= 12222 1
* 5 112
* 1 12224
* 1 2352
* 17 1591
* 1 12227
+ 17 2352
+ 5 12229
+ 12228 12230
+ 12226 12231
+ 12225 12232
+ 64 12233
* 5 12220
+ 12235 112
* 12236 223
+ 12237 17
= 1 12238
= 12238 1
+ 12228 12229
+ 12226 12241
+ 12225 12242
+ 64 12243
+ 12244 5
* 5 17
* 5 5813
* 5 2357
* 112 1590
* 5 12249
+ 112 2357
+ 12250 12251
+ 12248 12252
+ 12247 12253
+ 12246 12254
+ 12255 17
= 12256 1
+ 12243 5
+ 64 12258
+ 12254 17
+ 12246 12260
+ 12246 1
= 12261 12262
= 12260 1
+ 12242 5
+ 12225 12265
+ 12253 17
+ 12247 12267
+ 12247 1
= 12268 12269
= 12267 1
+ 12241 5
+ 12226 12272
+ 12252 17
+ 12248 12274
+ 12248 1
= 12275 12276
= 12274 1
+ 12229 5
+ 12228 12279
+ 12251 17
+ 12250 12281
+ 12250 1
= 12282 12283
= 12281 1
+ 5 2352
+ 17 12286
+ 112 25
+ 17 113
= 12288 12289
spec 3599 5 3600
spec 12290 2352 12291
+ 2352 5
+ 17 12293
+ 2357 17
+ 112 12295
= 12296 113
spec 2383 5 2384
refl 12294
law 12299
subst 12297 12293 12286 12298 12300
+ 12251 1
+ 112 2365
= 12302 12303
spec 3619 2352 3620
spec 12304 5 12305
subst 12285 12294 12287 12301 12306
subst 12285 12287 12230 12292 12307
refl 12280
law 12309
subst 12284 12279 12230 12308 12310
+ 12252 1
+ 12250 12302
= 12312 12313
* 127 2525
* 17 12315
+ 12316 5
+ 12317 1
+ 12316 8
= 12318 12319
all 12320
spec 23 12228 1702
spec 12321 12229 12322
spec 12314 5 12323
subst 12278 12280 12231 12311 12324
refl 12273
law 12326
subst 12277 12272 12231 12325 12327
+ 12253 1
+ 12248 12312
= 12329 12330
* 17 2368
+ 12332 5
+ 12333 1
+ 12332 8
= 12334 12335
all 12336
spec 23 12226 1702
spec 12337 12241 12338
spec 12331 5 12339
subst 12271 12273 12232 12328 12340
refl 12266
law 12342
subst 12270 12265 12232 12341 12343
+ 12254 1
+ 12247 12329
= 12345 12346
* 17 5824
+ 12348 5
+ 12349 1
+ 12348 8
= 12350 12351
all 12352
spec 23 12225 1702
spec 12353 12242 12354
spec 12347 5 12355
subst 12264 12266 12233 12344 12356
refl 12259
law 12358
subst 12263 12258 12233 12357 12359
+ 12255 1
+ 12246 12345
= 12361 12362
+ 12293 1
+ 2352 8
= 12364 12365
all 12366
spec 23 64 1702
spec 12367 12243 12368
spec 12363 5 12369
subst 12257 12259 12234 12360 12370
= 12238 42
= 12237 1
+ 12226 17
+ 64 12374
* 12375 5658
+ 12248 112
+ 12246 12377
* 12378 4581
= 12379 1
+ 64 12225
+ 12381 12242
+ 12246 12247
+ 12383 1
+ 12246 12269
= 12384 12385
spec 12367 12225 12368
spec 12386 12242 12387
* 64 5658
* 12374 5658
+ 12389 12390
* 12246 4581
* 12377 4581
+ 12392 12393
= 12394 1
+ 12381 12390
+ 12383 12393
= 12397 12384
= 12393 1
+ 12226 12228
+ 12400 12229
+ 12248 12250
+ 12402 1
+ 12248 12283
= 12403 12404
spec 12337 12228 12338
spec 12405 12229 12406
* 12226 5658
* 17 5658
+ 12408 12409
* 12248 4581
* 112 4581
+ 12411 12412
= 12413 1
+ 12400 12409
+ 12402 12412
= 12416 12403
= 12412 1
+ 4554 2352
+ 4549 2357
= 12420 2382
refl 12419
law 12422
subst 12421 4554 17 4558 12423
* 112 341
+ 4549 817
= 12425 12426
spec 2445 51 2446
spec 12427 112 12428
subst 12418 12419 12229 12424 12429
refl 12415
law 12431
subst 12417 12409 12229 12430 12432
+ 1 12412
= 12413 12434
= 12411 1
* 12226 51
* 12226 112
+ 12437 12438
* 12248 51
* 12248 127
+ 12440 12441
= 12442 1
+ 12226 12438
+ 12248 12441
= 12445 12276
= 12441 1
* 2352 112
* 1 12448
* 2357 127
* 5 12450
= 12451 59
* 2357 1
* 112 1746
= 12453 12454
* 1692 1
* 127 59
= 12456 12457
all 12458
spec 86 17 1702
spec 12459 112 12460
spec 12455 112 12461
refl 12449
law 12463
subst 12452 12448 12227 12462 12464
* 12248 1
* 5 12453
= 12466 12467
spec 85 2352 12098
spec 12468 112 12469
subst 12447 12449 12228 12465 12470
refl 12444
law 12472
subst 12446 12438 12228 12471 12473
+ 1 12441
= 12442 12475
spec 53 12226 1702
refl 12439
law 12478
subst 12476 12437 12226 12477 12479
subst 12443 12444 12400 12474 12480
* 12248 341
+ 12440 12466
= 12482 12483
* 12332 8
* 12332 5
* 12332 1
+ 12486 12487
= 12485 12488
all 12489
spec 74 12226 1702
spec 12490 51 12491
spec 12484 112 12492
subst 12436 12439 12400 12481 12493
refl 12410
law 12495
subst 12435 12408 12400 12494 12496
subst 12414 12415 12401 12433 12497
* 12377 1
+ 12466 817
= 12499 12500
* 12333 1
+ 12487 59
= 12502 12503
all 12504
spec 80 12226 1702
spec 12505 17 12506
spec 12501 5658 12507
subst 12399 12410 12401 12498 12508
subst 12399 12401 12242 12407 12509
refl 12396
law 12511
subst 12398 12390 12242 12510 12512
+ 1 12393
= 12394 12514
= 12392 1
* 64 51
* 64 112
+ 12517 12518
* 12246 51
* 12246 127
+ 12520 12521
= 12522 1
+ 64 12518
+ 12246 12521
= 12525 12262
* 12246 1
* 5 70
= 12527 12528
spec 85 5 12098
spec 12529 112 12530
refl 12524
law 12532
subst 12526 12518 12225 12531 12533
+ 1 12521
= 12522 12535
spec 53 64 1702
refl 12519
law 12538
subst 12536 12517 64 12537 12539
subst 12523 12524 12381 12534 12540
* 12246 341
+ 12520 12527
= 12542 12543
* 2352 8
* 2352 5
* 2352 1
+ 12546 12547
= 12545 12548
all 12549
spec 74 64 1702
spec 12550 51 12551
spec 12544 112 12552
subst 12516 12519 12381 12541 12553
refl 12391
law 12555
subst 12515 12389 12381 12554 12556
subst 12395 12396 12382 12513 12557
* 12378 1
+ 12527 12499
= 12559 12560
* 12293 1
+ 12547 59
= 12562 12563
all 12564
spec 80 64 1702
spec 12565 12374 12566
spec 12561 5658 12567
subst 12380 12391 12382 12558 12568
subst 12380 12382 12244 12388 12569
* 12375 246
* 12378 223
= 12572 12559
refl 12571
law 12574
subst 12573 246 5658 5700 12575
* 1 223
= 12237 12577
= 12236 1
+ 64 12226
+ 12580 17
+ 12246 12248
+ 12582 1
+ 12246 12276
= 12583 12584
spec 12367 12226 12368
spec 12585 17 12586
= 12236 1777
= 12235 1
* 1 12286
* 5 25
+ 12246 59
= 12591 12592
spec 73 5 11700
spec 12593 2352 12594
= 12235 59
= 12220 1
= 12220 42
refl 963
law 12599
subst 12598 873 2352 2413 12600
subst 12597 12293 12286 12298 12601
refl 966
law 12603
subst 12596 963 12286 12602 12604
subst 12589 12590 12580 12595 12605
refl 967
law 12607
subst 12588 966 12580 12606 12608
subst 12579 12581 12375 12587 12609
refl 968
law 12611
subst 12578 967 12375 12610 12612
subst 12373 12571 12376 12576 12613
subst 12373 12376 12244 12570 12614
refl 969
law 12616
subst 12372 968 12244 12615 12617
subst 12240 12245 12234 12371 12618
subst 12239 969 12234 12619 12617
+ 12228 12286
+ 12226 12621
+ 12225 12622
+ 64 12623
+ 17 12624
+ 17 2357
+ 12250 12626
+ 12248 12627
+ 12247 12628
+ 12246 12629
+ 112 12630
= 12631 1
+ 17 12623
+ 64 12633
+ 112 12629
+ 12246 12635
= 12636 12262
= 12635 1
+ 17 12622
+ 12225 12639
+ 112 12628
+ 12247 12641
= 12642 12269
= 12641 1
+ 17 12621
+ 12226 12645
+ 112 12627
+ 12248 12647
= 12648 12276
= 12647 1
+ 12228 12287
+ 112 12626
+ 12250 12652
= 12653 12283
refl 12651
law 12655
subst 12654 12287 12230 12292 12656
+ 112 12283
+ 12250 113
= 12658 12659
spec 3599 12228 3600
spec 12660 12286 12661
subst 12650 12651 12231 12657 12662
refl 12646
law 12664
subst 12649 12645 12231 12663 12665
+ 112 12276
+ 12248 113
= 12667 12668
spec 3599 12226 3600
spec 12669 12621 12670
subst 12644 12646 12232 12666 12671
refl 12640
law 12673
subst 12643 12639 12232 12672 12674
+ 112 12269
+ 12247 113
= 12676 12677
spec 3599 12225 3600
spec 12678 12622 12679
subst 12638 12640 12233 12675 12680
refl 12634
law 12682
subst 12637 12633 12233 12681 12683
+ 112 12262
+ 12246 113
= 12685 12686
spec 3599 64 3600
spec 12687 12623 12688
subst 12632 12634 12234 12684 12689
= 12222 113
= 12221 1
+ 1 1725
+ 51 12693
* 12694 12286
+ 5 1732
+ 51 12696
* 12697 12626
= 12698 1
+ 12225 12400
+ 64 12700
+ 12286 12701
+ 12247 12402
+ 12246 12703
+ 12626 12704
= 12705 1
+ 12228 2352
+ 12226 12707
+ 12225 12708
+ 64 12709
+ 5 12710
+ 12250 2357
+ 12248 12712
+ 12247 12713
+ 12246 12714
+ 17 12715
= 12716 1
+ 5 12709
+ 64 12718
+ 17 12714
+ 12246 12720
= 12721 12262
= 12720 1
+ 5 12708
+ 12225 12724
+ 17 12713
+ 12247 12726
= 12727 12269
= 12726 1
+ 5 12707
+ 12226 12730
+ 17 12712
+ 12248 12732
= 12733 12276
+ 17 12283
+ 12250 25
= 12735 12736
spec 11863 12228 11864
spec 12737 2352 12738
refl 12731
law 12740
subst 12734 12730 12621 12739 12741
+ 17 12276
+ 12248 25
= 12743 12744
spec 11863 12226 11864
spec 12745 12707 12746
subst 12729 12731 12622 12742 12747
refl 12725
law 12749
subst 12728 12724 12622 12748 12750
+ 17 12269
+ 12247 25
= 12752 12753
spec 11863 12225 11864
spec 12754 12708 12755
subst 12723 12725 12623 12751 12756
refl 12719
law 12758
subst 12722 12718 12623 12757 12759
+ 17 12262
+ 12246 25
= 12761 12762
spec 11863 64 11864
spec 12763 12709 12764
subst 12717 12719 12624 12760 12765
+ 2352 12701
+ 5 12767
+ 2357 12704
+ 17 12769
= 12770 25
= 12769 1
+ 2352 12700
+ 64 12773
+ 2357 12703
+ 12246 12775
= 12776 12262
= 12775 1
+ 2352 12400
+ 12225 12779
+ 2357 12402
+ 12247 12781
= 12782 12269
= 12781 1
+ 2352 12228
+ 12226 12785
+ 2357 12250
+ 12248 12787
= 12788 12276
spec 2383 12228 2384
refl 12786
law 12791
subst 12789 12785 12707 12790 12792
+ 2357 12276
+ 12248 2365
= 12794 12795
spec 2373 12226 2374
spec 12796 12228 12797
subst 12784 12786 12708 12793 12798
refl 12780
law 12800
subst 12783 12779 12708 12799 12801
+ 2357 12269
+ 12247 2365
= 12803 12804
spec 2373 12225 2374
spec 12805 12400 12806
subst 12778 12780 12709 12802 12807
refl 12774
law 12809
subst 12777 12773 12709 12808 12810
+ 2357 12262
+ 12246 2365
= 12812 12813
spec 2373 64 2374
spec 12814 12700 12815
subst 12772 12774 12710 12811 12816
refl 12768
law 12818
subst 12771 12767 12710 12817 12819
+ 12626 1
+ 17 2365
= 12821 12822
spec 11561 2352 11562
spec 12823 12701 12824
subst 12706 12768 12711 12820 12825
subst 12706 12711 12624 12766 12826
* 51 12286
* 12693 12286
+ 12828 12829
* 51 12626
* 12696 12626
+ 12831 12832
= 12833 1
+ 12286 12829
+ 12626 12832
= 12836 12821
= 12832 1
+ 12225 12228
+ 12580 12839
+ 12247 12250
+ 12582 12841
= 12842 1
+ 12226 12839
+ 64 12844
+ 12248 12841
+ 12246 12846
= 12847 12262
+ 12248 12269
+ 12247 12276
= 12849 12850
+ 12332 1
+ 5 12852
= 12335 12853
all 12854
spec 34 12226 1702
spec 12855 12225 12856
spec 12851 12228 12857
refl 12845
law 12859
subst 12848 12844 12700 12858 12860
spec 12585 12839 12586
subst 12843 12845 12701 12861 12862
* 1725 12286
+ 12590 12864
* 5 12626
* 1732 12626
+ 12866 12867
= 12868 1
+ 12580 12864
+ 12582 12867
= 12871 12583
= 12867 1
* 1725 5
* 1725 2352
+ 12874 12875
* 1732 17
* 1732 2357
+ 12877 12878
= 12879 1
+ 12225 12875
+ 12247 12878
= 12882 12269
= 12878 1
* 112 2352
* 1 12885
* 127 2357
* 5 12887
= 12888 59
= 12887 1
* 873 112
* 1637 127
= 12892 1747
refl 12891
law 12894
subst 12893 873 2352 2413 12895
= 1 12892
* 1637 1
* 127 817
= 12898 12899
all 12110
spec 86 112 1702
spec 12901 17 12902
spec 12900 112 12903
subst 12897 12891 12885 12904 12895
subst 12890 12891 12448 12896 12905
subst 12890 12448 12227 12462 12906
refl 12886
law 12908
subst 12889 12885 12227 12907 12909
* 1732 1
* 5 1746
= 12911 12912
spec 85 112 12098
spec 12913 2352 12914
subst 12884 12886 12228 12910 12915
refl 12881
law 12917
subst 12883 12875 12228 12916 12918
+ 1 12878
= 12879 12920
= 12877 1
* 1 148
* 5 146
= 12924 59
spec 1748 5 1749
refl 12923
law 12927
subst 12925 148 12224 12926 12928
spec 12913 5 12914
subst 12922 12923 12225 12929 12930
refl 12876
law 12932
subst 12921 12874 12225 12931 12933
subst 12880 12881 12839 12919 12934
* 1732 25
+ 12877 12911
= 12936 12937
* 1764 8
* 1764 5
* 1764 1
+ 12940 12941
= 12939 12942
all 12943
spec 74 1725 1702
spec 12944 5 12945
spec 12938 2352 12946
subst 12873 12876 12839 12935 12947
refl 12870
law 12949
subst 12872 12864 12839 12948 12950
+ 1 12867
= 12868 12952
refl 12865
law 12954
subst 12953 12590 12580 12595 12955
subst 12869 12870 12840 12951 12956
* 12696 1
+ 59 12911
= 12958 12959
spec 79 1725 11726
spec 12960 12286 12961
subst 12838 12865 12840 12957 12962
subst 12838 12840 12701 12863 12963
refl 12835
law 12965
subst 12837 12829 12701 12964 12966
+ 1 12832
= 12833 12968
= 12831 1
* 51 2352
+ 342 12971
* 51 2357
+ 2187 12973
= 12974 1
+ 5 12971
+ 17 12973
= 12977 25
spec 56 2352 1702
refl 12976
law 12980
subst 12978 12971 2352 12979 12981
+ 1 12973
= 12974 12983
spec 56 5 1702
refl 12972
law 12986
subst 12984 342 5 12985 12987
subst 12975 12976 12286 12982 12988
* 51 25
+ 2187 55
= 12990 12991
spec 6960 5 6961
spec 12992 2352 12993
subst 12970 12972 12286 12989 12994
refl 12830
law 12996
subst 12969 12828 12286 12995 12997
subst 12834 12835 12702 12967 12998
* 12697 1
+ 55 12958
= 13000 13001
spec 2212 12693 2213
spec 13002 12286 13003
subst 12699 12830 12702 12999 13004
subst 12699 12702 12624 12827 13005
* 12694 963
* 12697 12220
= 13008 13000
refl 13007
law 13010
subst 13009 963 12286 12602 13011
* 1 12220
= 12221 13013
= 1094 1
+ 12693 51
+ 12696 51
= 13017 1
+ 51 1725
+ 1 13019
+ 5 341
= 13021 4252
spec 34 1 1702
spec 33 51 13023
spec 13022 1725 13024
+ 1725 51
+ 1 13026
+ 1732 51
+ 5 13028
= 13029 8
+ 1 1732
= 1734 13031
spec 15 1725 1702
spec 13032 51 13033
refl 13027
law 13035
subst 13030 13026 13019 13034 13036
+ 12696 1
+ 5 1734
= 13038 13039
spec 22 1725 11597
spec 13040 51 13041
subst 13018 13027 13020 13037 13042
subst 13018 13020 12694 13025 13043
s 12693
= 1 13017
+ 12693 0
s 13047
+ 12696 0
s 13049
= 13050 193
add0 12693
law 13052
refl 13048
law 13054
subst 13051 13047 12693 13053 13055
addS 12693 0
law 13057
subst 13018 13048 13045 13056 13058
refl 13016
law 13060
subst 13046 13016 13045 13059 13061
= 1094 193
= 231 1
* 5658 1
* 4581 5
= 13066 1
+ 55 817
+ 342 1692
= 13069 1
+ 1 817
+ 5 1692
= 13072 8
refl 13071
law 13074
subst 13073 817 1725 1750 13075
+ 1 1692
= 13069 13077
refl 13068
law 13079
subst 13078 55 1 12155 13080
subst 13070 13071 12693 13076 13081
* 4581 1
+ 55 1746
= 13083 13084
spec 2212 112 2213
spec 13085 1 13086
subst 13067 13068 12693 13082 13087
= 231 64
refl 251
law 13090
subst 13089 246 5658 5700 13091
subst 13064 13065 12693 13088 13092
refl 962
law 13094
subst 13063 251 12693 13093 13095
subst 13015 13045 13016 13062 13096
subst 13015 13016 12694 13044 13097
refl 964
law 13099
subst 13014 962 12694 13098 13100
subst 12692 13007 12695 13012 13101
subst 12692 12695 12624 13006 13102
refl 965
law 13104
subst 12691 964 12624 13103 13105
subst 12223 12625 12234 12690 13106
subst 12223 12234 969 12620 13107
gen 13108
gen 13109
gen 13110
gen 13111
mp 974 12219 13112
intro 13113
imp 943 11016
all 13115
imp 13116 89
all 13117
imp 13118 89
imp 204 13119
all 13120
spec 13120 1 1702
spec 92 1 1702
mp 92 13122 13123
intro 13124
imp 263 11016
all 13126
imp 13127 89
all 13128
imp 13129 89
imp 219 13130
imp 13120 13131
all 13132
= 7 0
imp 13134 89
all 13135
imp 13136 89
imp 13137 952
all 13138
imp 13139 89
all 13140
imp 13141 89
imp 97 13142
ind 13120
* 6 112
s 13145
* 13146 1
* 279 0
s 13148
= 13147 13149
imp 13150 89
all 13151
imp 13152 89
imp 13137 13153
all 13154
spec 13140 0 1702
spec 181 1 1702
imp 97 186
imp 10262 13158
= 419 17
imp 13160 89
all 13161
imp 13162 89
imp 108 10302
imp 13163 13164
all 13165
spec 125 193 1702
spec 13166 0 13167
spec 13159 1 13168
mp 13137 13169 1702
mp 97 13170 3536
mp 180 13157 13171
intro 13172
dne 13173
intro 13174
gen 13175
mp 13155 13156 13176
intro 13177
intro 13178
mp 13143 13144 13179
spec 10950 5 10951
mp 102 13181 10953
mp 219 13182 1702
mp 204 1702 13183
= 7 223
imp 13185 89
all 13186
imp 13187 89
* 10411 17
s 13189
= 11026 13190
imp 13191 89
all 13192
imp 13193 89
imp 13188 13194
all 13195
imp 13196 89
all 13197
imp 13198 89
* 904 5
= 13200 11230
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
all 13205
= 113 112
imp 13207 89
all 13208
imp 13209 89
* 1018 5
= 13211 11242
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 11009 13218
imp 11173 13219
imp 10409 13220
imp 10402 13221
imp 9922 10459
imp 808 13223
all 13224
* 1113 5
s 11268
= 13226 13227
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 219 13234
imp 10540 13235
imp 13225 13236
imp 10455 13237
all 13238
= 341 515
imp 13240 89
all 13241
imp 13242 89
= 59 655
imp 13244 89
all 13245
imp 13246 89
imp 888 13247
imp 808 13248
all 13249
* 1145 5
* 7981 1
s 13252
= 13251 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 219 13260
imp 899 13261
imp 13250 13262
imp 13243 13263
all 13264
all 13265
spec 920 112 1702
spec 13266 17 13267
spec 13239 17 13268
spec 13222 5 13269
mp 884 13270 1702
mp 895 13271 1702
spec 92 17 1702
mp 13210 13272 13273
mp 1166 13274 1702
= 7 226
imp 13276 89
all 13277
imp 13278 89
* 11373 17
s 13280
= 11405 13281
imp 13282 89
all 13283
imp 13284 89
imp 13279 13285
all 13286
imp 13287 89
all 13288
imp 13289 89
= 7 568
imp 13291 89
all 13292
imp 13293 89
* 10699 1
* 10730 17
s 13296
= 13295 13297
imp 13298 89
all 13299
imp 13300 89
imp 13294 13301
all 13302
imp 13303 89
all 13304
imp 13305 89
* 127 13281
+ 13307 17
* 11373 13308
s 13309
= 11405 13310
imp 13311 89
all 13312
imp 13313 89
imp 13279 13314
all 13315
* 17 11230
+ 13317 1
spec 13304 13318 1702
* 1145 1
= 13320 5
imp 13321 89
all 13322
imp 13323 89
s 11481
* 11080 13325
* 112 13325
+ 13327 5
* 10411 13328
s 13329
= 1 13310
* 11373 1
s 13332
* 127 13333
+ 13334 1
* 11373 13335
s 13336
* 11375 13333
= 13337 13338
* 10730 1
s 13340
* 5 13341
+ 13342 1
* 10730 13343
s 13344
* 10730 5
s 13346
* 13347 13341
= 13345 13348
all 13349
spec 931 10411 1702
spec 13350 112 13351
spec 13339 5 13352
refl 13330
law 13354
subst 13331 13330 13326 13353 13355
= 1 127
imp 13357 89
* 11375 13281
= 11405 13359
imp 13360 89
all 13361
imp 13362 89
* 10730 225
s 13364
= 13320 13365
imp 13366 89
all 13367
imp 13368 89
* 13365 5
= 13320 13370
imp 13371 89
all 13372
imp 13373 89
imp 13369 13374
= 11325 17
imp 13376 89
all 13377
imp 13378 89
= 11325 69
imp 13380 89
all 13381
imp 13382 89
imp 13379 13383
all 13384
* 193 567
s 13386
spec 828 13387 1702
spec 13385 11080 13388
spec 13375 13325 13389
= 7 225
imp 13391 89
all 13392
imp 13393 89
= 13295 13365
imp 13395 89
all 13396
imp 13397 89
imp 11402 13398
spec 13399 1 1702
spec 210 1 1702
spec 209 127 13401
spec 831 1 1702
spec 830 127 13403
mp 13279 13404 1702
mp 9771 13402 13405
mp 13358 13406 1702
mp 13394 13400 13407
mp 11409 13390 13408
mp 13363 1702 13409
intro 13410
* 10730 112
s 13412
* 13365 13413
= 13295 13414
imp 13415 89
all 13416
imp 13417 89
subst 4543 1 127 1702 4547
* 568 655
s 13420
* 13421 1
= 13422 5
imp 13423 89
all 13424
imp 13425 89
* 13325 11080
= 1 13359
* 11375 1
* 1 11375
= 13429 13430
spec 66 11080 1702
spec 13431 13325 13432
refl 13326
law 13434
subst 13428 13326 13427 13433 13435
* 7932 1
= 13437 13281
imp 13438 89
all 13439
imp 13440 89
= 13422 13413
imp 13442 89
all 13443
imp 13444 89
* 13413 5
= 13422 13446
imp 13447 89
all 13448
imp 13449 89
imp 13445 13450
* 516 558
s 13452
* 13453 1
= 13454 17
imp 13455 89
all 13456
imp 13457 89
= 13454 69
imp 13459 89
all 13460
imp 13461 89
imp 13458 13462
all 13463
spec 828 7878 1702
spec 13464 13325 13465
spec 13451 11080 13466
* 7878 17
= 13468 13325
spec 13439 17 1702
mp 13469 13470 1702
intro 13471
mp 13441 13467 13472
subst 13426 13427 13326 13436 13473
subst 13418 127 1 13419 13474
mp 13363 1702 13475
intro 13476
mp 13358 13411 13477
intro 13478
dne 13479
subst 13324 13326 13330 13356 13480
intro 13481
gen 13482
mp 13316 13319 13483
intro 13484
mp 13306 1702 13485
intro 13486
gen 13487
mp 13203 1702 13488
intro 13489
dne 13490
mp 13290 1702 13491
intro 13492
gen 13493
mp 13206 13275 13494
intro 13495
dne 13496
mp 13199 1702 13497
intro 13498
gen 13499
mp 13118 13184 13500
intro 13501
dne 13502
intro 13503
intro 13504
gen 13505
mp 13133 13180 13506
mp 13121 13125 13507
intro 13508
intro 13509
gen 13510
gen 13511
mp 961 13114 13512
intro 13513
s 148
* 17 13515
+ 13516 5
* 112 13517
s 13518
= 13519 1
* 5 1686
* 1 13521
* 1 17
+ 13523 12246
+ 13522 13524
+ 51 13525
s 873
* 13527 13515
= 1 13528
= 13528 1
+ 51 12246
+ 51 13523
* 13531 13532
+ 51 2352
+ 51 12224
* 13534 13535
= 13536 1
+ 13522 12246
+ 13532 13538
* 5 12227
+ 13540 2352
+ 13535 13541
= 13542 1
+ 13523 13538
+ 51 13544
+ 12224 13541
+ 51 13546
= 13547 341
+ 13540 1
+ 12224 13549
+ 12224 1
+ 13540 13551
= 13550 13552
+ 5813 8
+ 5813 1
+ 5 13555
= 13554 13556
all 13557
spec 34 13523 1702
spec 13558 13522 13559
spec 13553 12246 13560
refl 13545
law 13562
subst 13548 13544 13525 13561 13563
+ 13535 1
+ 51 13551
= 13565 13566
spec 4254 13523 4255
spec 13567 13538 13568
subst 13543 13545 13526 13564 13569
* 51 13532
* 12246 13532
+ 13571 13572
* 51 13535
* 2352 13535
+ 13574 13575
= 13576 1
+ 13532 13572
+ 13535 13575
= 13579 13565
= 13575 1
+ 12246 13522
+ 2352 1
+ 1 2352
= 13583 13584
spec 15 12246 1702
spec 13585 13522 13586
* 12246 13523
+ 12520 13588
* 2352 51
* 2352 12224
+ 13590 13591
= 13592 1
+ 12246 13588
+ 2352 13591
= 13595 13583
= 13591 1
* 1 1686
* 5 13598
* 5 1591
* 17 13600
= 13601 1
* 64 1686
spec 12529 1686 12530
* 59 1686
* 69 1591
* 1 1591
= 13606 13607
= 70 13523
spec 66 5 1702
spec 13609 1 13610
refl 13605
law 13612
subst 13608 59 64 13611 13613
= 1 13606
* 148 1
* 112 59
= 13616 13617
all 13618
spec 86 5 1702
spec 13619 1 13620
spec 84 1686 13621
subst 13615 13605 13599 13622 13613
subst 13602 13605 13603 13614 13623
subst 13602 13603 13522 13604 13624
* 17 13523
* 5 13626
* 112 12224
* 17 13628
= 13629 70
= 13628 1
* 13523 17
* 12224 1
* 5 817
= 13633 13634
spec 85 17 12098
spec 13635 17 13636
* 70 17
* 148 112
= 13639 1725
= 817 1725
spec 66 17 1702
spec 13641 1 13642
refl 13638
law 13644
subst 13640 70 13523 13643 13645
= 1 13639
spec 12459 1 12460
spec 13618 17 13648
subst 13647 13638 13626 13649 13645
subst 13631 13638 13632 13646 13650
subst 13631 13632 13598 13637 13651
refl 13627
law 13653
subst 13630 13626 13598 13652 13654
* 17 817
= 12547 13656
spec 13619 17 13620
spec 13657 13523 13658
subst 13597 13627 13599 13655 13659
subst 13597 13599 13522 13625 13660
refl 13594
law 13662
subst 13596 13588 13522 13661 13663
+ 1 13591
= 13592 13665
spec 53 12246 1702
refl 13589
law 13668
subst 13666 12520 12246 13667 13669
subst 13593 13594 13582 13664 13670
* 2352 341
+ 13590 12547
= 13672 13673
* 2357 8
* 2357 5
+ 13676 12453
= 13675 13677
all 13678
spec 74 12246 1702
spec 13679 51 13680
spec 13674 13523 13681
subst 13581 13589 13582 13671 13682
subst 13581 13582 13538 13587 13683
refl 13578
law 13685
subst 13580 13572 13538 13684 13686
+ 1 13575
= 13576 13688
= 13574 1
* 51 13523
+ 6807 13691
* 51 12224
+ 6807 13693
= 13694 1
+ 51 13691
+ 51 13693
= 13697 341
spec 56 13523 1702
refl 13696
law 13700
subst 13698 13691 13523 13699 13701
+ 1 13693
= 13694 13703
refl 13692
law 13705
subst 13704 6807 51 6903 13706
subst 13695 13696 13532 13702 13707
spec 6956 13523 6962
subst 13690 13692 13532 13708 13709
refl 13573
law 13711
subst 13689 13571 13532 13710 13712
subst 13577 13578 13539 13687 13713
* 13534 1
+ 55 12547
= 13715 13716
spec 2212 12246 2213
spec 13717 13532 13718
subst 13537 13573 13539 13714 13719
subst 13537 13539 13526 13570 13720
* 13531 922
* 13534 13515
= 13723 13715
= 13515 1
+ 13523 51
+ 1 12224
= 13551 13727
spec 15 13523 1702
spec 13728 51 13729
s 13523
+ 12224 51
= 1 13732
= 13732 1
+ 13523 0
s 13735
+ 12224 0
s 13737
= 13738 193
add0 13523
law 13740
refl 13736
law 13742
subst 13739 13735 13523 13741 13743
addS 13523 0
law 13745
subst 13734 13736 13731 13744 13746
refl 13726
law 13748
subst 13733 13726 13731 13747 13749
= 13515 193
refl 922
law 13752
subst 13751 70 13523 13643 13753
subst 13725 13731 13726 13750 13754
subst 13725 13726 13532 13730 13755
refl 13722
law 13757
subst 13724 922 13532 13756 13758
* 1 13515
= 13528 13760
= 13527 1
+ 12246 51
spec 13585 51 13586
s 12246
+ 2352 51
= 1 13766
= 13766 1
+ 12246 0
s 13769
+ 2352 0
s 13771
= 13772 193
add0 12246
law 13774
refl 13770
law 13776
subst 13773 13769 12246 13775 13777
addS 12246 0
law 13779
subst 13768 13770 13765 13778 13780
refl 13763
law 13782
subst 13767 13763 13765 13781 13783
= 13527 193
spec 13641 5 13642
refl 927
law 13787
subst 13785 69 12246 13786 13788
subst 13762 13765 13763 13784 13789
subst 13762 13763 13531 13764 13790
refl 928
law 13792
subst 13761 927 13531 13791 13793
subst 13530 13722 13533 13759 13794
subst 13530 13533 13526 13721 13795
subst 13529 928 13526 13796 13793
+ 13525 51
+ 12224 2352
+ 13540 13799
+ 13800 51
= 13801 1
+ 51 13524
+ 13522 13803
+ 13540 341
+ 51 13549
= 13805 13806
* 17 12249
+ 13808 8
+ 13808 1
+ 5 13810
= 13809 13811
all 13812
spec 34 13522 1702
spec 13813 51 13814
spec 13807 13524 13815
+ 13524 51
+ 13522 13817
+ 13799 51
+ 13540 13819
= 13820 13549
= 13819 1
+ 13523 13531
+ 12224 341
= 13824 13566
spec 13558 51 13559
spec 13825 12246 13826
+ 13523 13763
+ 12224 13766
= 13829 13551
refl 13828
law 13831
subst 13830 13763 13531 13764 13832
+ 13799 1
+ 12224 13583
= 13834 13835
+ 5813 5
+ 13837 1
= 13838 13554
all 13839
spec 23 13523 1702
spec 13840 12246 13841
spec 13836 51 13842
subst 13822 13828 13823 13833 13843
subst 13822 13823 13803 13827 13844
refl 13818
law 13846
subst 13821 13817 13803 13845 13847
+ 13800 1
+ 13540 13834
= 13849 13850
+ 13808 5
+ 13852 1
= 13853 13809
all 13854
spec 23 13522 1702
spec 13855 13524 13856
spec 13851 51 13857
subst 13802 13818 13804 13848 13858
subst 13802 13804 13526 13816 13859
s 13525
= 1 13801
+ 13525 0
s 13863
+ 13800 0
s 13865
= 13866 193
add0 13525
law 13868
refl 13864
law 13870
subst 13867 13863 13525 13869 13871
addS 13525 0
law 13873
subst 13802 13864 13861 13872 13874
refl 13798
law 13876
subst 13862 13798 13861 13875 13877
= 13519 193
= 13518 1
* 1 12246
+ 13881 5
+ 1 13882
* 17 13883
* 5 2352
+ 13885 17
+ 5 13886
* 112 13887
= 13888 1
* 17 13882
+ 70 13890
* 112 13886
+ 148 13892
= 13893 1
+ 13523 13890
+ 12224 13892
= 13896 13551
= 13892 1
* 17 13881
+ 13899 69
* 112 13885
+ 13901 873
= 13902 1
+ 13522 69
+ 13540 873
= 13905 13549
refl 13904
law 13907
subst 13906 69 12246 13786 13908
+ 1 873
= 13902 13910
= 13901 1
* 17 12246
* 1 13913
* 5 12885
= 13915 59
= 12885 1
* 12246 17
spec 13657 17 13658
* 69 17
= 12891 1725
refl 13920
law 13922
subst 13921 69 12246 13786 13923
= 1 12891
* 873 1
* 112 70
= 13926 13927
spec 12459 5 12460
spec 13928 17 13929
subst 13925 13920 13913 13930 13923
subst 13917 13920 13918 13924 13931
subst 13917 13918 13521 13919 13932
refl 13914
law 13934
subst 13916 13913 13521 13933 13935
* 13523 12246
spec 13635 12246 13636
* 70 12246
* 148 2352
= 13940 12226
refl 13939
law 13942
subst 13941 70 13523 13643 13943
= 1 13940
spec 13618 12246 13648
subst 13945 13939 13899 13946 13943
subst 13912 13939 13937 13944 13947
subst 13912 13937 13914 13938 13948
subst 13912 13914 13522 13936 13949
refl 13900
law 13951
subst 13911 13899 13522 13950 13952
subst 13903 13904 13538 13909 13953
+ 13885 1
* 112 13955
+ 13901 817
= 13956 13957
spec 2445 13881 2446
spec 13958 5 13959
subst 13898 13900 13538 13954 13960
refl 13895
law 13962
subst 13897 13890 13538 13961 13963
+ 1 13892
= 13893 13965
refl 13891
law 13967
subst 13966 70 13523 13643 13968
subst 13894 13895 13544 13964 13969
spec 2445 1 2446
spec 11662 13882 13971
subst 13889 13891 13544 13970 13972
subst 13889 13544 13525 13561 13973
= 13518 817
= 13517 1
+ 13882 1
+ 13886 5
= 13978 1
+ 13881 13
+ 13885 8
+ 5 13955
= 13981 13982
* 17 2357
+ 13984 8
+ 13984 1
+ 5 13986
= 13985 13987
all 13988
spec 34 13881 1702
spec 13989 1 13990
spec 13983 5 13991
+ 13881 8
+ 13885 18
= 13994 13955
refl 13993
law 13996
subst 13995 8 13 11823 13997
+ 13886 1
+ 13885 25
= 13999 14000
+ 13984 5
+ 14002 1
= 14003 13985
all 14004
spec 23 13881 1702
spec 14005 5 14006
spec 14001 1 14007
subst 13979 13993 13980 13998 14008
subst 13979 13980 13883 13992 14009
= 13517 13
= 13516 1
* 5 13532
* 17 13535
= 14014 1
+ 5 13881
spec 10987 13881 10988
* 5 13523
+ 11647 14018
* 17 12224
+ 4554 14020
= 14021 1
+ 5 14018
+ 17 14020
= 14024 25
= 14020 1
* 64 17
spec 12529 17 12530
* 59 17
* 69 112
= 14030 1725
refl 14029
law 14032
subst 14031 59 64 13611 14033
= 1 14030
spec 84 17 13621
subst 14035 14029 14018 14036 14033
subst 14026 14029 14027 14034 14037
subst 14026 14027 13881 14028 14038
refl 14023
law 14040
subst 14025 14018 13881 14039 14041
+ 1 14020
= 14021 14043
refl 14019
law 14045
subst 14044 11647 5 11672 14046
subst 14022 14023 14016 14042 14047
spec 11679 13523 11680
subst 14015 14019 14016 14048 14049
subst 14015 14016 13882 14017 14050
= 13516 70
refl 923
law 14053
subst 14052 922 13532 13756 14054
subst 14012 14013 13882 14051 14055
refl 924
law 14057
subst 14011 923 13882 14056 14058
subst 13976 13977 13883 14010 14059
refl 925
law 14061
subst 13975 924 13883 14060 14062
subst 13880 13884 13525 13974 14063
refl 926
law 14065
subst 13879 925 13525 14064 14066
subst 13520 13861 13798 13878 14067
subst 13520 13798 13526 13860 14068
subst 13520 13526 928 13797 14069
gen 14070
gen 14071
gen 14072
mp 932 13514 14073
intro 14074
* 10075 5
* 7878 1
s 14077
= 14076 14078
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
= 58 225
imp 14086 89
all 14087
spec 10408 193 1702
spec 490 1 1702
mp 490 14089 14090
imp 1064 186
imp 10224 14092
spec 13166 17 13167
spec 14093 112 14094
+ 193 5
= 14096 17
spec 941 5 1702
+ 6 17
= 14099 1
+ 51 13
+ 168 5
= 1 14102
= 14102 1
+ 3591 5
= 14105 1
+ 51 18
= 14107 341
refl 4252
law 14109
subst 14108 8 13 11823 14110
+ 3591 1
+ 51 25
= 14112 14113
spec 4254 5 4255
spec 14114 1 14115
subst 14106 4252 14101 14111 14116
= 14102 13
= 168 1
+ 5 51
spec 10987 51 10988
= 1 3603
= 3603 1
+ 5 0
s 14124
+ 17 0
s 14126
= 14127 193
add0 5
law 14129
refl 14125
law 14131
subst 14128 14124 5 14130 14132
addS 5 0
law 14134
subst 14123 14125 6 14133 14135
refl 14120
law 14137
subst 14122 14120 6 14136 14138
subst 14119 14120 2208 14121 14139
refl 7
law 14141
subst 14118 6 2208 14140 14142
subst 14104 4251 14101 14117 14143
subst 14103 7 14101 14144 14142
+ 341 5
spec 4254 1 4255
spec 4253 5 14147
= 14099 42
= 6 1
spec 15 1 1702
spec 14 51 14151
= 1 14120
= 14120 1
s 6924
= 14125 193
add0 1
law 14157
refl 14155
law 14159
subst 14156 6924 1 14158 14160
addS 1 0
law 14162
subst 14154 14155 193 14161 14163
refl 7083
law 14165
subst 14153 7083 193 14164 14166
subst 14150 7083 341 14152 14167
refl 14096
law 14169
subst 14149 193 341 14168 14170
subst 14100 14146 14101 14148 14171
subst 14100 14101 7 14145 14172
subst 14100 7 17 1702 14173
mp 14097 14098 14174
intro 14175
mp 943 14095 14176
mp 1846 14177 1702
mp 11009 14091 14178
* 10566 5
s 13437
= 14180 14181
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
* 10075 1
* 10074 10074
* 10074 14190
s 14191
= 14189 14192
imp 14193 89
all 14194
= 341 10074
imp 14196 89
all 14197
imp 14198 89
spec 871 900 1702
= 341 231
imp 14201 89
all 14202
imp 14203 89
imp 808 14204
imp 11177 14205
spec 815 168 1702
spec 14206 225 14207
mp 7141 14208 7170
mp 10455 14209 1702
mp 14199 14200 14210
* 226 655
s 14212
* 14213 5
s 13422
= 14214 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
* 223 17
* 223 10565
* 14223 14224
+ 14225 5
* 10566 14226
= 14227 14181
imp 14228 89
all 14229
imp 14230 89
* 246 10074
* 2113 14232
+ 14233 1
spec 14220 14234 1702
* 10075 14234
* 7878 14233
s 14237
= 14236 14238
spec 14229 14233 1702
= 14227 1
* 10075 14233
+ 14242 14189
* 10566 14225
+ 14244 14180
= 14245 1
+ 14242 14192
* 10565 10565
* 10565 14248
s 14249
+ 14244 14250
= 14251 1
* 1017 14233
s 14253
+ 14242 14254
* 8500 14225
s 14256
+ 14244 14257
= 14258 1
+ 10075 1017
* 14260 14233
s 14261
+ 10566 8500
* 14263 14225
s 14264
* 1 14225
s 14266
= 14265 14267
= 1 7932
= 7932 1
+ 246 168
* 14271 567
s 14272
+ 223 246
* 14274 515
s 14275
= 14276 1
+ 10074 1017
s 14278
= 1 14263
+ 10566 1
+ 10565 1
s 14282
= 14281 14283
spec 11 10074 1702
spec 14284 1017 14285
refl 14260
law 14287
subst 14280 14260 14279 14286 14288
= 14276 193
* 14274 1
+ 234 251
= 14291 14292
+ 226 5
* 14294 1
* 226 1
+ 14296 59
= 14295 14297
all 14298
spec 80 246 1702
spec 14299 168 14300
spec 14293 567 14301
refl 14273
law 14303
subst 14290 14272 14278 14302 14304
subst 14277 14279 14260 14289 14305
* 1 515
s 14307
= 7932 14308
+ 246 17
s 14310
= 1 14274
addS 246 17
law 14313
refl 14271
law 14315
subst 14312 14271 14311 14314 14316
+ 223 112
= 1 14318
refl 14310
law 14320
subst 14319 14310 127 1702 14321
subst 3452 127 14310 14322 3454
subst 4580 14311 14271 14317 14323
refl 7878
law 14325
subst 14309 223 14271 14324 14326
subst 14270 14273 14260 14306 14327
subst 14269 7878 14260 14328 14326
refl 14262
law 14330
subst 14268 14260 7878 14329 14331
+ 14242 14253
s 14333
+ 14244 14256
s 14335
= 14336 193
= 1 14264
* 14263 1
* 10566 1
* 8500 1
+ 14340 14341
= 14339 14342
+ 14213 5
* 14344 1
* 14213 1
+ 14346 59
= 14345 14347
all 14348
spec 80 10075 1702
spec 14349 1017 14350
spec 14343 14233 14351
refl 14261
law 14353
subst 14338 14261 14333 14352 14354
refl 14334
law 14356
subst 14337 14333 14261 14355 14357
addS 14242 14253
law 14359
subst 14259 14334 14262 14358 14360
subst 14259 14262 14238 14332 14361
+ 14244 193
= 14251 14363
= 1 14256
= 14256 1
* 168 2113
* 567 14232
* 14367 14368
* 515 14224
* 1 14370
= 14371 14249
* 246 14223
= 1 14373
= 14373 1
* 168 5
* 246 14376
* 246 17
* 223 14378
= 14379 234
refl 14377
law 14381
subst 14380 14376 567 1702 14382
+ 13885 12224
+ 12246 14384
+ 5 14385
= 1 14379
= 14379 1
+ 5 12246
* 5658 14389
* 4581 12229
= 14391 1
+ 14389 14384
+ 12229 1
+ 17 13583
= 14394 14395
spec 11561 12246 11562
spec 14396 14384 14397
* 51 14389
* 112 14389
+ 14399 14400
* 51 12229
* 127 12229
+ 14402 14403
= 14404 1
+ 14389 14400
+ 12229 14403
= 14407 14394
= 14403 1
+ 12224 13885
+ 1 5813
= 13555 14411
spec 15 12224 1702
spec 14412 13885 14413
* 112 12246
+ 148 14415
* 127 2352
+ 146 14417
= 14418 1
+ 12224 14415
+ 5813 14417
= 14421 13555
= 14417 1
* 5 873
* 17 1637
= 14425 70
refl 14424
law 14427
subst 14426 873 2352 2413 14428
* 12224 17
* 5813 1
* 17 1746
= 14431 14432
spec 13619 112 13620
spec 14433 17 14434
* 148 17
* 146 112
= 14437 1725
refl 14436
law 14439
subst 14438 148 12224 12926 14440
= 1 14437
* 146 1
* 127 70
= 14443 14444
spec 12901 5 12902
spec 14445 17 14446
subst 14442 14436 14415 14447 14440
subst 14423 14436 14430 14441 14448
subst 14423 14430 14424 14435 14449
subst 14423 14424 13885 14429 14450
refl 14420
law 14452
subst 14422 14415 13885 14451 14453
+ 1 14417
= 14418 14455
refl 14416
law 14457
subst 14456 148 12224 12926 14458
subst 14419 14420 14410 14454 14459
* 127 25
+ 146 1746
= 14461 14462
spec 1796 5 1797
spec 14463 12246 14464
subst 14409 14416 14410 14460 14465
subst 14409 14410 14384 14414 14466
refl 14406
law 14468
subst 14408 14400 14384 14467 14469
+ 1 14403
= 14404 14471
= 14402 1
* 51 12246
+ 342 14474
+ 2187 12971
= 14476 1
+ 5 14474
+ 17 12971
= 14479 25
spec 56 12246 1702
refl 14478
law 14482
subst 14480 14474 12246 14481 14483
+ 1 12971
= 14476 14485
refl 14475
law 14487
subst 14486 342 5 12985 14488
subst 14477 14478 14389 14484 14489
spec 12992 12246 12993
subst 14473 14475 14389 14490 14491
refl 14401
law 14493
subst 14472 14399 14389 14492 14494
subst 14405 14406 14393 14470 14495
spec 13085 14389 13086
subst 14392 14401 14393 14496 14497
subst 14392 14393 14386 14398 14498
* 5658 14376
* 4581 14378
= 14501 13083
= 14378 1
* 3591 5
* 5658 17
= 14505 1
+ 342 69
+ 2187 873
= 14508 1
+ 5 69
+ 17 873
= 14511 25
refl 14510
law 14513
subst 14512 69 12246 13786 14514
= 14508 13910
refl 14507
law 14517
subst 14516 342 5 12985 14518
subst 14509 14510 14389 14515 14519
= 13065 13068
spec 2212 17 2213
spec 14521 5 14522
subst 14506 14507 14389 14520 14523
= 14378 13523
= 246 1
= 1 3605
= 3605 1
= 5687 193
add0 17
law 14530
refl 14127
law 14532
subst 14529 14126 17 14531 14533
addS 17 0
law 14535
subst 14528 14127 168 14534 14536
refl 3603
law 14538
subst 14527 3603 168 14537 14539
subst 14526 3603 3591 3610 14540
refl 14376
law 14542
subst 14525 168 3591 14541 14543
subst 14503 14504 14389 14524 14544
refl 14500
law 14546
subst 14502 14376 14389 14545 14547
* 1 14378
= 14379 14549
subst 14550 246 5658 5700 14382
subst 14388 14500 14390 14548 14551
subst 14388 14390 14386 14499 14552
subst 14387 14377 14386 14553 14382
+ 5 12224
* 3591 14555
+ 17 5813
* 5658 14557
= 14558 1
+ 12246 13885
+ 14555 14560
+ 2352 13984
+ 14557 14562
= 14563 1
+ 12224 14560
+ 5 14565
+ 5813 14562
+ 17 14567
= 14568 25
= 14567 1
+ 12246 14410
+ 5813 13984
+ 2352 14572
= 14573 13583
refl 14571
law 14575
subst 14574 14410 14384 14414 14576
+ 5813 13583
+ 2352 13555
= 14578 14579
+ 5824 8
+ 5 5854
= 14581 14582
all 14583
spec 34 12224 1702
spec 14584 12246 14585
spec 14580 13885 14586
subst 14570 14571 14385 14577 14587
refl 14566
law 14589
subst 14569 14565 14385 14588 14590
+ 14557 1
+ 17 13555
= 14592 14593
spec 11561 12224 11562
spec 14594 14560 14595
subst 14564 14566 14386 14591 14596
* 51 14555
* 17 14555
+ 14598 14599
* 51 14557
* 112 14557
+ 14601 14602
= 14603 1
+ 14555 14599
+ 14557 14602
= 14606 14592
= 14602 1
+ 69 14020
* 112 5813
+ 873 14610
= 14611 1
+ 12246 14020
+ 2352 14610
= 14614 13583
= 14610 1
* 12246 112
spec 13657 112 13658
* 873 127
= 14619 1747
refl 14030
law 14621
subst 14620 69 12246 13786 14622
= 1 14619
spec 13928 112 13929
subst 14624 14030 14020 14625 14622
subst 14616 14030 14617 14623 14626
subst 14616 14617 13885 14618 14627
refl 14613
law 14629
subst 14615 14020 13885 14628 14630
+ 1 14610
= 14611 14632
refl 14609
law 14634
subst 14633 69 12246 13786 14635
subst 14612 14613 14560 14631 14636
* 112 25
+ 873 817
= 14638 14639
spec 2445 5 2446
spec 14640 12224 14641
subst 14608 14609 14560 14637 14642
refl 14605
law 14644
subst 14607 14599 14560 14643 14645
+ 1 14602
= 14603 14647
= 14601 1
+ 342 13693
* 51 5813
+ 2187 14651
= 14652 1
+ 5 13693
+ 17 14651
= 14655 25
spec 56 12224 1702
refl 14654
law 14658
subst 14656 13693 12224 14657 14659
+ 1 14651
= 14652 14661
refl 14650
law 14663
subst 14662 342 5 12985 14664
subst 14653 14654 14555 14660 14665
spec 12992 12224 12993
subst 14649 14650 14555 14666 14667
refl 14600
law 14669
subst 14648 14598 14555 14668 14670
subst 14604 14605 14561 14646 14671
spec 14521 14555 14522
subst 14559 14600 14561 14672 14673
subst 14559 14561 14386 14597 14674
* 3591 2113
* 5658 14223
= 14677 13065
= 14223 1
* 5658 5
* 4581 17
= 14681 1
+ 342 148
+ 2187 146
= 14684 1
+ 5 148
+ 17 146
= 14687 25
refl 14686
law 14689
subst 14688 148 12224 12926 14690
+ 1 146
= 14684 14692
refl 14683
law 14694
subst 14693 342 5 12985 14695
subst 14685 14686 14555 14691 14696
spec 13085 5 13086
subst 14682 14683 14555 14697 14698
= 14223 13523
refl 2113
law 14701
subst 14700 246 5658 5700 14702
subst 14679 14680 14555 14699 14703
refl 14676
law 14705
subst 14678 2113 14555 14704 14706
* 1 14223
= 14373 14708
refl 14367
law 14710
subst 14709 168 3591 14541 14711
subst 14375 14676 14556 14707 14712
subst 14375 14556 14386 14675 14713
subst 14375 14386 14377 14554 14714
subst 14375 14377 10074 14383 14715
subst 14374 14367 10074 14716 14711
* 10565 1
= 14718 14249
= 1 14370
= 14370 1
* 567 246
* 14722 10074
* 515 223
* 14724 10565
* 1 10565
= 14725 14726
= 6115 14307
spec 66 567 1702
spec 14728 246 14729
refl 14723
law 14731
subst 14727 14722 10074 14730 14732
= 1 14725
* 14724 1
* 515 234
= 14735 14736
* 655 5
* 14738 1
* 655 59
= 14739 14740
all 14741
spec 86 567 1702
spec 14742 246 14743
spec 14737 10074 14744
subst 14734 14723 14368 14745 14732
subst 14721 14723 14190 14733 14746
refl 14368
law 14748
subst 14720 14368 14190 14747 14749
refl 14191
law 14751
subst 14719 14190 14368 14750 14752
subst 14372 10074 14367 14717 14753
* 14223 1
* 8500 14755
* 14373 6115
= 14756 14757
* 8519 59
* 655 1
* 231 14760
= 14759 14761
all 14762
* 7652 59
* 664 70
= 14764 14765
all 14766
all 14767
spec 879 168 1702
spec 14768 567 14769
spec 14763 2113 14770
spec 14758 14232 14771
subst 14366 14369 14191 14754 14772
refl 14253
law 14774
subst 14365 14253 14191 14773 14775
refl 14247
law 14777
subst 14364 14191 14253 14776 14778
subst 14252 14255 14238 14362 14779
+ 14244 1
= 14245 14781
refl 14243
law 14783
subst 14782 14189 14192 1702 14784
subst 14246 14247 14238 14780 14785
+ 14225 1
* 10566 14787
+ 14244 14340
= 14788 14789
* 14213 8
+ 14214 14346
= 14791 14792
all 14793
spec 74 10075 1702
spec 14794 14233 14795
spec 14790 1 14796
subst 14241 14243 14238 14786 14797
mp 14239 14240 14798
intro 14799
mp 14231 14235 14800
intro 14801
mp 14222 1702 14802
intro 14803
gen 14804
mp 14195 14211 14805
intro 14806
dne 14807
mp 14188 1702 14808
intro 14809
gen 14810
mp 14088 14179 14811
intro 14812
dne 14813
mp 14085 1702 14814
intro 14815
gen 14816
mp 218 1702 14817
intro 14818
dne 14819
intro 14820
intro 14821
intro 14822
intro 14823
gen 14824
gen 14825
gen 14826
gen 14827
mp 921 14075 14828
intro 14829
* 1637 69
= 14831 1
* 112 83
* 112 69
* 127 14834
= 14835 1
* 112 12528
* 146 148
= 1 14838
spec 14445 70 14446
refl 875
law 14841
subst 14839 875 14837 14840 14842
= 14835 1746
= 14834 1
* 17 148
= 1 14846
= 14846 1
= 14846 70
refl 12528
law 14850
subst 14849 70 13523 13643 14851
subst 14848 14018 13881 14039 14852
subst 14847 12528 13881 14853 14851
* 17 64
= 14415 1
* 1 69
= 14424 59
refl 14857
law 14859
subst 14858 69 12246 13786 14860
* 13523 5
spec 13635 5 13636
* 70 5
= 14436 13523
refl 14864
law 14866
subst 14865 70 13523 13643 14867
= 1 14436
spec 13618 5 13648
subst 14869 14864 14855 14870 14867
subst 14856 14864 14862 14868 14871
subst 14856 14862 14857 14863 14872
subst 14856 14857 13881 14861 14873
= 14834 817
refl 83
law 14876
subst 14875 59 64 13611 14877
subst 14845 14855 13881 14874 14878
subst 14845 13881 12528 14854 14879
refl 14833
law 14881
subst 14844 83 12528 14880 14882
subst 14836 14837 875 14843 14883
spec 12900 59 12903
subst 14832 14833 875 14884 14885
gen 14886
gen 14887
gen 14888
gen 14889
mp 880 14830 14890
intro 14891
spec 862 1 1702
mp 808 14893 1702
* 168 1
* 17 1686
s 14896
= 14895 14897
imp 14898 89
all 14899
imp 14900 89
s 59
* 6 14902
= 14903 866
spec 14899 14902 1702
s 64
* 193 14906
* 1 1
* 1 14908
s 14909
= 14907 14910
subst 2244 5 193 1702 2338
* 6 5
s 14913
* 3451 14914
= 14915 1
+ 14908 14909
+ 14908 14917
+ 14908 14918
+ 1 14919
+ 1 14920
+ 1 14921
+ 51 14922
+ 51 14923
* 193 193
* 193 14925
s 14926
* 6 6
* 6 14928
s 14929
= 1 14930
= 14930 1
+ 14923 51
+ 864 865
+ 864 14934
+ 864 14935
+ 5 14936
+ 5 14937
+ 5 14938
+ 51 14939
+ 14940 51
= 14941 1
+ 14922 51
+ 51 14943
+ 14939 51
+ 51 14945
= 14946 341
= 14945 1
+ 51 14921
+ 1 14949
spec 13022 14921 13024
+ 14921 51
+ 1 14952
+ 14938 51
+ 5 14954
= 14955 8
= 14954 1
+ 51 14920
+ 1 14958
spec 13022 14920 13024
+ 14920 51
+ 1 14961
+ 14937 51
+ 5 14963
= 14964 8
= 14963 1
+ 51 14919
+ 1 14967
spec 13022 14919 13024
+ 14919 51
+ 1 14970
+ 14936 51
+ 5 14972
= 14973 8
= 14972 1
+ 51 14918
+ 14908 14976
+ 864 341
+ 864 1
+ 51 14979
= 14978 14980
+ 1686 8
+ 1686 1
+ 5 14983
= 14982 14984
all 14985
spec 34 14908 1702
spec 14986 51 14987
spec 14981 14918 14988
+ 14918 51
+ 14908 14990
+ 14935 51
+ 864 14992
= 14993 14979
= 14992 1
+ 51 14917
+ 14908 14996
spec 14981 14917 14988
+ 14917 51
+ 14908 14999
+ 14934 51
+ 864 15001
= 15002 14979
= 15001 1
+ 51 14909
+ 14908 15005
spec 14981 14909 14988
+ 14909 51
+ 14908 15008
+ 865 51
+ 864 15010
= 15011 14979
+ 865 1
+ 1 865
= 15013 15014
spec 15 14909 1702
spec 15015 51 15016
refl 15009
law 15018
subst 15012 15008 15005 15017 15019
+ 14934 1
+ 864 15013
= 15021 15022
+ 1686 5
+ 15024 1
= 15025 14982
all 15026
spec 23 14908 1702
spec 15027 14909 15028
spec 15023 51 15029
subst 15004 15009 15006 15020 15030
subst 15004 15006 14996 15007 15031
refl 15000
law 15033
subst 15003 14999 14996 15032 15034
+ 14935 1
+ 864 15021
= 15036 15037
spec 15027 14917 15028
spec 15038 51 15039
subst 14995 15000 14997 15035 15040
subst 14995 14997 14976 14998 15041
refl 14991
law 15043
subst 14994 14990 14976 15042 15044
+ 14936 1
+ 864 15036
= 15046 15047
spec 15027 14918 15028
spec 15048 51 15049
subst 14975 14991 14977 15045 15050
subst 14975 14977 14967 14989 15051
refl 14971
law 15053
subst 14974 14970 14967 15052 15054
+ 14937 1
+ 5 15046
= 15056 15057
spec 22 14919 11597
spec 15058 51 15059
subst 14966 14971 14968 15055 15060
subst 14966 14968 14958 14969 15061
refl 14962
law 15063
subst 14965 14961 14958 15062 15064
+ 14938 1
+ 5 15056
= 15066 15067
spec 22 14920 11597
spec 15068 51 15069
subst 14957 14962 14959 15065 15070
subst 14957 14959 14949 14960 15071
refl 14953
law 15073
subst 14956 14952 14949 15072 15074
+ 14939 1
+ 5 15066
= 15076 15077
spec 22 14921 11597
spec 15078 51 15079
subst 14948 14953 14950 15075 15080
subst 14948 14950 14923 14951 15081
refl 14944
law 15083
subst 14947 14943 14923 15082 15084
+ 14940 1
+ 51 15076
= 15086 15087
spec 4254 14922 4255
spec 15088 51 15089
subst 14942 14944 14924 15085 15090
s 14923
= 1 14941
+ 14923 0
s 15094
+ 14940 0
s 15096
= 15097 193
add0 14923
law 15099
refl 15095
law 15101
subst 15098 15094 14923 15100 15102
addS 14923 0
law 15104
subst 14942 15095 15092 15103 15105
refl 14933
law 15107
subst 15093 14933 15092 15106 15108
= 14930 193
= 14929 1
+ 1 14908
+ 1 15112
+ 51 15113
* 341 15114
+ 5 864
+ 5 15116
+ 51 15117
* 2208 15118
= 15119 1
+ 1 14918
+ 15114 15121
+ 5 14935
+ 15118 15123
= 15124 1
+ 15113 15121
+ 51 15126
+ 15117 15123
+ 51 15128
= 15129 341
= 15128 1
+ 15112 15121
+ 1 15132
+ 15116 15123
+ 5 15134
= 15135 8
= 15134 1
+ 14908 15121
+ 1 15138
+ 864 15123
+ 5 15140
= 15141 8
+ 864 8
+ 5 14979
= 15143 15144
spec 14986 1 14987
spec 15145 14918 15146
refl 15139
law 15148
subst 15142 15138 14920 15147 15149
+ 15116 1
= 15151 15144
spec 22 14908 11597
spec 15152 15121 15153
subst 15137 15139 14921 15150 15154
refl 15133
law 15156
subst 15136 15132 14921 15155 15157
+ 15117 1
+ 5 15151
= 15159 15160
spec 22 15112 11597
spec 15161 15121 15162
subst 15131 15133 14922 15158 15163
refl 15127
law 15165
subst 15130 15126 14922 15164 15166
+ 15118 1
+ 51 15159
= 15168 15169
spec 4254 15113 4255
spec 15170 15121 15171
subst 15125 15127 14923 15167 15172
* 51 15114
* 1 15114
+ 15174 15175
* 51 15118
* 5 15118
+ 15177 15178
= 15179 1
+ 15114 15175
+ 15118 15178
= 15182 15168
= 15178 1
* 1 15113
+ 52 15185
* 5 15117
+ 11647 15187
= 15188 1
+ 1 15185
+ 5 15187
= 15191 8
= 15187 1
* 1 15112
+ 14908 15194
* 5 15116
+ 864 15196
= 15197 14979
* 5 8
+ 864 59
= 15199 15200
spec 73 1 11700
spec 15201 14908 15202
refl 15195
law 15204
subst 15198 15194 14917 15203 15205
spec 15201 15112 15202
subst 15193 15195 14918 15206 15207
refl 15190
law 15209
subst 15192 15185 14918 15208 15210
+ 1 15187
= 15188 15212
refl 15186
law 15214
subst 15213 52 1 11708 15215
subst 15189 15190 15121 15211 15216
spec 11715 15113 11716
subst 15184 15186 15121 15217 15218
refl 15181
law 15220
subst 15183 15175 15121 15219 15221
+ 1 15178
= 15179 15223
= 15177 1
* 51 15113
+ 6807 15226
* 51 15117
+ 6807 15228
= 15229 1
+ 51 15226
+ 51 15228
= 15232 341
= 15228 1
* 51 15112
+ 55 15235
* 51 15116
+ 342 15237
= 15238 1
+ 1 15235
+ 5 15237
= 15241 8
= 15237 1
* 51 14908
+ 55 15244
* 51 864
+ 342 15246
= 15247 1
+ 1 15244
+ 5 15246
= 15250 8
spec 56 14908 1702
refl 15249
law 15253
subst 15251 15244 14908 15252 15254
+ 1 15246
= 15247 15256
refl 15245
law 15258
subst 15257 55 1 12155 15259
subst 15248 15249 15112 15255 15260
spec 6960 1 6961
spec 6959 14908 15262
subst 15243 15245 15112 15261 15263
refl 15240
law 15265
subst 15242 15235 15112 15264 15266
+ 1 15237
= 15238 15268
refl 15236
law 15270
subst 15269 55 1 12155 15271
subst 15239 15240 15113 15267 15272
spec 6959 15112 15262
subst 15234 15236 15113 15273 15274
refl 15231
law 15276
subst 15233 15226 15113 15275 15277
+ 1 15228
= 15229 15279
refl 15227
law 15281
subst 15280 6807 51 6903 15282
subst 15230 15231 15114 15278 15283
spec 6956 15113 6962
subst 15225 15227 15114 15284 15285
refl 15176
law 15287
subst 15224 15174 15114 15286 15288
subst 15180 15181 15122 15222 15289
spec 2212 1 2213
spec 2211 15114 15291
subst 15120 15176 15122 15290 15292
subst 15120 15122 14923 15173 15293
* 341 14925
* 2208 14928
= 15296 2209
= 14928 1
* 341 341
* 2208 2208
= 15300 1
+ 341 15112
spec 4253 15112 14147
* 1 341
+ 6954 15304
* 51 2208
* 5 2208
+ 15306 15307
= 15308 1
+ 341 15304
+ 2208 15307
= 15311 4251
= 15307 1
+ 52 14908
+ 11647 864
+ 1 864
= 15315 15316
refl 15314
law 15318
subst 15317 52 1 11708 15319
spec 11715 1 11716
subst 15313 15314 15112 15320 15321
refl 15310
law 15323
subst 15312 15304 15112 15322 15324
+ 1 15307
= 15308 15326
= 15306 1
+ 6807 342
= 15329 1
+ 51 55
+ 51 342
= 15332 341
refl 15331
law 15334
subst 15333 55 1 12155 15335
+ 1 342
= 15329 15337
refl 6955
law 15339
subst 15338 6807 51 6903 15340
subst 15330 15331 341 15336 15341
spec 6956 1 6962
subst 15328 6955 341 15342 15343
refl 15305
law 15345
subst 15327 6954 341 15344 15346
subst 15309 15310 15302 15325 15347
spec 2211 341 15291
subst 15301 15305 15302 15348 15349
subst 15301 15302 15114 15303 15350
* 341 193
* 2208 6
= 15353 2209
refl 15352
law 15355
subst 15354 193 341 14168 15356
* 1 6
= 14928 15358
refl 14925
law 15360
subst 15359 193 341 14168 15361
subst 15298 15352 15299 15357 15362
subst 15298 15299 15114 15351 15363
refl 15295
law 15365
subst 15297 14925 15114 15364 15366
* 1 14928
= 14929 15368
refl 14926
law 15370
subst 15369 193 341 14168 15371
subst 15111 15295 15115 15367 15372
subst 15111 15115 14923 15294 15373
refl 14927
law 15375
subst 15110 14926 14923 15374 15376
subst 14932 15092 14933 15109 15377
subst 14932 14933 14924 15091 15378
subst 14931 14927 14924 15379 15376
+ 51 15112
* 6931 15381
+ 51 2208
+ 51 15116
* 15383 15384
= 15385 1
+ 1 15121
+ 51 15387
+ 15381 15388
+ 5 15123
+ 51 15390
+ 15384 15391
= 15392 1
+ 15112 15388
+ 51 15394
+ 15116 15391
+ 51 15396
= 15397 341
= 15396 1
+ 14908 15388
+ 1 15400
+ 864 15391
+ 5 15402
= 15403 8
= 15402 1
+ 14908 15387
+ 51 15406
+ 864 15390
+ 51 15408
= 15409 341
= 15408 1
spec 15145 15121 15146
subst 15411 15139 14921 15150 15412
refl 15407
law 15414
subst 15410 15406 14921 15413 15415
spec 14981 15387 14988
subst 15405 15407 14949 15416 15417
refl 15401
law 15419
subst 15404 15400 14949 15418 15420
spec 15152 15388 15153
subst 15399 15401 14950 15421 15422
subst 15399 14950 14923 14951 15423
refl 15395
law 15425
subst 15398 15394 14923 15424 15426
+ 15384 1
+ 51 15151
= 15428 15429
spec 4254 15112 4255
spec 15430 15388 15431
subst 15393 15395 14924 15427 15432
* 51 15381
* 341 15381
+ 15434 15435
* 51 15384
* 2208 15384
+ 15437 15438
= 15439 1
+ 15381 15435
+ 15384 15438
= 15442 15428
= 15438 1
+ 1 14917
+ 15381 15445
+ 5 14934
+ 15384 15447
= 15448 1
+ 15112 15445
+ 51 15450
+ 15116 15447
+ 51 15452
= 15453 341
= 15452 1
+ 14908 15445
+ 1 15456
+ 864 15447
+ 5 15458
= 15459 8
spec 15145 14917 15146
refl 15457
law 15462
subst 15460 15456 15121 15461 15463
spec 15152 15445 15153
subst 15455 15457 15387 15464 15465
refl 15451
law 15467
subst 15454 15450 15387 15466 15468
spec 15430 15445 15431
subst 15449 15451 15388 15469 15470
* 1 15381
+ 15434 15472
* 5 15384
+ 15437 15474
= 15475 1
+ 15381 15472
+ 15384 15474
= 15478 15428
= 15474 1
+ 52 15194
+ 11647 15196
= 15482 1
+ 1 15194
+ 5 15196
= 15485 8
refl 15484
law 15487
subst 15486 15194 14917 15203 15488
+ 1 15196
= 15482 15490
refl 15481
law 15492
subst 15491 52 1 11708 15493
subst 15483 15484 15445 15489 15494
spec 11715 15112 11716
subst 15480 15481 15445 15495 15496
refl 15477
law 15498
subst 15479 15472 15445 15497 15499
+ 1 15474
= 15475 15501
= 15437 1
+ 6807 15235
+ 6807 15237
= 15505 1
+ 51 15235
+ 51 15237
= 15508 341
refl 15507
law 15510
subst 15509 15235 15112 15264 15511
= 15505 15268
refl 15504
law 15514
subst 15513 6807 51 6903 15515
subst 15506 15507 15381 15512 15516
spec 6956 15112 6962
subst 15503 15504 15381 15517 15518
refl 15473
law 15520
subst 15502 15434 15381 15519 15521
subst 15476 15477 15446 15500 15522
spec 2211 15381 15291
subst 15444 15473 15446 15523 15524
subst 15444 15446 15388 15471 15525
refl 15441
law 15527
subst 15443 15435 15388 15526 15528
+ 1 15438
= 15439 15530
refl 15436
law 15532
subst 15531 15434 15381 15519 15533
subst 15440 15441 15389 15529 15534
* 15383 1
+ 55 2209
= 15536 15537
spec 2212 341 2213
spec 15538 15381 15539
subst 15386 15436 15389 15535 15540
subst 15386 15389 14924 15433 15541
* 193 1
s 15543
* 6931 15544
* 15383 14914
= 15546 15536
= 14914 1
+ 15112 51
+ 15116 51
= 15550 1
+ 51 14908
+ 1 15552
spec 13022 14908 13024
+ 14908 51
+ 1 15555
+ 864 51
+ 5 15557
= 15558 8
= 14979 15316
spec 15 14908 1702
spec 15560 51 15561
refl 15556
law 15563
subst 15559 15555 15552 15562 15564
spec 15152 51 15153
subst 15551 15556 15553 15565 15566
subst 15551 15553 15381 15554 15567
s 15112
= 1 15550
+ 15112 0
s 15571
+ 15116 0
s 15573
= 15574 193
add0 15112
law 15576
refl 15572
law 15578
subst 15575 15571 15112 15577 15579
addS 15112 0
law 15581
subst 15551 15572 15569 15580 15582
refl 15549
law 15584
subst 15570 15549 15569 15583 15585
= 14914 193
= 14913 1
* 341 1
* 2208 5
= 15590 1
+ 55 14908
+ 342 864
= 15593 15316
refl 15592
law 15595
subst 15594 55 1 12155 15596
spec 2211 1 15291
subst 15591 15592 15112 15597 15598
= 14913 64
refl 15543
law 15601
subst 15600 193 341 14168 15602
subst 15588 15589 15112 15599 15603
refl 15544
law 15605
subst 15587 15543 15112 15604 15606
subst 15548 15569 15549 15586 15607
subst 15548 15549 15381 15568 15608
refl 15545
law 15610
subst 15547 15544 15381 15609 15611
* 1 14914
= 14915 15613
s 193
= 3451 1
+ 341 51
+ 2208 51
= 15618 1
+ 51 7083
+ 51 14120
= 15621 341
refl 15620
law 15623
subst 15622 7083 341 14152 15624
spec 4253 51 14147
subst 15619 15620 6931 15625 15626
s 341
= 1 15618
+ 341 0
s 15630
+ 2208 0
s 15632
= 15633 193
add0 341
law 15635
refl 15631
law 15637
subst 15634 15630 341 15636 15638
addS 341 0
law 15640
subst 15619 15631 15628 15639 15641
refl 15617
law 15643
subst 15629 15617 15628 15642 15644
= 3451 193
refl 15615
law 15647
subst 15646 193 341 14168 15648
subst 15616 15628 15617 15645 15649
subst 15616 15617 6931 15627 15650
* 15615 15544
refl 15652
law 15653
subst 15614 15615 6931 15651 15654
subst 14916 15545 15382 15612 15655
subst 14916 15382 14924 15542 15656
subst 14916 14924 14927 15380 15657
subst 14911 193 5 14912 15658
mp 14904 14905 15659
intro 15660
mp 14901 1702 15661
intro 15662
gen 15663
mp 196 14894 15664
intro 15665
dne 15666
intro 15667
gen 15668
mp 872 14892 15669
intro 15670
spec 198 1 1702
= 0 1
imp 15673 89
imp 808 15674
spec 189 0 1702
spec 15675 1 15676
mp 808 15677 1702
subst 4543 1 0 1702 4547
mp 15673 15678 15679
intro 15680
mp 192 15672 15681
intro 15682
gen 15683
mp 863 15671 15684
intro 15685
= 8 246
imp 15687 89
all 15688
imp 15689 89
imp 15690 847
imp 808 15691
all 15692
imp 15693 851
imp 15694 89
imp 15695 89
imp 808 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 859 15701
all 15702
= 8 0
imp 15704 89
all 15705
imp 15706 89
imp 15707 847
imp 808 15708
all 15709
imp 15710 200
imp 15711 89
imp 15712 89
imp 808 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
ind 859
= 59 168
imp 15720 89
all 15721
imp 15722 89
imp 15707 15723
imp 808 15724
all 15725
imp 102 89
imp 15726 15727
imp 15728 89
imp 15729 89
imp 490 15730
imp 15731 89
spec 15716 193 1702
mp 490 1702 14090
= 341 0
imp 15735 89
all 15736
imp 15737 89
spec 181 0 1702
imp 108 808
imp 804 15740
all 15741
spec 125 51 1702
spec 15742 1 15743
spec 15741 0 15744
mp 808 15745 1702
mp 15707 15746 1702
mp 15738 15739 15747
intro 15748
dne 15749
intro 15750
intro 15751
gen 15752
mp 15726 1702 15753
mp 102 15754 10953
intro 15755
mp 15729 15734 15756
intro 15757
mp 15732 15733 15758
intro 15759
mp 15718 15719 15760
= 8 223
imp 15762 89
all 15763
imp 15764 89
imp 15765 847
imp 808 15766
all 15767
imp 1064 89
imp 15768 15769
imp 15770 89
imp 15771 89
imp 808 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
* 5 168
= 341 15778
imp 15779 89
all 15780
imp 15781 89
* 17 246
= 59 15783
imp 15784 89
all 15785
imp 15786 89
imp 15690 15787
imp 808 15788
all 15789
= 113 15778
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15790 15795
imp 15796 89
imp 15797 89
imp 15782 15798
imp 15799 89
spec 15775 15358 1702
= 341 168
imp 15802 89
all 15803
imp 15804 89
spec 815 1 1702
spec 814 6 15806
mp 808 15807 1702
spec 490 5 1702
mp 15805 15808 15809
mp 15782 1702 15810
= 1 168
imp 15812 89
= 70 112
imp 15814 89
all 15815
imp 15816 89
= 70 148
imp 15818 89
all 15819
imp 15820 89
imp 15817 15821
spec 828 1 1702
spec 827 5 15823
spec 15822 168 15824
imp 888 936
imp 808 15826
spec 15827 1 1702
mp 808 15828 1702
spec 830 17 13403
spec 209 168 13401
mp 15690 15831 1702
mp 15813 15832 1702
mp 263 15830 15833
mp 843 15829 15834
mp 847 15825 15835
mp 15787 1702 15836
intro 15837
= 64 15778
spec 15785 5 1702
= 13523 15783
subst 4543 1 168 1702 4547
* 1 246
= 251 15843
spec 66 168 1702
spec 15844 5 15845
subst 15841 168 1 15842 15846
mp 15839 15840 15847
intro 15848
mp 15787 1702 15849
intro 15850
mp 15813 15838 15851
intro 15852
dne 15853
intro 15854
intro 15855
gen 15856
mp 15790 1702 15857
= 8 15778
imp 15859 89
all 15860
imp 15861 89
spec 10030 1 10031
spec 1854 15358 15863
mp 121 15864 1702
spec 838 1 1702
spec 837 6 15866
mp 15805 15867 15809
mp 15862 15865 15868
mp 15794 15858 15869
intro 15870
mp 15797 15811 15871
intro 15872
mp 15800 15801 15873
intro 15874
intro 15875
mp 121 1702 1702
intro 15877
intro 15878
mp 852 1702 15879
intro 15880
dne 15881
mp 121 15876 15882
intro 15883
mp 850 1702 1702
intro 15885
intro 15886
mp 852 1702 15887
intro 15888
dne 15889
mp 850 15884 15890
intro 15891
mp 853 1702 1702
intro 15893
intro 15894
mp 855 1702 15895
intro 15896
dne 15897
mp 853 15892 15898
intro 15899
mp 855 1702 10202
intro 15901
dne 15902
mp 808 15900 15903
intro 15904
mp 856 15905 1702
mp 15777 1702 15906
intro 15907
gen 15908
mp 858 1702 15909
intro 15910
dne 15911
intro 15912
gen 15913
mp 15703 15761 15914
gen 15915
mp 861 15686 15916
intro 15917
+ 4554 1
= 15919 69
imp 15920 89
all 15921
imp 15922 89
= 25 4554
imp 15924 89
all 15925
imp 15926 89
= 113 4549
imp 15928 89
all 15929
imp 15930 89
+ 4549 1
= 15932 5
imp 15933 89
all 15934
imp 15935 89
imp 15936 121
imp 15931 15937
spec 1855 11647 1856
spec 15938 59 15939
= 5 11647
imp 2299 121
spec 110 5 1702
spec 15942 11647 15943
= 1 4554
refl 11647
law 15946
subst 15945 11647 5 11672 15947
mp 15941 15944 15948
mp 15927 15940 15949
= 15932 148
imp 15951 89
all 15952
imp 15953 89
imp 808 15954
imp 13210 15955
= 147 1692
imp 15957 89
all 15958
imp 15959 89
imp 108 15960
imp 11173 15961
all 15962
= 1691 112
imp 15964 89
all 15965
imp 15966 89
+ 5280 1
= 15968 148
imp 15969 89
all 15970
imp 15971 89
imp 108 15972
imp 15967 15973
all 15974
all 15975
spec 157 5 1702
spec 15976 5 15977
spec 15963 51 15978
spec 15956 1 15979
mp 10237 15980 10239
mp 808 15981 1702
mp 15923 15950 15982
intro 15983
gen 15984
gen 15985
mp 839 15918 15986
intro 15987
+ 3603 1
= 15989 14120
imp 15990 89
all 15991
imp 15992 89
= 3617 18
imp 15994 89
all 15995
imp 15996 89
imp 15997 1852
all 15998
spec 166 5 1702
spec 15999 1 16000
spec 164 51 16001
= 169 14120
imp 16003 89
all 16004
imp 16005 89
= 15989 168
imp 16007 89
all 16008
imp 16009 89
+ 3605 1
= 16011 246
imp 16012 89
all 16013
imp 16014 89
= 16011 5
imp 16016 89
all 16017
imp 16018 89
imp 10302 16019
imp 16015 16020
+ 4584 1
= 16022 17
imp 16023 89
all 16024
imp 16025 89
= 16022 5
imp 16027 89
all 16028
imp 16029 89
imp 108 16030
imp 16026 16031
all 16032
spec 125 14120 1702
spec 16033 6 16034
spec 16021 7083 16035
= 14120 6
imp 14123 16019
spec 110 14120 1702
spec 16038 6 16039
refl 6
law 16041
subst 15812 6 2208 14140 16042
subst 14123 2208 6 16043 14121
mp 16037 16040 16044
mp 16010 16036 16045
= 7 14120
imp 16047 89
all 16048
imp 16049 89
= 419 168
imp 16051 89
all 16052
imp 16053 89
imp 186 10302
imp 16054 16055
spec 10311 193 10312
spec 16056 7083 16057
mp 173 16058 1702
= 193 7083
imp 14150 186
spec 110 193 1702
spec 16061 7083 16062
subst 14153 7083 341 14152 14166
subst 14150 341 7083 16064 14168
mp 16060 16063 16065
mp 16050 16059 16066
mp 16006 16046 16067
mp 15993 16002 16068
intro 16069
gen 16070
gen 16071
mp 832 15988 16072
intro 16073
= 1746 873
imp 16075 89
all 16076
imp 16077 89
* 112 64
= 16079 69
spec 16076 64 1702
* 127 12246
= 16082 1
* 817 5
* 1692 17
= 16085 13523
refl 16084
law 16087
subst 16086 817 17 1702 16088
= 1 16085
spec 12901 1 12902
spec 12458 5 16091
subst 16090 16084 16079 16092 16088
subst 16083 16084 69 16089 16093
mp 16080 16081 16094
intro 16095
mp 16078 1702 16096
intro 16097
gen 16098
mp 820 1702 16099
intro 16100
dne 16101
intro 16102
gen 16103
gen 16104
gen 16105
mp 829 16074 16106
intro 16107
+ 6807 1
= 16109 69
imp 16110 89
all 16111
imp 16112 89
= 341 6807
imp 16114 89
all 16115
imp 16116 89
= 16109 5
imp 16118 89
all 16119
imp 16120 89
imp 16121 808
imp 16117 16122
spec 15742 6807 15743
spec 16123 59 16124
= 51 6807
= 51 1
imp 16127 808
spec 110 51 1702
spec 16128 6807 16129
= 1 6807
refl 6807
law 16132
subst 16131 6807 51 6903 16133
mp 16126 16130 16134
mp 16117 16125 16135
= 16109 148
imp 16137 89
all 16138
imp 16139 89
imp 808 16140
imp 998 16141
= 11188 1692
imp 16143 89
all 16144
imp 16145 89
imp 108 16146
imp 884 16147
all 16148
spec 11203 5 11204
spec 16149 51 16150
spec 16142 1 16151
mp 804 16152 1702
mp 808 16153 1702
mp 16113 16136 16154
intro 16155
intro 16156
gen 16157
gen 16158
mp 816 16108 16159
intro 16160
spec 798 1 1702
mp 724 1702 1702
intro 16163
intro 16164
mp 797 16162 16165
intro 16166
dne 16167
gen 16168
mp 800 16161 16169
intro 16170
= 224 1236
imp 16172 89
all 16173
imp 16174 89
+ 1241 127
= 17 16176
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 16175 16181
imp 16182 89
imp 16183 89
imp 1230 16184
imp 16185 89
imp 16186 89
imp 373 16187
imp 16188 89
imp 16189 89
imp 356 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 3292 104
imp 16198 16199
all 16200
all 16201
imp 16202 89
imp 795 16203
imp 16204 89
imp 798 16205
all 16206
imp 446 104
imp 3504 16208
all 16209
all 16210
= 224 360
imp 16212 89
all 16213
imp 16214 89
+ 365 127
= 17 16216
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 16215 16221
imp 16222 89
imp 16223 89
imp 456 16224
imp 16225 89
imp 16226 89
imp 373 16227
imp 16228 89
imp 16229 89
imp 356 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 483 104
imp 16238 16239
all 16240
all 16241
imp 16242 89
imp 16211 16243
imp 16244 89
ind 798
spec 447 1 1702
mp 446 16247 1702
subst 4543 1 0 16248 4547
subst 2299 0 1 16249 4538
intro 16250
intro 16251
gen 16252
gen 16253
mp 16211 1702 16254
spec 485 5 1702
mp 16238 16256 1702
subst 2299 51 1 4548 16257
intro 16258
intro 16259
gen 16260
gen 16261
mp 16242 16255 16262
intro 16263
mp 16245 16246 16264
mp 795 1702 1702
intro 16266
intro 16267
mp 797 1702 16268
intro 16269
dne 16270
mp 795 1702 16271
= 112 8
imp 16273 89
imp 3886 16274
imp 16275 89
imp 16276 89
imp 3859 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 4889 640
imp 16285 89
imp 16286 89
imp 1935 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 1403 16295
spec 653 17 1702
spec 16296 5 16297
mp 16198 16298 1702
= 112 17
= 127 8
imp 16301 89
imp 2013 16302
imp 16303 89
imp 16304 89
imp 4960 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
all 16311
= 1309 3383
imp 16313 89
all 16314
imp 16315 89
+ 3388 225
= 17 16317
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 16316 16322
imp 16323 89
imp 16324 89
imp 3380 16325
imp 16326 89
imp 16327 89
imp 373 16328
imp 16329 89
imp 16330 89
imp 356 16331
imp 16332 89
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 2096 640
imp 16340 89
imp 16341 89
imp 2056 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 5456 16350
spec 653 127 1702
spec 16351 17 16352
mp 16339 16353 1702
= 127 112
= 225 127
= 1274 1
subst 10983 127 8 1702 10985
= 1777 18
= 2112 1946
imp 16360 89
all 16361
imp 16362 89
+ 1951 567
= 17 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16363 16369
imp 16370 89
imp 16371 89
imp 1944 16372
imp 16373 89
imp 16374 89
imp 373 16375
imp 16376 89
imp 16377 89
imp 356 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
= 2567 2028
imp 16387 89
all 16388
imp 16389 89
+ 2033 515
= 17 16391
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 16390 16396
imp 16397 89
imp 16398 89
imp 2024 16399
imp 16400 89
imp 16401 89
imp 373 16402
imp 16403 89
imp 16404 89
imp 356 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 2328 10783
imp 16413 16414
= 375 2856
imp 16416 89
all 16417
imp 16418 89
imp 16419 414
all 16420
all 16421
all 16422
* 1859 5
s 16424
= 224 16425
imp 16426 89
all 16427
imp 16428 89
* 1 16425
+ 16430 127
= 17 16431
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 16429 16436
imp 16437 89
imp 16438 89
imp 16423 16439
imp 16440 89
imp 16441 89
imp 373 16442
imp 16443 89
imp 16444 89
imp 356 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
= 419 16425
imp 16454 89
all 16455
imp 16456 89
+ 16430 112
= 17 16458
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
imp 16457 16463
imp 16464 89
imp 16465 89
imp 16423 16466
imp 16467 89
imp 16468 89
imp 373 16469
imp 16470 89
imp 16471 89
imp 356 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 104
imp 16453 16481
all 16482
all 16483
= 375 8734
imp 16485 89
all 16486
imp 16487 89
imp 16488 414
all 16489
all 16490
all 16491
* 4890 5
s 16493
= 224 16494
imp 16495 89
all 16496
imp 16497 89
* 1 16494
+ 16499 127
= 17 16500
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 16498 16505
imp 16506 89
imp 16507 89
imp 16492 16508
imp 16509 89
imp 16510 89
imp 373 16511
imp 16512 89
imp 16513 89
imp 356 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
= 419 16494
imp 16523 89
all 16524
imp 16525 89
+ 16499 112
= 17 16527
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 16526 16532
imp 16533 89
imp 16534 89
imp 16492 16535
imp 16536 89
imp 16537 89
imp 373 16538
imp 16539 89
imp 16540 89
imp 356 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
imp 16549 104
imp 16522 16550
all 16551
all 16552
imp 16553 89
imp 16484 16554
mp 16484 1702 1702
intro 16556
intro 16557
mp 16555 1702 16558
intro 16559
dne 16560
spec 16483 112 16561
spec 16415 5 16562
mp 16386 16563 1702
mp 4960 16564 1702
refl 112
law 16566
subst 13357 112 5 16565 16567
= 25 18
= 1309 1985
imp 16570 89
all 16571
imp 16572 89
+ 1990 225
= 17 16574
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
imp 16573 16579
imp 16580 89
imp 16581 89
imp 1983 16582
imp 16583 89
imp 16584 89
imp 373 16585
imp 16586 89
imp 16587 89
imp 356 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
= 2112 2068
imp 16597 89
all 16598
imp 16599 89
+ 2073 567
= 17 16601
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
imp 16600 16606
imp 16607 89
imp 16608 89
imp 2065 16609
imp 16610 89
imp 16611 89
imp 373 16612
imp 16613 89
imp 16614 89
imp 356 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
all 16621
imp 16622 89
imp 2096 8967
imp 16623 16624
mp 16553 1702 1702
intro 16626
intro 16627
mp 16555 1702 16628
intro 16629
dne 16630
spec 16552 17 16631
spec 16625 1 16632
mp 16596 16633 1702
mp 2013 16634 1702
subst 3184 17 1 16635 3459
subst 16569 1 17 16636 2344
subst 16359 5 112 16568 16637
subst 16357 8 127 16358 16638
subst 9087 1708 127 16639 1702
intro 16640
mp 16301 1702 1702
intro 16642
intro 16643
mp 16303 1702 16644
intro 16645
dne 16646
mp 16301 16641 16647
intro 16648
mp 2013 1702 1702
intro 16650
intro 16651
mp 16303 1702 16652
intro 16653
dne 16654
mp 2013 16649 16655
intro 16656
mp 16304 1702 1702
intro 16658
intro 16659
mp 16306 1702 16660
intro 16661
dne 16662
mp 16304 16657 16663
intro 16664
mp 4960 1702 1702
intro 16666
intro 16667
mp 16306 1702 16668
intro 16669
dne 16670
mp 4960 16665 16671
intro 16672
mp 16307 16673 1702
mp 16356 1702 16674
intro 16675
gen 16676
mp 16309 1702 16677
intro 16678
dne 16679
mp 16355 1702 16680
intro 16681
gen 16682
mp 16312 16354 16683
intro 16684
dne 16685
intro 16686
mp 16273 1702 1702
intro 16688
intro 16689
mp 16275 1702 16690
intro 16691
dne 16692
mp 16273 16687 16693
intro 16694
mp 3886 1702 1702
intro 16696
intro 16697
mp 16275 1702 16698
intro 16699
dne 16700
mp 3886 16695 16701
intro 16702
mp 16276 1702 1702
intro 16704
intro 16705
mp 16278 1702 16706
intro 16707
dne 16708
mp 16276 16703 16709
intro 16710
mp 3859 1702 1702
intro 16712
intro 16713
mp 16278 1702 16714
intro 16715
dne 16716
mp 3859 16711 16717
intro 16718
mp 16279 16719 1702
mp 16300 1702 16720
intro 16721
gen 16722
mp 16281 1702 16723
intro 16724
dne 16725
mp 37 1702 16726
intro 16727
gen 16728
mp 16284 16299 16729
intro 16730
dne 16731
intro 16732
intro 16733
gen 16734
gen 16735
mp 16202 16272 16736
intro 16737
intro 16738
gen 16739
mp 16207 16265 16740
mp 799 16171 16741
intro 16742
imp 16284 89
imp 4889 16302
imp 16745 89
imp 16746 89
imp 1935 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
= 225 8
imp 16756 89
imp 2013 16757
imp 16758 89
imp 16759 89
imp 4960 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
* 608 112
s 16769
= 7 16770
imp 16771 89
all 16772
imp 16773 89
* 1 16770
+ 16775 5
= 127 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16774 16781
imp 16782 89
imp 16783 89
all 16784
imp 1173 89
all 16786
imp 16787 89
= 567 285
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 283 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
all 16798
spec 513 17 1702
spec 16799 5 16800
spec 16788 223 16801
= 567 8
imp 16803 89
imp 2096 16804
imp 16805 89
imp 16806 89
imp 2056 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
= 225 25
imp 16816 89
imp 2013 16817
imp 16818 89
imp 16819 89
imp 1974 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
spec 16813 5 1702
spec 16823 1 1702
= 225 349
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 347 16832
imp 16833 89
= 225 366
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 364 16839
imp 16840 89
= 655 314
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 312 16846
imp 16847 89
= 655 387
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 385 16853
imp 16854 89
= 655 405
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 403 16860
imp 16861 89
imp 16855 16862
imp 16848 16863
imp 3300 16864
all 16865
all 16866
all 16867
= 225 7433
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
imp 7432 16873
imp 16874 89
imp 16875 89
imp 16868 16876
imp 16877 89
imp 16878 89
imp 16841 16879
imp 16880 89
imp 16881 89
imp 16834 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
spec 1933 112 1702
s 2189
= 341 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 0
= 127 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
= 358 3585
imp 16903 89
all 16904
imp 16905 89
* 1 3585
+ 16907 51
= 127 16908
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
imp 16906 16913
imp 16914 89
= 169 10075
imp 16916 89
all 16917
imp 16918 89
+ 10080 17
= 515 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16919 16925
imp 16926 89
* 374 567
s 16928
= 7 16929
imp 16930 89
all 16931
imp 16932 89
* 1 16929
+ 16934 5
= 515 16935
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 16933 16940
imp 16941 89
* 397 567
s 16943
= 396 16944
imp 16945 89
all 16946
imp 16947 89
* 1 16944
+ 16949 18
= 515 16950
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
imp 16948 16955
imp 16956 89
imp 16942 16957
imp 16927 16958
imp 562 16959
all 16960
all 16961
all 16962
* 568 112
s 16964
= 169 16965
imp 16966 89
all 16967
imp 16968 89
* 1 16965
+ 16970 17
= 127 16971
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
imp 16969 16976
imp 16977 89
imp 16978 89
imp 16963 16979
imp 16980 89
imp 16981 89
imp 16915 16982
imp 16983 89
imp 16984 89
imp 16902 16985
imp 16986 89
spec 16885 17 1702
mp 16902 1702 1702
mp 16915 1702 1702
= 7142 2066
imp 16991 89
all 16992
imp 16993 89
= 419 10566
imp 16995 89
all 16996
imp 16997 89
+ 10571 112
= 655 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16998 17004
imp 17005 89
* 526 515
s 17007
= 7 17008
imp 17009 89
all 17010
imp 17011 89
* 1 17008
+ 17013 5
= 655 17014
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 17012 17019
imp 17020 89
* 527 515
s 17022
= 7908 17023
imp 17024 89
all 17025
imp 17026 89
* 1 17023
+ 17028 135
= 655 17029
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 17027 17034
imp 17035 89
imp 17021 17036
imp 17006 17037
imp 16994 17038
= 7153 4890
imp 17040 89
all 17041
imp 17042 89
= 169 14213
imp 17044 89
all 17045
imp 17046 89
* 1 14213
+ 17048 17
= 558 17049
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
imp 17047 17054
imp 17055 89
* 734 655
s 17057
= 7 17058
imp 17059 89
all 17060
imp 17061 89
* 1 17058
+ 17063 5
= 558 17064
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 17062 17069
imp 17070 89
* 1234 655
s 17072
= 396 17073
imp 17074 89
all 17075
imp 17076 89
* 1 17073
+ 17078 18
= 558 17079
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17077 17084
imp 17085 89
imp 17071 17086
imp 17056 17087
imp 17043 17088
all 17089
* 374 558
s 17091
= 7 17092
imp 17093 89
all 17094
imp 17095 89
* 1 17092
+ 17097 5
= 2025 17098
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
imp 17096 17103
imp 17104 89
* 397 558
s 17106
= 396 17107
imp 17108 89
all 17109
imp 17110 89
* 1 17107
+ 17112 18
= 2025 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 17111 17118
imp 17119 89
imp 17105 17120
imp 11324 17121
imp 4965 17122
all 17123
all 17124
spec 17125 17 1702
spec 17090 5 17126
spec 17039 1 17127
= 8041 1364
imp 17129 89
all 17130
imp 17131 89
= 7142 2025
imp 17133 89
all 17134
imp 17135 89
+ 2025 1
= 17137 5
imp 17138 89
all 17139
imp 17140 89
imp 17141 7150
imp 17136 17142
spec 7164 655 7166
spec 17143 1222 17144
mp 562 17145 1702
= 2737 1364
imp 17147 89
all 17148
imp 17149 89
= 8041 599
imp 17151 89
all 17152
imp 17153 89
= 17137 2026
imp 17155 89
all 17156
imp 17157 89
= 9175 5
imp 17159 89
all 17160
imp 17161 89
imp 17162 17141
imp 17158 17163
+ 1473 1
= 17165 17
imp 17166 89
all 17167
imp 17168 89
= 17165 5
imp 17170 89
all 17171
imp 17172 89
imp 108 17173
imp 17169 17174
all 17175
spec 125 655 1702
spec 17176 725 17177
spec 17164 1222 17178
spec 102 655 1702
mp 17154 17179 17180
= 2737 599
imp 17182 89
all 17183
imp 17184 89
imp 17162 17162
imp 9207 17186
= 9180 17
imp 17188 89
all 17189
imp 17190 89
imp 108 9215
imp 17191 17192
all 17193
spec 125 725 1702
spec 17194 725 17195
spec 17187 1222 17196
spec 92 725 1702
mp 17185 17197 17198
spec 102 725 1702
mp 17150 17199 17200
mp 17150 17181 17201
mp 17132 17146 17202
mp 1368 17128 17203
mp 16927 17204 1702
mp 16942 17205 1702
intro 17206
intro 17207
intro 17208
gen 17209
gen 17210
gen 17211
mp 16963 1702 17212
mp 16978 17213 1702
intro 17214
mp 16981 16990 17215
intro 17216
mp 16984 16989 17217
intro 17218
mp 16987 16988 17219
intro 17220
mp 16887 16888 17221
intro 17222
mp 1935 1702 17223
imp 3338 16864
all 17225
all 17226
all 17227
= 169 3344
imp 17229 89
all 17230
imp 17231 89
+ 3349 17
= 225 17233
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 17232 17238
imp 17239 89
imp 17240 89
imp 17228 17241
imp 17242 89
imp 17243 89
imp 16841 17244
imp 17245 89
imp 17246 89
imp 16834 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
spec 4887 112 1702
imp 603 16959
all 17254
all 17255
all 17256
imp 17257 16784
imp 17258 89
imp 17259 89
imp 16915 17260
imp 17261 89
imp 17262 89
imp 16902 17263
imp 17264 89
spec 17250 17 1702
= 7142 2026
imp 17267 89
all 17268
imp 17269 89
imp 17162 7150
imp 17270 17271
spec 7164 725 7166
spec 17272 1222 17273
mp 603 17274 1702
mp 17150 17275 17200
mp 1368 17128 17276
mp 16927 17277 1702
mp 16942 17278 1702
intro 17279
intro 17280
intro 17281
gen 17282
gen 17283
gen 17284
mp 17257 1702 17285
mp 16783 17286 1702
intro 17287
mp 17259 16990 17288
intro 17289
mp 17262 16989 17290
intro 17291
mp 17265 17266 17292
intro 17293
mp 17252 17253 17294
intro 17295
mp 4889 1702 17296
* 1373 112
s 17298
= 396 17299
imp 17300 89
all 17301
imp 17302 89
* 1 17299
+ 17304 18
= 127 17305
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
imp 17303 17310
imp 17311 89
= 1309 17299
imp 17313 89
all 17314
imp 17315 89
+ 17304 225
= 127 17317
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 17316 17322
imp 17323 89
* 3381 127
s 17325
= 2112 17326
imp 17327 89
all 17328
imp 17329 89
* 1 17326
+ 17331 567
= 225 17332
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
imp 17330 17337
imp 17338 89
= 7 17326
imp 17340 89
all 17341
imp 17342 89
+ 17331 5
= 225 17344
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
imp 17343 17349
imp 17350 89
= 225 1
imp 17351 17352
imp 17339 17353
* 4901 225
s 17355
= 169 17356
imp 17357 89
all 17358
imp 17359 89
* 1 17356
+ 17361 17
= 567 17362
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
imp 17360 17367
imp 17368 89
= 7 17356
imp 17370 89
all 17371
imp 17372 89
+ 17361 5
= 567 17374
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
imp 17373 17379
imp 17380 89
imp 17381 104
imp 17369 17382
all 17383
imp 10347 104
imp 16927 17385
all 17386
all 17387
= 655 326
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
imp 325 17393
imp 17394 89
imp 17395 104
imp 16848 17396
all 17397
all 17398
all 17399
spec 339 112 1702
spec 17400 17 17401
spec 17388 734 17402
spec 17384 127 17403
spec 17354 8 17404
mp 17324 17405 1702
+ 608 1
= 17407 608
imp 17408 89
all 17409
imp 17410 89
+ 517 1
= 17412 517
imp 17413 89
all 17414
imp 17415 89
* 516 127
s 17417
= 419 17418
imp 17419 89
all 17420
imp 17421 89
* 1 17418
+ 17423 112
= 225 17424
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 17422 17429
imp 17430 89
* 517 127
s 17432
= 7 17433
imp 17434 89
all 17435
imp 17436 89
* 1 17433
+ 17438 5
= 225 17439
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 17437 17444
imp 17445 89
= 7908 17326
imp 17447 89
all 17448
imp 17449 89
+ 17331 135
= 225 17451
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
imp 17450 17456
imp 17457 89
imp 17446 17458
imp 17431 17459
imp 17416 17460
+ 1222 1
= 17462 1222
imp 17463 89
all 17464
imp 17465 89
* 725 225
s 17467
= 169 17468
imp 17469 89
all 17470
imp 17471 89
* 1 17468
+ 17473 17
= 567 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17472 17479
imp 17480 89
* 1222 225
s 17482
= 7 17483
imp 17484 89
all 17485
imp 17486 89
* 1 17483
+ 17488 5
= 567 17489
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
imp 17487 17494
imp 17495 89
= 396 17356
imp 17497 89
all 17498
imp 17499 89
+ 17361 18
= 567 17501
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
imp 17500 17506
imp 17507 89
imp 17496 17508
imp 17481 17509
imp 17466 17510
all 17511
imp 1368 16959
all 17513
all 17514
spec 17515 225 1702
spec 17512 5 17516
spec 17461 1 17517
spec 92 734 1702
mp 17411 17518 17519
mp 16978 17520 1702
mp 16783 17521 1702
mp 17312 17406 17522
mp 16301 17297 17523
intro 17524
mp 16746 17224 17525
intro 17526
mp 16749 16827 17527
intro 17528
mp 16825 16826 17529
intro 17530
mp 16815 1702 17531
intro 17532
gen 17533
mp 16785 16802 17534
intro 17535
dne 17536
mp 16768 1702 17537
intro 17538
gen 17539
mp 7668 7682 17540
intro 17541
dne 17542
intro 17543
mp 542 1702 1702
intro 17545
intro 17546
mp 544 1702 17547
intro 17548
dne 17549
mp 542 17544 17550
intro 17551
mp 525 1702 1702
intro 17553
intro 17554
mp 544 1702 17555
intro 17556
dne 17557
mp 525 17552 17558
intro 17559
mp 545 1702 1702
intro 17561
intro 17562
mp 547 1702 17563
intro 17564
dne 17565
mp 545 17560 17566
intro 17567
mp 547 1702 9519
intro 17569
dne 17570
mp 373 17568 17571
intro 17572
mp 548 1702 1702
intro 17574
intro 17575
mp 550 1702 17576
intro 17577
dne 17578
mp 548 17573 17579
intro 17580
mp 550 1702 9535
intro 17582
dne 17583
mp 356 17581 17584
intro 17585
mp 551 17586 1702
mp 16755 1702 17587
intro 17588
gen 17589
mp 553 1702 17590
intro 17591
dne 17592
mp 16744 1702 17593
intro 17594
gen 17595
mp 556 1702 17596
intro 17597
dne 17598
intro 17599
gen 17600
gen 17601
mp 654 16743 17602
intro 17603
imp 301 89
all 17605
+ 975 5
= 17607 17
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 325 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
* 193 5
spec 502 17618 1702
spec 17617 17 17619
imp 333 89
all 17621
imp 17622 89
spec 17621 1 1702
= 17607 225
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 325 17629
imp 17630 89
imp 17631 333
* 901 1
+ 17633 5
= 17634 567
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 9890 17639
imp 17640 89
imp 17641 10277
all 17642
= 294 515
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
imp 283 17648
imp 17649 89
= 515 285
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
imp 283 17655
imp 17656 89
imp 17650 17657
all 17658
all 17659
spec 507 112 1702
spec 17660 17 17661
spec 17643 5 17662
spec 17632 1 17663
mp 301 17664 1702
mp 292 17624 17665
intro 17666
mp 17623 1702 17667
intro 17668
gen 17669
mp 17606 17620 17670
intro 17671
dne 17672
gen 17673
gen 17674
gen 17675
mp 514 17604 17676
intro 17677
mp 283 1702 1702
intro 17679
intro 17680
mp 300 1702 17681
intro 17682
dne 17683
mp 283 1702 17684
mp 298 1702 1702
intro 17686
intro 17687
mp 300 1702 17688
intro 17689
dne 17690
spec 316 1 1702
+ 11066 17
= 17693 42
= 975 313
spec 66 279 1702
spec 17695 1 17696
refl 294
law 17698
subst 17694 293 284 17697 17699
= 1 17693
subst 17701 294 127 1702 17699
subst 17352 294 285 17700 17702
mp 286 17692 17703
intro 17704
mp 318 1702 17705
intro 17706
gen 17707
mp 297 17691 17708
intro 17709
dne 17710
mp 289 17685 17711
intro 17712
intro 17713
gen 17714
gen 17715
gen 17716
gen 17717
mp 508 17678 17718
intro 17719
= 264 168
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 263 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 501 17730
all 17731
= 7 168
imp 17733 89
all 17734
imp 17735 89
+ 14895 5
= 17737 0
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
imp 17736 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
ind 501
+ 58 0
= 17749 0
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
imp 490 17754
imp 17755 89
spec 17745 0 1702
* 193 0
+ 17758 0
= 17759 0
spec 17751 0 1702
* 6 0
+ 17762 0
= 17763 1
mul0 193
law 17765
add0 17758
law 17767
subst 17764 17758 0 17766 17768
mp 17760 17761 17769
intro 17770
mp 17753 15734 17771
intro 17772
mp 17756 17757 17773
intro 17774
mp 17747 17748 17775
+ 234 5
= 17777 246
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
imp 13188 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
mp 495 1702 1702
intro 17788
intro 17789
mp 497 1702 17790
intro 17791
dne 17792
+ 14296 5
= 17794 223
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 13279 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
= 6 246
imp 17805 89
+ 7165 1
= 17807 223
imp 17808 89
all 17809
imp 17810 89
+ 234 168
= 17812 246
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 17811 17817
imp 17818 89
spec 17802 6 1702
imp 14119 89
= 375 5
imp 17822 89
all 17823
imp 17824 89
imp 17821 17825
imp 10302 17826
spec 210 6 1702
spec 17827 246 17828
mp 10245 17829 1702
mp 17806 17830 1702
mp 17811 1702 17831
+ 251 6
= 17833 168
spec 17814 1 1702
+ 231 168
= 17836 1
s 264
+ 231 17
s 17839
= 17840 193
refl 17838
law 17842
subst 17841 264 17 1702 17843
addS 251 5
law 17845
subst 17837 17838 168 17844 17846
mp 17834 17835 17847
intro 17848
mp 17816 17832 17849
intro 17850
mp 17819 17820 17851
intro 17852
mp 17804 1702 17853
intro 17854
+ 234 0
= 17856 246
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
imp 11177 17861
imp 17862 89
spec 17802 0 1702
spec 490 112 1702
mp 11177 1702 17865
* 246 193
+ 17867 0
= 17868 168
spec 17858 193 1702
* 223 6
+ 17871 0
= 17872 1
+ 251 246
+ 231 223
= 17875 1
+ 64 1
+ 64 168
= 17877 17878
= 1 223
subst 15812 6 246 1702 16042
refl 246
law 17882
subst 17880 246 6 17881 17883
+ 58 6
refl 17885
law 17886
subst 17879 6 246 17884 17887
subst 17876 17833 168 17847 17888
mulS 246 1
law 17890
add0 17867
law 17892
subst 17873 17867 17874 17891 17893
subst 17873 17874 168 17889 17894
mp 17869 17870 17895
intro 17896
mp 17860 17866 17897
intro 17898
mp 17863 17864 17899
intro 17900
mp 17804 1702 17901
intro 17902
mp 17806 17855 17903
intro 17904
dne 17905
mp 17804 1702 17906
intro 17907
gen 17908
mp 494 17793 17909
intro 17910
dne 17911
intro 17912
mp 263 1702 1702
intro 17914
intro 17915
mp 497 1702 17916
intro 17917
dne 17918
mp 263 17913 17919
mp 17787 1702 17920
intro 17921
gen 17922
mp 500 1702 17923
intro 17924
dne 17925
intro 17926
gen 17927
mp 17732 17776 17928
gen 17929
mp 503 17720 17930
intro 17931
imp 97 490
spec 175 0 1702
spec 17933 1 17934
mp 97 17935 3536
gen 17936
mp 491 17932 17937
intro 17938
= 5 51
= 17 51
= 224 3581
imp 17942 89
all 17943
imp 17944 89
+ 7804 127
= 112 17946
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 17945 17951
imp 17952 89
imp 8372 8967
imp 17953 17954
= 169 3585
imp 17956 89
all 17957
imp 17958 89
+ 16907 17
= 127 17960
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
imp 17959 17965
imp 17966 89
= 7 3585
imp 17968 89
all 17969
imp 17970 89
+ 16907 5
= 127 17972
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 17971 17977
imp 17978 89
imp 17979 104
imp 17967 17980
all 17981
= 567 326
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
imp 325 17987
imp 17988 89
imp 17989 104
imp 8225 17990
all 17991
all 17992
all 17993
spec 339 5 1702
spec 17994 1 17995
spec 337 51 17996
spec 17982 17 17997
spec 17955 51 17998
mp 468 17999 1702
mp 373 18000 1702
intro 18001
mp 468 1702 1702
intro 18003
intro 18004
mp 470 1702 18005
intro 18006
dne 18007
mp 468 18002 18008
intro 18009
mp 456 1702 1702
intro 18011
intro 18012
mp 470 1702 18013
intro 18014
dne 18015
mp 456 18010 18016
intro 18017
mp 471 1702 1702
intro 18019
intro 18020
mp 473 1702 18021
intro 18022
dne 18023
mp 471 18018 18024
intro 18025
mp 473 1702 9519
intro 18027
dne 18028
mp 373 18026 18029
intro 18030
mp 474 1702 1702
intro 18032
intro 18033
mp 476 1702 18034
intro 18035
dne 18036
mp 474 18031 18037
intro 18038
mp 476 1702 9535
intro 18040
dne 18041
mp 356 18039 18042
intro 18043
mp 477 18044 1702
mp 17941 1702 18045
intro 18046
gen 18047
mp 479 1702 18048
intro 18049
dne 18050
mp 17940 1702 18051
intro 18052
gen 18053
mp 482 1702 18054
intro 18055
dne 18056
intro 18057
gen 18058
mp 486 17939 18059
intro 18060
= 5 0
= 224 7786
imp 18063 89
all 18064
imp 18065 89
+ 7791 127
= 112 18067
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 18066 18072
imp 18073 89
imp 8316 8967
imp 18074 18075
= 169 16889
imp 18077 89
all 18078
imp 18079 89
+ 16894 17
= 127 18081
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
imp 18080 18086
imp 18087 89
= 7 16889
imp 18089 89
all 18090
imp 18091 89
+ 16894 5
= 127 18093
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
imp 18092 18098
imp 18099 89
imp 18100 104
imp 18088 18101
all 18102
spec 337 0 17996
spec 18103 17 18104
spec 18076 0 18105
mp 431 18106 1702
mp 356 18107 1702
intro 18108
mp 431 1702 1702
intro 18110
intro 18111
mp 433 1702 18112
intro 18113
dne 18114
mp 431 18109 18115
intro 18116
mp 418 1702 1702
intro 18118
intro 18119
mp 433 1702 18120
intro 18121
dne 18122
mp 418 18117 18123
intro 18124
mp 434 1702 1702
intro 18126
intro 18127
mp 436 1702 18128
intro 18129
dne 18130
mp 434 18125 18131
intro 18132
mp 436 1702 9519
intro 18134
dne 18135
mp 373 18133 18136
intro 18137
mp 437 1702 1702
intro 18139
intro 18140
mp 439 1702 18141
intro 18142
dne 18143
mp 437 18138 18144
intro 18145
mp 439 1702 9535
intro 18147
dne 18148
mp 356 18146 18149
intro 18150
mp 440 18151 1702
mp 3175 1702 18152
intro 18153
gen 18154
mp 442 1702 18155
intro 18156
dne 18157
mp 18062 1702 18158
intro 18159
gen 18160
mp 445 1702 18161
intro 18162
dne 18163
intro 18164
gen 18165
mp 448 18061 18166
intro 18167
+ 975 17
= 18169 225
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 312 18174
imp 18175 89
+ 11229 112
= 18177 567
imp 18178 89
all 18179
imp 18180 89
imp 18181 89
imp 11047 18182
imp 18183 89
+ 11229 5
= 18185 567
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
imp 8709 18190
imp 18191 89
imp 18192 2299
imp 18184 18193
+ 11241 17
= 18195 515
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 10415 18200
imp 18201 89
= 7 10411
imp 18203 89
all 18204
imp 18205 89
+ 11241 5
= 18207 515
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
imp 18206 18212
imp 18213 89
imp 18214 104
imp 18202 18215
all 18216
= 252 655
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 250 18222
imp 18223 89
= 264 655
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 263 18229
imp 18230 89
imp 18231 104
imp 18224 18232
all 18233
all 18234
spec 276 127 1702
spec 18235 278 18236
spec 18217 5 18237
spec 18194 1 18238
imp 8718 18192
+ 11263 5
= 18241 515
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
imp 1022 18246
imp 18247 89
imp 1031 18248
all 18249
= 655 285
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
imp 283 18255
imp 18256 89
= 294 655
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
imp 283 18262
imp 18263 89
imp 18257 18264
all 18265
all 18266
spec 305 127 1702
spec 18267 112 18268
spec 18250 17 18269
spec 18240 5 18270
mp 321 18271 1702
mp 18176 18239 18272
spec 18240 1 18270
mp 333 18274 1702
mp 17631 18273 18275
intro 18276
intro 18277
gen 18278
gen 18279
gen 18280
gen 18281
gen 18282
mp 340 18168 18283
intro 18284
mp 291 1702 17681
intro 18286
dne 18287
mp 283 1702 18288
spec 18171 1 1702
= 17693 1
subst 18291 285 127 10986 17700
mp 295 18290 18292
intro 18293
mp 18173 1702 18294
intro 18295
gen 18296
mp 288 10976 18297
intro 18298
dne 18299
mp 298 18289 18300
intro 18301
intro 18302
gen 18303
gen 18304
gen 18305
gen 18306
mp 306 18285 18307
intro 18308
imp 236 89
all 18310
= 232 17839
= 1802 1777
imp 18313 16355
= 4585 13
= 225 5
imp 18315 18316
all 18317
spec 46 112 1702
spec 18318 17 18319
spec 18314 231 18320
+ 7652 127
= 18322 1
+ 14296 112
+ 7652 112
= 18324 18325
imp 843 2299
imp 121 18327
spec 214 5 1702
spec 18328 1 18329
= 419 226
imp 18331 89
all 18332
imp 18333 89
= 224 568
imp 18335 89
all 18336
imp 18337 89
+ 664 112
= 18339 567
+ 14296 127
= 18341 567
imp 18342 204
imp 18340 18343
imp 18338 18344
= 1309 516
imp 18346 89
all 18347
imp 18348 89
+ 569 127
= 18350 515
* 568 1
+ 18352 225
= 18353 515
imp 18354 204
imp 18351 18355
imp 18349 18356
all 18357
= 2112 725
imp 18359 89
all 18360
imp 18361 89
+ 3305 225
= 18363 655
* 516 1
+ 18365 17
= 18366 655
imp 18367 204
imp 18364 18368
imp 18362 18369
all 18370
all 18371
= 224 599
imp 18373 89
all 18374
imp 18375 89
+ 1906 112
= 18377 558
* 725 1
+ 18379 17
= 18380 558
imp 18381 204
imp 18378 18382
imp 18376 18383
all 18384
all 18385
all 18386
= 232 2025
= 235 2025
imp 18389 204
imp 18388 18390
imp 230 18391
all 18392
all 18393
all 18394
all 18395
spec 244 225 1702
spec 18396 127 18397
spec 18387 17 18398
spec 18372 112 18399
spec 18358 1 18400
spec 18345 5 18401
mp 18334 18402 1702
mp 236 18403 1702
mp 233 18404 1702
mp 108 18330 18405
= 1309 568
imp 18407 89
all 18408
imp 18409 89
= 18322 567
= 18324 567
imp 18412 843
imp 18411 18413
imp 18410 18414
= 2112 516
imp 18416 89
all 18417
imp 18418 89
+ 569 225
= 18420 515
+ 18352 127
= 18422 515
imp 18423 204
imp 18421 18424
imp 18419 18425
all 18426
= 2567 725
imp 18428 89
all 18429
imp 18430 89
+ 3305 567
= 18432 655
imp 18433 18368
imp 18431 18434
all 18435
all 18436
spec 18387 112 18398
spec 18437 17 18438
spec 18427 5 18439
spec 18415 1 18440
mp 230 18441 1702
mp 233 18442 1702
mp 236 18443 1702
mp 204 18406 18444
subst 2244 5 1 18445 2338
subst 4543 1 5 18446 4547
refl 17839
law 18448
subst 18326 5 1 18447 18449
= 1 18339
refl 235
law 18452
subst 18451 235 225 1702 18453
subst 9087 235 17839 18450 18454
subst 18323 225 17839 18455 1702
mp 18312 18321 18456
mp 16300 1702 18457
intro 18458
gen 18459
mp 18311 1702 18460
intro 18461
dne 18462
mp 37 1702 18463
intro 18464
gen 18465
mp 255 1702 18466
intro 18467
dne 18468
intro 18469
mp 268 1702 1702
intro 18471
intro 18472
mp 270 1702 18473
intro 18474
dne 18475
mp 268 18470 18476
intro 18477
mp 270 1702 17916
intro 18479
dne 18480
mp 263 18478 18481
intro 18482
mp 271 18483 1702
intro 18484
mp 256 1702 1702
intro 18486
intro 18487
mp 258 1702 18488
intro 18489
dne 18490
mp 256 18485 18491
intro 18492
mp 250 1702 1702
intro 18494
intro 18495
mp 258 1702 18496
intro 18497
dne 18498
mp 250 18493 18499
intro 18500
mp 259 18501 1702
intro 18502
intro 18503
gen 18504
gen 18505
gen 18506
gen 18507
mp 277 18309 18508
intro 18509
s 18322
+ 18511 1
= 18512 18322
imp 18513 89
all 18514
imp 18515 89
spec 181 232 1702
+ 18339 1
= 18518 18322
imp 18519 89
all 18520
imp 18521 89
= 18512 18339
imp 18523 89
all 18524
imp 18525 89
+ 16964 225
s 18527
+ 18528 1
* 568 17
+ 18530 127
= 18529 18531
imp 18532 89
all 18533
imp 18534 89
+ 18531 1
= 18536 5
imp 18537 89
all 18538
imp 18539 89
= 18529 5
imp 18541 89
all 18542
imp 18543 89
imp 18540 18544
imp 18535 18545
+ 17417 567
s 18547
+ 18548 1
= 18549 17
imp 18550 89
all 18551
imp 18552 89
= 18549 5
imp 18554 89
all 18555
imp 18556 89
imp 108 18557
imp 18553 18558
all 18559
s 232
spec 125 18561 1702
spec 18560 235 18562
spec 18546 232 18563
+ 7652 226
+ 18565 1
= 18566 18339
imp 18567 89
all 18568
imp 18569 89
= 18512 18565
imp 18571 89
all 18572
imp 18573 89
+ 16964 568
= 18529 18575
imp 18576 89
all 18577
imp 18578 89
+ 18575 1
= 18580 5
imp 18581 89
all 18582
imp 18583 89
imp 18584 18544
imp 18579 18585
spec 18560 17875 18562
spec 18586 235 18587
+ 7652 223
+ 18589 1
= 18590 18565
imp 18591 89
all 18592
imp 18593 89
= 18512 18589
imp 18595 89
all 18596
imp 18597 89
+ 16964 226
= 18529 18599
imp 18600 89
all 18601
imp 18602 89
+ 18599 1
= 18604 5
imp 18605 89
all 18606
imp 18607 89
imp 18608 18544
imp 18603 18609
+ 231 246
spec 18560 18611 18562
spec 18610 17875 18612
= 18561 18611
= 18511 1
imp 18615 18544
spec 110 18561 1702
spec 18616 18611 18617
= 1 18589
addS 231 112
law 18620
refl 18611
law 18622
subst 18619 18611 18561 18621 18623
mp 18614 18618 18624
mp 18598 18613 18625
+ 7652 1
= 18627 7652
imp 18628 89
all 18629
imp 18630 89
+ 16964 1
= 18632 16964
imp 18633 89
all 18634
imp 18635 89
+ 16964 5
= 18604 18637
imp 18638 89
all 18639
imp 18640 89
imp 8909 18641
imp 18636 18642
+ 17417 1
= 18644 17417
imp 18645 89
all 18646
imp 18647 89
+ 17417 17
+ 18649 1
+ 17417 5
= 18650 18651
imp 18652 89
all 18653
imp 18654 89
imp 108 18655
imp 18648 18656
all 18657
+ 17467 1
= 18659 112
imp 18660 89
all 18661
imp 18662 89
+ 17467 17
+ 18664 1
= 18665 135
imp 18666 89
all 18667
imp 18668 89
imp 108 18669
imp 18663 18670
all 18671
all 18672
spec 144 231 1702
spec 18673 231 18674
spec 18658 246 18675
spec 18643 223 18676
spec 92 231 1702
mp 18631 18677 18678
mp 230 18679 1702
mp 18594 18626 18680
mp 18574 18588 18681
+ 664 1
= 18683 18339
imp 18684 89
all 18685
imp 18686 89
= 18566 664
imp 18688 89
all 18689
imp 18690 89
= 18580 18530
imp 18692 89
all 18693
imp 18694 89
+ 18530 1
= 18696 5
imp 18697 89
all 18698
imp 18699 89
imp 18700 18584
imp 18695 18701
+ 17417 516
+ 18703 1
= 18704 17
imp 18705 89
all 18706
imp 18707 89
= 18704 5
imp 18709 89
all 18710
imp 18711 89
imp 108 18712
imp 18708 18713
all 18714
spec 125 17875 1702
spec 18715 234 18716
spec 18702 235 18717
* 226 168
+ 18719 1
= 18720 664
imp 18721 89
all 18722
imp 18723 89
= 18566 18719
imp 18725 89
all 18726
imp 18727 89
* 568 246
= 18580 18729
imp 18730 89
all 18731
imp 18732 89
+ 18729 1
= 18734 5
imp 18735 89
all 18736
imp 18737 89
imp 18738 18584
imp 18733 18739
spec 18715 17871 18716
spec 18740 234 18741
= 17875 17871
= 18565 1
imp 18744 18584
spec 110 17875 1702
spec 18745 17871 18746
= 1 18719
mulS 223 5
law 18749
refl 17871
law 18751
subst 18748 17871 17875 18750 18752
mp 18743 18747 18753
mp 18728 18742 18754
= 1309 226
imp 18756 89
all 18757
imp 18758 89
= 2112 568
imp 18760 89
all 18761
imp 18762 89
= 18734 569
imp 18764 89
all 18765
imp 18766 89
imp 10302 18767
imp 18763 18768
= 2567 516
imp 18770 89
all 18771
imp 18772 89
* 516 17
+ 18774 1
= 18775 3305
imp 18776 89
all 18777
imp 18778 89
imp 108 18779
imp 18773 18780
all 18781
= 2607 112
imp 18783 89
all 18784
imp 18785 89
* 725 17
+ 18787 1
= 18788 148
imp 18789 89
all 18790
imp 18791 89
imp 108 18792
imp 18786 18793
all 18794
all 18795
spec 157 223 1702
spec 18796 223 18797
spec 18782 6 18798
spec 18769 1 18799
spec 92 223 1702
mp 18759 18800 18801
mp 186 18802 1702
mp 18724 18755 18803
mp 18691 18718 18804
= 235 235
spec 18685 17 1702
mp 18806 18807 18453
intro 18808
mp 18687 18805 18809
mp 18570 18682 18810
mp 18526 18564 18811
= 235 232
= 18339 1
imp 18814 18540
spec 110 235 1702
spec 18815 232 18816
= 1 18322
refl 232
law 18819
subst 18818 232 225 1702 18820
subst 18814 225 232 18821 1702
mp 18813 18817 18822
mp 18522 18812 18823
mp 18516 18517 18824
intro 18825
imp 204 89
spec 221 1 1702
spec 220 5 18828
mp 18827 18829 1702
mp 186 18826 18830
intro 18831
dne 18832
intro 18833
intro 18834
intro 18835
gen 18836
gen 18837
gen 18838
gen 18839
gen 18840
gen 18841
mp 245 18510 18842
intro 18843
imp 4543 89
spec 209 5 13401
imp 851 843
spec 206 5 1702
spec 18847 1 18848
mp 200 18849 1702
mp 204 18846 18850
spec 15942 1 15943
subst 4543 1 5 1702 4547
mp 104 18852 18853
mp 108 1702 18854
intro 18855
mp 18845 18851 18856
intro 18857
gen 18858
gen 18859
mp 222 18844 18860
intro 18861
spec 10311 1 10312
spec 13165 5 18863
spec 10682 1 10683
mp 108 18865 1702
mp 187 18866 1702
mp 186 18864 18867
mp 204 18868 1702
mp 10293 10294 18869
intro 18870
dne 18871
intro 18872
intro 18873
gen 18874
gen 18875
mp 215 18862 18876
intro 18877
mp 192 15672 1702
= 224 112
imp 18880 89
all 18881
imp 18882 89
spec 18881 1 1702
+ 223 5
= 18885 1
= 1 133
refl 135
law 18888
subst 18887 135 17 1702 18889
subst 3184 17 135 18890 3459
= 18885 128
+ 51 1777
+ 112 193
+ 127 6
= 1 18895
= 18895 1
+ 127 2208
= 18898 1
+ 51 1721
= 18900 341
refl 3594
law 18902
subst 18901 113 1777 1805 18903
spec 5598 1 5604
subst 18899 3594 18893 18904 18905
= 18895 128
refl 18894
law 18908
subst 18907 193 341 14168 18909
subst 18897 3593 18893 18906 18910
subst 18896 18894 18893 18911 18909
+ 5658 1
+ 4581 5
= 18914 1
+ 4581 1
= 18916 5597
spec 4254 112 4255
spec 18917 1 18918
subst 18915 3594 18893 18904 18919
= 18885 13
refl 419
law 18922
subst 18921 246 5658 5700 18923
subst 18886 18913 18893 18920 18924
subst 18886 18893 18894 18912 18925
subst 18892 193 5 14912 18926
subst 18886 135 17 18891 18927
mp 13160 18884 18928
intro 18929
mp 18883 1702 18930
intro 18931
gen 18932
mp 196 18879 18933
intro 18934
dne 18935
mp 13163 1702 18936
intro 18937
= 112 113
= 1 5686
refl 14126
law 18941
subst 18940 14126 17 14531 18942
subst 18939 0 1 15679 18943
subst 8967 25 5 1702 18944
mp 37 1702 18945
intro 18946
dne 18947
mp 13163 1702 18948
intro 18949
mp 192 18938 18950
intro 18951
dne 18952
mp 13163 1702 18953
intro 18954
gen 18955
mp 107 1702 18956
intro 18957
dne 18958
intro 18959
intro 18960
gen 18961
gen 18962
mp 211 18878 18963
intro 18964
imp 186 89
= 8 168
imp 18967 89
all 18968
imp 18969 89
imp 18966 18970
all 18971
imp 206 18972
all 18973
imp 97 89
imp 18975 15707
all 18976
ind 206
mp 97 1702 3536
intro 18979
dne 18980
intro 18981
gen 18982
mp 18977 18978 18983
= 25 246
imp 18985 89
all 18986
imp 18987 89
spec 175 1 1702
spec 174 17 18989
imp 15769 888
spec 18991 1 1702
imp 1064 8980
spec 175 17 1702
spec 18993 1 18994
mp 121 18995 1702
subst 8899 193 5 14912 18996
mp 13163 1702 18997
intro 18998
mp 851 18992 18999
mp 843 18990 19000
subst 15765 193 5 14912 19001
mp 18988 1702 19002
intro 19003
gen 19004
mp 196 18879 19005
intro 19006
dne 19007
mp 18970 1702 19008
intro 19009
spec 97 6 1702
subst 15690 0 1 15679 19011
mp 18970 1702 19012
intro 19013
mp 192 19010 19014
intro 19015
dne 19016
intro 19017
gen 19018
intro 19019
gen 19020
mp 18974 18984 19021
mp 207 18965 19022
intro 19023
= 193 0
imp 19025 89
= 6 193
imp 19027 89
all 19028
imp 19029 89
imp 19026 19030
imp 198 19031
all 19032
= 0 0
imp 19034 89
= 0 193
imp 19036 89
all 19037
imp 19038 89
imp 19035 19039
ind 198
refl 0
law 19042
mp 19034 1702 19043
intro 19044
dne 19045
intro 19046
mp 19040 19041 19047
= 193 193
spec 19028 1 1702
refl 193
law 19051
mp 19049 19050 19052
intro 19053
intro 19054
intro 19055
gen 19056
mp 19033 19048 19057
mp 199 19024 19058
intro 19059
mp 186 18864 1702
spec 110 1 1702
spec 109 5 19062
subst 2244 5 1 1702 2338
mp 4543 19063 19064
mp 204 19061 19065
mp 10293 10294 19066
intro 19067
intro 19068
gen 19069
gen 19070
mp 190 19060 19071
intro 19072
nz 1
law 19074
+ 5 193
= 19076 14124
+ 1 6
= 19078 6924
= 6 0
imp 19079 19080
+ 1 168
= 19082 13
= 168 5
imp 19083 19084
all 19085
spec 46 193 1702
spec 19086 0 19087
spec 19081 5 19088
+ 17 6
= 19090 1
= 1 14126
refl 14124
law 19093
subst 19092 14124 5 14130 19094
subst 14104 5 14124 19095 1702
+ 17 2208
= 19097 1
+ 17 341
= 19099 14113
spec 11863 51 11864
spec 19100 1 19101
subst 19098 4252 14101 14111 19102
= 19090 25
refl 19076
law 19105
subst 19104 193 341 14168 19106
subst 19091 13021 14101 19103 19107
subst 19091 14101 7 14145 19108
subst 19091 7 14124 19096 19109
mp 19077 19089 19110
mp 19025 19075 19111
mp 89 1702 19112
intro 19113
gen 19114
mp 179 1702 19115
intro 19116
dne 19117
intro 19118
gen 19119
mp 182 19073 19120
intro 19121
spec 16052 1 1702
+ 246 5
= 19124 193
= 1 135
refl 25
law 19127
subst 19126 25 5 1702 19128
subst 2244 5 25 19129 2338
= 19124 1
+ 51 42
s 25
= 1 7907
= 7907 1
+ 42 51
+ 5287 51
= 19137 1
+ 1 3591
spec 13022 17 13024
+ 1 3603
+ 5 3605
= 19142 8
refl 19141
law 19144
subst 19143 3603 3591 3610 19145
+ 5287 1
= 19147 6083
spec 22 17 11597
spec 19148 51 19149
subst 19138 19141 19139 19146 19150
subst 19138 19139 19132 19140 19151
s 42
= 1 19137
+ 42 0
s 19155
+ 5287 0
s 19157
= 19158 193
add0 42
law 19160
refl 19156
law 19162
subst 19159 19155 42 19161 19163
addS 42 0
law 19165
subst 19138 19156 19153 19164 19166
refl 19136
law 19168
subst 19154 19136 19153 19167 19169
= 7907 193
spec 3608 1 3609
refl 19133
law 19173
subst 19171 25 42 19172 19174
subst 19135 19153 19136 19170 19175
subst 19135 19136 19132 19152 19176
subst 19134 19133 19132 19177 19174
+ 5658 5
= 19179 1
+ 51 135
= 19181 341
refl 14113
law 19183
subst 19182 25 42 19172 19184
= 18913 3594
spec 4254 17 4255
spec 19186 1 19187
subst 19180 14113 19132 19185 19188
= 19124 13
refl 169
law 19191
subst 19190 168 3591 14541 19192
subst 19131 14112 19132 19189 19193
subst 19131 19132 19133 19178 19194
subst 19125 25 5 19130 19195
mp 170 19123 19196
intro 19197
mp 16054 1702 19198
intro 19199
gen 19200
mp 107 1702 19201
intro 19202
dne 19203
intro 19204
gen 19205
gen 19206
mp 176 19122 19207
intro 19208
+ 113 5
= 19210 18
= 3617 113
= 1721 112
imp 19212 19213
= 9713 8
= 9712 5
imp 19215 19216
all 19217
spec 40 113 1702
spec 19218 17 19219
spec 19214 5 19220
+ 1721 17
= 19222 1
+ 1 5287
+ 133 5
= 1 19225
= 19225 1
+ 17 127
+ 19228 5
= 19229 1
+ 5 1777
spec 32 112 11879
+ 17 1721
= 19233 25
refl 6083
law 19235
subst 19234 113 1777 1805 19236
+ 19228 1
+ 17 128
= 19238 19239
spec 11561 112 11562
spec 19240 1 19241
subst 19230 6083 19231 19237 19242
subst 19230 19231 19224 19232 19243
= 19225 13
spec 1803 5 1804
refl 159
law 19247
subst 19245 135 5287 19246 19248
subst 19227 19147 19224 19244 19249
subst 19226 159 19224 19250 19248
+ 1777 5
+ 1779 17
= 19253 1
+ 1 135
+ 5 133
= 19256 8
refl 19255
law 19258
subst 19257 135 5287 19246 19259
+ 1779 1
= 19261 3597
spec 22 112 11597
spec 19262 5 19263
subst 19254 19255 19224 19260 19264
= 19222 42
refl 19210
law 19267
subst 19266 113 1777 1805 19268
subst 19223 19252 19224 19265 19269
subst 19223 19224 159 19251 19270
subst 19223 159 18 1702 19271
mp 19211 19221 19272
mp 114 3183 19273
intro 19274
mp 132 1702 19275
intro 19276
gen 19277
mp 162 1702 19278
intro 19279
dne 19280
intro 19281
gen 19282
gen 19283
gen 19284
mp 167 19209 19285
intro 19286
+ 3791 1
= 19288 146
imp 19289 89
all 19290
imp 19291 89
+ 3897 1
= 19293 3791
imp 19294 89
all 19295
imp 19296 89
+ 12224 1746
+ 3791 19298
= 19299 146
spec 19295 19298 1702
+ 5813 64
+ 3897 19302
= 19303 1725
= 1 11451
refl 980
law 19306
subst 19305 980 127 1702 19307
subst 10983 127 980 19308 10985
* 11451 5
+ 5813 19310
+ 3897 19311
* 11451 1
= 19312 19313
subst 1817 113 17 1702 2341
subst 3184 17 113 19315 3459
= 19312 1
+ 12224 5824
+ 5812 19318
+ 64 19319
* 980 113
* 11451 1721
= 1 19322
= 19322 1
+ 5 225
* 19325 1777
+ 17 567
* 19327 1779
= 19328 1
+ 64 12224
+ 5812 5824
+ 19330 19331
+ 12246 5813
+ 5823 5857
+ 19333 19334
= 19335 1
+ 12224 19331
+ 64 19337
+ 5813 19334
+ 12246 19339
= 19340 12262
+ 5813 5836
+ 5823 13555
= 19342 19343
spec 14584 5812 14585
spec 19344 5824 19345
refl 19338
law 19347
subst 19341 19337 19319 19346 19348
+ 19333 1
+ 12246 13555
= 19350 19351
spec 12367 12224 12368
spec 19352 19331 19353
subst 19336 19338 19320 19349 19354
* 5 1777
* 225 1777
+ 19356 19357
* 17 1779
* 567 1779
+ 19359 19360
= 19361 1
+ 19330 19357
+ 19333 19360
= 19364 19350
= 19360 1
+ 1793 3791
+ 5803 3897
= 19368 1
+ 5812 3791
+ 5823 3897
= 19371 5836
spec 5953 112 5954
refl 19370
law 19374
subst 19372 3791 5824 19373 19375
+ 1 3897
= 19368 19377
refl 19367
law 19379
subst 19378 1793 5812 5972 19380
subst 19369 19370 19331 19376 19381
spec 5941 112 6120
subst 19366 19367 19331 19382 19383
refl 19363
law 19385
subst 19365 19357 19331 19384 19386
+ 1 19360
= 19361 19388
= 19359 1
+ 59 12224
+ 69 5813
= 19392 14411
refl 19391
law 19394
subst 19393 59 64 13611 19395
spec 11663 1 11664
spec 72 112 19397
subst 19390 19391 19330 19396 19398
refl 19358
law 19400
subst 19389 19356 19330 19399 19401
subst 19362 19363 19332 19387 19402
* 19327 1
+ 70 5800
= 19404 19405
* 135 1
+ 817 59
= 19407 19408
all 19409
spec 80 5 1702
spec 19410 225 19411
spec 19406 1777 19412
subst 19329 19358 19332 19403 19413
subst 19329 19332 19320 19355 19414
* 19325 113
* 19327 1721
= 19417 19404
refl 19416
law 19419
subst 19418 113 1777 1805 19420
* 1 1721
= 19322 19422
spec 2150 5 2151
refl 19321
law 19425
subst 19423 980 19325 19424 19426
subst 19324 19416 19326 19421 19427
subst 19324 19326 19320 19415 19428
subst 19323 19321 19320 19429 19426
+ 5812 12224
+ 64 19431
+ 5824 19432
+ 5823 5813
+ 12246 19434
+ 5857 19435
= 19436 1
+ 5824 19431
+ 64 19438
+ 5857 19434
+ 12246 19440
= 19441 12262
= 19440 1
+ 5824 12224
+ 5812 19444
+ 5857 5813
+ 5823 19446
= 19447 5836
+ 1 5857
= 5859 19449
spec 15 5824 1702
spec 19450 12224 19451
refl 19445
law 19453
subst 19448 19444 19318 19452 19454
+ 5857 5836
+ 5823 5859
= 19456 19457
* 225 515
+ 19459 8
+ 19459 1
+ 5 19461
= 19460 19462
all 19463
spec 34 5824 1702
spec 19464 5812 19465
spec 19458 12224 19466
subst 19443 19445 19319 19455 19467
refl 19439
law 19469
subst 19442 19438 19319 19468 19470
+ 5857 12262
+ 12246 5859
= 19472 19473
spec 19464 64 19465
spec 19474 19431 19475
subst 19437 19439 19320 19471 19476
* 980 1
+ 12224 19478
+ 5824 19479
+ 5857 19311
= 19481 5859
= 19311 1
+ 64 5812
+ 12224 19484
+ 12246 5823
+ 5813 19486
= 19487 1
+ 12224 5812
+ 64 19489
+ 5813 5823
+ 12246 19491
= 19492 12262
spec 14412 5812 14413
refl 19490
law 19495
subst 19493 19489 19431 19494 19496
+ 5813 12262
= 19498 19351
spec 14584 64 14585
spec 19499 5812 19500
subst 19488 19490 19432 19497 19501
= 19311 13555
= 19310 1
* 19325 1
* 19327 5
= 19506 1
+ 59 1793
+ 69 5803
= 19509 1
+ 64 1793
+ 12246 5803
= 19512 12262
refl 19511
law 19514
subst 19513 1793 5812 5972 19515
= 19509 12088
refl 19508
law 19518
subst 19517 59 64 13611 19519
subst 19510 19511 19484 19516 19520
spec 19406 1 19412
subst 19507 19508 19484 19521 19522
= 19310 64
refl 19478
law 19525
subst 19524 980 19325 19424 19526
subst 19504 19505 19484 19523 19527
refl 19479
law 19529
subst 19503 19478 19484 19528 19530
subst 19483 19485 19432 19502 19531
refl 19480
law 19533
subst 19482 19479 19432 19532 19534
+ 1 19311
= 19312 19536
+ 3791 19479
refl 19538
law 19539
subst 19537 3791 5824 19373 19540
subst 19317 19480 19433 19535 19541
subst 19317 19433 19320 19477 19542
subst 19317 19320 19321 19430 19543
subst 19314 113 17 19316 19544
subst 19304 980 127 19309 19545
mp 19300 19301 19546
intro 19547
mp 19297 1702 19548
intro 19549
gen 19550
mp 116 1702 19551
intro 19552
dne 19553
mp 19292 1702 19554
intro 19555
gen 19556
mp 131 1702 19557
intro 19558
dne 19559
intro 19560
intro 19561
gen 19562
gen 19563
gen 19564
gen 19565
mp 158 19287 19566
intro 19567
+ 3792 1
= 19569 133
imp 19570 89
all 19571
imp 19572 89
+ 567 127
+ 19574 1
= 19575 3792
imp 19576 89
all 19577
imp 19578 89
+ 3792 8
= 19580 133
spec 19577 8 1702
+ 19574 18
= 19583 1777
+ 11451 1
= 19583 19585
= 19583 1
+ 5 5198
+ 1 19588
+ 980 113
+ 11451 1721
= 1 19591
= 19591 1
+ 19325 1777
+ 19327 1779
= 19595 1
+ 1 5198
+ 5 19597
spec 32 5198 11879
+ 225 1777
+ 5 19600
+ 567 1779
+ 17 19602
= 19603 25
= 19602 1
+ 1 3792
+ 5 19574
= 19607 8
spec 2150 112 2151
refl 19606
law 19610
subst 19608 3792 5198 19609 19611
+ 567 8
+ 5 1697
= 19613 19614
+ 515 8
+ 5 5610
= 19616 19617
all 19618
spec 34 225 1702
spec 19619 1 19620
spec 19615 112 19621
subst 19605 19606 19597 19612 19622
refl 19601
law 19624
subst 19604 19600 19597 19623 19625
+ 19327 1
+ 17 1697
= 19627 19628
spec 11561 225 11562
spec 19629 1777 19630
subst 19596 19601 19598 19626 19631
subst 19596 19598 19589 19599 19632
+ 19325 113
+ 19327 1721
= 19635 19627
refl 19634
law 19637
subst 19636 113 1777 1805 19638
+ 1 1721
= 19591 19640
refl 19590
law 19642
subst 19641 980 19325 19424 19643
subst 19593 19634 19594 19639 19644
subst 19593 19594 19589 19633 19645
subst 19592 19590 19589 19646 19643
+ 5198 13
+ 5535 9014
= 19649 1
+ 1 19325
+ 112 19651
+ 5 19327
+ 127 19653
= 19654 1
+ 112 19325
+ 1 19656
+ 127 19327
+ 5 19658
= 19659 8
+ 127 25
= 19661 19239
spec 5602 5 5603
spec 19662 225 19663
refl 19657
law 19665
subst 19660 19656 19588 19664 19666
spec 3598 19325 12023
subst 19655 19657 19589 19667 19668
+ 225 13
+ 112 19670
+ 567 9014
+ 127 19672
= 19673 128
= 19672 1
+ 1 980
+ 5 11451
= 19677 8
refl 19676
law 19679
subst 19678 980 19325 19424 19680
spec 19615 5 19621
subst 19675 19676 19651 19681 19682
refl 19671
law 19684
subst 19674 19670 19651 19683 19685
+ 5535 1
+ 127 1697
= 19687 19688
spec 5623 225 5624
spec 19689 13 19690
subst 19650 19671 19652 19686 19691
subst 19650 19652 19589 19669 19692
+ 5198 8
+ 5535 18
= 19695 19687
refl 19694
law 19697
subst 19696 8 13 11823 19698
+ 1 18
= 19583 19700
refl 19580
law 19702
subst 19701 3792 5198 19609 19703
subst 19587 19694 19648 19699 19704
subst 19587 19648 19589 19693 19705
subst 19587 19589 19590 19647 19706
subst 19586 113 17 19316 19707
subst 19584 980 127 19309 19708
mp 19581 19582 19709
intro 19710
mp 19579 1702 19711
intro 19712
gen 19713
mp 116 1702 19714
intro 19715
dne 19716
mp 19573 1702 19717
intro 19718
gen 19719
mp 131 1702 19720
intro 19721
dne 19722
intro 19723
intro 19724
gen 19725
gen 19726
gen 19727
gen 19728
mp 145 19568 19729
intro 19730
= 3596 17
spec 15965 8 1702
+ 225 18
= 19734 1
= 19734 13
= 1 9712
subst 19737 1721 112 1702 9849
subst 13357 112 1721 19738 16567
+ 1 1779
+ 9712 5
= 1 19741
= 19741 1
+ 10034 5
= 19744 1
+ 5 1802
spec 32 127 11879
+ 17 980
= 19748 25
spec 4586 1 4587
refl 3597
law 19751
subst 19749 128 1802 19750 19752
+ 10034 1
+ 17 1691
= 19754 19755
spec 11561 127 11562
spec 19756 1 19757
subst 19745 3597 19746 19753 19758
subst 19745 19746 19740 19747 19759
= 19741 13
spec 4586 5 4587
refl 3617
law 19763
subst 19761 1721 1779 19762 19764
subst 19743 19261 19740 19760 19765
subst 19742 3617 19740 19766 19764
+ 127 13
+ 225 9014
= 19769 1
+ 5 9712
= 19771 8
refl 19640
law 19773
subst 19772 1721 1779 19762 19774
all 19615
spec 34 127 1702
spec 19776 1 19777
spec 5601 5 19778
subst 19770 19640 19740 19775 19779
= 19734 1691
refl 3596
law 19782
subst 19781 8 13 11823 19783
subst 19735 19768 19740 19780 19784
subst 19735 19740 3617 19767 19785
subst 19736 1721 112 19739 19786
subst 19735 113 17 19316 19787
mp 19732 19733 19788
intro 19789
mp 15967 1702 19790
intro 19791
gen 19792
mp 116 1702 19793
intro 19794
dne 19795
mp 1852 1702 19796
intro 19797
gen 19798
mp 116 1702 19799
intro 19800
dne 19801
intro 19802
intro 19803
gen 19804
gen 19805
gen 19806
mp 126 19731 19807
intro 19808
= 14124 1
spec 106 0 1702
= 14126 1
subst 19812 5 1 1702 14130
mp 19810 19811 19813
intro 19814
intro 19815
gen 19816
gen 19817
mp 111 19809 19818
intro 19819
= 7083 193
spec 100 51 1702
= 1 6
subst 19823 193 341 14168 19052
subst 14154 341 193 19824 14152
mp 19821 19822 19825
intro 19826
gen 19827
mp 103 19820 19828
intro 19829
spec 95 1 1702
spec 3 1 1702
mp 3 19831 19832
intro 19833
gen 19834
mp 98 19830 19835
intro 19836
= 6924 1
spec 90 0 1702
mp 19838 19839 14158
intro 19840
gen 19841
mp 93 19837 19842
intro 19843
* 69 193
* 5 193
* 17 19846
= 19845 19847
imp 84 19848
all 19849
* 59 0
* 1 0
* 5 19852
= 19851 19853
ind 84
* 69 0
= 19856 1
* 5 0
* 17 0
= 19859 70
= 1 19858
mul0 1
law 19862
refl 19852
law 19864
subst 19861 19852 0 19863 19865
refl 19858
law 19867
subst 19860 0 19852 19866 19868
= 1 19859
mul0 5
law 19871
subst 19870 19858 0 19872 19868
subst 15673 19858 19853 19869 19873
mul0 59
law 19875
subst 19857 0 19853 19874 19876
mp 19854 19855 19877
* 873 6
= 19879 1
+ 82 69
* 873 5
+ 19882 873
= 19883 1
+ 83 69
+ 14834 873
= 19886 1
+ 59 5
* 17 19888
+ 69 17
* 112 19890
= 19891 817
* 17 6
= 1 19893
mulS 5 1
law 19895
refl 19846
law 19897
subst 19894 19846 19888 19896 19898
refl 19889
law 19900
subst 19892 19888 19846 19899 19901
= 1 19891
+ 69 1
* 112 19904
+ 14834 817
= 19905 19906
spec 2445 59 2446
spec 19907 5 19908
subst 19903 19889 19885 19909 19901
subst 19887 19889 19847 19902 19910
= 19883 13910
refl 19881
law 19913
subst 19912 82 83 1702 19914
subst 19884 19885 19847 19911 19915
mulS 69 1
law 19917
subst 19880 19881 19847 19916 19918
intro 19919
gen 19920
mp 19850 19878 19921
gen 19922
gen 19923
mp 87 19844 19924
intro 19925
* 1708 5
= 19927 1
* 1 18
* 5 1708
= 19930 1
+ 13523 64
+ 12224 12246
= 19933 1
+ 70 64
+ 148 12246
+ 148 1
= 19936 19937
spec 66 1 1702
spec 65 5 19939
refl 19935
law 19941
subst 19938 64 59 19940 19942
+ 1 12246
= 19933 19944
spec 65 17 19939
refl 19932
law 19947
subst 19945 13523 70 19946 19948
subst 19934 19935 77 19943 19949
* 5 113
+ 12224 59
= 19951 19952
spec 73 17 11700
spec 19953 5 19954
subst 19931 19932 77 19950 19955
* 1708 1
* 1 1708
= 19957 19958
spec 66 18 1702
spec 19959 1 19960
subst 19928 19929 77 19956 19961
gen 19962
gen 19963
gen 19964
mp 81 19926 19965
intro 19966
* 17 19076
* 17 193
+ 69 19969
= 19968 19970
imp 72 19971
all 19972
* 5 6924
+ 59 19858
= 19974 19975
ind 72
* 17 14124
= 19978 1
= 69 1
+ 59 0
+ 69 0
= 19982 19904
refl 19981
law 19984
subst 19983 0 19858 19873 19985
= 1 19982
add0 59
law 19988
subst 19987 19981 59 19989 19985
subst 19980 19981 19975 19986 19990
= 19978 70
refl 19974
law 19993
subst 19992 6924 1 14158 19994
subst 19979 59 19975 19991 19995
mp 19976 19977 19996
* 112 19090
= 19998 1
* 17 9
* 112 395
= 20001 1
+ 68 17
+ 4652 112
= 20004 1
+ 71 17
+ 873 148
+ 20007 112
= 20008 1
+ 70 17
+ 69 20010
+ 148 112
+ 873 20012
+ 873 1
= 20013 20014
* 112 6
= 1 20016
mulS 17 1
law 20018
refl 19969
law 20020
subst 20017 19969 20010 20019 20021
refl 20011
law 20023
subst 20015 20010 19969 20022 20024
+ 20007 1
+ 873 19937
= 20026 20027
+ 1637 5
+ 20029 1
+ 1637 8
= 20030 20031
all 20032
spec 23 69 1702
spec 20033 70 20034
spec 20028 17 20035
subst 20009 20011 19970 20025 20036
= 20004 1777
refl 20003
law 20039
subst 20038 68 71 1702 20040
subst 20005 20006 19970 20037 20041
mulS 17 8
law 20043
subst 20002 20003 19970 20042 20044
= 19998 817
addS 5 1
law 20047
refl 19968
law 20049
subst 20046 19076 9 20048 20050
subst 19999 20000 19970 20045 20051
intro 20052
gen 20053
mp 19973 19997 20054
gen 20055
gen 20056
mp 75 19967 20057
intro 20058
= 19846 17618
imp 65 20060
all 20061
= 19852 48
ind 65
= 19858 1
* 0 5
= 1 20066
spec 49 1 1702
refl 48
law 20069
subst 20067 48 0 20068 20070
subst 20065 0 48 20071 19863
mp 20063 20064 20072
= 19893 1
= 19890 1
+ 64 5
* 6 17
= 1 20077
spec 62 1 1702
spec 61 5 20079
refl 17618
law 20081
subst 20078 17618 20076 20080 20082
= 19890 42
refl 19888
law 20085
subst 20084 59 64 1702 20086
subst 20075 20076 17618 20083 20087
subst 20074 19888 17618 20088 19896
intro 20089
gen 20090
mp 20062 20073 20091
gen 20092
mp 67 20059 20093
intro 20094
* 6 193
+ 19846 193
= 20096 20097
imp 61 20098
all 20099
+ 19852 0
= 17758 20101
ind 61
= 17762 1
+ 19858 0
= 1 20105
add0 19852
law 20107
refl 20101
law 20109
subst 20106 20101 19852 20108 20110
subst 15673 19852 20101 20111 19866
subst 20104 0 20101 20112 17766
mp 20102 20103 20113
* 168 6
= 20115 1
+ 14376 168
= 20117 1
+ 60 6
+ 69 5
+ 20120 168
= 20121 1
+ 60 5
s 20123
+ 20120 17
s 20125
= 20126 1
+ 19888 1
s 20128
+ 19890 5
s 20130
= 20131 1
+ 19888 193
+ 19890 6
= 20134 19078
refl 20133
law 20136
subst 20135 19888 19846 19899 20137
= 1 20134
addS 19888 1
law 20140
subst 20139 20133 20129 20141 20137
subst 20132 20133 20097 20138 20142
= 20126 193
+ 20120 1
+ 19904 5
= 20145 20146
+ 963 1
+ 20014 5
= 20148 20149
all 20150
spec 29 59 1702
spec 20151 1 20152
spec 20147 5 20153
refl 20124
law 20155
subst 20144 20123 20128 20154 20156
subst 20127 20129 20097 20143 20157
addS 60 5
law 20159
subst 20122 20124 20097 20158 20160
= 20117 19082
subst 20162 58 60 1702 17887
subst 20118 20119 20097 20161 20163
mulS 6 1
law 20165
subst 20116 17885 20097 20164 20166
intro 20167
gen 20168
mp 20100 20114 20169
gen 20170
mp 63 20095 20171
intro 20172
* 51 193
= 20174 193
imp 56 20175
all 20176
* 51 0
= 20178 0
ind 56
mul0 51
law 20181
mp 20179 20180 20182
* 51 6
= 20184 1
+ 55 51
+ 342 51
= 20187 1
+ 55 0
s 20189
+ 342 0
s 20191
= 20192 1
s 55
= 343 193
refl 20194
law 20196
subst 20195 55 1 1702 20197
= 20192 193
add0 55
law 20200
refl 20190
law 20202
subst 20199 20189 55 20201 20203
subst 20193 20194 193 20198 20204
addS 55 0
law 20206
subst 20188 20190 193 20205 20207
mulS 51 1
law 20209
subst 20185 20186 193 20208 20210
intro 20211
gen 20212
mp 20177 20183 20213
mp 57 20173 20214
intro 20215
= 11647 1
+ 19852 1
+ 19858 5
= 20219 1
= 20219 13
refl 20218
law 20222
subst 20221 19852 0 19863 20223
subst 20220 2 1 19832 20224
mulS 1 0
law 20226
subst 20217 20218 1 20225 20227
gen 20228
mp 54 20216 20229
intro 20230
* 0 193
= 20232 0
imp 49 20233
all 20234
* 0 0
= 20236 0
ind 49
mul0 0
law 20239
mp 20237 20238 20240
* 0 6
= 20242 1
+ 48 0
+ 20066 0
= 20245 1
add0 48
law 20247
subst 20246 48 0 1702 20248
mulS 0 1
law 20250
subst 20243 20244 0 20249 20251
intro 20252
gen 20253
mp 20235 20241 20254
mp 50 20231 20255
intro 20256
= 113 25
imp 20258 16300
= 128 8
= 127 5
imp 20260 20261
all 20262
spec 40 17 1702
spec 20263 5 20264
spec 20259 1 20265
= 135 1
= 5287 1
spec 14 5 14151
subst 20268 13 8 20269 1702
subst 20267 42 8 20270 19172
mp 36 20266 20271
intro 20272
gen 20273
gen 20274
gen 20275
mp 47 20257 20276
intro 20277
+ 17 193
= 20279 19076
imp 20280 37
imp 38 20281
all 20282
= 14124 6924
imp 20284 104
ind 38
subst 19812 6924 1 14158 1702
subst 2299 14124 1 20287 19095
intro 20288
mp 20285 20286 20289
= 19133 9
inj 25 8
law 20292
+ 112 6
= 20294 1
subst 20295 19076 9 20048 1702
= 1 20294
addS 17 1
law 20298
refl 20279
law 20300
subst 20297 20279 19133 20299 20301
subst 19135 20279 9 20296 20302
mp 20291 20293 20303
mp 36 1702 20304
intro 20305
intro 20306
gen 20307
mp 20283 20290 20308
gen 20309
gen 20310
mp 41 20278 20311
intro 20312
+ 112 18
= 20314 1
+ 1708 5
= 20316 1
+ 9014 1
+ 2441 1
= 20319 12289
spec 11561 17 11562
spec 20320 1 20321
= 20316 13
spec 3608 5 3609
refl 19
law 20325
subst 20323 18 9014 20324 20326
subst 20317 20318 31 20322 20327
= 1 20316
+ 1708 1
= 20330 12288
spec 3619 5 3620
spec 20331 1 20332
subst 20329 19 20 20333 20326
subst 20315 19 31 20328 20334
gen 20335
gen 20336
gen 20337
mp 35 20313 20338
intro 20339
+ 17 13
+ 135 17
= 1 20342
spec 3619 1 3620
spec 11560 5 20344
refl 26
law 20346
subst 20343 26 20341 20345 20347
= 20314 113
refl 20
law 20350
subst 20349 8 13 11823 20351
subst 20315 20341 26 20348 20352
subst 20317 20 26 20353 20333
gen 20354
gen 20355
gen 20356
mp 30 20340 20357
intro 20358
+ 18 193
+ 17 19076
= 20360 20361
imp 21 20362
all 20363
+ 8 0
+ 5 6924
= 20365 20366
ind 21
+ 18 0
= 20369 1
= 18 25
= 1 14124
refl 6924
law 20373
subst 20372 6924 1 14158 20374
subst 20371 1 6924 20375 2344
add0 8
law 20377
subst 20370 8 20366 20376 20378
mp 20367 20368 20379
+ 1708 6
= 20381 1
s 19
s 20316
= 20384 1
s 20
s 20314
= 20387 1
+ 17 9
+ 112 395
= 20390 113
= 1 19090
subst 20392 19076 9 20048 19106
refl 20389
law 20394
subst 20391 9 19076 20393 20395
= 1 20390
addS 17 8
law 20398
subst 20397 20389 20386 20399 20395
subst 20388 20389 20361 20396 20400
= 20384 193
refl 20383
law 20403
subst 20402 19 20 1702 20404
subst 20385 20386 20361 20401 20405
addS 18 1
law 20407
subst 20382 20383 20361 20406 20408
intro 20409
gen 20410
mp 20364 20380 20411
gen 20412
gen 20413
mp 24 20359 20414
intro 20415
= 19076 14096
imp 14 20417
all 20418
= 6924 2
ind 14
+ 0 5
= 1 20422
refl 2
law 20424
subst 20423 2 1 19832 20425
subst 19810 1 2 20426 14158
mp 20420 20421 20427
= 395 1
s 13
= 1 14099
spec 11 1 1702
spec 10 5 20432
subst 20431 14096 20430 20433 14170
= 395 193
refl 9
law 20436
subst 20435 8 13 1702 20437
subst 20429 20430 14096 20434 20438
subst 19091 9 14096 20439 20048
intro 20440
gen 20441
mp 20419 20428 20442
gen 20443
mp 16 20416 20444
intro 20445
+ 6 193
s 19076
= 20447 20448
imp 10 20449
all 20450
+ 193 0
= 20452 14155
ind 10
+ 6 0
= 20455 1
subst 19027 1 6924 20375 19052
add0 193
law 20458
subst 20456 193 14155 20457 20459
mp 20453 20454 20460
+ 168 6
= 20462 1
s 7
s 14102
= 20465 1
s 9
s 395
= 20468 193
refl 20467
law 20470
subst 20469 9 19076 20393 20471
= 20465 193
refl 20464
law 20474
subst 20473 7 9 1702 20475
subst 20466 20467 20448 20472 20476
addS 6 1
law 20478
subst 20463 20464 20448 20477 20479
intro 20480
gen 20481
mp 20451 20461 20482
gen 20483
mp 12 20446 20484
intro 20485
+ 0 193
= 20487 193
imp 3 20488
all 20489
+ 0 0
= 20491 0
ind 3
add0 0
law 20494
mp 20492 20493 20495
+ 0 6
= 20497 1
s 2
s 20422
= 20500 193
refl 20499
law 20502
subst 20501 2 1 1702 20503
addS 0 1
law 20505
subst 20498 20499 193 20504 20506
intro 20507
gen 20508
mp 20490 20496 20509
mp 4 20486 20510"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 2 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n4 + n6) = ((Nat.succ (Nat.succ 0)) * n3)) → False)) → False) → ((n4 + n5) = ((Nat.succ (Nat.succ 0)) * n3))) → ((((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n6) = n4) → False)) → False) → (n5 = 0)) → False)) → False) → (n1 = (n2 * n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n1))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = (n0 + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n3))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4))))))))) → ((((∃ n6 : Nat, ((n4 + n6) = ((Nat.succ (Nat.succ 0)) * n3))) → ((n4 + n5) = ((Nat.succ (Nat.succ 0)) * n3))) ∧ ((∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n6) = n4)) → (n5 = 0))) → (n1 = (n2 * n5))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Replay
