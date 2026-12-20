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
s 1
s 2
v n0
+ 3 4
v n1
= 5 6
bot
imp 7 8
all 9
imp 10 8
s 3
* 12 4
= 13 6
imp 14 8
all 15
imp 16 8
imp 17 8
+ 2 4
= 19 6
imp 20 8
all 21
imp 22 8
* 6 4
v n2
= 24 25
imp 26 8
all 27
imp 28 8
= 4 1
imp 30 8
= 4 6
imp 31 32
imp 29 33
all 34
imp 35 8
imp 23 36
imp 37 8
* 2 4
+ 39 1
= 6 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 29 45
imp 46 8
imp 47 8
imp 38 48
imp 49 8
imp 50 8
all 51
imp 52 8
imp 18 53
imp 11 54
all 55"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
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
imp 183 118
all 226
all 227
s 51
+ 229 1
= 230 5
imp 231 89
all 232
imp 233 89
= 59 17
imp 235 89
all 236
imp 237 89
= 1 51
imp 239 89
= 1 5
imp 240 241
imp 238 242
all 243
imp 244 89
imp 234 245
imp 246 89
imp 247 89
imp 241 89
imp 249 89
imp 240 250
imp 251 89
imp 252 89
imp 238 253
imp 254 89
imp 255 89
all 256
imp 257 89
imp 248 258
imp 234 259
all 260
= 48 5
imp 262 89
all 263
imp 264 89
imp 265 201
all 266
= 70 5
imp 268 89
all 269
imp 270 89
= 5 0
imp 272 89
imp 202 273
imp 271 274
all 275
all 276
+ 51 1
= 278 5
imp 279 89
all 280
imp 281 89
= 25 69
imp 283 89
all 284
imp 285 89
imp 282 286
all 287
all 288
imp 202 118
imp 271 290
all 291
all 292
= 7 17
imp 294 89
all 295
imp 296 89
imp 297 89
imp 234 298
imp 299 89
imp 300 89
imp 238 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 248 306
imp 234 307
all 308
* 122 1
= 310 17
imp 311 89
all 312
imp 313 89
= 310 5
imp 315 89
all 316
imp 317 89
imp 271 318
imp 314 319
all 320
all 321
all 322
* 0 0
+ 324 1
= 325 0
imp 326 89
all 327
imp 328 89
* 51 51
= 278 330
imp 331 89
all 332
imp 333 89
imp 334 89
imp 329 335
imp 336 89
imp 210 297
all 338
all 339
imp 196 89
imp 341 214
all 342
all 343
* 5 5
s 345
+ 346 1
* 6 6
= 347 348
imp 349 89
all 350
imp 351 89
all 352
+ 345 1
= 354 345
imp 355 89
all 356
imp 357 89
imp 352 89
imp 358 359
imp 360 89
all 361
= 354 17
imp 363 89
all 364
imp 365 89
= 179 348
imp 367 89
all 368
imp 369 89
imp 370 89
imp 366 371
imp 372 89
s 122
= 354 374
imp 375 89
all 376
imp 377 89
s 374
+ 379 1
= 380 348
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 373 390
all 391
all 392
imp 373 89
all 394
imp 395 89
all 396
= 5 51
imp 398 89
imp 197 248
imp 399 400
imp 271 401
all 402
all 403
= 230 17
imp 405 89
all 406
imp 407 89
imp 196 248
imp 408 409
imp 271 410
all 411
all 412
s 137
+ 414 1
= 415 122
imp 416 89
all 417
imp 418 89
= 278 17
imp 420 89
all 421
imp 422 89
s 156
+ 424 1
= 425 158
imp 426 89
all 427
imp 428 89
imp 118 429
imp 423 430
imp 419 431
all 432
all 433
all 434
all 435
= 7 345
imp 437 89
all 438
imp 439 89
imp 234 440
all 441
imp 373 297
imp 408 443
all 444
all 445
all 443
imp 234 447
all 448
* 17 17
+ 450 1
= 451 122
imp 452 89
all 453
imp 454 89
= 354 122
imp 456 89
all 457
imp 458 89
+ 374 1
= 460 348
imp 461 89
all 462
imp 463 89
imp 464 89
imp 459 465
imp 466 89
imp 467 118
imp 455 468
all 469
all 470
all 471
all 468
imp 238 89
imp 473 474
imp 234 475
all 476
imp 477 89
imp 234 478
imp 479 89
imp 247 480
imp 480 247
imp 482 89
imp 481 483
imp 484 89
all 485
= 59 122
imp 487 89
all 488
imp 489 89
imp 490 89
imp 214 491
imp 234 492
all 493
= 1 17
imp 240 495
imp 490 496
all 497
imp 498 89
imp 408 499
imp 500 89
imp 494 501
imp 370 502
imp 408 503
all 504
all 505
= 230 229
imp 507 89
all 508
imp 509 89
= 59 229
imp 511 89
all 512
imp 513 89
= 1 229
imp 240 515
imp 514 516
all 517
imp 518 89
imp 510 519
imp 520 89
imp 247 474
imp 522 89
imp 523 89
all 524
imp 525 89
imp 240 526
all 527
imp 282 207
all 529
= 278 6
imp 531 89
all 532
imp 533 89
all 534
= 7 374
imp 536 89
all 537
imp 538 89
* 374 1
+ 540 5
= 541 17
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
all 549
imp 550 89
all 551
all 552
= 7 122
imp 554 89
all 555
imp 556 89
+ 69 1
= 558 122
imp 559 89
imp 557 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 282 568
all 569
all 570
= 17 0
imp 572 272
= 278 122
imp 574 89
all 575
imp 576 89
= 7 137
imp 578 89
all 579
imp 580 89
* 122 17
+ 582 1
= 583 137
imp 584 89
imp 581 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 577 590
imp 591 89
imp 573 592
imp 593 89
imp 562 594
all 595
all 596
all 597
all 598
imp 272 201
imp 423 565
imp 601 89
imp 600 602
imp 603 89
imp 604 89
all 605
imp 606 89
all 607
all 608
= 1 122
imp 572 610
+ 310 5
= 612 137
imp 613 89
all 614
imp 615 89
imp 616 89
imp 557 617
imp 618 89
imp 577 619
imp 620 89
imp 611 621
imp 622 89
imp 562 623
all 624
all 625
all 626
all 627
imp 272 495
+ 70 5
= 630 122
imp 631 89
all 632
imp 633 89
imp 634 89
imp 297 635
imp 636 89
imp 423 637
imp 638 89
imp 629 639
imp 640 89
imp 641 89
all 642
imp 643 89
all 644
all 645
= 229 0
imp 647 241
= 278 229
imp 649 89
all 650
imp 651 89
= 7 229
imp 653 89
all 654
imp 655 89
* 229 1
+ 657 5
= 658 17
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 652 665
imp 666 89
imp 648 667
imp 668 89
imp 202 239
imp 669 670
all 671
all 672
+ 1 1
= 5 674
imp 675 89
all 676
imp 677 89
= 657 5
imp 679 89
all 680
imp 681 89
imp 678 682
imp 682 678
imp 684 89
imp 683 685
imp 686 89
all 687
= 8 0
imp 689 89
all 690
imp 691 89
imp 692 201
all 693
= 310 18
imp 695 89
all 696
imp 697 89
imp 698 318
imp 314 699
all 700
all 701
all 702
imp 698 314
imp 318 704
all 705
all 706
all 707
+ 17 158
+ 0 310
= 709 710
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 271
all 718
all 719
* 137 5
+ 122 721
* 137 1
+ 17 723
= 722 724
imp 725 89
all 726
imp 727 89
imp 728 89
all 729
imp 730 89
+ 17 721
+ 122 723
= 732 733
imp 734 89
all 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 731 740
all 741
all 742
all 743
v n5
s 745
= 415 746
imp 747 89
all 748
imp 749 89
* 414 5
+ 751 122
= 752 745
* 414 1
+ 754 17
= 755 745
imp 756 214
imp 753 757
imp 750 758
all 759
all 760
all 761
all 762
all 763
all 764
= 460 745
imp 766 89
all 767
imp 768 89
* 137 122
+ 770 17
= 771 745
imp 772 89
imp 769 773
imp 774 89
= 7 745
imp 776 89
all 777
imp 778 89
+ 721 1
= 780 745
imp 781 89
imp 779 782
imp 783 89
= 122 5
= 17 1
imp 786 89
imp 785 787
imp 788 89
imp 784 789
imp 775 790
all 791
all 792
all 793
all 794
all 795
all 796
imp 623 562
imp 594 798
imp 577 799
all 800
all 801
all 802
all 803
imp 623 559
imp 594 805
all 806
all 807
all 808
all 809
+ 137 310
= 709 811
imp 812 89
all 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 641 818
all 819
all 820
all 821
+ 17 137
* 745 5
+ 823 824
+ 17 122
* 745 1
+ 826 827
= 825 828
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
+ 137 824
+ 122 827
= 836 837
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 835 844
all 845
all 846
all 847
all 848
imp 844 835
all 850
all 851
all 852
all 853
imp 271 717
all 855
all 856
+ 122 17
+ 858 723
= 722 859
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 318
imp 318 866
imp 868 89
imp 867 869
imp 870 89
all 871
all 872
all 873
+ 826 1
= 875 5
imp 876 89
all 877
imp 878 89
imp 196 879
imp 731 880
all 881
all 882
all 883
+ 5 122
= 179 885
imp 886 89
all 887
imp 888 89
imp 889 118
imp 731 890
all 891
all 892
all 893
= 179 122
imp 895 89
all 896
imp 897 89
imp 557 114
imp 898 899
imp 731 900
all 901
all 902
all 903
+ 122 824
+ 17 827
= 905 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 836 906
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 913 920
imp 844 921
all 922
all 923
all 924
all 925
+ 17 310
= 709 927
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
all 934
all 935
* 0 5
+ 122 937
+ 17 48
= 938 939
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 114
imp 114 946
imp 948 89
imp 947 949
imp 950 89
all 951
all 952
= 137 0
= 5 122
imp 954 955
= 278 745
imp 957 89
all 958
imp 959 89
= 179 745
imp 961 89
all 962
imp 963 89
+ 827 17
= 965 137
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 960 972
imp 973 89
imp 956 974
imp 975 89
imp 954 495
+ 827 5
= 978 122
imp 979 89
all 980
imp 981 89
imp 982 89
imp 779 983
imp 984 89
imp 960 985
imp 986 89
imp 977 987
imp 988 89
v n6
* 990 5
+ 745 991
* 990 1
+ 137 993
= 992 994
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 114
imp 114 1001
imp 1003 89
imp 1002 1004
imp 1005 89
imp 989 1006
imp 976 1007
all 1008
all 1009
all 1010
all 1011
all 1012
imp 572 955
+ 310 17
= 1015 137
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 898 1020
imp 1021 89
imp 577 1022
imp 1023 89
imp 1014 1024
imp 1025 89
imp 623 114
imp 1026 1027
all 1028
all 1029
all 1030
all 1031
= 630 0
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 297 1037
imp 1038 89
imp 423 1039
imp 1040 89
imp 600 1041
imp 1042 89
imp 1043 201
all 1044
all 1045
= 70 122
imp 1047 89
all 1048
imp 1049 89
imp 201 1050
imp 1050 201
imp 1052 89
imp 1051 1053
imp 1054 89
imp 641 1055
all 1056
all 1057
all 1058
+ 137 69
+ 122 70
= 1060 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 272 610
= 630 137
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 297 1074
imp 1075 89
imp 423 1076
imp 1077 89
imp 1069 1078
imp 1079 89
imp 1080 495
all 1081
imp 196 1082
imp 1068 1083
all 1084
all 1085
all 1086
imp 669 201
all 1088
imp 678 1089
imp 1089 678
imp 1091 89
imp 1090 1092
imp 1093 89
all 1094
imp 678 89
imp 669 239
all 1097
imp 1096 1098
imp 1098 1096
imp 1100 89
imp 1099 1101
imp 1102 89
all 1103
* 229 5
+ 1105 51
= 657 1106
imp 1107 89
all 1108
all 1109
imp 1109 89
imp 1111 89
all 1112
= 1106 674
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
+ 657 51
= 5 1120
imp 1121 89
all 1122
imp 1123 89
imp 1096 1124
imp 1124 1096
imp 1126 89
imp 1125 1127
imp 1128 89
all 1129
imp 682 89
imp 1124 1131
all 1132
= 17 1120
imp 1134 89
all 1135
imp 1136 89
imp 271 1137
imp 1124 1138
all 1139
all 1140
imp 515 89
imp 1142 1124
imp 247 1143
all 1144
imp 1124 89
imp 238 1146
imp 1147 89
imp 1148 89
imp 247 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
hyp
spec 527 1 1155
= 51 1
imp 1157 89
imp 234 1158
spec 199 51 1155
spec 1159 1 1160
s 229
+ 1162 1
= 1163 5
imp 1164 89
all 1165
imp 1166 89
= 230 1162
imp 1168 89
all 1169
imp 1170 89
imp 1167 234
imp 1171 1172
imp 118 234
imp 408 1174
all 1175
spec 135 229 1155
spec 1176 1162 1177
spec 1173 1 1178
= 230 6
imp 1180 89
all 1181
imp 1182 89
imp 282 1183
spec 185 51 1155
spec 1184 229 1185
spec 112 51 1155
mp 652 1186 1187
mp 1171 1179 1188
mp 1167 1189 1155
mp 234 1161 1190
refl 1
law 1192
subst 241 1 51 1155 1193
mp 1157 1191 1194
intro 1195
mp 240 1156 1196
imp 490 1146
imp 1198 89
imp 1199 89
imp 247 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
spec 1203 1 1155
mp 247 1155 1155
mp 238 1155 1155
spec 1140 1 1155
spec 1139 5 1209
= 17 674
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1215 1137
imp 1137 1215
imp 1217 89
imp 1216 1218
spec 1129 5 1155
mp 1216 1155 1155
intro 1221
intro 1222
mp 1219 1220 1223
intro 1224
dne 1225
= 657 17
imp 1227 89
all 1228
imp 1229 89
imp 1214 1230
imp 1230 1214
imp 1232 89
imp 1231 1233
spec 687 5 1155
mp 1231 1155 1155
intro 1236
intro 1237
mp 1234 1235 1238
intro 1239
dne 1240
mp 1214 1241 1155
mp 1230 1155 1242
intro 1243
mp 1215 1226 1244
mp 1137 1210 1245
mp 238 1246 1155
mp 1124 1208 1247
intro 1248
mp 1148 1207 1249
intro 1250
mp 1151 1206 1251
intro 1252
intro 1253
intro 1208
intro 1255
mp 522 1155 1256
intro 1257
dne 1258
mp 238 1254 1259
intro 1260
intro 1207
intro 1262
mp 522 1155 1263
intro 1264
dne 1265
mp 247 1261 1266
intro 1267
mp 523 1268 1155
mp 1205 1155 1269
intro 1270
gen 1271
mp 525 1197 1272
intro 1273
dne 1274
mp 1154 1155 1275
intro 1276
= 229 5
= 1163 17
imp 1279 89
all 1280
imp 1281 89
= 229 1
imp 1283 89
imp 1167 1284
spec 199 229 1155
spec 1285 5 1286
mp 1282 1287 1155
= 1 1105
= 657 229
* 229 51
= 1291 1
+ 51 51
= 1 1293
= 1293 1
+ 51 0
s 1296
= 1297 203
add0 51
law 1299
refl 1297
law 1301
subst 1298 1296 51 1300 1302
addS 51 0
law 1304
subst 1295 1297 229 1303 1305
refl 1293
law 1307
subst 1294 1293 229 1306 1308
refl 229
law 1310
subst 515 229 1293 1309 1311
* 1293 51
= 1313 1
+ 330 330
= 1315 1
+ 51 330
= 1317 278
spec 56 51 1155
refl 1317
law 1320
subst 1318 330 51 1319 1321
+ 1 330
= 1315 1323
refl 1315
law 1325
subst 1324 330 51 1319 1326
subst 1316 1317 1293 1322 1327
* 1293 1
+ 55 55
= 1329 1330
+ 51 5
* 1332 1
+ 55 59
= 1333 1334
all 1335
spec 80 51 1155
spec 1336 51 1337
spec 1331 51 1338
subst 1314 1315 1293 1328 1339
= 1291 52
refl 1291
law 1342
subst 1341 229 1293 1309 1343
subst 1292 1313 1293 1340 1344
subst 1292 1293 229 1312 1345
subst 1290 51 1 1194 1346
refl 657
law 1348
subst 1289 657 229 1347 1349
subst 1283 657 5 1155 1350
mp 1278 1288 1351
intro 1352
mp 240 1156 1353
= 59 137
imp 1355 89
all 1356
imp 1357 89
imp 1358 1146
imp 1359 89
imp 1360 89
imp 247 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
spec 1364 1 1155
imp 318 271
imp 1050 1368
spec 322 1 1155
spec 321 5 1370
spec 1369 17 1371
mp 238 1372 1155
* 5 229
= 1374 17
spec 1048 229 1155
* 17 229
= 1377 1
+ 5 5
* 229 17
= 1 1380
= 1380 1
* 1293 5
* 1293 17
= 1384 1
* 51 5
+ 1386 1386
* 51 17
+ 1388 1388
= 1389 1
+ 5 1386
+ 17 1388
= 1392 25
spec 56 5 1155
refl 1391
law 1395
subst 1393 1386 5 1394 1396
+ 1 1388
= 1389 1398
refl 1387
law 1400
subst 1399 1386 5 1394 1401
subst 1390 1391 1379 1397 1402
spec 1331 5 1338
subst 1385 1387 1379 1403 1404
* 1 17
= 1380 1406
refl 1105
law 1408
subst 1407 229 1293 1309 1409
subst 1382 1383 1379 1405 1410
subst 1381 1105 1379 1411 1409
* 5 1293
* 17 1293
= 1414 1
* 5 51
+ 1416 1416
* 17 51
+ 1418 1418
= 1419 1
+ 5 1416
+ 17 1418
= 1422 25
spec 53 5 1155
refl 1421
law 1425
subst 1423 1416 5 1424 1426
+ 1 1418
= 1419 1428
refl 1417
law 1430
subst 1429 1416 5 1424 1431
subst 1420 1421 1379 1427 1432
* 17 278
+ 1418 70
= 1434 1435
* 122 8
+ 158 310
= 1437 1438
all 1439
spec 74 5 1155
spec 1440 51 1441
spec 1436 51 1442
subst 1415 1417 1379 1433 1443
= 1377 70
refl 1374
law 1446
subst 1445 229 1293 1309 1447
subst 1378 1413 1379 1444 1448
subst 1378 1379 1105 1412 1449
subst 1378 1105 17 1155 1450
mp 1375 1376 1451
intro 1452
mp 1050 1373 1453
mp 490 1155 1454
spec 1144 1 1155
mp 247 1456 1155
s 1162
* 1458 1
= 1459 122
imp 1460 89
all 1461
imp 1462 89
= 1459 137
imp 1464 89
all 1465
imp 1466 89
spec 1465 1 1155
* 1458 5
= 1469 1
* 229 59
* 229 69
= 1472 1
= 1472 657
refl 1471
law 1475
subst 1474 59 17 1155 1476
subst 1473 1380 122 1155 1477
= 1 1472
* 229 64
= 1480 1469
refl 5
law 1482
subst 495 5 229 1155 1483
* 229 1105
= 1485 1
+ 1 674
+ 1 1487
= 1 1469
+ 51 1293
+ 51 1490
* 1491 1
* 1491 5
= 1493 1
* 1490 1
+ 55 1495
* 1490 5
+ 1386 1497
= 1498 1
+ 1 1495
+ 5 1497
= 1501 8
= 1497 1
+ 55 1329
+ 1386 1383
= 1505 1
+ 1 1329
+ 5 1383
= 1508 8
= 1383 1
= 1387 1
+ 1 55
= 1391 8
spec 56 1 1155
refl 1512
law 1515
subst 1513 55 1 1514 1516
+ 1 1386
= 1387 1518
refl 1330
law 1520
subst 1519 55 1 1514 1521
subst 1511 1512 674 1517 1522
spec 1331 1 1338
subst 1510 1330 674 1523 1524
refl 1507
law 1526
subst 1509 1329 674 1525 1527
+ 1 1383
= 1505 1529
refl 1504
law 1531
subst 1530 55 1 1514 1532
subst 1506 1507 1487 1528 1533
= 1495 1504
spec 1336 1293 1337
spec 1535 1 1536
subst 1503 1504 1487 1534 1537
refl 1500
law 1539
subst 1502 1495 1487 1538 1540
+ 1 1497
= 1498 1542
refl 1496
law 1544
subst 1543 55 1 1514 1545
subst 1499 1500 1488 1541 1546
= 1492 1496
spec 1336 1490 1337
spec 1548 1 1549
subst 1494 1496 1488 1547 1550
= 1469 64
= 1458 1
+ 1490 51
= 1554 1
+ 1293 51
+ 51 1556
= 1557 278
+ 1293 1
+ 51 278
= 1559 1560
+ 1332 1
+ 51 8
= 1562 1563
all 1564
spec 23 51 1155
spec 1565 51 1566
spec 1561 51 1567
refl 1557
law 1569
subst 1558 1556 1490 1568 1570
+ 1490 1
+ 51 1559
= 1572 1573
spec 1565 1293 1566
spec 1574 51 1575
subst 1555 1557 1491 1571 1576
s 1490
= 1 1554
+ 1490 0
s 1580
= 1581 203
add0 1490
law 1583
refl 1581
law 1585
subst 1582 1580 1490 1584 1586
addS 1490 0
law 1588
subst 1555 1581 1578 1587 1589
refl 1554
law 1591
subst 1579 1554 1578 1590 1592
= 1458 203
= 1162 1
s 1293
= 1 1556
= 1556 1
+ 1293 0
s 1599
= 1600 203
add0 1293
law 1602
refl 1600
law 1604
subst 1601 1599 1293 1603 1605
addS 1293 0
law 1607
subst 1598 1600 1596 1606 1608
refl 1556
law 1610
subst 1597 1556 1596 1609 1611
= 1162 203
refl 1162
law 1614
subst 1613 229 1293 1309 1615
subst 1595 1596 1556 1612 1616
subst 1595 1556 1490 1568 1617
refl 1458
law 1619
subst 1594 1162 1490 1618 1620
subst 1553 1578 1554 1593 1621
subst 1553 1554 1491 1577 1622
refl 1459
law 1624
subst 1552 1458 1491 1623 1625
subst 1470 1492 1488 1551 1626
subst 1489 1459 1488 1627 1625
* 1293 674
* 1293 1379
= 1630 1
+ 674 674
+ 1379 1
+ 5 8
= 1633 1634
spec 23 1 1155
spec 22 1 1636
spec 1635 674 1637
* 51 674
+ 1639 1639
* 51 1379
+ 1641 1641
= 1642 1
+ 674 1639
+ 1379 1641
= 1645 1633
= 1641 1
* 51 8
+ 1386 55
= 1648 1649
all 1650
spec 74 51 1155
spec 1651 1 1652
spec 1650 1 1653
subst 1647 1330 674 1523 1654
refl 1644
law 1656
subst 1646 1639 674 1655 1657
+ 1 1641
= 1642 1659
refl 1640
law 1661
subst 1660 1639 674 1655 1662
subst 1643 1644 1632 1658 1663
spec 1331 674 1338
subst 1631 1640 1632 1664 1665
subst 1631 1632 1488 1638 1666
* 1293 657
* 1293 1105
= 1669 1329
= 1105 1
= 1105 64
subst 1672 229 1293 1309 1349
subst 1671 1329 674 1525 1673
refl 1668
law 1675
subst 1670 657 674 1674 1676
* 1 1105
= 1485 1678
* 229 657
refl 1680
law 1681
subst 1679 229 1293 1309 1682
subst 1486 1668 1629 1677 1683
subst 1486 1629 1488 1667 1684
subst 1486 1488 1459 1628 1685
subst 1481 229 5 1484 1686
subst 1479 1471 1459 1687 1476
subst 1470 1471 122 1478 1688
mp 1460 1468 1689
intro 1690
mp 1467 1155 1691
intro 1692
gen 1693
mp 237 1155 1694
intro 1695
dne 1696
mp 1463 1155 1697
intro 1698
mp 1142 1457 1699
mp 1124 1455 1700
intro 1701
mp 1199 1207 1702
intro 1703
mp 1202 1367 1704
intro 1705
intro 1706
mp 238 1707 1259
intro 1708
mp 247 1709 1266
intro 1710
mp 523 1711 1155
mp 1366 1155 1712
intro 1713
gen 1714
mp 525 1354 1715
intro 1716
dne 1717
mp 1205 1155 1718
intro 1719
gen 1720
mp 681 1155 1721
intro 1722
dne 1723
mp 1154 1155 1724
intro 1725
mp 1131 1277 1726
intro 1727
dne 1728
intro 1729
intro 1730
gen 1731
intro 1732
spec 1129 1 1155
mp 1125 1155 1155
intro 1735
intro 1736
mp 1128 1734 1737
intro 1738
dne 1739
= 229 51
imp 1741 89
mp 244 1155 1155
intro 1743
intro 1744
mp 246 1155 1745
intro 1746
dne 1747
spec 243 229 1748
spec 687 1 1155
mp 683 1155 1155
intro 1751
intro 1752
mp 686 1750 1753
intro 1754
dne 1755
mp 678 1756 1155
mp 682 1749 1757
= 51 229
spec 1159 229 1160
mp 510 1155 1155
intro 1761
intro 1762
mp 520 1155 1763
intro 1764
dne 1765
mp 510 1760 1766
subst 515 229 51 1155 1311
mp 1759 1767 1768
intro 1769
mp 1742 1758 1770
subst 515 229 1 1771 1311
mp 515 1155 1772
intro 1773
mp 1096 1740 1774
intro 1775
intro 1776
gen 1777
mp 1145 1733 1778
intro 1779
spec 1132 1 1155
mp 1124 1781 1155
= 657 122
imp 1783 89
all 1784
imp 1785 89
imp 318 682
imp 1786 1787
imp 271 682
imp 1230 1789
all 1790
spec 322 229 1155
spec 1791 5 1792
spec 1788 1 1793
mp 1230 1794 1242
mp 271 1795 1155
mp 682 1782 1796
intro 1797
mp 1215 1226 1798
intro 1799
intro 1800
gen 1801
gen 1802
mp 1141 1780 1803
intro 1804
mp 1126 1155 1155
intro 1806
intro 1807
mp 1128 1734 1808
intro 1809
dne 1810
mp 1124 1811 1155
mp 684 1155 1155
intro 1813
intro 1814
mp 686 1750 1815
intro 1816
dne 1817
mp 682 1818 1155
mp 678 1812 1819
intro 1820
intro 1821
gen 1822
mp 1133 1805 1823
intro 1824
imp 647 201
+ 1105 1
= 1827 17
imp 1828 89
imp 656 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 652 1834
imp 1835 89
imp 1826 1836
imp 1837 89
imp 1838 89
all 1839
spec 608 1 1155
spec 607 229 1841
imp 647 495
= 658 122
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 656 1848
imp 1849 89
imp 652 1850
imp 1851 89
imp 1843 1852
imp 1853 89
imp 1854 89
all 1855
imp 1080 89
all 1857
imp 1858 89
spec 645 5 1155
spec 1859 229 1860
= 122 1120
imp 1862 89
all 1863
imp 1864 89
= 17 1106
spec 1863 5 1155
+ 1380 51
= 1 1868
= 1868 1
imp 647 272
+ 1380 1
= 1872 122
imp 1873 89
imp 656 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 652 1879
imp 1880 89
imp 1871 1881
imp 1882 89
imp 647 572
* 229 122
+ 1885 1
= 1886 137
imp 1887 89
imp 656 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 652 1893
imp 1894 89
imp 1884 1895
imp 1896 89
imp 647 610
= 658 137
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 656 1903
imp 1904 89
imp 652 1905
imp 1906 89
imp 1898 1907
imp 1908 89
imp 1909 1873
imp 1897 1910
= 1872 745
imp 1912 89
imp 656 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 652 1918
imp 1919 89
imp 1871 1920
imp 1921 89
= 1 137
imp 647 1923
= 658 745
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 656 1929
imp 1930 89
imp 652 1931
imp 1932 89
imp 1924 1933
imp 1934 89
= 1827 137
imp 1935 1936
imp 1922 1937
all 1938
= 583 990
imp 1940 89
imp 581 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 577 1946
imp 1947 89
imp 573 1948
imp 1949 89
= 1 745
imp 572 1951
= 612 990
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 557 1957
imp 1958 89
imp 577 1959
imp 1960 89
imp 1952 1961
imp 1962 89
= 558 745
imp 1963 1964
imp 1950 1965
all 1966
all 1967
spec 809 17 1155
spec 1968 229 1969
spec 1939 5 1970
spec 1911 1 1971
mp 1883 1972 1155
mp 1854 1973 1155
= 1868 1872
imp 1909 239
= 122 674
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1976
imp 1981 1982
imp 1982 1981
imp 1984 89
imp 1983 1985
spec 1103 17 1155
mp 1983 1155 1155
intro 1988
intro 1989
mp 1986 1987 1990
intro 1991
dne 1992
mp 1981 1993 1155
spec 1976 1 1994
mp 1854 1995 1155
subst 241 1 51 1996 1193
refl 1106
law 1998
subst 1975 51 1 1997 1999
subst 1870 1827 17 1974 2000
subst 1869 1106 17 2001 1999
mp 1866 1867 2002
intro 2003
mp 1865 1155 2004
intro 2005
gen 2006
mp 1856 1861 2007
intro 2008
dne 2009
mp 1137 1155 2010
intro 2011
gen 2012
mp 1840 1842 2013
intro 2014
dne 2015
intro 2016
mp 1125 1155 2017
subst 495 5 1120 1155 1483
spec 1118 1 1155
subst 1096 1120 5 2019 2020
mp 1215 1155 2021
intro 2022
gen 2023
mp 1123 1155 2024
intro 2025
dne 2026
intro 2027
mp 1126 2018 2028
intro 2029
gen 2030
mp 1130 1825 2031
intro 2032
spec 1112 1 1155
imp 1117 1111
imp 1111 1117
imp 2036 89
imp 2035 2037
spec 687 1120 1155
mp 2035 1155 1155
intro 2040
intro 2041
mp 2038 2039 2042
intro 2043
dne 2044
mp 1117 2045 1155
mp 1111 2034 2046
intro 2047
gen 2048
mp 1119 2033 2049
intro 2050
= 657 1868
imp 2052 89
spec 1109 5 1155
spec 2053 1 2054
mp 1107 2055 1155
mp 89 1155 2056
intro 2057
gen 2058
mp 1109 1155 2059
intro 2060
dne 2061
intro 2062
gen 2063
mp 1113 2051 2064
intro 2065
imp 214 89
s 1868
+ 2068 1
= 2069 1868
imp 2070 89
all 2071
imp 2072 89
spec 191 1106 1155
+ 1868 1
= 2075 1868
imp 2076 89
all 2077
imp 2078 89
+ 1885 51
s 2080
+ 2081 1
= 2082 2080
imp 2083 89
all 2084
imp 2085 89
+ 2080 1
= 2087 5
imp 2088 89
all 2089
imp 2090 89
= 2082 5
imp 2092 89
all 2093
imp 2094 89
imp 2091 2095
imp 2086 2096
* 229 137
+ 2098 51
s 2099
+ 2100 1
= 2101 17
imp 2102 89
all 2103
imp 2104 89
= 2101 5
imp 2106 89
all 2107
imp 2108 89
imp 118 2109
imp 2105 2110
all 2111
s 1106
spec 135 2113 1155
spec 2112 1106 2114
spec 2097 1106 2115
* 229 178
+ 2117 1
= 2118 1868
imp 2119 89
all 2120
imp 2121 89
= 2069 2117
imp 2123 89
all 2124
imp 2125 89
* 229 374
= 2082 2127
imp 2128 89
all 2129
imp 2130 89
+ 2127 1
= 2132 5
imp 2133 89
all 2134
imp 2135 89
imp 2136 2095
imp 2131 2137
* 229 6
spec 2112 2139 2114
spec 2138 1106 2140
= 2113 2139
= 2068 1
imp 2143 2095
spec 120 2113 1155
spec 2144 2139 2145
+ 51 1379
+ 51 2147
= 1 2117
= 2117 1
* 1293 1332
+ 51 17
* 1293 2152
= 2153 1
+ 1332 1332
+ 2152 2152
= 2156 1
+ 5 1332
+ 51 2158
+ 17 2152
+ 51 2160
= 2161 278
+ 17 278
+ 51 25
= 2163 2164
+ 122 8
+ 5 123
= 2166 2167
all 2168
spec 34 5 1155
spec 2169 51 2170
spec 2165 5 2171
refl 2159
law 2173
subst 2162 2158 2147 2172 2174
+ 2152 1
= 2176 2164
spec 1565 5 1566
spec 2177 1332 2178
subst 2157 2159 2148 2175 2179
* 51 1332
+ 2181 2181
* 51 2152
+ 2183 2183
= 2184 1
+ 1332 2181
+ 2152 2183
= 2187 2176
= 2183 1
+ 330 1386
+ 330 1388
= 2191 1
+ 51 1386
+ 51 1388
= 2194 278
refl 2193
law 2196
subst 2195 1386 5 1394 2197
= 2191 1398
refl 2190
law 2200
subst 2199 330 51 1319 2201
subst 2192 2193 1332 2198 2202
* 51 278
+ 330 55
= 2204 2205
spec 1651 51 1652
spec 2206 5 2207
subst 2189 2190 1332 2203 2208
refl 2186
law 2210
subst 2188 2181 1332 2209 2211
+ 1 2183
= 2184 2213
refl 2182
law 2215
subst 2214 2181 1332 2209 2216
subst 2185 2186 2155 2212 2217
spec 1331 1332 1338
subst 2154 2182 2155 2218 2219
subst 2154 2155 2148 2180 2220
* 1293 6
* 1293 178
= 2223 1329
= 178 1
+ 5 51
= 25 42
spec 15 5 1155
spec 2227 51 2228
+ 17 51
= 1 2230
= 2230 1
+ 5 0
s 2233
+ 17 0
s 2235
= 2236 203
add0 5
law 2238
refl 2234
law 2240
subst 2237 2233 5 2239 2241
addS 5 0
law 2243
subst 2232 2234 6 2242 2244
refl 2226
law 2246
subst 2231 2226 6 2245 2247
subst 2225 2226 1332 2229 2248
refl 2222
law 2250
subst 2224 6 1332 2249 2251
* 1 178
= 2117 2253
refl 2139
law 2255
subst 2254 229 1293 1309 2256
subst 2150 2222 2151 2252 2257
subst 2150 2151 2148 2221 2258
subst 2149 2139 2148 2259 2256
+ 2147 51
+ 17 17
+ 51 2262
+ 2263 51
= 2264 1
+ 1379 51
+ 51 2266
+ 2262 51
+ 51 2268
= 2269 278
= 2268 1
+ 5 2226
+ 17 2230
= 2273 25
refl 2272
law 2275
subst 2274 2226 1332 2229 2276
+ 2262 1
+ 17 25
= 2278 2279
= 169 2166
all 2281
spec 23 5 1155
spec 2282 5 2283
spec 2280 51 2284
subst 2271 2272 2158 2277 2285
subst 2271 2158 2147 2172 2286
refl 2267
law 2288
subst 2270 2266 2147 2287 2289
+ 2263 1
+ 51 2278
= 2291 2292
spec 1565 1379 1566
spec 2293 51 2294
subst 2265 2267 2148 2290 2295
s 2147
= 1 2264
+ 2147 0
s 2299
+ 2263 0
s 2301
= 2302 203
add0 2147
law 2304
refl 2300
law 2306
subst 2303 2299 2147 2305 2307
addS 2147 0
law 2309
subst 2265 2300 2297 2308 2310
refl 2261
law 2312
subst 2298 2261 2297 2311 2313
= 2068 203
+ 1 51
= 1868 2316
subst 2317 1105 1379 1411 1999
subst 1870 2266 2147 2287 2318
refl 2113
law 2320
subst 2315 1106 2147 2319 2321
subst 2143 2297 2261 2314 2322
subst 2143 2261 2148 2296 2323
subst 2143 2148 2139 2260 2324
mp 2142 2146 2325
mp 2126 2141 2326
= 1827 1868
imp 2328 89
all 2329
imp 2330 89
= 2118 1105
imp 2332 89
all 2333
imp 2334 89
= 2132 1380
imp 2336 89
all 2337
imp 2338 89
= 1872 5
imp 2340 89
all 2341
imp 2342 89
imp 2343 2136
imp 2339 2344
* 229 414
+ 2346 1
= 2347 17
imp 2348 89
all 2349
imp 2350 89
= 2347 5
imp 2352 89
all 2353
imp 2354 89
imp 118 2355
imp 2351 2356
all 2357
spec 135 2139 1155
spec 2358 657 2359
spec 2345 1106 2360
= 460 5
imp 2362 89
all 2363
imp 2364 89
= 2132 1105
imp 2366 89
all 2367
imp 2368 89
imp 2365 2369
imp 510 2370
= 1872 1105
imp 2372 89
all 2373
imp 2374 89
imp 118 2375
imp 510 2376
all 2377
= 230 122
imp 2379 89
all 2380
imp 2381 89
= 1872 158
imp 2383 89
all 2384
imp 2385 89
imp 118 2386
imp 2382 2387
all 2388
all 2389
spec 167 229 1155
spec 2390 229 2391
spec 2378 6 2392
spec 2371 1 2393
spec 102 229 1155
mp 510 2394 2395
spec 339 1 1155
spec 338 5 2397
mp 2067 2398 1155
mp 196 2396 2399
mp 2335 2361 2400
imp 1671 2343
spec 120 657 1155
spec 2402 1106 2403
mp 1107 2404 1155
mp 2331 2401 2405
mp 2122 2327 2406
mp 2073 2116 2407
spec 102 1106 1155
mp 2079 2408 2409
mp 2073 2074 2410
mp 89 1155 2411
intro 2412
s 1380
+ 2414 1
= 2415 1380
imp 2416 89
all 2417
imp 2418 89
spec 191 1105 1155
= 1872 1380
imp 2421 89
all 2422
imp 2423 89
s 1885
+ 2425 1
= 2426 1885
imp 2427 89
all 2428
imp 2429 89
= 1886 5
imp 2431 89
all 2432
imp 2433 89
= 2426 5
imp 2435 89
all 2436
imp 2437 89
imp 2434 2438
imp 2430 2439
s 2098
+ 2441 1
= 2442 17
imp 2443 89
all 2444
imp 2445 89
= 2442 5
imp 2447 89
all 2448
imp 2449 89
imp 118 2450
imp 2446 2451
all 2452
s 1105
spec 135 2454 1155
spec 2453 1105 2455
spec 2440 1105 2456
= 1827 1380
imp 2458 89
all 2459
imp 2460 89
= 2415 1105
imp 2462 89
all 2463
imp 2464 89
= 2426 1380
imp 2466 89
all 2467
imp 2468 89
imp 2343 2438
imp 2469 2470
spec 2453 657 2455
spec 2471 1105 2472
= 2454 657
= 2414 1
imp 2475 2438
spec 120 2454 1155
spec 2476 657 2477
subst 1289 657 1106 1155 1349
subst 1869 1106 2147 2319 1999
s 1379
= 1 2268
+ 1379 0
s 2483
+ 2262 0
s 2485
= 2486 203
add0 1379
law 2488
refl 2484
law 2490
subst 2487 2483 1379 2489 2491
addS 1379 0
law 2493
subst 2271 2484 2481 2492 2494
refl 2266
law 2496
subst 2482 2266 2481 2495 2497
= 2414 203
refl 2454
law 2500
subst 2499 1105 1379 1411 2501
subst 2475 2481 2266 2498 2502
subst 2475 2266 2147 2287 2503
subst 2475 2147 1106 2480 2504
subst 2475 1106 657 2479 2505
mp 2474 2478 2506
mp 2465 2473 2507
spec 2378 1 2392
spec 2377 5 2509
mp 510 2510 2395
mp 214 2511 1155
mp 2461 2508 2512
mp 2419 2457 2513
spec 102 1105 1155
mp 2424 2514 2515
mp 2419 2420 2516
mp 89 1155 2517
intro 2518
mp 2067 2413 2519
intro 2520
dne 2521
intro 2522
gen 2523
gen 2524
mp 1110 2066 2525
intro 2526
imp 1854 670
spec 672 5 1155
spec 2528 1 2529
mp 669 2530 1155
mp 1232 1155 1155
intro 2532
intro 2533
mp 1234 1235 2534
intro 2535
dne 2536
imp 201 1230
imp 1230 201
imp 2539 89
imp 2538 2540
imp 201 1786
imp 1786 201
imp 2543 89
imp 2542 2544
imp 2545 89
imp 1854 2546
= 70 137
imp 2548 89
all 2549
imp 2550 89
imp 201 2551
imp 2551 201
imp 2553 89
imp 2552 2554
imp 2555 89
imp 1080 2556
all 2557
spec 1058 5 1155
spec 2558 229 2559
spec 2547 1 2560
mp 669 2561 1155
mp 2538 1155 1155
intro 2563
intro 2564
mp 2541 2562 2565
intro 2566
dne 2567
mp 201 2568 1155
mp 1230 2537 2569
mp 1214 1155 2570
intro 2571
mp 202 2531 2572
intro 2573
gen 2574
intro 2575
mp 1099 1155 2576
imp 669 89
all 2578
spec 645 1 1155
spec 644 229 2580
= 0 51
= 278 51
imp 2583 89
all 2584
imp 2585 89
= 0 1
imp 2587 89
imp 282 2588
spec 199 0 1155
spec 2589 51 2590
spec 534 0 1155
mp 2586 2591 2592
imp 1854 239
spec 2594 1 1155
mp 669 2595 1155
imp 1854 201
all 2597
imp 1214 2598
imp 2598 1214
imp 2600 89
imp 2599 2601
spec 1094 5 1155
mp 2599 1155 1155
intro 2604
intro 2605
mp 2602 2603 2606
intro 2607
dne 2608
mp 1214 2609 1155
spec 2597 1 2610
mp 669 2611 1155
subst 241 1 0 2612 1193
subst 2587 1 51 2596 2613
mp 2582 2593 2614
mp 89 1155 2615
intro 2616
gen 2617
mp 2579 2581 2618
intro 2619
dne 2620
intro 2621
intro 2622
mp 1100 2577 2623
intro 2624
gen 2625
mp 1104 2527 2626
intro 2627
+ 17 1105
+ 0 657
= 2629 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
+ 122 69
+ 0 70
= 2638 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 641 201
all 2647
imp 282 2648
imp 2646 2649
spec 1086 1 1155
spec 1085 0 2651
spec 2650 229 2652
imp 682 2637
spec 856 229 1155
spec 2654 1 2655
mp 682 2656 1757
mp 2637 2653 2657
= 1293 229
spec 650 51 1155
mp 2659 2660 1312
intro 2661
mp 652 2658 2662
intro 2663
mp 1090 1155 2664
imp 2637 682
spec 719 229 1155
spec 2666 1 2667
+ 122 1105
= 2669 2630
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
+ 137 1105
+ 17 657
= 2677 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
spec 2597 1 1155
mp 669 2686 1155
+ 122 657
= 2629 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 2669 2678
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 2695
all 2703
spec 743 229 1155
spec 2704 1 2705
spec 2703 5 2706
+ 137 657
= 2629 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 1854 2715
+ 745 310
= 709 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 1080 2724
all 2725
spec 821 5 1155
spec 2726 229 2727
spec 2716 1 2728
mp 669 2729 1155
mp 2695 2707 2730
subst 2685 1 0 2687 2731
mp 2676 1155 2732
intro 2733
gen 2734
mp 2579 2581 2735
intro 2736
dne 2737
mp 2637 2668 2738
mp 682 1818 2739
intro 2740
mp 1091 2665 2741
intro 2742
gen 2743
mp 1095 2628 2744
intro 2745
= 460 17
imp 2747 89
all 2748
imp 2749 89
= 179 137
imp 2751 89
all 2752
imp 2753 89
imp 581 114
imp 2754 2755
imp 913 2756
all 2757
spec 903 5 1155
spec 2758 1 2759
spec 901 17 2760
+ 745 158
= 2762 811
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
+ 990 723
= 722 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
+ 990 721
= 2778 724
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 731
imp 2777 2786
+ 137 991
+ 122 993
= 2788 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
+ 122 991
+ 17 993
= 2797 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
= 2788 2798
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2805 2812
imp 2796 2813
all 2814
all 2815
spec 925 5 1155
spec 2816 1 2817
spec 923 122 2818
spec 2787 17 2819
imp 572 1923
= 612 745
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 557 2826
imp 2827 89
imp 577 2828
imp 2829 89
imp 2821 2830
imp 2831 89
= 732 2770
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2832 2839
imp 272 1951
= 630 990
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 297 2846
imp 2847 89
imp 423 2848
imp 2849 89
imp 2841 2850
imp 2851 89
v n7
+ 2853 310
= 709 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2852 2861
all 2862
spec 821 122 1155
spec 2863 5 2864
spec 2840 1 2865
mp 1080 2866 1155
mp 2724 2820 2867
mp 2769 2868 1155
mp 818 2761 2869
mp 1077 1155 1155
intro 2871
intro 2872
mp 1079 1155 2873
intro 2874
dne 2875
= 278 374
imp 2877 89
all 2878
imp 2879 89
= 278 414
imp 2881 89
all 2882
imp 2883 89
= 415 5
imp 2885 89
all 2886
imp 2887 89
imp 2888 282
imp 2884 2889
imp 118 282
imp 423 2891
all 2892
spec 135 51 1155
spec 2893 178 2894
spec 2890 5 2895
= 2 122
imp 2897 89
all 2898
imp 2899 89
imp 107 534
spec 185 0 1155
spec 2901 17 2902
spec 107 17 1155
mp 2900 2903 2904
mp 2880 2896 2905
mp 2750 2906 1155
mp 423 2876 2907
mp 297 1155 1155
intro 2909
intro 2910
mp 1075 2908 2911
intro 2912
dne 2913
mp 297 2870 2914
mp 2750 2915 1155
intro 2916
gen 2917
intro 2918
intro 2919
gen 2920
gen 2921
gen 2922
mp 1087 2746 2923
intro 2924
+ 137 158
= 2926 710
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
+ 0 723
= 732 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 318
spec 719 5 1155
spec 2942 17 2943
+ 745 721
= 2945 724
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
+ 17 824
= 2953 837
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 913 2960
all 2961
spec 743 5 1155
spec 2962 1 2963
spec 741 17 2964
+ 745 723
= 732 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 623 2973
imp 272 1923
= 630 745
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 297 2980
imp 2981 89
imp 423 2982
imp 2983 89
imp 2975 2984
imp 2985 89
+ 990 310
= 709 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2986 2994
all 2995
spec 821 17 1155
spec 2996 5 2997
spec 2974 1 2998
mp 641 2999 1155
mp 818 2965 3000
subst 2952 1 0 1155 3001
mp 2933 2944 3002
intro 3003
mp 1051 1155 3004
imp 572 201
= 612 0
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 557 3011
imp 3012 89
imp 577 3013
imp 3014 89
imp 3006 3015
imp 3016 89
imp 3017 89
all 3018
imp 1043 89
all 3020
imp 3021 89
spec 645 0 1155
spec 3022 5 3023
= 122 0
imp 3025 201
= 278 137
imp 3027 89
all 3028
imp 3029 89
+ 723 5
= 3031 0
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 581 3036
imp 3037 89
imp 3030 3038
imp 3039 89
imp 3026 3040
imp 3041 89
imp 3042 201
spec 1045 17 1155
spec 3043 1 3044
mp 3017 3045 1155
= 2945 2934
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 114
imp 114 3053
imp 3055 89
imp 3054 3056
= 17 137
imp 3025 3058
= 460 137
imp 3060 89
all 3061
imp 3062 89
+ 723 122
= 3064 745
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3063 3069
imp 3070 89
imp 3030 3071
imp 3072 89
imp 3059 3073
imp 3074 89
+ 990 824
+ 0 827
= 3076 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 786
imp 786 3084
imp 3086 89
imp 3085 3087
imp 3088 89
imp 3042 3089
imp 3075 3090
= 5 745
imp 954 3092
= 965 990
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 964 3098
imp 3099 89
imp 960 3100
imp 3101 89
imp 3093 3102
imp 3103 89
imp 954 201
= 978 0
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 779 3110
imp 3111 89
imp 960 3112
imp 3113 89
imp 3105 3114
imp 3115 89
+ 2853 991
+ 0 993
= 3117 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 114
imp 114 3125
imp 3127 89
imp 3126 3128
imp 3129 89
imp 3116 3130
imp 3104 3131
all 3132
= 745 0
= 5 990
imp 3134 3135
= 278 990
imp 3137 89
all 3138
imp 3139 89
= 179 990
imp 3141 89
all 3142
imp 3143 89
+ 993 17
= 3145 2853
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3140 3152
imp 3153 89
imp 3136 3154
imp 3155 89
imp 3134 495
= 7 990
imp 3158 89
all 3159
imp 3160 89
+ 993 5
= 3162 122
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3161 3167
imp 3168 89
imp 3140 3169
imp 3170 89
imp 3157 3171
imp 3172 89
v n8
* 2853 5
+ 3174 3175
* 2853 1
+ 137 3177
= 3176 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 114
imp 114 3185
imp 3187 89
imp 3186 3188
imp 3189 89
imp 3173 3190
imp 3156 3191
all 3192
all 3193
= 990 0
imp 3195 955
= 278 2853
imp 3197 89
all 3198
imp 3199 89
= 179 2853
imp 3201 89
all 3202
imp 3203 89
+ 3177 17
= 3205 137
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3200 3212
imp 3213 89
imp 3196 3214
imp 3215 89
imp 3195 495
= 7 2853
imp 3218 89
all 3219
imp 3220 89
+ 3177 5
= 3222 122
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 3200 3229
imp 3230 89
imp 3217 3231
imp 3232 89
* 3174 5
+ 745 3234
* 3174 1
+ 137 3236
= 3235 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 114
imp 114 3244
imp 3246 89
imp 3245 3247
imp 3248 89
imp 3233 3249
imp 3216 3250
all 3251
all 3252
all 3253
spec 1012 17 1155
spec 3254 122 3255
spec 3194 0 3256
spec 3133 5 3257
spec 3091 1 3258
mp 1026 3259 1155
mp 3017 3260 1155
mp 3054 1155 1155
intro 3262
intro 3263
mp 3057 3261 3264
intro 3265
dne 3266
= 310 137
imp 3268 89
all 3269
imp 3270 89
= 723 5
imp 3272 89
all 3273
imp 3274 89
= 2953 3077
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3275 3282
spec 856 17 1155
spec 3283 122 3284
mp 3271 3285 1155
mp 3053 3267 3286
subst 786 1 0 3046 3287
mp 272 1155 3288
intro 3289
gen 3290
mp 3019 3024 3291
intro 3292
dne 3293
intro 3294
mp 1052 3005 3295
intro 3296
intro 3297
gen 3298
gen 3299
gen 3300
mp 1059 2925 3301
intro 3302
= 0 0
imp 272 3304
+ 70 0
= 3306 0
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 423 3311
imp 3312 89
imp 423 3313
imp 3314 89
imp 3305 3315
imp 3316 89
= 1015 0
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 898 3322
imp 3323 89
imp 577 3324
imp 3325 89
imp 573 3326
imp 3327 89
imp 3017 114
imp 3328 3329
imp 3025 272
+ 723 17
= 3332 0
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 2754 3337
imp 3338 89
imp 3030 3339
imp 3340 89
imp 3331 3341
imp 3342 89
imp 3042 114
imp 3343 3344
all 3345
all 3330
all 3347
spec 1031 0 1155
spec 3348 5 3349
spec 3346 1 3350
spec 3330 0 3351
mp 1043 3352 1155
refl 0
law 3354
intro 3355
mp 3305 1155 3356
mp 423 1155 1155
* 5 0
+ 3359 0
= 3360 0
spec 3308 0 1155
* 17 0
+ 3363 0
= 3364 1
+ 0 0
add0 0
law 3367
+ 1 0
= 3364 3369
mul0 5
law 3371
refl 3360
law 3373
subst 3370 3359 0 3372 3374
subst 3365 3366 0 3368 3375
mp 3361 3362 3376
intro 3377
mp 3310 3358 3378
intro 3379
intro 3380
mp 3314 3357 3381
intro 3382
mp 3317 3353 3383
intro 3384
gen 3385
gen 3386
mp 1046 3303 3387
intro 3388
imp 572 89
imp 3063 1017
imp 3391 89
= 3332 745
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 2754 3397
imp 3398 89
= 122 17
imp 769 3394
imp 3401 89
imp 3400 89
imp 114 3403
= 415 745
imp 3405 89
all 3406
imp 3407 89
+ 721 122
= 3409 745
imp 3410 89
imp 3408 3411
imp 3412 89
+ 746 1
= 3414 990
imp 3415 89
all 3416
imp 3417 89
* 745 17
+ 3419 137
= 3420 990
imp 3421 89
imp 3418 3422
imp 3423 89
+ 824 1
= 3425 990
imp 3426 89
imp 3161 3427
imp 3428 89
= 137 1
imp 3430 89
imp 37 3431
imp 3432 89
imp 3429 3433
imp 3424 3434
s 990
+ 3436 1
= 3437 2853
imp 3438 89
all 3439
imp 3440 89
* 990 122
+ 3442 745
= 3443 2853
imp 3444 89
imp 3441 3445
imp 3446 89
+ 991 1
= 3448 2853
imp 3449 89
imp 3221 3450
imp 3451 89
= 745 1
imp 3453 89
imp 785 3454
imp 3455 89
imp 3452 3456
imp 3447 3457
all 3458
= 460 3174
imp 3460 89
all 3461
imp 3462 89
* 2853 137
+ 3464 17
= 3465 3174
imp 3466 89
imp 3463 3467
imp 3468 89
= 7 3174
imp 3470 89
all 3471
imp 3472 89
+ 3175 1
= 3474 3174
imp 3475 89
imp 3473 3476
imp 3477 89
= 137 5
imp 3479 787
imp 3480 89
imp 3478 3481
imp 3469 3482
all 3483
all 3484
v n9
= 460 3486
imp 3487 89
all 3488
imp 3489 89
* 3174 122
+ 3491 17
= 3492 3486
imp 3493 89
imp 3490 3494
imp 3495 89
= 7 3486
imp 3497 89
all 3498
imp 3499 89
+ 3234 1
= 3501 3486
imp 3502 89
imp 3500 3503
imp 3504 89
imp 3505 789
imp 3496 3506
all 3507
all 3508
all 3509
v n10
= 771 3511
imp 3512 89
imp 769 3513
imp 3514 89
= 780 3511
imp 3516 89
imp 779 3517
imp 3518 89
imp 3519 789
imp 3515 3520
all 3521
all 3522
all 3523
all 3524
spec 796 745 1155
spec 3525 137 3526
spec 3510 5 3527
spec 3485 122 3528
spec 3459 1 3529
spec 3435 17 3530
mp 3413 3531 1155
mp 3402 3532 1155
mp 3400 1155 1155
intro 3534
intro 3535
mp 3404 3533 3536
intro 3537
dne 3538
intro 3539
mp 769 1155 1155
mp 3393 3541 1155
intro 3542
mp 3402 3540 3543
mp 3400 1155 3544
intro 3545
gen 3546
mp 3395 1155 3547
intro 3548
dne 3549
intro 3550
mp 3396 1155 1155
intro 3552
intro 3553
mp 3398 1155 3554
intro 3555
dne 3556
mp 3396 3551 3557
intro 3558
mp 2754 1155 1155
intro 3560
intro 3561
mp 3398 1155 3562
intro 3563
dne 3564
mp 2754 3559 3565
intro 3566
= 5 137
imp 3025 3568
imp 3030 3399
imp 3570 89
imp 3569 3571
mp 3570 1155 1155
intro 3573
intro 3574
mp 3572 1155 3575
intro 3576
dne 3577
= 0 122
imp 3579 89
= 2 137
imp 3581 89
all 3582
imp 3583 89
imp 2588 282
imp 107 3585
spec 220 0 1155
spec 3586 122 3587
spec 107 122 1155
mp 3584 3588 3589
subst 201 0 122 1155 3355
mp 3025 1155 3591
intro 3592
mp 3580 3590 3593
mp 3030 3578 3594
mp 3399 3567 3595
intro 3596
mp 3063 1155 1155
mp 1016 3598 1155
intro 3599
mp 3392 3597 3600
mp 37 1155 3601
intro 3602
gen 3603
mp 1018 1155 3604
intro 3605
dne 3606
intro 3607
mp 1019 1155 1155
intro 3609
intro 3610
mp 1021 1155 3611
intro 3612
dne 3613
mp 1019 3608 3614
intro 3615
mp 898 1155 1155
intro 3617
intro 3618
mp 1021 1155 3619
intro 3620
dne 3621
mp 898 3616 3622
intro 3623
mp 1023 1155 1155
intro 3625
intro 3626
mp 1025 1155 3627
intro 3628
dne 3629
= 0 17
imp 3631 89
spec 3586 17 3587
mp 2900 3633 2904
subst 201 0 17 1155 3355
mp 572 1155 3635
intro 3636
mp 3632 3634 3637
mp 577 3630 3638
mp 1022 3624 3639
mp 114 1155 3640
intro 3641
mp 611 1155 1155
intro 3643
intro 3644
mp 622 1155 3645
intro 3646
dne 3647
mp 572 3648 1155
subst 241 1 122 3649 1193
mp 1014 1155 1155
intro 3651
intro 3652
mp 1025 1155 3653
intro 3654
dne 3655
mp 572 3656 1155
subst 786 122 1 3650 3657
mp 114 1155 3658
intro 3659
mp 3390 3642 3660
intro 3661
dne 3662
intro 3663
intro 3664
gen 3665
gen 3666
gen 3667
gen 3668
mp 1032 3389 3669
intro 3670
imp 954 89
+ 137 3175
+ 17 3177
= 3673 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
= 460 990
imp 3682 89
all 3683
imp 3684 89
imp 3161 786
imp 3685 3686
imp 3681 3687
+ 122 3234
+ 17 3236
= 3689 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3221 114
imp 3204 3698
imp 3697 3699
all 3700
spec 903 137 1155
spec 3701 5 3702
spec 3688 1 3703
= 992 2798
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
+ 745 993
= 2797 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
+ 990 3177
= 3673 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
+ 990 3175
= 3728 3674
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 3681
imp 3727 3736
+ 122 3236
= 3235 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
= 3235 3690
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3697 3752
imp 3745 3753
all 3754
* 3486 5
+ 137 3756
* 3486 1
+ 122 3758
= 3757 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
+ 122 3756
+ 17 3758
= 3767 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
= 3757 3768
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3775 3782
imp 3766 3783
all 3784
all 3785
spec 925 137 1155
spec 3786 5 3787
spec 3755 122 3788
spec 3737 1 3789
imp 3134 1923
= 3162 745
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3161 3796
imp 3797 89
imp 3140 3798
imp 3799 89
imp 3791 3800
imp 3801 89
+ 17 3175
= 3803 3720
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3802 3810
spec 2863 137 2864
spec 3811 5 3812
mp 976 3813 1155
mp 3719 3790 3814
+ 745 3177
= 3728 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
+ 745 3175
= 3824 3674
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 3735
imp 3823 3832
+ 2853 3234
= 3834 3738
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
= 3834 3690
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3697 3848
imp 3841 3849
all 3850
spec 3786 122 3787
spec 3851 17 3852
spec 3833 1 3853
mp 1001 3854 1155
+ 17 991
= 3856 994
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
+ 122 3175
= 3864 3674
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
+ 122 3177
= 3803 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3871 3879
+ 17 3234
= 3881 3738
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3697 3888
all 3889
spec 743 137 1155
spec 3890 1 3891
spec 3880 17 3892
imp 3134 610
= 3162 137
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3161 3899
imp 3900 89
imp 3140 3901
imp 3902 89
imp 3894 3903
imp 3904 89
= 3803 3816
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3905 3912
spec 2996 137 2997
spec 3913 1 3914
mp 989 3915 1155
mp 3863 3893 3916
mp 2812 3855 3917
mp 3711 3815 3918
mp 2805 3704 3919
mp 973 1155 1155
intro 3921
intro 3922
mp 975 1155 3923
intro 3924
dne 3925
= 0 137
imp 3927 89
= 2 745
imp 3929 89
all 3930
imp 3931 89
spec 3586 137 3587
spec 107 137 1155
mp 3932 3933 3934
subst 201 0 137 1155 3355
mp 954 1155 3936
intro 3937
mp 3928 3935 3938
mp 960 3926 3939
mp 964 1155 1155
intro 3941
intro 3942
mp 971 3940 3943
intro 3944
dne 3945
mp 964 3920 3946
mp 986 1155 1155
intro 3948
intro 3949
mp 988 1155 3950
intro 3951
dne 3952
mp 960 3953 3939
mp 779 1155 1155
intro 3955
intro 3956
mp 984 3954 3957
intro 3958
dne 3959
mp 779 3947 3960
mp 114 1155 3961
intro 3962
mp 977 1155 1155
intro 3964
intro 3965
mp 988 1155 3966
intro 3967
dne 3968
mp 954 3969 1155
subst 241 1 17 3970 1193
+ 745 937
+ 137 48
= 3972 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 3400
imp 3400 3980
imp 3982 89
imp 3981 3983
+ 990 937
= 3985 939
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 3430
imp 3430 3992
imp 3994 89
imp 3993 3995
imp 3996 89
spec 952 122 1155
spec 3997 17 3998
mp 3981 1155 1155
intro 4000
intro 4001
mp 3984 3999 4002
intro 4003
dne 4004
+ 990 69
+ 745 70
= 4006 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
subst 4014 137 0 1155 1155
mp 3980 4005 4015
subst 3430 17 1 3971 4016
mp 956 1155 1155
intro 4018
intro 4019
mp 975 1155 4020
intro 4021
dne 4022
mp 954 4023 1155
subst 786 122 1 4017 4024
mp 114 1155 4025
intro 4026
mp 3672 3963 4027
intro 4028
dne 4029
intro 4030
mp 1002 1155 4031
= 2797 994
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
= 992 2789
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
= 3728 3178
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 3681 3735
imp 4053 4054
spec 3851 5 3852
spec 4055 17 4056
= 3803 3178
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 3681 4064
spec 3890 5 3891
spec 4065 122 4066
mp 3719 4067 3814
mp 4046 4057 4068
subst 495 5 1 1155 1483
subst 3912 1 5 4070 3916
mp 4039 4069 4071
intro 4072
mp 1003 4032 4073
intro 4074
intro 4075
intro 4076
gen 4077
gen 4078
gen 4079
gen 4080
gen 4081
mp 1013 3671 4082
intro 4083
* 0 17
+ 137 4085
= 4086 1
= 938 1
add0 17
law 4089
= 938 123
spec 49 1 1155
refl 939
law 4093
subst 4091 48 0 4092 4094
subst 4088 2235 17 4090 4095
subst 4087 939 17 4096 1155
= 1 4086
+ 122 0
add0 122
law 4100
= 4086 138
spec 49 5 1155
refl 938
law 4104
subst 4102 937 0 4103 4105
subst 4087 4099 122 4101 4106
subst 4098 938 122 4107 4105
subst 3430 938 17 4097 4108
mp 3400 1155 4109
intro 4110
gen 4111
mp 942 1155 4112
intro 4113
dne 4114
mp 37 1155 4115
intro 4116
gen 4117
mp 945 1155 4118
intro 4119
dne 4120
intro 4121
mp 947 1155 4122
+ 137 937
= 4124 939
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
+ 17 937
= 4132 939
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
spec 935 0 1155
spec 4139 5 4140
subst 4131 5 1 1155 4141
intro 4142
mp 948 4123 4143
intro 4144
gen 4145
gen 4146
mp 953 4084 4147
intro 4148
+ 5 3363
+ 5 70
= 4150 4151
imp 4152 89
all 4153
imp 4154 89
spec 932 0 1155
+ 1 3359
= 4157 4157
spec 4153 0 1155
refl 4157
law 4160
mp 4158 4159 4161
intro 4162
mp 4155 4156 4163
intro 4164
gen 4165
gen 4166
mp 936 4149 4167
intro 4168
= 3824 3178
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
+ 745 3236
= 3834 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
+ 3174 3756
+ 990 3758
= 4184 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
* 3174 143
+ 2853 4193
= 4194 4176
imp 4195 89
all 4196
imp 4197 89
spec 4190 145 1155
* 2853 145
+ 990 4200
* 2853 25
+ 137 4202
= 4201 4203
spec 4196 25 1155
= 4194 1
* 2853 122
+ 990 4207
+ 4208 3175
* 3174 137
+ 2853 4210
* 3174 17
+ 4211 4212
= 4213 1
* 2853 17
+ 745 4215
+ 4216 3175
+ 990 3491
+ 4218 4212
= 4219 1
+ 3824 4215
+ 990 4212
+ 4222 3491
= 4223 1
+ 3178 4215
+ 3235 3491
= 4226 1
* 1 2853
* 17 2853
+ 4229 137
+ 4228 4230
* 3174 145
+ 745 4232
= 1 4233
= 4233 1
+ 4228 4229
+ 137 4236
* 5 3174
* 122 3174
+ 4238 4239
+ 745 4240
= 4241 1
+ 137 4229
+ 4228 4243
+ 745 4239
+ 4238 4245
+ 4238 1
= 4246 4247
+ 745 1
+ 1 745
= 4249 4250
spec 15 137 1155
spec 4251 4229 4252
refl 4244
law 4254
subst 4248 4243 4230 4253 4255
+ 745 4247
+ 4238 4249
= 4257 4258
+ 990 8
+ 990 1
+ 5 4261
= 4260 4262
all 4263
spec 34 137 1155
spec 4264 4228 4265
spec 4259 4229 4266
subst 4242 4244 4231 4256 4267
= 4233 4249
= 4232 1
* 2853 42
* 3174 885
= 4272 1
+ 3177 4215
+ 3234 3491
= 4275 1
+ 4228 4215
+ 4238 3491
= 4278 4247
* 1 3174
= 3236 4280
spec 66 2853 1155
spec 4281 17 4282
refl 4277
law 4284
subst 4279 4215 4229 4283 4285
+ 1 3491
= 4275 4287
spec 4281 1 4282
refl 4274
law 4290
subst 4288 3177 4228 4289 4291
subst 4276 4277 4236 4286 4292
* 3174 8
+ 3234 3236
= 4294 4295
* 3486 8
+ 3756 3758
= 4297 4298
all 4299
spec 74 2853 1155
spec 4300 1 4301
spec 4296 17 4302
subst 4273 4274 4236 4293 4303
= 4232 3236
+ 1 122
= 123 4306
spec 15 17 1155
spec 4307 1 4308
refl 4202
law 4310
subst 4305 25 42 4309 4311
subst 4270 4271 4236 4304 4312
refl 4203
law 4314
subst 4269 4202 4236 4313 4315
subst 4235 4237 4231 4268 4316
subst 4234 4203 4231 4317 4315
+ 4228 137
+ 4319 4229
+ 4238 745
+ 4321 4239
= 4322 1
+ 4321 1
= 4324 4258
* 17 3486
+ 4326 5
+ 4327 1
+ 4326 8
= 4328 4329
all 4330
spec 23 4228 1155
spec 4331 137 4332
spec 4325 4229 4333
subst 4323 4244 4231 4256 4334
+ 4319 4215
+ 4321 3491
= 4337 4324
refl 4336
law 4339
subst 4338 4215 4229 4283 4340
= 4226 4287
= 3235 1
+ 137 4228
spec 4251 4228 4252
= 3235 4249
refl 3178
law 4347
subst 4346 3177 4228 4289 4348
subst 4343 4344 4319 4345 4349
refl 4225
law 4351
subst 4342 3178 4319 4350 4352
subst 4227 4336 4320 4341 4353
subst 4227 4320 4231 4335 4354
subst 4227 4231 4203 4318 4355
= 4223 4287
refl 4221
law 4358
subst 4357 3824 3178 1155 4359
subst 4224 4225 4203 4356 4360
* 5 2853
+ 4229 745
+ 4362 4363
= 1 4223
+ 4362 745
+ 4366 4229
* 17 3174
+ 4368 990
+ 4369 4239
= 4370 1
+ 745 4229
+ 4362 4372
+ 990 4239
+ 4368 4374
+ 4368 1
= 4375 4376
+ 1 990
= 4261 4378
spec 15 745 1155
spec 4379 4229 4380
refl 4373
law 4382
subst 4377 4372 4363 4381 4383
+ 4369 1
+ 4368 4261
= 4385 4386
* 122 3486
+ 4388 5
+ 4389 1
+ 4388 8
= 4390 4391
all 4392
spec 23 4362 1155
spec 4393 745 4394
spec 4387 4229 4395
subst 4371 4373 4364 4384 4396
+ 4366 4215
+ 4369 3491
= 4399 4385
refl 4398
law 4401
subst 4400 4215 4229 4283 4402
= 4222 1
+ 745 4362
spec 4379 4362 4380
= 4222 4261
spec 4281 5 4282
refl 3824
law 4409
subst 4407 3175 4362 4408 4410
subst 4404 4405 4366 4406 4411
subst 4357 3824 4366 4412 4359
subst 4224 4398 4367 4403 4413
subst 4224 4367 4364 4397 4414
subst 4365 4221 4364 4415 4359
+ 4363 4362
+ 4239 990
+ 4418 4368
= 4419 1
+ 4229 4366
+ 4239 4376
+ 4239 1
+ 4368 4423
= 4422 4424
* 137 3486
+ 4426 8
+ 4426 1
+ 5 4428
= 4427 4429
all 4430
spec 34 4229 1155
spec 4431 4362 4432
spec 4425 745 4433
+ 4229 4405
+ 990 4368
+ 4239 4436
= 4437 4423
refl 4435
law 4439
subst 4438 4405 4366 4406 4440
+ 4418 1
+ 4239 4261
= 4442 4443
+ 4426 5
+ 4445 1
= 4446 4427
all 4447
spec 23 4229 1155
spec 4448 745 4449
spec 4444 4362 4450
subst 4420 4435 4421 4441 4451
subst 4420 4421 4364 4434 4452
+ 4363 3175
+ 4418 4212
= 4455 4442
refl 4454
law 4457
subst 4456 3175 4362 4408 4458
+ 1 4212
= 4219 4460
= 4218 1
= 4218 4261
refl 4216
law 4464
subst 4463 4215 4229 4283 4465
subst 4462 4372 4363 4381 4466
refl 4217
law 4468
subst 4461 4216 4363 4467 4469
subst 4220 4454 4417 4459 4470
subst 4220 4417 4364 4453 4471
subst 4220 4364 4221 4416 4472
subst 4220 4221 4203 4361 4473
= 4213 4460
refl 4209
law 4476
subst 4475 4208 4216 1155 4477
subst 4214 4217 4203 4474 4478
* 122 2853
+ 4480 990
+ 4362 4481
= 1 4213
+ 4481 4362
* 137 3174
+ 4485 2853
+ 4486 4368
= 4487 1
+ 4362 990
+ 4480 4489
+ 4485 4376
+ 4485 1
+ 4368 4492
= 4491 4493
* 745 3486
+ 4495 8
+ 4495 1
+ 5 4497
= 4496 4498
all 4499
spec 34 4480 1155
spec 4500 4362 4501
spec 4494 990 4502
+ 990 4362
+ 4480 4504
+ 2853 4368
+ 4485 4506
= 4507 4492
+ 2853 1
+ 1 2853
= 4509 4510
spec 15 990 1155
spec 4511 4362 4512
refl 4505
law 4514
subst 4508 4504 4489 4513 4515
+ 4486 1
+ 4485 4509
= 4517 4518
+ 4495 5
+ 4520 1
= 4521 4496
all 4522
spec 23 4480 1155
spec 4523 990 4524
spec 4519 4362 4525
subst 4488 4505 4490 4516 4526
subst 4488 4490 4482 4503 4527
+ 4481 3175
+ 4486 4212
= 4530 4517
refl 4529
law 4532
subst 4531 3175 4362 4408 4533
= 4211 1
+ 990 4480
spec 4511 4480 4512
= 4211 4509
spec 4281 122 4282
refl 4208
law 4540
subst 4538 4207 4480 4539 4541
subst 4535 4536 4481 4537 4542
subst 4475 4208 4481 4543 4477
subst 4214 4529 4484 4534 4544
subst 4214 4484 4482 4528 4545
subst 4483 4209 4482 4546 4477
+ 4362 4480
+ 990 4548
+ 4368 4485
+ 2853 4550
= 4551 1
+ 4362 4536
+ 2853 4485
+ 4368 4554
= 4555 4376
refl 4553
law 4557
subst 4556 4536 4481 4537 4558
+ 2853 4376
+ 4368 4509
= 4560 4561
+ 3174 8
+ 3174 1
+ 5 4564
= 4563 4565
all 4566
spec 34 990 1155
spec 4567 4362 4568
spec 4562 4480 4569
subst 4552 4553 4482 4559 4570
= 4194 4509
= 4193 1
* 2853 885
* 3174 823
= 4575 1
+ 3175 4207
+ 4212 4210
= 4578 1
+ 4362 4207
+ 4368 4210
= 4581 4376
refl 4580
law 4583
subst 4582 4207 4480 4539 4584
+ 1 4210
= 4578 4586
refl 4577
law 4588
subst 4587 3175 4362 4408 4589
subst 4579 4580 4548 4585 4590
* 3174 25
+ 4212 3236
= 4592 4593
spec 4300 5 4301
spec 4594 122 4595
subst 4576 4577 4548 4591 4596
= 4193 3236
+ 1 137
= 138 4599
spec 15 122 1155
spec 4600 5 4601
refl 4200
law 4603
subst 4598 145 885 4602 4604
subst 4573 4574 4548 4597 4605
refl 4201
law 4607
subst 4572 4200 4548 4606 4608
subst 4206 4549 4482 4571 4609
subst 4206 4482 4209 4547 4610
subst 4206 4209 4203 4479 4611
mp 4204 4205 4612
intro 4613
mp 4198 4199 4614
intro 4615
mp 4192 1155 4616
intro 4617
gen 4618
mp 4172 1155 4619
intro 4620
dne 4621
mp 4183 1155 4622
intro 4623
gen 4624
mp 4175 1155 4625
intro 4626
dne 4627
mp 4053 1155 4628
intro 4629
gen 4630
mp 840 1155 4631
intro 4632
dne 4633
mp 4046 1155 4634
intro 4635
gen 4636
mp 843 1155 4637
intro 4638
dne 4639
intro 4640
intro 4641
gen 4642
gen 4643
gen 4644
gen 4645
mp 926 4169 4646
intro 4647
= 8 122
imp 4649 89
all 4650
imp 4651 89
imp 4652 786
imp 131 4653
spec 224 5 1155
spec 4654 1 4655
+ 5 137
= 460 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 131
imp 920 4662
+ 5 745
= 179 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 118
imp 2805 4669
all 4670
spec 893 17 1155
spec 4671 5 4672
spec 4663 1 4673
mp 731 4674 1155
= 123 885
imp 4676 89
all 4677
imp 4678 89
= 138 5
imp 4680 89
all 4681
imp 4682 89
imp 4683 2365
imp 3063 4684
= 415 17
imp 4686 89
all 4687
imp 4688 89
imp 118 2888
imp 4689 4690
all 4691
spec 135 6 1155
spec 4692 17 4693
spec 4685 42 4694
mp 898 4695 1155
spec 4677 1 1155
mp 2227 4697 4309
intro 4698
mp 4679 4696 4699
mp 889 4675 4700
mp 118 4656 4701
= 7 826
imp 4703 89
all 4704
imp 4705 89
= 179 4657
imp 4707 89
all 4708
imp 4709 89
imp 4710 118
imp 913 4711
spec 4671 1 4672
spec 4712 5 4713
+ 137 827
= 2953 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 920 4722
= 3856 2789
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 2805 4730
all 4731
spec 743 17 1155
spec 4732 5 4733
spec 4723 1 4734
mp 731 4735 1155
mp 740 4714 4736
= 123 826
imp 4738 89
all 4739
imp 4740 89
imp 4683 196
imp 2754 4742
+ 5 17
imp 118 2365
imp 2750 4745
all 4746
spec 135 203 1155
spec 4747 17 4748
spec 4743 4744 4749
mp 557 4750 1155
= 18 4744
spec 4739 5 1155
spec 4307 5 4308
mp 4752 4753 4754
intro 4755
mp 4741 4751 4756
mp 4706 4737 4757
mp 214 4702 4758
intro 4759
intro 4760
intro 4761
gen 4762
gen 4763
gen 4764
mp 904 4648 4765
intro 4766
= 179 17
imp 4768 89
all 4769
imp 4770 89
spec 191 5 1155
+ 885 1
= 4773 17
imp 4774 89
all 4775
imp 4776 89
= 460 823
imp 4778 89
all 4779
imp 4780 89
+ 823 1
= 4782 5
imp 4783 89
all 4784
imp 4785 89
imp 4786 2365
imp 4781 4787
spec 4692 42 4693
spec 4788 5 4789
mp 889 4790 1155
imp 196 4786
imp 913 4792
+ 17 745
+ 4794 1
= 4795 5
imp 4796 89
all 4797
imp 4798 89
imp 196 4799
imp 2805 4800
all 4801
spec 883 17 1155
spec 4802 1 4803
spec 4793 5 4804
mp 740 4805 4736
imp 131 89
imp 4807 557
spec 339 5 1155
spec 4808 1 4809
mp 210 4810 1155
mp 297 4806 4811
mp 4777 4791 4812
mp 4771 4772 4813
intro 4814
dne 4815
intro 4816
intro 4817
gen 4818
gen 4819
gen 4820
mp 894 4767 4821
intro 4822
= 25 178
imp 4824 89
all 4825
imp 4826 89
= 123 374
imp 4828 89
all 4829
imp 4830 89
imp 2365 131
imp 4831 4832
= 138 17
imp 4834 89
all 4835
imp 4836 89
imp 118 4683
imp 4837 4838
all 4839
spec 135 5 1155
spec 4840 6 4841
spec 4833 1 4842
spec 112 5 1155
mp 4827 4843 4844
mp 196 4845 1155
+ 122 137
+ 4847 1
= 4848 17
imp 4849 89
all 4850
imp 4851 89
= 169 17
imp 4853 89
all 4854
imp 4855 89
= 4848 145
imp 4857 89
all 4858
imp 4859 89
+ 137 745
+ 4861 1
= 4862 143
imp 4863 89
all 4864
imp 4865 89
= 144 5
imp 4867 89
all 4868
imp 4869 89
= 4862 5
imp 4871 89
all 4872
imp 4873 89
imp 4870 4874
imp 4866 4875
+ 745 990
+ 4877 1
= 4878 17
imp 4879 89
all 4880
imp 4881 89
= 4878 5
imp 4883 89
all 4884
imp 4885 89
imp 118 4886
imp 4882 4887
all 4888
spec 135 826 1155
spec 4889 25 4890
spec 4876 5 4891
= 123 122
imp 4893 89
all 4894
imp 4895 89
= 138 137
imp 4897 89
all 4898
imp 4899 89
= 4249 5
imp 4901 89
all 4902
imp 4903 89
+ 137 5
= 4862 4905
imp 4906 89
all 4907
imp 4908 89
imp 4904 4909
imp 4900 4910
= 4249 745
imp 4912 89
all 4913
imp 4914 89
+ 745 17
+ 4916 1
+ 745 5
= 4917 4918
imp 4919 89
all 4920
imp 4921 89
imp 118 4922
imp 4915 4923
all 4924
= 4261 122
imp 4926 89
all 4927
imp 4928 89
+ 990 17
+ 4930 1
= 4931 145
imp 4932 89
all 4933
imp 4934 89
imp 118 4935
imp 4929 4936
all 4937
all 4938
spec 154 17 1155
spec 4939 17 4940
spec 4925 122 4941
spec 4911 1 4942
spec 102 17 1155
mp 4896 4943 4944
= 827 5
imp 4946 89
all 4947
imp 4948 89
imp 202 4904
imp 4949 4950
spec 292 122 1155
spec 4951 1 4952
+ 143 827
= 836 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 3275
imp 3275 4961
imp 4963 89
imp 4962 4964
+ 4916 993
= 992 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 4949
imp 4949 4973
imp 4975 89
imp 4974 4976
imp 4977 89
+ 858 3177
= 3864 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
= 993 5
imp 4987 89
all 4988
imp 4989 89
imp 4986 4990
imp 4990 4986
imp 4992 89
imp 4991 4993
imp 4994 89
all 4995
spec 873 122 1155
spec 4996 17 4997
spec 4978 1 4998
mp 4962 1155 1155
intro 5000
intro 5001
mp 4965 4999 5002
intro 5003
dne 5004
= 1 145
refl 25
law 5007
subst 5006 25 5 1155 5008
subst 3711 5 25 5009 1155
mp 4961 5005 5010
mp 3275 4953 5011
mp 202 5012 1155
mp 4683 4945 5013
mp 4860 4892 5014
= 145 1
imp 5016 4870
spec 120 25 1155
spec 5017 5 5018
mp 115 5019 1155
mp 4856 5015 5020
intro 5021
= 122 1
imp 5023 89
imp 2888 5024
spec 199 17 1155
spec 5025 5 5026
mp 2750 5027 1155
= 4099 1
= 4099 123
subst 241 1 0 1155 1193
refl 2235
law 5032
subst 5030 0 1 5031 5033
subst 5029 25 5 1155 5034
= 1 4099
subst 5036 2235 17 4090 5033
subst 5023 2235 5 5035 5037
mp 37 5028 5038
intro 5039
mp 202 5022 5040
mp 4852 1155 5041
intro 5042
gen 5043
mp 117 4846 5044
intro 5045
dne 5046
intro 5047
intro 5048
gen 5049
gen 5050
gen 5051
mp 884 4823 5052
intro 5053
imp 3282 3275
spec 719 17 1155
spec 5055 1 5056
+ 858 721
+ 4099 723
= 5058 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
+ 826 824
+ 2235 827
= 5067 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
= 905 3077
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5075 5082
+ 823 991
+ 826 993
= 5084 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 2796
all 5093
+ 823 3175
+ 826 3177
= 5095 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
= 3673 3872
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5103 5110
all 5111
all 5112
spec 848 17 1155
spec 5113 1 5114
spec 5094 0 5115
spec 5083 5 5116
+ 137 122
+ 5118 824
= 5119 906
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
= 1 2235
refl 2233
law 5128
subst 5127 2233 5 2239 5129
refl 8
law 5131
spec 4723 8 4734
mp 866 5133 1155
subst 4722 8 8 5132 5134
subst 5126 5 2233 5130 5135
mp 5066 5117 5136
mp 2941 5057 5137
intro 5138
mp 867 1155 5139
= 5058 733
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
+ 5118 827
= 2953 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5126 5155
spec 4732 8 4733
spec 5156 5 5157
+ 137 0
+ 5159 827
= 2953 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5082 5075
imp 2796 5092
all 5169
imp 5110 5103
all 5171
all 5172
spec 853 17 1155
spec 5173 1 5174
spec 5170 0 5175
spec 5168 5 5176
spec 3283 1 3284
mp 318 5178 1155
mp 2941 5177 5179
subst 5167 8 8 5132 5180
subst 5126 2233 5 2239 5181
mp 5147 5158 5182
intro 5183
mp 868 5140 5184
intro 5185
gen 5186
gen 5187
gen 5188
mp 874 5054 5189
intro 5190
= 722 2934
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
* 122 0
+ 17 5199
= 5200 710
imp 5201 89
all 5202
imp 5203 89
spec 5196 0 1155
= 4150 2639
spec 5202 1 1155
= 5200 1
= 158 1
+ 0 158
= 1 5210
= 5210 1
+ 0 1406
spec 3 1406 1155
= 5210 2
* 1 122
= 310 5216
spec 66 17 1155
spec 5217 1 5218
refl 2639
law 5220
subst 5215 70 1406 5219 5221
subst 5212 5213 1406 5214 5222
subst 5211 2639 1406 5223 5221
subst 5209 1406 2639 5224 5219
= 1 158
refl 70
law 5227
subst 5226 70 5 1155 5228
subst 786 70 2639 5225 5229
= 5200 25
mul0 17
law 5232
refl 4150
law 5234
subst 5231 3363 0 5233 5235
subst 5208 2233 5 2239 5236
subst 5208 5 2639 5230 5237
mp 5206 5207 5238
intro 5239
mp 5204 5205 5240
intro 5241
mp 5198 1155 5242
intro 5243
gen 5244
mp 270 1155 5245
intro 5246
dne 5247
intro 5248
gen 5249
gen 5250
mp 857 5191 5251
intro 5252
+ 122 745
+ 5254 991
+ 4847 993
= 5255 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
+ 137 990
+ 5264 3175
+ 4861 3177
= 5265 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
* 990 17
+ 5254 5274
= 5275 5256
imp 5276 89
all 5277
imp 5278 89
spec 5271 5 1155
spec 5277 1 1155
= 5275 1
+ 17 836
+ 745 5274
+ 122 5284
= 5285 1
+ 17 837
+ 122 2788
= 5288 1
* 1 745
+ 5290 826
+ 4847 991
= 1 5292
= 5292 1
+ 826 5290
* 5 990
+ 4847 5296
= 5297 1
+ 5290 122
+ 17 5299
+ 5296 1
+ 122 5301
+ 5296 123
= 5302 5303
+ 137 8
+ 5 138
= 5305 5306
all 5307
spec 34 17 1155
spec 5308 5290 5309
spec 5304 122 5310
+ 122 5290
+ 17 5312
+ 137 5296
+ 122 5314
= 5315 123
spec 4600 5290 4601
refl 5313
law 5318
subst 5316 5312 5299 5317 5319
+ 122 138
= 4848 5321
+ 4905 1
= 5323 5305
all 5324
spec 23 17 1155
spec 5325 122 5326
spec 5322 5290 5327
subst 5298 5313 5300 5320 5328
subst 5298 5300 5291 5311 5329
= 5292 4848
* 1 990
= 993 5332
spec 66 745 1155
spec 5333 1 5334
refl 828
law 5336
subst 5331 827 5290 5335 5337
subst 5294 5295 5291 5330 5338
subst 5293 828 5291 5339 5337
= 5288 123
= 2788 1
= 2788 138
refl 837
law 5344
subst 5343 827 5290 5335 5345
subst 5342 5312 5299 5317 5346
refl 5287
law 5348
subst 5341 837 5299 5347 5349
subst 5289 5300 5291 5311 5350
subst 5289 5291 828 5340 5351
= 5285 123
refl 5283
law 5354
subst 5353 836 837 1155 5355
subst 5286 5287 828 5352 5356
* 5 745
+ 5358 823
= 1 5285
+ 5358 137
+ 17 5361
* 17 990
+ 5363 1
+ 122 5364
+ 5363 123
= 5365 5366
spec 5308 5358 5309
spec 5367 137 5368
= 5284 1
+ 137 5358
spec 4251 5358 4252
= 5284 4249
spec 5333 5 5334
refl 836
law 5375
subst 5373 824 5358 5374 5376
subst 5370 5371 5361 5372 5377
subst 5353 836 5361 5378 5355
subst 5286 5362 5359 5369 5379
subst 5360 5283 5359 5380 5355
+ 823 5358
+ 5254 5363
= 5383 1
+ 17 5371
+ 745 5363
+ 122 5386
= 5387 123
refl 5385
law 5389
subst 5388 5371 5361 5372 5390
+ 5254 1
+ 122 4249
= 5392 5393
spec 5325 137 5326
spec 5394 5358 5395
subst 5384 5385 5362 5391 5396
subst 5384 5362 5359 5369 5397
= 5275 5392
refl 825
law 5400
subst 5399 824 5358 5374 5401
subst 5282 5382 5359 5398 5402
subst 5282 5359 5283 5381 5403
subst 5282 5283 828 5357 5404
mp 829 5281 5405
intro 5406
mp 5279 5280 5407
intro 5408
mp 5273 1155 5409
intro 5410
gen 5411
mp 840 1155 5412
intro 5413
dne 5414
mp 5263 1155 5415
intro 5416
gen 5417
mp 843 1155 5418
intro 5419
dne 5420
intro 5421
gen 5422
gen 5423
gen 5424
gen 5425
mp 854 5253 5426
intro 5427
= 5284 994
imp 5429 89
all 5430
imp 5431 89
spec 3821 5 1155
spec 5430 1 1155
= 5283 5287
+ 1 5284
+ 1 2788
= 5436 5437
= 5284 2788
imp 5438 5439
+ 1 4208
= 5441 13
= 4208 5
imp 5442 5443
all 5444
spec 46 836 1155
spec 5445 837 5446
spec 5440 17 5447
= 1 5288
subst 5449 5287 5291 5351 5349
subst 5294 5291 5287 5450 5339
subst 5282 828 5287 5451 1155
= 1 5275
subst 5453 825 5359 5403 5401
subst 5286 5359 825 5454 5380
subst 5286 825 5287 5452 5455
mp 5435 5448 5456
mp 838 5434 5457
intro 5458
mp 5432 5433 5459
intro 5460
mp 3823 1155 5461
intro 5462
gen 5463
mp 831 1155 5464
intro 5465
dne 5466
mp 1001 1155 5467
intro 5468
gen 5469
mp 834 1155 5470
intro 5471
dne 5472
intro 5473
gen 5474
gen 5475
gen 5476
gen 5477
mp 849 5428 5478
intro 5479
+ 158 1
= 5481 137
imp 5482 89
imp 581 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 577 5488
imp 5489 89
imp 3006 5490
imp 5491 89
imp 5492 89
all 5493
imp 1964 89
imp 557 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 423 5500
imp 5501 89
imp 600 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
spec 608 17 1155
spec 5507 5 5508
= 722 2966
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
spec 5514 1 1155
+ 122 3363
= 4151 5518
spec 813 0 1155
= 709 1
+ 158 17
= 5522 1
+ 137 5199
= 1 5524
= 5524 1
= 5524 138
refl 5518
law 5528
subst 5527 3363 0 5233 5529
subst 5526 4099 122 4101 5530
subst 5525 5518 122 5531 5529
= 157 745
imp 5533 89
imp 779 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 3030 5539
imp 5540 89
imp 3331 5541
imp 5542 89
imp 3025 1923
= 3031 745
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 581 5549
imp 5550 89
imp 3030 5551
imp 5552 89
imp 5544 5553
imp 5554 89
imp 5555 5482
imp 5543 5556
imp 954 272
+ 3419 1
= 5559 990
imp 5560 89
imp 3161 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 960 5566
imp 5567 89
imp 5558 5568
imp 5569 89
imp 954 1951
= 978 990
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 779 5576
imp 5577 89
imp 960 5578
imp 5579 89
imp 5571 5580
imp 5581 89
imp 5582 781
imp 5570 5583
all 5584
= 583 2853
imp 5586 89
imp 581 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 577 5592
imp 5593 89
imp 573 5594
imp 5595 89
= 1 990
imp 572 5597
= 612 2853
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 557 5603
imp 5604 89
imp 577 5605
imp 5606 89
imp 5598 5607
imp 5608 89
= 558 990
imp 5609 5610
imp 5596 5611
all 5612
all 5613
spec 809 122 1155
spec 5614 17 5615
spec 5585 1 5616
spec 5557 5 5617
mp 5492 5618 1155
mp 1026 5619 1155
subst 5523 122 5518 5532 5620
+ 1406 5
= 1 5522
= 5522 42
refl 630
law 5625
subst 5624 70 1406 5219 5626
subst 5623 630 5622 5627 5626
+ 5 1406
spec 2227 1406 2228
= 709 25
refl 4151
law 5632
subst 5631 70 1406 5219 5633
subst 5521 5629 5622 5630 5634
subst 5521 5622 630 5628 5635
subst 5521 630 5518 5621 5636
mp 5519 5520 5637
intro 5638
mp 815 5517 5639
intro 5640
mp 5516 1155 5641
intro 5642
gen 5643
mp 5494 5509 5644
intro 5645
dne 5646
intro 5647
gen 5648
gen 5649
gen 5650
mp 822 5480 5651
intro 5652
imp 3025 572
+ 770 1
= 5655 745
imp 5656 89
imp 779 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 3030 5662
imp 5663 89
imp 5654 5664
imp 5665 89
imp 5555 587
imp 5666 5667
imp 3030 5668
imp 5582 784
imp 5570 5670
imp 960 5671
all 5672
imp 5610 89
imp 557 5674
imp 5675 89
imp 5609 5676
imp 5596 5677
imp 577 5678
all 5679
all 5680
spec 803 122 1155
spec 5681 17 5682
spec 5673 5 5683
spec 5669 1 5684
mp 577 5685 3638
mp 594 5686 1155
mp 623 5687 1155
mp 559 1155 1155
intro 5689
intro 5690
mp 561 5688 5691
intro 5692
dne 5693
mp 559 1155 5694
intro 5695
+ 582 5
= 5697 1
spec 3 1 1155
= 5697 13
= 582 1
= 582 1406
refl 69
law 5703
subst 5702 17 0 1155 5704
subst 5701 937 0 4103 5705
refl 558
law 5707
subst 5700 69 0 5706 5708
subst 5698 2 1 5699 5709
subst 5698 1 122 3649 5710
mp 559 1155 5711
intro 5712
mp 3390 5696 5713
intro 5714
dne 5715
intro 5716
intro 5717
gen 5718
gen 5719
gen 5720
gen 5721
mp 810 5653 5722
intro 5723
mp 591 1155 1155
intro 5725
intro 5726
mp 593 1155 5727
intro 5728
dne 5729
mp 577 5730 1155
= 5697 137
imp 5732 89
imp 2754 5733
imp 5734 89
* 745 137
+ 5736 1
= 5737 990
imp 5738 89
imp 3161 5739
imp 5740 89
= 5 17
imp 5742 89
imp 5023 5743
+ 770 5
= 5745 745
imp 5746 89
imp 964 5747
imp 5748 89
+ 5736 17
= 5750 990
imp 5751 89
imp 3685 5752
imp 5753 89
imp 3429 3481
imp 5754 5755
= 415 2853
imp 5757 89
all 5758
imp 5759 89
* 990 745
+ 5761 122
= 5762 2853
imp 5763 89
imp 5760 5764
imp 5765 89
= 745 5
imp 5767 5024
imp 5768 89
imp 3452 5769
imp 5766 5770
all 5771
* 2853 990
+ 5773 17
= 5774 3174
imp 5775 89
imp 3463 5776
imp 5777 89
= 990 5
imp 5779 787
imp 5780 89
imp 3478 5781
imp 5778 5782
all 5783
all 5784
spec 3510 122 3527
spec 5785 5 5786
spec 5772 1 5787
spec 5756 17 5788
mp 5749 5789 1155
mp 3402 5790 1155
mp 5742 1155 1155
intro 5792
intro 5793
mp 5744 5791 5794
intro 5795
dne 5796
subst 5741 5 17 5797 1155
intro 5798
mp 3402 5799 3543
mp 775 1155 5800
intro 5801
gen 5802
mp 3395 1155 5803
intro 5804
dne 5805
intro 5806
mp 3396 5807 3557
intro 5808
mp 2754 5809 3565
intro 5810
mp 3030 3578 1155
mp 3399 5811 5812
intro 5813
mp 584 1155 1155
intro 5815
intro 5816
mp 586 1155 5817
intro 5818
dne 5819
mp 584 5814 5820
intro 5821
mp 581 1155 1155
intro 5823
intro 5824
mp 586 1155 5825
intro 5826
dne 5827
mp 581 5822 5828
intro 5829
mp 587 5830 1155
mp 5735 1155 5831
intro 5832
gen 5833
mp 589 5731 5834
intro 5835
dne 5836
intro 5837
intro 5838
intro 5839
gen 5840
gen 5841
gen 5842
gen 5843
mp 804 5724 5844
intro 5845
= 745 203
imp 5847 89
all 5848
spec 529 137 1155
spec 2890 137 2895
mp 2880 5851 2905
intro 3541
intro 5853
mp 774 1155 5854
intro 5855
dne 5856
mp 769 5852 5857
mp 960 5850 5858
= 137 17
imp 785 89
imp 5860 5861
imp 5862 89
= 415 6
imp 5864 89
all 5865
imp 5866 89
* 203 137
+ 5868 122
= 5869 990
imp 5870 89
imp 5867 5871
imp 5872 89
* 203 17
+ 5874 5
= 5875 990
imp 5876 89
imp 183 5877
imp 5878 89
= 123 745
imp 5880 89
all 5881
imp 5882 89
= 4249 122
imp 5884 89
all 5885
imp 5886 89
= 4261 5
imp 5888 89
all 5889
imp 5890 89
= 8 990
imp 5892 89
all 5893
imp 5894 89
imp 5895 3453
imp 5891 5896
spec 224 137 1155
spec 5897 17 5898
= 460 178
imp 5900 89
all 5901
imp 5902 89
* 6 122
+ 5904 17
= 5905 2853
+ 58 137
= 5907 2853
= 8 137
imp 5909 89
all 5910
imp 5911 89
imp 5908 5912
imp 5906 5913
imp 5903 5914
= 415 374
imp 5916 89
all 5917
imp 5918 89
* 178 5
+ 5920 122
= 5921 3174
* 178 1
+ 5923 745
= 5924 3174
imp 5925 214
imp 5922 5926
imp 5919 5927
all 5928
= 3414 414
imp 5930 89
all 5931
imp 5932 89
* 374 5
+ 5934 137
= 5935 3486
+ 540 17
= 5937 3486
imp 5938 214
imp 5936 5939
imp 5933 5940
all 5941
all 5942
= 752 3511
= 755 3511
imp 5945 214
imp 5944 5946
imp 750 5947
all 5948
all 5949
all 5950
v n11
= 752 5952
= 755 5952
imp 5954 214
imp 5953 5955
imp 750 5956
all 5957
all 5958
all 5959
all 5960
spec 764 990 1155
spec 5961 1 5962
spec 5951 5 5963
spec 5943 122 5964
spec 5929 17 5965
spec 5915 137 5966
mp 183 5967 1155
mp 5876 5968 1155
mp 5870 5969 1155
mp 5887 5899 5970
= 3414 178
imp 5972 89
all 5973
imp 5974 89
* 6 745
+ 5976 137
= 5977 2853
+ 58 17
= 5979 2853
imp 5980 5895
imp 5978 5981
imp 5975 5982
= 3437 374
imp 5984 89
all 5985
imp 5986 89
+ 5920 745
= 5988 3174
+ 5923 122
= 5990 3174
imp 5991 214
imp 5989 5992
imp 5987 5993
all 5994
s 2853
+ 5996 1
= 5997 414
imp 5998 89
all 5999
imp 6000 89
+ 5934 990
= 6002 3486
imp 6003 5939
imp 6001 6004
all 6005
all 6006
spec 5951 122 5963
spec 6007 5 6008
spec 5995 137 6009
spec 5983 17 6010
mp 5867 6011 1155
mp 5870 6012 1155
mp 5876 6013 1155
mp 5883 5971 6014
mp 5860 1155 6015
+ 5868 5
= 5869 6017
= 4599 42
imp 6019 5860
= 4250 13
imp 6021 5767
all 6022
spec 46 122 1155
spec 6023 5 6024
spec 6020 5868 6025
= 5977 1
= 2853 1
= 5905 5979
refl 137
law 6030
subst 1951 137 17 6015 6031
refl 5875
law 6033
subst 6029 17 137 6032 6034
= 1 5905
subst 6036 5875 990 1155 6034
subst 6028 5875 6017 6035 6037
subst 6027 990 6017 6038 1155
mp 6018 6026 6039
mp 785 6016 6040
intro 6041
intro 6042
mp 5876 1155 1155
intro 6044
intro 6045
mp 5878 1155 6046
intro 6047
dne 6048
mp 5876 6043 6049
intro 6050
mp 183 1155 1155
intro 6052
intro 6053
mp 5878 1155 6054
intro 6055
dne 6056
mp 183 6051 6057
intro 6058
+ 5216 17
= 6060 2853
imp 6061 89
imp 2365 6062
imp 6063 89
subst 6064 745 203 1155 1155
mp 5879 6059 6065
intro 6066
mp 5870 1155 1155
intro 6068
intro 6069
mp 5872 1155 6070
intro 6071
dne 6072
mp 5870 6067 6073
intro 6074
mp 5867 1155 1155
intro 6076
intro 6077
mp 5872 1155 6078
intro 6079
dne 6080
mp 5867 6075 6081
intro 6082
= 3414 5
imp 6084 89
all 6085
imp 6086 89
+ 5290 137
= 6088 2853
imp 6089 89
imp 6087 6090
imp 6091 89
subst 6092 745 203 1155 1155
mp 5873 6083 6093
mp 5863 1155 6094
intro 6095
gen 6096
mp 5849 5859 6097
intro 6098
dne 6099
intro 6100
intro 6101
gen 6102
gen 6103
gen 6104
gen 6105
gen 6106
gen 6107
mp 797 5846 6108
intro 6109
* 746 17
+ 6111 137
s 6112
+ 6113 1
= 6114 6112
imp 6115 89
all 6116
imp 6117 89
spec 191 752 1155
* 746 5
+ 6120 122
+ 6121 1
= 6122 6112
imp 6123 89
all 6124
imp 6125 89
= 6114 6121
imp 6127 89
all 6128
imp 6129 89
* 3436 122
+ 6131 745
s 6132
+ 6133 1
* 3436 17
+ 6135 137
= 6134 6136
imp 6137 89
all 6138
imp 6139 89
+ 6136 1
= 6141 5
imp 6142 89
all 6143
imp 6144 89
= 6134 5
imp 6146 89
all 6147
imp 6148 89
imp 6145 6149
imp 6140 6150
* 5996 137
+ 6152 990
s 6153
+ 6154 1
= 6155 17
imp 6156 89
all 6157
imp 6158 89
= 6155 5
imp 6160 89
all 6161
imp 6162 89
imp 118 6163
imp 6159 6164
all 6165
s 752
spec 135 6167 1155
spec 6166 755 6168
spec 6151 752 6169
+ 6111 746
+ 6171 1
= 6172 6121
imp 6173 89
all 6174
imp 6175 89
= 6114 6171
imp 6177 89
all 6178
imp 6179 89
+ 6131 3436
= 6134 6181
imp 6182 89
all 6183
imp 6184 89
+ 6181 1
= 6186 5
imp 6187 89
all 6188
imp 6189 89
imp 6190 6149
imp 6185 6191
+ 751 414
spec 6166 6193 6168
spec 6192 755 6194
+ 6111 414
+ 6196 1
= 6197 6171
imp 6198 89
all 6199
imp 6200 89
= 6114 6196
imp 6202 89
all 6203
imp 6204 89
+ 6131 746
= 6134 6206
imp 6207 89
all 6208
imp 6209 89
+ 6206 1
= 6211 5
imp 6212 89
all 6213
imp 6214 89
imp 6215 6149
imp 6210 6216
+ 751 374
spec 6166 6218 6168
spec 6217 6193 6219
= 6167 6218
= 6113 1
imp 6222 6149
spec 120 6167 1155
spec 6223 6218 6224
= 1 6196
addS 751 122
law 6227
refl 6218
law 6229
subst 6226 6218 6167 6228 6230
mp 6221 6225 6231
mp 6205 6220 6232
+ 6111 1
= 6234 6111
imp 6235 89
all 6236
imp 6237 89
+ 6131 1
= 6239 6131
imp 6240 89
all 6241
imp 6242 89
+ 6131 5
= 6211 6244
imp 6245 89
all 6246
imp 6247 89
imp 6087 6248
imp 6243 6249
+ 6152 1
= 6251 6152
imp 6252 89
all 6253
imp 6254 89
+ 6152 17
+ 6256 1
+ 6152 5
= 6257 6258
imp 6259 89
all 6260
imp 6261 89
imp 118 6262
imp 6255 6263
all 6264
s 3174
* 6266 745
+ 6267 1
= 6268 122
imp 6269 89
all 6270
imp 6271 89
+ 6267 17
+ 6273 1
= 6274 145
imp 6275 89
all 6276
imp 6277 89
imp 118 6278
imp 6272 6279
all 6280
all 6281
spec 154 751 1155
spec 6282 751 6283
spec 6265 374 6284
spec 6250 414 6285
spec 102 751 1155
mp 6238 6286 6287
mp 750 6288 1155
mp 6201 6233 6289
mp 6180 6195 6290
+ 6120 1
= 6292 6121
imp 6293 89
all 6294
imp 6295 89
= 6172 6120
imp 6297 89
all 6298
imp 6299 89
= 6186 6135
imp 6301 89
all 6302
imp 6303 89
+ 6135 1
= 6305 5
imp 6306 89
all 6307
imp 6308 89
imp 6309 6190
imp 6304 6310
+ 6152 5996
+ 6312 1
= 6313 17
imp 6314 89
all 6315
imp 6316 89
= 6313 5
imp 6318 89
all 6319
imp 6320 89
imp 118 6321
imp 6317 6322
all 6323
spec 135 6193 1155
spec 6324 754 6325
spec 6311 755 6326
* 746 178
+ 6328 1
= 6329 6120
imp 6330 89
all 6331
imp 6332 89
= 6172 6328
imp 6334 89
all 6335
imp 6336 89
* 3436 374
= 6186 6338
imp 6339 89
all 6340
imp 6341 89
+ 6338 1
= 6343 5
imp 6344 89
all 6345
imp 6346 89
imp 6347 6190
imp 6342 6348
* 414 6
spec 6324 6350 6325
spec 6349 754 6351
= 6193 6350
= 6171 1
imp 6354 6190
spec 120 6193 1155
spec 6355 6350 6356
= 1 6328
mulS 414 5
law 6359
refl 6350
law 6361
subst 6358 6350 6193 6360 6362
mp 6353 6357 6363
mp 6337 6352 6364
= 3414 746
imp 6366 89
all 6367
imp 6368 89
= 3437 3436
imp 6370 89
all 6371
imp 6372 89
* 3436 5
= 6343 6374
imp 6375 89
all 6376
imp 6377 89
imp 2365 6378
imp 6373 6379
= 5997 5996
imp 6381 89
all 6382
imp 6383 89
* 5996 17
+ 6385 1
* 5996 5
= 6386 6387
imp 6388 89
all 6389
imp 6390 89
imp 118 6391
imp 6384 6392
all 6393
+ 6266 1
= 6395 122
imp 6396 89
all 6397
imp 6398 89
* 6266 17
+ 6400 1
= 6401 158
imp 6402 89
all 6403
imp 6404 89
imp 118 6405
imp 6399 6406
all 6407
all 6408
spec 167 414 1155
spec 6409 414 6410
spec 6394 6 6411
spec 6380 1 6412
spec 102 414 1155
mp 6369 6413 6414
mp 196 6415 1155
mp 6333 6365 6416
mp 6300 6327 6417
= 755 755
spec 6294 17 1155
refl 755
law 6421
mp 6419 6420 6422
intro 6423
mp 6296 6418 6424
mp 6176 6291 6425
mp 6130 6170 6426
= 755 752
= 6121 1
imp 6429 6145
spec 120 755 1155
spec 6430 752 6431
= 1 6112
refl 752
law 6434
subst 6433 752 745 1155 6435
subst 6429 745 752 6436 1155
mp 6428 6432 6437
mp 6126 6427 6438
mp 6118 6119 6439
intro 6440
mp 196 6441 2399
intro 6442
dne 6443
intro 6444
intro 6445
intro 6446
gen 6447
gen 6448
gen 6449
gen 6450
gen 6451
gen 6452
mp 765 6110 6453
intro 6454
= 905 4715
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
= 2788 3712
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
spec 6467 1 1155
= 724 722
spec 6457 5 1155
+ 137 3419
= 1 6473
refl 722
law 6475
subst 6474 722 724 1155 6476
mp 6471 6472 6477
intro 6478
mp 6459 6470 6479
intro 6480
mp 6469 1155 6481
intro 6482
gen 6483
mp 727 1155 6484
intro 6485
dne 6486
mp 6462 1155 6487
intro 6488
gen 6489
mp 730 1155 6490
intro 6491
dne 6492
intro 6493
gen 6494
gen 6495
gen 6496
mp 744 6455 6497
intro 6498
= 723 122
imp 6500 89
all 6501
imp 6502 89
+ 122 156
= 723 6504
imp 6505 89
all 6506
imp 6507 89
= 723 156
imp 6509 89
all 6510
imp 6511 89
= 827 4905
imp 6513 89
all 6514
imp 6515 89
= 827 137
imp 6517 89
all 6518
imp 6519 89
imp 6516 6520
imp 4949 6521
= 993 18
imp 6523 89
all 6524
imp 6525 89
= 993 17
imp 6527 89
all 6528
imp 6529 89
imp 6526 6530
imp 4990 6531
all 6532
spec 707 122 1155
spec 6533 17 6534
spec 6522 158 6535
= 158 158
spec 6510 5 1155
refl 158
law 6539
mp 6537 6538 6540
intro 6541
mp 6512 6536 6542
= 310 709
spec 6506 1 1155
= 721 1
= 1 6504
refl 709
law 6548
subst 6547 709 710 1155 6549
+ 0 721
= 1 6551
= 6551 1
+ 0 5216
spec 3 5216 1155
= 6551 2
* 1 137
= 723 6557
spec 66 122 1155
spec 6558 1 6559
refl 710
law 6561
subst 6556 310 5216 6560 6562
subst 6553 6554 5216 6555 6563
subst 6552 710 5216 6564 6562
subst 6546 5216 710 6565 6560
subst 6546 710 709 6550 6566
mp 6544 6545 6567
intro 6568
mp 6508 6543 6569
mp 6503 1155 6570
intro 6571
gen 6572
mp 713 1155 6573
intro 6574
dne 6575
mp 314 1155 6576
intro 6577
gen 6578
mp 716 1155 6579
intro 6580
dne 6581
intro 6582
gen 6583
gen 6584
mp 720 6499 6585
intro 6586
= 310 4744
imp 6588 89
all 6589
imp 6590 89
= 723 17
imp 6592 89
all 6593
imp 6594 89
= 723 18
imp 6596 89
all 6597
imp 6598 89
imp 6599 3275
imp 6595 6600
= 827 17
imp 6602 89
all 6603
imp 6604 89
= 827 18
imp 6606 89
all 6607
imp 6608 89
imp 6609 4949
imp 6605 6610
all 6611
spec 702 17 1155
spec 6612 1 6613
spec 6601 5 6614
mp 318 6615 1155
spec 2227 1 2228
subst 3275 8 13 6617 1155
mp 6591 6616 6618
intro 6619
intro 6620
gen 6621
gen 6622
gen 6623
mp 708 6587 6624
intro 6625
= 723 858
imp 6627 89
all 6628
= 827 122
imp 6630 89
all 6631
imp 6632 89
+ 5118 1
= 6634 137
imp 6635 89
all 6636
imp 6637 89
refl 17
law 6639
subst 610 17 0 1155 6640
spec 97 137 1155
subst 4990 0 17 6641 6642
intro 6643
= 123 0
imp 6645 89
all 6646
imp 6647 89
spec 693 17 1155
+ 0 137
= 4848 6650
imp 6651 89
all 6652
imp 6653 89
+ 0 5
= 5323 6655
imp 6656 89
all 6657
imp 6658 89
= 138 0
imp 6660 89
all 6661
imp 6662 89
imp 6659 6663
+ 4918 1
= 6665 18
imp 6666 89
all 6667
imp 6668 89
= 4249 17
imp 6670 89
all 6671
imp 6672 89
imp 6669 6673
all 6674
spec 176 17 1155
spec 6675 0 6676
spec 6664 122 6677
= 6634 6650
imp 6679 89
all 6680
imp 6681 89
= 4848 5118
imp 6683 89
all 6684
imp 6685 89
+ 745 137
= 4862 6687
imp 6688 89
all 6689
imp 6690 89
+ 6687 1
= 6692 5
imp 6693 89
all 6694
imp 6695 89
imp 6696 4874
imp 6691 6697
+ 0 122
spec 4889 858 4890
spec 6698 6699 6700
= 826 858
= 4847 1
imp 6703 4874
spec 120 826 1155
spec 6704 858 6705
= 1 5118
spec 4600 17 4601
refl 858
law 6709
subst 6707 858 826 6708 6710
mp 6702 6706 6711
mp 6686 6701 6712
= 138 6650
imp 6714 89
all 6715
imp 6716 89
= 6692 745
imp 6718 89
all 6719
imp 6720 89
imp 4904 6696
imp 6721 6722
+ 990 745
+ 6724 1
= 6725 17
imp 6726 89
all 6727
imp 6728 89
= 6725 5
imp 6730 89
all 6731
imp 6732 89
imp 118 6733
imp 6729 6734
all 6735
spec 135 858 1155
spec 6736 122 6737
spec 6723 6699 6738
mp 6638 6739 1155
= 122 6699
imp 3430 4904
spec 120 122 1155
spec 6742 6699 6743
= 1 6650
spec 3 122 1155
refl 6699
law 6747
subst 6745 6699 122 6746 6748
mp 6741 6744 6749
mp 6717 6740 6750
mp 6682 6713 6751
mp 6654 6678 6752
mp 6648 6649 6753
mp 572 6644 6754
intro 6755
= 3425 137
imp 6757 89
all 6758
imp 6759 89
= 6634 824
imp 6761 89
all 6762
imp 6763 89
= 6692 5274
imp 6765 89
all 6766
imp 6767 89
+ 5274 1
= 6769 5
imp 6770 89
all 6771
imp 6772 89
imp 6773 6696
imp 6768 6774
spec 6736 723 6737
spec 6775 122 6776
= 858 723
= 5118 1
imp 6779 6696
spec 120 858 1155
spec 6780 723 6781
= 1 824
refl 723
law 6784
subst 6783 723 858 1155 6785
mp 6778 6782 6786
mp 6764 6777 6787
= 5559 137
imp 6789 89
all 6790
imp 6791 89
= 3425 3419
imp 6793 89
all 6794
imp 6795 89
= 6769 3442
imp 6797 89
all 6798
imp 6799 89
+ 3442 1
= 6801 5
imp 6802 89
all 6803
imp 6804 89
imp 6805 6773
imp 6800 6806
+ 4207 1
= 6808 17
imp 6809 89
all 6810
imp 6811 89
= 6808 5
imp 6813 89
all 6814
imp 6815 89
imp 118 6816
imp 6812 6817
all 6818
spec 135 723 1155
spec 6819 721 6820
spec 6807 122 6821
= 4261 990
imp 6823 89
all 6824
imp 6825 89
= 6769 991
imp 6827 89
all 6828
imp 6829 89
imp 118 6830
imp 6826 6831
= 4509 2853
imp 6833 89
all 6834
imp 6835 89
+ 4215 1
= 6837 3175
imp 6838 89
all 6839
imp 6840 89
imp 118 6841
imp 6836 6842
all 6843
= 4564 122
imp 6845 89
all 6846
imp 6847 89
+ 4212 1
= 6849 158
imp 6850 89
all 6851
imp 6852 89
imp 118 6853
imp 6848 6854
all 6855
all 6856
spec 167 137 1155
spec 6857 137 6858
spec 6844 1 6859
spec 6832 5 6860
spec 102 137 1155
mp 4915 6861 6862
imp 4807 4652
spec 216 5 1155
spec 6864 1 6865
mp 210 6866 1155
mp 214 6863 6867
mp 6796 6822 6868
= 721 122
= 3419 1
imp 6871 6805
spec 120 721 1155
spec 6872 122 6873
mp 6870 6874 1155
mp 6792 6869 6875
mp 6760 6788 6876
mp 6638 6756 6877
mp 6633 1155 6878
intro 6879
= 993 137
imp 6881 89
all 6882
imp 6883 89
spec 6882 1 1155
= 4715 5118
+ 1 991
= 6887 4599
= 991 137
imp 6888 6889
+ 1 4215
= 6891 13
= 4215 5
imp 6892 6893
all 6894
spec 46 827 1155
spec 6895 122 6896
spec 6890 137 6897
= 992 1
+ 3419 827
+ 3442 991
= 6901 1
* 745 25
* 990 145
= 6904 1
= 6904 993
refl 6903
law 6907
subst 6906 25 5 1155 6908
subst 6905 824 5118 1155 6909
= 1 6904
* 990 123
+ 3442 993
= 6912 6913
* 2853 8
+ 3175 3177
= 6915 6916
all 6917
spec 74 745 1155
spec 6918 17 6919
spec 6914 1 6920
subst 6911 6903 6900 6921 6908
subst 6902 6903 5118 6910 6922
= 992 6887
= 1 3442
refl 3419
law 6926
subst 6925 3419 137 1155 6927
refl 4715
law 6929
subst 6924 137 3419 6928 6930
subst 6899 6900 5118 6923 6931
mp 6886 6898 6932
mp 6630 6885 6933
intro 6934
mp 6884 1155 6935
intro 6936
gen 6937
mp 117 1155 6938
intro 6939
dne 6940
mp 6633 1155 6941
intro 6942
mp 210 6880 6943
intro 6944
dne 6945
mp 6633 1155 6946
intro 6947
gen 6948
mp 6629 1155 6949
intro 6950
dne 6951
mp 6595 1155 6952
intro 6953
gen 6954
mp 313 1155 6955
intro 6956
dne 6957
intro 6958
intro 6959
gen 6960
gen 6961
gen 6962
mp 703 6626 6963
intro 6964
spec 224 1 1155
spec 223 0 6966
mp 692 6967 1155
spec 107 1 1155
mp 107 6968 6969
intro 6970
gen 6971
mp 694 6965 6972
intro 6973
spec 1228 1 1155
subst 495 5 674 1155 1483
subst 1671 674 5 6976 1674
mp 679 6975 6977
intro 6978
mp 1230 1155 6979
intro 6980
gen 6981
mp 677 1155 6982
intro 6983
dne 6984
intro 6985
mp 683 1155 6986
spec 1212 1 1155
subst 1289 657 5 1155 1349
subst 786 657 674 1674 6989
mp 675 6988 6990
intro 6991
mp 1214 1155 6992
intro 6993
gen 6994
mp 681 1155 6995
intro 6996
dne 6997
intro 6998
mp 684 6987 6999
intro 7000
gen 7001
mp 688 6974 7002
intro 7003
= 8 51
imp 7005 89
all 7006
imp 7007 89
spec 223 51 6966
spec 227 1 1155
spec 226 51 7010
mp 666 1155 1155
intro 7012
intro 7013
mp 668 1155 7014
intro 7015
dne 7016
spec 534 51 1155
mp 652 7017 7018
mp 656 1155 1155
intro 7020
intro 7021
mp 664 7019 7022
intro 7023
dne 7024
mp 656 7011 7025
mp 7008 7009 7026
spec 3586 1 3587
mp 107 7028 6969
subst 201 0 1 1155 3355
mp 201 1155 7030
intro 7031
mp 2588 7029 7032
mp 282 7027 7033
intro 7034
intro 7035
gen 7036
gen 7037
mp 673 7004 7038
intro 7039
= 558 137
imp 7041 89
imp 557 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 282 7050
spec 570 5 1155
spec 7051 1 7052
mp 282 7053 7033
imp 623 89
all 7055
imp 7056 89
imp 5555 89
all 7058
imp 7059 89
spec 7058 1 1155
imp 587 5555
imp 784 5582
all 7063
imp 5676 5609
all 7065
all 7066
spec 627 122 1155
spec 7067 17 7068
spec 7064 5 7069
spec 7062 1 7070
mp 562 7071 1155
mp 623 7061 7072
intro 7073
mp 7060 1155 7074
intro 7075
gen 7076
mp 564 1155 7077
intro 7078
dne 7079
mp 7057 1155 7080
intro 7081
gen 7082
mp 567 7054 7083
intro 7084
dne 7085
mp 644 1155 7086
intro 7087
= 5 5
imp 201 7089
+ 59 17
= 7091 17
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 196 7096
imp 7097 89
imp 282 7098
imp 7099 89
imp 7090 7100
imp 7101 89
spec 642 5 1155
intro 1483
mp 7090 1155 7104
spec 2589 1 2590
mp 282 7106 1155
mp 2587 7107 5031
intro 7108
dne 7109
intro 7110
mp 7099 7105 7111
intro 7112
mp 7102 7103 7113
intro 7114
mp 644 1155 7115
intro 7116
mp 202 7088 7117
intro 7118
dne 7119
gen 7120
gen 7121
mp 646 7040 7122
intro 7123
spec 2589 17 2590
= 278 178
imp 7126 89
all 7127
imp 7128 89
imp 196 282
imp 7129 7130
spec 2893 203 2894
spec 7131 17 7132
spec 2901 1 2902
mp 107 7134 6969
mp 534 7133 7135
mp 557 1155 1155
intro 7137
intro 7138
mp 561 1155 7139
intro 7140
dne 7141
mp 557 7136 7142
mp 577 7125 7143
mp 3631 7144 6641
intro 7145
dne 7146
intro 7147
mp 611 1155 7148
mp 557 1155 7142
spec 614 5 1155
mp 561 1155 5691
intro 7152
dne 7153
mp 559 7151 7154
intro 7155
mp 616 7150 7156
intro 7157
intro 7158
mp 620 7149 7159
intro 7160
intro 7161
gen 7162
gen 7163
gen 7164
gen 7165
mp 628 7124 7166
intro 7167
imp 5494 89
imp 784 89
all 7170
imp 7171 89
imp 3030 7172
imp 7173 89
imp 3026 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
spec 7177 5 1155
imp 587 5666
imp 784 5570
all 7182
imp 5676 5596
all 7184
all 7185
spec 598 122 1155
spec 7186 17 7187
spec 7183 5 7188
spec 7181 1 7189
mp 562 7190 1155
mp 594 7180 7191
intro 7192
mp 7179 1155 7193
intro 7194
gen 7195
mp 564 1155 7196
intro 7197
dne 7198
mp 7169 1155 7199
intro 7200
gen 7201
mp 567 7054 7202
intro 7203
dne 7204
mp 607 1155 7205
intro 7206
imp 201 3304
+ 3359 1
= 7209 17
imp 7210 89
imp 297 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 282 7216
imp 7217 89
imp 7208 7218
imp 7219 89
spec 605 0 1155
mp 7208 1155 3356
mp 7217 7222 7111
intro 7223
mp 7220 7221 7224
intro 7225
mp 607 1155 7226
intro 7227
mp 202 7207 7228
intro 7229
dne 7230
gen 7231
gen 7232
mp 609 7168 7233
intro 7234
mp 573 1155 7148
spec 588 1 1155
mp 562 7237 1155
intro 7238
intro 7239
mp 591 7236 7240
intro 7241
intro 7242
gen 7243
gen 7244
gen 7245
gen 7246
mp 599 7235 7247
intro 7248
spec 529 1 1155
mp 282 7250 1155
imp 5488 89
all 7252
imp 7253 89
imp 5500 89
all 7255
imp 7256 89
subst 495 5 203 1155 1483
= 7 178
imp 7259 89
all 7260
imp 7261 89
+ 5923 5
= 7263 137
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
imp 7270 89
all 7271
spec 552 1 1155
spec 551 17 7273
= 7 414
imp 7275 89
all 7276
imp 7277 89
+ 5934 1
= 7279 745
imp 7280 89
imp 7278 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
= 7 746
imp 7290 89
all 7291
imp 7292 89
+ 751 1
= 7294 990
imp 7295 89
imp 7293 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
spec 7302 1 1155
= 179 374
imp 7306 89
all 7307
imp 7308 89
imp 7309 7265
imp 7310 89
spec 7284 5 1155
mp 7309 1155 1155
mp 7264 7313 1155
intro 7314
mp 7311 7312 7315
intro 7316
mp 7286 7305 7317
intro 7318
mp 7304 1155 7319
intro 7320
gen 7321
mp 7266 1155 7322
intro 7323
dne 7324
intro 7325
mp 7267 1155 1155
intro 7327
intro 7328
mp 7269 1155 7329
intro 7330
dne 7331
mp 7267 7326 7332
intro 7333
mp 7262 1155 1155
intro 7335
intro 7336
mp 7269 1155 7337
intro 7338
dne 7339
mp 7262 7334 7340
intro 7341
mp 7270 7342 1155
mp 7289 1155 7343
intro 7344
gen 7345
mp 7272 7274 7346
intro 7347
dne 7348
subst 7257 203 5 7258 7349
mp 7254 1155 7350
intro 7351
gen 7352
mp 206 7251 7353
intro 7354
dne 7355
intro 7356
gen 7357
gen 7358
mp 571 7249 7359
intro 7360
= 541 178
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 539 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 551 7371
all 7372
= 7263 0
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7262 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
ind 551
+ 58 0
= 7385 0
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 534 7390
imp 7391 89
spec 7381 0 1155
spec 534 1 1155
mp 534 1155 7394
* 203 0
+ 7396 0
= 7397 0
spec 7387 0 1155
* 6 0
+ 7400 0
= 7401 1
mul0 203
law 7403
add0 7396
law 7405
subst 7402 7396 0 7404 7406
mp 7398 7399 7407
intro 7408
mp 7389 7395 7409
intro 7410
mp 7392 7393 7411
intro 7412
mp 7383 7384 7413
+ 754 5
= 7415 374
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7278 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
mp 545 1155 1155
intro 7426
intro 7427
mp 547 1155 7428
intro 7429
dne 7430
* 746 1
+ 7432 5
= 7433 414
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7293 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
= 6 374
imp 7444 89
s 178
+ 7446 1
= 7447 414
imp 7448 89
all 7449
imp 7450 89
+ 754 178
= 7452 374
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7451 7457
imp 7458 89
spec 7441 6 1155
= 179 414
imp 7461 89
all 7462
imp 7463 89
imp 2225 89
= 380 5
imp 7466 89
all 7467
imp 7468 89
imp 7465 7469
imp 2365 7470
spec 220 6 1155
spec 7471 374 7472
mp 7464 7473 1155
mp 7445 7474 1155
mp 7451 1155 7475
+ 540 6
= 7477 178
spec 7454 1 1155
+ 751 178
= 7480 1
s 541
+ 751 17
s 7483
= 7484 203
refl 7482
law 7486
subst 7485 541 17 1155 7487
addS 540 5
law 7489
subst 7481 7482 178 7488 7490
mp 7478 7479 7491
intro 7492
mp 7456 7476 7493
intro 7494
mp 7459 7460 7495
intro 7496
mp 7443 1155 7497
intro 7498
+ 754 0
= 7500 374
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 2884 7505
imp 7506 89
spec 7441 0 1155
spec 534 122 1155
mp 2884 1155 7509
* 374 203
+ 7511 0
= 7512 178
spec 7502 203 1155
+ 6350 0
= 7515 1
+ 540 374
= 6193 1
+ 64 1
+ 64 178
= 7519 7520
= 1 414
= 1 178
refl 6
law 7524
subst 7523 6 374 1155 7525
refl 374
law 7527
subst 7522 374 6 7526 7528
+ 58 6
refl 7530
law 7531
subst 7521 6 374 7529 7532
subst 7518 7477 178 7491 7533
mulS 374 1
law 7535
add0 7511
law 7537
subst 7516 7511 7517 7536 7538
subst 7516 7517 178 7534 7539
mp 7513 7514 7540
intro 7541
mp 7504 7510 7542
intro 7543
mp 7507 7508 7544
intro 7545
mp 7443 1155 7546
intro 7547
mp 7445 7499 7548
intro 7549
dne 7550
mp 7443 1155 7551
intro 7552
gen 7553
mp 544 7431 7554
intro 7555
dne 7556
intro 7557
mp 539 1155 1155
intro 7559
intro 7560
mp 547 1155 7561
intro 7562
dne 7563
mp 539 7558 7564
mp 7425 1155 7565
intro 7566
gen 7567
mp 550 1155 7568
intro 7569
dne 7570
intro 7571
gen 7572
mp 7373 7414 7573
gen 7574
mp 553 7361 7575
intro 7576
gen 7135
mp 535 7577 7578
intro 7579
spec 208 1 1155
mp 202 7581 7109
intro 7582
gen 7583
mp 530 7580 7584
intro 7585
imp 297 527
all 7587
all 7588
= 7 6
imp 7590 89
all 7591
imp 7592 89
imp 7262 527
spec 7588 203 1155
spec 7594 1 7595
spec 102 203 1155
mp 7593 7596 7597
gen 7598
intro 7599
all 7594
imp 7588 7601
all 7602
= 7 0
imp 7604 89
all 7605
imp 7606 89
imp 7607 527
all 7608
ind 7588
spec 191 1 1155
= 179 0
imp 7612 89
all 7613
imp 7614 89
imp 107 196
imp 7615 7616
spec 4747 0 4748
spec 7617 1 7618
mp 7607 7619 1155
mp 107 7620 6969
mp 190 7611 7621
intro 7622
dne 7623
intro 7624
gen 7625
mp 7609 7610 7626
spec 308 1 1155
imp 1158 234
imp 282 7629
spec 220 51 1155
spec 7630 1 7631
mp 282 7632 7033
refl 51
law 7634
subst 239 51 1 1155 7635
mp 239 1155 7636
intro 7637
mp 1158 7633 7638
mp 234 7628 7639
mp 248 7640 1155
imp 247 491
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 557 527
spec 7647 1 1155
mp 297 7648 1155
mp 234 1161 1155
mp 1157 7650 1194
intro 7651
mp 240 7649 7652
imp 1358 89
imp 247 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
spec 7657 1 1155
mp 1050 1373 1155
mp 490 1207 7661
intro 7662
mp 7643 7660 7663
intro 7664
intro 7665
mp 238 7666 1259
intro 7667
mp 247 7668 1266
intro 7669
mp 523 7670 1155
mp 7659 1155 7671
intro 7672
gen 7673
mp 525 7653 7674
intro 7675
dne 7676
intro 7677
mp 299 1155 2911
intro 7679
dne 7680
mp 297 7678 7681
intro 7682
mp 234 1155 1155
intro 7684
intro 7685
mp 299 1155 7686
intro 7687
dne 7688
mp 234 7683 7689
intro 7690
mp 300 1155 1155
intro 7692
intro 7693
mp 302 1155 7694
intro 7695
dne 7696
mp 300 7691 7697
intro 7698
mp 302 1155 1256
intro 7700
dne 7701
mp 238 7699 7702
intro 7703
mp 303 7704 1155
mp 7646 1155 7705
intro 7706
gen 7707
mp 305 7641 7708
intro 7709
dne 7710
mp 526 1155 7711
intro 7712
imp 92 89
imp 247 7714
imp 7715 89
spec 524 1 1155
spec 92 1 1155
mp 92 1207 7718
intro 7719
mp 7716 7717 7720
intro 7721
mp 526 1155 7722
intro 7723
mp 248 7713 7724
intro 7725
dne 7726
mp 526 1155 7727
intro 7728
imp 521 1131
imp 7730 89
spec 524 229 1155
mp 521 1155 1155
spec 97 229 1155
subst 682 0 1 5031 7734
mp 682 7733 7735
intro 7736
mp 7731 7732 7737
intro 7738
mp 526 1155 7739
intro 7740
mp 202 7729 7741
intro 7742
dne 7743
intro 7744
intro 7745
imp 581 527
spec 7747 1 1155
= 25 122
imp 7749 89
all 7750
imp 7751 89
imp 131 196
imp 898 7753
spec 4747 5 4748
spec 7754 17 7755
mp 297 7756 1155
= 460 6
imp 7758 89
all 7759
imp 7760 89
imp 7761 131
spec 227 5 1155
spec 7762 17 7763
mp 7309 7764 1155
mp 7752 7757 7765
mp 557 7748 7766
intro 7767
gen 7768
mp 7588 7746 7769
intro 7770
gen 7771
intro 7772
gen 7773
mp 7603 7627 7774
mp 7589 7600 7775
mp 528 7586 7776
intro 7777
imp 514 89
imp 7008 7779
imp 234 7780
all 7781
* 229 229
= 1163 7783
imp 7784 89
all 7785
imp 7786 89
= 1163 348
imp 7788 89
all 7789
imp 7790 89
imp 214 7779
imp 234 7792
all 7793
imp 7794 521
imp 7791 7795
imp 510 7796
spec 505 229 1155
spec 7797 51 7798
+ 229 0
= 7800 229
spec 508 0 1155
= 7800 1
= 7800 3369
refl 7800
law 7805
subst 7804 229 1293 1309 7806
subst 7803 1599 1293 1603 7807
subst 7803 1293 229 1312 7808
mp 7801 7802 7809
intro 7810
mp 510 7799 7811
+ 1162 51
= 7813 7783
spec 7785 51 1155
= 7813 1
= 1 7783
= 7783 1
* 1293 1293
= 7819 1
+ 1293 1293
spec 1561 1293 1567
* 51 1293
+ 7823 7823
= 7824 1
+ 1293 7823
= 7826 1559
= 7823 1
spec 2206 51 2207
subst 7828 1315 1293 1328 7829
refl 7826
law 7831
subst 7827 7823 1293 7830 7832
+ 1 7823
= 7824 7834
refl 7824
law 7836
subst 7835 7823 1293 7830 7837
subst 7825 7826 7821 7833 7838
spec 1331 1293 1338
subst 7820 7824 7821 7839 7840
subst 7820 7821 1491 7822 7841
* 1293 229
= 7843 1329
refl 7843
law 7845
subst 7844 229 1293 1309 7846
* 1 229
= 7783 7848
refl 7783
law 7850
subst 7849 229 1293 1309 7851
subst 7818 7843 7819 7847 7852
subst 7818 7819 1491 7842 7853
subst 7817 7783 1491 7854 7851
= 7813 2316
refl 7813
law 7857
subst 7856 1162 1490 1618 7858
subst 7816 1554 1491 1577 7859
subst 7816 1491 7783 7855 7860
mp 7814 7815 7861
intro 7862
mp 7787 7812 7863
= 230 51
imp 7865 89
all 7866
imp 7867 89
spec 191 51 1155
spec 1176 1 1177
spec 1175 51 7870
mp 234 7871 1155
mp 7008 7872 1155
mp 7868 7869 7873
intro 7874
intro 7875
intro 7876
gen 7877
mp 7782 7864 7878
mp 521 7778 7879
intro 7880
= 354 137
imp 7882 89
all 7883
imp 7884 89
= 415 348
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7885 7890
imp 7891 89
imp 7892 118
all 7893
imp 7894 491
imp 234 7895
all 7896
imp 7897 89
imp 408 7898
imp 7899 89
imp 501 7900
imp 7900 501
imp 7902 89
imp 7901 7903
spec 485 5 1155
mp 7902 1155 1155
intro 7906
intro 7907
mp 7904 7905 7908
intro 7909
dne 7910
mp 408 1155 1155
imp 4652 7654
imp 234 7913
spec 7914 1 1155
mp 234 7915 1155
imp 2365 89
imp 7917 4652
spec 343 5 1155
spec 7918 1 7919
imp 7892 89
all 7921
spec 396 17 1155
= 415 137
imp 7924 89
all 7925
imp 7926 89
spec 191 122 1155
* 374 374
+ 7929 1
= 7930 137
imp 7931 89
all 7932
imp 7933 89
= 415 7929
imp 7935 89
all 7936
imp 7937 89
* 414 414
= 3414 7939
imp 7940 89
all 7941
imp 7942 89
+ 7939 1
= 7944 5
imp 7945 89
all 7946
imp 7947 89
imp 7948 6087
imp 7943 7949
= 3437 17
imp 7951 89
all 7952
imp 7953 89
= 3437 5
imp 7955 89
all 7956
imp 7957 89
imp 118 7958
imp 7954 7959
all 7960
* 178 178
spec 135 374 1155
spec 7961 7962 7963
spec 7950 122 7964
mp 7938 7965 1155
= 7930 345
imp 7967 89
all 7968
imp 7969 89
= 7944 450
imp 7971 89
all 7972
imp 7973 89
= 451 5
imp 7975 89
all 7976
imp 7977 89
imp 7978 7948
imp 7974 7979
* 746 746
+ 7981 1
= 7982 17
imp 7983 89
all 7984
imp 7985 89
= 7982 5
imp 7987 89
all 7988
imp 7989 89
imp 118 7990
imp 7986 7991
all 7992
* 1 1
spec 135 7962 1155
spec 7993 7994 7995
spec 7980 122 7996
= 7944 69
imp 7998 89
all 7999
imp 8000 89
imp 2888 8001
imp 4689 8002
= 3414 122
imp 8004 89
all 8005
imp 8006 89
= 6234 158
imp 8008 89
all 8009
imp 8010 89
imp 118 8011
imp 8007 8012
all 8013
= 3437 122
imp 8015 89
all 8016
imp 8017 89
= 6305 158
imp 8019 89
all 8020
imp 8021 89
imp 118 8022
imp 8018 8023
all 8024
all 8025
spec 167 178 1155
spec 8026 1 8027
spec 8014 178 8028
spec 8003 1 8029
imp 131 2888
imp 419 8031
= 3414 17
imp 8033 89
all 8034
imp 8035 89
imp 118 6087
imp 8036 8037
all 8038
spec 135 178 1155
spec 8039 5 8040
spec 8032 1 8041
mp 2750 8042 1155
= 354 745
imp 8044 89
all 8045
imp 8046 89
= 3414 348
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8047 8052
imp 8053 89
imp 8054 131
spec 8055 1 1155
mp 7892 8056 1155
mp 118 8043 8057
mp 2365 8030 8058
mp 2365 8059 8058
mp 7970 7997 8060
mp 7885 1155 1155
intro 8062
intro 8063
mp 7891 1155 8064
intro 8065
dne 8066
mp 7885 8061 8067
mp 7934 7966 8068
mp 7927 7928 8069
mp 89 1155 8070
intro 8071
gen 8072
mp 7922 7923 8073
intro 8074
dne 8075
intro 8076
mp 341 7920 8077
mp 214 7916 8078
mp 490 8079 1155
intro 8080
intro 8081
intro 8082
gen 8083
mp 7897 7912 8084
intro 8085
mp 7900 7911 8086
intro 8087
intro 8088
intro 8089
gen 8090
gen 8091
mp 506 7881 8092
intro 8093
mp 246 1155 7686
intro 8095
dne 8096
mp 234 1155 8097
imp 467 89
all 8099
spec 396 5 1155
imp 240 610
imp 1358 8102
all 8103
imp 8104 89
imp 2382 8105
imp 8106 89
imp 2365 248
imp 2382 8108
imp 318 8109
spec 412 5 1155
spec 8110 17 8111
mp 1050 8112 1155
mp 408 8113 1155
imp 196 2365
imp 5903 8115
spec 4692 203 4693
spec 8116 17 8117
imp 131 7761
spec 185 5 1155
spec 8119 1 8120
imp 7892 131
spec 8122 1 1155
mp 467 8123 1155
mp 118 8121 8124
mp 183 8118 8125
imp 7892 581
spec 448 17 1155
mp 2382 1155 1155
intro 8129
intro 8130
mp 8106 1155 8131
intro 8132
dne 8133
mp 2382 8128 8134
spec 8127 1 8135
mp 467 8136 1155
mp 557 8126 8137
mp 898 8114 8138
mp 8107 8139 1155
mp 89 1155 8140
intro 8141
gen 8142
mp 8100 8101 8143
intro 8144
dne 8145
intro 8146
intro 8147
intro 8148
gen 8149
mp 477 8098 8150
intro 8151
intro 8152
mp 481 1155 8153
mp 234 7628 1155
mp 248 8155 1155
imp 8054 118
all 8157
imp 8158 7654
imp 234 8159
spec 8160 1 1155
spec 276 1 1155
spec 275 17 8162
= 64 17
spec 488 5 1155
* 5 17
= 8166 1
= 1 69
= 70 1406
spec 66 5 1155
spec 8169 1 8170
refl 59
law 8172
subst 8168 59 64 8171 8173
subst 8167 59 17 1155 8174
mp 8164 8165 8175
intro 8176
mp 490 8163 8177
imp 234 282
imp 652 8179
spec 2893 229 2894
spec 8180 17 8181
mp 652 8182 1187
mp 2382 8183 1155
mp 577 7125 8184
mp 3631 8185 6641
intro 8186
mp 3390 8178 8187
mp 201 8188 7030
intro 8189
mp 2588 7029 8190
mp 282 7632 8191
imp 2365 787
spec 199 5 1155
spec 8193 17 8194
mp 898 8195 1155
= 70 17
subst 8197 51 1 1194 1424
subst 8168 59 5 8198 8173
subst 786 59 17 1155 8199
mp 5742 8196 8200
intro 8201
mp 239 8202 7636
intro 8203
mp 1158 8192 8204
mp 234 8161 8205
= 451 137
imp 8207 89
all 8208
imp 8209 89
* 122 122
+ 8211 1
= 8212 745
imp 8213 89
all 8214
imp 8215 89
imp 8216 8055
= 451 990
imp 8218 89
all 8219
imp 8220 89
= 354 990
imp 8222 89
all 8223
imp 8224 89
= 3437 348
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8225 8230
imp 8231 89
imp 8232 118
imp 8221 8233
all 8234
spec 471 122 1155
spec 8235 5 8236
spec 8217 1 8237
all 585
imp 8239 89
= 451 582
imp 8241 89
all 8242
imp 8243 89
= 8212 770
imp 8245 89
all 8246
imp 8247 89
= 5655 5
imp 8249 89
all 8250
imp 8251 89
= 8212 5
imp 8253 89
all 8254
imp 8255 89
imp 8252 8256
imp 8248 8257
* 137 137
+ 8259 1
= 8260 17
imp 8261 89
all 8262
imp 8263 89
= 8260 5
imp 8265 89
all 8266
imp 8267 89
imp 118 8268
imp 8264 8269
all 8270
spec 135 345 1155
spec 8271 69 8272
spec 8258 122 8273
= 25 17
imp 8275 89
all 8276
imp 8277 89
= 123 137
imp 8279 89
all 8280
imp 8281 89
= 8212 721
imp 8283 89
all 8284
imp 8285 89
imp 131 8286
imp 8282 8287
= 138 745
imp 8289 89
all 8290
imp 8291 89
= 157 824
imp 8293 89
all 8294
imp 8295 89
imp 118 8296
imp 8292 8297
all 8298
= 5559 158
imp 8300 89
all 8301
imp 8302 89
imp 118 8303
imp 5887 8304
all 8305
all 8306
spec 167 5 1155
spec 8307 17 8308
spec 8299 5 8309
spec 8288 5 8310
imp 127 89
imp 4683 89
imp 8313 5912
spec 216 17 1155
spec 8314 5 8315
mp 8312 8316 1155
mp 7752 8311 8317
spec 102 5 1155
mp 8278 8318 8319
mp 8244 8274 8320
= 69 122
imp 5701 8252
spec 120 69 1155
spec 8323 122 8324
mp 8322 8325 1155
mp 8240 8321 8326
mp 8210 8238 8327
mp 7892 8328 1155
intro 8329
gen 8330
mp 7894 8206 8331
mp 490 8332 8177
mp 89 1155 8333
intro 8334
all 8122
spec 8160 5 1155
mp 408 8337 1155
= 8212 137
imp 8339 89
all 8340
imp 8341 89
= 8260 745
imp 8343 89
all 8344
imp 8345 89
imp 8054 4683
imp 8346 8347
spec 8235 17 8236
spec 8348 1 8349
= 8212 582
imp 8351 89
all 8352
imp 8353 89
= 8260 770
imp 8355 89
all 8356
imp 8357 89
imp 8252 8268
imp 8358 8359
* 745 745
+ 8361 1
= 8362 17
imp 8363 89
all 8364
imp 8365 89
= 8362 5
imp 8367 89
all 8368
imp 8369 89
imp 118 8370
imp 8366 8371
all 8372
spec 135 450 1155
spec 8373 69 8374
spec 8360 122 8375
= 8260 721
imp 8377 89
all 8378
imp 8379 89
imp 4683 8380
imp 4900 8381
= 5559 824
imp 8383 89
all 8384
imp 8385 89
imp 118 8386
imp 4915 8387
all 8388
= 6769 158
imp 8390 89
all 8391
imp 8392 89
imp 118 8393
imp 4929 8394
all 8395
all 8396
spec 167 17 1155
spec 8397 17 8398
spec 8389 17 8399
spec 8382 5 8400
mp 4896 8401 4944
mp 127 8402 1155
mp 8354 8376 8403
mp 8240 8404 8326
mp 8342 8350 8405
mp 7892 8406 1155
intro 8407
gen 8408
mp 8336 8338 8409
mp 1050 8410 1155
mp 89 1155 8411
intro 8412
mp 210 8335 8413
intro 8414
dne 8415
mp 89 1155 8416
intro 8417
gen 8418
mp 237 1155 8419
intro 8420
dne 8421
intro 8422
mp 297 8423 7681
intro 8424
mp 234 8425 7689
intro 8426
mp 300 8427 7697
intro 8428
mp 238 8429 7702
intro 8430
mp 303 8431 1155
mp 89 1155 8432
intro 8433
gen 8434
mp 305 8156 8435
intro 8436
dne 8437
intro 8438
dne 8439
intro 8440
mp 477 1155 1155
intro 8442
intro 8443
mp 479 1155 8444
intro 8445
dne 8446
mp 477 8441 8447
intro 8448
mp 479 1155 7686
intro 8450
dne 8451
mp 234 8449 8452
intro 8453
mp 480 8454 1155
intro 8455
mp 482 8154 8456
intro 8457
gen 8458
mp 486 8094 8459
intro 8460
spec 343 1 1155
spec 342 5 8462
= 460 122
imp 8464 89
all 8465
imp 8466 89
spec 191 17 1155
+ 348 1
= 8469 122
imp 8470 89
all 8471
imp 8472 89
= 415 7962
imp 8474 89
all 8475
imp 8476 89
+ 7962 1
= 8478 5
imp 8479 89
all 8480
imp 8481 89
imp 8482 2888
imp 8477 8483
* 203 203
spec 8039 8485 8040
spec 8484 17 8486
mp 464 1155 1155
intro 8488
intro 8489
mp 466 1155 8490
intro 8491
dne 8492
mp 464 8487 8493
= 8469 450
imp 8495 89
all 8496
imp 8497 89
= 8478 8211
imp 8499 89
all 8500
imp 8501 89
imp 8256 8482
imp 8502 8503
= 7930 17
imp 8505 89
all 8506
imp 8507 89
= 7930 5
imp 8509 89
all 8510
imp 8511 89
imp 118 8512
imp 8508 8513
all 8514
spec 135 8485 1155
spec 8515 345 8516
spec 8504 17 8517
= 8478 158
imp 8519 89
all 8520
imp 8521 89
imp 196 8522
imp 898 8523
* 374 17
+ 8525 1
= 8526 721
imp 8527 89
all 8528
imp 8529 89
imp 118 8530
imp 3063 8531
all 8532
* 414 17
+ 8534 1
= 8535 158
imp 8536 89
all 8537
imp 8538 89
imp 118 8539
imp 419 8540
all 8541
all 8542
spec 167 203 1155
spec 8543 5 8544
spec 8533 203 8545
spec 8524 5 8546
mp 297 8547 1155
mp 297 8548 1155
mp 8498 8518 8549
mp 455 8550 1155
mp 8473 8494 8551
mp 8467 8468 8552
intro 8553
mp 298 8463 8554
intro 8555
intro 8556
gen 8557
gen 8558
gen 8559
mp 472 8461 8560
intro 8561
imp 467 557
imp 2382 8563
spec 445 5 1155
spec 8564 1 8565
mp 408 8566 1155
mp 373 8567 1155
intro 8568
gen 8569
intro 8570
gen 8571
mp 449 8562 8572
intro 8573
= 451 17
imp 8575 89
all 8576
imp 8577 89
= 179 450
imp 8579 89
all 8580
imp 8581 89
= 460 8211
imp 8583 89
all 8584
imp 8585 89
imp 8256 2365
imp 8586 8587
spec 4692 345 4693
spec 8588 5 8589
spec 441 5 1155
mp 408 8591 1155
mp 8582 8590 8592
= 451 345
imp 8594 89
all 8595
imp 8596 89
= 8212 450
imp 8598 89
all 8599
imp 8600 89
imp 7978 8256
imp 8601 8602
spec 8271 7994 8272
spec 8603 5 8604
= 8212 69
imp 8606 89
all 8607
imp 8608 89
imp 131 8609
imp 127 8610
spec 8307 1 8308
spec 165 5 8612
spec 8611 1 8613
mp 118 8614 1155
mp 118 8615 1155
mp 8597 8605 8616
mp 366 1155 1155
intro 8618
intro 8619
mp 372 1155 8620
intro 8621
dne 8622
mp 366 8617 8623
mp 8578 8593 8624
mp 4771 4772 8625
intro 8626
mp 210 4810 8627
intro 8628
intro 8629
gen 8630
gen 8631
mp 446 8574 8632
intro 8633
s 1386
+ 8635 1
= 8636 345
imp 8637 89
all 8638
imp 8639 89
= 7 8635
imp 8641 89
all 8642
imp 8643 89
s 1388
= 179 8645
imp 8646 89
all 8647
imp 8648 89
+ 8645 1
= 8650 5
imp 8651 89
all 8652
imp 8653 89
imp 8654 196
imp 8649 8655
s 55
spec 4747 8657 4748
spec 8656 7994 8658
= 203 8657
= 6 1
imp 8661 196
spec 120 203 1155
spec 8662 8657 8663
= 1 8635
= 8635 1
spec 15 1 1155
spec 14 51 8667
= 1 2226
= 2226 1
s 3369
= 2234 203
add0 1
law 8673
refl 8671
law 8675
subst 8672 3369 1 8674 8676
addS 1 0
law 8678
subst 8670 8671 203 8677 8679
refl 2316
law 8681
subst 8669 2316 203 8680 8682
= 8635 203
refl 8657
law 8685
subst 8684 55 1 1514 8686
subst 8666 203 2316 8683 8687
subst 8666 2316 278 8668 8688
subst 8665 8657 278 8689 8686
subst 8661 2316 278 8668 8683
subst 8661 278 8657 8690 8691
mp 8660 8664 8692
mp 8644 8659 8693
= 8650 450
imp 8695 89
all 8696
imp 8697 89
imp 7978 8654
imp 8698 8699
* 51 122
s 8701
+ 8702 1
= 8703 17
imp 8704 89
all 8705
imp 8706 89
= 8703 5
imp 8708 89
all 8709
imp 8710 89
imp 118 8711
imp 8707 8712
all 8713
spec 135 8657 1155
spec 8714 7994 8715
spec 8700 7994 8716
= 8650 69
imp 8718 89
all 8719
imp 8720 89
imp 118 8721
imp 423 8722
imp 408 8723
= 8650 158
imp 8725 89
all 8726
imp 8727 89
imp 118 8728
imp 423 8729
imp 2382 8730
all 8731
all 8732
spec 435 51 1155
spec 8733 1 8734
spec 8732 1 8735
spec 8724 1 8736
mp 234 8737 1155
spec 8180 1 8181
mp 652 8739 1187
mp 234 8740 1155
mp 282 8738 8741
spec 102 1 1155
mp 102 8742 8743
mp 8640 8717 8744
= 7994 7994
= 345 1
imp 8747 7978
spec 120 7994 1155
spec 8748 7994 8749
refl 7994
law 8751
mp 8746 8750 8752
mp 358 8745 8753
mp 8640 8694 8754
intro 8755
gen 8756
mp 442 8634 8757
intro 8758
= 425 8534
imp 8760 89
all 8761
imp 8762 89
* 745 122
s 8764
+ 8765 1
* 746 122
= 8766 8767
imp 8768 89
all 8769
imp 8770 89
+ 8767 1
= 8772 5
imp 8773 89
all 8774
imp 8775 89
= 8766 5
imp 8777 89
all 8778
imp 8779 89
imp 8776 8780
imp 8771 8781
* 990 137
s 8783
+ 8784 1
= 8785 17
imp 8786 89
all 8787
imp 8788 89
= 8785 5
imp 8790 89
all 8791
imp 8792 89
imp 118 8793
imp 8789 8794
all 8795
s 158
spec 135 8797 1155
spec 8796 5934 8798
spec 8782 70 8799
+ 156 51
+ 8801 1
= 8802 8534
imp 8803 89
all 8804
imp 8805 89
= 425 8801
imp 8807 89
all 8808
imp 8809 89
+ 8764 51
= 8766 8811
imp 8812 89
all 8813
imp 8814 89
+ 8811 1
= 8816 5
imp 8817 89
all 8818
imp 8819 89
imp 8820 8780
imp 8815 8821
+ 158 51
spec 8796 8823 8798
spec 8822 5934 8824
= 8797 8823
= 424 1
imp 8827 8780
spec 120 8797 1155
spec 8828 8823 8829
* 5 122
+ 51 8831
= 1 8801
= 8801 1
+ 8831 51
* 17 137
+ 8836 1
+ 1 8836
= 8837 8838
spec 15 8831 1155
spec 8839 51 8840
= 8801 2316
spec 6558 5 6559
refl 8823
law 8844
subst 8842 158 8831 8843 8845
subst 8834 8835 8832 8841 8846
subst 8833 8823 8832 8847 8845
s 8831
+ 8836 51
= 1 8850
= 8850 1
+ 8831 0
s 8853
+ 8836 0
s 8855
= 8856 203
add0 8831
law 8858
refl 8854
law 8860
subst 8857 8853 8831 8859 8861
addS 8831 0
law 8863
subst 8852 8854 8849 8862 8864
refl 8835
law 8866
subst 8851 8835 8849 8865 8867
= 424 203
refl 8797
law 8870
subst 8869 158 8831 8843 8871
subst 8827 8849 8835 8868 8872
subst 8827 8835 8832 8841 8873
subst 8827 8832 8823 8848 8874
mp 8826 8830 8875
mp 8810 8825 8876
+ 156 17
+ 8878 1
= 8879 8534
imp 8880 89
all 8881
imp 8882 89
= 8802 8878
imp 8884 89
all 8885
imp 8886 89
+ 8764 122
= 8816 8888
imp 8889 89
all 8890
imp 8891 89
+ 8888 1
= 8893 5
imp 8894 89
all 8895
imp 8896 89
imp 8897 8820
imp 8892 8898
+ 8783 51
+ 8900 1
= 8901 17
imp 8902 89
all 8903
imp 8904 89
= 8901 5
imp 8906 89
all 8907
imp 8908 89
imp 118 8909
imp 8905 8910
all 8911
+ 158 5
spec 135 8823 1155
spec 8912 8913 8914
spec 8899 5934 8915
= 157 156
imp 8917 89
all 8918
imp 8919 89
+ 8764 1
= 8921 8764
imp 8922 89
all 8923
imp 8924 89
+ 8764 5
= 8816 8926
imp 8927 89
all 8928
imp 8929 89
imp 282 8930
imp 8925 8931
+ 8783 1
= 8933 8783
imp 8934 89
all 8935
imp 8936 89
+ 8783 17
+ 8938 1
+ 8783 5
= 8939 8940
imp 8941 89
all 8942
imp 8943 89
imp 118 8944
imp 8937 8945
all 8946
* 2853 745
+ 8948 1
= 8949 122
imp 8950 89
all 8951
imp 8952 89
+ 8948 17
+ 8954 1
= 8955 145
imp 8956 89
all 8957
imp 8958 89
imp 118 8959
imp 8953 8960
all 8961
all 8962
spec 154 158 1155
spec 8963 158 8964
spec 8947 51 8965
spec 8932 5 8966
spec 102 158 1155
mp 8920 8967 8968
mp 423 8969 1155
mp 8887 8916 8970
= 8913 5934
= 8878 1
imp 8973 8897
spec 120 8913 1155
spec 8974 5934 8975
+ 5 8831
= 1 8534
= 8534 1
+ 51 122
* 8980 5
+ 51 137
* 8982 17
= 8983 1
+ 1386 158
+ 1388 156
= 8986 1
+ 5 158
+ 17 156
= 8989 25
refl 8988
law 8991
subst 8990 158 8831 8843 8992
+ 1 156
= 8986 8994
refl 8985
law 8996
subst 8995 1386 5 1394 8997
subst 8987 8988 8977 8993 8998
* 8982 1
+ 55 723
= 9000 9001
spec 1336 122 1337
spec 9002 5 9003
subst 8984 8985 8977 8999 9004
= 8534 1406
= 414 1
+ 122 51
spec 4600 51 4601
+ 137 51
= 1 9010
= 9010 1
s 4099
s 5159
= 9014 203
refl 9013
law 9016
subst 9015 4099 122 4101 9017
addS 122 0
law 9019
subst 9012 9013 374 9018 9020
refl 9008
law 9022
subst 9011 9008 374 9021 9023
subst 9007 9008 8980 9009 9024
refl 5934
law 9026
subst 9006 374 8980 9025 9027
subst 8979 8981 8977 9005 9028
subst 8978 5934 8977 9029 9027
+ 8831 5
spec 8839 5 8840
= 8878 42
refl 8913
law 9034
subst 9033 158 8831 8843 9035
subst 8973 9031 8977 9032 9036
subst 8973 8977 5934 9030 9037
mp 8972 8976 9038
mp 8883 8971 9039
mp 8806 8877 9040
mp 8763 8800 9041
= 3414 137
imp 9043 89
all 9044
imp 9045 89
= 8772 721
imp 9047 89
all 9048
imp 9049 89
imp 131 9050
imp 9046 9051
= 3437 745
imp 9053 89
all 9054
imp 9055 89
= 6305 824
imp 9057 89
all 9058
imp 9059 89
imp 118 9060
imp 9056 9061
all 9062
= 5997 122
imp 9064 89
all 9065
imp 9066 89
= 6386 158
imp 9068 89
all 9069
imp 9070 89
imp 118 9071
imp 9067 9072
all 9073
all 9074
spec 167 374 1155
spec 9075 17 9076
spec 9063 5 9077
spec 9052 1 9078
mp 419 9079 1155
mp 118 9080 1155
mp 8539 9042 9081
intro 9082
intro 9083
intro 9084
gen 9085
gen 9086
gen 9087
gen 9088
mp 436 8759 9089
intro 9090
= 17 51
imp 9092 89
imp 787 248
imp 9093 9094
imp 318 9095
spec 403 5 1155
spec 9096 1 9097
mp 271 9098 1155
= 51 5
spec 1159 5 1160
mp 408 9101 1155
subst 495 5 51 1155 1483
mp 9100 9102 9103
intro 9104
mp 399 9099 9105
spec 8193 1 8194
mp 196 9107 1155
mp 197 9106 9108
intro 9109
intro 9110
intro 9111
gen 9112
gen 9113
mp 413 9091 9114
intro 9115
spec 243 5 1748
mp 271 9117 1155
mp 399 9118 1155
mp 114 1155 9119
intro 9120
intro 9121
intro 9122
intro 9123
gen 9124
gen 9125
mp 404 9116 9126
intro 9127
= 354 178
imp 9129 89
all 9130
imp 9131 89
= 7447 348
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 9132 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 396 9142
all 9143
= 354 0
imp 9145 89
all 9146
imp 9147 89
= 278 348
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9148 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
ind 396
spec 9156 0 1155
mp 337 9160 1155
intro 9161
mp 9158 9159 9162
= 354 414
imp 9164 89
all 9165
imp 9166 89
s 414
+ 9168 1
= 9169 348
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9167 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 467 9179
spec 392 5 1155
spec 9180 1 9181
mp 373 9182 1155
mp 390 1155 9183
intro 9184
gen 9185
mp 395 1155 9186
intro 9187
dne 9188
intro 9189
gen 9190
mp 9144 9163 9191
mp 397 9128 9192
intro 9193
= 8469 178
imp 9195 89
all 9196
imp 9197 89
s 6
* 9199 9199
= 7447 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9198 9205
imp 9206 89
spec 388 203 1155
* 7446 7446
= 7 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 8482 9214
imp 9215 89
= 8 7962
imp 9217 89
all 9218
imp 9219 89
= 348 1
imp 9220 9221
imp 8482 9222
spec 224 8485 1155
spec 9223 6 9224
imp 7469 89
= 8 374
imp 9227 89
all 9228
imp 9229 89
imp 9226 9230
spec 343 6 1155
spec 9231 8485 9232
mp 9137 9233 1155
mp 9198 9225 9234
mp 370 1155 1155
intro 9236
intro 9237
mp 372 1155 9238
intro 9239
dne 9240
mp 370 9235 9241
spec 361 203 1155
subst 9216 8485 6 9242 9243
mp 9207 9208 9244
intro 9245
mp 390 1155 9246
intro 9247
spec 388 1 1155
imp 131 7978
imp 455 9250
= 8212 17
imp 9252 89
all 9253
imp 9254 89
imp 118 8256
imp 9255 9256
all 9257
spec 135 7994 1155
spec 9258 5 9259
spec 9251 6 9260
mp 366 9261 8623
mp 4827 9262 4844
mp 9132 1155 9263
mp 9136 9264 1155
intro 9265
mp 9139 9249 9266
intro 9267
mp 390 1155 9268
intro 9269
mp 9137 9248 9270
intro 9271
dne 9272
intro 9273
gen 9274
gen 9275
mp 393 9194 9276
intro 9277
spec 102 7994 1155
mp 358 1155 9279
spec 352 1 1155
mp 352 9280 9281
intro 9282
gen 9283
mp 362 9278 9284
intro 9285
s 7994
+ 9287 674
= 9288 8485
spec 350 674 1155
+ 346 1379
= 9291 1
+ 1 7994
+ 1 9293
+ 51 9294
= 1 348
* 278 278
* 1332 1332
= 9298 1
+ 278 9293
spec 1565 1 1566
spec 1564 9293 9301
* 1 278
+ 2204 9303
* 5 1332
+ 2181 9305
= 9306 1
+ 278 9303
+ 1332 9305
= 9309 1562
= 9305 1
+ 52 7994
+ 1416 345
+ 1 345
= 9313 9314
spec 53 1 1155
refl 9312
law 9317
subst 9315 52 1 9316 9318
* 5 278
+ 1416 59
= 9320 9321
spec 74 1 1155
spec 73 51 9323
spec 9322 1 9324
subst 9311 9312 9293 9319 9325
refl 9308
law 9327
subst 9310 9303 9293 9326 9328
+ 1 9305
= 9306 9330
= 2181 1
= 2190 1
+ 51 55
= 2193 278
refl 9334
law 9336
subst 9335 55 1 1514 9337
= 2190 1518
refl 2205
law 9340
subst 9339 330 51 1319 9341
subst 9333 9334 278 9338 9342
spec 2206 1 2207
subst 9332 2205 278 9343 9344
refl 9304
law 9346
subst 9331 2204 278 9345 9347
subst 9307 9308 9300 9329 9348
spec 1336 1 1337
spec 1335 278 9350
subst 9299 9304 9300 9349 9351
subst 9299 9300 9295 9302 9352
* 278 203
* 1332 6
= 9355 1333
refl 9354
law 9357
subst 9356 203 278 8691 9358
* 1 6
= 348 9360
refl 8485
law 9362
subst 9361 203 278 8691 9363
subst 9221 9354 9297 9359 9364
subst 9221 9297 9295 9353 9365
subst 9296 8485 9295 9366 9363
+ 51 7994
+ 9368 674
+ 51 345
+ 9370 1379
= 9371 1
+ 7994 674
+ 51 9373
+ 345 1379
+ 51 9375
= 9376 278
= 9375 1
+ 7994 1
+ 1 9379
+ 345 5
+ 5 9381
= 9382 8
= 354 9314
spec 15 7994 1155
spec 9384 1 9385
refl 9380
law 9387
subst 9383 9379 9293 9386 9388
+ 345 8
+ 5 354
= 9390 9391
+ 450 8
+ 5 451
= 9393 9394
all 9395
spec 34 7994 1155
spec 9396 1 9397
spec 9392 1 9398
subst 9378 9380 9294 9389 9399
refl 9374
law 9401
subst 9377 9373 9294 9400 9402
+ 9370 1
+ 51 354
= 9404 9405
spec 1565 7994 1566
spec 9406 674 9407
subst 9372 9374 9295 9403 9408
+ 1 1379
= 9291 9410
= 346 1
+ 7994 51
spec 9384 51 9385
+ 345 51
= 1 9415
= 9415 1
+ 7994 0
s 9418
+ 345 0
s 9420
= 9421 203
add0 7994
law 9423
refl 9419
law 9425
subst 9422 9418 7994 9424 9426
addS 7994 0
law 9428
subst 9417 9419 9287 9427 9429
refl 9413
law 9431
subst 9416 9413 9287 9430 9432
subst 9412 9413 9368 9414 9433
refl 9288
law 9435
subst 9411 9287 9368 9434 9436
subst 9292 9369 9295 9409 9437
subst 9292 9295 8485 9367 9438
mp 9289 9290 9439
intro 9440
gen 9441
mp 353 9286 9442
intro 9443
mp 196 1155 2399
intro 9445
dne 9446
intro 9447
gen 9448
gen 9449
mp 344 9444 9450
intro 9451
spec 220 1 1155
spec 219 5 9453
mp 214 9454 6867
imp 786 131
spec 120 5 1155
spec 9456 1 9457
subst 241 1 5 1155 1193
mp 114 9458 9459
mp 118 1155 9460
intro 9461
mp 249 9455 9462
intro 9463
gen 9464
gen 9465
mp 340 9452 9466
intro 9467
+ 324 0
= 9469 0
spec 327 0 1155
= 9469 1
= 9469 3369
mul0 0
law 9474
refl 9469
law 9476
subst 9473 324 0 9475 9477
subst 9472 3366 0 3368 9478
mp 9470 9471 9479
intro 9480
mp 329 1155 9481
= 1296 330
spec 332 0 1155
= 1296 1
= 1 330
refl 330
law 9487
subst 9486 330 51 1319 9488
subst 9485 51 330 9489 1300
mp 9483 9484 9490
intro 9491
mp 334 9482 9492
intro 9493
mp 337 9468 9494
intro 9495
* 137 59
= 9497 17
spec 6631 59 1155
* 745 69
= 9500 1
* 721 1
* 3419 5
= 9503 1
= 9503 64
refl 9502
law 9506
subst 9505 721 122 1155 9507
subst 9504 310 17 1155 9508
= 1 9503
* 3419 1
* 745 70
= 9511 9512
* 991 1
* 990 59
= 9514 9515
all 9516
spec 86 137 1155
spec 9517 5 9518
spec 9513 1 9519
subst 9510 9502 9497 9520 9507
subst 9501 9502 17 9509 9521
mp 9498 9499 9522
intro 9523
mp 6633 1155 9524
intro 9525
gen 9526
mp 313 1155 9527
intro 9528
dne 9529
mp 6595 1155 9530
intro 9531
gen 9532
mp 313 1155 9533
intro 9534
dne 9535
intro 9536
intro 9537
gen 9538
gen 9539
gen 9540
mp 323 9496 9541
intro 9542
spec 260 1 1155
mp 234 9544 1155
mp 248 9545 1155
imp 557 89
imp 234 9547
imp 9548 89
imp 9549 89
imp 490 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
spec 9553 1 1155
spec 275 5 8162
mp 238 9557 1155
= 0 5
spec 2589 5 2590
spec 8180 5 8181
mp 652 9561 1187
mp 408 9562 1155
mp 423 9560 9563
subst 495 5 0 1155 1483
mp 9559 9564 9565
intro 9566
mp 273 9558 9567
mp 201 9568 7030
intro 9569
mp 2588 7029 9570
mp 282 7632 9571
mp 1158 9572 7638
mp 234 1155 9573
spec 292 1 1155
spec 291 5 9575
mp 238 9576 1155
mp 273 9577 9567
mp 214 9454 9578
mp 249 9579 1155
mp 297 9574 9580
intro 9581
mp 300 1208 9582
intro 9583
mp 303 9556 9584
intro 9585
intro 9586
mp 249 1155 1155
intro 9588
intro 9589
mp 251 1155 9590
intro 9591
dne 9592
mp 249 9587 9593
intro 9594
mp 240 1155 1155
intro 9596
intro 9597
mp 251 1155 9598
intro 9599
dne 9600
mp 240 9595 9601
intro 9602
mp 252 1155 1155
intro 9604
intro 9605
mp 254 1155 9606
intro 9607
dne 9608
mp 252 9603 9609
intro 9610
mp 254 1155 1256
intro 9612
dne 9613
mp 238 9611 9614
intro 9615
mp 255 9616 1155
mp 9555 1155 9617
intro 9618
gen 9619
mp 257 9546 9620
intro 9621
dne 9622
intro 9623
intro 9624
gen 9625
mp 309 9543 9626
intro 9627
= 5481 17
imp 9629 89
all 9630
imp 9631 89
= 123 158
imp 9633 89
all 9634
imp 9635 89
= 138 156
imp 9637 89
all 9638
imp 9639 89
= 157 5
imp 9641 89
all 9642
imp 9643 89
imp 9644 4683
imp 9640 9645
imp 118 4904
imp 6673 9647
all 9648
spec 135 17 1155
spec 9649 70 9650
spec 9646 5 9651
= 138 721
imp 9653 89
all 9654
imp 9655 89
imp 282 9656
spec 288 17 1155
spec 9657 1 9658
mp 282 9659 7033
mp 9636 9652 9660
imp 5209 9644
spec 120 70 1155
spec 9662 5 9663
mp 268 9664 1155
mp 9632 9661 9665
intro 9666
= 158 310
subst 9668 1 0 1155 5228
subst 5209 3363 0 5233 9669
subst 786 70 0 9670 5229
mp 272 1155 9671
intro 9672
mp 202 9667 9673
mp 127 1155 9674
intro 9675
gen 9676
mp 270 1155 9677
intro 9678
dne 9679
intro 9680
intro 9681
gen 9682
gen 9683
mp 293 9628 9684
intro 9685
+ 1418 1
= 9687 69
imp 9688 89
all 9689
imp 9690 89
= 25 1418
imp 9692 89
all 9693
imp 9694 89
* 122 51
= 123 9696
imp 9697 89
all 9698
imp 9699 89
+ 9696 1
= 9701 5
imp 9702 89
all 9703
imp 9704 89
imp 9705 131
imp 9700 9706
spec 4840 1416 4841
spec 9707 59 9708
= 5 1416
spec 9456 1416 9457
= 1 1418
refl 1416
law 9713
subst 9712 1416 5 1424 9714
mp 9710 9711 9715
mp 9695 9709 9716
= 9701 158
imp 9718 89
all 9719
imp 9720 89
imp 282 9721
imp 4896 9722
= 157 721
imp 9724 89
all 9725
imp 9726 89
imp 118 9727
imp 4900 9728
all 9729
spec 8307 5 8308
spec 9730 51 9731
spec 9723 1 9732
mp 8278 9733 8319
mp 282 9734 1155
mp 9691 9717 9735
intro 9736
gen 9737
gen 9738
mp 289 9686 9739
intro 9740
spec 266 1 1155
subst 238 5 0 1155 1155
mp 265 9742 9743
mp 201 1155 9744
intro 9745
intro 9746
intro 9747
gen 9748
gen 9749
mp 277 9741 9750
intro 9751
= 1 937
refl 48
law 9754
subst 9753 48 5 1155 9755
subst 786 48 0 4092 9756
mp 272 1155 9757
intro 9758
gen 9759
mp 264 1155 9760
intro 9761
dne 9762
intro 9763
gen 9764
mp 267 9752 9765
intro 9766
imp 495 89
imp 9768 89
imp 240 9769
imp 9770 89
imp 9771 89
imp 490 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
spec 9775 1 1155
mp 249 9596 1155
intro 9779
mp 252 1208 9780
intro 9781
mp 255 9778 9782
intro 9783
mp 9777 1155 9784
intro 9785
dne 9786
intro 9787
intro 9788
gen 9789
mp 244 7684 9790
intro 9791
mp 247 1155 9792
intro 9793
dne 9794
intro 9795
intro 9796
gen 9797
mp 261 9767 9798
intro 9799
+ 2230 1
= 9801 2226
imp 9802 89
all 9803
imp 9804 89
= 5323 18
imp 9806 89
all 9807
imp 9808 89
imp 9809 4837
all 9810
spec 176 5 1155
spec 9811 1 9812
spec 174 51 9813
= 179 2226
imp 9815 89
all 9816
imp 9817 89
= 9801 178
imp 9819 89
all 9820
imp 9821 89
+ 9008 1
= 9823 374
imp 9824 89
all 9825
imp 9826 89
= 9823 5
imp 9828 89
all 9829
imp 9830 89
imp 2365 9831
imp 9827 9832
+ 9010 1
= 9834 17
imp 9835 89
all 9836
imp 9837 89
= 9834 5
imp 9839 89
all 9840
imp 9841 89
imp 118 9842
imp 9838 9843
all 9844
spec 135 2226 1155
spec 9845 6 9846
spec 9833 2316 9847
= 2226 6
imp 2232 9831
spec 120 2226 1155
spec 9850 6 9851
subst 7523 6 1332 2249 7525
subst 2232 1332 6 9853 2229
mp 9849 9852 9854
mp 9822 9848 9855
= 7 2226
imp 9857 89
all 9858
imp 9859 89
spec 8116 2316 8117
mp 183 9861 1155
= 203 2316
spec 8662 2316 8663
subst 8669 2316 278 8668 8682
subst 8661 278 2316 9865 8691
mp 9863 9864 9866
mp 9860 9862 9867
mp 9818 9856 9868
mp 9805 9814 9869
intro 9870
gen 9871
gen 9872
mp 228 9800 9873
intro 9874
spec 4692 1 4693
spec 4746 5 9876
imp 787 2365
imp 131 9878
spec 220 5 1155
spec 9879 1 9880
mp 118 9881 1155
mp 197 9882 1155
mp 196 9877 9883
mp 214 9884 1155
mp 4771 4772 9885
intro 9886
dne 9887
intro 9888
intro 9889
gen 9890
gen 9891
mp 225 9875 9892
intro 9893
mp 202 7581 1155
spec 417 1 1155
+ 414 5
= 9897 1
= 1 143
refl 145
law 9900
subst 9899 145 17 1155 9901
subst 610 17 145 9902 6640
= 9897 138
+ 51 4306
+ 122 203
+ 137 6
= 1 9907
= 9907 1
+ 122 278
+ 137 1332
= 9911 1
+ 51 123
+ 51 4905
= 9914 278
spec 4600 1 4601
refl 9913
law 9917
subst 9915 123 4306 9916 9918
+ 137 278
+ 51 138
= 9920 9921
+ 745 8
+ 5 4249
= 9923 9924
all 9925
spec 34 122 1155
spec 9926 51 9927
spec 9922 1 9928
subst 9912 9913 9905 9919 9929
= 9907 138
refl 9906
law 9932
subst 9931 203 278 8691 9933
subst 9909 9910 9905 9930 9934
subst 9908 9906 9905 9935 9933
+ 8980 1
+ 8982 5
= 9938 1
+ 8982 1
= 9940 9921
spec 1565 122 1566
spec 9941 1 9942
subst 9939 9913 9905 9919 9943
= 9897 13
refl 460
law 9946
subst 9945 374 8980 9025 9947
subst 9898 9937 9905 9944 9948
subst 9898 9905 9906 9936 9949
subst 9904 203 5 7258 9950
subst 9898 145 17 9903 9951
mp 2747 9896 9952
intro 9953
mp 419 1155 9954
intro 9955
gen 9956
mp 206 9895 9957
intro 9958
dne 9959
mp 2750 1155 9960
intro 9961
= 122 123
subst 9963 0 1 5031 5037
subst 5023 25 5 1155 9964
mp 37 1155 9965
intro 9966
dne 9967
mp 2750 1155 9968
intro 9969
mp 202 9962 9970
intro 9971
dne 9972
mp 2750 1155 9973
intro 9974
gen 9975
mp 117 1155 9976
intro 9977
dne 9978
intro 9979
intro 9980
gen 9981
gen 9982
mp 221 9894 9983
intro 9984
= 8 178
imp 9986 89
all 9987
imp 9988 89
imp 341 9989
all 9990
imp 216 9991
all 9992
imp 107 89
imp 9994 692
all 9995
ind 216
mp 107 1155 6969
intro 9998
dne 9999
intro 10000
gen 10001
mp 9996 9997 10002
= 25 374
imp 10004 89
all 10005
imp 10006 89
= 8 414
imp 10008 89
all 10009
imp 10010 89
spec 185 1 1155
spec 184 17 10012
spec 8314 1 1155
imp 4683 5867
spec 185 17 1155
spec 10015 1 10016
mp 131 10017 1155
subst 2888 203 5 7258 10018
mp 2750 1155 10019
intro 10020
mp 4807 10014 10021
mp 4652 10013 10022
subst 10011 203 5 7258 10023
mp 10007 1155 10024
intro 10025
gen 10026
mp 206 9895 10027
intro 10028
dne 10029
mp 9989 1155 10030
intro 10031
spec 107 6 1155
subst 9230 0 1 5031 10033
mp 9989 1155 10034
intro 10035
mp 202 10032 10036
intro 10037
dne 10038
intro 10039
gen 10040
intro 10041
gen 10042
mp 9993 10003 10043
mp 217 9985 10044
intro 10045
= 203 0
imp 10047 89
= 6 203
imp 10049 89
all 10050
imp 10051 89
imp 10048 10052
imp 208 10053
all 10054
imp 3304 89
= 0 203
imp 10057 89
all 10058
imp 10059 89
imp 10056 10060
ind 208
mp 3304 1155 3355
intro 10063
dne 10064
intro 10065
mp 10061 10062 10066
= 203 203
spec 10050 1 1155
refl 203
law 10070
mp 10068 10069 10071
intro 10072
intro 10073
intro 10074
gen 10075
mp 10055 10067 10076
mp 209 10046 10077
intro 10078
mp 196 9877 1155
spec 120 1 1155
spec 119 5 10081
mp 241 10082 4070
mp 214 10080 10083
mp 4771 4772 10084
intro 10085
intro 10086
gen 10087
gen 10088
mp 200 10079 10089
intro 10090
nz 1
law 10092
+ 5 203
= 10094 2233
+ 1 6
= 10096 3369
= 6 0
imp 10097 10098
+ 1 178
= 10100 13
= 178 5
imp 10101 10102
all 10103
spec 46 203 1155
spec 10104 0 10105
spec 10099 5 10106
+ 17 6
= 10108 1
+ 178 5
= 10110 1
subst 10111 5 2233 5130 1155
+ 51 13
= 1 10110
+ 2152 5
= 10115 1
+ 51 18
= 10117 278
refl 1563
law 10119
subst 10118 8 13 6617 10120
spec 2177 1 2178
subst 10116 1563 10113 10121 10122
= 10110 13
refl 7
law 10125
subst 10124 6 1332 2249 10126
subst 10111 1562 10113 10123 10127
subst 10114 7 10113 10128 10126
+ 5 278
+ 17 1332
= 10131 1
spec 2165 1 2171
subst 10132 1563 10113 10121 10133
= 10108 25
refl 10094
law 10136
subst 10135 203 278 8691 10137
subst 10109 10130 10113 10134 10138
subst 10109 10113 7 10129 10139
subst 10109 7 2233 10112 10140
mp 10095 10107 10141
mp 10047 10093 10142
mp 89 1155 10143
intro 10144
gen 10145
mp 189 1155 10146
intro 10147
dne 10148
intro 10149
gen 10150
mp 192 10091 10151
intro 10152
spec 5901 1 1155
+ 374 5
= 10155 203
subst 495 5 25 5009 1483
= 10155 1
+ 51 42
s 25
s 145
= 1 10161
= 10161 1
+ 42 51
+ 885 51
= 10165 1
+ 1 2152
= 10130 1563
spec 34 1 1155
spec 33 51 10169
spec 10168 17 10170
+ 1 2230
+ 5 9008
= 10173 8
spec 4307 51 4308
refl 10172
law 10176
subst 10174 2230 2152 10175 10177
= 4773 2167
spec 22 17 1636
spec 10179 51 10180
subst 10166 10172 10167 10178 10181
subst 10166 10167 10159 10171 10182
s 42
= 1 10165
+ 42 0
s 10186
+ 885 0
s 10188
= 10189 203
add0 42
law 10191
refl 10187
law 10193
subst 10190 10186 42 10192 10194
addS 42 0
law 10196
subst 10166 10187 10184 10195 10197
refl 10164
law 10199
subst 10185 10164 10184 10198 10200
= 10161 203
refl 10160
law 10203
subst 10202 25 42 4309 10204
subst 10163 10184 10164 10201 10205
subst 10163 10164 10159 10183 10206
subst 10162 10160 10159 10207 10204
+ 8980 5
= 10209 1
+ 51 145
= 10211 278
refl 2164
law 10213
subst 10212 25 42 4309 10214
= 9937 9913
spec 1565 17 1566
spec 10216 1 10217
subst 10210 2164 10159 10215 10218
= 10155 13
= 374 1
= 1 9008
= 9008 1
= 9013 203
refl 2236
law 10225
subst 10224 2235 17 4090 10226
addS 17 0
law 10228
subst 10223 2236 178 10227 10229
refl 2230
law 10231
subst 10222 2230 178 10230 10232
subst 10221 2230 2152 10175 10233
refl 179
law 10235
subst 10220 178 2152 10234 10236
subst 10158 2176 10159 10219 10237
subst 10158 10159 10160 10208 10238
subst 10156 25 5 10157 10239
mp 180 10154 10240
intro 10241
mp 5903 1155 10242
intro 10243
gen 10244
mp 117 1155 10245
intro 10246
dne 10247
intro 10248
gen 10249
gen 10250
mp 186 10153 10251
intro 10252
spec 140 1 1155
+ 123 5
= 10255 18
= 5323 123
= 4905 122
imp 10257 10258
= 4917 8
= 4916 5
imp 10260 10261
all 10262
spec 40 123 1155
spec 10263 17 10264
spec 10259 5 10265
+ 4905 17
= 10267 1
+ 1 885
+ 143 5
= 1 10270
= 10270 1
+ 823 5
= 10273 1
+ 5 4306
spec 2169 1 2170
spec 32 122 10276
+ 17 4905
= 10278 25
refl 2167
law 10280
subst 10279 123 4306 9916 10281
+ 17 138
= 4782 10283
spec 2282 122 2283
spec 10284 1 10285
subst 10274 2167 10275 10282 10286
subst 10274 10275 10269 10277 10287
= 10270 13
refl 169
law 10290
subst 10289 145 885 4602 10291
subst 10272 4773 10269 10288 10292
subst 10271 169 10269 10293 10291
+ 4306 5
+ 4657 17
= 10296 1
+ 1 145
+ 5 143
= 10299 8
refl 10298
law 10301
subst 10300 145 885 4602 10302
+ 4657 1
= 10304 5306
spec 22 122 1636
spec 10305 5 10306
subst 10297 10298 10269 10303 10307
= 10267 42
refl 10255
law 10310
subst 10309 123 4306 9916 10311
subst 10268 10295 10269 10308 10312
subst 10268 10269 169 10294 10313
subst 10268 169 18 1155 10314
mp 10256 10266 10315
mp 124 10254 10316
intro 10317
mp 142 1155 10318
intro 10319
gen 10320
mp 172 1155 10321
intro 10322
dne 10323
intro 10324
gen 10325
gen 10326
gen 10327
mp 177 10253 10328
intro 10329
= 8921 156
imp 10331 89
all 10332
imp 10333 89
= 8933 8764
imp 10335 89
all 10336
imp 10337 89
+ 8831 723
+ 8764 10339
= 10340 156
spec 10336 10339 1155
+ 8836 64
+ 8783 10343
= 10344 5216
= 1 4930
refl 4918
law 10347
subst 10346 4918 137 1155 10348
subst 1951 137 4918 10349 6031
* 4930 5
+ 8836 10351
+ 8783 10352
* 4930 1
= 10353 10354
= 1 4905
refl 123
law 10357
subst 10356 123 17 1155 10358
subst 610 17 123 10359 6640
= 10353 1
* 122 745
+ 8831 10362
+ 5290 10363
+ 64 10364
* 4918 123
* 4930 4905
= 1 10367
= 10367 1
* 4664 4306
+ 17 990
* 10371 4657
= 10372 1
+ 64 8831
+ 5290 10362
+ 10374 10375
+ 8166 8836
* 137 990
+ 5296 10378
+ 10377 10379
= 10380 1
+ 8831 10375
+ 64 10382
+ 8836 10379
+ 8166 10384
+ 8166 1
= 10385 10386
+ 8836 5301
+ 5296 8837
= 10388 10389
+ 10362 8
+ 10362 1
+ 5 10392
= 10391 10393
all 10394
spec 34 8831 1155
spec 10395 5290 10396
spec 10390 10362 10397
refl 10383
law 10399
subst 10387 10382 10364 10398 10400
+ 10377 1
+ 8166 8837
= 10402 10403
* 17 122
+ 10405 5
+ 10406 1
+ 10405 8
= 10407 10408
all 10409
spec 23 64 1155
spec 10410 8831 10411
spec 10404 10375 10412
subst 10381 10383 10365 10401 10413
* 5 4306
* 745 4306
+ 10415 10416
* 17 4657
* 990 4657
+ 10418 10419
= 10420 1
+ 10374 10416
+ 10377 10419
= 10423 10402
= 10419 1
+ 827 8764
+ 991 8783
= 10427 1
+ 5290 8764
+ 5296 8783
= 10430 5301
spec 5333 122 5334
refl 10429
law 10433
subst 10431 8764 10362 10432 10434
+ 1 8783
= 10427 10436
refl 10426
law 10438
subst 10437 827 5290 5335 10439
subst 10428 10429 10375 10435 10440
* 990 8
+ 991 993
= 10442 10443
spec 6918 1 6919
spec 10444 122 10445
subst 10425 10426 10375 10441 10446
refl 10422
law 10448
subst 10424 10416 10375 10447 10449
+ 1 10419
= 10420 10451
= 10418 1
+ 59 8831
+ 69 8836
= 10455 8838
refl 10454
law 10457
subst 10456 59 64 8171 10458
spec 1440 1 1441
spec 72 122 10460
subst 10453 10454 10374 10459 10461
refl 10417
law 10463
subst 10452 10415 10374 10462 10464
subst 10421 10422 10376 10450 10465
* 10371 1
+ 70 993
= 10467 10468
* 145 1
+ 310 59
= 10470 10471
all 10472
spec 80 5 1155
spec 10473 745 10474
spec 10469 4306 10475
subst 10373 10417 10376 10466 10476
subst 10373 10376 10365 10414 10477
* 4664 123
* 10371 4905
= 10480 10467
refl 10479
law 10482
subst 10481 123 4306 9916 10483
* 1 4905
= 10367 10485
spec 4379 5 4380
refl 10366
law 10488
subst 10486 4918 4664 10487 10489
subst 10369 10479 10370 10484 10490
subst 10369 10370 10365 10478 10491
subst 10368 10366 10365 10492 10489
+ 5290 8831
+ 64 10494
+ 10362 10495
+ 5296 8836
+ 8166 10497
+ 10378 10498
= 10499 1
+ 10362 10494
+ 64 10501
+ 10378 10497
+ 8166 10503
= 10504 10386
= 10503 1
+ 10362 8831
+ 5290 10507
+ 10378 8836
+ 5296 10509
= 10510 5301
+ 10378 1
+ 1 10378
= 10512 10513
spec 15 10362 1155
spec 10514 8831 10515
refl 10508
law 10517
subst 10511 10507 10363 10516 10518
+ 10378 5301
+ 5296 10512
= 10520 10521
* 745 2853
+ 10523 8
+ 10523 1
+ 5 10525
= 10524 10526
all 10527
spec 34 10362 1155
spec 10528 5290 10529
spec 10522 8831 10530
subst 10506 10508 10364 10519 10531
refl 10502
law 10533
subst 10505 10501 10364 10532 10534
+ 10378 10386
+ 8166 10512
= 10536 10537
spec 10528 64 10529
spec 10538 10494 10539
subst 10500 10502 10365 10535 10540
* 4918 1
+ 8831 10542
+ 10362 10543
+ 10378 10352
= 10545 10512
= 10352 1
+ 64 5290
+ 8831 10548
+ 8166 5296
+ 8836 10550
= 10551 1
+ 8831 5290
+ 64 10553
+ 8836 5296
+ 8166 10555
= 10556 10386
spec 8839 5290 8840
refl 10554
law 10559
subst 10557 10553 10494 10558 10560
+ 8836 10386
= 10562 10403
spec 10395 64 10396
spec 10563 5290 10564
subst 10552 10554 10495 10561 10565
= 10352 8837
= 10351 1
* 4664 1
* 10371 5
= 10570 1
+ 59 827
+ 69 991
= 10573 1
+ 64 827
+ 8166 991
= 10576 10386
refl 10575
law 10578
subst 10577 827 5290 5335 10579
= 10573 6887
refl 10572
law 10582
subst 10581 59 64 8171 10583
subst 10574 10575 10548 10580 10584
spec 10469 1 10475
subst 10571 10572 10548 10585 10586
= 10351 64
refl 10542
law 10589
subst 10588 4918 4664 10487 10590
subst 10568 10569 10548 10587 10591
refl 10543
law 10593
subst 10567 10542 10548 10592 10594
subst 10547 10549 10495 10566 10595
refl 10544
law 10597
subst 10546 10543 10495 10596 10598
+ 1 10352
= 10353 10600
+ 8764 10543
refl 10602
law 10603
subst 10601 8764 10362 10432 10604
subst 10361 10544 10496 10599 10605
subst 10361 10496 10365 10541 10606
subst 10361 10365 10366 10493 10607
subst 10355 123 17 10360 10608
subst 10345 4918 137 10350 10609
mp 10341 10342 10610
intro 10611
mp 10338 1155 10612
intro 10613
gen 10614
mp 126 1155 10615
intro 10616
dne 10617
mp 10334 1155 10618
intro 10619
gen 10620
mp 141 1155 10621
intro 10622
dne 10623
intro 10624
intro 10625
gen 10626
gen 10627
gen 10628
gen 10629
mp 168 10330 10630
intro 10631
+ 745 122
+ 10633 1
= 10634 143
imp 10635 89
all 10636
imp 10637 89
+ 990 137
+ 10639 1
= 10640 10633
imp 10641 89
all 10642
imp 10643 89
+ 10633 8
= 10645 143
spec 10642 8 1155
+ 10639 18
= 10648 4306
= 10648 4931
= 10648 1
+ 5 5254
+ 1 10652
+ 4918 123
+ 4930 4905
= 1 10655
= 10655 1
+ 4664 4306
+ 10371 4657
= 10659 1
+ 1 5254
+ 5 10661
spec 32 5254 10276
+ 745 4306
+ 5 10664
+ 990 4657
+ 17 10666
= 10667 25
= 10666 1
+ 1 10633
+ 5 10639
= 10671 8
spec 4379 122 4380
refl 10670
law 10674
subst 10672 10633 5254 10673 10675
+ 2853 8
+ 5 4509
= 10677 10678
all 10679
spec 34 745 1155
spec 10680 1 10681
spec 4263 122 10682
subst 10669 10670 10661 10676 10683
refl 10665
law 10685
subst 10668 10664 10661 10684 10686
+ 10371 1
+ 17 4261
= 10688 10689
spec 2282 745 2283
spec 10690 4306 10691
subst 10660 10665 10662 10687 10692
subst 10660 10662 10653 10663 10693
+ 4664 123
+ 10371 4905
= 10696 10688
refl 10695
law 10698
subst 10697 123 4306 9916 10699
+ 1 4905
= 10655 10701
refl 10654
law 10703
subst 10702 4918 4664 10487 10704
subst 10657 10695 10658 10700 10705
subst 10657 10658 10653 10694 10706
subst 10656 10654 10653 10707 10704
+ 5254 13
+ 5264 4744
= 10710 1
+ 1 4664
+ 122 10712
+ 5 10371
+ 137 10714
= 10715 1
+ 122 4664
+ 1 10717
+ 137 10371
+ 5 10719
= 10720 8
+ 137 25
= 10722 10283
spec 9926 5 9927
spec 10723 745 10724
refl 10718
law 10726
subst 10721 10717 10652 10725 10727
spec 9926 1 9927
spec 5307 4664 10729
subst 10716 10718 10653 10728 10730
+ 745 13
+ 122 10732
+ 990 4744
+ 137 10734
= 10735 138
= 10734 1
+ 1 4918
+ 5 4930
= 10739 8
refl 10738
law 10741
subst 10740 4918 4664 10487 10742
spec 4263 5 10682
subst 10737 10738 10712 10743 10744
refl 10733
law 10746
subst 10736 10732 10712 10745 10747
+ 5264 1
+ 137 4261
= 10749 10750
= 6665 9923
all 10752
spec 23 122 1155
spec 10753 745 10754
spec 10751 13 10755
subst 10711 10733 10713 10748 10756
subst 10711 10713 10653 10731 10757
+ 5254 8
+ 5264 18
= 10760 10749
refl 10759
law 10762
subst 10761 8 13 6617 10763
+ 1 18
= 10648 10765
refl 10645
law 10767
subst 10766 10633 5254 10673 10768
subst 10651 10759 10709 10764 10769
subst 10651 10709 10653 10758 10770
subst 10651 10653 10654 10708 10771
subst 10650 123 17 10360 10772
subst 10649 4918 137 10350 10773
mp 10646 10647 10774
intro 10775
mp 10644 1155 10776
intro 10777
gen 10778
mp 126 1155 10779
intro 10780
dne 10781
mp 10638 1155 10782
intro 10783
gen 10784
mp 141 1155 10785
intro 10786
dne 10787
intro 10788
intro 10789
gen 10790
gen 10791
gen 10792
gen 10793
mp 155 10632 10794
intro 10795
= 5305 17
spec 5885 8 1155
+ 745 18
= 10799 1
= 10799 13
= 1 4916
refl 4905
law 10803
subst 10802 4905 122 1155 10804
refl 122
law 10806
subst 1923 122 4905 10805 10807
+ 1 4657
+ 4916 5
= 1 10810
= 10810 1
+ 4794 5
= 10813 1
+ 5 4599
spec 32 137 10276
+ 17 4918
= 10817 25
spec 4251 1 4252
refl 5306
law 10820
subst 10818 138 4599 10819 10821
+ 17 4249
= 4795 10823
spec 2282 137 2283
spec 10824 1 10825
subst 10814 5306 10815 10822 10826
subst 10814 10815 10809 10816 10827
= 10810 13
spec 4251 5 4252
refl 5323
law 10831
subst 10829 4905 4657 10830 10832
subst 10812 10304 10809 10828 10833
subst 10811 5323 10809 10834 10832
+ 137 13
+ 745 4744
= 10837 1
+ 5 4916
= 10839 8
refl 10701
law 10841
subst 10840 4905 4657 10830 10842
spec 4264 1 4265
spec 9925 5 10844
subst 10838 10701 10809 10843 10845
= 10799 4249
refl 5305
law 10848
subst 10847 8 13 6617 10849
subst 10800 10836 10809 10846 10850
subst 10800 10809 5323 10835 10851
subst 10801 4905 122 10808 10852
subst 10800 123 17 10360 10853
mp 10797 10798 10854
intro 10855
mp 5887 1155 10856
intro 10857
gen 10858
mp 126 1155 10859
intro 10860
dne 10861
mp 4837 1155 10862
intro 10863
gen 10864
mp 126 1155 10865
intro 10866
dne 10867
intro 10868
intro 10869
gen 10870
gen 10871
gen 10872
mp 136 10796 10873
intro 10874
= 2233 1
spec 116 0 1155
= 2235 1
subst 10878 5 1 1155 2239
mp 10876 10877 10879
intro 10880
intro 10881
gen 10882
gen 10883
mp 121 10875 10884
intro 10885
= 2316 203
spec 110 51 1155
= 1 6
subst 10889 203 278 8691 10071
subst 8670 278 203 10890 8668
mp 10887 10888 10891
intro 10892
gen 10893
mp 113 10886 10894
intro 10895
spec 105 1 1155
mp 3 10897 5699
intro 10898
gen 10899
mp 108 10896 10900
intro 10901
= 3369 1
spec 100 0 1155
mp 10903 10904 8674
intro 10905
gen 10906
mp 103 10902 10907
intro 10908
* 1 0
= 10910 0
spec 95 0 1155
mul0 1
law 10913
mp 10911 10912 10914
intro 10915
gen 10916
mp 98 10909 10917
intro 10918
spec 90 51 1155
mp 53 10920 9316
intro 10921
gen 10922
mp 93 10919 10923
intro 10924
* 69 203
* 5 203
* 17 10927
= 10926 10928
imp 84 10929
all 10930
* 59 0
* 5 10910
= 10932 10933
ind 84
* 69 0
= 10936 1
= 3363 70
= 1 3359
refl 10910
law 10940
subst 10939 10910 0 10914 10941
refl 3359
law 10943
subst 10938 0 10910 10942 10944
= 1 3363
subst 10946 3359 0 3372 10944
subst 2587 3359 10933 10945 10947
mul0 59
law 10949
subst 10937 0 10933 10948 10950
mp 10934 10935 10951
* 582 6
= 10953 1
+ 82 69
* 582 5
+ 10956 582
= 10957 1
+ 83 69
* 122 69
+ 10960 582
= 10961 1
+ 59 5
* 17 10963
+ 69 17
* 122 10965
= 10966 310
* 17 6
= 1 10968
mulS 5 1
law 10970
refl 10927
law 10972
subst 10969 10927 10963 10971 10973
refl 10964
law 10975
subst 10967 10963 10927 10974 10976
= 1 10966
* 122 558
+ 10960 310
= 10979 10980
* 137 8
+ 721 723
= 10982 10983
all 10984
spec 74 17 1155
spec 10985 59 10986
spec 10981 5 10987
subst 10978 10964 10959 10988 10976
subst 10962 10964 10928 10977 10989
+ 1 582
= 10957 10991
refl 10955
law 10993
subst 10992 82 83 1155 10994
subst 10958 10959 10928 10990 10995
mulS 69 1
law 10997
subst 10954 10955 10928 10996 10998
intro 10999
gen 11000
mp 10931 10952 11001
gen 11002
gen 11003
mp 87 10925 11004
intro 11005
* 858 5
= 11007 1
* 1 18
* 5 858
= 11010 1
+ 1406 64
+ 8831 8166
= 11013 1
+ 70 64
+ 158 8166
= 11016 5481
spec 66 1 1155
spec 65 5 11018
refl 11015
law 11020
subst 11017 64 59 11019 11021
+ 1 8166
= 11013 11023
spec 65 17 11018
refl 11012
law 11026
subst 11024 1406 70 11025 11027
subst 11014 11015 77 11022 11028
* 5 123
+ 8831 59
= 11030 11031
spec 73 17 9323
spec 11032 5 11033
subst 11011 11012 77 11029 11034
* 858 1
* 1 858
= 11036 11037
spec 66 18 1155
spec 11038 1 11039
subst 11008 11009 77 11035 11040
gen 11041
gen 11042
gen 11043
mp 81 11006 11044
intro 11045
* 17 10094
* 17 203
+ 69 11048
= 11047 11049
imp 72 11050
all 11051
* 5 3369
+ 59 3359
= 11053 11054
ind 72
* 17 2233
= 11057 1
= 69 1
+ 59 0
+ 69 0
= 11061 558
refl 11060
law 11063
subst 11062 0 3359 10947 11064
= 1 11061
add0 59
law 11067
subst 11066 11060 59 11068 11064
subst 11059 11060 11054 11065 11069
= 11057 70
refl 11053
law 11072
subst 11071 3369 1 8674 11073
subst 11058 59 11054 11070 11074
mp 11055 11056 11075
* 122 10108
= 11077 1
* 17 9
s 18
* 122 11080
= 11081 1
+ 68 17
* 122 18
+ 11084 122
= 11085 1
+ 71 17
+ 582 158
+ 11088 122
= 11089 1
+ 70 17
+ 69 11091
+ 158 122
+ 582 11093
= 11094 583
* 122 6
= 1 11096
mulS 17 1
law 11098
refl 11048
law 11100
subst 11097 11048 11091 11099 11101
refl 11092
law 11103
subst 11095 11091 11048 11102 11104
+ 11088 1
+ 582 5481
= 11106 11107
+ 5745 1
+ 770 8
= 11109 11110
all 11111
spec 23 69 1155
spec 11112 70 11113
spec 11108 17 11114
subst 11090 11092 11049 11105 11115
= 11085 4306
refl 11083
law 11118
subst 11117 68 71 1155 11119
subst 11086 11087 11049 11116 11120
mulS 17 8
law 11122
subst 11082 11083 11049 11121 11123
= 11077 310
addS 5 1
law 11126
refl 11047
law 11128
subst 11125 10094 9 11127 11129
subst 11078 11079 11049 11124 11130
intro 11131
gen 11132
mp 11052 11076 11133
gen 11134
gen 11135
mp 75 11046 11136
intro 11137
* 203 5
= 10927 11139
imp 65 11140
all 11141
= 10910 48
ind 65
= 3359 1
subst 9753 48 0 4092 9755
subst 11145 0 48 11146 10914
mp 11143 11144 11147
= 10968 1
= 10965 1
+ 64 5
* 6 17
= 1 11152
spec 62 1 1155
spec 61 5 11154
refl 11139
law 11156
subst 11153 11139 11151 11155 11157
= 10965 42
refl 10963
law 11160
subst 11159 59 64 1155 11161
subst 11150 11151 11139 11158 11162
subst 11149 10963 11139 11163 10971
intro 11164
gen 11165
mp 11142 11148 11166
gen 11167
mp 67 11138 11168
intro 11169
* 6 203
+ 10927 203
= 11171 11172
imp 61 11173
all 11174
+ 10910 0
= 7396 11176
ind 61
= 7400 1
= 1 3360
add0 10910
law 11181
refl 11176
law 11183
subst 11180 11176 10910 11182 11184
subst 2587 10910 11176 11185 10942
subst 11179 0 11176 11186 7404
mp 11177 11178 11187
* 178 6
= 11189 1
+ 5920 178
= 11191 1
+ 60 6
+ 69 5
+ 11194 178
= 11195 1
+ 60 5
s 11197
+ 11194 17
s 11199
= 11200 1
+ 10963 1
s 11202
+ 10965 5
s 11204
= 11205 1
+ 10963 203
+ 10965 6
= 11208 10096
refl 11207
law 11210
subst 11209 10963 10927 10974 11211
= 1 11208
addS 10963 1
law 11214
subst 11213 11207 11203 11215 11211
subst 11206 11207 11172 11212 11216
= 11200 203
+ 11194 1
+ 558 5
= 11219 11220
+ 5697 1
+ 583 5
= 11222 11223
all 11224
spec 29 59 1155
spec 11225 1 11226
spec 11221 5 11227
refl 11198
law 11229
subst 11218 11197 11202 11228 11230
subst 11201 11203 11172 11217 11231
addS 60 5
law 11233
subst 11196 11198 11172 11232 11234
= 11191 10100
subst 11236 58 60 1155 7532
subst 11192 11193 11172 11235 11237
mulS 6 1
law 11239
subst 11190 7530 11172 11238 11240
intro 11241
gen 11242
mp 11175 11188 11243
gen 11244
mp 63 11170 11245
intro 11246
* 51 203
= 11248 203
imp 56 11249
all 11250
* 51 0
= 11252 0
ind 56
mul0 51
law 11255
mp 11253 11254 11256
* 51 6
= 11258 1
+ 55 51
+ 1386 51
= 11261 1
+ 55 0
s 11263
+ 1386 0
s 11265
= 11266 1
subst 8684 55 1 1155 8686
= 11266 203
add0 55
law 11270
refl 11264
law 11272
subst 11269 11263 55 11271 11273
subst 11267 8657 203 11268 11274
addS 55 0
law 11276
subst 11262 11264 203 11275 11277
mulS 51 1
law 11279
subst 11259 11260 203 11278 11280
intro 11281
gen 11282
mp 11251 11257 11283
mp 57 11247 11284
intro 11285
= 1416 1
+ 10910 1
+ 3359 5
= 11289 1
= 11289 13
refl 11288
law 11292
subst 11291 10910 0 10914 11293
subst 11290 2 1 5699 11294
mulS 1 0
law 11296
subst 11287 11288 1 11295 11297
gen 11298
mp 54 11286 11299
intro 11300
* 0 203
= 11302 0
imp 49 11303
all 11304
= 324 0
ind 49
mp 11306 11307 9475
* 0 6
= 11309 1
+ 48 0
+ 937 0
= 11312 1
add0 48
law 11314
subst 11313 48 0 1155 11315
mulS 0 1
law 11317
subst 11310 11311 0 11316 11318
intro 11319
gen 11320
mp 11305 11308 11321
mp 50 11301 11322
intro 11323
= 123 25
imp 11325 3400
= 138 8
imp 11327 3479
all 11328
spec 40 17 1155
spec 11329 5 11330
spec 11326 1 11331
= 885 1
spec 14 5 8667
subst 11333 13 8 11334 1155
subst 5016 42 8 11335 4309
mp 36 11332 11336
intro 11337
gen 11338
gen 11339
gen 11340
mp 47 11324 11341
intro 11342
+ 17 203
= 11344 10094
imp 11345 37
imp 38 11346
all 11347
= 2233 3369
imp 11349 114
ind 38
subst 10878 3369 1 8674 1155
subst 786 2233 1 11352 5130
intro 11353
mp 11350 11351 11354
= 10160 9
inj 25 8
law 11357
+ 122 6
= 11359 1
subst 11360 10094 9 11127 1155
= 1 11359
addS 17 1
law 11363
refl 11344
law 11365
subst 11362 11344 10160 11364 11366
subst 10163 11344 9 11361 11367
mp 11356 11358 11368
mp 36 1155 11369
intro 11370
intro 11371
gen 11372
mp 11348 11355 11373
gen 11374
gen 11375
mp 41 11343 11376
intro 11377
+ 122 18
= 11379 1
+ 858 5
= 11381 1
+ 4744 1
+ 17 123
= 875 11384
spec 2282 17 2283
spec 11385 1 11386
= 11381 13
refl 19
law 11389
subst 11388 18 4744 4754 11390
subst 11382 11383 31 11387 11391
= 1 11381
+ 858 1
+ 122 25
= 11394 11395
spec 5325 5 5326
spec 11396 1 11397
subst 11393 19 20 11398 11390
subst 11380 19 31 11392 11399
gen 11400
gen 11401
gen 11402
mp 35 11378 11403
intro 11404
+ 17 13
+ 145 17
= 1 11407
spec 5325 1 5326
spec 2281 5 11409
refl 26
law 11411
subst 11408 26 11406 11410 11412
= 11379 123
refl 20
law 11415
subst 11414 8 13 6617 11416
subst 11380 11406 26 11413 11417
subst 11382 20 26 11418 11398
gen 11419
gen 11420
gen 11421
mp 30 11405 11422
intro 11423
+ 18 203
+ 17 10094
= 11425 11426
imp 21 11427
all 11428
+ 8 0
+ 5 3369
= 11430 11431
ind 21
+ 18 0
= 11434 1
= 18 25
= 1 2233
refl 3369
law 11438
subst 11437 3369 1 8674 11439
subst 11436 1 3369 11440 5132
add0 8
law 11442
subst 11435 8 11431 11441 11443
mp 11432 11433 11444
+ 858 6
= 11446 1
s 19
s 11381
= 11449 1
s 20
s 11379
= 11452 1
+ 17 9
+ 122 11080
= 11455 123
= 1 10108
subst 11457 10094 9 11127 10137
refl 11454
law 11459
subst 11456 9 10094 11458 11460
= 1 11455
addS 17 8
law 11463
subst 11462 11454 11451 11464 11460
subst 11453 11454 11426 11461 11465
= 11449 203
refl 11448
law 11468
subst 11467 19 20 1155 11469
subst 11450 11451 11426 11466 11470
addS 18 1
law 11472
subst 11447 11448 11426 11471 11473
intro 11474
gen 11475
mp 11429 11445 11476
gen 11477
gen 11478
mp 24 11424 11479
intro 11480
+ 203 5
= 10094 11482
imp 14 11483
all 11484
= 3369 2
ind 14
= 1 6655
refl 2
law 11489
subst 11488 2 1 5699 11490
subst 10876 1 2 11491 8674
mp 11486 11487 11492
= 11080 1
s 13
+ 6 17
= 1 11496
spec 11 1 1155
spec 10 5 11498
refl 11482
law 11500
subst 11497 11482 11495 11499 11501
= 11080 203
refl 9
law 11504
subst 11503 8 13 1155 11505
subst 11494 11495 11482 11502 11506
subst 10109 9 11482 11507 11127
intro 11508
gen 11509
mp 11485 11493 11510
gen 11511
mp 16 11481 11512
intro 11513
+ 6 203
s 10094
= 11515 11516
imp 10 11517
all 11518
+ 203 0
= 11520 8671
ind 10
+ 6 0
= 11523 1
subst 10049 1 3369 11440 10071
add0 203
law 11526
subst 11524 203 8671 11525 11527
mp 11521 11522 11528
+ 178 6
= 11530 1
s 7
s 10110
= 11533 1
s 9
s 11080
= 11536 203
refl 11535
law 11538
subst 11537 9 10094 11458 11539
= 11533 203
refl 11532
law 11542
subst 11541 7 9 1155 11543
subst 11534 11535 11516 11540 11544
addS 6 1
law 11546
subst 11531 11532 11516 11545 11547
intro 11548
gen 11549
mp 11519 11529 11550
gen 11551
mp 12 11514 11552
intro 11553
+ 0 203
= 11555 203
imp 3 11556
all 11557
= 3366 0
ind 3
mp 11559 11560 3368
+ 0 6
= 11562 1
s 2
s 6655
= 11565 203
refl 11564
law 11567
subst 11566 2 1 1155 11568
addS 0 1
law 11570
subst 11563 11564 203 11569 11571
intro 11572
gen 11573
mp 11558 11561 11574
mp 4 11554 11575"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 10
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 9
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 10 result4
    (link Peanis.Theory.pa target part4.rest 9 result5
    (link Peanis.Theory.pa target part5.rest 9 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) = n0) → False)) → False) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0)) → (((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) = n0)) → False) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))))))) :=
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
